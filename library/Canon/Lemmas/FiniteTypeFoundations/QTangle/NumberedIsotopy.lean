/-
Isotopies of framed tangles that keep the end points keep the numbers of the arcs.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.NormalForm
import Canon.Lemmas.Tangle.FramedXShear
import Canon.Lemmas.Tangle.MorseWordInvariance
import Canon.Lemmas.Tangle.WordStack

/-!
# Isotopies that keep the numbers of the arcs

An isotopy with fixed ends carries every arc to the arc with the same end points. So, if the arcs of
two tangles without closed components are numbered by their initial points, it keeps the numbers.
Every framed tangle has a picture that keeps the numbers and the end points.

## Main results

* `FiniteTypeFoundations.exists_numbered_of_fixedEndIsotopic`.
* `FiniteTypeFoundations.exists_isMorseWord_endPoint_eq`.
-/

open Set TangleB
open Autonomous.WordCat (Slab)

namespace FiniteTypeFoundations

variable {a c : ℕ}

/-- **Isotopies with fixed ends keep the numbers** of arcs that start at the same points. -/
theorem exists_numbered_of_fixedEndIsotopic {T S : FramedTangleB a 0} (h : T.FixedEndIsotopic S)
    (h0 : ∀ i, T.arc i 0 = S.arc i 0) :
    ∃ F : ℝ → FramedTangleB a 0, FramedTangleB.IsSmoothFamily F ∧ IsNumberedReparam T (F 0) ∧
      IsNumberedReparam (F 1) S := by
  obtain ⟨F, ⟨⟨hw, hh, hA, -⟩, hFa, -⟩, hfix, ⟨σ₀, τ₀, φ₀, ψ₀, ⟨hw₀, hh₀, hp₀, -⟩, hr₀, -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, ⟨hw₁, hh₁, hp₁, -⟩, hr₁, -⟩⟩ := h
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hσ : ∀ i, σ₁ (σ₀ i) = i := fun i => by
    have a1 := (hp₁ (σ₀ i)).2.2.2 0 m0
    have a2 := (hp₀ i).2.2.2 0 m0
    rw [(hp₁ (σ₀ i)).2.1] at a1
    rw [(hp₀ i).2.1] at a2
    exact (S.arc_injective _ _ 0 m0 0 m0
      (a1.trans ((hfix 1 (σ₀ i)).1.trans (a2.trans (h0 i))))).1
  refine ⟨fun s => renumbered (F s) σ₀ 1,
    ⟨⟨hw, hh, fun i => hA _, fun j => j.elim0⟩, fun i => hFa _, fun j => j.elim0⟩,
    ⟨φ₀, ψ₀, ⟨hw₀, hh₀, hp₀, fun j => j.elim0⟩, hr₀, fun j => j.elim0⟩,
    ⟨fun i => φ₁ (σ₀ i), ψ₁, ⟨hw₁, hh₁, fun i => ⟨(hp₁ _).1, (hp₁ _).2.1, (hp₁ _).2.2.1,
      fun t ht => ?_⟩, fun j => j.elim0⟩, fun i t ht => ?_, fun j => j.elim0⟩⟩
  · simpa [renumbered, hσ] using (hp₁ (σ₀ i)).2.2.2 t ht
  · simpa [renumbered, hσ] using hr₁ (σ₀ i) t ht

/-- A horizontal shear keeps the blackboard framing. -/
theorem isBlackboard_xShear {T : FramedTangleB a c} (hT : T.IsBlackboard) {χ : ℝ × ℝ → ℝ}
    (h : IsXShear χ T.width) : (T.xShear χ h).IsBlackboard :=
  ⟨fun i t ht => (congrArg (xShearVec χ _) (hT.1 i t ht)).trans (xShearVec_zero_neg_one_zero _ _),
    fun j t => (congrArg (xShearVec χ _) (hT.2 j t)).trans (xShearVec_zero_neg_one_zero _ _)⟩

/-- **Every framed tangle has a blackboard picture with the same ends**: it is isotopic, with fixed
ends, to a tangle with blackboard framing and the same numbers whose picture is a word. -/
theorem exists_isMorseWord_endPoint_eq (L : FramedTangleB a c) :
    ∃ (S : FramedTangleB a c) (W : List (Slab RibbonCat.sig)), S.IsBlackboard ∧
      S.toTangleB.IsMorseWord W ∧ (∀ e, S.endPoint e = L.endPoint e) ∧ S.FixedEndIsotopic L := by
  obtain ⟨T₀, W, hb, hW, -, -, T₁, hR, F, hF, h0, h1⟩ := exists_numbered_isMorseWord L
  obtain ⟨f, g, hf, hg, hf0, hg0, rfl⟩ := hR.exists_eq_rescale
  obtain ⟨X, hX, hs, -, -, hX1, hend⟩ := hF.1.exists_xShear_family
  have ends : ∀ {T S : FramedTangleB a c}, IsNumberedReparam T S → ∀ e,
      S.endPoint e = T.endPoint e := by
    rintro T S ⟨φ, ψ, h, -⟩ ⟨i, b⟩
    have := (h.2.2.1 i).2.2.2 (if b then 1 else 0) (by cases b <;> simp)
    cases b
    · simpa [endPoint, (h.2.2.1 i).2.1] using this
    · simpa [endPoint, (h.2.2.1 i).2.2.1] using this
  have reparam : ∀ {T S : FramedTangleB a c}, IsNumberedReparam T S → T.IsReparam S := by
    rintro T S ⟨φ, ψ, h, hA, hC⟩
    exact ⟨1, 1, φ, ψ, h, hA, hC⟩
  have hs0 : IsXShear (X 0) (T₀.rescale f g hf hg hf0 hg0).width := by
    rw [(reparam h0).toTangleB.width_eq]
    exact hs 0
  have hid : ∀ p : ℝ × ℝ × ℝ, xShearMap (X 1) p = p := fun p => Prod.ext (hX1 _) rfl
  have hv : ∀ p v : ℝ × ℝ × ℝ, xShearVec (X 1) p v = v := fun p v => by
    rw [show X 1 = Prod.fst from funext hX1, xShearVec_fst]
  have h1' : ((F 1).xShear (X 1) (hs 1)).IsReparam (F 1) :=
    FramedTangleB.isReparam_of_eqOn rfl rfl (fun i t _ => (hid _).symm) (fun j t => (hid _).symm)
      (fun i t _ => (hv _ _).symm) fun j t => (hv _ _).symm
  refine ⟨_, W, isBlackboard_xShear (hb.rescale hf hg hf0 hg0) hs0,
    (hW.rescale hf hg hf0 hg0).xShear hs0, fun e => ?_, ⟨_, hF.xShear hX hs, HasFixedEnds.of_forall
      (fun s i => ?_) fun s i => ?_, (reparam h0).xShear hs0 (hs 0), h1'.trans (reparam h1)⟩⟩
  · exact (congrArg (xShearMap (X 0)) (ends h0 e)).symm.trans ((hend e 0).trans (ends h1 e).symm)
  · exact (hend (i, false) s).trans (hend (i, false) 0).symm
  · exact (hend (i, true) s).trans (hend (i, true) 0).symm

end FiniteTypeFoundations
