import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Lemmas.Tangle.Ribbon.BlackboardClasses
import Canon.Tangle.EndWord

/-!
# Framed tangles with their components numbered afresh

An isotopy with free ends may renumber the components. When the first tangle is renumbered, it
keeps the numbers, as the presentation of a tangle by a diagram asks.

## Main definitions

* `FiniteTypeFoundations.renumbered`: a framed tangle with its components numbered afresh.

## Main results

* `FiniteTypeFoundations.exists_numbered_of_freeEndIsotopic`: isotopies that keep the numbers.
-/

noncomputable section

namespace FiniteTypeFoundations

open Set TangleB
open Autonomous.WordCat (Slab)

variable {a c : ℕ}

/-- The framed tangle whose components `i` and `j` are the components `σ i` and `τ j` of `T`. -/
def renumbered (T : FramedTangleB a c) (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) :
    FramedTangleB a c :=
  { T with
    arc := fun i => T.arc (σ i)
    circle := fun j => T.circle (τ j)
    arcFrame := fun i => T.arcFrame (σ i)
    circleFrame := fun j => T.circleFrame (τ j)
    arc_contDiff := fun _ => T.arc_contDiff _
    circle_contDiff := fun _ => T.circle_contDiff _
    circle_periodic := fun _ => T.circle_periodic _
    arc_deriv_ne_zero := fun _ => T.arc_deriv_ne_zero _
    circle_deriv_ne_zero := fun _ => T.circle_deriv_ne_zero _
    arc_injective := fun _ _ t ht t' ht' e =>
      ⟨σ.injective (T.arc_injective _ _ t ht t' ht' e).1, (T.arc_injective _ _ t ht t' ht' e).2⟩
    circle_injective := fun _ _ t ht t' ht' e =>
      ⟨τ.injective (T.circle_injective _ _ t ht t' ht' e).1,
        (T.circle_injective _ _ t ht t' ht' e).2⟩
    arc_ne_circle := fun _ _ => T.arc_ne_circle _ _
    arc_mem_openBox := fun _ => T.arc_mem_openBox _
    circle_mem_openBox := fun _ => T.circle_mem_openBox _
    arc_zero_mem := fun _ => T.arc_zero_mem _
    arc_one_mem := fun _ => T.arc_one_mem _
    arcFrame_not_tangent := fun _ => T.arcFrame_not_tangent _
    arcFrame_zero := fun _ => T.arcFrame_zero _
    arcFrame_one := fun _ => T.arcFrame_one _
    arcFrame_contDiff := fun _ => T.arcFrame_contDiff _
    circleFrame_not_tangent := fun _ => T.circleFrame_not_tangent _
    circleFrame_periodic := fun _ => T.circleFrame_periodic _
    circleFrame_contDiff := fun _ => T.circleFrame_contDiff _ }

variable {T : FramedTangleB a c} {σ : Equiv.Perm (Fin a)} {τ : Equiv.Perm (Fin c)}

/-- Renumbering keeps the blackboard framing. -/
theorem isBlackboard_renumbered (hT : T.IsBlackboard) : (renumbered T σ τ).IsBlackboard :=
  ⟨fun _ => hT.1 _, fun _ => hT.2 _⟩

/-- Renumbering keeps the image with its directions. -/
theorem orientedCarrier_renumbered :
    (renumbered T σ τ).toTangleB.orientedCarrier = T.toTangleB.orientedCarrier := by
  ext q
  simp only [orientedCarrier, renumbered, mem_union, mem_ofPred_eq]
  exact or_congr ⟨fun ⟨i, r⟩ => ⟨σ i, r⟩, fun ⟨i, r⟩ => ⟨σ.symm i, by simpa using r⟩⟩
    ⟨fun ⟨j, r⟩ => ⟨τ j, r⟩, fun ⟨j, r⟩ => ⟨τ.symm j, by simpa using r⟩⟩

/-- Renumbering keeps the word of a diagram. -/
theorem isMorseWord_renumbered {W : List (Slab RibbonCat.sig)} (h : T.toTangleB.IsMorseWord W) :
    (renumbered T σ τ).toTangleB.IsMorseWord W := by
  have h' := IsWordIn.of_orientedCarrier (S := (renumbered T σ τ).toTangleB) (d := 0) h le_rfl
    le_rfl fun p v _ _ => by
      rw [orientedCarrier_renumbered, show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero]
  rw [zero_add, add_zero] at h'
  exact h'

/-- Renumbering keeps the words on the two lines. -/
theorem faceWord_renumbered (top : Bool) :
    (renumbered T σ τ).toTangleB.faceWord top = T.toTangleB.faceWord top := by
  classical
  unfold faceWord
  congr 2
  ext p
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, b⟩, h, rfl⟩
    exact ⟨(σ i, b), h, rfl⟩
  · rintro ⟨⟨i, b⟩, h, rfl⟩
    refine ⟨(σ.symm i, b), ?_, ?_⟩
    · simpa [IsTopEnd, endPoint, renumbered] using h
    · simp only [endPoint, endSign, renumbered, IsTopEnd, Equiv.apply_symm_apply]
      congr

/-- **Isotopies with free ends that keep the numbers.** If `T` is isotopic to `S` with free ends,
a renumbering of `T` is carried to `S`, every component to the one with the same number. -/
theorem exists_numbered_of_freeEndIsotopic {S : FramedTangleB a c} (h : T.FreeEndIsotopic S) :
    ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) (T₁ : FramedTangleB a c),
      (renumbered T σ τ).IsRescaling T₁ ∧ ∃ F : ℝ → FramedTangleB a c,
        FramedTangleB.IsSmoothFamily F ∧ IsNumberedReparam T₁ (F 0) ∧
          IsNumberedReparam (F 1) S := by
  obtain ⟨T₁, ⟨f, g, ⟨hf, hg, hf0, hfw, hg0, hgh, ha, hc⟩, hfa, hfc⟩, F, ⟨⟨hw, hh, hA, hC⟩, hFa,
    hFc⟩, ⟨σ₀, τ₀, φ₀, ψ₀, ⟨hw₀, hh₀, hp₀, hq₀⟩, hr₀, hs₀⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, ⟨hw₁, hh₁, hp₁, hq₁⟩, hr₁, hs₁⟩⟩ := h
  let σ : Equiv.Perm (Fin a) := σ₁.symm.trans σ₀.symm
  let τ : Equiv.Perm (Fin c) := τ₁.symm.trans τ₀.symm
  refine ⟨σ, τ, renumbered T₁ σ τ, ⟨f, g,
    ⟨hf, hg, hf0, hfw, hg0, hgh, fun i => ha (σ i), fun j => hc (τ j)⟩, fun i => hfa (σ i),
      fun j => hfc (τ j)⟩, fun s => renumbered (F s) σ₁.symm τ₁.symm,
    ⟨⟨hw, hh, fun i => hA _, fun j => hC _⟩, fun i => hFa _, fun j => hFc _⟩,
    ⟨fun i => φ₀ (σ i), fun j => ψ₀ (τ j), ⟨hw₀, hh₀, fun i => ⟨(hp₀ _).1, (hp₀ _).2.1,
        (hp₀ _).2.2.1, fun t ht => ?_⟩, fun j => ⟨(hq₀ _).1, (hq₀ _).2.1, fun t => ?_⟩⟩,
      fun i t ht => ?_, fun j t => ?_⟩,
    ⟨fun i => φ₁ (σ₁.symm i), fun j => ψ₁ (τ₁.symm j), ⟨hw₁, hh₁, fun i => ⟨(hp₁ _).1,
        (hp₁ _).2.1, (hp₁ _).2.2.1, fun t ht => ?_⟩, fun j => ⟨(hq₁ _).1, (hq₁ _).2.1,
        fun t => ?_⟩⟩, fun i t ht => ?_, fun j t => ?_⟩⟩
  · simpa [renumbered, σ] using (hp₀ (σ i)).2.2.2 t ht
  · simpa [renumbered, τ] using (hq₀ (τ j)).2.2 t
  · simpa [renumbered, σ] using hr₀ (σ i) t ht
  · simpa [renumbered, τ] using hs₀ (τ j) t
  · simpa [renumbered] using (hp₁ (σ₁.symm i)).2.2.2 t ht
  · simpa [renumbered] using (hq₁ (τ₁.symm j)).2.2 t
  · simpa [renumbered] using hr₁ (σ₁.symm i) t ht
  · simpa [renumbered] using hs₁ (τ₁.symm j) t

end FiniteTypeFoundations

end
