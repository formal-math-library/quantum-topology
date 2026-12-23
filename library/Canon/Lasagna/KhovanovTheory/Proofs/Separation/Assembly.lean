/-
The traces of -5₂ and P(3,-3,-8) have different skein lasagna modules, from the facts on cables.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.Factorisation
import Canon.Kirby.KnotTrace
import Canon.Knot.DoubleTwist
import Canon.Knot.Pretzel
import Canon.Lasagna.CabledHomology
import Canon.Lasagna.CabledHomology.Proofs.KhRTwo
import Canon.Lasagna.KhovanovTheory.Proofs.Existence
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Functional
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.KnotBounds
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Pretzel
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.SingleStrand
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.TopLines
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Transfer
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Tube
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.UnknotBounds
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Vanishing
import Canon.Lemmas.Kirby.ExoticTrace.Existence
import Canon.Lemmas.Kirby.ExoticTrace.TraceTopology.Basic
import Canon.Lemmas.Lasagna.Decomposition.ClassDegree

/-!
# The separation from its inputs

At a generator of the second homology, in bidegree `(0, -1)`, the part of the `(-1)`-trace of
`-5₂` is zero and that of the `(-1)`-trace of `P(3, -3, -8)` is not.  The first follows from the
vanishing two steps below the top line, the second from the survival of one strand of the unknot,
in whose trace the second trace is embedded.

## Main results

* `Lasagna.skeinModule_traces_fiveTwo_pretzel_nonisomorphic_of`: the statement from jointly
  injective dots, the saddle relation and the image of the core filling.
-/

open scoped Manifold ContDiff DirectSum
open Metric AlgebraicTopology CategoryTheory

noncomputable section

namespace Lasagna

/-- Isomorphisms of infinite cyclic groups take the elements of coordinate `±1` to such ones. -/
theorem eq_one_or_neg_one_of_equiv {M N : Type*} [AddCommGroup M] [AddCommGroup N] (a : M ≃+ ℤ)
    (b : N ≃+ ℤ) (φ : M ≃+ N) {x : N} (hx : b x = 1 ∨ b x = -1) :
    a (φ.symm x) = 1 ∨ a (φ.symm x) = -1 := by
  let ψ : ℤ ≃+ ℤ := (b.symm.trans φ.symm).trans a
  obtain ⟨n, hn⟩ := ψ.surjective 1
  have h1 : a (φ.symm x) = ψ (b x) := by simp [ψ]
  have h := map_zsmul ψ.toAddMonoidHom n 1
  rw [smul_eq_mul, mul_one, AddEquiv.coe_toAddMonoidHom, hn, smul_eq_mul] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h.symm with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
  rcases hx with hx | hx <;> simp [h1, hx, h']

/-- **The cabled homology of bidegree `(0, -1)` vanishes** below lines of height three. -/
theorem CabledHomology.gradedPiece_eq_bot {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {α : Fin 1 → ℤ} (hA : A.IsKhRTwo)
    (hfac : ∀ k, A.FactorsThroughSymmetricGroups T k) (hα : α 0 = 1 ∨ α 0 = -1)
    (h : A.IsTopLine T x α 3)
    (hone : ∀ k : Multiplicity α, cableSize k.1 = 1 → A.cableRow T k.1 0 = ⊥)
    (hcount : ∀ k : Multiplicity α, cableSize k.1 ≠ 1 →
      FiniteDimensional F (A.cableRow T k.1 (cableSize k.1 - 1)) ∧
        Module.finrank F (A.cableRow T k.1 (cableSize k.1 - 1)) + 1 ≤
          (cableSize k.1).toNat.choose 2) :
    CabledHomology.gradedPiece A T α (0, -1) = ⊥ := by
  rw [CabledHomology.gradedPiece_eq_iSup]
  refine iSup_eq_bot.2 fun k => ?_
  rw [Fin.sum_univ_one, show -1 + ((k.1.1 0 : ℤ) + k.1.2 0) = cableSize k.1 - 1 by
    rw [cableSize]; ring]
  by_cases h1 : cableSize k.1 = 1
  · rw [h1, sub_self, hone k h1, Submodule.map_bot]
  obtain ⟨hfin, hdim⟩ := hcount k h1
  rw [show cableSize k.1 - 1 = cableSize k.1 + 3 - 4 by ring] at hfin hdim ⊢
  refine eq_bot_iff.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (Submodule.mem_bot F).2 (h.cableClass_eq_zero hA hfac hα k h1 hdim hv)

/-- **The separation from its inputs.** -/
theorem skeinModule_traces_fiveTwo_pretzel_nonisomorphic_of
    (dots₁ : ∀ A : Theory.{0} ℚ 2, A.IsKhRTwo →
      ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K → ∀ T : Knot.Tube K,
      (T.corePair 0).sphereLinkingNumber 0 1 = -1 →
      ∀ α : Fin 1 → ℤ, (α 0 = 1 ∨ α 0 = -1) → ∀ x, A.IsDot x → ∀ k : Multiplicity α,
        ∀ u ∈ A.cableRow T k.1 (cableSize k.1 + 3 - 2),
          (∀ a : Strand k.1, A.strandDot T a x u = 0) → u = 0)
    (dots₂ : ∀ A : Theory.{0} ℚ 2, A.IsKhRTwo →
      ∀ T : Knot.Tube Knot.SphereTube.greatCircle,
      (T.corePair 0).sphereLinkingNumber 0 1 = -1 →
      ∀ x, A.IsDot x → ∀ k : Multiplicity fun _ : Fin 1 => (1 : ℤ),
        ∀ u ∈ A.cableRow T k.1 (cableSize k.1 + 1 - 2),
          (∀ a : Strand k.1, A.strandDot T a x u = 0) → u = 0)
    (saddle : ∀ A : Theory.{0} ℚ 2, A.IsKhRTwo →
      ∀ T : Knot.Tube Knot.SphereTube.greatCircle, ∀ x, A.IsDot x → HasSaddleRelation A T x)
    (coreImage : ∀ A : Theory.{0} ℚ 2, A.IsKhRTwo →
      ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K → ∀ T : Knot.Tube K,
      T.PreservesOrientation (Manifold.sphereOrientation 3) →
      (T.corePair 0).sphereLinkingNumber 0 1 = -1 →
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
        [IsManifold (𝓡∂ 4) ∞ X] (o₂ : Manifold.Orientation (𝓡∂ 4) X)
        (g₂ : EuclideanSpace ℝ (Fin 4) → X) (η₂ : Fin 1 → ℂ × ℂ → X),
      IsHandleMaps o₂ T g₂ η₂ →
      ∃ (T₁ : Knot.Tube Knot.SphereTube.greatCircle) (W : Type) (_ : TopologicalSpace W)
        (_ : T2Space W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
        (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
        (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 1 → ℂ × ℂ → W) (f : X → W),
        (T₁.corePair 0).sphereLinkingNumber 0 1 = -1 ∧ IsHandleMaps o T₁ g η ∧
        ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ f ((𝓡∂ 4).interior X) ∧
        Set.InjOn f ((𝓡∂ 4).interior X) ∧
        (∀ p ∈ (𝓡∂ 4).interior X, o₂.PreservesAt o f p) ∧
        (∀ p ∈ (𝓡∂ 4).interior X, (𝓡∂ 4).IsInteriorPoint (f p)) ∧
        ∀ u : A.space (cable T₁ (fun _ => 1, fun _ => 0)) (0, 0),
        ∃ (v : A.space (cable T (fun _ => 1, fun _ => 0)) (0, 0))
          (F : Filling o₂ (OrientedFramedLink.empty (𝓡∂ 4) X)
            (fun _ : Fin 1 => cable T (fun _ => 1, fun _ => 0)))
          (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
            (fun _ : Fin 1 => cable T (fun _ => 1, fun _ => 0)))
          (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
            (fun _ : Fin 1 => cable T₁ (fun _ => 1, fun _ => 0))),
          IsCoreFilling g₂ η₂ T F ∧ IsImageUnder f F.ball F.surface G.ball G.surface ∧
          IsCoreFilling g η T₁ C ∧
          (SkeinModule.mk ⟨1, fun _ => cable T (fun _ => 1, fun _ => 0), G, fun _ => (0, 0),
              fun _ => v⟩ : SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)) =
            SkeinModule.mk ⟨1, fun _ => cable T₁ (fun _ => 1, fun _ => 0), C, fun _ => (0, 0),
              fun _ => u⟩) :
    (∃ A : Theory.{0} ℚ 2, A.IsKhRTwo) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K) ∧
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K) ∧
    ∀ A : Theory.{0} ℚ 2, A.IsKhRTwo →
    ∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsDoubleTwist 2 (-3) K₁ → Knot.IsPretzel [3, -3, -8] K₂ →
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
        (o : Manifold.Orientation (𝓡∂ 4) X), Kirby.IsKnotTrace K₁ (-1) X o) ∧
      (∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
        (_ : ChartedSpace (EuclideanHalfSpace 4) X) (_ : IsManifold (𝓡∂ 4) ∞ X)
        (o : Manifold.Orientation (𝓡∂ 4) X), Kirby.IsKnotTrace K₂ (-1) X o) ∧
      ∀ (X₁ : Type) [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace (EuclideanHalfSpace 4) X₁]
        [IsManifold (𝓡∂ 4) ∞ X₁] (o₁ : Manifold.Orientation (𝓡∂ 4) X₁)
        (X₂ : Type) [TopologicalSpace X₂] [T2Space X₂] [ChartedSpace (EuclideanHalfSpace 4) X₂]
        [IsManifold (𝓡∂ 4) ∞ X₂] (o₂ : Manifold.Orientation (𝓡∂ 4) X₂),
        Kirby.IsKnotTrace K₁ (-1) X₁ o₁ → Kirby.IsKnotTrace K₂ (-1) X₂ o₂ →
          Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of X₁) ≃ₗ[ℤ] ℤ) ∧
          Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of X₂) ≃ₗ[ℤ] ℤ) ∧
          (iSupIndep (fun x : (singularHomologyB ℤ 2).obj (TopCat.of X₁) × (ℤ × ℤ) =>
              SkeinModule.classPiece o₁ A x.1 ⊓ SkeinModule.gradedPiece A o₁ _ x.2) ∧
            ⨆ x : (singularHomologyB ℤ 2).obj (TopCat.of X₁) × (ℤ × ℤ),
              SkeinModule.classPiece o₁ A x.1 ⊓ SkeinModule.gradedPiece A o₁ _ x.2 = ⊤) ∧
          (iSupIndep (fun x : (singularHomologyB ℤ 2).obj (TopCat.of X₂) × (ℤ × ℤ) =>
              SkeinModule.classPiece o₂ A x.1 ⊓ SkeinModule.gradedPiece A o₂ _ x.2) ∧
            ⨆ x : (singularHomologyB ℤ 2).obj (TopCat.of X₂) × (ℤ × ℤ),
              SkeinModule.classPiece o₂ A x.1 ⊓ SkeinModule.gradedPiece A o₂ _ x.2 = ⊤) ∧
          ¬ ∃ φ : (singularHomologyB ℤ 2).obj (TopCat.of X₁) ≃+
              (singularHomologyB ℤ 2).obj (TopCat.of X₂),
            ∀ α p, Nonempty
              ((SkeinModule.classPiece o₁ A α ⊓ SkeinModule.gradedPiece A o₁ _ p :
                  Submodule ℚ _) ≃ₗ[ℚ]
                (SkeinModule.classPiece o₂ A (φ α) ⊓ SkeinModule.gradedPiece A o₂ _ p :
                  Submodule ℚ _)) := by
  refine ⟨GlTwo.exists_isKhRTwo ℚ, Kirby.ExoticTrace.exists_isDoubleTwist_two_neg_three,
    Kirby.ExoticTrace.exists_isPretzel_three_neg_three_neg_eight,
    fun A hA K₁ K₂ hK₁ hK₂ => ⟨Kirby.ExoticTrace.exists_isKnotTrace K₁ (-1),
      Kirby.ExoticTrace.exists_isKnotTrace K₂ (-1),
      fun X₁ _ _ _ _ o₁ X₂ _ _ _ _ o₂ h₁ h₂ => ⟨h₁.nonempty_homologyTwo_linearEquiv,
        h₂.nonempty_homologyTwo_linearEquiv,
        ⟨SkeinModule.iSupIndep_classPiece_inf_gradedPiece,
          SkeinModule.iSup_classPiece_inf_gradedPiece⟩,
        ⟨SkeinModule.iSupIndep_classPiece_inf_gradedPiece,
          SkeinModule.iSup_classPiece_inf_gradedPiece⟩, ?_⟩⟩⟩
  rintro ⟨φ, hφ⟩
  -- the part of the second trace is not zero at a generator
  obtain ⟨T, W, _, _, _, _, _, o, g, η, f, hlk, hW, hf, hinj, hor, hint, himage⟩ :=
    exists_pretzel_class_of_coreImage coreImage A hA K₂ hK₂ X₂ o₂ h₂
  obtain ⟨x, hx, hmapU, hdotU, htube⟩ := hA.exists_topLine_unknot hlk
    (fun x hx k u hu => dots₂ A hA T hlk x hx (k.addPair 0) u
      (by show u ∈ A.cableRow T (addPair k.1 0) (cableSize (addPair k.1 0) + 1 - 2)
          rwa [cableSize_addPair, show cableSize k.1 + 2 + 1 - 2 = cableSize k.1 + 1 by ring]))
    (fun x hx k hk a => hA.exists_dot_ne_zero_unknot isotopic_greatCircle_unknot hlk (Or.inl rfl) k
      hk (fun u hu => dots₂ A hA T hlk x hx k u
        (by rwa [hk, show (1 : ℤ) + 1 - 2 = 1 - 1 by norm_num])) a)
    fun x hx l => (saddle A hA T x hx).tubeRelation l.1
  have hbU := hA.cableRow_bounds_unknot (T := T) isotopic_greatCircle_unknot hlk
    (α := fun _ => 1) (Or.inl rfl)
  have hline : A.IsTopLine T x (fun _ => 1) 1 :=
    ⟨fun k => (hbU k).1, fun k => (hbU k).2.1, fun k => (hbU k).2.2, hmapU, hdotU⟩
  let k₀ : Multiplicity fun _ : Fin 1 => (1 : ℤ) := ⟨(fun _ => 1, fun _ => 0), fun _ => by simp⟩
  let a₀ : Strand k₀.1 := ⟨0, Sum.inl 0⟩
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hline.exists_dot_ne_zero k₀ (by simp [k₀, cableSize]) a₀
  have hne := CabledHomology.cableClass_ne_zero hA hx (fun c => hA.factorsThroughSymmetricGroups T c)
    (Or.inl rfl) hline htube (k₀ := k₀) (by simp [k₀, cableSize]) a₀
    (LinearMap.mem_range_self _ u) hu
  rw [CabledHomology.cableClass_lof] at hne
  obtain ⟨κW, -, ΨW, hr, hg, hc⟩ := hW.exists_isHandleCoordinates_equiv_of_isKhRTwo hA
  obtain ⟨e, hgr, hev⟩ := exists_equiv_classPiece ΨW κW hr hg fun _ => 1
  have he := fun c hc' d v F hF => (hev _).trans (hc c _ hc' d v F hF)
  obtain ⟨F₂, z, κ₂, G, C, hz, hzgen, hG, hC, hGC⟩ := himage u
  have hnz := classPiece_inf_gradedPiece_ne_bot e hgr he hf hinj hor hint (c := k₀) hz hG hC hGC
    hne
  rw [show ((0 : ℤ), (0 : ℤ) - ∑ i, ((k₀.1.1 i : ℤ) + k₀.1.2 i)) = (0, -1) by simp [k₀]] at hnz
  -- and that of the first is zero at every generator
  obtain ⟨hsm, T₁, hlk₁, φ₁, g₁, η₁, hdata⟩ := h₁
  have hW₁ : IsHandleMaps o₁ T₁ g₁ η₁ := ⟨φ₁, hdata⟩
  obtain ⟨κ, -, Ψ₁, hr₁, hg₁, -⟩ := hW₁.exists_isHandleCoordinates_equiv_of_isKhRTwo hA
  obtain ⟨α, hα⟩ : ∃ α, κ.symm α = φ.symm z := ⟨_, κ.symm_apply_apply _⟩
  have hα' : α 0 = 1 ∨ α 0 = -1 := by
    have h := eq_one_or_neg_one_of_equiv
      (κ.toAddEquiv.trans (AddEquiv.piUnique fun _ : Fin 1 => ℤ)) κ₂.toAddEquiv φ hzgen
    simpa [← hα] using h
  obtain ⟨e₁, hgr₁, -⟩ := exists_equiv_classPiece Ψ₁ κ hr₁ hg₁ α
  obtain ⟨x₁, hmap, hdot⟩ := hA.exists_topLine_doubleTwist hK₁ (hlk₁ 0) hα'
    (fun x hx k u hu => dots₁ A hA K₁ hK₁ T₁ (hlk₁ 0) α hα' x hx (k.addPair 0) u
      (by show u ∈ A.cableRow T₁ (addPair k.1 0) (cableSize (addPair k.1 0) + 3 - 2)
          rwa [cableSize_addPair, show cableSize k.1 + 2 + 3 - 2 = cableSize k.1 + 3 by ring]))
    (fun x hx k hk a => hA.exists_dot_ne_zero_doubleTwist hK₁ (hlk₁ 0) hα' k hk
      (fun u hu => dots₁ A hA K₁ hK₁ T₁ (hlk₁ 0) α hα' x hx k u
        (by rwa [hk, show (1 : ℤ) + 3 - 2 = 3 - 1 by norm_num])) a)
  have hline₁ : A.IsTopLine T₁ x₁ α 3 :=
    ⟨fun k => (hA.cableRow_bounds_doubleTwist hK₁ (hlk₁ 0) hα' k).1,
      fun k => (hA.cableRow_bounds_doubleTwist hK₁ (hlk₁ 0) hα' k).2.1,
      fun k => (hA.cableRow_bounds_doubleTwist hK₁ (hlk₁ 0) hα' k).2.2, hmap, hdot⟩
  have hone := hA.cableRow_zero_eq_bot_doubleTwist hK₁ (hlk₁ 0) hα'
  have hcount : ∀ k : Multiplicity α, cableSize k.1 ≠ 1 → _ := fun k hk =>
    hA.finrank_cableRow_add_one_le_choose_doubleTwist hK₁ (hlk₁ 0) hα' k (by
      rcases cableSize_eq_one_or hα' k with h | ⟨k', rfl⟩
      · exact absurd h hk
      · show 3 ≤ cableSize (addPair k'.1 0)
        have h1 := cableSize_eq_one_or hα' k'
        have h0 : 1 ≤ cableSize k'.1 := by
          have := k'.2 0
          simp only [cableSize]
          rcases hα' with h | h <;> omega
        rw [cableSize_addPair]
        omega)
  have hzero : SkeinModule.classPiece o₁ A (φ.symm z) ⊓ SkeinModule.gradedPiece A o₁
      (OrientedFramedLink.empty (𝓡∂ 4) X₁) (0, -1) = ⊥ := by
    rw [← hα, ← hgr₁, CabledHomology.gradedPiece_eq_bot hA
      (fun c => hA.factorsThroughSymmetricGroups T₁ c) hα' hline₁ hone hcount, Submodule.map_bot]
  obtain ⟨Ψ⟩ := hφ (φ.symm z) (0, -1)
  refine hnz (eq_bot_iff.2 fun y hy => (Submodule.mem_bot ℚ).2 ?_)
  rw [φ.apply_symm_apply] at Ψ
  have h0 : (Ψ.symm ⟨y, hy⟩ : SkeinModule A o₁ _) = 0 :=
    (Submodule.eq_bot_iff _).1 hzero _ (Ψ.symm ⟨y, hy⟩).2
  simpa using Ψ.symm.map_eq_zero_iff.1 (Subtype.ext h0)

end Lasagna

end
