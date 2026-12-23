/-
The universal construction from the renormalised Lyubashenko invariant.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.Exists
import Canon.Lemmas.DGGPR.LawsHold
import Canon.DGGPR.Proofs.ScalarsAndTrace
import Canon.DGGPR.Proofs.Universal.Theory
import Canon.Lyubashenko.RenormalizedInvariant.Proofs

/-!
# The universal construction from the renormalised invariant

The closed invariant of the renormalised Lyubashenko invariant is multiplicative, so the
universal construction gives an admissible TQFT as soon as every surface has finitely many
fillings that span beside every surface.

## Main results

* `DGGPR.exists_coendPairingData`: the coend exists with its pairing, product, counit and twist.
* `DGGPR.exists_tqft_of_spanning`: the TQFT, from spanning.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB DGGPR.Universal

noncomputable section

universe v

namespace DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

/-- The coend of a finite tensor category exists with its pairing, product, counit and twist. -/
theorem exists_coendPairingData (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (θ : 𝟭 C ≅ 𝟭 C) :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (hF : TensorCat.IsDualCoend (𝟭 C) F i)
        (w : F ⊗ F ⟶ 𝟙_ C) (m : F ⊗ F ⟶ F) (ε : F ⟶ 𝟙_ C) (θF : F ≅ F),
      TensorCat.IsLeftCoendPairing F i w ∧ TensorCat.IsDualCoendMul (𝟭 C) hF m ∧
        TensorCat.IsCoendCounit (𝟭 C) F i ε ∧
        ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X := by
  obtain ⟨F, i, w, hw⟩ := Lyubashenko.exists_isLeftCoendPairing hC h1
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  obtain ⟨m, hm⟩ := hw.1.exists_isDualCoendMul
  obtain ⟨ε, hε⟩ := hw.1.exists_isCoendCounit
  obtain ⟨N, hN, -⟩ := hw.1.exists_twistAuto θ
  exact ⟨F, i, hw.1, w, m, ε, N, hw, hm, hε, hN⟩

/-- **The TQFT of the renormalised invariant, from spanning.** If for the closed invariant every
surface has finitely many fillings that span beside every surface, the universal construction
gives an admissible TQFT extending it. -/
theorem exists_tqft_of_spanning (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C)) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    {m : F ⊗ F ⟶ F} (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) {D : k} (hD : D ^ 2 = dp * dm)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hspanning : ∀ Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty → k,
      (∀ (M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty), M.IsAdmissible → N.IsAdmissible → M.IsGluing N X →
          Z X = Z M * Z N) →
      ∀ hcongr : (∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' →
          Z X = Z X'),
      (∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty), X.IsAdmissible → ConnectedSpace X.toBordismB.carrier →
          ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
            (∀ e ∈ T.strands, Projective e.2.2.2 → ∃ z,
              Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T e.2.2.2 z) ∧
            ∀ (V : C) (z : k), Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z →
              Z X = (D / dm) ^ X.weight * z) →
      (∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        DecoratedSurface.empty, Z X = (D / dm) ^ X.weight *
          ∏ᶠ U ∈ ClosedInvariant.components X,
            ClosedInvariant.partValue θ hF Λ t D (D / dm) X U) →
      ∀ S : Cob (cobordismLaws C), ∃ (n : ℕ) (g : Fin n → (𝟙_ (Cob (cobordismLaws C)) ⟶ S)),
        SpansBeside (value hcongr) g) :
    ∃ (obj : DecoratedSurface C → FGModuleCat.{v} k)
      (map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
        M.IsAdmissible → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty),
      IsAdmissibleTQFT obj map μ u ∧ IsUniversalConstruction obj map u ∧
      ∀ (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
          DecoratedSurface.empty) (hX : X.IsAdmissible),
        ConnectedSpace X.toBordismB.carrier →
        ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation,
          X.HasClosedGraph T ∧
          (∀ e ∈ T.strands, Projective e.2.2.2 → ∃ z : k,
            Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T e.2.2.2 z) ∧
          ∀ (V : C) (z : k),
            Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z →
              u.hom ≫ map X hX ≫ u.inv =
                ((D / dm) ^ X.weight * z) • 𝟙 (𝟙_ (FGModuleCat.{v} k)) := by
  have hδ : D / dm ≠ 0 := div_ne_zero
    (fun h => hd (by rw [← hD, h, zero_pow two_ne_zero])) (right_ne_zero_of_mul hd)
  obtain ⟨Z, hcongr, hone, hmul, hclosed, hparts⟩ :=
    ClosedInvariant.exists_closedInvariant (θ := θ) (hF := hF) (Λ := Λ) (t := t) (D := D) hδ
      (fun N _ _ _ _ _ _ o T hT => ((Lyubashenko.renormalized_invariant_proved hC h1 hθ hu).2 hF hm
        hε hθF hΛ hΛi hdp hdm hd hD ht T hT).1)
      fun N _ _ _ _ _ _ o T hT => ((Lyubashenko.renormalized_invariant_proved hC h1 hθ hu).2 hF hm
        hε hθF hΛ hΛi hdp hdm hd hD ht T hT).2
  obtain ⟨obj, map, μ, u, hTQFT, huniv, hval⟩ :=
    exists_isAdmissibleTQFT (cobordismLaws C) hmul hone hcongr (hspanning Z hmul hcongr hclosed hparts)
  refine ⟨obj, map, μ, u, hTQFT, huniv, fun X hX hconn => ?_⟩
  obtain ⟨T, hT, hex, hz⟩ := hclosed X hX hconn
  exact ⟨T, hT, hex, fun V z h => by rw [hval X hX, hz V z h]⟩

end DGGPR

end
