/-
The non-semisimple TQFT from the finger, compression and neck steps.
-/
import Canon.DGGPR.Proofs.NormalisedTrace
import Canon.DGGPR.Proofs.Operations
import Canon.DGGPR.Proofs.Spanning.Setting

/-!
# The non-semisimple TQFT of De Renzi, Gainutdinov, Geer, Patureau-Mirand and Runkel

The integral, and the universal construction on the closed invariant of a modified trace, which is
monoidal once the finger, compression and neck steps hold for that invariant.

## Main results

* `DGGPR.exists_integral`: a factorizable category has a nonzero two-sided integral.
* `DGGPR.exists_tqft_of_steps`: the TQFT from the three steps for one invariant extension.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB DGGPR.Universal DGGPR.Spanning

noncomputable section

universe v

namespace DGGPR

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] (hC : TensorCat.IsFiniteTensorCategory k C)
  (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C)) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  (hF : TensorCat.IsDualCoend (𝟭 C) F i) {m : F ⊗ F ⟶ F}
  (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
  (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
  (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
  {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
  (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))

include hC h1 hθ hm hε in
/-- The coend of a factorizable finite ribbon category has a nonzero two-sided integral. -/
theorem exists_integral {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsLeftCoendPairing F i w)
    (hnd : TensorCat.IsNondegeneratePairing w) :
    ∃ Λ : 𝟙_ C ⟶ F, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ := by
  have := Lyubashenko.isTensor hC h1
  have := hC.2
  obtain ⟨a, ha⟩ := hC.2.abelian
  subst ha
  exact TensorCat.exists_twoSidedIntegral_of_isNondegeneratePairing k hθ hF hw.2 hnd hm
    fun X => by simpa using hε.2 X

include hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm in
/-- **The TQFT from the three steps.** When the finger, compression and neck steps hold for the
extensions of the renormalised invariant of `t` and `D`, the universal construction is a symmetric
monoidal functor extending it. -/
theorem exists_tqft_of_steps (hd : dp * dm ≠ 0) {D : k} (hD : D ^ 2 = dp * dm)
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (finger : ∀ Z, ∀ hZ : IsInvariantExtension θ hF Λ t D dm Z, ∀ S : DecoratedSurface C,
      ∃ (R : DecoratedSurface C) (g : (⟨R⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩),
        HasProjectivePoints R ∧ complexity R = complexity S ∧
          SpansBeside (value hZ.congr) fun _ : Unit => g)
    (compress : ∀ Z, ∀ hZ : IsInvariantExtension θ hF Λ t D dm Z, ∀ S : DecoratedSurface C,
      HasProjectivePoints S → betti S ≠ 0 → ∃ (n : ℕ) (R : Fin n → DecoratedSurface C)
        (G : ∀ a, (⟨R a⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩),
        SpansBeside (value hZ.congr) G ∧ ∀ a, complexity (R a) < complexity S)
    (neck : ∀ Z, ∀ hZ : IsInvariantExtension θ hF Λ t D dm Z, ∀ S : DecoratedSurface C,
      HasProjectivePoints S → betti S = 0 → Nonempty S.surface.carrier →
      ∃ (n : ℕ) (R : Fin n → DecoratedSurface C)
        (G : ∀ a, (⟨R a⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩),
        SpansBeside (value hZ.congr) G ∧ ∀ a, complexity (R a) < complexity S) :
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
                ((D / dm) ^ X.weight * z) • 𝟙 (𝟙_ (FGModuleCat.{v} k)) :=
  exists_tqft_of_spanning hC h1 hθ hu hF hm hε hθF hΛ hΛi hdp hdm hd hD ht
    fun Z hmul hcongr hclosed hparts S =>
      have hZ : IsInvariantExtension θ hF Λ t D dm Z := ⟨hcongr, hmul, hclosed, hparts⟩
      hZ.exists_spansBeside_unit (finger Z hZ) (compress Z hZ) (neck Z hZ) S

end DGGPR

end
