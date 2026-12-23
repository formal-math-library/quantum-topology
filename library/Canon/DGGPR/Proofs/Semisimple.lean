/-
The TQFT over a semisimple category.
-/
import Canon.DGGPR.AdmissibleCobordism
import Canon.DGGPR.Proofs.Operations
import Canon.DefectTQFT.Proofs.RT.Existence
import Canon.DefectTQFT.Proofs.RT.Surgery.RenormalizedGraph

/-!
# The TQFT over a semisimple category

Over a semisimple category every decorated cobordism is admissible, and the TQFT is that of Reshetikhin
and Turaev: its renormalised invariants are their invariants.

## Main results

* `DGGPR.exists_admissibleCobordism_operations`: identities, composites and disjoint unions.
* `DGGPR.exists_tqft_of_isModular`: the functor on all decorated cobordisms.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB

noncomputable section

universe v u

namespace DGGPR

/-- **The morphisms of the admissible cobordism category have identities, composites and disjoint
unions.** -/
theorem exists_admissibleCobordism_operations {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] :
    (∀ S : DecoratedSurface C, ∃ X : DecoratedCobordism S S, X.IsAdmissibleCobordism ∧
        X.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _)) ∧
      (∀ {S S' S'' : DecoratedSurface C} (M : DecoratedCobordism S S')
        (M' : DecoratedCobordism S' S''), M.IsAdmissibleCobordism → M'.IsAdmissibleCobordism →
          ∃ X : DecoratedCobordism S S'', X.IsAdmissibleCobordism ∧ M.IsGluing M' X) ∧
      ∀ {S S' T T' : DecoratedSurface C} (M : DecoratedCobordism S S')
        (M' : DecoratedCobordism T T'), M.IsAdmissibleCobordism → M'.IsAdmissibleCobordism →
          ∃ X : DecoratedCobordism (S.sum T) (S'.sum T'),
            X.IsAdmissibleCobordism ∧ M.IsDisjointUnion M' X :=
  ⟨fun S =>
    let ⟨X, h, hX⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
    ⟨X, .inr h, hX⟩,
  fun M M' hM hM' =>
    let ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M M'
    ⟨X, hM.elim .inl fun h => hM'.imp_right fun h' => hX.isAdmissible h h', hX⟩,
  fun M M' hM hM' =>
    let ⟨X, hA, hX⟩ := DecoratedCobordism.exists_isDisjointUnion M M'
    ⟨X, hM.elim .inl fun h => hM'.imp_right fun h' => hA h h', hX⟩⟩

/-- A functor on all decorated cobordisms with finite-dimensional spaces, with values in these. -/
theorem isGraphFunctor_fgModuleCat {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {k : Type v} [Field k] {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {η : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty} (h : IsGraphFunctor obj map μ η)
    (hfin : ∀ S, Module.Finite k (obj S)) :
    IsGraphFunctor (V := FGModuleCat.{v} k) (fun S => ⟨obj S, hfin S⟩)
      (fun M => ObjectProperty.homMk (map M)) (fun S T => ObjectProperty.isoMk _ (μ S T))
      (ObjectProperty.isoMk _ η) where
  map_comp M N X hX := ObjectProperty.hom_ext _ (h.map_comp M N X hX)
  μ_natural M N X hX := ObjectProperty.hom_ext _ (h.μ_natural M N X hX)
  map_congr M N e := ObjectProperty.hom_ext _ (h.map_congr M N e)
  map_id S I hI := ObjectProperty.hom_ext _ (h.map_id S I hI)
  associativity S T U A hA := ObjectProperty.hom_ext _ (h.associativity S T U A hA)
  left_unitality S A hA := ObjectProperty.hom_ext _ (h.left_unitality S A hA)
  right_unitality S A hA := ObjectProperty.hom_ext _ (h.right_unitality S A hA)
  braided S T A hA := ObjectProperty.hom_ext _ (h.braided S T A hA)

/-- **The TQFT over a modular category in the sense of Turaev.**  It is defined on all decorated
cobordisms, and it has the renormalised invariants and the Reshetikhin–Turaev invariants as its
values. -/
theorem exists_tqft_of_isModular {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hmod : TensorCat.IsModular k θ) (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
    (hproj : ∀ X : C, Projective X) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    {hF : TensorCat.IsDualCoend (𝟭 C) F i} {w : F ⊗ F ⟶ 𝟙_ C}
    (hw : TensorCat.IsLeftCoendPairing F i w) (hnd : TensorCat.IsNondegeneratePairing w)
    {m : F ⊗ F ⟶ F} (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) {ε : F ⟶ 𝟙_ C}
    (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    {Λ : 𝟙_ C ⟶ F} (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hN : ∀ (P : C) (p : P ⟶ 𝟙_ C) (hp : IsUniversalProjectiveCover p) (L : P ⟶ P),
      i P ≫ (λ_ F).inv ≫ (Λ ▷ F) ≫ w = (L ▷ (ᘁP : C)) ≫ ε_ (ᘁP : C) P →
        t ⟨P, hp.projective⟩ L = dp * dm) {D : k} (hD : D ^ 2 = dp * dm) :
    ∃ (obj : DecoratedSurface C → FGModuleCat.{v} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
      (u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty), IsGraphFunctor obj map μ u ∧
      ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
        ConnectedSpace X.toBordismB.carrier →
          ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
            (∀ (V : C) (z : k), Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z →
              u.hom ≫ map X ≫ u.inv = ((D / dm) ^ X.weight * z) • 𝟙 (𝟙_ (FGModuleCat.{v} k))) ∧
            ∃ z : k, ReshetikhinTuraev.IsGraphInvariant k θ
              (D / dm * TensorCat.gaussSum k θ (-1)) T X.weight z ∧
                u.hom ≫ map X ≫ u.inv = z • 𝟙 (𝟙_ (FGModuleCat.{v} k)) := by
  obtain ⟨hD₀, hR⟩ := DefectTQFT.RT.isGraphInvariant_of_isRenormalizedValueAt hmod hC h1 hu hproj hw
    hnd hm hε hθF hΛ hΛi hdp hdm ht hN hD
  have hg : TensorCat.gaussSum k θ (-1) ≠ 0 := fun h => by
    obtain ⟨d⟩ := DefectTQFT.RT.nonempty_surgeryData k hmod
    exact d.hd0 (by rw [← d.hd, h, mul_zero])
  obtain ⟨obj, map, μ, u, h, hfin⟩ := DefectTQFT.RT.exists_isGraphTQFT hmod hD₀
  refine ⟨_, _, _, _, isGraphFunctor_fgModuleCat h.1 hfin, fun X hX => ?_⟩
  obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := h.2.2 X hX
  refine ⟨T, hT, fun V z' hz' => ObjectProperty.hom_ext _ ?_, z, hz,
    ObjectProperty.hom_ext _ (hval z hz)⟩
  have h2 := hval _ (SkeinStructure.IsGraphInvariant.iff_weightless.2 ⟨z', hR hz', rfl⟩)
  rw [ReshetikhinTuraev.anomalyFactor, mul_div_cancel_right₀ _ hg] at h2
  exact h2

end DGGPR

end
