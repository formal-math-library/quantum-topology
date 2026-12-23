import Canon.CategoryTheory.Presentable.DGCategory.E2Algebra.PointHochschild
import Canon.Lemmas.ComplementaryLemmas.DGModule.DerivedExtension
import Canon.Lemmas.ComplementaryLemmas.DGModule.HomologyAction
import Canon.Lemmas.SatakeTheory.ForgetfulFunctor.Values

/-!
# Tests for ind-coherent sheaves on the group scheme of a point

* The vectors have degree `-2` in `Sym(V[-2])`.
* On a differential graded module the functor of `f` restricts the scalars: a vector `v` acts on the
  value as `f v` acted before.
* This determines the functor, up to equivalence.
* The functor is right adjoint to extension of scalars.
* The functor of the identity is the identity, and the functor of a composite is the composite.
* The functor of the map zero is not the identity.
-/

namespace ComplementaryLemmas.PointHochschildSanity

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry AlgebraicGeometry
  CobordismGeneral.Localisation

variable {k V₁ V₂ V₃ : Type u} [CommRing k] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂]
  [Module k V₂] [AddCommGroup V₃] [Module k V₃]

/-- A vector has homological degree `-2`. -/
theorem ι_mem_deg (v : V₁) : SymmetricAlgebra.ι k V₁ v ∈ (shiftedSym k V₁).deg (-2) :=
  ι_mem_shiftedSymDegree v

/-- The derived module of a differential graded module. -/
noncomputable abbrev toObject {A : DGAlgCat.{u} k} (M : DGModule A) : (derivedModules A) _⦋0⦌ :=
  (toDerivedModules A).app (op ⦋0⦌) (ComposableArrows.mk₀ M)

/-- The value of the functor of `f` at a differential graded module. -/
theorem pointHochschildShriek_app (f : V₁ →ₗ[k] V₂) (M : DGModule (shiftedSym k V₂)) :
    (pointHochschildShriek f).app (op ⦋0⦌) (toObject M) =
      toObject (M.restrictScalars (pointHochschildMap f)) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (toDerivedModules_derivedRestriction (pointHochschildMap f)) (op ⦋0⦌)) _).trans ?_
  exact congrArg ((toDerivedModules _).app _) (nerveMap_app_mk₀ _ _)

/-- On the value the vector `v` acts as `f v`. -/
theorem ι_smul_restrictScalars (f : V₁ →ₗ[k] V₂) (M : DGModule (shiftedSym k V₂)) (v : V₁)
    (x : (M.restrictScalars (pointHochschildMap f)).carrier) :
    (show (shiftedSym k V₁).carrier from SymmetricAlgebra.ι k V₁ v) • x =
      (show M.carrier from (show (shiftedSym k V₂).carrier from SymmetricAlgebra.ι k V₂ (f v)) •
        (show M.carrier from x)) :=
  congrArg (fun a : (shiftedSym k V₂).carrier => a • (show M.carrier from x))
    (SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ι k V₂ ∘ₗ f) v)

/-- A quasi-isomorphism is an equivalence of modules. -/
theorem isInvertibleEdge_toDerivedModules {A : DGAlgCat.{u} k} {M N : DGModule A} (f : M ⟶ N)
    (hf : DGModule.quasiIsomorphisms A f) : (derivedModules A).IsInvertibleEdge
      ((toDerivedModules A).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  isInvertibleEdge_unit (W := {e | nerveEdges (DGModule.quasiIsomorphisms A) e}) hf

/-- The infinity-category of modules is the localization at the quasi-isomorphisms. -/
theorem isLocalization_toDerivedModules (A : DGAlgCat.{u} k) :
    IsLocalization (toDerivedModules A) {e | nerveEdges (DGModule.quasiIsomorphisms A) e} :=
  isLocalization_unit _

/-- Functors of modules are equivalent when they are on differential graded modules. -/
theorem areNaturallyEquivalent_of_comp {A B : DGAlgCat.{u} k}
    {F G : derivedModules A ⟶ derivedModules B}
    (h : AreNaturallyEquivalent (toDerivedModules A ≫ F) (toDerivedModules A ≫ G)) :
    AreNaturallyEquivalent F G := by
  have := (isLocalization_toDerivedModules A).1
  have := (isLocalization_toDerivedModules B).1
  exact areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp
    (isLocalizationAt_mem_of_isLocalization (isLocalization_toDerivedModules A)) inferInstance
      (natEquiv_of_areNaturallyEquivalent h))

/-- **The functor is determined** by its values on differential graded modules. -/
theorem areNaturallyEquivalent_pointHochschildShriek (f : V₁ →ₗ[k] V₂)
    {G : derivedModules (shiftedSym k V₂) ⟶ derivedModules (shiftedSym k V₁)}
    (h : AreNaturallyEquivalent (toDerivedModules _ ≫ G)
      (nerveMap (DGModule.restrictFunctor (pointHochschildMap f)) ≫ toDerivedModules _)) :
    AreNaturallyEquivalent G (pointHochschildShriek f) :=
  areNaturallyEquivalent_of_comp
    (toDerivedModules_derivedRestriction (pointHochschildMap f) ▸ h)

/-- The infinity-category of modules, as a quasicategory. -/
noncomputable abbrev modulesQCat (A : DGAlgCat.{u} k) : SSet.QCat.{u + 1} :=
  ⟨derivedModules A, (isLocalization_toDerivedModules A).1⟩

/-- **The functor is right adjoint** to extension of scalars, which tensors with `Sym(V₂[-2])` a
semifree resolution over `Sym(V₁[-2])`. -/
theorem exists_adjunction_pointHochschildShriek (f : V₁ →ₗ[k] V₂) :
    ∃ L : modulesQCat (shiftedSym k V₁) ⟶ modulesQCat (shiftedSym k V₂),
      AreNaturallyEquivalent (toDerivedModules _ ≫ L.hom)
        (nerveMap (derivedExtension (pointHochschildMap f)) ≫ toDerivedModules _) ∧
          Nonempty (InfinityCat.Adjunction L (ObjectProperty.homMk (pointHochschildShriek f))) := by
  have h (A : DGAlgCat.{u} k) : IsLocalizationAt (nerveEdges (DGModule.quasiIsomorphisms A))
      (toDerivedModules A) :=
    have := (isLocalization_toDerivedModules A).1
    isLocalizationAt_mem_of_isLocalization (isLocalization_toDerivedModules A)
  let i (A : DGAlgCat.{u} k) : nerveQCat (DGModule A) ⟶ modulesQCat A :=
    ObjectProperty.homMk (toDerivedModules A)
  refine exists_adjunction_restriction (pointHochschildMap f) (i := i _) (j := i _) (h _) (h _) ?_
  exact toDerivedModules_derivedRestriction (pointHochschildMap f) ▸ areNaturallyEquivalent_refl _

/-- An isomorphism of dg modules is a quasi-isomorphism. -/
theorem quasiIsomorphisms_of_isIso {A : DGAlgCat.{u} k} {M N : DGModule A} (f : M ⟶ N) [IsIso f] :
    DGModule.quasiIsomorphisms A f := by
  have h₁ (x : M.carrier) : (inv f).toLinearMap (f.toLinearMap x) = x :=
    congrArg (fun g : M ⟶ M => g.toLinearMap x) (IsIso.hom_inv_id f)
  have h₂ (y : N.carrier) : f.toLinearMap ((inv f).toLinearMap y) = y :=
    congrArg (fun g : N ⟶ N => g.toLinearMap y) (IsIso.inv_hom_id f)
  refine fun n => ⟨fun y hy => ⟨_, DGModule.map_mem_cycles (inv f) hy, ?_⟩, fun x _ hx => ?_⟩
  · rw [h₂, sub_self]
    exact zero_mem _
  · exact h₁ x ▸ DGModule.map_mem_boundaries (inv f) hx

/-- Isomorphic functors of dg modules give equivalent maps to the infinity-category of modules. -/
theorem areNaturallyEquivalent_of_iso {A B : DGAlgCat.{u} k} {F G : DGModule A ⥤ DGModule B}
    (e : F ≅ G) : AreNaturallyEquivalent (nerveMap F ≫ toDerivedModules B)
      (nerveMap G ≫ toDerivedModules B) := by
  have := (isLocalization_toDerivedModules B).1
  exact areNaturallyEquivalent_of_natEquiv (natEquiv_nerveMap_comp_of_app
    (isLocalizationAt_mem_of_isLocalization (isLocalization_toDerivedModules B)).1 e.hom
      fun M => quasiIsomorphisms_of_isIso _)

/-- The functor of the identity is the identity. -/
theorem pointHochschildShriek_id :
    AreNaturallyEquivalent (pointHochschildShriek (LinearMap.id : V₁ →ₗ[k] V₁)) (𝟙 _) := by
  have e : pointHochschildMap (LinearMap.id : V₁ →ₗ[k] V₁) = 𝟙 _ :=
    DGAlgCat.Hom.ext (SymmetricAlgebra.algHom_ext (LinearMap.ext fun v =>
      SymmetricAlgebra.lift_ι_apply _ v))
  refine areNaturallyEquivalent_of_comp ?_
  rw [pointHochschildShriek, toDerivedModules_derivedRestriction, e, Category.comp_id]
  exact areNaturallyEquivalent_of_iso (F := DGModule.restrictFunctor (𝟙 _)) (G := 𝟭 _) (Iso.refl _)

/-- The functor of a composite is the composite of the functors. -/
theorem pointHochschildShriek_comp (f : V₁ →ₗ[k] V₂) (g : V₂ →ₗ[k] V₃) :
    AreNaturallyEquivalent (pointHochschildShriek (g ∘ₗ f))
      (pointHochschildShriek g ≫ pointHochschildShriek f) := by
  have e : pointHochschildMap (g ∘ₗ f) = pointHochschildMap f ≫ pointHochschildMap g := by
    refine DGAlgCat.Hom.ext (SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => ?_))
    refine (SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ι k V₃ ∘ₗ g ∘ₗ f) v).trans ?_
    refine Eq.trans ?_ (congrArg (pointHochschildMap g).toAlgHom
      (SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ι k V₂ ∘ₗ f) v)).symm
    exact (SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ι k V₃ ∘ₗ g) (f v)).symm
  refine areNaturallyEquivalent_of_comp ?_
  rw [pointHochschildShriek, pointHochschildShriek, pointHochschildShriek,
    toDerivedModules_derivedRestriction, e, ← Category.assoc, toDerivedModules_derivedRestriction,
    Category.assoc, toDerivedModules_derivedRestriction]
  exact areNaturallyEquivalent_of_iso (F := DGModule.restrictFunctor (_ ≫ _))
    (G := DGModule.restrictFunctor (pointHochschildMap g) ⋙
      DGModule.restrictFunctor (pointHochschildMap f)) (Iso.refl _)

/-- **The functor of the map zero is not the identity**: on its values all vectors act as zero. -/
theorem not_areNaturallyEquivalent_zero :
    ¬ AreNaturallyEquivalent (pointHochschildShriek (0 : ℚ →ₗ[ℚ] ℚ)) (𝟙 _) := by
  intro h
  let A := shiftedSym ℚ ℚ
  let M := DGModule.self A
  let N := M.restrictScalars (pointHochschildMap (0 : ℚ →ₗ[ℚ] ℚ))
  have := (isLocalization_toDerivedModules A).1
  let x : A.carrier := SymmetricAlgebra.ι ℚ ℚ 1
  have hx : x ∈ A.deg (-2) := ι_mem_deg 1
  have h₁ := vertexIso_app_of_areNaturallyEquivalent h (toObject M)
  rw [pointHochschildShriek_app] at h₁
  obtain ⟨e⟩ := SatakeTheory.nonempty_iso_of_isLocalization (isLocalization_toDerivedModules A) h₁
    (H := homologyMulFunctor hx rfl 0) fun _ _ f hf => isIso_homologyMulFunctor_map hx rfl hf 0
  have hN (c : N.homology 0) : homologyMul hx rfl N 0 c = 0 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
    have hy : x • (show N.carrier from y.1) = (0 : N.carrier) := by
      refine (ι_smul_restrictScalars 0 M 1 y.1).trans ?_
      rw [LinearMap.zero_apply, map_zero]
      exact zero_smul A.carrier (show M.carrier from y.1)
    exact (homologyMul_mk_eq_zero hx rfl y).2 (hy ▸ zero_mem _)
  have hM (c : M.homology 0) : homologyMul hx rfl M 0 c = 0 :=
    (ConcreteCategory.bijective_of_isIso e.inv.right).1
      (((ConcreteCategory.congr_hom (Arrow.w e.inv) c).symm.trans (hN _)).trans (map_zero _).symm)
  have h1 : (1 : A.carrier) ∈ M.cycles 0 := ⟨SetLike.one_mem_graded A.deg, rfl⟩
  obtain ⟨z, -, hz⟩ := (homologyMul_mk_eq_zero (M := M) hx rfl ⟨_, h1⟩).1 (hM _)
  have h0 : SymmetricAlgebra.ι ℚ ℚ 1 = 0 := (mul_one x).symm.trans hz.symm
  have h' := congrArg (SymmetricAlgebra.lift LinearMap.id) h0
  rw [SymmetricAlgebra.lift_ι_apply, map_zero] at h'
  exact one_ne_zero h'

end ComplementaryLemmas.PointHochschildSanity
