import Canon.Lemmas.Algebra.Homology.SemifreeResolutionFunctor
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylBasis
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylComplexImage
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement

/-!
# Resolving complexes of Weyl modules by connections on the line

The Weyl algebra is free over `k[x]`, so the semifree resolution of a complex of Weyl modules is
degreewise free over `k[x]` and hence the complex of a semifree module with connection.  This
gives a functor back from complexes to connections, inverse to reading connections as complexes
up to natural quasi-isomorphisms.

## Main results

* `DerivedGeometry.DeRhamLine.exists_connectionReplacement`.
-/

universe u

open CategoryTheory DirectSum Polynomial

noncomputable section

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k]

/-- The polynomials in one variable as polynomials in the coordinate. -/
def toCoordinate : MvPolynomial (Fin 1) k ≃ₐ[k] k[X] :=
  MvPolynomial.uniqueAlgEquiv k (Fin 1)

theorem coordPoly_toCoordinate (p : MvPolynomial (Fin 1) k) :
    coordPoly k (Fin 1) (toCoordinate k p) = WeylAlgebra.ofPolynomial p := by
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := (coordPoly k (Fin 1)).comp (toCoordinate k).toAlgHom)
    (g := WeylAlgebra.ofPolynomial) fun i => ?_) p
  obtain rfl : i = default := Subsingleton.elim _ _
  rw [WeylAlgebra.ofPolynomial_X]
  change coordPoly k (Fin 1) (toCoordinate k (MvPolynomial.X default)) = _
  rw [show toCoordinate k (MvPolynomial.X default) = Polynomial.X from
    MvPolynomial.eval₂Hom_X' _ _ _]
  exact Polynomial.aeval_X _

/-- The Weyl algebra, with the polynomials acting from the left. -/
@[implicit_reducible]
def weylFunctionsModule : Module (MvPolynomial (Fin 1) k) (WeylAlgebra k (Fin 1)) :=
  Module.compHom _ (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)).toRingHom

/-- The Weyl algebra is free over the polynomials. -/
theorem free_weylFunctionsModule :
    @Module.Free (MvPolynomial (Fin 1) k) (WeylAlgebra k (Fin 1)) _ _ (weylFunctionsModule k) := by
  let := weylFunctionsModule k
  let := leftPolynomialModule k (Fin 1)
  exact Module.Free.of_basis ((dPowBasis (k := k) (ι := Fin 1)).mapCoeffs
    (toCoordinate k).symm.toRingEquiv fun c x => by
      change WeylAlgebra.ofPolynomial ((toCoordinate k).symm c) * x = coordPoly k (Fin 1) c * x
      rw [← coordPoly_toCoordinate, AlgEquiv.apply_symm_apply])

/-- The resolution by complexes of free Weyl modules. -/
def freeResolution : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ ⥤
    ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ :=
  (ChainComplex.cochainComplexEquivalence _).functor ⋙
    CochainComplex.SemifreeResolution.functor (WeylAlgebra k (Fin 1)) ⋙
      (ChainComplex.cochainComplexEquivalence _).inverse

/-- The map from the resolution. -/
def fromFreeResolution :
    freeResolution k ⟶ 𝟭 (ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) where
  app C := (ChainComplex.cochainComplexEquivalence _).inverse.map
      ((CochainComplex.SemifreeResolution.augmentation _).app _) ≫
    (ChainComplex.cochainComplexEquivalence _).unitInv.app C
  naturality C C' f := by
    let e := ChainComplex.cochainComplexEquivalence (ModuleCat.{u} (WeylAlgebra k (Fin 1)))
    have h₁ := (CochainComplex.SemifreeResolution.augmentation (WeylAlgebra k (Fin 1))).naturality
      (e.functor.map f)
    have h₂ := e.unitInv.naturality f
    simp only [freeResolution, Functor.comp_map, Functor.id_map] at h₁ h₂ ⊢
    rw [← Category.assoc, ← Functor.map_comp, h₁, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) h₂

theorem quasiIso_fromFreeResolution
    (C : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ) :
    QuasiIso ((fromFreeResolution k).app C) := by
  have h₁ : QuasiIso ((ChainComplex.cochainComplexEquivalence _).inverse.map
      ((CochainComplex.SemifreeResolution.augmentation (WeylAlgebra k (Fin 1))).app
        ((ChainComplex.cochainComplexEquivalence _).functor.obj C))) := by
    let e := ChainComplex.cochainComplexEquivalence (ModuleCat.{u} (WeylAlgebra k (Fin 1)))
    rw [← InfinityCat.quasiIso_cochainComplexEquivalence_functor_map_iff]
    exact (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (e.counitIso.app _) (e.counitIso.app _)
        (e.counitIso.hom.naturality _).symm)).2
          (CochainComplex.SemifreeResolution.quasiIso_augmentation_app _ _)
  exact quasiIso_comp (hφ := h₁) _ _

theorem free_degree_freeResolution (C : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ)
    (n : ℤ) :
    Module.Free (MvPolynomial (Fin 1) k) (DegreeModule ((freeResolution k).obj C) n) := by
  let := weylFunctionsModule k
  have := free_weylFunctionsModule k
  let G := CochainComplex.SemifreeResolution.Gen
    ((ChainComplex.cochainComplexEquivalence _).functor.obj C) (-n)
  let e : (G →₀ WeylAlgebra k (Fin 1)) ≃ₗ[MvPolynomial (Fin 1) k]
      DegreeModule ((freeResolution k).obj C) n :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Free.of_equiv e

/-- Connections replace complexes of Weyl modules, up to natural quasi-isomorphisms on both
sides. -/
theorem exists_connectionReplacement :
    ∃ (G : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ ⥤
        ConnectionModule (lineDerivation k))
      (α : G ⋙ toWeylComplex k ⟶ 𝟭 _) (β : toWeylComplex k ⋙ G ⟶ 𝟭 _),
      (∀ C, QuasiIso (α.app C)) ∧
      (∀ M, QuasiIso ((toWeylComplex k).map (β.app M))) ∧
      ∀ ⦃C C'⦄ (f : C ⟶ C'), QuasiIso f → QuasiIso ((toWeylComplex k).map (G.map f)) := by
  choose obj he using fun C : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ =>
    exists_toWeylComplex_iso ((freeResolution k).obj C) (free_degree_freeResolution k C)
  let e C := (he C).some
  let G : ChainComplex (ModuleCat.{u} (WeylAlgebra k (Fin 1))) ℤ ⥤
      ConnectionModule (lineDerivation k) :=
    { obj := obj
      map := fun {C C'} f =>
        (toWeylComplex k).preimage ((e C).hom ≫ (freeResolution k).map f ≫ (e C').inv)
      map_id := fun C => (toWeylComplex k).map_injective (by simp)
      map_comp := fun f g => (toWeylComplex k).map_injective (by simp) }
  let α : G ⋙ toWeylComplex k ⟶ 𝟭 _ :=
    { app := fun C => (e C).hom ≫ (fromFreeResolution k).app C
      naturality := fun C C' f => by
        change (toWeylComplex k).map ((toWeylComplex k).preimage _) ≫ _ = _
        rw [Functor.map_preimage]
        simp }
  let β : toWeylComplex k ⋙ G ⟶ 𝟭 _ :=
    { app := fun M => (toWeylComplex k).preimage (α.app ((toWeylComplex k).obj M))
      naturality := fun M M' f => (toWeylComplex k).map_injective (by
        simp only [Functor.map_comp, Functor.map_preimage, Functor.id_map]
        exact α.naturality ((toWeylComplex k).map f)) }
  have hα : ∀ C, QuasiIso (α.app C) := fun C => by
    have := quasiIso_fromFreeResolution k C
    exact quasiIso_comp (e C).hom _
  refine ⟨G, α, β, hα, fun M => ?_, fun C C' f hf => ?_⟩
  · change QuasiIso ((toWeylComplex k).map ((toWeylComplex k).preimage _))
    rw [Functor.map_preimage]
    exact hα _
  · have := hα C
    have := hα C'
    have : QuasiIso ((toWeylComplex k).map (G.map f) ≫ α.app C') := by
      rw [show (toWeylComplex k).map (G.map f) ≫ α.app C' = α.app C ≫ f from α.naturality f]
      exact quasiIso_comp _ _
    exact quasiIso_of_comp_right _ (α.app C')

end DerivedGeometry.DeRhamLine
