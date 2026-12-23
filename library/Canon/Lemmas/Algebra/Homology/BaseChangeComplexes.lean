import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Additive
import Mathlib.RingTheory.IsTensorProduct

/-!
# Extension of scalars of complexes from base change in each degree

Let `K` be an algebra over `k`. A map of complexes from `M` over `k` to the restriction of scalars
of `N` over `K` which is an extension of scalars in each degree induces an isomorphism of
`K ⊗_k M` with `N`, naturally.

## Main results

* `ModuleCat.isIso_homEquiv_symm_of_isBaseChange`
* `ModuleCat.extendScalarsComplexIso`, `ModuleCat.extendScalarsComplexIso_naturality`
-/

universe u v

open CategoryTheory

noncomputable section

namespace ModuleCat

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]

/-- The adjoint of a map which is an extension of scalars is bijective. -/
theorem isIso_homEquiv_symm_of_isBaseChange {M : ModuleCat.{u} k} {N : ModuleCat.{u} K}
    [Module k N] [IsScalarTower k K N] (f : M ⟶ (restrictScalars (algebraMap k K)).obj N)
    (g : M →ₗ[k] N) (hg : IsBaseChange K g) (hfg : ∀ m, f m = g m) :
    IsIso (((extendRestrictScalarsAdj (algebraMap k K)).homEquiv M N).symm f) := by
  -- reduce to the action of `k` on `K` that extension of scalars uses
  obtain ⟨φ, rfl⟩ : ∃ φ : k →+* K, φ.toAlgebra = ‹Algebra k K› :=
    ⟨algebraMap k K, Algebra.algebra_ext _ _ fun _ => rfl⟩
  let := φ.toAlgebra
  rw [ConcreteCategory.isIso_iff_bijective]
  let F := ((extendRestrictScalarsAdj (algebraMap k K)).homEquiv M N).symm f
  have h1 : ∀ m : M, F ((1 : K) ⊗ₜ[k] m) = g m := fun m => by
    refine ((extendRestrictScalarsAdj_homEquiv_apply F m).symm.trans ?_).trans (hfg m)
    exact congrArg (fun φ : M ⟶ (restrictScalars (algebraMap k K)).obj N => φ m)
      (((extendRestrictScalarsAdj (algebraMap k K)).homEquiv M N).apply_symm_apply f)
  have h : ⇑F = ⇑hg.equiv := funext fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact (map_zero F.hom).trans (map_zero hg.equiv).symm
    | tmul s m =>
      refine Eq.trans ?_ ((congrArg (fun x : N => (show K from s) • x) (h1 m)).trans
        (hg.equiv_tmul s m).symm)
      refine Eq.trans ?_ (F.hom.map_smul (show K from s) ((1 : K) ⊗ₜ[k] m))
      exact congrArg F (congrArg (fun r : K => (show (restrictScalars (algebraMap k K)).obj
        (ModuleCat.of K K) from r) ⊗ₜ[k] m) (mul_one (show K from s)).symm)
    | add a b ha hb =>
      exact (map_add F.hom a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add hg.equiv a b).symm)
  change Function.Bijective F
  rw [h]
  exact hg.equiv.bijective

variable {ι : Type v} {c : ComplexShape ι}

/-- The adjoint of a map of complexes to a restriction of scalars. -/
def extendScalarsComplexMap {M : HomologicalComplex (ModuleCat.{u} k) c}
    {N : HomologicalComplex (ModuleCat.{u} K) c}
    (ψ : M ⟶ ((restrictScalars (algebraMap k K)).mapHomologicalComplex c).obj N) :
    ((extendScalars.{u, u, u} (algebraMap k K)).mapHomologicalComplex c).obj M ⟶ N where
  f i := ((extendRestrictScalarsAdj (algebraMap k K)).homEquiv (M.X i) (N.X i)).symm (ψ.f i)
  comm' i j _ := by
    refine ((extendRestrictScalarsAdj
      (algebraMap k K)).homEquiv_naturality_right_symm _ _).symm.trans
      (Eq.trans ?_ ((extendRestrictScalarsAdj (algebraMap k K)).homEquiv_naturality_left_symm _ _))
    exact congrArg _ (ψ.comm i j)

/-- A map of complexes to a restriction of scalars which is an extension of scalars in each degree
gives an isomorphism out of the extension of scalars. -/
def extendScalarsComplexIso {M : HomologicalComplex (ModuleCat.{u} k) c}
    {N : HomologicalComplex (ModuleCat.{u} K) c}
    (ψ : M ⟶ ((restrictScalars (algebraMap k K)).mapHomologicalComplex c).obj N)
    (h : ∀ i, IsIso (((extendRestrictScalarsAdj (algebraMap k K)).homEquiv (M.X i) (N.X i)).symm
      (ψ.f i))) :
    ((extendScalars.{u, u, u} (algebraMap k K)).mapHomologicalComplex c).obj M ≅ N :=
  have : ∀ i, IsIso ((extendScalarsComplexMap ψ).f i) := h
  have := HomologicalComplex.Hom.isIso_of_components (extendScalarsComplexMap ψ)
  asIso (extendScalarsComplexMap ψ)

/-- The isomorphism is natural. -/
theorem extendScalarsComplexIso_naturality {M M' : HomologicalComplex (ModuleCat.{u} k) c}
    {N N' : HomologicalComplex (ModuleCat.{u} K) c}
    {ψ : M ⟶ ((restrictScalars (algebraMap k K)).mapHomologicalComplex c).obj N}
    {ψ' : M' ⟶ ((restrictScalars (algebraMap k K)).mapHomologicalComplex c).obj N'}
    (h) (h') (a : M ⟶ M') (b : N ⟶ N')
    (hab : a ≫ ψ' = ψ ≫ ((restrictScalars (algebraMap k K)).mapHomologicalComplex c).map b) :
    ((extendScalars.{u, u, u} (algebraMap k K)).mapHomologicalComplex c).map a ≫
        (extendScalarsComplexIso ψ' h').hom = (extendScalarsComplexIso ψ h).hom ≫ b :=
  HomologicalComplex.hom_ext _ _ fun i =>
    ((extendRestrictScalarsAdj (algebraMap k K)).homEquiv_naturality_left_symm _ _).symm.trans
      ((congrArg _ (HomologicalComplex.congr_hom hab i)).trans
        ((extendRestrictScalarsAdj (algebraMap k K)).homEquiv_naturality_right_symm _ _))

end ModuleCat

end
