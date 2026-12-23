import Canon.Lemmas.ComplementaryLemmas.DeRham.ExteriorDerivative
import Canon.Lemmas.DerivedGeometry.CanonicalModule.Functoriality
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Differential forms as functors

The differential forms of degree `p` are a functor from commutative algebras over `k` to modules
over `k`, and the exterior derivative is natural.

## Main definitions

* `ComplementaryLemmas.DeRham.formsFunctor k p`: the forms of degree `p`.
* `ComplementaryLemmas.DeRham.formsD k p`: the exterior derivative.

## Main results

* `ComplementaryLemmas.DeRham.formsD_comp`: the square of the exterior derivative is zero.
-/

open CategoryTheory KaehlerDifferential DerivedGeometry

universe u

noncomputable section

namespace ComplementaryLemmas.DeRham

/-- The image of `a db₁ ∧ ⋯ ∧ db_p` under a homomorphism of algebras. -/
theorem canonicalModuleMap_smul_ιMulti {k R S : Type u} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) {p : ℕ} (a : R) (b : Fin p → R) :
    canonicalModuleMap f p (a • exteriorPower.ιMulti R p fun i => D k R (b i)) =
      f a • exteriorPower.ιMulti S p fun i => D k S (f (b i)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  rw [LinearMap.map_smulₛₗ, canonicalModuleMap_ιMulti]
  exact congrArg (f a • exteriorPower.ιMulti S p ·)
    (funext fun i => KaehlerDifferential.map_D k k R S (b i))

variable (k : Type u) [CommRing k]

/-- The differential forms of degree `p`, as a functor of the algebra. -/
def formsFunctor (p : ℕ) : CommAlgCat.{u} k ⥤ ModuleCat.{u} k where
  obj A := ModuleCat.of k (⋀[A]^p Ω[A⁄k])
  map {A B} f := ModuleCat.ofHom
    { toFun := canonicalModuleMap f.hom p
      map_add' := map_add _
      map_smul' := fun c x => by
        rw [← algebraMap_smul A c x, LinearMap.map_smulₛₗ]
        exact (congrArg (· • _) (f.hom.commutes c)).trans (algebraMap_smul B c _) }
  map_id A := ModuleCat.hom_ext (LinearMap.ext fun x => canonicalModuleMap_id x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => canonicalModuleMap_comp f.hom g.hom x)

/-- The exterior derivative on forms of degree `p`, naturally in the algebra. -/
def formsD (p : ℕ) : formsFunctor k p ⟶ formsFunctor k (p + 1) where
  app A := ModuleCat.ofHom (exteriorDerivPower k A p)
  naturality A B f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change exteriorDerivPower k B p (canonicalModuleMap f.hom p x) =
      canonicalModuleMap f.hom (p + 1) (exteriorDerivPower k A p x)
    induction x using forms_induction with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | smul a b =>
      have h := canonicalModuleMap_smul_ιMulti f.hom 1 (Fin.cons a b : Fin (p + 1) → A)
      rw [map_one, one_smul, one_smul] at h
      rw [canonicalModuleMap_smul_ιMulti, exteriorDerivPower_smul_ιMulti,
        exteriorDerivPower_smul_ιMulti]
      refine Eq.trans (congrArg _ (funext fun i => Fin.cases rfl (fun _ => rfl) i))
        (h.symm.trans ?_)
      exact congrArg (fun v => canonicalModuleMap f.hom (p + 1) (exteriorPower.ιMulti A (p + 1) v))
        (funext fun i => Fin.cases rfl (fun _ => rfl) i)

/-- The square of the exterior derivative is zero. -/
theorem formsD_comp (p : ℕ) : formsD k p ≫ formsD k (p + 1) = 0 := by
  ext A x
  exact Subtype.ext (exteriorDeriv_exteriorDeriv x.1)

end ComplementaryLemmas.DeRham

end
