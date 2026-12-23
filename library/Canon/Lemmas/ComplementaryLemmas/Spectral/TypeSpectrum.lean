import Canon.Lemmas.ComplementaryLemmas.Spectral.CoproductPowersNerve
import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeCoalgebra

/-!
# The spectrum of a commutative monoid

A commutative monoid `M` is a commutative coalgebra of the opposite of the category of types, with
its coproduct.  Its `n`-th power is the type of functions from `Fin n` to `M`, the coproduct of `n`
copies of `M`.  So the functor `(B, ⟨n⟩) ↦ Map(Mⁿ, B)` takes values in commutative monoids of
spaces.

## Main results

* `ComplementaryLemmas.TypeFamily.isCMonValued_mapsFrom_coalgebra`
-/

noncomputable section

open CategoryTheory Limits Simplicial SSet Opposite

namespace ComplementaryLemmas

namespace TypeFamily

variable (M : Type) [CommMonoid M]

/-- The maps of `M` opposite to `ρⁱ` are the projections of a power of `M`. -/
theorem fibreProd_rho {n : ℕ} (i : Fin n) (j : Fin 1) (z : Fin n → M) :
    fibreProd M (FinBasedSet.rho n i).hom.hom.toFun j (fun k _ => z k) = z i :=
  fibreProd_of_isInert M _ (isInert_rho i) j _ i
    ((rho_apply i i).trans ((if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))))

/-- The `n`-th power of `M` is the product of `n` copies of `M`. -/
def isColimitPowers (n : ℕ) :
    IsColimit ((sectionOver M ⋙ prodOver).mapCocone (rhoCocone.{1} n)) where
  desc s := (TypeCat.ofHom fun (x : s.pt.unop) (i : Fin n) =>
    (s.ι.app (AsSmall.up.obj ⟨i⟩)).unop x (0 : Fin 1)).op
  fac s i := by
    refine Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun x => funext fun j => ?_)
    refine (fibreProd_rho M (AsSmall.down.obj i).as j fun k =>
      (s.ι.app (AsSmall.up.obj ⟨k⟩)).unop x (0 : Fin 1)).trans ?_
    exact congrArg ((s.ι.app i).unop x) (Subsingleton.elim (α := Fin 1) _ _)
  uniq s m hm := by
    refine Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun x => funext fun k => ?_)
    have h := congrArg (fun f => f.unop x (0 : Fin 1)) (hm (AsSmall.up.obj ⟨k⟩))
    exact (fibreProd_rho M k 0 (m.unop x)).symm.trans h

/-- The functor `(B, ⟨n⟩) ↦ Map(Mⁿ, B)` on the opposite of the category of types takes values in
commutative monoids. -/
theorem isCMonValued_mapsFrom_coalgebra :
    IsCMonValued (mapsFrom ((coalgebra M).sec ≫ tensor.toMap)) := by
  obtain ⟨θ⟩ := exists_retraction.choose_spec.2
  refine isCMonValued_mapsFrom_nerveMap (sectionOver M ⋙ exists_retraction.choose) (fun n => ?_)
    (fiberNerveIso overFin).hom
  refine ⟨isColimitOfReflects (Functor.Fiber.fiberInclusion ⋙ prodOver) ?_⟩
  exact IsColimit.mapCoconeEquiv (Functor.isoWhiskerLeft (sectionOver M) θ).symm (isColimitPowers M n)

end TypeFamily

end ComplementaryLemmas

end
