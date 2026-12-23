import Canon.Bordism.Higher.BordFrGamma
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.InvertibleTheory
import Canon.HigherCat.LaxTransformation
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.UnitCell

/-!
# Relative and anomalous framed field theories

A framed fully extended field theory of dimension `d` relative to a bulk theory `α` is a
symmetric monoidal lax natural transformation from the trivial theory to `α`, where `α` is a
framed field theory with values in a symmetric monoidal `(d + 1)`-category. The source of both
functors is `Bord^fr_d`, regarded as a category with only invertible `(d + 1)`-morphisms. An
anomalous theory is a relative theory whose bulk, then called the anomaly, is invertible.

In the model of `Canon.HigherCat` the bordisms enter through any choice of `Bord^fr_d` and
the transformation is `HigherCat.LaxTransformation`.

The unit of a symmetric monoidal `C` is an object of the weakly contractible space `C⟨0⟩`; the
constant functor at the unit is `HigherBord.unitTheory`.

## Main definitions

* `HigherBord.RelativeFieldTheory hk C`: relative theories with values in `C`.
* `HigherBord.AnomalousFieldTheory hk C`: anomalous theories with values in `C`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherBord

/-- The framed bordism category `B` of dimension `d`, regarded in dimension `d + 1` with
only invertible top morphisms. -/
abbrev raiseDimension {d : ℕ} (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} d) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} (d + 1) :=
  B ⋙ NUpleSimplicialSpace.extensionFunctor d

/-- A symmetric monoidal `C` has a unit: an object of `C⟨0⟩`, which is weakly contractible. -/
theorem nonempty_obj_zero {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidal C) : Nonempty (C.obj (0 : ℕ)).Obj := by
  let v : (Δ[0] : SSet.{u}) ⟶ ∏ᶜ fun _ : Fin 0 => (C.obj (1 : ℕ)).obj (op (zeroIndex n)) :=
    Pi.lift fun i => i.elim0
  obtain ⟨c, -⟩ := (hC.2 0 (op (zeroIndex n))).bijective_mapπ₀.2
    (SSet.π₀.mk (v.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)))
  obtain ⟨x, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨x⟩

/-- The symmetric monoidal functor `1` from `A` to `C` that is constant at the monoidal unit of
`C`: every cell goes to the iterated identity of the unit. The unit is an object of the weakly
contractible space `C⟨0⟩`, and any two give functors in one path component. -/
noncomputable def unitTheory {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hC : IsSymmetricMonoidalComplete C) :
    (symmMonoidalFun A C).Obj :=
  symmMonoidalFun.unitObj A C (Classical.choice (nonempty_obj_zero hC.1))

/-- A relative field theory of dimension `d` with values in `C`: a framed field theory, the
bulk, of dimension `d` with values in the symmetric monoidal `(d + 1)`-category `C`, and a
symmetric monoidal lax natural transformation to it from the functor constant at the unit of
`C`. Nothing is required to be invertible. The library constructs such theories only in dimension
zero, with values in preordered monoids, and the trivial ones; it has none whose target has the
loops of the source, as the theories with values in algebras do.

See more: johnson-freyd-classification-topological-orders p.18
See more: johnson-freyd-classification-topological-orders p.18
Convention: d is the source's n+1, or 0; any symmetric monoidal complete (∞,d+1)-category C, the source's having loops S with Ω^n S = Vec_ℂ; Bord^fr_d: any completion, extended by invertible top morphisms; lax transformations as in HigherCat, the component at f starting from α f after the source's. -/
@[ext] structure RelativeFieldTheory {d : ℕ}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} d}
    {k : PBordFrGamma d d ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶ B}
    (_hk : IsFramedBordismCategory k) {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (d + 1)}
    (hC : IsSymmetricMonoidalComplete C) where
  /-- The bulk theory. -/
  bulk : (symmMonoidalFun (raiseDimension B) C).Obj
  /-- The boundary theory, from the functor constant at the unit to the bulk. -/
  theory : LaxTransformation (unitTheory (raiseDimension B) hC) bulk

/-- An anomalous field theory of dimension `d` with values in `C`: a relative theory whose
bulk, the anomaly, takes invertible values on all bordisms of all dimensions. The transformation
itself need not be invertible. The examples are those of relative theories: none has a target with
the loops of the source.

See more: johnson-freyd-classification-topological-orders p.13
See more: johnson-freyd-classification-topological-orders p.13
Convention: as for relative field theories; a functor to the invertible subcategory of C is a functor to C all of whose values, objects and morphisms, are invertible. -/
@[ext] structure AnomalousFieldTheory {d : ℕ}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} d}
    {k : PBordFrGamma d d ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶ B}
    (hk : IsFramedBordismCategory k) {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (d + 1)}
    (hC : IsSymmetricMonoidalComplete C) extends RelativeFieldTheory hk hC where
  /-- The anomaly is invertible. -/
  isInvertible_bulk : symmMonoidalFun.IsInvertibleTheory bulk

end HigherBord
