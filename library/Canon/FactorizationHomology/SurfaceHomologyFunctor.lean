/-
Symmetric monoidal factorization homology of surfaces.
-/
import Canon.FactorizationHomology.SurfaceHomology
import Canon.InfinityCat.EquivalentOver

/-!
# Symmetric monoidal factorization homology of surfaces

`FactorizationHomology.IsSurfaceFactorizationHomology` relates coefficients to a functor between
underlying ∞-categories, which is equal to the coefficients on the disks.  The relation of this
file is about symmetric monoidal functors on surfaces, and compares them with the coefficients
as algebras, up to equivalence.

## Main definition

* `FactorizationHomology.IsSurfaceFactorizationHomologyFunctor s b q A F`: the symmetric
  monoidal functor `F` on surfaces is factorization homology with coefficients in `A`.

The kinds `s` and `b` are those of `FactorizationHomology.Disk2Op`.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FactorizationHomology

variable {V : SSet.{u + 1}}

/-- The map `F` from surfaces to a symmetric monoidal ∞-category `q : V ⟶ N(Fin_*)` is the
*factorization homology functor* `M ↦ ∫_M A` with coefficients in the map `A` from the disks
`Disk2Op s b` to `V`:

* `F` is a symmetric monoidal functor;
* it is a left Kan extension of its restriction to the disks, at every surface whose set of
  points is `v`-small, and so at every surface when `v = u`;
* this restriction is equivalent to `A` over the nerve of pointed finite sets, that is, as an
  algebra, and not only value by value.

The kind `s` is `true` for framed and `false` for oriented surfaces, and `b` is `true` when the
disks may have boundary and corners.

See more: bzbj-integrating-quantum-groups p.17 ; entries p.8431
Convention: a left Kan extension is determined up to equivalence, so this is a relation between `A` and `F`, with `A` compared on the disks up to equivalence of symmetric monoidal functors; the source's target is cocomplete with a tensor product preserving colimits, which is what the existence of `F` needs and is not part of the relation; surfaces are small for the universe `v`. -/
def IsSurfaceFactorizationHomologyFunctor (s b : Bool) (q : V ⟶ InfinityCat.NFin.{u + 1})
    [InfinityCat.IsSymmetricMonoidal q] (A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V)
    (F : (Mfld2Op.{u} s).1 ⟶ V) : Prop :=
  InfinityCat.IsSymMonFunctor (Mfld2Op.{u} s).2 q F ∧
    IsLeftKanExtendedFromDisk2.{u, v} s b q F ∧
    InfinityCat.AreNaturallyEquivalentOver q ((Disk2Op.{u} s b).ι ≫ F) A

end FactorizationHomology
