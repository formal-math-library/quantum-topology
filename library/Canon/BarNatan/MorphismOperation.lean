/-
The operation of a planar arc diagram on the morphisms of the cobordism categories.
-/
import Canon.Lemmas.BarNatan.PlanarFunctor

/-!
# Planar operations on morphisms

Morphisms of `Cob3l` are classes of formal combinations of cobordisms modulo the local relations.
In a planar arc diagram the gluing `BarNatan.ArcDiagram.mapClass` of formal combinations takes
one value on families that are equivalent hole by hole
(`BarNatan.ArcDiagram.mapClass_congr`), and the operation of the diagram on families of morphisms
is the map that it induces on classes.

## Main definitions

* `BarNatan.Cob3l.homSetoid`: the equivalence of formal combinations whose classes are the
  morphisms of `Cob3l`.
* `BarNatan.ArcDiagram.coblMap`: the operation of a planar arc diagram on families of morphisms
  of the categories `Cob3l`.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The formal combinations of cobordisms from the smoothing of `X` to the smoothing of `Y` that
represent one morphism of `Cob3l k`: two of them are equivalent when they are related by the local
relations and their composites.  A morphism from `X` to `Y` in `Cob3l k` is, by the construction
of a quotient category, a class of this equivalence relation. -/
def Cob3l.homSetoid (X Y : Cob3l k) : Setoid (X.as ⟶ Y.as) where
  r := HomRel.CompClosure (localRel k) (X := X.as) (Y := Y.as)
  iseqv := (HomRel.compClosure_eq_self (localRel k)).symm ▸ Congruence.equivalence

namespace ArcDiagram

/-- The operation of a planar arc diagram `D` on the morphisms of the categories `Cob³/l`: a
family of morphisms `f i` of `Cob3l (ks i)`, one for each hole of `D`, is sent to the morphism of
`Cob3l k` obtained by placing the `f i` into the cylinders over the holes of `D`.  It is the map
induced on classes by the gluing `BarNatan.ArcDiagram.mapClass`, which is well defined on classes
by `BarNatan.ArcDiagram.mapClass_congr`, as `D` is planar: its value at the `f i` is the class of
the combination glued from any combinations whose classes are the `f i`.

Convention: the diagram is planar; then the genus formula of a glued component is exact, so that neither of its two halvings rounds and its cut-off at zero never takes effect.

See more: bar-natan-tangles-cobordisms p.23 -/
noncomputable def coblMap (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {X Y : ∀ i, Cob3l (ks i)}
    (f : ∀ i, X i ⟶ Y i) :
    Cob3l.of (D.smoothing fun i => (X i).smoothing) ⟶
      Cob3l.of (D.smoothing fun i => (Y i).smoothing) :=
  Quotient.finLiftOn (S := fun i => Cob3l.homSetoid (X i) (Y i)) f (fun x => D.mapClass x)
    fun x y h => D.mapClass_congr hD x y h

end ArcDiagram

end BarNatan
