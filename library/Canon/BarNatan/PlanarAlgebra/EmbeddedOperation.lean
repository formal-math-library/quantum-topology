/-
The operation of a picture of a planar arc diagram on embedded cobordisms.
-/
import Canon.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.ArcDrawing.PlacingRelations

/-!
# Planar arc diagrams act on embedded cobordisms

A picture of a planar arc diagram takes smoothings into its holes and cobordisms into the cylinders
over its holes. The local relations in a hole hold in the whole cylinder, so this is an operation on
the categories `RefinedNotions.EmbeddedCob3l`.

## Main definitions

* `RefinedNotions.ArcPicture.op`: the operation.
* `RefinedNotions.ArcPicture.complexOp`: the operation on formal complexes.

## Main results

* `RefinedNotions.ArcPicture.isSlotAdditive_op`, `RefinedNotions.ArcPicture.eq_op`: it is additive in each
  hole, and it is the only such functor that places cobordisms into the holes.
-/

open CategoryTheory Set BarNatan

noncomputable section

namespace RefinedNotions

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)
  {S S' : ∀ i, EmbeddedCob3 (range (markedPoint (ks i)))}

/-- **The operation of a planar arc diagram on embedded cobordisms.** Smoothings are placed into the
holes of a picture, and cobordisms into the cylinders over the holes, with vertical curtains over
the strands. Formal combinations of cobordisms are multiplied out.

See more: bar-natan-tangles-cobordisms p.23
Convention: the diagram is given by a picture, whose holes have their marked points at equal distances; curves and surfaces are continued along the rays at the boundary of a hole. -/
def op : (∀ i, EmbeddedCob3l (range (markedPoint (ks i)))) ⥤ EmbeddedCob3l (range p) :=
  multiLift (fun i => EmbeddedCob3.localRel (range (markedPoint (ks i)))) P.placingl
    P.killsRel_placingl

/-- The operation on cobordisms. -/
theorem op_map_homMk (f : ∀ i, S i ⟶ S' i) :
    P.op.map (X := fun i => EmbeddedCob3l.of (S i)) (Y := fun i => EmbeddedCob3l.of (S' i))
      (fun i => EmbeddedCob3l.homMk (f i)) = EmbeddedCob3l.homMk (P.placing.map f) :=
  multiLift_map_embedding _ P.placingl P.killsRel_placingl S S' f

/-- **The operation is additive in each hole.** -/
theorem isSlotAdditive_op : IsSlotAdditive P.op :=
  have := fun i => CategoryTheory.Quotient.functor_additive
    (EmbeddedCob3.localRel (range (markedPoint (ks i)))) EmbeddedCob3.localRel_add
  isSlotAdditive_multiLift _ P.placingl P.killsRel_placingl

/-- **The operation is unique**: no other functor is additive in each hole and places cobordisms
into the holes. -/
theorem eq_op {F : (∀ i, EmbeddedCob3l (range (markedPoint (ks i)))) ⥤ EmbeddedCob3l (range p)}
    (hF : IsSlotAdditive F)
    (hobj : ∀ S : ∀ i, EmbeddedCob3 (range (markedPoint (ks i))),
      F.obj (fun i => EmbeddedCob3l.of (S i)) = EmbeddedCob3l.of (P.placing.obj S))
    (hmap : ∀ {S S' : ∀ i, EmbeddedCob3 (range (markedPoint (ks i)))} (f : ∀ i, S i ⟶ S' i),
      F.map (X := fun i => EmbeddedCob3l.of (S i)) (Y := fun i => EmbeddedCob3l.of (S' i))
        (fun i => EmbeddedCob3l.homMk (f i)) =
          eqToHom (hobj S) ≫ EmbeddedCob3l.homMk (P.placing.map f) ≫ eqToHom (hobj S').symm) :
    F = P.op :=
  have := fun i => CategoryTheory.Quotient.functor_additive
    (EmbeddedCob3.localRel (range (markedPoint (ks i)))) EmbeddedCob3.localRel_add
  multiLift_unique _ P.placingl P.killsRel_placingl F hF (fun S => hobj fun i => (S i).as)
    fun _ _ f => hmap f

/-- The **operation of a planar arc diagram on formal complexes**, the complex `D(Ω₁, …, Ω_d)` for
the diagram `D` of the picture, formed like a tensor product of complexes.

* The chain object in degree `r` is the formal direct sum of the objects `D(Ω₁^{r₁}, …, Ω_d^{r_d})`
  over all multidegrees with `r₁ + ⋯ + r_d = r`.
* The differential on such a summand is the sum over the holes `i` of `(-1)^(r₁ + ⋯ + r_{i-1})`
  times `D` applied to the differential of `Ω i` and to identities in the other holes.

Objects and matrices are treated summand by summand and entry by entry.

See more: bar-natan-tangles-cobordisms p.24
Convention: the diagram is given by a picture; multidegrees in which some chain object is a zero object are left out of the sums. -/
def complexOp (Ω : ∀ i, Kom (Mat_ (EmbeddedCob3l (range (markedPoint (ks i)))))) :
    Kom (Mat_ (EmbeddedCob3l (range p))) :=
  complexOperation P.op Ω

end ArcPicture

end RefinedNotions
