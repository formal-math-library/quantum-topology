import Canon.Bridge.Proofs.CGP.State.Pants.DifferNest
import Canon.Bridge.Proofs.CGP.State.Pants.DifferSnake
import Canon.Bridge.Proofs.CGP.State.Pants.DifferUnit
import Canon.Bridge.Proofs.CGP.State.Pants.Transport
import Canon.Bridge.Proofs.CGP.State.Pants.TurnedLaws
import Canon.Bridge.Proofs.CGP.State.Recolour.Cube
import Canon.Bridge.Proofs.CGP.State.Reflect.Cube

/-!
# The laws of the reflected and recoloured pants

Reflected and recoloured, the two iterated pants still act alike, pants with a ball in a hole as
the cylinder, and a snake of a non-zero degree as a non-zero multiple of the cylinder: the pairs
differ in one cube as diagrams turned over, whose values agree up to these multiples.

## Main results

* `Canon.CobordismTransport.actsAs_reflectRecolour_assoc`,
  `Canon.CobordismTransport.actsAs_reflectRecolour_unit`,
  `Canon.CobordismTransport.exists_actsAs_reflectRecolour_snake`.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface
open UnrolledWeightModule (Recolouring highestWeightModule nestLeftDiagram nestRightDiagram)

variable {r : ℕ} [r.AtLeastTwo]

namespace CobordismTransport

variable {P : StatePairing r} (hr : ¬ 4 ∣ r) (hP : IsStatePairing P) (θ : Recolouring r)

include hr hP in
/-- Reflected and recoloured, the two iterated pants act alike. -/
theorem actsAs_reflectRecolour_assoc {k l p kl lp n : ℤ}
    {Q₁ : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r kl)}
    {Q₂ : DecoratedCobordism ((gradingSphere r kl).disjointUnion (gradingSphere r p))
      (gradingSphere r n)}
    {Q₁' : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r p))
      (gradingSphere r lp)}
    {Q₂' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r lp))
      (gradingSphere r n)} {R R'}
    (h₁ : Q₁.IsPants k l) (h₂ : Q₂.IsPants kl p) (h₁' : Q₁'.IsPants l p)
    (h₂' : Q₂'.IsPants k lp)
    (hR : IsComposite (Q₁.disjointSum (gradingSphere r p).identityCylinder) Q₂ R)
    (hR' : IsComposite ((gradingSphere r k).identityCylinder.disjointSum Q₁') Q₂' R') :
    ActsAs P 1 ((reflectRecolour θ).map R)
      ((reflectRecolour θ).map (R'.relabelIn (Relabelling.sumAssoc _ _ _))) :=
  ((differInCube_pants_assoc h₁ h₂ h₁' h₂' hR hR').reflect.recolour θ).actsAs hr hP
    (θ.eval_mapColours_eq_smul
      ((UnrolledWeightModule.eval_turned_nestDiagram ..).trans (one_smul ℂ _).symm))

include hr hP in
/-- Reflected and recoloured, pants with a ball in a hole act as the cylinder. -/
theorem actsAs_reflectRecolour_unit {k : ℤ}
    {Bu : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0)}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r 0))
      (gradingSphere r k)} {R}
    (hBu : Bu.IsUnitBall) (hQ : Q.IsPants k 0)
    (hR : IsComposite ((gradingSphere r k).identityCylinder.disjointSum Bu) Q R) :
    ActsAs P 1
      ((reflectRecolour θ).map (R.relabelIn (Relabelling.sumEmpty (gradingSphere r k)
        (DecoratedSurface.empty r)).symm))
      ((reflectRecolour θ).map (gradingSphere r k).identityCylinder) :=
  ((differInCube_pants_unit hBu hQ hR).reflect.recolour θ).actsAs hr hP
    (θ.eval_mapColours_eq_smul
      ((UnrolledWeightModule.eval_turned_unitDiagram k).trans (one_smul ℂ _).symm))

include hr hP in
/-- Reflected and recoloured, a snake of a non-zero degree acts as a non-zero multiple of the
cylinder. -/
theorem exists_actsAs_reflectRecolour_snake {l : ℤ} (hl : l ≠ 0)
    {Q : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (gradingSphere r 0)} (hQ : Q.IsPants l (-l)) :
    ∃ (C : DecoratedCobordism (gradingSphere r 0) (DecoratedSurface.empty r))
      (E : DecoratedCobordism (DecoratedSurface.empty r)
        ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (a : ℂ), a ≠ 0 ∧
      ∀ {R S}, IsComposite Q C R →
        IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
            (Relabelling.sumEmpty (gradingSphere r l) (DecoratedSurface.empty r)).symm)
          ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
            (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
              (gradingSphere r l)).symm) S →
        ActsAs P a ((reflectRecolour θ).map S)
          ((reflectRecolour θ).map ((gradingSphere r l).identityCylinder.relabel
            (Relabelling.ofEmptyLeft (DecoratedSurface.empty r) (gradingSphere r l)))) := by
  obtain ⟨E, hE⟩ := exists_differInCube_snake hl hQ
  let d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (PantsShell.snakeEnds l r) (PantsShell.snakeEnds l r) :=
    ⟨PantsShell.snakeSlices l r, PantsShell.isPath_snakeSlices hl⟩
  obtain ⟨a, ha, he⟩ := PantsShell.exists_eval_turned_snake hl d rfl
  exact ⟨DoubledBall.cap r, E, a, ha, fun hR hS ↦
    ((hE d rfl hR hS).reflect.recolour θ).actsAs hr hP (θ.eval_mapColours_eq_smul he)⟩

end CobordismTransport

end Canon

end
