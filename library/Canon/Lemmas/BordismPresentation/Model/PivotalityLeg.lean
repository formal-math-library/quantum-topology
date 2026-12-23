/-
The shape of the dual of the cup saddle next to an identity.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.Fold.Tensor

/-!
# The cell which opens a leg

If the surface `V` starts at the empty manifold, the time reversal of its cofold has the product
`[0, 1] × V` as its shape, the three quarters of the segments over the outgoing end being the
first side, the source and the second side.  Next to an identity it is the cell which opens one
of two cylinders.

## Main definitions

* `BordismPresentation.Model.openShape`: the product `[0, 1] × V` as a shape.

## Main results

* `BordismPresentation.Model.exists_hasShape_timeReverse_cofold`: the shape of the reversed
  cofold.
* `BordismPresentation.Model.HasShape.openLeft`, `HasShape.openRight`: the cell next to an
  identity on the two summands of a cylinder.
-/

open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Bicategory
open Set (Icc)
open Function (Injective Surjective)
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open Manifold (halfLineMk)
open BordismPresentation.Fold (IsCofoldMap downArm bottomArm upArm lowArm highArm)

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {M N : ClosedOrientedManifold m} {V : BordismB M N} {V' : BordismB N M}

/-- The product `[0, 1] × V` as a shape from the cylinder over the outgoing end: the first side,
the source and the second side are the three quarters of the segments over that end. -/
def openShape (V : BordismB M N) {T : BordismB N N} (tgt : T.carrier → Icc (0 : ℝ) 1 × V.carrier) :
    CellShape (cylinder N) T where
  carrier := Icc (0 : ℝ) 1 × V.carrier
  src c := (bottomArm (cylinderDiffeomorph N c).1,
    V.outCollar (halfLineMk 0, (cylinderDiffeomorph N c).2))
  tgt := tgt
  inSide c := (downArm c.1, V.outCollar (halfLineMk 0, c.2))
  outSide c := (upArm c.1, V.outCollar (halfLineMk 0, c.2))

/-- If the surface starts at the empty manifold, the reversed cofold has the shape of the
product, the target lying in the two ends. -/
theorem exists_hasShape_timeReverse_cofold [IsEmpty M.carrier] {r : V.carrier → V'.carrier}
    (hr : Surjective r)
    {W : TwoBordism (glue V' V) (cylinder N)} {q : Icc (0 : ℝ) 1 × V.carrier → W.carrier}
    (hq : IsCofoldMap r W q) :
    ∃ tgt, (∀ p, (tgt p).1 = Fold.left ∨ (tgt p).1 = Fold.right) ∧
      HasShape (classTimeReverse (Class.mk W)) (openShape V (T := glue V' V) tgt) := by
  have hinj : Injective q := fun a b h =>
    ((hq.eq_iff a b).1 h).elim id fun ⟨x, _⟩ => isEmptyElim x
  let e : Icc (0 : ℝ) 1 × V.carrier ≃ₜ W.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨hinj, hq.surjective⟩)
      hq.continuous
  refine ⟨fun p => e.symm (W.sourceCollar (halfLineMk 0, p)), fun p => ?_, timeReverse W, rfl,
    e.symm, fun c => ?_, fun p => rfl, fun c => ?_, fun c => ?_⟩
  · rcases glue_cases V' V p with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨p, rfl⟩ := hr p
      exact .inl (congrArg Prod.fst (e.symm_apply_eq.2
        (show _ = q (Fold.left, p) from (hq.source_left p).symm)))
    · exact .inr (congrArg Prod.fst (e.symm_apply_eq.2
        (show _ = q (Fold.right, p) from (hq.source_right p).symm)))
  · refine e.symm_apply_eq.2 ?_
    change W.targetCollar (halfLineMk 0, c) = q (_, _)
    rw [hq.target, Prod.mk.eta, Diffeomorph.symm_apply_apply]
  · refine e.symm_apply_eq.2 ?_
    change W.inCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (segmentFlip c.1, c.2)) =
      q (downArm c.1, _)
    rw [← hq.inSide]
    refine congrArg (fun s => q (s, _)) (Subtype.ext ?_)
    simp [lowArm, downArm]
  · refine e.symm_apply_eq.2 ?_
    change W.outCollar (halfLineMk 0, (cylinderDiffeomorph N).symm (segmentFlip c.1, c.2)) =
      q (upArm c.1, _)
    rw [← hq.outSide]
    refine congrArg (fun s => q (s, _)) (Subtype.ext ?_)
    simp [highArm, upArm]
    ring

variable {X : CobBicat m} {f : X ⟶ X} {x : 𝟙 X ⟶ f} {Q : CellShape (cylinder X.as) f}

/-- A cell on the first summand of a cylinder has its shape next to a product. -/
theorem HasShape.openLeft (hx : HasShape x Q) :
    HasShape (((BordismBicat m).monoidal.tensorIdIso X X).inv ≫
        CategoryTheory.Bicategory.tensorMap₂ (BordismBicat m).monoidal.tensor x (𝟙 (𝟙 X)))
      ((Q.sum (cylinderShape (S := cylinder X.as) id)).relabelSrc
        (cylinderSumIso X.as X.as).symm) := by
  rw [tensorIdIso_eq]
  exact (hx.sum (hasShape_id (cylinder X.as))).ofDiffeo_vcomp (cylinderSumIso X.as X.as).symm

/-- A cell on the second summand of a cylinder has its shape next to a product. -/
theorem HasShape.openRight (hx : HasShape x Q) :
    HasShape (((BordismBicat m).monoidal.tensorIdIso X X).inv ≫
        CategoryTheory.Bicategory.tensorMap₂ (BordismBicat m).monoidal.tensor (𝟙 (𝟙 X)) x)
      (((cylinderShape (S := cylinder X.as) id).sum Q).relabelSrc
        (cylinderSumIso X.as X.as).symm) := by
  rw [tensorIdIso_eq]
  exact ((hasShape_id (cylinder X.as)).sum hx).ofDiffeo_vcomp (cylinderSumIso X.as X.as).symm

end BordismPresentation.Model
