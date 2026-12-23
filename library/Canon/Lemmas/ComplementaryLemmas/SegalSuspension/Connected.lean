import Canon.Lemmas.ComplementaryLemmas.CircleCoefficients.Localization
import Canon.Lemmas.ComplementaryLemmas.SegalSuspension.Basic

/-!
# Suspensions of connected spaces

In every degree, the suspension of a path-connected space has the same path components as the
category `0 → 1`. For the circle, the spaces of maps from `0` to `1` are not weakly equivalent.

## Main results

* `ComplementaryLemmas.bijective_pi0Map_suspensionMap`: the path components.
* `ComplementaryLemmas.not_isPiBijective_homFiber_circle`: the spaces of maps.
-/

universe u

open CategoryTheory Opposite Simplicial DeltaGeneratedQuillen

namespace ComplementaryLemmas

/-- The suspension of a path-connected space has the path components of the category `0 → 1`. -/
theorem bijective_pi0Map_suspensionMap (W : Type u) [TopologicalSpace W] [PathConnectedSpace W]
    (n : SimplexCategoryᵒᵖ) : Function.Bijective
      (pi0Map ((suspensionMap (.const W PUnit.unit.{u + 1})).app n).hom.hom) := by
  have hS (V : Type u) [TopologicalSpace V] :
      IsPiBijective (DeltaGeneratedSpace.counitMap (SuspensionLevel V n.unop.len)) :=
    DeltaGeneratedSpace.isWeakHomotopyEquiv_counitMap
  let f : C(SuspensionLevel W n.unop.len, SuspensionLevel PUnit.{u + 1} n.unop.len) :=
    ((topSuspensionMap (.const W PUnit.unit)).app n).hom
  have key : Function.Bijective (pi0Map f) := by
    constructor
    · intro x y h
      induction x using ZerothHomotopy.rec with | mk x => ?_
      induction y using ZerothHomotopy.rec with | mk y => ?_
      obtain ⟨p, x⟩ := x
      obtain ⟨q, y⟩ := y
      obtain ⟨γ⟩ : Joined _ _ := Quotient.exact h
      obtain ⟨i, g, -, hg⟩ := γ.continuous.exists_lift_sigma
      obtain rfl : i = p := congrArg Sigma.fst ((congrFun hg 0).symm.trans γ.source)
      obtain rfl : i = q := congrArg Sigma.fst ((congrFun hg 1).symm.trans γ.target)
      exact Quotient.sound ((PathConnectedSpace.joined x y).map continuous_sigmaMk)
    · intro y
      induction y using ZerothHomotopy.rec with | mk y => ?_
      obtain ⟨w⟩ := PathConnectedSpace.nonempty (X := W)
      exact ⟨ZerothHomotopy.mk ⟨y.1, fun _ => w⟩, rfl⟩
  have h := key.comp (hS W).1
  rw [pi0Map_comp] at h
  exact ((hS PUnit).1.of_comp_iff' _).1 ((congrArg _ (pi0Map_comp _ _)).mpr h)

/-- The space of maps from the first object of the suspension of the circle to the second is not
weakly equivalent to a point. -/
theorem not_isPiBijective_homFiber_circle {Z : Type} [TopologicalSpace Z] [Subsingleton Z]
    (g : C((suspension Circle).homFiber (suspensionObj Circle 0) (suspensionObj Circle 1), Z)) :
    ¬IsPiBijective g := by
  intro h
  let e : C(Circle, _) := toHomFiber (W := Circle)
  have he : IsPiBijective e := isPiBijective_of_inverse e ofHomFiber rfl
    (ContinuousMap.ext fun x => homFiberHomeomorph.right_inv x)
  have : Subsingleton (GenLoop (Fin 1) Z ((g.comp e) 1)) :=
    ⟨fun x y => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩
  have : Subsingleton (HomotopyGroup.Pi 1 Z ((g.comp e) 1)) :=
    inferInstanceAs (Subsingleton (_root_.Quotient _))
  have := ((isPiBijective_comp he h).2 1 1).1.subsingleton
  have : Subsingleton (FundamentalGroup Circle 1) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := Circle) (x := 1)).symm.subsingleton
  exact not_nontrivial_iff_subsingleton.2 this nontrivial_fundamentalGroup_circle

end ComplementaryLemmas
