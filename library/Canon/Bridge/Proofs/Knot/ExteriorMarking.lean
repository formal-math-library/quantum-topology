import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.PeripheralPairInvariance
import Canon.Lemmas.Knot.TubeTopology
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath

/-!
# The boundary torus marks the group of the exterior by a peripheral pair

Let `T` be a zero-framed orientation preserving tube of a knot of the 3-sphere. Two elements of
the group of the exterior of `T` that the inclusion carries to a peripheral pair of the knot are
the classes of the two coordinate loops of the boundary torus of `T`, moved along one path of the
exterior.

## Main result

* `Knot.Tube.exists_path_marking`.
-/

noncomputable section

open Metric FundamentalGroup
open scoped Manifold
open Canon (Torus torusBaseClass)

namespace FundamentalGroup

/-- A homomorphism induced by a map commutes with the changes of base point. -/
theorem mapOfEq_fundamentalGroupMulEquivOfPath {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (g : C(X, Y)) {x x' : X} {y y' : Y} (hy : g x = y) (hy' : g x' = y')
    (δ : Path x x') (a : FundamentalGroup X x) :
    mapOfEq g hy' (fundamentalGroupMulEquivOfPath δ a) =
      fundamentalGroupMulEquivOfPath ((δ.map g.continuous).cast hy.symm hy'.symm)
        (mapOfEq g hy a) := by
  subst hy hy'
  rw [mapOfEq_apply, mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.cast_rfl_rfl]
  exact Canon.map_equivOfPath g δ a

end FundamentalGroup

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The straight loops of the torus go to the loops on the boundary torus of a tube. -/
theorem mapOfEq_torusBaseClass_torusLoop (T : Tube K) (F : C(Torus, ↥K.complement))
    (hF : ∀ x : Torus, ((F x : ↥K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)))
    (h : F 1 = T.basePoint 0) (p q : ℤ) :
    mapOfEq F h (torusBaseClass p q) =
      fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q)) := by
  have h' : F.comp (Canon.torusCurve p q) 1 = T.basePoint 0 :=
    (congrArg F (by simp [Canon.torusCurve, Prod.ext_iff])).trans h
  refine (Canon.mapOfEq_comp _ _ _ _ h' _).trans ((mapOfEq_apply _ _ _).trans ?_)
  refine congrArg Quotient.mk'' (Path.ext (funext fun s => Subtype.ext ?_))
  change ((F (Canon.torusCurve p q (Circle.exp (2 * Real.pi * s))) : ↥K.complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (q * (2 * Real.pi * s),
        Complex.exp (p * (2 * Real.pi * s) * Complex.I))
  refine (hF _).trans ?_
  change T 0 (Complex.arg ((Circle.exp (2 * Real.pi * s) ^ q : Circle) : ℂ),
      ((Circle.exp (2 * Real.pi * s) ^ p : Circle) : ℂ)) = _
  rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, T.apply_arg_exp, Circle.coe_exp]
  push_cast
  rfl

/-- Two elements of the group of the exterior that the inclusion carries to a peripheral pair are
the coordinate classes of the boundary torus, moved along one path. -/
theorem exists_path_marking (T : Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) {b : ↥T.exterior}
    {μ ℓ : FundamentalGroup ↥T.exterior b} (f : C(↥T.exterior, ↥K.complement))
    (hf : ∀ y : ↥T.exterior,
      ((f y : ↥K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y)
    (hp : IsPeripheralPair K (FundamentalGroup.map f b μ) (FundamentalGroup.map f b ℓ))
    (F : C(Torus, ↥T.exterior))
    (hF : ∀ x : Torus, ((F x : ↥T.exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ))) :
    ∃ η : Path (F 1) b, fundamentalGroupMulEquivOfPath η
      (FundamentalGroup.map F 1 (torusBaseClass 1 0)) = μ ∧
      fundamentalGroupMulEquivOfPath η (FundamentalGroup.map F 1 (torusBaseClass 0 1)) = ℓ := by
  obtain rfl : f = T.exteriorInclusion :=
    ContinuousMap.ext fun y => Subtype.ext (hf y)
  have h1 : T.exteriorInclusion.comp F 1 = T.basePoint 0 :=
    Subtype.ext ((hF 1).trans (by simp [basePoint]))
  have hloop := T.mapOfEq_torusBaseClass_torusLoop (T.exteriorInclusion.comp F) hF h1
  have hp0 : IsPeripheralPair K (T.meridianClass 0) (T.parallelClass 0) :=
    ⟨T, hT, hT', Path.refl _, fundamentalGroupMulEquivOfPath_refl _,
      fundamentalGroupMulEquivOfPath_refl _⟩
  obtain ⟨δ, hμ, hℓ⟩ := hp0.exists_path hp
  have hr : T.exteriorRetraction (T.exteriorInclusion b) = b :=
    T.exteriorRetraction_exteriorInclusion b
  have hr0 : T.exteriorRetraction (T.basePoint 0) = F 1 :=
    (congrArg T.exteriorRetraction h1.symm).trans (T.exteriorRetraction_exteriorInclusion _)
  refine ⟨(δ.map T.exteriorRetraction.continuous).cast hr0.symm hr.symm, ?_⟩
  have hback : ∀ g, mapOfEq T.exteriorRetraction hr
      (FundamentalGroup.map T.exteriorInclusion b g) = g := by
    intro g
    induction g using Quotient.inductionOn with | _ l
    refine (mapOfEq_apply _ _ _).trans
      (congrArg Quotient.mk'' (Path.ext (funext fun s => ?_)))
    exact T.exteriorRetraction_exteriorInclusion (l s)
  have key : ∀ (p q : ℤ) (g : FundamentalGroup ↥T.exterior b),
      fundamentalGroupMulEquivOfPath δ
          (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q))) =
        FundamentalGroup.map T.exteriorInclusion b g →
      fundamentalGroupMulEquivOfPath
          ((δ.map T.exteriorRetraction.continuous).cast hr0.symm hr.symm)
          (FundamentalGroup.map F 1 (torusBaseClass p q)) = g := by
    intro p q g h
    have hFF : mapOfEq T.exteriorRetraction hr0 (mapOfEq (T.exteriorInclusion.comp F) h1
        (torusBaseClass p q)) = FundamentalGroup.map F 1 (torusBaseClass p q) := by
      rw [Canon.mapOfEq_comp _ _ _ _
        ((congrArg T.exteriorRetraction h1).trans hr0 :
          (T.exteriorRetraction.comp (T.exteriorInclusion.comp F)) 1 = F 1),
        Canon.mapOfEq_congr (ContinuousMap.ext fun x =>
          T.exteriorRetraction_exteriorInclusion (F x) :
          T.exteriorRetraction.comp (T.exteriorInclusion.comp F) = F) _ rfl,
        mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
    rw [← hFF, ← mapOfEq_fundamentalGroupMulEquivOfPath _ hr0 hr, hloop, h, hback]
  exact ⟨key 1 0 μ hμ, key 0 1 ℓ hℓ⟩

end Knot.Tube
