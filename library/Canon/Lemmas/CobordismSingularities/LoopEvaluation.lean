import Canon.CobordismSingularities.LoopMorphisms

/-!
# Values of symmetric monoidal functors in the loopings at the unit

The values of a symmetric monoidal functor at a closed `i`-morphism and at an `(i + 1)`-morphism
out of the unit, as points of the spaces of the looping, and the target of the second.
-/

namespace CobordismSingularities

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

universe u

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The value of symmetric monoidal functors at a closed `i`-morphism of `A`, as a map to the
objects of the `i`-fold looping. -/
noncomputable def loopObjectsEval (i : Fin n)
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌)
    (hp : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn p)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun A C).core ⟶ loopObjects i C :=
  UnitPart.eval _ p hp C

/-- The value of symmetric monoidal functors at an `(i + 1)`-morphism of `A` out of the unit, as
a map to the arrows out of the unit of the `i`-fold looping. -/
noncomputable def loopUnitArrowsEval (i : Fin n)
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌)
    (hp : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn p)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun A C).core ⟶ loopUnitArrows i C :=
  UnitPart.eval _ p hp C

/-- The target of a cell with trivial boundary and start has trivial boundary. -/
theorem UnitPart.IsTrivialOn.target {i : Fin n}
    {p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌}
    (hp : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn p) :
    (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn
      (((A.obj (1 : ℕ)).map (targetHom i).op).app _ p) := by
  intro l φ hφ
  have e : ((A.obj (1 : ℕ)).map φ.op).app _ (((A.obj (1 : ℕ)).map (targetHom i).op).app _ p) =
      ((A.obj (1 : ℕ)).map (φ ≫ targetHom i).op).app _ p := by
    rw [op_comp, Functor.map_comp]
    rfl
  rw [e]
  exact hp _ ((outOfUnit_comp_targetHom i φ).2 hφ)

/-- The target of the value of a functor at an arrow out of the unit is its value at the target. -/
theorem loopUnitArrowsEval_comp_loopTarget (i : Fin n)
    (p : ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌)
    (hp : (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn p)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    loopUnitArrowsEval i p hp C ≫ loopTarget i C =
      loopObjectsEval i (((A.obj (1 : ℕ)).map (targetHom i).op).app _ p) hp.target C := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans
    (congrArg (fun t => coherentNat.precomp t _) ?_)
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine Prod.ext ?_
    (congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _))
  refine congrArg (fun t => ((A.obj X.1).obj X.2).map _
    (((A.map (SegalGamma.ofFun (m := 1) fun _ => s.down.1.2)).app X.2).app _ t)) ?_
  show ((A.obj (1 : ℕ)).map (s.down.1.1 ≫ targetHom i).op).app _ p = _
  rw [op_comp, Functor.map_comp]
  rfl

end CobordismSingularities
