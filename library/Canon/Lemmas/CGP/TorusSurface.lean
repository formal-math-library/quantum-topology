/-
The decorated torus.
-/
import Canon.CGP.DecoratedSurface
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.Bordism.TorusIntersectionForm

/-!
# The decorated torus

The torus `ℝ² / ℤ²`, with the Lagrangian line of its first winding class, one base point and no
marked point, is a decorated surface for every class of its first cohomology relative to the
base point.  The class of the first angle, with a value `a` in `ℂ / 2ℤ`, takes the value `a` on
the loop that runs once around the first circle; it is not zero when `a` is not.

## Main definitions

* `CGP.torusExtended`: the torus with the Lagrangian line of its first winding class.
* `CGP.torusSurface r ω`: the decorated torus with the class `ω`.
* `CGP.torusClass r a`: the class of the first angle with the value `a`.
* `CGP.torusLoop r`: the loop that runs once around the first circle.

## Main results

* `CGP.evalLoop_torusClass`: the value of `CGP.torusClass r a` on `CGP.torusLoop r` is `a`.
* `CGP.torusClass_ne_zero`: the class `CGP.torusClass r a` is not zero when `a` is not.
-/

open AlgebraicTopology BordismB Manifold

noncomputable section

namespace CGP

/-- The torus `ℝ² / ℤ²` with the Lagrangian line spanned by its first winding class, an extended
surface of genus one. -/
def torusExtended : ExtendedSurface :=
  ⟨flatTorus, Submodule.span ℝ {FlatTorus.windingClassOne ℝ},
    ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
      FlatTorus.isLagrangian_periodForm_span_singleton (FlatTorus.windingClassOne_ne_zero ℝ)⟩⟩

variable (r : ℕ)

/-- The torus, as the complement of its empty set of marked points. -/
abbrev TorusCompl : Type :=
  ↥(MarkedPoint.pt '' (∅ : Set (MarkedPoint r torusExtended.surface)))ᶜ

/-- The base point of the torus, the neutral element, as a set of points of the complement of
the marked points. -/
abbrev torusBase : Set (TorusCompl r) :=
  Subtype.val ⁻¹' Set.range fun _ : Fin 1 => (0 : FlatTorus 2)

/-- The **decorated torus** with the class `ω`: the torus `ℝ² / ℤ²` with the Lagrangian line of
its first winding class, the neutral element as its base point, no marked point, and the class
`ω` of its first cohomology relative to the base point, with coefficients in `ℂ / 2ℤ`. -/
def torusSurface
    (ω : relativeCohomology ℤ (TorusCompl r) (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (torusBase r) 1) : DecoratedSurface r where
  toExtendedSurface := torusExtended
  numComponentsB := 1
  base := fun _ => (0 : FlatTorus 2)
  existsUnique_base x := by
    have : ConnectedSpace torusExtended.surface.carrier :=
      (inferInstance : ConnectedSpace (UnitAddTorus (Fin 2)))
    exact ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial,
      fun j _ => Subsingleton.elim j 0⟩
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _
  base_notMem i := by
    rintro ⟨p, hp, -⟩
    exact hp
  cohomologyClass := ω
  exists_loop p hp := (Set.notMem_empty p hp).elim

/-- The first angle of a point of the torus, as a point of the unit circle. -/
def torusAngle : C(TorusCompl r, Circle) :=
  ⟨fun x => AddCircle.toCircle ((x.1 : FlatTorus 2) 0),
    AddCircle.continuous_toCircle.comp
      ((show Continuous fun q : UnitAddTorus (Fin 2) => q 0 from continuous_apply 0).comp
        (continuous_subtype_val (p := fun x : torusExtended.surface.carrier =>
          x ∈ (MarkedPoint.pt '' (∅ : Set (MarkedPoint r torusExtended.surface)))ᶜ)))⟩

/-- The torus has one base point. -/
theorem subsingleton_torusBase : (torusBase r).Subsingleton := by
  rintro x ⟨i, hi⟩ y ⟨j, hj⟩
  exact Subtype.ext (hi.symm.trans hj)

/-- The class of the first angle of the torus with the value `a`: the pull-back, along the first
angle, of the class of the circle that takes the value `a` on the loop running once
counterclockwise. -/
def torusClass (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    relativeCohomology ℤ (TorusCompl r) (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (torusBase r) 1 :=
  windingClass ℤ (torusAngle r) (torusBase r) (subsingleton_torusBase r) a

/-- The point `(s, 0)` of the torus. -/
def torusPoint (s : ℝ) : TorusCompl r :=
  ⟨(![(s : AddCircle (1 : ℝ)), 0] : UnitAddTorus (Fin 2)), by
    rintro ⟨p, hp, -⟩
    exact hp⟩

theorem torusAngle_torusPoint (s : ℝ) :
    torusAngle r (torusPoint r s) = Circle.exp (2 * Real.pi * s) := by
  change AddCircle.toCircle (s : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one]

/-- The loop `t ↦ (t, 0)` of the torus, which runs once around the first circle. -/
def torusLoop : Path (torusPoint r 0) (torusPoint r 0) where
  toFun t := torusPoint r t
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    show Continuous fun t : unitInterval =>
      (![((t : ℝ) : AddCircle (1 : ℝ)), 0] : UnitAddTorus (Fin 2))
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
    · exact continuous_const
  source' := rfl
  target' := by
    refine Subtype.ext ?_
    show (![((1 : ℝ) : AddCircle (1 : ℝ)), 0] : UnitAddTorus (Fin 2)) =
      ![((0 : ℝ) : AddCircle (1 : ℝ)), 0]
    rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]

/-- The value of the class of the first angle on the loop around the first circle is `a`. -/
theorem evalLoop_torusClass (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (torusBase r)
      (torusLoop r) (torusClass r a) = a := by
  refine (evalLoop_windingClass ℤ (torusAngle r) (torusBase r) (subsingleton_torusBase r) a
    (torusLoop r)).trans ?_
  have h : Circle.fundamentalGroupEquiv (torusAngle r (torusPoint r 0))
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((torusLoop r).map (torusAngle r).continuous))) =
      Multiplicative.ofAdd 1 := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun t : unitInterval => 2 * Real.pi * t, by fun_prop⟩ (fun t => ?_) 1).2 ?_
    · exact (torusAngle_torusPoint r t).symm
    · simp
  rw [h]
  simp

/-- The class of the first angle with a non-zero value is not zero. -/
theorem torusClass_ne_zero {a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (ha : a ≠ 0) :
    torusClass r a ≠ 0 := by
  intro h
  have h1 := evalLoop_torusClass r a
  rw [h, map_zero] at h1
  exact ha h1.symm

end CGP
