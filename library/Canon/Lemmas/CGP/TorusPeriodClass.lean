/-
The classes of the decorated torus with two periods, and their values on the first homology.
-/
import Canon.Lemmas.CGP.TorusSurface
import Canon.Lemmas.FundamentalGroup.FlatTorus
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.SingularCohomology.LoopKronecker
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The decorated torus with two periods

A class of the first cohomology of the torus `ℝ² / ℤ²` relative to its base point is given by
its two periods, the values `a` and `b` on the two circles: it is the sum of the class of the
first angle with the value `a` and of the class of the second angle with the value `b`.  By the
Hurewicz theorem every first homology class of the torus is the class of a loop, and the value
of the class with the periods `a` and `b` on it is `m • a + n • b`, where `m` and `n` are the
winding numbers of the two angles along the loop; the two winding numbers of a non-zero homology
class are not both zero.

## Main definitions

* `CGP.torusAngleTwo r`: the second angle of a point of the torus.
* `CGP.torusPeriodClass r a b`: the class with the periods `a` and `b`, with any coefficients.
* `CGP.torusWinding r x`: the two winding numbers of a first homology class of the torus.
* `CGP.torusComplLoopTwo r`: the loop that runs once around the second circle.
* `CGP.torusCircleOne r`, `CGP.torusCircleTwo r`: the homology classes of the two circles.
* `CGP.torusOfPeriods r a b`: the decorated torus whose class has the periods `a` and `b`.

## Main results

* `CGP.kronecker_forget_loopClass`: the Kronecker pairing of a relative class of degree one
  with the homology class of a loop is the value of the class on the loop.
* `CGP.kronecker_torusPeriodClass`, `CGP.periodHom_torusOfPeriods`: the value of the class with
  the periods `a` and `b` on a homology class with the winding numbers `(m, n)` is
  `m • a + n • b`.
* `CGP.torusWinding_injective`: a first homology class of the torus is determined by its two
  winding numbers; `CGP.torusWinding_zsmul_add_zsmul`: those of `m • c₁ + n • c₂` are `(m, n)`.
* `CGP.isAddTorsionFree_torusHomology`: the first homology of the torus has no torsion.
* `CGP.dense_setOf_intCast_mul_add_ne`: the complement of a line `m α + n β = q` of the complex
  plane of periods is dense.
-/

open AlgebraicTopology BordismB Manifold CategoryTheory

noncomputable section

namespace CGP

variable (r : ℕ)

/-- The second angle of a point of the torus, as a point of the unit circle. -/
def torusAngleTwo : C(TorusCompl r, Circle) :=
  ⟨fun x => AddCircle.toCircle ((x.1 : FlatTorus 2) 1),
    AddCircle.continuous_toCircle.comp
      ((show Continuous fun q : UnitAddTorus (Fin 2) => q 1 from continuous_apply 1).comp
        (continuous_subtype_val (p := fun x : torusExtended.surface.carrier =>
          x ∈ (MarkedPoint.pt '' (∅ : Set (MarkedPoint r torusExtended.surface)))ᶜ)))⟩

/-- The two angles of a point of the torus, as a point of the product of two circles. -/
def torusAngles : C(TorusCompl r, Circle × Circle) :=
  (torusAngle r).prodMk (torusAngleTwo r)

/-- The point of the torus with two given angles. -/
def torusOfAngles : C(Circle × Circle, TorusCompl r) :=
  ⟨fun p => ⟨(![(AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm p.1,
      (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm p.2] :
        UnitAddTorus (Fin 2)), by
      rintro ⟨q, hq, -⟩
      exact hq⟩, by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.comp
        continuous_fst
    · exact (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.comp
        continuous_snd⟩

/-- A point of the torus is the point with its two angles. -/
theorem torusOfAngles_comp_torusAngles :
    (torusOfAngles r).comp (torusAngles r) = ContinuousMap.id (TorusCompl r) := by
  ext x : 1
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · change (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
      (AddCircle.toCircle ((x.1 : FlatTorus 2) 0)) = (x.1 : FlatTorus 2) 0
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.symm_apply_apply]
  · change (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
      (AddCircle.toCircle ((x.1 : FlatTorus 2) 1)) = (x.1 : FlatTorus 2) 1
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.symm_apply_apply]

/-- The torus, as the complement of its empty set of marked points, is path connected. -/
theorem pathConnectedSpace_torusCompl : PathConnectedSpace (TorusCompl r) := by
  have h := FlatTorus.pathConnectedSpace 2
  refine isPathConnected_iff_pathConnectedSpace.1 ?_
  rw [Set.image_empty, Set.compl_empty]
  exact pathConnectedSpace_iff_univ.1 h

section Loop

variable {X : Type} [TopologicalSpace X] {A : Type*} [AddCommGroup A]

/-- The singular simplex of a path of the Hurewicz homomorphism is the singular simplex of the
path on which cochains are evaluated. -/
theorem pathSimplex_eq_ofPath {a b : X} (γ : Path a b) :
    Hurewicz.pathSimplex γ = SingularSimplex.ofPath γ := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [SingularSimplex.toMap_ofPath, Hurewicz.pathSimplex_eq]
  change SingularSimplex.toMap (SingularSimplex.ofMap _) s = _
  rw [SingularSimplex.toMap_ofMap]
  exact Path.extend_apply γ (SingularSimplex.coord_one_mem s)

/-- The Kronecker pairing of a class of the first cohomology of `X` relative to `T` with the
homology class of a loop is the value of the class on the loop. -/
theorem kronecker_forget_loopClass (T : Set X) (c : relativeCohomology ℤ X A T 1) {y : X}
    (γ : Path y y) :
    singularCohomologyB.kronecker ℤ X A 1 (relativeCohomology.forget ℤ X A T 1 c)
      (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) y
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      relativeCohomology.evalLoop ℤ A T γ c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨z, hz, hk⟩ := singularCohomologyB.kronecker_mk_ofPath ℤ
    (Submodule.inclusion (inf_le_right : relativeCocycles ℤ X A T 1 ≤ _) φ) γ
  have hcls : Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) y
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z := by
    have hι : Function.Injective ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyι 1).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply hι
    have e1 := Hurewicz.homologyι_loopClass_mk (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) γ
    have e2 := (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homology_π_ι 1
    have e3 := congrArg (fun f => f.hom z) e2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e3
    rw [e3, hz]
    refine e1.trans ?_
    rw [pathSimplex_eq_ofPath]
    rfl
  rw [hcls]
  exact hk

end Loop

section Periods

variable {A : Type*} [AddCommGroup A]

/-- The class of the torus with the periods `a` and `b`, with coefficients in `A`: the sum of
the class of the first angle with the value `a` and of the class of the second angle with the
value `b`, relative to the base point. -/
def torusPeriodClass (a b : A) : relativeCohomology ℤ (TorusCompl r) A (torusBase r) 1 :=
  windingClass ℤ (torusAngle r) (torusBase r) (subsingleton_torusBase r) a +
    windingClass ℤ (torusAngleTwo r) (torusBase r) (subsingleton_torusBase r) b

/-- The value of the class with the periods `a` and `b` on a loop of the torus is `m • a + n • b`,
where `m` and `n` are the winding numbers of the two angles along the loop. -/
theorem evalLoop_torusPeriodClass (a b : A) {y : TorusCompl r} (γ : Path y y) :
    relativeCohomology.evalLoop ℤ A (torusBase r) γ (torusPeriodClass r a b) =
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (torusAngle r y)
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (γ.map (torusAngle r).continuous)))) • a +
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (torusAngleTwo r y)
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (γ.map (torusAngleTwo r).continuous)))) • b := by
  rw [torusPeriodClass, map_add, evalLoop_windingClass, evalLoop_windingClass]

/-- The first integral homology of the torus. -/
abbrev TorusHomology : Type :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of (TorusCompl r))

/-- Every first homology class of the torus is the class of a loop at the base point: the
Hurewicz theorem. -/
theorem exists_loopClass_eq_torus (x : TorusHomology r) :
    ∃ γ : Path (torusPoint r 0) (torusPoint r 0),
      Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (torusPoint r 0)
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = x := by
  have := pathConnectedSpace_torusCompl r
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ)
    (torusPoint r 0) x
  induction p using Additive.rec with | ofMul p =>
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  exact ⟨γ, rfl⟩

/-- The two winding numbers of a first homology class of the torus: the values on it of the
classes with the periods `(1, 0)` and `(0, 1)`, with integral coefficients. -/
def torusWinding : TorusHomology r →ₗ[ℤ] ℤ × ℤ :=
  (singularCohomologyB.kronecker ℤ (TorusCompl r) ℤ 1
    (relativeCohomology.forget ℤ (TorusCompl r) ℤ (torusBase r) 1
      (torusPeriodClass r (1 : ℤ) 0))).prod
  (singularCohomologyB.kronecker ℤ (TorusCompl r) ℤ 1
    (relativeCohomology.forget ℤ (TorusCompl r) ℤ (torusBase r) 1
      (torusPeriodClass r (0 : ℤ) 1)))

/-- The winding numbers of the homology class of a loop of the torus are the winding numbers of
its two angles. -/
theorem torusWinding_loopClass {y : TorusCompl r} (γ : Path y y) :
    torusWinding r (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) y
        (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) =
      (Multiplicative.toAdd (Circle.fundamentalGroupEquiv (torusAngle r y)
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (γ.map (torusAngle r).continuous)))),
       Multiplicative.toAdd (Circle.fundamentalGroupEquiv (torusAngleTwo r y)
        (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (γ.map (torusAngleTwo r).continuous))))) := by
  refine Prod.ext ?_ ?_
  · change singularCohomologyB.kronecker ℤ (TorusCompl r) ℤ 1 _ _ = _
    rw [kronecker_forget_loopClass, evalLoop_torusPeriodClass]
    simp
  · change singularCohomologyB.kronecker ℤ (TorusCompl r) ℤ 1 _ _ = _
    rw [kronecker_forget_loopClass, evalLoop_torusPeriodClass]
    simp

/-- **The values of a class of the torus.**  The value of the class with the periods `a` and
`b` on a first homology class of the torus with the winding numbers `(m, n)` is
`m • a + n • b`. -/
theorem kronecker_torusPeriodClass (a b : A) (x : TorusHomology r) :
    singularCohomologyB.kronecker ℤ (TorusCompl r) A 1
        (relativeCohomology.forget ℤ (TorusCompl r) A (torusBase r) 1 (torusPeriodClass r a b))
        x =
      (torusWinding r x).1 • a + (torusWinding r x).2 • b := by
  obtain ⟨γ, rfl⟩ := exists_loopClass_eq_torus r x
  rw [kronecker_forget_loopClass, evalLoop_torusPeriodClass, torusWinding_loopClass]

/-- The map induced on first homology by the two angles of the torus is injective: the torus
is the product of two circles. -/
theorem map_torusAngles_injective :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (torusAngles r))).hom := by
  have hid : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (torusAngles r)) ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (torusOfAngles r)) = 𝟙 _ := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, torusOfAngles_comp_torusAngles]
    exact CategoryTheory.Functor.map_id _ _
  intro x y hxy
  have h := congrArg (fun f => f.hom x) hid
  have h' := congrArg (fun f => f.hom y) hid
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
    at h h'
  rw [← h, ← h', hxy]

/-- **The winding numbers detect the first homology of the torus**: a first homology class of
the torus whose two winding numbers vanish is zero, since a loop of the product of two circles
with trivial coordinate loops is trivial. -/
theorem torusWinding_injective : Function.Injective (torusWinding r) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨γ, rfl⟩ := exists_loopClass_eq_torus r x
  rw [torusWinding_loopClass, Prod.mk_eq_zero] at hx
  have hT : FundamentalGroup.map (torusAngles r) (torusPoint r 0)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
    have h1 : FundamentalGroup.torusEquiv (torusAngle r (torusPoint r 0))
        (torusAngleTwo r (torusPoint r 0))
        (FundamentalGroup.map (torusAngles r) (torusPoint r 0)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 1 :=
      Prod.ext (Multiplicative.toAdd.injective hx.1) (Multiplicative.toAdd.injective hx.2)
    exact (FundamentalGroup.torusEquiv _ _).injective (h1.trans (map_one _).symm)
  apply map_torusAngles_injective r
  rw [map_zero, Hurewicz.loopClass_map]
  change Hurewicz.loopClass _ _ (Additive.ofMul (FundamentalGroup.map (torusAngles r)
    (torusPoint r 0) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = 0
  rw [hT]
  exact map_zero _

/-- A first homology class of the torus is zero exactly when its two winding numbers are. -/
theorem torusWinding_eq_zero_iff (x : TorusHomology r) : torusWinding r x = 0 ↔ x = 0 :=
  ⟨fun h => torusWinding_injective r (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

/-- The first homology of the torus has no torsion. -/
theorem isAddTorsionFree_torusHomology : IsAddTorsionFree (TorusHomology r) where
  nsmul_right_injective n hn x y hxy := by
    apply torusWinding_injective r
    have h : n • torusWinding r x = n • torusWinding r y := by
      rw [← map_nsmul, ← map_nsmul]
      exact congrArg _ hxy
    exact nsmul_right_injective hn h

/-- The point `(0, t)` of the torus. -/
def torusPointTwo (t : ℝ) : TorusCompl r :=
  ⟨(![((0 : ℝ) : AddCircle (1 : ℝ)), (t : AddCircle (1 : ℝ))] : UnitAddTorus (Fin 2)), by
    rintro ⟨p, hp, -⟩
    exact hp⟩

/-- The loop `t ↦ (0, t)` of the torus, which runs once around the second circle. -/
def torusComplLoopTwo : Path (torusPoint r 0) (torusPoint r 0) where
  toFun t := torusPointTwo r t
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    show Continuous fun t : unitInterval =>
      (![((0 : ℝ) : AddCircle (1 : ℝ)), ((t : ℝ) : AddCircle (1 : ℝ))] : UnitAddTorus (Fin 2))
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const
    · exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  source' := rfl
  target' := by
    refine Subtype.ext ?_
    show (![((0 : ℝ) : AddCircle (1 : ℝ)), ((1 : ℝ) : AddCircle (1 : ℝ))] :
      UnitAddTorus (Fin 2)) = ![((0 : ℝ) : AddCircle (1 : ℝ)), 0]
    rw [AddCircle.coe_period]

/-- The second angle of the point `(s, 0)` of the torus is `exp 0`. -/
theorem torusAngleTwo_torusPoint (s : ℝ) :
    torusAngleTwo r (torusPoint r s) = Circle.exp 0 := by
  change AddCircle.toCircle ((0 : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, mul_zero]

/-- The first angle of the point `(0, t)` of the torus is `exp 0`. -/
theorem torusAngle_torusPointTwo (t : ℝ) :
    torusAngle r (torusPointTwo r t) = Circle.exp 0 := by
  change AddCircle.toCircle ((0 : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, mul_zero]

/-- The second angle of the point `(0, t)` of the torus is `exp(2π i t)`. -/
theorem torusAngleTwo_torusPointTwo (t : ℝ) :
    torusAngleTwo r (torusPointTwo r t) = Circle.exp (2 * Real.pi * t) := by
  change AddCircle.toCircle (t : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one]

/-- The homology class of the first circle of the torus. -/
def torusCircleOne : TorusHomology r :=
  Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (torusPoint r 0)
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusLoop r))))

/-- The homology class of the second circle of the torus. -/
def torusCircleTwo : TorusHomology r :=
  Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (torusPoint r 0)
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusComplLoopTwo r))))

/-- The winding numbers of the first circle of the torus are `(1, 0)`. -/
theorem torusWinding_torusCircleOne : torusWinding r (torusCircleOne r) = (1, 0) := by
  rw [torusCircleOne, torusWinding_loopClass]
  refine Prod.ext (congrArg Multiplicative.toAdd ?_) (congrArg Multiplicative.toAdd ?_)
  · exact (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun t : unitInterval => 2 * Real.pi * t, by fun_prop⟩
      (fun t => (torusAngle_torusPoint r t).symm) 1).2 (by simp)
  · exact (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun _ : unitInterval => 0, continuous_const⟩
      (fun t => (torusAngleTwo_torusPoint r t).symm) 0).2 (by simp)

/-- The winding numbers of the second circle of the torus are `(0, 1)`. -/
theorem torusWinding_torusCircleTwo : torusWinding r (torusCircleTwo r) = (0, 1) := by
  rw [torusCircleTwo, torusWinding_loopClass]
  refine Prod.ext (congrArg Multiplicative.toAdd ?_) (congrArg Multiplicative.toAdd ?_)
  · exact (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun _ : unitInterval => 0, continuous_const⟩
      (fun t => (torusAngle_torusPointTwo r t).symm) 0).2 (by simp)
  · exact (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun t : unitInterval => 2 * Real.pi * t, by fun_prop⟩
      (fun t => (torusAngleTwo_torusPointTwo r t).symm) 1).2 (by simp)

/-- The winding numbers of the combination `m • c₁ + n • c₂` of the classes of the two circles
of the torus are `(m, n)`. -/
theorem torusWinding_zsmul_add_zsmul (m n : ℤ) :
    torusWinding r (m • torusCircleOne r + n • torusCircleTwo r) = (m, n) := by
  rw [map_add, map_zsmul, map_zsmul, torusWinding_torusCircleOne, torusWinding_torusCircleTwo]
  simp

/-- A first homology class of the torus is the combination of the classes of the two circles
whose coefficients are its winding numbers. -/
theorem eq_zsmul_torusCircleOne_add_zsmul_torusCircleTwo (x : TorusHomology r) :
    x = (torusWinding r x).1 • torusCircleOne r + (torusWinding r x).2 • torusCircleTwo r :=
  torusWinding_injective r (torusWinding_zsmul_add_zsmul r _ _).symm

end Periods

/-- The **decorated torus with the periods `a` and `b`**: the torus `ℝ² / ℤ²`, a closed oriented
surface of genus one, with one base point, no marked point, and the class of its first
cohomology relative to the base point, with coefficients in `ℂ / 2ℤ`, which takes the value `a`
on the first circle and the value `b` on the second. -/
def torusOfPeriods (a b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : DecoratedSurface r :=
  torusSurface r (torusPeriodClass r a b)

/-- The value of the class of the decorated torus with the periods `a` and `b` on a first
homology class with the winding numbers `(m, n)` is `m • a + n • b`. -/
theorem periodHom_torusOfPeriods (a b : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (x : TorusHomology r) :
    (torusOfPeriods r a b).periodHom x =
      (torusWinding r x).1 • a + (torusWinding r x).2 • b :=
  kronecker_torusPeriodClass r a b x

/-- The pairs of complex numbers off a line `m α + n β = q` of the plane, with integers `m` and
`n` not both zero, are dense. -/
theorem dense_setOf_intCast_mul_add_ne (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) (q : ℂ) :
    Dense {p : ℂ × ℂ | (m : ℂ) * p.1 + n * p.2 ≠ q} := by
  have hcompl : {p : ℂ × ℂ | (m : ℂ) * p.1 + n * p.2 ≠ q} =
      {p : ℂ × ℂ | (m : ℂ) * p.1 + n * p.2 = q}ᶜ := rfl
  rw [hcompl, ← interior_eq_empty_iff_dense_compl]
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have hsub : ∀ p' ∈ Metric.ball p ε, (m : ℂ) * p'.1 + n * p'.2 = q := fun p' hp' =>
    (interior_subset (hball hp') : p' ∈ {p : ℂ × ℂ | (m : ℂ) * p.1 + n * p.2 = q})
  have h0 : (m : ℂ) * p.1 + n * p.2 = q := hsub p (Metric.mem_ball_self hε)
  have hε2 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hnorm : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  rcases hmn with hm | hn
  · have hmem : (p.1 + ((ε / 2 : ℝ) : ℂ), p.2) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa using hε⟩
      change dist (p.1 + ((ε / 2 : ℝ) : ℂ)) p.1 < ε
      rwa [dist_eq_norm, add_sub_cancel_left]
    have h1 : (m : ℂ) * (p.1 + ((ε / 2 : ℝ) : ℂ)) + n * p.2 = q := hsub _ hmem
    have h2 : (m : ℂ) * ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination h1 - h0
    exact (mul_ne_zero (Int.cast_ne_zero.2 hm) hε2) h2
  · have hmem : (p.1, p.2 + ((ε / 2 : ℝ) : ℂ)) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa using hε, ?_⟩
      change dist (p.2 + ((ε / 2 : ℝ) : ℂ)) p.2 < ε
      rwa [dist_eq_norm, add_sub_cancel_left]
    have h1 : (m : ℂ) * p.1 + n * (p.2 + ((ε / 2 : ℝ) : ℂ)) = q := hsub _ hmem
    have h2 : (n : ℂ) * ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination h1 - h0
    exact (mul_ne_zero (Int.cast_ne_zero.2 hn) hε2) h2

end CGP
