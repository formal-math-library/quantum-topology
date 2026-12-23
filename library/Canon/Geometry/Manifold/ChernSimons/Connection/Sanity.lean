import Canon.Gauge.GaugeEquivalence
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Geometry.Manifold.ChernSimons.Connection.Widening.Agreement
import Canon.Lemmas.Gauge.DiscreteBundle
import Canon.Lemmas.Gauge.RescaledPlane
import Canon.Lemmas.Gauge.TrivialUnitsBundle
import Canon.Lemmas.Gauge.TrivialUnitsFormInChart
import Canon.Lemmas.Gauge.TrivialUnitsGauge
import Canon.Lemmas.Gauge.UnitsLieAlgebra

/-!
# Tests for the curvature form

Tests for `LieGroup.curvatureForm`, the curvature `Ω = dΘ + ½[Θ ∧ Θ]` of a one-form `Θ` with
values in the Lie algebra of a Lie group, whose value on two vectors is
`Ω(v, w) = dΘ(v, w) + ⁅Θ v, Θ w⁆`.

* `curvatureForm_apply`: on a normed space, with its single chart, the curvature is
  `dΘ(v, w) + ⁅Θ v, Θ w⁆` with the exterior derivative of the normed space.
* `curvatureForm_units_apply`: for the units of a complete normed algebra the bracket is the
  commutator, so that `Ω = dΘ + Θ ∧ Θ`.
* `curvatureForm_swap`, `curvatureForm_zero`: the curvature is antisymmetric, and it vanishes
  for the zero form.
* `curvatureForm_maurerCartan`: the Maurer–Cartan form of the units of a complete normed algebra,
  the connection of the principal bundle over a point, is flat.
* `curvatureForm_planeForm`: the form `x dy` of the abelian group `ℝˣ` has curvature `dx ∧ dy`,
  which is not zero.
* `curvatureForm_quaternionConstForm`: the constant form `i dx + j dy` of the non-zero
  quaternions, which is closed, has curvature `⁅i, j⁆ = 2 k` on the coordinate vectors.
* `curvatureForm_pullback`: the curvature is natural, `Ω(φ^*Θ) = φ^*Ω(Θ)` for a map `φ` of class
  `C²` between manifolds, so that it does not depend on the charts;
  `formInChart_pullback_eventuallyEq` is the statement for the chart expressions, and
  `curvatureForm_pullback_normedSpace` gives the curvature of a form pulled back from a normed
  space, on any manifold, by the formula of the normed space.
* `curvatureForm_pullback_of_contMDiff`: for a smooth form the naturality needs no hypothesis on
  the chart expression, which is then differentiable.
* `curvatureForm_rescaledPlane_planeConstForm`, `curvatureForm_rescaledPlane_planeForm`: on the
  plane with rescaled preferred charts, which differ from point to point, the pullback of `dy`
  is flat and that of `x dy` has curvature `e^{-2 p₁} dx ∧ dy` in the chart at `p`.
* `curvatureForm_unitsForm`: the structure equation on the total space of the trivial principal
  bundle `B × Rˣ` of the units of a complete normed algebra.  The connection `unitsForm A` of a
  potential `A` on the base has the curvature `a⁻¹ (dA + A ∧ A) a` at `(b, a)`; it is horizontal
  (`curvatureForm_unitsForm_vertical`) and equivariant (`curvatureForm_unitsForm_mul_right`),
  and the product connection is flat (`curvatureForm_unitsForm_zero`).

## Tests for smooth principal bundles, connections and the space of connections

Tests for `PrincipalBundle.IsSmooth`, `PrincipalBundle.IsConnection` and
`PrincipalBundle.connections`.  The examples live on the trivial bundle `B × Rˣ` of the units of
a complete normed algebra `R` over a normed space `B`, where a tangent vector at `(b, a)` is a
pair `(u, w)` and `unitsForm A` is the form `(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a`.

* `isSmooth_trivialUnits`, `not_isSmooth_cubeBundle`: the trivial bundle is smooth; the bundle
  `ℝ × ℝˣ` over the line with the projection `(x, a) ↦ x ^ 3` is not.
* `isSmooth_exists_section`, `isSmooth_contMDiff_smul`, `isSmooth_contMDiff_orbit`: a smooth
  principal bundle has smooth local sections, and the action and the orbit maps are smooth.
* `isConnection_existsUnique_sub_orbit`, `isConnection_orbit_injective`,
  `isConnection_smul_eq_zero`, `isConnection_contMDiff_apply`: a connection splits each tangent
  vector into a horizontal and a vertical part, its horizontal spaces are invariant, and its
  values on smooth vector fields are smooth.
* `isConnection_pullback`, `pullback_mem_connections`,
  `curvatureForm_gaugeTransformation_pullback`: the pullback of a connection by a gauge
  transformation, an equivariant diffeomorphism of the total space over the identity of the
  base, is a connection, and its curvature is the pullback of the curvature.
* `isConnection_iff_exists_unitsForm`, `isConnection_unitsForm_iff`, `unitsForm_injective`: the
  connections on the trivial bundle are the forms `unitsForm A` for the smooth one-forms `A` on
  the base with values in the Lie algebra, each for one `A` only.
* `not_isConnection_zero`, `not_isConnection_scaledForm`, `not_isConnection_absForm`: forms that
  fail one of the three laws of a connection; `isConnection_maurerCartan_quaternion`: the
  product connection for a group that is not abelian.
* `lineMap_mem_connections`, `add_mem_connections`, `existsUnique_add_eq`,
  `mem_direction_connections_iff`: the space of connections is affine; the forms of its
  direction, the smooth equivariant horizontal forms, act on it freely and transitively.
* `mem_connections_trivialUnits_iff`, `mem_direction_connections_trivialUnits_iff`,
  `unitsForm_zero_mem_connections`, `zero_notMem_connections`: the space of connections of the
  trivial bundle and its direction; it is not empty and does not contain the zero form.
-/

namespace LieGroup.CurvatureFormSanity

open scoped Manifold ContDiff Quaternion

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

/-- On a normed space, which has a single chart, the curvature of a one-form `Θ` is
`Ω(v, w) = dΘ(v, w) + ⁅Θ v, Θ w⁆`, with `d` the exterior derivative of the normed space. -/
theorem curvatureForm_apply [LieGroup I ∞ G] (Θ : ∀ x : E', TangentSpace 𝓘(ℝ, E') x →L[ℝ] GroupLieAlgebra I G)
    (x v w : E') :
    curvatureForm I 𝓘(ℝ, E') Θ x v w =
      @id (GroupLieAlgebra I G) (extDeriv (fun y : E' ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (Θ y : E' →L[ℝ] E)) x
          ![v, w]) + ⁅Θ x v, Θ x w⁆ := by
  have h : formInChart I 𝓘(ℝ, E') Θ x =
      fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (Θ y : E' →L[ℝ] E) := by
    funext y
    ext u
    simp only [formInChart, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ, mfderiv_id]
    rfl
  simp only [curvatureForm, h, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq,
    modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]

/-- The curvature is antisymmetric: `Ω(v, w) = -Ω(w, v)`. -/
theorem curvatureForm_swap [CompleteSpace E] [LieGroup I ∞ G] [LieGroup I (minSmoothness ℝ 3) G]
    [IsManifold I' ∞ X]
    (Θ : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (x : X)
    (v w : TangentSpace I' x) :
    curvatureForm I I' Θ x v w = -curvatureForm I I' Θ x w v := by
  have h1 : ∀ (η : E' [⋀^Fin 2]→L[ℝ] E) (a b : E'), η ![a, b] = -η ![b, a] := by
    intro η a b
    have h := η.map_swap ![b, a] (i := 0) (j := 1) (by decide)
    have h2 : (![b, a] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![a, b] := by
      funext i
      fin_cases i <;> rfl
    rw [h2] at h
    exact h
  have h3 : @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I I' Θ x) (Set.range I')
      (extChartAt I' x x) ![v, w]) = -@id (GroupLieAlgebra I G) (extDerivWithin
        (formInChart I I' Θ x) (Set.range I') (extChartAt I' x x) ![w, v]) :=
    h1 _ v w
  have h4 : (⁅Θ x v, Θ x w⁆ : GroupLieAlgebra I G) = -⁅Θ x w, Θ x v⁆ := (lie_skew _ _).symm
  exact (congrArg₂ (fun a b : GroupLieAlgebra I G ↦ a + b) h3 h4).trans (neg_add _ _).symm

/-- The zero form has curvature zero. -/
theorem curvatureForm_zero [CompleteSpace E] [LieGroup I ∞ G] [LieGroup I (minSmoothness ℝ 3) G]
    [IsManifold I' ∞ X] (x : X)
    (v w : TangentSpace I' x) :
    curvatureForm I I' (0 : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) x v w = 0 :=
  LieGroup.curvatureForm_zero x v w

end General

section Units

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- For the group of units of a complete normed algebra `R`, whose Lie algebra is `R` with the
commutator, the curvature of a one-form `Θ` on a normed space is the classical
`Ω = dΘ + Θ ∧ Θ`: `Ω(v, w) = dΘ(v, w) + Θ v * Θ w - Θ w * Θ v`. -/
theorem curvatureForm_units_apply
    (Θ : ∀ x : E', TangentSpace 𝓘(ℝ, E') x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (x v w : E') :
    @id R (curvatureForm 𝓘(ℝ, R) 𝓘(ℝ, E') Θ x v w) =
      extDeriv (fun y : E' ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' R (0 : Fin 1)
        (Θ y : E' →L[ℝ] R)) x ![v, w] + (@id R (Θ x v) * @id R (Θ x w) -
          @id R (Θ x w) * @id R (Θ x v)) :=
  (congrArg (@id R) (curvatureForm_apply Θ x v w)).trans
    (congrArg (fun a : R ↦ extDeriv (fun y : E' ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' R
      (0 : Fin 1) (Θ y : E' →L[ℝ] R)) x ![v, w] + a) (Units.lie_eq_mul_sub_mul (Θ x v) (Θ x w)))

/-- The chart expression of the Maurer–Cartan form of `Rˣ` near a unit `x` is
`y ↦ (u ↦ y⁻¹ * u)`. -/
theorem formInChart_maurerCartan (x : Rˣ) :
    formInChart 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.maurerCartan R) x =ᶠ[nhds (x : R)]
      fun y : R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ R R (0 : Fin 1)
        (ContinuousLinearMap.mul ℝ R (Ring.inverse y)) := by
  filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
  obtain ⟨u, rfl⟩ := hy
  ext z
  simp only [formInChart, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Units.mfderivWithin_extChartAt_symm, Ring.inverse_unit, ContinuousLinearMap.mul_apply']
  calc _ = @id R (Units.maurerCartan R ((extChartAt 𝓘(ℝ, R) x).symm (u : R)) (z 0)) := rfl
    _ = (((extChartAt 𝓘(ℝ, R) x).symm (u : R))⁻¹ : Rˣ) * z 0 := Units.maurerCartan_apply _ _
    _ = _ := by rw [Units.extChartAt_symm_val]

/-- The Maurer–Cartan equation.  The left-invariant Maurer–Cartan form `θ_a(v) = a⁻¹ v` of the
group of units `Rˣ` of a complete normed algebra is the connection of the principal bundle
`Rˣ → point`; its curvature `dθ + ½[θ ∧ θ]` vanishes at every point on every pair of vectors. -/
theorem curvatureForm_maurerCartan (x : Rˣ) (v w : R) :
    curvatureForm 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.maurerCartan R) x v w = 0 := by
  have hx : extChartAt 𝓘(ℝ, R) x x = (x : R) := rfl
  simp only [curvatureForm, modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]
  rw [hx, (formInChart_maurerCartan x).extDeriv_eq]
  show extDeriv _ (x : R) ![v, w] +
    @id R (⁅Units.maurerCartan R x v, Units.maurerCartan R x w⁆ :
      GroupLieAlgebra 𝓘(ℝ, R) Rˣ) = (0 : R)
  rw [Units.extDeriv_inverse_mul, Units.lie_eq_mul_sub_mul, Units.maurerCartan_apply,
    Units.maurerCartan_apply]
  noncomm_ring

end Units

/-- The form `x dy` on the plane, with values in the Lie algebra of the abelian group `ℝˣ`, has
curvature `dx ∧ dy`: `Ω(v, w) = v₁ w₂ - w₁ v₂` at every point. -/
theorem curvatureForm_planeForm (p v w : ℝ × ℝ) :
    @id ℝ (curvatureForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) planeForm p v w) = v.1 * w.2 - w.1 * v.2 := by
  refine (curvatureForm_units_apply planeForm p v w).trans ?_
  rw [mul_comm (@id ℝ (planeForm p v)), sub_self, add_zero]
  exact Units.extDeriv_fst_smul_snd p v w

/-- The form `x dy` is not flat: its curvature is not zero on the coordinate vectors, at any
point. -/
theorem curvatureForm_planeForm_ne_zero (p : ℝ × ℝ) :
    curvatureForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) planeForm p (1, 0) (0, 1) ≠ 0 := by
  intro h0
  have h := curvatureForm_planeForm p (1, 0) (0, 1)
  rw [h0] at h
  norm_num at h
  exact zero_ne_one (α := ℝ) h

/-- The constant form `i dx + j dy` on the plane, with values in the Lie algebra of the non-zero
quaternions, is closed, and its curvature on the coordinate vectors is the bracket
`⁅i, j⁆ = i j - j i = 2 k`. -/
theorem curvatureForm_quaternionConstForm (p : ℝ × ℝ) :
    @id ℍ[ℝ] (curvatureForm 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) quaternionConstForm p (1, 0) (0, 1)) =
      Quaternion.ofFour 0 0 0 2 := by
  refine (curvatureForm_units_apply quaternionConstForm p (1, 0) (0, 1)).trans ?_
  have hd : extDeriv (fun y : ℝ × ℝ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℍ[ℝ]
      (0 : Fin 1) (quaternionConstForm y : ℝ × ℝ →L[ℝ] ℍ[ℝ])) p ![(1, 0), (0, 1)] = 0 :=
    Units.extDeriv_const_apply _ p (1, 0) (0, 1)
  rw [hd, zero_add, quaternionConstForm_apply, quaternionConstForm_apply]
  ext <;> simp
  norm_num

section Pullback

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H'' Y]

/-- Near the chart point, the chart expression of the pullback `φ^*Θ` of a one-form `Θ` by a map
`φ` of class `C¹` between manifolds is the pullback of the chart expression of `Θ` by the chart
expression of `φ`; the derivative of the inverse chart is what makes the two agree. -/
theorem formInChart_pullback_eventuallyEq [IsManifold I' 1 X] [IsManifold I'' 1 Y] {φ : X → Y}
    (hφ : ContMDiff I' I'' 1 φ) (Θ : ∀ y : Y, TangentSpace I'' y →L[ℝ] GroupLieAlgebra I G)
    (x : X) :
    formInChart I I' (fun p ↦ Θ (φ p) ∘L mfderiv I' I'' φ p) x =ᶠ[𝓝[range I'] (extChartAt I' x x)]
      fun y ↦ (formInChart I I'' Θ (φ x) (writtenInExtChartAt I' I'' x φ y)).compContinuousLinearMap
        (fderivWithin ℝ (writtenInExtChartAt I' I'' x φ) (range I') y) := by
  filter_upwards [Manifold.eventually_mfderiv_comp_extChartAt_symm hφ x] with y hy
  obtain ⟨hinv, hd⟩ := hy
  ext u
  simp only [formInChart, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_apply]
  have key : ∀ (q q' : Y) (_ : q = q') (a : E''),
      (Θ q : E'' →L[ℝ] E) a = (Θ q' : E'' →L[ℝ] E) a := by
    intro q q' h a
    subst h
    rfl
  exact (congrArg (fun a : E'' ↦ (Θ (φ ((extChartAt I' x).symm y)) : E'' →L[ℝ] E) a)
    (hd (u 0))).trans (key _ _ hinv.symm _)

/-- The curvature is natural.  For a map `φ : X → Y` of class `C²` between manifolds and a
one-form `Θ` on `Y` whose chart expression at `φ x` is differentiable, the curvature of the
pullback `φ^*Θ` at `x` is the pullback of the curvature of `Θ`:
`Ω(φ^*Θ)(v, w) = Ω(Θ)(dφ v, dφ w)`.  In particular the curvature does not depend on the charts:
a diffeomorphism carries the curvature of a form to the curvature of its transform. -/
theorem curvatureForm_pullback [LieGroup I ∞ G] [IsManifold I' ∞ X] [IsManifold I'' ∞ Y]
    [IsManifold I' 1 X] [IsManifold I'' 1 Y] {φ : X → Y}
    (hφ : ContMDiff I' I'' 2 φ) (Θ : ∀ y : Y, TangentSpace I'' y →L[ℝ] GroupLieAlgebra I G)
    (x : X)
    (hΘ : DifferentiableWithinAt ℝ (formInChart I I'' Θ (φ x)) (range I'')
      (extChartAt I'' (φ x) (φ x)))
    (v w : TangentSpace I' x) :
    curvatureForm I I' (fun p ↦ Θ (φ p) ∘L mfderiv I' I'' φ p) x v w =
      curvatureForm I I'' Θ (φ x) (mfderiv I' I'' φ x v) (mfderiv I' I'' φ x w) := by
  have hx : writtenInExtChartAt I' I'' x φ (extChartAt I' x x) = extChartAt I'' (φ x) (φ x) := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hmem : extChartAt I' x x ∈ range I' :=
    extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hev := formInChart_pullback_eventuallyEq (I := I) (G := G) (hφ.of_le one_le_two) Θ x
  have h1 : extDerivWithin (formInChart I I' (fun p ↦ Θ (φ p) ∘L mfderiv I' I'' φ p) x)
      (range I') (extChartAt I' x x) =
      (extDerivWithin (formInChart I I'' Θ (φ x)) (range I'')
        (extChartAt I'' (φ x) (φ x))).compContinuousLinearMap
          (mfderiv I' I'' φ x : E' →L[ℝ] E'') := by
    rw [hev.extDerivWithin_eq (hev.self_of_nhdsWithin hmem)]
    have hpb : extDerivWithin (fun y ↦ (formInChart I I'' Θ (φ x)
          (writtenInExtChartAt I' I'' x φ y)).compContinuousLinearMap
          (fderivWithin ℝ (writtenInExtChartAt I' I'' x φ) (range I') y)) (range I')
          (extChartAt I' x x) =
        (extDerivWithin (formInChart I I'' Θ (φ x)) (range I'')
          (writtenInExtChartAt I' I'' x φ (extChartAt I' x x))).compContinuousLinearMap
          (fderivWithin ℝ (writtenInExtChartAt I' I'' x φ) (range I') (extChartAt I' x x)) :=
      extDerivWithin_pullback (r := 2) (by rwa [hx]) ((contMDiffAt_iff.1 (hφ x)).2)
        (by simp [minSmoothness_of_isRCLikeNormedField]) I'.uniqueDiffOn
        (I'.range_subset_closure_interior hmem) hmem (fun y' _ ↦ mem_range_self _)
    rw [hx, ← (hφ.mdifferentiable (by simp) x).mfderiv] at hpb
    exact hpb
  have h2 : ((mfderiv I' I'' φ x : E' →L[ℝ] E'') ∘ ![(v : E'), w]) =
      ![(mfderiv I' I'' φ x v : E''), mfderiv I' I'' φ x w] := by
    funext i
    fin_cases i <;> rfl
  have h3 : extDerivWithin (formInChart I I' (fun p ↦ Θ (φ p) ∘L mfderiv I' I'' φ p) x)
      (range I') (extChartAt I' x x) ![v, w] =
      extDerivWithin (formInChart I I'' Θ (φ x)) (range I'') (extChartAt I'' (φ x) (φ x))
        ![mfderiv I' I'' φ x v, mfderiv I' I'' φ x w] :=
    (congrArg (fun η : E' [⋀^Fin 2]→L[ℝ] E ↦ η ![(v : E'), w]) h1).trans
      (congrArg (fun m : Fin 2 → E'' ↦ extDerivWithin (formInChart I I'' Θ (φ x)) (range I'')
        (extChartAt I'' (φ x) (φ x)) m) h2)
  exact congrArg (fun a : E ↦ (@id (GroupLieAlgebra I G) a) +
    ⁅Θ (φ x) (mfderiv I' I'' φ x v), Θ (φ x) (mfderiv I' I'' φ x w)⁆) h3

/-- The curvature of a smooth form is natural without further hypothesis: for a map `φ` of class
`C²` between manifolds and a one-form `Θ` on the target whose values on the tangent vectors are a
smooth function on the tangent bundle, `Ω(φ^*Θ)(v, w) = Ω(Θ)(dφ v, dφ w)`. -/
theorem curvatureForm_pullback_of_contMDiff [LieGroup I ∞ G] [IsManifold I' ∞ X]
    [IsManifold I'' ∞ Y] [IsManifold I' 1 X] {φ : X → Y}
    (hφ : ContMDiff I' I'' 2 φ) {Θ : ∀ y : Y, TangentSpace I'' y →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ContMDiff I''.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle I'' Y ↦ @id E (Θ v.1 v.2))
    (x : X) (v w : TangentSpace I' x) :
    curvatureForm I I' (fun p ↦ Θ (φ p) ∘L mfderiv I' I'' φ p) x v w =
      curvatureForm I I'' Θ (φ x) (mfderiv I' I'' φ x v) (mfderiv I' I'' φ x w) :=
  curvatureForm_pullback hφ Θ x (differentiableWithinAt_formInChart hΘ (φ x)) v w

/-- On a normed space, with its single chart, the chart expression of a one-form is the form. -/
theorem formInChart_normedSpace (Θ : ∀ x : E', TangentSpace 𝓘(ℝ, E') x →L[ℝ] GroupLieAlgebra I G)
    (x : E') :
    formInChart I 𝓘(ℝ, E') Θ x =
      fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (Θ y : E' →L[ℝ] E) := by
  funext y
  ext u
  simp only [formInChart, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ, mfderiv_id]
  rfl

/-- The curvature of a one-form pulled back from a normed space, on any manifold and in any
charts: for a map `φ` of class `C²` from a manifold `X` to a normed space and a differentiable
one-form `Θ` on that space,
`Ω(φ^*Θ)(v, w) = dΘ(dφ v, dφ w) + ⁅Θ (dφ v), Θ (dφ w)⁆`, with `d` the exterior derivative of the
normed space. -/
theorem curvatureForm_pullback_normedSpace [LieGroup I ∞ G] [IsManifold I' ∞ X]
    [IsManifold I' 1 X] {φ : X → E''}
    (hφ : ContMDiff I' 𝓘(ℝ, E'') 2 φ)
    (Θ : ∀ y : E'', TangentSpace 𝓘(ℝ, E'') y →L[ℝ] GroupLieAlgebra I G) (x : X)
    (hΘ : DifferentiableAt ℝ (fun y : E'' ↦ @id (E'' →L[ℝ] E) (Θ y)) (φ x))
    (v w : TangentSpace I' x) :
    curvatureForm I I' (fun p ↦ Θ (φ p) ∘L mfderiv I' 𝓘(ℝ, E'') φ p) x v w =
      @id (GroupLieAlgebra I G) (extDeriv (fun y : E'' ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ E'' E (0 : Fin 1) (Θ y : E'' →L[ℝ] E)) (φ x)
          ![mfderiv I' 𝓘(ℝ, E'') φ x v, mfderiv I' 𝓘(ℝ, E'') φ x w]) +
        ⁅Θ (φ x) (mfderiv I' 𝓘(ℝ, E'') φ x v), Θ (φ x) (mfderiv I' 𝓘(ℝ, E'') φ x w)⁆ := by
  have hd : DifferentiableWithinAt ℝ (formInChart I 𝓘(ℝ, E'') Θ (φ x)) (range 𝓘(ℝ, E''))
      (extChartAt 𝓘(ℝ, E'') (φ x) (φ x)) := by
    rw [formInChart_normedSpace]
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E'') (F := E)
      (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp (φ x) hΘ).differentiableWithinAt
  exact (curvatureForm_pullback hφ Θ x hd v w).trans (curvatureForm_apply Θ (φ x) _ _)

end Pullback

section RescaledPlane

open RescaledPlane

/-- On the rescaled plane, whose preferred charts differ from point to point, the pullback of the
closed form `dy` of the plane is flat. -/
theorem curvatureForm_rescaledPlane_planeConstForm (p : RescaledPlane) (v w : ℝ × ℝ) :
    curvatureForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : RescaledPlane ↦
      planeConstForm (toPlane q) ∘L mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toPlane q) p v w = 0 := by
  have hΘ : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ @id (ℝ × ℝ →L[ℝ] ℝ) (planeConstForm y))
      (toPlane p) := differentiableAt_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h := curvatureForm_pullback_normedSpace (I := 𝓘(ℝ, ℝ)) (G := ℝˣ)
    (contMDiff_toPlane.of_le ENat.LEInfty.out) planeConstForm p hΘ v w
  rw [Units.lie_real_eq_zero, add_zero] at h
  exact h.trans (Units.extDeriv_const_apply (E := ℝ × ℝ) (F := ℝ)
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (toPlane p) _ _)

/-- On the rescaled plane the pullback of the form `x dy` of the plane has curvature
`e^{-2 p₁} dx ∧ dy` in the coordinates of the preferred chart at `p`, in which the tangent vectors
are `e^{p₁}` times what they are in the plane. -/
theorem curvatureForm_rescaledPlane_planeForm (p : RescaledPlane) (v w : ℝ × ℝ) :
    @id ℝ (curvatureForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : RescaledPlane ↦
      planeForm (toPlane q) ∘L mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) toPlane q) p v w) =
      (v.1 * w.2 - w.1 * v.2) / scale p ^ 2 := by
  have hΘ : DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ @id (ℝ × ℝ →L[ℝ] ℝ) (planeForm y)) (toPlane p) := by
    show DifferentiableAt ℝ (fun y : ℝ × ℝ ↦ y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) _
    fun_prop
  have h := (curvatureForm_pullback_normedSpace (I := 𝓘(ℝ, ℝ)) (G := ℝˣ)
    (contMDiff_toPlane.of_le ENat.LEInfty.out) planeForm p hΘ v w).trans
      (curvatureForm_apply planeForm (toPlane p) _ _).symm
  refine (congrArg (@id ℝ) h).trans ((curvatureForm_planeForm _ _ _).trans ?_)
  rw [mfderiv_toPlane]
  have hs := scale_ne_zero p
  show (scale p)⁻¹ * v.1 * ((scale p)⁻¹ * w.2) - (scale p)⁻¹ * w.1 * ((scale p)⁻¹ * v.2) = _
  field_simp

end RescaledPlane

section TrivialUnits

open PrincipalBundle Set
open scoped Topology

universe u

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The structure equation on the trivial bundle of units.  The curvature of the connection
`unitsForm A`, the form `(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a` of a potential `A` on the base, is at
`(b, a)` the curvature `dA + A ∧ A` of the potential carried by `Ad a⁻¹`:
`Ω((u, w), (u', w')) = a⁻¹ (dA(u, u') + A u * A u' - A u' * A u) a`, with
`dA(u, u') = A'(u) u' - A'(u') u` for the derivative `A'` of `A` at `b`.  It sees only the
components of the vectors along the base. -/
theorem curvatureForm_unitsForm {A : B → B →L[ℝ] R} {b : B} {A' : B →L[ℝ] B →L[ℝ] R}
    (hA : HasFDerivAt A A' b) (a : Rˣ) (v w : B × R) :
    @id R (curvatureForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
      ((b, a) : (trivial B Rˣ).E) v w) =
      ↑a⁻¹ * (A' v.1 w.1 - A' w.1 v.1 + (A b v.1 * A b w.1 - A b w.1 * A b v.1)) * a :=
  extDerivWithin_formInChart_unitsForm_add_lie hA a v w

/-- The curvature of a connection on the trivial bundle of units is horizontal: it vanishes when
one of the two vectors is tangent to the fibre. -/
theorem curvatureForm_unitsForm_vertical {A : B → B →L[ℝ] R} {b : B}
    {A' : B →L[ℝ] B →L[ℝ] R} (hA : HasFDerivAt A A' b) (a : Rˣ) (ξ : R) (w : B × R) :
    curvatureForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
      ((b, a) : (trivial B Rˣ).E) (0, ξ) w = 0 := by
  have h := curvatureForm_unitsForm hA a (0, ξ) w
  simp only [map_zero, zero_apply, sub_self, zero_mul, mul_zero,
    add_zero] at h
  exact h

/-- The curvature of a connection on the trivial bundle of units is equivariant: its pull-back
by the right translation by a unit `g`, whose derivative is `(u, w) ↦ (u, w g)`, is its
composite with `Ad g⁻¹`. -/
theorem curvatureForm_unitsForm_mul_right {A : B → B →L[ℝ] R} {b : B}
    {A' : B →L[ℝ] B →L[ℝ] R} (hA : HasFDerivAt A A' b) (a g : Rˣ) (v w : B × R) :
    @id R (curvatureForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
      ((b, a * g) : (trivial B Rˣ).E) (v.1, v.2 * g) (w.1, w.2 * g)) =
      ↑g⁻¹ * @id R (curvatureForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm A)
        ((b, a) : (trivial B Rˣ).E) v w) * g := by
  rw [curvatureForm_unitsForm hA (a * g), curvatureForm_unitsForm hA a]
  simp only [mul_inv_rev, Units.val_mul]
  noncomm_ring

/-- The product connection `(u, w) ↦ a⁻¹ w` of the trivial bundle of units, the Maurer–Cartan
form of the fibre, is flat. -/
theorem curvatureForm_unitsForm_zero (p : (trivial B Rˣ).E) (v w : B × R) :
    curvatureForm 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (unitsForm (0 : B → B →L[ℝ] R)) p v w = 0 := by
  have h := curvatureForm_unitsForm (A := (0 : B → B →L[ℝ] R)) (b := (p : B × Rˣ).1)
    (hasFDerivAt_const (0 : B →L[ℝ] R) _) (p : B × Rˣ).2 v w
  simp only [Pi.zero_apply, zero_apply, sub_self, zero_mul, mul_zero,
    add_zero] at h
  exact h

end TrivialUnits

end LieGroup.CurvatureFormSanity

namespace PrincipalBundle.ConnectionSanity

open Bundle MulOpposite Set
open scoped Manifold ContDiff Quaternion Topology

universe u

section General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-! ### Smooth principal bundles -/

omit [LieGroup I ∞ G] in
/-- A smooth principal bundle has a smooth local section through every point of the base. -/
theorem isSmooth_exists_section (hP : P.IsSmooth IM I I') (b : M) :
    ∃ U ∈ 𝓝 b, ∃ s : M → P.E, ContMDiffOn IM I' ∞ s U ∧ ∀ x ∈ U, P.proj (s x) = x := by
  obtain ⟨e, hb, -, -, hsymm⟩ := hP.exists_trivialization b
  refine ⟨e.baseSet, e.open_baseSet.mem_nhds hb, fun x ↦ e.toOpenPartialHomeomorph.symm (x, 1),
    ?_, fun x hx ↦ e.proj_symm_apply' hx⟩
  exact hsymm.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
    fun x hx ↦ e.mem_target.2 hx

omit [LieGroup I ∞ G] in
/-- In a smooth principal bundle every element of the group acts by a smooth map. -/
theorem isSmooth_contMDiff_smul (hP : P.IsSmooth IM I I') (g : G) :
    ContMDiff I' I' ∞ fun p : P.E ↦ op g • p :=
  hP.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)

omit [LieGroup I ∞ G] in
/-- In a smooth principal bundle the orbit map `a ↦ p · a` of every point is smooth. -/
theorem isSmooth_contMDiff_orbit (hP : P.IsSmooth IM I I') (p : P.E) :
    ContMDiff I I' ∞ fun a : G ↦ op a • p :=
  hP.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)

/-! ### Connections -/

variable {hP : P.IsSmooth IM I I'} {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}

/-- A connection splits every tangent vector `v` of the total space into a horizontal and a
vertical part, in one way only: there is exactly one `ξ` in the Lie algebra for which the
difference of `v` and the value at `ξ` of the infinitesimal action is horizontal, namely the
value of the connection on `v`. -/
theorem isConnection_existsUnique_sub_orbit (hΘ : P.IsConnection I I' hP Θ) (p : P.E)
    (v : TangentSpace I' p) :
    ∃! ξ : GroupLieAlgebra I G,
      Θ p (v - @id (TangentSpace I' p) (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ)) = 0 := by
  have h : ∀ ξ : GroupLieAlgebra I G,
      Θ p (v - @id (TangentSpace I' p) (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ)) =
        Θ p v - ξ := fun ξ ↦ (map_sub (Θ p) v _).trans (congrArg (Θ p v - ·) (hΘ.vertical p ξ))
  refine ⟨Θ p v, (h _).trans (sub_self _), fun ξ hξ ↦ ?_⟩
  exact (sub_eq_zero.1 ((h ξ).symm.trans hξ)).symm

/-- The infinitesimal action of the Lie algebra at a point of a bundle with a connection is
injective: the connection is a left inverse. -/
theorem isConnection_orbit_injective (hΘ : P.IsConnection I I' hP Θ) (p : P.E) :
    Function.Injective (mfderiv I I' (fun a : G ↦ op a • p) 1) :=
  Function.LeftInverse.injective (g := fun w ↦ Θ p w) (hΘ.vertical p)

/-- The horizontal spaces of a connection are carried to one another by the action of the
group. -/
theorem isConnection_smul_eq_zero (hΘ : P.IsConnection I I' hP Θ) (g : G) (p : P.E)
    (v : TangentSpace I' p) (hv : Θ p v = 0) :
    Θ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) = 0 := by
  rw [hΘ.equivariant, hv, map_zero]

/-- A connection is a smooth one-form: its values on a smooth map into the tangent bundle, in
particular on a smooth vector field, depend smoothly on the point. -/
theorem isConnection_contMDiff_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N]
    [ChartedSpace K N] (hΘ : P.IsConnection I I' hP Θ) {σ : N → TangentBundle I' P.E}
    (hσ : ContMDiff J I'.tangent ∞ σ) :
    ContMDiff J 𝓘(ℝ, E) ∞ fun x : N ↦ @id E (Θ (σ x).1 (σ x).2) :=
  hΘ.contMDiff.comp hσ

/-! ### Gauge transformations -/

/-- The pullback of a connection by a gauge transformation is a connection: the gauge
transformations act on the space of connections. -/
theorem isConnection_pullback (hΘ : P.IsConnection I I' hP Θ) (φ : P.GaugeTransformation I') :
    P.IsConnection I I' hP (φ.pullback I Θ) := by
  have hφ : ∀ q : P.E, MDifferentiableAt I' I' φ.toDiffeomorph q := fun q ↦
    φ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have key : ∀ (q q' : P.E) (_ : q = q') (c : E'), Θ q c = Θ q' c := by
    intro q q' h c
    rw [h]
  refine ⟨?_, fun g p v ↦ ?_, fun p ξ ↦ ?_⟩
  · exact hΘ.contMDiff.comp (φ.toDiffeomorph.contMDiff.contMDiff_tangentMap le_rfl)
  · have hg : ∀ q : P.E, MDifferentiableAt I' I' (fun q : P.E ↦ op g • q) q := fun q ↦
      (isSmooth_contMDiff_smul hP g).mdifferentiableAt (by simp)
    have e1 : mfderiv I' I' (φ.toDiffeomorph ∘ fun q : P.E ↦ op g • q) p =
        (mfderiv I' I' φ.toDiffeomorph (op g • p)).comp
          (mfderiv I' I' (fun q : P.E ↦ op g • q) p) :=
      mfderiv_comp p (hφ _) (hg p)
    have e2 : mfderiv I' I' ((fun q : P.E ↦ op g • q) ∘ φ.toDiffeomorph) p =
        (mfderiv I' I' (fun q : P.E ↦ op g • q) (φ.toDiffeomorph p)).comp
          (mfderiv I' I' φ.toDiffeomorph p) :=
      mfderiv_comp p (hg _) (hφ p)
    have e3 : (φ.toDiffeomorph ∘ fun q : P.E ↦ op g • q) =
        (fun q : P.E ↦ op g • q) ∘ φ.toDiffeomorph := funext fun q ↦ φ.map_smul g q
    have key3 : ∀ (f f' : P.E → P.E) (_ : f = f') (c : E'),
        (mfderiv I' I' f p : E' →L[ℝ] E') c = (mfderiv I' I' f' p : E' →L[ℝ] E') c := by
      intro f f' h c
      rw [h]
    have e4 : (mfderiv I' I' φ.toDiffeomorph (op g • p) : E' →L[ℝ] E')
        ((mfderiv I' I' (fun q : P.E ↦ op g • q) p : E' →L[ℝ] E') v) =
        (mfderiv I' I' (fun q : P.E ↦ op g • q) (φ.toDiffeomorph p) : E' →L[ℝ] E')
          ((mfderiv I' I' φ.toDiffeomorph p : E' →L[ℝ] E') v) :=
      ((congrArg (fun L : E' →L[ℝ] E' ↦ L v) e1).symm.trans (key3 _ _ e3 v)).trans
        (congrArg (fun L : E' →L[ℝ] E' ↦ L v) e2)
    exact ((key _ _ (φ.map_smul g p) _).trans (congrArg
      (fun c : E' ↦ Θ (op g • φ.toDiffeomorph p) c) e4)).trans
        (hΘ.equivariant g (φ.toDiffeomorph p) (mfderiv I' I' φ.toDiffeomorph p v))
  · have ho : MDifferentiableAt I I' (fun a : G ↦ op a • p) 1 :=
      (isSmooth_contMDiff_orbit hP p).mdifferentiableAt (by simp)
    have e0 : (fun a : G ↦ op a • p) 1 = p := by simp
    have e1 : mfderiv I I' (φ.toDiffeomorph ∘ fun a : G ↦ op a • p) 1 =
        (mfderiv I' I' φ.toDiffeomorph ((fun a : G ↦ op a • p) 1)).comp
          (mfderiv I I' (fun a : G ↦ op a • p) 1) :=
      mfderiv_comp 1 (hφ _) ho
    have e3 : (φ.toDiffeomorph ∘ fun a : G ↦ op a • p) =
        fun a : G ↦ op a • φ.toDiffeomorph p := funext fun a ↦ φ.map_smul a p
    have key2 : ∀ (q q' : P.E) (_ : q = q') (c : E'),
        (mfderiv I' I' φ.toDiffeomorph q : E' →L[ℝ] E') c =
          (mfderiv I' I' φ.toDiffeomorph q' : E' →L[ℝ] E') c := by
      intro q q' h c
      rw [h]
    have key3 : ∀ (f f' : G → P.E) (_ : f = f') (c : E),
        (mfderiv I I' f 1 : E →L[ℝ] E') c = (mfderiv I I' f' 1 : E →L[ℝ] E') c := by
      intro f f' h c
      rw [h]
    have e4 : (mfderiv I' I' φ.toDiffeomorph p : E' →L[ℝ] E')
        ((mfderiv I I' (fun a : G ↦ op a • p) 1 : E →L[ℝ] E') ξ) =
        (mfderiv I I' (fun a : G ↦ op a • φ.toDiffeomorph p) 1 : E →L[ℝ] E') ξ :=
      ((key2 _ _ e0.symm _).trans (congrArg (fun L : E →L[ℝ] E' ↦ L ξ) e1).symm).trans
        (key3 _ _ e3 ξ)
    exact (congrArg (fun c : E' ↦ Θ (φ.toDiffeomorph p) c) e4).trans
      (hΘ.vertical (φ.toDiffeomorph p) ξ)

/-- The curvature of the pullback of a connection by a gauge transformation `φ` is the pullback
of the curvature: `Ω(φ^*Θ)(v, w) = Ω(Θ)(dφ v, dφ w)`. -/
theorem curvatureForm_gaugeTransformation_pullback (hΘ : P.IsConnection I I' hP Θ)
    (φ : P.GaugeTransformation I') (p : P.E) (v w : TangentSpace I' p) :
    LieGroup.curvatureForm I I' (φ.pullback I Θ) p v w =
      LieGroup.curvatureForm I I' Θ (φ.toDiffeomorph p) (mfderiv I' I' φ.toDiffeomorph p v)
        (mfderiv I' I' φ.toDiffeomorph p w) :=
  LieGroup.CurvatureFormSanity.curvatureForm_pullback_of_contMDiff
    (φ.toDiffeomorph.contMDiff.of_le (by decide)) hΘ.contMDiff p v w

/-! ### The affine space of connections -/

/-- A form lies in the space of connections iff it is a connection. -/
theorem mem_connections_iff :
    Θ ∈ P.connections I I' hP ↔ P.IsConnection I I' hP Θ :=
  Iff.rfl

/-- The gauge transformations act on the space of connections: the pullback of a connection by a
gauge transformation lies in the space of connections. -/
theorem pullback_mem_connections (hΘ : Θ ∈ P.connections I I' hP)
    (φ : P.GaugeTransformation I') : φ.pullback I Θ ∈ P.connections I I' hP :=
  isConnection_pullback hΘ φ

/-- The space of connections is convex: the points `(1 - t) Θ₁ + t Θ₂` of the line through two
connections are connections. -/
theorem lineMap_mem_connections {Θ₁ Θ₂ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (h₁ : Θ₁ ∈ P.connections I I' hP) (h₂ : Θ₂ ∈ P.connections I I' hP) (t : ℝ) :
    (1 - t) • Θ₁ + t • Θ₂ ∈ P.connections I I' hP := by
  have h := AffineMap.lineMap_mem t h₁ h₂
  rw [AffineMap.lineMap_apply_module] at h
  exact h

/-- The direction of the space of connections, the vector space on which it is modelled, consists
of the smooth equivariant horizontal one-forms with values in the Lie algebra: those that
vanish on the infinitesimal action. -/
theorem mem_direction_connections_iff
    {Θ₀ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (h₀ : Θ₀ ∈ P.connections I I' hP)
    (Φ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    Φ ∈ (P.connections I I' hP).direction ↔
      ContMDiff I'.tangent 𝓘(ℝ, E) ∞ (fun v : TangentBundle I' P.E ↦ @id E (Φ v.1 v.2)) ∧
      (∀ (g : G) (p : P.E) (v : TangentSpace I' p),
        Φ (op g • p) (mfderiv I' I' (fun q : P.E ↦ op g • q) p v) =
          LieGroup.adjoint I G g⁻¹ (Φ p v)) ∧
      ∀ (p : P.E) (ξ : GroupLieAlgebra I G),
        Φ p (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ) = 0 :=
  ChernSimonsConnectionAgreement.mem_direction_connections_iff hP h₀ Φ

/-- Adding a form of the direction to a connection gives a connection. -/
theorem add_mem_connections {Θ₁ η : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hη : η ∈ (P.connections I I' hP).direction) (h₁ : Θ₁ ∈ P.connections I I' hP) :
    η + Θ₁ ∈ P.connections I I' hP :=
  AffineSubspace.vadd_mem_of_mem_direction hη h₁

/-- Two connections differ by exactly one form of the direction: the forms of the direction act
on the connections freely and transitively. -/
theorem existsUnique_add_eq {Θ₁ Θ₂ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (h₁ : Θ₁ ∈ P.connections I I' hP) (h₂ : Θ₂ ∈ P.connections I I' hP) :
    ∃! η : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G,
      η ∈ (P.connections I I' hP).direction ∧ η + Θ₁ = Θ₂ :=
  ⟨Θ₂ - Θ₁, ⟨AffineSubspace.vsub_mem_direction h₂ h₁, sub_add_cancel Θ₂ Θ₁⟩,
    fun _ hη ↦ eq_sub_of_add_eq hη.2⟩

end General

section TrivialUnits

variable (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
  (R : Type u) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The trivial bundle `B × Rˣ` of the units of a complete normed algebra `R` over a normed space
`B` is a smooth principal bundle. -/
theorem isSmooth_trivialUnits :
    (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) :=
  ⟨contMDiff_proj_trivialUnits B R, exists_trivialization_trivialUnits B R,
    contMDiff_smul_trivialUnits B R⟩

/-- The bundle `ℝ × ℝˣ` over the line with the projection `(x, a) ↦ x ^ 3`, whose projection and
action are smooth, is not a smooth principal bundle: it has no smooth section near `0`. -/
theorem not_isSmooth_cubeBundle :
    ¬ cubeBundle.IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) :=
  fun h ↦ not_exists_section_cubeBundle (isSmooth_exists_section h 0)

variable {B R}
variable {hP : (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))}

/-- For a smooth one-form `A` on `B` with values in `R`, the form
`(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a` at `(b, a)` is a connection on the trivial bundle `B × Rˣ`. -/
theorem isConnection_unitsForm {A : B → B →L[ℝ] R} (hA : ContDiff ℝ ∞ A) :
    (trivial B Rˣ).IsConnection 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP (unitsForm A) :=
  ⟨contMDiff_unitsForm hA, unitsForm_smul A, unitsForm_orbit A⟩

/-- The connections on the trivial bundle `B × Rˣ` are the forms
`(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a` for the smooth one-forms `A` on the base with values in the Lie
algebra `R`. -/
theorem isConnection_iff_exists_unitsForm
    (Θ : ∀ p : (trivial B Rˣ).E,
      TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    (trivial B Rˣ).IsConnection 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP Θ ↔
      ∃ A : B → B →L[ℝ] R, ContDiff ℝ ∞ A ∧ Θ = unitsForm A := by
  constructor
  · intro h
    exact ⟨sectionPullback Θ, contDiff_sectionPullback h.contMDiff,
      eq_unitsForm_of_smul_of_orbit h.equivariant h.vertical⟩
  · rintro ⟨A, hA, rfl⟩
    exact isConnection_unitsForm hA

/-- The one-form `A` on the base is determined by the connection `unitsForm A`: its value at `b`
on `u` is the value of the connection at `(b, 1)` on `(u, 0)`. -/
theorem unitsForm_injective : Function.Injective (unitsForm (B := B) (R := R)) := fun A A' h ↦ by
  rw [← sectionPullback_unitsForm A, h, sectionPullback_unitsForm]

/-- The form `unitsForm A` is a connection only if `A` is smooth. -/
theorem isConnection_unitsForm_iff (A : B → B →L[ℝ] R) :
    (trivial B Rˣ).IsConnection 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP (unitsForm A) ↔
      ContDiff ℝ ∞ A := by
  refine ⟨fun h ↦ ?_, isConnection_unitsForm⟩
  obtain ⟨A', hA', e⟩ := (isConnection_iff_exists_unitsForm (unitsForm A)).1 h
  rw [unitsForm_injective e]
  exact hA'

/-- A form lies in the space of connections of the trivial bundle `B × Rˣ` iff it is
`(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a` for a smooth one-form `A` on the base with values in `R`. -/
theorem mem_connections_trivialUnits_iff
    (Θ : ∀ p : (trivial B Rˣ).E,
      TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    Θ ∈ (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP ↔
      ∃ A : B → B →L[ℝ] R, ContDiff ℝ ∞ A ∧ Θ = unitsForm A :=
  isConnection_iff_exists_unitsForm Θ

/-- The product connection `(u, w) ↦ a⁻¹ w`, the Maurer–Cartan form of the fibre, lies in the
space of connections of the trivial bundle, which is therefore not empty. -/
theorem unitsForm_zero_mem_connections :
    unitsForm (0 : B → B →L[ℝ] R) ∈
      (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP :=
  isConnection_unitsForm contDiff_const

/-- The direction of the space of connections of the trivial bundle `B × Rˣ` consists of the
differences of `unitsForm A`, for the smooth one-forms `A` on the base with values in `R`, and the
product connection: the forms `(u, w) ↦ a⁻¹ (A b u) a`. -/
theorem mem_direction_connections_trivialUnits_iff
    (Φ : ∀ p : (trivial B Rˣ).E,
      TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    Φ ∈ ((trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP).direction ↔
      ∃ A : B → B →L[ℝ] R, ContDiff ℝ ∞ A ∧ Φ = unitsForm A - unitsForm 0 := by
  rw [← AffineSubspace.vadd_mem_iff_mem_direction Φ (unitsForm_zero_mem_connections (hP := hP)),
    mem_connections_trivialUnits_iff]
  exact exists_congr fun A ↦ and_congr_right fun _ ↦ eq_sub_iff_add_eq.symm

end TrivialUnits

section Line

/-- The zero form is not a connection on the trivial bundle `ℝ × ℝˣ`. -/
theorem not_isConnection_zero
    (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :
    ¬ (trivial ℝ ℝˣ).IsConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP 0 := fun h ↦
  one_ne_zero (α := ℝ) (h.vertical ((0, 1) : ℝ × ℝˣ) (1 : ℝ)).symm

/-- The form `(u, w) ↦ a⁻¹ w + a u` on `ℝ × ℝˣ`, which is smooth and restricts to the
Maurer–Cartan form on the fibres, is not a connection: it is not equivariant. -/
theorem not_isConnection_scaledForm
    (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :
    ¬ (trivial ℝ ℝˣ).IsConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP scaledForm := fun h ↦
  not_scaledForm_smul h.equivariant

/-- The form `(u, w) ↦ a⁻¹ w + |b| u` on `ℝ × ℝˣ`, which is equivariant and restricts to the
Maurer–Cartan form on the fibres, is not a connection: it is not smooth. -/
theorem not_isConnection_absForm
    (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :
    ¬ (trivial ℝ ℝˣ).IsConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP
      (unitsForm fun b : ℝ ↦ |b| • ContinuousLinearMap.id ℝ ℝ) := fun h ↦ by
  have h1 := isConnection_contMDiff_apply h
    (contMDiff_trivialUnits_section (1 : ℝˣ) ((1, 0) : ℝ × ℝ))
  exact not_contMDiff_abs (h1.congr fun b ↦ (unitsForm_abs_apply b).symm)

/-- The zero form does not lie in the space of connections of `ℝ × ℝˣ`, which is therefore not a
linear subspace of the space of forms. -/
theorem zero_notMem_connections
    (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :
    (0 : ∀ p : (trivial ℝ ℝˣ).E,
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) ∉
        (trivial ℝ ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP :=
  not_isConnection_zero hP

/-- The form `(u, w) ↦ a⁻¹ w + a u`, which is not equivariant, does not lie in the space of
connections of `ℝ × ℝˣ`. -/
theorem scaledForm_notMem_connections
    (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :
    scaledForm ∉ (trivial ℝ ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP :=
  not_isConnection_scaledForm hP

/-- The form `(u, w) ↦ a⁻¹ w + |b| u`, which is not smooth, does not lie in the space of
connections of `ℝ × ℝˣ`. -/
theorem absForm_notMem_connections
    (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :
    (unitsForm fun b : ℝ ↦ |b| • ContinuousLinearMap.id ℝ ℝ) ∉
      (trivial ℝ ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP :=
  not_isConnection_absForm hP

/-- The product connection `(u, w) ↦ a⁻¹ w` lies in the space of connections of `ℝ × ℝˣ`. -/
theorem maurerCartan_mem_connections
    (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :
    unitsForm (0 : ℝ → ℝ →L[ℝ] ℝ) ∈
      (trivial ℝ ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP :=
  unitsForm_zero_mem_connections

end Line

/-- The product connection `(u, w) ↦ a⁻¹ w` of the trivial bundle `ℝ × ℍˣ` of the non-zero
quaternions over the line is a connection; there the adjoint action is not trivial. -/
theorem isConnection_maurerCartan_quaternion
    (hP : (trivial ℝ (ℍ[ℝ])ˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℍ[ℝ]))) :
    (trivial ℝ (ℍ[ℝ])ˣ).IsConnection 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℍ[ℝ])) hP
      (unitsForm (0 : ℝ → ℝ →L[ℝ] ℍ[ℝ])) :=
  isConnection_unitsForm contDiff_const

/-! ### The group of gauge transformations and the gauge equivalence classes

The gauge transformations of a principal bundle form a group of maps that move each point inside
its fibre.  On the trivial bundle of the units of `R` they are the left multiplications of the
fibres by the smooth maps from the base to the group, which are the gauge transformations of
`Gauge.GaugeTransformation`, and they act on the potential of a connection by the rule
`g⁻¹ A g + g⁻¹ dg`; a translation of the base and the inversion of the fibres are not gauge
transformations.  The gauge equivalence classes are the orbits of this action: over a point there
is one class, over the line two different connections share a class, and over the plane the flat
class is not the only one. -/

section GaugeGroup

variable {G : Type*} [TopologicalSpace G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E]

/-- The identity of the total space is a gauge transformation. -/
theorem exists_gaugeTransformation_id :
    ∃ φ : P.GaugeTransformation I', ∀ p : P.E, φ.toDiffeomorph p = p :=
  ⟨⟨Diffeomorph.refl I' P.E ∞, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- The composite of two gauge transformations is a gauge transformation. -/
theorem exists_gaugeTransformation_comp (φ ψ : P.GaugeTransformation I') :
    ∃ χ : P.GaugeTransformation I',
      ∀ p : P.E, χ.toDiffeomorph p = φ.toDiffeomorph (ψ.toDiffeomorph p) :=
  ⟨⟨ψ.toDiffeomorph.trans φ.toDiffeomorph,
    fun p ↦ (φ.proj_apply _).trans (ψ.proj_apply p),
    fun g p ↦ (congrArg φ.toDiffeomorph (ψ.map_smul g p)).trans (φ.map_smul g _)⟩, fun _ ↦ rfl⟩

/-- The inverse of a gauge transformation is a gauge transformation: the gauge transformations
of a principal bundle form a group. -/
theorem exists_gaugeTransformation_inv (φ : P.GaugeTransformation I') :
    ∃ χ : P.GaugeTransformation I', ∀ p : P.E,
      χ.toDiffeomorph (φ.toDiffeomorph p) = p ∧ φ.toDiffeomorph (χ.toDiffeomorph p) = p :=
  ⟨⟨φ.toDiffeomorph.symm,
    fun p ↦ by
      have h := φ.proj_apply (φ.toDiffeomorph.symm p)
      rw [Diffeomorph.apply_symm_apply] at h
      exact h.symm,
    fun g p ↦ by
      apply φ.toDiffeomorph.injective
      show φ.toDiffeomorph (φ.toDiffeomorph.symm (op g • p)) =
        φ.toDiffeomorph (op g • φ.toDiffeomorph.symm p)
      rw [Diffeomorph.apply_symm_apply, φ.map_smul, Diffeomorph.apply_symm_apply]⟩,
    fun p ↦ ⟨Diffeomorph.symm_apply_apply _ p, Diffeomorph.apply_symm_apply _ p⟩⟩

/-- A gauge transformation moves every point inside its fibre: it is multiplication by a unique
element of the group, which depends on the point. -/
theorem existsUnique_gaugeTransformation_apply_eq_smul (φ : P.GaugeTransformation I') (p : P.E) :
    ∃! g : G, φ.toDiffeomorph p = op g • p := by
  obtain ⟨g, hg⟩ := P.exists_smul_eq (φ.proj_apply p).symm
  refine ⟨g, hg.symm, fun g' hg' ↦ ?_⟩
  have h : op (g⁻¹ * g') • (op g • p) = op g • p := by
    rw [← mul_smul, ← op_mul, mul_inv_cancel_left, ← hg', hg]
  exact inv_mul_eq_one.mp (P.eq_one_of_smul_eq h) |>.symm

/-- Two gauge transformations with the same underlying map are equal. -/
theorem gaugeTransformation_ext {φ ψ : P.GaugeTransformation I'}
    (h : ∀ p : P.E, φ.toDiffeomorph p = ψ.toDiffeomorph p) : φ = ψ := by
  cases φ with | mk f hf hf' =>
  cases ψ with | mk f' _ _ =>
  have : f = f' := Diffeomorph.ext h
  subst this
  rfl

end GaugeGroup

section GaugeTrivialUnits

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- On the trivial bundle of the units of `R` over `B`, every smooth map `g` from the base to the
group gives a gauge transformation: left multiplication of the fibre over `b` by `g b`. -/
theorem exists_gaugeTransformation_trivialUnits {g : B → Rˣ}
    (hg : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ g) :
    ∃ φ : (trivial B Rˣ).GaugeTransformation (𝓘(ℝ, B).prod 𝓘(ℝ, R)),
      ∀ (b : B) (a : Rˣ), φ.toDiffeomorph (b, a) = (b, g b * a) :=
  ⟨⟨{ toFun := fun q : B × Rˣ ↦ (q.1, g q.1 * q.2)
      invFun := fun q : B × Rˣ ↦ (q.1, (g q.1)⁻¹ * q.2)
      left_inv := fun _ ↦ Prod.ext rfl (inv_mul_cancel_left _ _)
      right_inv := fun _ ↦ Prod.ext rfl (mul_inv_cancel_left _ _)
      contMDiff_toFun := (contMDiff_fst (M := B) (N := Rˣ)).prodMk
        ((hg.comp contMDiff_fst).mul contMDiff_snd)
      contMDiff_invFun := (contMDiff_fst (M := B) (N := Rˣ)).prodMk
        ((hg.comp contMDiff_fst).inv.mul contMDiff_snd) },
    fun _ ↦ rfl, fun _ _ ↦ Prod.ext rfl (mul_assoc _ _ _).symm⟩, fun _ _ ↦ rfl⟩

/-- Every gauge transformation of the trivial bundle of the units of `R` over `B` is left
multiplication of the fibres by a unique map `g` from the base to the group, and `g` is smooth:
the gauge transformations of a trivial bundle are the smooth maps from the base to the group. -/
theorem existsUnique_gaugeTransformation_trivialUnits_eq
    (φ : (trivial B Rˣ).GaugeTransformation (𝓘(ℝ, B).prod 𝓘(ℝ, R))) :
    ∃! g : B → Rˣ, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ g ∧
      ∀ (b : B) (a : Rˣ), φ.toDiffeomorph (b, a) = (b, g b * a) := by
  have h1 : ∀ b : B, (φ.toDiffeomorph (b, 1) : B × Rˣ).1 = b := fun b ↦ φ.proj_apply (b, 1)
  have h2 : ∀ (b : B) (a : Rˣ), φ.toDiffeomorph (b, a) =
      (b, (φ.toDiffeomorph (b, 1) : B × Rˣ).2 * a) := fun b a ↦ by
    have h : φ.toDiffeomorph (b, 1 * a) = ((φ.toDiffeomorph (b, 1) : B × Rˣ).1,
        (φ.toDiffeomorph (b, 1) : B × Rˣ).2 * a) :=
      φ.map_smul a (show (trivial B Rˣ).E from (b, 1))
    rw [one_mul, h1] at h
    exact h
  refine ⟨fun b ↦ (φ.toDiffeomorph (b, 1) : B × Rˣ).2, ⟨?_, h2⟩, fun g' hg' ↦ funext fun b ↦ ?_⟩
  · exact (contMDiff_snd (M := B) (N := Rˣ)).comp (φ.toDiffeomorph.contMDiff.comp
      ((contMDiff_id (M := B)).prodMk contMDiff_const))
  · have h := hg'.2 b 1
    rw [mul_one] at h
    exact (congrArg Prod.snd h).symm

/-- The gauge group of the trivial bundle is the group of smooth maps from the base to the group
under pointwise multiplication: the composite of the left multiplications of the fibres by `g`
and by `h` is the left multiplication by the pointwise product `g * h`. -/
theorem gaugeTransformation_trivialUnits_comp_eq {g h : B → Rˣ}
    {φ ψ χ : (trivial B Rˣ).GaugeTransformation (𝓘(ℝ, B).prod 𝓘(ℝ, R))}
    (hφ : ∀ (b : B) (a : Rˣ), φ.toDiffeomorph (b, a) = (b, g b * a))
    (hψ : ∀ (b : B) (a : Rˣ), ψ.toDiffeomorph (b, a) = (b, h b * a))
    (hχ : ∀ p : (trivial B Rˣ).E, χ.toDiffeomorph p = φ.toDiffeomorph (ψ.toDiffeomorph p))
    (b : B) (a : Rˣ) : χ.toDiffeomorph (b, a) = (b, (g * h) b * a) :=
  ((hχ _).trans ((congrArg φ.toDiffeomorph (hψ b a)).trans (hφ b (h b * a)))).trans
    (Prod.ext rfl (mul_assoc (g b) (h b) a).symm)

/-- The gauge transformations of the trivial bundle of the units of `R` over `B` are those of
`Gauge.GaugeTransformation` for the group of all invertible elements of `R`: a smooth map `g`
from `B` to `R` with invertible values is the left multiplication of the fibres by `g` for a
unique gauge transformation of the bundle. -/
theorem existsUnique_gaugeTransformation_of_gauge
    (g : Gauge.GaugeTransformation 𝓘(ℝ, B) B (⊤ : Submonoid R)) :
    ∃! φ : (trivial B Rˣ).GaugeTransformation (𝓘(ℝ, B).prod 𝓘(ℝ, R)),
      ∀ (b : B) (a : Rˣ), (φ.toDiffeomorph (b, a) : B × Rˣ).1 = b ∧
        (((φ.toDiffeomorph (b, a) : B × Rˣ).2 : Rˣ) : R) = g b * a := by
  have hu : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ fun b : B ↦ (g.isUnit' b).unit :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val g.smooth'
  obtain ⟨φ, hφ⟩ := exists_gaugeTransformation_trivialUnits hu
  refine ⟨φ, fun b a ↦ ?_, fun ψ hψ ↦ gaugeTransformation_ext fun p ↦ ?_⟩
  · rw [hφ b a]
    exact ⟨rfl, rfl⟩
  · obtain ⟨b, a⟩ := p
    rw [hφ b a]
    exact Prod.ext (hψ b a).1 (Units.ext (hψ b a).2)

/-- Conversely every gauge transformation of the trivial bundle of the units of `R` over `B` is
the left multiplication of the fibres by a unique gauge transformation in the sense of
`Gauge.GaugeTransformation`, for the group of all invertible elements of `R`. -/
theorem existsUnique_gauge_of_gaugeTransformation
    (φ : (trivial B Rˣ).GaugeTransformation (𝓘(ℝ, B).prod 𝓘(ℝ, R))) :
    ∃! g : Gauge.GaugeTransformation 𝓘(ℝ, B) B (⊤ : Submonoid R),
      ∀ (b : B) (a : Rˣ), (((φ.toDiffeomorph (b, a) : B × Rˣ).2 : Rˣ) : R) = g b * a := by
  obtain ⟨u, ⟨hu, hφ⟩, -⟩ := existsUnique_gaugeTransformation_trivialUnits_eq φ
  refine ⟨⟨fun b ↦ (u b : R), Units.contMDiff_val.comp hu, fun _ ↦ Submonoid.mem_top _,
    fun b ↦ (u b).isUnit, fun _ ↦ Submonoid.mem_top _⟩, fun b a ↦ ?_, fun g' hg' ↦ ?_⟩
  · rw [hφ b a]
    rfl
  · have h : g'.toFun = fun b ↦ (u b : R) := funext fun b ↦ by
      have h1 := hg' b 1
      rw [hφ b 1] at h1
      simpa using h1.symm
    cases g' with | mk f _ _ _ _ =>
    subst h
    rfl

/-- The source's rule for the action of the gauge group.  On the trivial bundle of the units the
gauge transformation `(b, a) ↦ (b, g b * a)` pulls the connection with potential `A` back to the
connection with potential `g⁻¹ A g + g⁻¹ dg`: this is the value of the pullback along the unit
section, on the horizontal vector `u` at `b`. -/
theorem pullback_unitsForm_section_apply {g : B → Rˣ} (hg : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ g)
    {φ : (trivial B Rˣ).GaugeTransformation (𝓘(ℝ, B).prod 𝓘(ℝ, R))}
    (hφ : ∀ (b : B) (a : Rˣ), φ.toDiffeomorph (b, a) = (b, g b * a))
    (A : B → B →L[ℝ] R) (b u : B) :
    @id R (φ.pullback 𝓘(ℝ, R) (unitsForm A) ((b, 1) : (trivial B Rˣ).E) ((u, 0) : B × R)) =
      ↑(g b)⁻¹ * A b u * ↑(g b) + ↑(g b)⁻¹ * fderiv ℝ (fun x : B ↦ (g x : R)) b u := by
  have aux : ∀ (f : (trivial B Rˣ).E → (trivial B Rˣ).E)
      (_ : f = fun q : B × Rˣ ↦ (q.1, g q.1 * q.2)),
      @id R (unitsForm A (f ((b, 1) : B × Rˣ))
        (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) f ((b, 1) : B × Rˣ)
          ((u, 0) : B × R))) =
        ↑(g b)⁻¹ * A b u * ↑(g b) + ↑(g b)⁻¹ * fderiv ℝ (fun x : B ↦ (g x : R)) b u := by
    intro f hf
    subst hf
    refine (congrArg (fun v : B × R ↦ unitsFormAt A ((b, g b * 1) : B × Rˣ) v)
      (mfderiv_gauge_trivialUnits hg b u)).trans ?_
    rw [unitsFormAt_apply]
    simp only [mul_one]
    rw [add_comm, mul_assoc]
  exact aux _ (funext fun q ↦ hφ q.1 q.2)

end GaugeTrivialUnits

section GaugeClasses

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'}

omit [LieGroup I ∞ G] [IsManifold I' ∞ P.E] in
/-- The pullback by a gauge transformation whose underlying map is the identity is the
identity. -/
theorem pullback_eq_self_of_forall_eq (φ : P.GaugeTransformation I')
    (h : ∀ p : P.E, φ.toDiffeomorph p = p)
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) : φ.pullback I Θ = Θ := by
  have aux : ∀ (f : P.E → P.E) (_ : f = id) (p : P.E),
      (Θ (f p)).comp (mfderiv I' I' f p) = Θ p := by
    intro f hf p
    subst hf
    rw [mfderiv_id]
    exact ContinuousLinearMap.comp_id _
  exact funext fun p ↦ aux _ (funext h) p

omit [LieGroup I ∞ G] [IsManifold I' ∞ P.E] in
/-- The pullback by a composite of gauge transformations is the composite of the pullbacks, in
the opposite order: `(φ ∘ ψ)^* Θ = ψ^* (φ^* Θ)`. -/
theorem pullback_eq_pullback_pullback (φ ψ χ : P.GaugeTransformation I')
    (h : ∀ p : P.E, χ.toDiffeomorph p = φ.toDiffeomorph (ψ.toDiffeomorph p))
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    χ.pullback I Θ = ψ.pullback I (φ.pullback I Θ) := by
  have aux : ∀ (f g k : P.E → P.E) (_ : k = f ∘ g) (p : P.E)
      (_ : MDifferentiableAt I' I' f (g p)) (_ : MDifferentiableAt I' I' g p),
      (Θ (k p)).comp (mfderiv I' I' k p) =
        ((Θ (f (g p))).comp (mfderiv I' I' f (g p))).comp (mfderiv I' I' g p) := by
    intro f g k hk p hf hg
    subst hk
    rw [mfderiv_comp p hf hg]
    rfl
  exact funext fun p ↦ aux _ _ _ (funext h) p
    (φ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    (ψ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))

/-- Every gauge equivalence class is the class of a connection. -/
theorem gaugeClasses_exists_mk_eq (c : P.gaugeClasses I I' hP) :
    ∃ Θ : P.connections I I' hP, gaugeClasses.mk Θ = c :=
  Quot.exists_rep c

/-- Two connections have the same gauge equivalence class exactly when one is the pullback of
the other by a gauge transformation: the relation that defines the classes is already an
equivalence relation, the gauge transformations being a group that acts on the connections. -/
theorem gaugeClasses_mk_eq_mk_iff (Θ Θ' : P.connections I I' hP) :
    gaugeClasses.mk Θ = gaugeClasses.mk Θ' ↔ ∃ φ : P.GaugeTransformation I',
      (Θ' : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) = φ.pullback I Θ := by
  refine ⟨fun h ↦ ?_, fun h ↦ Quot.sound h⟩
  have key : ∀ a b : P.connections I I' hP,
      Relation.EqvGen (fun Θ Θ' : P.connections I I' hP ↦ ∃ φ : P.GaugeTransformation I',
        (Θ' : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) = φ.pullback I Θ) a b →
      ∃ φ : P.GaugeTransformation I',
        (b : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) = φ.pullback I a := by
    intro a b hab
    induction hab with
    | rel x y hxy => exact hxy
    | refl x =>
      obtain ⟨φ, hφ⟩ := exists_gaugeTransformation_id (P := P) (I' := I')
      exact ⟨φ, (pullback_eq_self_of_forall_eq φ hφ _).symm⟩
    | symm x y _ ih =>
      obtain ⟨φ, hφ⟩ := ih
      obtain ⟨χ, hχ⟩ := exists_gaugeTransformation_inv φ
      obtain ⟨ι, hι⟩ := exists_gaugeTransformation_comp φ χ
      refine ⟨χ, ?_⟩
      rw [hφ, ← pullback_eq_pullback_pullback φ χ ι hι,
        pullback_eq_self_of_forall_eq ι fun p ↦ (hι p).trans (hχ p).2]
    | trans x y z _ _ ih₁ ih₂ =>
      obtain ⟨φ, hφ⟩ := ih₁
      obtain ⟨ψ, hψ⟩ := ih₂
      obtain ⟨χ, hχ⟩ := exists_gaugeTransformation_comp φ ψ
      exact ⟨χ, by rw [hψ, hφ, ← pullback_eq_pullback_pullback φ ψ χ hχ]⟩
  exact key _ _ (Quot.eqvGen_exact h)

/-- Flatness is a property of the gauge equivalence class: if two connections have the same
class and the curvature of the first vanishes, then so does the curvature of the second. -/
theorem curvatureForm_eq_zero_of_gaugeClasses_mk_eq {Θ Θ' : P.connections I I' hP}
    (h : gaugeClasses.mk Θ = gaugeClasses.mk Θ')
    (hΘ : ∀ (p : P.E) (v w : TangentSpace I' p), LieGroup.curvatureForm I I' Θ.1 p v w = 0)
    (p : P.E) (v w : TangentSpace I' p) : LieGroup.curvatureForm I I' Θ'.1 p v w = 0 := by
  obtain ⟨φ, hφ⟩ := (gaugeClasses_mk_eq_mk_iff Θ Θ').mp h
  have h1 := curvatureForm_gaugeTransformation_pullback Θ.2 φ p v w
  rw [hΘ] at h1
  have h2 : LieGroup.curvatureForm I I' Θ'.1 p v w =
      LieGroup.curvatureForm I I' (φ.pullback I Θ.1) p v w :=
    congrArg (fun Ψ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G ↦
      LieGroup.curvatureForm I I' Ψ p v w) hφ
  exact h2.trans h1

end GaugeClasses

section GaugeClassesTrivialUnits

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Over a base reduced to a point the trivial bundle of the units has exactly one gauge
equivalence class of connections: its only connection is the Maurer–Cartan form of the group. -/
theorem nonempty_unique_gaugeClasses_of_subsingleton [Subsingleton B]
    (hP : (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))) :
    Nonempty (Unique ((trivial B Rˣ).gaugeClasses 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP)) := by
  have h0 : (trivial B Rˣ).IsConnection 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP
      (unitsForm (0 : B → B →L[ℝ] R)) :=
    isConnection_unitsForm contDiff_const
  have hall : ∀ Θ : (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP,
      Θ = ⟨unitsForm (0 : B → B →L[ℝ] R), h0⟩ := fun Θ ↦ by
    obtain ⟨A, -, hA⟩ := (isConnection_iff_exists_unitsForm Θ.1).mp Θ.2
    have hA0 : A = 0 := funext fun b ↦ ContinuousLinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero]
      rfl
    exact Subtype.ext (hA.trans (congrArg unitsForm hA0))
  exact ⟨{ default := gaugeClasses.mk ⟨unitsForm (0 : B → B →L[ℝ] R), h0⟩
           uniq := fun c ↦ by
             obtain ⟨Θ, rfl⟩ := gaugeClasses_exists_mk_eq c
             rw [hall Θ] }⟩

/-- Over the plane the trivial bundle of `ℝˣ` has more than one gauge equivalence class of
connections: the class of the flat product connection is not the class of the connection with
potential `x dy`, whose curvature is `dx ∧ dy`. -/
theorem nontrivial_gaugeClasses_plane
    (hP : (trivial (ℝ × ℝ) ℝˣ).IsSmooth 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) :
    Nontrivial ((trivial (ℝ × ℝ) ℝˣ).gaugeClasses 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP) := by
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have h0 : (trivial (ℝ × ℝ) ℝˣ).IsConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP
      (unitsForm (0 : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)) :=
    isConnection_unitsForm contDiff_const
  have h1 : (trivial (ℝ × ℝ) ℝˣ).IsConnection 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) hP
      (unitsForm (fun p : ℝ × ℝ ↦ L p)) :=
    isConnection_unitsForm L.contDiff
  refine ⟨⟨gaugeClasses.mk ⟨_, h0⟩, gaugeClasses.mk ⟨_, h1⟩, fun h ↦ ?_⟩⟩
  have hz := curvatureForm_eq_zero_of_gaugeClasses_mk_eq h
    (fun p v w ↦ LieGroup.CurvatureFormSanity.curvatureForm_unitsForm_zero p v w)
    (((0, 0), 1) : (ℝ × ℝ) × ℝˣ) (((1, 0), 0) : (ℝ × ℝ) × ℝ) (((0, 1), 0) : (ℝ × ℝ) × ℝ)
  have hc := LieGroup.CurvatureFormSanity.curvatureForm_unitsForm (A := fun p : ℝ × ℝ ↦ L p)
    (b := (0, 0)) (L.hasFDerivAt) (1 : ℝˣ) (((1, 0), 0) : (ℝ × ℝ) × ℝ) (((0, 1), 0) : (ℝ × ℝ) × ℝ)
  rw [show (id (LieGroup.curvatureForm 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
    (unitsForm fun p : ℝ × ℝ ↦ L p) (((0, 0), 1) : (trivial (ℝ × ℝ) ℝˣ).E)
    (((1, 0), 0) : (ℝ × ℝ) × ℝ) (((0, 1), 0) : (ℝ × ℝ) × ℝ)) : ℝ) = 0 from hz] at hc
  simp [hL] at hc

end GaugeClassesTrivialUnits

section GaugeAction

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Left multiplication of the fibres of the trivial bundle of the units by a map `g` from the
base to the group is a gauge transformation exactly when `g` is smooth. -/
theorem exists_gaugeTransformation_trivialUnits_iff (g : B → Rˣ) :
    (∃ φ : (trivial B Rˣ).GaugeTransformation (𝓘(ℝ, B).prod 𝓘(ℝ, R)),
      ∀ (b : B) (a : Rˣ), φ.toDiffeomorph (b, a) = (b, g b * a)) ↔
      ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ g := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, exists_gaugeTransformation_trivialUnits⟩
  obtain ⟨g', ⟨hg', h'⟩, -⟩ := existsUnique_gaugeTransformation_trivialUnits_eq φ
  have e : g = g' := funext fun b ↦ by
    have h := (hφ b 1).symm.trans (h' b 1)
    rw [mul_one, mul_one] at h
    exact congrArg Prod.snd h
  rw [e]
  exact hg'

/-- The action of the gauge group on the connections of the trivial bundle of the units: the
pullback of the connection with smooth potential `A` by the gauge transformation
`(b, a) ↦ (b, g b * a)` is the connection with potential `g⁻¹ A g + g⁻¹ dg`. -/
theorem pullback_unitsForm_eq {g : B → Rˣ} (hg : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ g)
    {φ : (trivial B Rˣ).GaugeTransformation (𝓘(ℝ, B).prod 𝓘(ℝ, R))}
    (hφ : ∀ (b : B) (a : Rˣ), φ.toDiffeomorph (b, a) = (b, g b * a))
    {A : B → B →L[ℝ] R} (hA : ContDiff ℝ ∞ A) {A' : B → B →L[ℝ] R}
    (hA' : ∀ b u : B, A' b u =
      ↑(g b)⁻¹ * A b u * ↑(g b) + ↑(g b)⁻¹ * fderiv ℝ (fun x : B ↦ (g x : R)) b u) :
    φ.pullback 𝓘(ℝ, R) (unitsForm A) = unitsForm A' := by
  obtain ⟨A'', -, e⟩ := (isConnection_iff_exists_unitsForm _).mp
    (isConnection_pullback (isConnection_unitsForm (hP := isSmooth_trivialUnits B R) hA) φ)
  have h : A'' = A' := funext fun b ↦ ContinuousLinearMap.ext fun u ↦ by
    rw [hA', ← pullback_unitsForm_section_apply hg hφ A b u, ← sectionPullback_apply, e,
      sectionPullback_unitsForm]
  rw [e, h]

/-- The gauge equivalence classes of the trivial bundle of the units are the source's orbit
space: the connections with smooth potentials `A` and `A'` have the same class exactly when
`A' = g⁻¹ A g + g⁻¹ dg` for a smooth map `g` from the base to the group. -/
theorem gaugeClasses_mk_unitsForm_eq_iff
    {hP : (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))}
    {A A' : B → B →L[ℝ] R} (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') :
    gaugeClasses.mk (⟨unitsForm A, isConnection_unitsForm hA⟩ :
        (trivial B Rˣ).connections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) =
      gaugeClasses.mk ⟨unitsForm A', isConnection_unitsForm hA'⟩ ↔
    ∃ g : B → Rˣ, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ g ∧ ∀ b u : B, A' b u =
      ↑(g b)⁻¹ * A b u * ↑(g b) + ↑(g b)⁻¹ * fderiv ℝ (fun x : B ↦ (g x : R)) b u := by
  rw [gaugeClasses_mk_eq_mk_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨g, ⟨hg, hg'⟩, -⟩ := existsUnique_gaugeTransformation_trivialUnits_eq φ
    have e : unitsForm A' = φ.pullback 𝓘(ℝ, R) (unitsForm A) := hφ
    refine ⟨g, hg, fun b u ↦ ?_⟩
    rw [← pullback_unitsForm_section_apply hg hg' A b u, ← sectionPullback_apply, ← e,
      sectionPullback_unitsForm]
  · rintro ⟨g, hg, h⟩
    obtain ⟨φ, hφ⟩ := exists_gaugeTransformation_trivialUnits hg
    exact ⟨φ, (pullback_unitsForm_eq hg hφ hA h).symm⟩

end GaugeAction

section GaugeLine

/-- The translation `(b, a) ↦ (b + 1, a)` of the trivial bundle `ℝ × ℝˣ` is not the map of a
gauge transformation: it does not cover the identity of the base. -/
theorem not_exists_gaugeTransformation_translation :
    ¬ ∃ φ : (trivial ℝ ℝˣ).GaugeTransformation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)),
      ∀ (b : ℝ) (a : ℝˣ), φ.toDiffeomorph (b, a) = (b + 1, a) := by
  rintro ⟨φ, hφ⟩
  have h : (φ.toDiffeomorph ((0, 1) : ℝ × ℝˣ) : ℝ × ℝˣ).1 = 0 :=
    φ.proj_apply (show (trivial ℝ ℝˣ).E from (0, 1))
  rw [hφ] at h
  norm_num at h

/-- The inversion of the fibres `(b, a) ↦ (b, a⁻¹)` of the trivial bundle `ℝ × ℝˣ`, which covers
the identity of the base, is not the map of a gauge transformation: it does not commute with the
action of the group. -/
theorem not_exists_gaugeTransformation_fibreInv :
    ¬ ∃ φ : (trivial ℝ ℝˣ).GaugeTransformation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)),
      ∀ (b : ℝ) (a : ℝˣ), φ.toDiffeomorph (b, a) = (b, a⁻¹) := by
  rintro ⟨φ, hφ⟩
  have h : φ.toDiffeomorph ((0, 1 * Units.mk0 (2 : ℝ) two_ne_zero) : ℝ × ℝˣ) =
      ((φ.toDiffeomorph ((0, 1) : ℝ × ℝˣ) : ℝ × ℝˣ).1,
        (φ.toDiffeomorph ((0, 1) : ℝ × ℝˣ) : ℝ × ℝˣ).2 * Units.mk0 (2 : ℝ) two_ne_zero) :=
    φ.map_smul (Units.mk0 (2 : ℝ) two_ne_zero) (show (trivial ℝ ℝˣ).E from (0, 1))
  rw [hφ, hφ] at h
  have h2 := congrArg (fun q : ℝ × ℝˣ ↦ (q.2 : ℝ)) h
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one] at h2
  norm_num at h2

/-- Over the line the product connection of `ℝ × ℝˣ` and the connection with potential `dx`,
which are different connections, have the same gauge equivalence class, the second being the
pullback of the first by the gauge transformation `(b, a) ↦ (b, e ^ b * a)`: a class is more than
one connection. -/
theorem exists_ne_gaugeClasses_mk_eq_line
    (hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) :
    ∃ Θ Θ' : (trivial ℝ ℝˣ).connections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP,
      Θ ≠ Θ' ∧ gaugeClasses.mk Θ = gaugeClasses.mk Θ' := by
  refine ⟨⟨unitsForm (0 : ℝ → ℝ →L[ℝ] ℝ), unitsForm_zero_mem_connections⟩,
    ⟨unitsForm fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ, isConnection_unitsForm contDiff_const⟩,
    fun h ↦ ?_, ?_⟩
  · have h0 : unitsForm (0 : ℝ → ℝ →L[ℝ] ℝ) = unitsForm fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ :=
      congrArg Subtype.val h
    have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (congrFun (unitsForm_injective h0) 0)
    simp at h1
  · have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun b : ℝ ↦ Units.mk0 (Real.exp b) (Real.exp_ne_zero b) :=
      ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val Real.contDiff_exp.contMDiff
    obtain ⟨φ, hφ⟩ := exists_gaugeTransformation_trivialUnits hg
    have hd : ∀ b u : ℝ,
        fderiv ℝ (fun x : ℝ ↦ ((Units.mk0 (Real.exp x) (Real.exp_ne_zero x) : ℝˣ) : ℝ)) b u =
          u * Real.exp b := fun b u ↦ by
      rw [show (fun x : ℝ ↦ ((Units.mk0 (Real.exp x) (Real.exp_ne_zero x) : ℝˣ) : ℝ)) = Real.exp
        from rfl, (Real.hasDerivAt_exp b).hasFDerivAt.fderiv]
      simp
    have key : φ.pullback 𝓘(ℝ, ℝ) (unitsForm (0 : ℝ → ℝ →L[ℝ] ℝ)) =
        unitsForm fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ :=
      pullback_unitsForm_eq hg hφ contDiff_const fun b u ↦ by
        rw [hd]
        show u = ((Units.mk0 (Real.exp b) (Real.exp_ne_zero b))⁻¹ : ℝˣ) * (0 : ℝ) * Real.exp b +
          ((Units.mk0 (Real.exp b) (Real.exp_ne_zero b))⁻¹ : ℝˣ) * (u * Real.exp b)
        rw [mul_zero, zero_mul, zero_add, Units.val_inv_eq_inv_val, Units.val_mk0, mul_comm u,
          inv_mul_cancel_left₀ (Real.exp_ne_zero b)]
    exact (gaugeClasses_mk_eq_mk_iff _ _).mpr ⟨φ, key.symm⟩

/-- The example of the source's page: on the trivial bundle of the additive group of the real
numbers over the line, with the plane as its smooth structure, the constant map `1` gives a gauge
transformation, the translation `(b, a) ↦ (b, 1 + a)`, which is not the identity. -/
theorem exists_gaugeTransformation_additiveLine :
    letI : ChartedSpace (ℝ × ℝ) (trivial ℝ (Multiplicative ℝ)).E := chartedSpaceSelf (ℝ × ℝ)
    ∃ φ : (trivial ℝ (Multiplicative ℝ)).GaugeTransformation 𝓘(ℝ, ℝ × ℝ),
      (∀ (b : ℝ) (a : Multiplicative ℝ),
        φ.toDiffeomorph (b, a) = (b, Multiplicative.ofAdd 1 * a)) ∧
      φ.toDiffeomorph (0, 1) ≠ ((0, 1) : ℝ × Multiplicative ℝ) := by
  let : ChartedSpace (ℝ × ℝ) (trivial ℝ (Multiplicative ℝ)).E := chartedSpaceSelf (ℝ × ℝ)
  let T : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    { toFun := fun q => (q.1, 1 + q.2)
      invFun := fun q => (q.1, -1 + q.2)
      left_inv := fun q => by ext <;> simp
      right_inv := fun q => by ext <;> simp
      contMDiff_toFun := (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contMDiff }
  refine ⟨⟨T, fun _ => rfl, fun g q => ?_⟩, fun b a => rfl, fun h => ?_⟩
  · exact Prod.ext rfl (add_assoc (1 : ℝ) q.2 (Multiplicative.toAdd g)).symm
  · have h2 : (1 : ℝ) + 0 = 0 := congrArg (fun q : ℝ × ℝ => q.2) h
    norm_num at h2

end GaugeLine

end PrincipalBundle.ConnectionSanity

/-!
## Further tests for smooth principal bundles

Tests for `PrincipalBundle.IsSmooth` over an arbitrary smooth manifold and for an arbitrary Lie
group.

* `isSmooth_of_diffeomorph_prod`, `exists_isSmooth_prod`: a bundle carried by a diffeomorphism
  onto the product `M × G`, with its projection and its action, is smooth; so over every smooth
  manifold, for every Lie group, the product bundle is a smooth principal bundle.
* `surjective_mfderiv_proj`: the projection of a smooth principal bundle is a submersion.
* `not_isSmooth_of_proj_pow_three_eq`: the product `ℝ × G` with the projection `(x, g) ↦ ∛x` is
  not a smooth principal bundle, as its projection is not smooth.
* `isSmooth_lineOverCircle_not_trivial`: the line over the circle `ℝ¹ / ℤ¹`, with the integers
  acting by translations, is a smooth principal bundle with no trivialisation over the whole
  circle.
-/

namespace PrincipalBundle.IsSmoothSanity

open Bundle MulOpposite Set
open scoped Manifold ContDiff

universe u₁ u₂ u₃ v w x

section General

variable {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {E H : Type u₂} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type v} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {E' H' : Type u₃} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type w}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] {P : PrincipalBundle.{x} G M}
  [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- A principal bundle whose total space is carried by a diffeomorphism onto the product `M × G`,
the projection going to the first projection and the action of `g` to right multiplication by `g`
on the second factor, is a smooth principal bundle. -/
theorem isSmooth_of_diffeomorph_prod (e : P.E ≃ₘ⟮I', IM.prod I⟯ M × G)
    (hproj : ∀ x, (e x).1 = P.proj x)
    (hsmul : ∀ (g : G) (x : P.E), e (op g • x) = ((e x).1, (e x).2 * g)) :
    P.IsSmooth IM I I' := by
  refine ⟨?_, fun b ↦ ?_, ?_⟩
  · exact (contMDiff_fst.comp e.contMDiff).congr fun x ↦ (hproj x).symm
  · refine ⟨{ toOpenPartialHomeomorph := e.toHomeomorph.toOpenPartialHomeomorph
              baseSet := univ
              open_baseSet := isOpen_univ
              source_eq := rfl
              target_eq := by simp
              proj_toFun := fun p _ ↦ hproj p }, mem_univ b, fun p _ g ↦ ?_,
      e.contMDiff.contMDiffOn, e.symm.contMDiff.contMDiffOn⟩
    exact congrArg Prod.snd (hsmul g p)
  · have h : (fun x : P.E × G ↦ op x.2 • x.1) =
        fun x ↦ e.symm ((e x.1).1, (e x.1).2 * x.2) := by
      funext x
      rw [← hsmul, e.symm_apply_apply]
    rw [h]
    exact e.symm.contMDiff.comp ((contMDiff_fst.comp (e.contMDiff.comp contMDiff_fst)).prodMk
      ((contMDiff_snd.comp (e.contMDiff.comp contMDiff_fst)).mul contMDiff_snd))

omit [LieGroup I ∞ G] in
/-- The projection of a smooth principal bundle is a submersion: its derivative at each point of
the total space is surjective, a smooth local section through the point being a right inverse. -/
theorem surjective_mfderiv_proj (hP : P.IsSmooth IM I I') (p : P.E) :
    Function.Surjective (mfderiv I' IM P.proj p) := by
  obtain ⟨e, hb, -, -, hsymm⟩ := hP.exists_trivialization (P.proj p)
  have hp : p ∈ e.source := e.mem_source.mpr hb
  have hsp : e.toOpenPartialHomeomorph.symm (P.proj p, (e p).2) = p := by
    have h1 : (P.proj p, (e p).2) = e p := Prod.ext (e.coe_fst hp).symm rfl
    rw [h1]
    exact e.toOpenPartialHomeomorph.left_inv hp
  have hs : ContMDiffOn IM I' ∞ (fun b ↦ e.toOpenPartialHomeomorph.symm (b, (e p).2))
      e.baseSet :=
    hsymm.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn fun b hb' ↦ e.mem_target.mpr hb'
  have h1 : MDifferentiableAt IM I' (fun b ↦ e.toOpenPartialHomeomorph.symm (b, (e p).2))
      (P.proj p) :=
    ((hs (P.proj p) hb).contMDiffAt (e.open_baseSet.mem_nhds hb)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I' IM P.proj
      (e.toOpenPartialHomeomorph.symm (P.proj p, (e p).2)) :=
    hP.contMDiff_proj.mdifferentiableAt (by simp)
  have h3 := mfderiv_comp (P.proj p) h2 h1
  have h4 : mfderiv IM IM (P.proj ∘ fun b ↦ e.toOpenPartialHomeomorph.symm (b, (e p).2))
      (P.proj p) = ContinuousLinearMap.id ℝ _ := by
    have h5 : (P.proj ∘ fun b ↦ e.toOpenPartialHomeomorph.symm (b, (e p).2)) =ᶠ[nhds (P.proj p)]
        id := by
      filter_upwards [e.open_baseSet.mem_nhds hb] with b hb' using e.proj_symm_apply' hb'
    rw [h5.mfderiv_eq, mfderiv_id]
  intro v
  refine ⟨mfderiv IM I' (fun b ↦ e.toOpenPartialHomeomorph.symm (b, (e p).2)) (P.proj p) v, ?_⟩
  have h6 := congrArg
    (fun L : TangentSpace IM (P.proj p) →L[ℝ] TangentSpace IM (P.proj p) ↦ L v) (h3.symm.trans h4)
  rw [hsp] at h6
  exact h6

end General

section Line

variable {E H : Type u₂} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type v} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' H' : Type u₃} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle.{x} G ℝ} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]

/-- A principal bundle over the line whose total space is diffeomorphic to the product `ℝ × G`,
with the projection `(x, g) ↦ ∛x`, is not a smooth principal bundle: its projection is not a
smooth map, as the cube root is not differentiable at `0`. -/
theorem not_isSmooth_of_proj_pow_three_eq (e : P.E ≃ₘ⟮I', 𝓘(ℝ, ℝ).prod I⟯ ℝ × G)
    (hproj : ∀ x, P.proj x ^ 3 = (e x).1) : ¬ P.IsSmooth 𝓘(ℝ, ℝ) I I' := by
  intro hP
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ ↦ P.proj (e.symm (y, 1))) :=
    hP.contMDiff_proj.comp (e.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  have hd : DifferentiableAt ℝ (fun y : ℝ ↦ P.proj (e.symm (y, 1))) 0 :=
    (contMDiff_iff_contDiff.mp h2).differentiable (by simp) 0
  have h5 : ∀ y : ℝ, P.proj (e.symm (y, 1)) ^ 3 = y := fun y ↦ by
    rw [hproj, e.apply_symm_apply]
  have h6 := (hd.hasDerivAt.pow 3).unique
    ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall h5))
  have h7 : P.proj (e.symm (0, 1)) = 0 := (pow_eq_zero_iff (n := 3) (by norm_num)).mp (h5 0)
  rw [h7] at h6
  norm_num at h6

end Line

/-- Over every smooth manifold `M`, for every Lie group `G`, the product bundle is a smooth
principal bundle: there is a principal bundle with a smooth structure on its total space and a
diffeomorphism of the total space onto `M × G` that carries the projection to the first
projection and the action of `g` to right multiplication by `g` on the second factor, and it is a
smooth principal bundle. -/
theorem exists_isSmooth_prod {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) {E H : Type u₂} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type v)
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] (G : Type v) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] :
    ∃ (P : PrincipalBundle.{v} G M) (_ : ChartedSpace (ModelProd HM H) P.E)
      (_ : IsManifold (IM.prod I) ∞ P.E) (e : P.E ≃ₘ⟮IM.prod I, IM.prod I⟯ M × G),
      (∀ x, (e x).1 = P.proj x) ∧ (∀ (g : G) (x : P.E), e (op g • x) = ((e x).1, (e x).2 * g)) ∧
        P.IsSmooth IM I (IM.prod I) := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul I ∞
  let cs : ChartedSpace (ModelProd HM H) (trivial M G).E := prodChartedSpace HM M H G
  have im : IsManifold (IM.prod I) ∞ (trivial M G).E := IsManifold.prod M G
  exact ⟨trivial M G, cs, im, Diffeomorph.refl (IM.prod I) (M × G) ∞, fun _ ↦ rfl,
    fun _ _ ↦ rfl,
    isSmooth_of_diffeomorph_prod (Diffeomorph.refl (IM.prod I) (M × G) ∞) (fun _ ↦ rfl)
      fun _ _ ↦ rfl⟩

section LineOverCircle

attribute [local instance] intChartedSpace

/-- A smooth principal bundle need not be trivial, and the trivialisations of the definition are
local: the line over the circle `ℝ¹ / ℤ¹`, whose projection reduces the coordinate modulo one and
on which the integer `n` acts by the translation `x ↦ x + n`, is a smooth principal bundle for
the integers, a manifold of dimension zero, and it has no local trivialisation whose base set is
the whole circle. -/
theorem isSmooth_lineOverCircle_not_trivial :
    lineOverCircle.IsSmooth (𝓡 1) 𝓘(ℝ, Fin 0 → ℝ) (𝓡 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1),
        lineOverCircle.proj x = fun i ↦ ((x i : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ (n : ℤ) (x : EuclideanSpace ℝ (Fin 1)),
        (show lineOverCircle.E from
            op (Multiplicative.ofAdd n) • (show lineOverCircle.E from x)) =
          x + (n : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
      ¬ ∃ e : Trivialization (Multiplicative ℤ) lineOverCircle.proj, e.baseSet = univ :=
  ⟨isSmooth_lineOverCircle, lineOverCircle_proj, lineOverCircle_smul,
    not_exists_trivialization_lineOverCircle⟩

end LineOverCircle

end PrincipalBundle.IsSmoothSanity
