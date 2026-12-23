/-
Tests for collar coordinates and connection forms in normal form.
-/
import Canon.Gauge.KirkKlassen.NormalForm
import Canon.Gauge.HolonomyRepresentation
import Canon.Knot.Framing
import Canon.Lemmas.Gauge.KirkKlassen.CollarModel
import Canon.Lemmas.Gauge.KirkKlassen.ExteriorModel
import Canon.Lemmas.Gauge.KirkKlassen.FlatCollarModel
import Canon.Lemmas.Gauge.KirkKlassen.Holonomy
import Canon.Lemmas.Gauge.KirkKlassen.ShellModel
import Canon.Lemmas.Gauge.KirkKlassen.TwoBoundaryModel
import Canon.Gauge.KirkKlassen.Models.UnknotExterior

/-!
# Tests for `Knot.Tube.IsPeripheralCollar` and `Gauge.Connection.IsInNormalForm`

The exterior of the unknot in `S³`, a solid torus, has peripheral coordinates, and so has the
exterior `T² × [0, ∞)` of a tube that fills its manifold; neither the coordinates in the wrong
order nor a constant map are peripheral.  A shell that is only part of the exterior, the shell
inside the tube, the folded and the flattened shell give none, nor do maps that fold the
boundary or carry it bijectively but discontinuously to the torus, nor coordinates of one boundary
torus of two.  The longitude clause gives the
parallel of the tube, which links a zero-framed knot zero times.  On `(ℝ² / ℤ²) × [0, ∞)` the
connection `2πi (a dx + b dy) H` is in normal form along the evident collar, with these parameters
and no others, and not along collars sheared in `r`, nor along maps that are no collars; the
parameters are the exponents of the holonomies of the two circles.
-/

namespace Gauge.KirkKlassen.NormalForm.Sanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Set CollarModel Manifold

noncomputable section

set_option maxSynthPendingDepth 3

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1}

/-- `T² × [0, 1]` is a collar of the boundary of `T² × [0, ∞)`. -/
theorem isTorusCollar_torusCollar : IsTorusCollar torusModel torusCollar := by
  refine ⟨contMDiff_torusCollar, injective_mfderiv_torusCollar, fun p q => ?_,
    boundary_torusCollar.ge, ?_⟩
  · simp only [torusCollar, Prod.mk.injEq, turn_eq_iff, halfPoint_eq_iff]
    exact ⟨fun ⟨h, h'⟩ => ⟨h', h⟩, fun ⟨h', h⟩ => ⟨h, h'⟩⟩
  · have e : torusCollar '' {p | (p.2 : ℝ) < 1} =
        Prod.snd ⁻¹' (halfPoint '' {r : Icc (0 : ℝ) 1 | (r : ℝ) < 1}) := by
      ext ⟨⟨u, v⟩, z⟩
      constructor
      · rintro ⟨p, hp, hpe⟩
        exact ⟨p.2, hp, congrArg Prod.snd hpe⟩
      · rintro ⟨r, hr, hrz⟩
        refine ⟨((Complex.arg u / (2 * Real.pi), Complex.arg v / (2 * Real.pi)), r), hr, ?_⟩
        simp only [torusCollar, turn, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
        exact Prod.ext rfl hrz
    rw [e, halfPoint_image_lt_one]
    exact (isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp (𝓡∂ 1).continuous)
      continuous_const).preimage continuous_snd

/-- In the coordinates the map to the tube is `(x, y) ↦ T (-2πy, e^{2πix})`. -/
theorem torusIncl_torusCollar (T : Knot.Tube K) (x y : ℝ) (r : Icc (0 : ℝ) 1) :
    torusIncl T (torusCollar ((x, y), r)) = T 0 (-(2 * Real.pi * y), (turn x : ℂ)) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (turn y))
  simp only [torusIncl, torusCollar, hk]
  rw [show -(2 * Real.pi * y + k * (2 * Real.pi)) = -(2 * Real.pi * y) + ((-k : ℤ) : ℝ) *
    (2 * Real.pi) by push_cast; ring, tube_add_int]

/-- The boundary of `T² × [0, ∞)` corresponds one to one to the boundary torus. -/
theorem bijOn_torusIncl (T : Knot.Tube K) :
    BijOn (torusIncl T) (torusModel.boundary ((Circle × Circle) × EuclideanHalfSpace 1))
      (T.boundaryTorus 0) := by
  rw [boundary_torusCollar]
  refine ⟨fun z _ => ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [torusIncl_torusCollar, torusIncl_torusCollar] at h
    obtain ⟨-, hw, k, hk⟩ := T.injective h
    have hr : p.2 = q.2 := Subtype.ext (hp.trans hq.symm)
    have hy : turn p.1.2 = turn q.1.2 := (turn_eq_iff _ _).2 ⟨-k, by
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      push_cast
      linarith⟩
    simp only [torusCollar, hr, hy, Subtype.ext hw]
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨_, ⟨((Complex.arg w / (2 * Real.pi), -t / (2 * Real.pi)), ⟨0, left_mem_Icc.2
      zero_le_one⟩), rfl, rfl⟩, ?_⟩
    rw [torusIncl_torusCollar]
    refine congrArg (T 0) (Prod.ext ?_ ?_)
    · field_simp
    · change ((Circle.exp _ : Circle) : ℂ) = w
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp]
      simpa [mem_sphere_zero_iff_norm.1 hw] using Complex.norm_mul_exp_arg_mul_I w

/-- Example: where the tube fills the manifold the exterior is `T² × [0, ∞)`, embedded as the
shell of radius `1 + r`, and has peripheral collar coordinates. -/
theorem isPeripheralCollar_torusCollar (T : Knot.Tube K) (hT : range (T 0) = univ) :
    T.IsPeripheralCollar torusModel (shellMap T outerRadius) torusCollar where
  isTorusCollar := isTorusCollar_torusCollar
  boundary_subset := boundary_torusCollar.le
  mapsTo_boundaryTorus p hp := ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2
    (by simp [outerRadius, torusCollar, halfCoord_halfPoint, hp, Circle.norm_coe])⟩, rfl⟩
  meridian x := by
    simp [shellMap, outerRadius, torusCollar, halfCoord_halfPoint, coe_turn]
  longitude y := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (turn y))
    simp only [shellMap, outerRadius, torusCollar, halfCoord_halfPoint, hk]
    rw [show -(2 * Real.pi * y + k * (2 * Real.pi)) = -(2 * Real.pi * y) + ((-k : ℤ) : ℝ) *
      (2 * Real.pi) by push_cast; ring, tube_add_int]
    simp [coe_turn]
  isEmbedding := isEmbedding_shellMap T
    (fun z => show 0 < 1 + halfCoord z by have := halfCoord_nonneg z; linarith)
    isEmbedding_outerRadius
  range_eq_exterior := range_shellMap T hT range_outerRadius
  boundaryTorus_subset := by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    let u : Circle := ⟨w, hw⟩
    let z : (Circle × Circle) × EuclideanHalfSpace 1 :=
      ((u, Circle.exp (-t)), halfPoint ⟨0, left_mem_Icc.2 zero_le_one⟩)
    refine ⟨z, boundary_torusCollar ▸ ⟨((Complex.arg (u : ℂ) / (2 * Real.pi),
      Complex.arg (Circle.exp (-t) : ℂ) / (2 * Real.pi)), ⟨0, left_mem_Icc.2 zero_le_one⟩), rfl,
      by
        simp only [z, torusCollar, turn, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩, ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (-t)))
    simp only [shellMap, outerRadius, z, u, halfCoord_halfPoint, hk]
    rw [show -(-t + k * (2 * Real.pi)) = t + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      tube_add_int]
    simp

/-- The embedding carries the boundary onto the boundary torus of the tube. -/
theorem isPeripheralCollar_image_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {T : Knot.Tube K} {ι : M → Y} {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M}
    (h : T.IsPeripheralCollar I ι c) : ι '' I.boundary M = T.boundaryTorus 0 := by
  refine Subset.antisymm ?_ h.boundaryTorus_subset
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨p, hp, rfl⟩ := h.boundary_subset hz
  exact h.mapsTo_boundaryTorus p hp

/-- Non-example: the shell of radius `1 / (1 + r)` puts the collar inside the solid torus, not in
the exterior, though its face lies on the boundary torus. -/
theorem not_isPeripheralCollar_inside (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel (shellMap T innerRadius) torusCollar := fun h => by
  have h1 := h.range_eq_exterior.subset
    (mem_range_self (torusCollar ((0, 0), ⟨1, right_mem_Icc.2 zero_le_one⟩)))
  rw [shellMap_mem_exterior_iff T _ (innerRadius_pos _).le] at h1
  norm_num [innerRadius, torusCollar, halfCoord_halfPoint] at h1

/-- Example: the exterior of the unknot of the 3-sphere is `D² × S¹`, with collar coordinates in
which the meridian is the circle factor and the longitude the boundary of the disc. -/
theorem isPeripheralCollar_unknot :
    (Knot.SphereTube.tube 0).IsPeripheralCollar discModel unknotIncl unknotCollar := by
  have hb : ∀ p : (ℝ × ℝ) × Icc (0 : ℝ) 1, (p.2 : ℝ) = 0 → unknotIncl (unknotCollar p) =
      Knot.SphereTube.tube 0 0 (-(2 * Real.pi * p.1.2), (turn p.1.1 : ℂ)) := fun p hp => by
    have h1 : discCoord (unknotCollar p).1 =
        ⟨(turn (-p.1.2) : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ :=
      Subtype.ext (show ClosedBall.planeEquiv.symm (unknotCollar p).1.val = _ by
        simp [unknotCollar, ClosedBall.collar, hp])
    rw [unknotIncl, h1]
    refine (Surgery.Unknot.cliffordInner_circle _ _).trans ?_
    show _ = Knot.SphereTube.tubeMap 0 _
    rw [Surgery.Unknot.tubeMap_zero_eq, turn, mul_neg]
    rfl
  refine ⟨⟨contMDiff_unknotCollar, injective_mfderiv_unknotCollar, unknotCollar_eq_iff,
    boundary_unknotCollar.ge, isOpen_unknotCollar⟩, boundary_unknotCollar.le, fun p hp => ?_,
    fun x => ?_, fun y => ?_, isEmbedding_unknotIncl, range_unknotIncl, ?_⟩
  · exact ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩, (hb p hp).symm⟩
  · rw [hb _ rfl]
    simp [coe_turn]
  · rw [hb _ rfl]
    simp [turn]
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨unknotCollar ((Complex.arg w / (2 * Real.pi), -t / (2 * Real.pi)), 0),
      boundary_unknotCollar ▸ ⟨_, rfl, rfl⟩, (hb _ rfl).trans ?_⟩
    refine congrArg (Knot.SphereTube.tube 0 0) (Prod.ext ?_ ?_)
    · field_simp
    · simp only [turn, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp]
      simpa [hw] using Complex.norm_mul_exp_arg_mul_I w

/-- Non-example: a shell of bounded radius carries the boundary torus but is only a part of the
exterior. -/
theorem not_isPeripheralCollar_part (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel (shellMap T (pairRadius ∘ Sum.inl)) torusCollar := fun h => by
  obtain ⟨z, hz⟩ := h.range_eq_exterior.symm.subset
    (T.apply_mem_exterior_iff.2 (show 1 ≤ ‖((3 : ℝ) : ℂ)‖ by norm_num) : T 0 (0, ((3 : ℝ) : ℂ)) ∈ _)
  have h1 := congrArg norm (T.disc_eq_of_apply_eq hz)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real, Function.comp_apply,
    Real.norm_of_nonneg (zero_le_one.trans (one_le_pairRadius _))] at h1
  have h2 := pairRadius_inl_lt z.2
  norm_num at h1
  linarith

/-- Non-example: a radius that returns to the boundary torus at `r = 1` covers the exterior and is
one to one on the boundary, but is no embedding. -/
theorem not_isPeripheralCollar_foldedShell (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel (shellMap T foldRadius) torusCollar := fun h => by
  have h1 := congrArg Prod.snd (h.isEmbedding.injective
    (show shellMap T foldRadius (torusCollar ((0, 0), ⟨0, left_mem_Icc.2 zero_le_one⟩)) =
        shellMap T foldRadius (torusCollar ((0, 0), ⟨1, right_mem_Icc.2 zero_le_one⟩)) by
      simp [shellMap, foldRadius, torusCollar, halfCoord_halfPoint]))
  exact absurd (congrArg Subtype.val ((halfPoint_eq_iff _ _).1 h1)) zero_ne_one

/-- Non-example: the map that flattens the collar onto the boundary torus identifies no manifold
with a part of the exterior, though it carries the boundary one to one onto the torus
(`bijOn_torusIncl`). -/
theorem not_isPeripheralCollar_flattened (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel (torusIncl T) torusCollar := fun h => by
  have h1 := ((h.isTorusCollar.2.2.1 ((0, 0), ⟨0, left_mem_Icc.2 zero_le_one⟩)
    ((0, 0), ⟨1, right_mem_Icc.2 zero_le_one⟩)).1 (h.isEmbedding.injective rfl)).1
  simp at h1

open Classical in
/-- Non-example: an inclusion that pulls the boundary off the boundary torus of the tube, though it
puts the two circles on meridian and longitude. -/
theorem not_isPeripheralCollar_core (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel
      (fun z => T 0 (-Complex.arg (z.1.2 : ℂ),
        if z.1.1 = 1 ∨ z.1.2 = 1 then (z.1.1 : ℂ) else 0)) torusCollar := fun h => by
  obtain ⟨⟨t, w⟩, ⟨-, hq⟩, hqe⟩ :=
    h.mapsTo_boundaryTorus ((1 / 2, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩) rfl
  have hne : ¬ turn (1 / 2) = 1 := fun e => by
    have e0 : turn (1 / 2) = turn 0 := by rw [e]; simp [turn]
    obtain ⟨k, hk⟩ := (turn_eq_iff _ _).1 e0
    have : (1 : ℝ) = 2 * k := by linarith
    have : (1 : ℤ) = 2 * k := by exact_mod_cast this
    omega
  have hw := T.disc_eq_of_apply_eq hqe
  simp only [torusCollar] at hw
  replace hw := hw.trans (if_neg (not_or.2 ⟨hne, hne⟩))
  rw [mem_sphere_zero_iff_norm, hw, norm_zero] at hq
  exact zero_ne_one hq

/-- A continuous self-map of the boundary torus that fixes meridian and longitude but is not
injective, followed by the map to the tube. -/
def foldIncl (T : Knot.Tube K) (z : (Circle × Circle) × EuclideanHalfSpace 1) : Y :=
  T 0 (-Complex.arg (z.1.2 : ℂ),
    ((z.1.1 * Circle.exp (Real.pi / 4 * (z.1.1 : ℂ).im * (1 - (z.1.2 : ℂ).re)) : Circle) : ℂ))

/-- Non-example: a continuous map that folds the boundary torus, keeping the meridian and the
longitude. -/
theorem not_isPeripheralCollar_fold (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel (foldIncl T) torusCollar := fun h => by
  have hb : ∀ x : ℝ, torusCollar ((x, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩) ∈
      torusModel.boundary ((Circle × Circle) × EuclideanHalfSpace 1) :=
    fun x => boundary_torusCollar ▸ mem_image_of_mem torusCollar rfl
  have h2 : ((turn (1 / 2) : Circle) : ℂ) = -1 := by
    rw [coe_turn, show 2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have h4 : ((turn (1 / 4) : Circle) : ℂ) = Complex.I := by
    rw [coe_turn, show 2 * (Real.pi : ℂ) * ((1 / 4 : ℝ) : ℂ) * Complex.I =
      Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have e : foldIncl T (torusCollar ((1 / 4, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩)) =
      foldIncl T (torusCollar ((1 / 2, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩)) := by
    simp only [foldIncl, torusCollar, Circle.coe_mul, Circle.coe_exp, h2, h4]
    norm_num
    rw [show (Real.pi : ℂ) / 4 * 2 * Complex.I = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I, Complex.I_mul_I]
  have he : turn (1 / 4) = turn (1 / 2) :=
    congrArg (fun z => z.1.1) (h.bijOn_boundary.injOn (hb (1 / 4)) (hb (1 / 2)) e)
  exact absurd (congrArg Complex.im ((h4.symm.trans (congrArg Subtype.val he)).trans h2)) (by norm_num)

/-- Non-example: two points of the boundary torus are exchanged, so that the boundary still
corresponds one to one to it, but not continuously. -/
theorem not_isPeripheralCollar_exchange [DecidableEq ((Circle × Circle) × EuclideanHalfSpace 1)]
    (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel
      (torusIncl T ∘ Equiv.swap (torusCollar ((1 / 4, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩))
        (torusCollar ((3 / 4, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩))) torusCollar := fun h => by
  have := K.t2Space
  have key : ∀ {a b : ℝ}, torusCollar ((a, (1 / 2 : ℝ)), ⟨0, left_mem_Icc.2 zero_le_one⟩) =
      torusCollar ((b, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩) → ∃ k : ℤ, a - b = k :=
    fun e => (turn_eq_iff _ _).1 (congrArg (fun z => z.1.1) e)
  have small : ∀ {a : ℝ} {k : ℤ}, a = k → -1 < a → a < 1 → a = 0 := fun {a k} e l u => by
    subst e
    have : k = 0 := by
      have l' : (-1 : ℤ) < k := by exact_mod_cast l
      have u' : k < 1 := by exact_mod_cast u
      omega
    simp [this]
  have hf := h.continuous_face.comp (continuous_id.prodMk continuous_const :
    Continuous fun x : ℝ => (x, (1 / 2 : ℝ)))
  have hc : Continuous fun v : ℝ × ℝ =>
      torusIncl T (torusCollar (v, ⟨0, left_mem_Icc.2 zero_le_one⟩)) := by
    refine ((T.contMDiff 0).continuous.comp
      (show Continuous fun v : ℝ × ℝ => (-(2 * Real.pi * v.2), ((turn v.1 : Circle) : ℂ)) from
        (continuous_const.mul continuous_snd).neg.prodMk (continuous_subtype_val.comp
          (contMDiff_turn.continuous.comp continuous_fst)))).congr fun v => ?_
    exact (torusIncl_torusCollar T v.1 v.2 _).symm
  have hg := hc.comp (continuous_id.prodMk continuous_const : Continuous fun x : ℝ => (x, (1 / 2 : ℝ)))
  have hev : ∀ᶠ x in nhdsWithin (1 / 4 : ℝ) {1 / 4}ᶜ,
      torusIncl T (Equiv.swap (torusCollar ((1 / 4, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩))
        (torusCollar ((3 / 4, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩))
        (torusCollar ((x, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩))) =
      torusIncl T (torusCollar ((x, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2))] with x hx hI
    refine congrArg _ (Equiv.swap_apply_of_ne_of_ne (fun e => hx ?_) fun e => ?_)
    · obtain ⟨k, hk⟩ := key e
      exact sub_eq_zero.1 (small hk (by linarith [hI.1]) (by linarith [hI.2]))
    · obtain ⟨k, hk⟩ := key e
      have := small hk (by linarith [hI.1]) (by linarith [hI.2])
      linarith [hI.2]
  have heq := tendsto_nhds_unique ((hf.tendsto (1 / 4)).mono_left nhdsWithin_le_nhds)
    (((hg.tendsto (1 / 4)).mono_left nhdsWithin_le_nhds).congr'
      (hev.mono fun _ e => e.symm))
  simp only [Function.comp_def, id, Equiv.swap_apply_left] at heq
  have hb : ∀ x : ℝ, torusCollar ((x, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩) ∈
      torusModel.boundary ((Circle × Circle) × EuclideanHalfSpace 1) :=
    fun x => boundary_torusCollar ▸ mem_image_of_mem torusCollar rfl
  obtain ⟨k, hk⟩ := key ((bijOn_torusIncl T).injOn (hb _) (hb _) heq)
  have := small hk (by norm_num) (by norm_num)
  norm_num at this

/-- Non-example: with the two coordinates exchanged the circles are no longer meridian and
longitude. -/
theorem not_isPeripheralCollar_swap (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel (shellMap T outerRadius)
      fun p => torusCollar ((p.1.2, p.1.1), p.2) := fun h => by
  have h1 := h.meridian (1 / 2)
  have h2 : shellMap T outerRadius (torusCollar ((0, 1 / 2), ⟨0, left_mem_Icc.2 zero_le_one⟩)) =
      T 0 (-(2 * Real.pi * (1 / 2)), 1) := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (turn (1 / 2)))
    simp only [shellMap, outerRadius, torusCollar, halfCoord_halfPoint, hk]
    rw [show -(2 * Real.pi * (1 / 2) + k * (2 * Real.pi)) = -(2 * Real.pi * (1 / 2)) +
      ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring, tube_add_int]
    simp [coe_turn]
  simp only [torusCollar] at h1 h2
  have h3 := T.disc_eq_of_apply_eq (h2.symm.trans h1)
  rw [show 2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
    push_cast; ring, Complex.exp_pi_mul_I] at h3
  norm_num at h3

/-- Non-example: coordinates whose differential degenerates at the boundary. -/
theorem not_isPeripheralCollar_cube (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel (shellMap T outerRadius) cubeCollar := fun h =>
  not_injective_mfderiv_cubeCollar (h.isTorusCollar.2.1 _)

/-- Non-example: coordinates of period `1` on the boundary alone. -/
theorem not_isPeripheralCollar_stretch (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel (shellMap T outerRadius) stretchCollar := fun h => by
  have h1 := congrArg Prod.fst ((h.isTorusCollar.2.2.1 ((1, 0), ⟨1, right_mem_Icc.2 zero_le_one⟩)
    ((0, 0), ⟨1, right_mem_Icc.2 zero_le_one⟩)).2 ⟨rfl, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩)
  obtain ⟨k, hk⟩ := (turn_eq_iff _ _).1 (congrArg Prod.fst h1)
  have hk' : (3 : ℝ) = 2 * k := by linarith
  have : (3 : ℤ) = 2 * k := by exact_mod_cast hk'
  omega

/-- Non-example: a constant map gives no coordinates. -/
theorem not_isPeripheralCollar_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (T : Knot.Tube K) (ι : M → Y) (z : M) :
    ¬ T.IsPeripheralCollar I ι fun _ => z := fun h => by
  have := ((h.isTorusCollar.2.2.1 ((0, 0), ⟨0, by simp⟩) ((0, 0), ⟨1, by simp⟩)).1 rfl).1
  simp at this

/-- Non-example: coordinates of one boundary torus, when the boundary has a second one. -/
theorem not_isPeripheralCollar_twoBoundaries (T : Knot.Tube K) :
    ¬ T.IsPeripheralCollar torusModel
      (Sum.elim (shellMap T (pairRadius ∘ Sum.inl)) (shellMap T (pairRadius ∘ Sum.inr)))
      (fun p => (Sum.inl (torusCollar p) : ((Circle × Circle) × EuclideanHalfSpace 1) ⊕
        ((Circle × Circle) × EuclideanHalfSpace 1))) := fun h =>
  not_boundary_subset_sumInl torusCollar (boundary_torusCollar ▸ mem_image_of_mem torusCollar
    (show (((0, 0), ⟨0, left_mem_Icc.2 zero_le_one⟩) : (ℝ × ℝ) × Icc (0 : ℝ) 1) ∈
      {p : (ℝ × ℝ) × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 0} from rfl)) h.boundary_subset

/-- The origin of the coordinates lies at the common point of meridian and parallel. -/
theorem isPeripheralCollar_origin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {T : Knot.Tube K} {ι : M → Y} {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M}
    (h : T.IsPeripheralCollar I ι c) :
    c ((0, 0), ⟨0, by simp⟩) ∈ I.boundary M ∧ ι (c ((0, 0), ⟨0, by simp⟩)) = T 0 (0, 1) := by
  refine ⟨h.boundary_eq ▸ ⟨_, rfl, rfl⟩, ?_⟩
  simpa using h.longitude 0

/-- With a zero-framed tube the longitude of the coordinates is the preferred longitude: the
parallel that is null-homologous in the complement of the knot, run backwards. -/
theorem isPeripheralCollar_longitude_eq_parallel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M]
    {K₀ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Knot.Tube K₀} {ι : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M} (h : T.IsPeripheralCollar I ι c) (hT : T.IsZeroFramed) :
    (∀ y : ℝ, ι (c ((0, y), ⟨0, by simp⟩)) = T.parallel 0 0 (-(2 * Real.pi * y))) ∧
      T.parallelHomology 0 = 1 :=
  ⟨h.longitude, hT 0⟩

/-- Whatever the shift, the coordinates are those of a collar. -/
theorem isTorusCollar_shiftCollar {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsTorusCollar flatModel (shiftCollar f) :=
  ⟨contMDiff_shiftCollar hf, injective_mfderiv_shiftCollar hf, shiftCollar_eq_iff f,
    shiftCollar_face_subset f, isOpen_shiftCollar f⟩

/-- Non-example: the same coordinates inside a manifold with one more dimension are no collar,
their image not being a neighbourhood of the face. -/
theorem not_isTorusCollar_slice :
    ¬ IsTorusCollar (flatModel.prod 𝓘(ℝ, ℝ)) fun p => (shiftCollar (fun _ => 0) p, (0 : ℝ)) := by
  rintro ⟨-, -, -, -, ho⟩
  have hm : (shiftCollar (fun _ => 0) ((0, 0), ⟨0, left_mem_Icc.2 zero_le_one⟩), (0 : ℝ)) ∈
      (fun p => (shiftCollar (fun _ => 0) p, (0 : ℝ))) '' {p | (p.2 : ℝ) < 1} :=
    ⟨((0, 0), ⟨0, left_mem_Icc.2 zero_le_one⟩), (zero_lt_one : (0 : ℝ) < 1), rfl⟩
  obtain ⟨U, V, -, hV, hu, hv, hsub⟩ := isOpen_prod_iff.1 ho _ _ hm
  obtain ⟨t, ht, ht0⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hv))
      (self_mem_nhdsWithin : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ nhdsWithin 0 {0}ᶜ))
  obtain ⟨p, -, hp⟩ := hsub (mk_mem_prod hu ht)
  exact ht0 (congrArg Prod.snd hp).symm

/-- Example: the constant connection is in normal form along the collar. -/
theorem isInNormalForm_flatConnection (a b : ℂ) :
    (flatConnection a b).IsInNormalForm (shiftCollar fun _ => 0) a b := by
  refine ⟨isTorusCollar_shiftCollar contDiff_const, fun p v => ?_⟩
  obtain ⟨φ, -, hd⟩ := hasMFDerivAt_shiftCollar p (hasDerivAt_const (p.2 : ℝ) (0 : ℝ))
  refine (congrArg (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) =>
    flatConnection a b (shiftCollar (fun _ => 0) p) ![w]) (hd v)).trans ?_
  refine (flatConnection_apply a b _ (_, _)).trans ?_
  rw [(toEuclidean_apply _).1, (toEuclidean_apply _).2, zero_mul, add_zero]

/-- Non-example: a constant map is no collar, though its differential, zero, pulls every
connection back to the normal form with parameters zero. -/
theorem not_isInNormalForm_const :
    ¬ (flatConnection 0 0).IsInNormalForm
      (fun _ => shiftCollar (fun _ => 0) ((0, 0), ⟨0, left_mem_Icc.2 zero_le_one⟩)) 0 0 :=
    fun h => by
  have := ((h.1.2.2.1 ((0, 0), ⟨0, by simp⟩) ((0, 0), ⟨1, by simp⟩)).1 rfl).1
  simp at this

/-- The parameters of a normal form are unique. -/
theorem isInNormalForm_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)}
    {A : Connection I M G} {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M} {a b a' b' : ℂ}
    (h : A.IsInNormalForm c a b) (h' : A.IsInNormalForm c a' b') : a = a' ∧ b = b' := by
  have hc : (2 * Real.pi * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have key : ∀ v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1),
      2 * Real.pi * Complex.I * (a * v.1.1 + b * v.1.2) =
        2 * Real.pi * Complex.I * (a' * v.1.1 + b' * v.1.2) := fun v => by
    have := congrFun (congrFun ((h.2 ((0, 0), ⟨0, by simp⟩) v).symm.trans (h'.2 _ v)) 0) 0
    simpa using this
  exact ⟨mul_left_cancel₀ hc (by simpa using key ((1, 0), 0)),
    mul_left_cancel₀ hc (by simpa using key ((0, 1), 0))⟩

/-- Non-example: other parameters, the exchanged ones included, do not fit. -/
theorem not_isInNormalForm_flatConnection {a b a' b' : ℂ} (h : a' ≠ a ∨ b' ≠ b) :
    ¬ (flatConnection a b).IsInNormalForm (shiftCollar fun _ => 0) a' b' := fun h' => by
  obtain ⟨ha, hb⟩ := isInNormalForm_unique h' (isInNormalForm_flatConnection a b)
  exact h.elim (· ha) (· hb)

/-- Non-example: a collar whose `x` coordinate grows with `r` gives a `dr` component. -/
theorem not_isInNormalForm_sheared :
    ¬ (flatConnection 1 0).IsInNormalForm (shiftCollar id) 1 0 := fun h => by
  obtain ⟨φ, ⟨e, he⟩, hd⟩ := hasMFDerivAt_shiftCollar
    ((0, 0), ⟨0, left_mem_Icc.2 zero_le_one⟩) (hasDerivAt_id (0 : ℝ))
  have h1 := h.2 ((0, 0), ⟨0, left_mem_Icc.2 zero_le_one⟩) ((0, 0), e)
  replace h1 := (flatConnection_apply 1 0 _ (_, _)).symm.trans
    ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) =>
      flatConnection 1 0 _ ![w]) (hd ((0, 0), e))).symm.trans h1)
  rw [(toEuclidean_apply _).1, (toEuclidean_apply _).2, he] at h1
  simpa [Complex.ext_iff, Real.pi_ne_zero] using congrFun (congrFun h1 0) 0

/-- Non-example: a collar along which the form is normal on the boundary face alone. -/
theorem not_isInNormalForm_bent :
    ¬ (flatConnection 1 0).IsInNormalForm (shiftCollar fun r => r ^ 2) 1 0 := fun h => by
  obtain ⟨φ, ⟨e, he⟩, hd⟩ := hasMFDerivAt_shiftCollar
    ((0, 0), ⟨1, right_mem_Icc.2 zero_le_one⟩) (hasDerivAt_pow 2 (1 : ℝ))
  have h1 := h.2 ((0, 0), ⟨1, right_mem_Icc.2 zero_le_one⟩) ((0, 0), e)
  replace h1 := (flatConnection_apply 1 0 _ (_, _)).symm.trans
    ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) =>
      flatConnection 1 0 _ ![w]) (hd ((0, 0), e))).symm.trans h1)
  rw [(toEuclidean_apply _).1, (toEuclidean_apply _).2, he] at h1
  simpa [Complex.ext_iff, Real.pi_ne_zero] using congrFun (congrFun h1 0) 0

/-- Along the two circles of the boundary the holonomies of a normal form are together conjugate
to `diag (e^{2πia}, e^{-2πia})` and `diag (e^{2πib}, e^{-2πib})`. -/
theorem holonomy_of_isInNormalForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)}
    {A : Connection I M G} {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M} {a b : ℂ}
    (h : A.IsInNormalForm c a b) : ∃ (g : GL (Fin 2) ℂ) (hx hy : Matrix (Fin 2) (Fin 2) ℂ),
      A.HasHolonomyAlong (fun s => c ((s, 0), ⟨0, by simp⟩)) hx ∧
      A.HasHolonomyAlong (fun s => c ((0, s), ⟨0, by simp⟩)) hy ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) * hx * (g⁻¹ : GL (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * a),
          Complex.exp (-(2 * Real.pi * Complex.I * a))] ∧
      (g : Matrix (Fin 2) (Fin 2) ℂ) * hy * (g⁻¹ : GL (Fin 2) ℂ) =
        Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * b),
          Complex.exp (-(2 * Real.pi * Complex.I * b))] := by
  have key : ∀ L : ℝ →L[ℝ] ℝ × ℝ,
      A.HasHolonomyAlong (fun s => c (L s, ⟨0, by simp⟩))
        (NormedSpace.exp ((2 * Real.pi * Complex.I * (a * (L 1).1 + b * (L 1).2)) •
          Matrix.diagonal ![(1 : ℂ), -1])) := fun L => by
    have hγ : ContMDiff 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) ∞
        fun s : ℝ => (L s, (⟨0, by simp⟩ : Icc (0 : ℝ) 1)) :=
      L.contDiff.contMDiff.prodMk contMDiff_const
    refine A.hasHolonomyAlong_of_forall_eq (h.1.1.comp hγ).contMDiffOn fun s hs => ?_
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1))
        (fun r : ℝ => (L r, (⟨0, by simp⟩ : Icc (0 : ℝ) 1))) s
        (L.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) :=
      L.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const _ _)
    have h' := (((h.1.1 _).mdifferentiableAt (by simp)).hasMFDerivAt.comp s hd).hasMFDerivWithinAt
      (s := Icc (0 : ℝ) 1) |>.mfderivWithin
        ((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt
    rw [show mfderivWithin 𝓘(ℝ, ℝ) I (fun s : ℝ => c (L s, ⟨0, by simp⟩)) (Icc 0 1) s = _ from h']
    exact (h.2 _ ((L.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) (1 : ℝ))).trans (by simp)
  refine ⟨1, _, _, ?_, ?_, by simpa using exp_smul_diagonal (2 * Real.pi * Complex.I * a),
    by simpa using exp_smul_diagonal (2 * Real.pi * Complex.I * b)⟩
  · simpa using key (ContinuousLinearMap.inl ℝ ℝ ℝ)
  · simpa using key (ContinuousLinearMap.inr ℝ ℝ ℝ)

end

end Gauge.KirkKlassen.NormalForm.Sanity
