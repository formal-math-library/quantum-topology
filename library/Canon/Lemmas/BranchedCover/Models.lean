/-
The local models of double branched coverings: the squaring map, the angle-doubling map of the
plane, and the squaring map on a product with a curve.
-/
import Canon.Lemmas.BranchedCover.EvenlyCovered
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Squaring, angle doubling, and squaring along a curve

* The squaring maps `z ↦ z²` of `ℂ` and `(z, t) ↦ (z², t)` of `ℂ × ℝ`: both are continuous,
  proper, closed, open and surjective, their fibres are the orbits of `z ↦ -z`, and they evenly
  cover, with two sheets, every point off the origin (off the axis `z = 0`).
* `BranchedCover.polarDouble`: the map of the plane that doubles the angle, in polar coordinates
  `(r, θ) ↦ (r, 2θ)` (`BranchedCover.polarDouble_polar`); it is `z ↦ z² / |z|`, and it is the
  squaring map after the homeomorphism `BranchedCover.sqrtScale`, `z ↦ z / √|z|`, of the plane.
* The angle-doubling model `(z, t) ↦ (polarDouble z, t)` of `ℂ × ℝ`: it is continuous, it evenly
  covers, with two sheets, every point off the axis, and a map is given by it in suitable charts
  exactly when it is given by the squaring model `(z, t) ↦ (z², t)` in suitable charts
  (`BranchedCover.exists_charts_sq_iff_polarDouble`).
* For a space `Y` the map `(y, z) ↦ (y, z²)` of `Y × ℂ` evenly covers, with two sheets, every
  point off `Y × {0}` (`BranchedCover.isEvenlyCovered_prod_sq`), and over a piece of `Y`
  homeomorphic to an open set of the line it is the map `(z, t) ↦ (z², t)` of `ℂ × ℝ` in suitable
  coordinates (`BranchedCover.exists_charts_prod_sq`).  Every point of the circle has such a
  neighbourhood (`BranchedCover.exists_chart_circle`).
* The curve `t ↦ (e^{2it}, e^{-3it}) / √2`, a trefoil on the Clifford torus, is the set of the
  points `(√2 a², 2 conj a³)` with `|a|² = 1/2` (`BranchedCover.exists_sqrt_two_mul_sq_iff`).
-/

open Set Topology

noncomputable section

namespace BranchedCover

/-- The squaring map of `ℂ` is proper. -/
theorem isProperMap_sq : IsProperMap (fun z : ℂ => z ^ 2) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K hK => ?_⟩
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage (by fun_prop)) ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine (isBounded_iff_forall_norm_le.2 ⟨max 1 R, fun z hz => ?_⟩)
  have h1 : ‖z‖ ^ 2 ≤ R := by simpa using hR _ hz
  by_cases h : ‖z‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · have h' : 1 < ‖z‖ := not_le.1 h
    exact le_trans (by nlinarith [norm_nonneg z]) (le_max_right _ _)

/-- The squaring map of `ℂ` is a closed map. -/
theorem isClosedMap_sq : IsClosedMap (fun z : ℂ => z ^ 2) :=
  isProperMap_sq.isClosedMap

/-- The squaring map of `ℂ` is surjective. -/
theorem sq_surjective : Function.Surjective (fun z : ℂ => z ^ 2) := fun u =>
  IsAlgClosed.exists_pow_nat_eq u zero_lt_two

/-- The fibres of the squaring map of `ℂ` are the orbits of `z ↦ -z`. -/
theorem sq_eq_sq_iff (z w : ℂ) : z ^ 2 = w ^ 2 ↔ w = z ∨ w = -z := by
  rw [eq_comm, sq_eq_sq_iff_eq_or_eq_neg]

/-- The squaring map of `ℂ` is a quotient map. -/
theorem isQuotientMap_sq : IsQuotientMap (fun z : ℂ => z ^ 2) :=
  isClosedMap_sq.isQuotientMap (by fun_prop) sq_surjective

/-- The squaring map of `ℂ` is an open map. -/
theorem isOpenMap_sq : IsOpenMap (fun z : ℂ => z ^ 2) :=
  isOpenMap_of_involution (τ := fun z => -z) isQuotientMap_sq (by fun_prop) (fun z => neg_neg z)
    sq_eq_sq_iff

/-- The map `(z, t) ↦ (z², t)` of `ℂ × ℝ` is continuous. -/
theorem continuous_sqModel : Continuous (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) := by fun_prop

/-- The map `(z, t) ↦ (z², t)` of `ℂ × ℝ` is proper. -/
theorem isProperMap_sqModel : IsProperMap (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) :=
  isProperMap_sq.prodMap isProperMap_id

/-- The map `(z, t) ↦ (z², t)` of `ℂ × ℝ` is surjective. -/
theorem sqModel_surjective : Function.Surjective (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) := by
  rintro ⟨u, t⟩
  obtain ⟨w, hw⟩ := sq_surjective u
  exact ⟨(w, t), by simpa using hw⟩

/-- The fibres of `(z, t) ↦ (z², t)` are the orbits of `(z, t) ↦ (-z, t)`. -/
theorem sqModel_eq_iff (q q' : ℂ × ℝ) :
    (q.1 ^ 2, q.2) = (q'.1 ^ 2, q'.2) ↔ q' = q ∨ q' = (-q.1, q.2) := by
  obtain ⟨z, t⟩ := q
  obtain ⟨z', t'⟩ := q'
  simp only [Prod.mk.injEq, sq_eq_sq_iff]
  constructor
  · rintro ⟨h | h, rfl⟩
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨Or.inl h, rfl⟩
    · exact ⟨Or.inr h, rfl⟩

/-- The map `(z, t) ↦ (z², t)` of `ℂ × ℝ` is an open map. -/
theorem isOpenMap_sqModel : IsOpenMap (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) :=
  isOpenMap_sq.prodMap IsOpenMap.id

/-- The map `(z, t) ↦ (z², t)` of `ℂ × ℝ` is a quotient map. -/
theorem isQuotientMap_sqModel : IsQuotientMap (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) :=
  isOpenMap_sqModel.isQuotientMap continuous_sqModel sqModel_surjective

/-- Every point off the axis `z = 0` is evenly covered, with two sheets, by `(z, t) ↦ (z², t)`. -/
theorem isEvenlyCovered_sqModel {x : ℂ × ℝ} (hx : x.1 ≠ 0) :
    IsEvenlyCovered (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) x (Fin 2) := by
  obtain ⟨⟨w, t⟩, rfl⟩ := sqModel_surjective x
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hx
  refine isEvenlyCovered_fin_two_of_involution (τ := fun q : ℂ × ℝ => (-q.1, q.2))
    isQuotientMap_sqModel (by fun_prop) (fun q => by simp) sqModel_eq_iff (x := (w, t)) ?_
  intro h
  have h1 : -w = w := congrArg Prod.fst h
  exact hw (by linear_combination (-1 / 2 : ℂ) * h1)

/-- The only point that `(z, t) ↦ (z², t)` sends to the point `(0, t)` of the axis is `(0, t)`. -/
theorem sqModel_eq_axis_iff (q : ℂ × ℝ) (t : ℝ) : (q.1 ^ 2, q.2) = ((0 : ℂ), t) ↔ q = (0, t) := by
  obtain ⟨z, s⟩ := q
  simp

/-- An open subset of `ℂ × ℝ` that contains a point `(u₀, t)` contains a point `(u, t)` off the
axis `z = 0`. -/
theorem exists_ne_zero_mem_of_isOpen {S : Set (ℂ × ℝ)} (hS : IsOpen S) {u₀ : ℂ} {t : ℝ}
    (h : (u₀, t) ∈ S) : ∃ u : ℂ, u ≠ 0 ∧ (u, t) ∈ S := by
  by_cases hu : u₀ = 0
  · subst hu
    have hS' : IsOpen ((fun u : ℂ => (u, t)) ⁻¹' S) := hS.preimage (by fun_prop)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS' 0 h
    refine ⟨((ε / 2 : ℝ) : ℂ), ?_, hball ?_⟩
    · exact_mod_cast (half_pos hε).ne'
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε
  · exact ⟨u₀, hu, h⟩

/-- The map `z ↦ z / √|z|` of the plane (with `0 ↦ 0`): it keeps the argument and replaces the
modulus by its square root. -/
def sqrtScaleFun (z : ℂ) : ℂ := ((Real.sqrt ‖z‖)⁻¹ : ℝ) • z

/-- The modulus of `z / √|z|` is `√|z|`. -/
theorem norm_sqrtScaleFun (z : ℂ) : ‖sqrtScaleFun z‖ = Real.sqrt ‖z‖ := by
  by_cases hz : z = 0
  · simp [sqrtScaleFun, hz]
  · have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.2 h0
    rw [sqrtScaleFun, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le)]
    have h2 : Real.sqrt ‖z‖ * Real.sqrt ‖z‖ = ‖z‖ := Real.mul_self_sqrt h0.le
    field_simp
    nlinarith

/-- The map `z ↦ z / √|z|` is continuous. -/
theorem continuous_sqrtScaleFun : Continuous sqrtScaleFun := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : sqrtScaleFun 0 = 0 := by simp [sqrtScaleFun]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have h1 : (fun z : ℂ => ‖sqrtScaleFun z‖) = fun z : ℂ => Real.sqrt ‖z‖ :=
      funext norm_sqrtScaleFun
    rw [h1]
    have h2 : Continuous fun z : ℂ => Real.sqrt ‖z‖ := by fun_prop
    simpa using h2.tendsto 0
  · have h1 : Real.sqrt ‖z‖ ≠ 0 := (Real.sqrt_pos.2 (norm_pos_iff.2 hz)).ne'
    have h2 : ContinuousAt (fun z : ℂ => (Real.sqrt ‖z‖)⁻¹) z :=
      ContinuousAt.inv₀ (by fun_prop) h1
    exact h2.smul continuousAt_id

/-- The homeomorphism `z ↦ z / √|z|` of the plane, with inverse `u ↦ |u| u`. -/
def sqrtScale : ℂ ≃ₜ ℂ where
  toFun := sqrtScaleFun
  invFun u := ‖u‖ • u
  left_inv z := by
    by_cases hz : z = 0
    · simp [sqrtScaleFun, hz]
    · have h1 : Real.sqrt ‖z‖ ≠ 0 := (Real.sqrt_pos.2 (norm_pos_iff.2 hz)).ne'
      change ‖sqrtScaleFun z‖ • sqrtScaleFun z = z
      rw [norm_sqrtScaleFun, sqrtScaleFun, smul_smul, mul_inv_cancel₀ h1, one_smul]
  right_inv u := by
    by_cases hu : u = 0
    · simp [sqrtScaleFun, hu]
    · have h0 : 0 < ‖u‖ := norm_pos_iff.2 hu
      have h1 : ‖‖u‖ • u‖ = ‖u‖ * ‖u‖ := by
        rw [norm_smul, Real.norm_of_nonneg h0.le]
      change sqrtScaleFun (‖u‖ • u) = u
      rw [sqrtScaleFun, h1, Real.sqrt_mul_self h0.le, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  continuous_toFun := continuous_sqrtScaleFun
  continuous_invFun := by fun_prop

/-- The homeomorphism `sqrtScale` at a point. -/
theorem sqrtScale_apply (z : ℂ) : sqrtScale z = ((Real.sqrt ‖z‖)⁻¹ : ℝ) • z := rfl

/-- The angle-doubling map of the plane: in polar coordinates `(r, θ) ↦ (r, 2θ)`, that is, a
point `z` of modulus `r = |z|` and argument `θ = arg z` goes to `r exp (2 i θ)`. -/
def polarDouble (z : ℂ) : ℂ :=
  (‖z‖ : ℂ) * Complex.exp ((2 * Complex.arg z : ℝ) * Complex.I)

/-- The angle-doubling map is `z ↦ z² / |z|` (with `0 ↦ 0`). -/
theorem polarDouble_eq_div (z : ℂ) : polarDouble z = z ^ 2 / (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [polarDouble, hz]
  · have h0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    have h1 : z ^ 2 = (‖z‖ : ℂ) ^ 2 * Complex.exp ((2 * Complex.arg z : ℝ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [polarDouble, h1]
    field_simp

/-- In polar coordinates the map `polarDouble` is `(r, θ) ↦ (r, 2θ)`, for every determination
`θ` of the angle. -/
theorem polarDouble_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarDouble (r * Complex.exp (θ * Complex.I)) = r * Complex.exp ((2 * θ : ℝ) * Complex.I) := by
  rw [polarDouble_eq_div]
  by_cases h0 : r = 0
  · simp [h0]
  · have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr]
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
    rw [hn, mul_pow, ← Complex.exp_nat_mul]
    field_simp
    congr 1
    push_cast
    ring

/-- The angle-doubling map keeps the modulus. -/
theorem norm_polarDouble (z : ℂ) : ‖polarDouble z‖ = ‖z‖ := by
  rw [polarDouble, norm_mul, Complex.norm_real, norm_norm, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The angle-doubling map is the squaring map after the homeomorphism `z ↦ z / √|z|`. -/
theorem polarDouble_eq_sq (z : ℂ) : polarDouble z = sqrtScale z ^ 2 := by
  rw [polarDouble_eq_div]
  by_cases hz : z = 0
  · simp [sqrtScale_apply, hz]
  · have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : Real.sqrt ‖z‖ ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have h2 : ((Real.sqrt ‖z‖ : ℝ) : ℂ) ^ 2 = (‖z‖ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h0.le]
    rw [sqrtScale_apply, Complex.real_smul, mul_pow, Complex.ofReal_inv, inv_pow, h2]
    field_simp

/-- The angle-doubling map vanishes only at the origin. -/
theorem polarDouble_eq_zero_iff (z : ℂ) : polarDouble z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_polarDouble, norm_eq_zero]

/-- The angle-doubling map takes the same value at `z` and at `-z`. -/
theorem polarDouble_neg (z : ℂ) : polarDouble (-z) = polarDouble z := by
  rw [polarDouble_eq_div, polarDouble_eq_div, neg_sq, norm_neg]

/-- The angle-doubling map is surjective. -/
theorem polarDouble_surjective : Function.Surjective polarDouble := by
  intro u
  obtain ⟨w, hw⟩ := sq_surjective u
  exact ⟨sqrtScale.symm w, by rw [polarDouble_eq_sq, Homeomorph.apply_symm_apply]; exact hw⟩

/-- The homeomorphism `(z, t) ↦ (z / √|z|, t)` of `ℂ × ℝ`, which carries the angle-doubling map
`(z, t) ↦ (polarDouble z, t)` to the squaring map `(z, t) ↦ (z², t)`. -/
def sqrtScaleModel : ℂ × ℝ ≃ₜ ℂ × ℝ := sqrtScale.prodCongr (Homeomorph.refl ℝ)

/-- The angle-doubling model is the squaring model after `sqrtScaleModel`. -/
theorem polarModel_eq (q : ℂ × ℝ) :
    (polarDouble q.1, q.2) = ((sqrtScaleModel q).1 ^ 2, (sqrtScaleModel q).2) := by
  simp [sqrtScaleModel, polarDouble_eq_sq]

/-- The squaring model is the angle-doubling model after the inverse of `sqrtScaleModel`. -/
theorem sqModel_eq (q : ℂ × ℝ) :
    (q.1 ^ 2, q.2) = (polarDouble (sqrtScaleModel.symm q).1, (sqrtScaleModel.symm q).2) := by
  simp [sqrtScaleModel, polarDouble_eq_sq]

/-- The map `(z, t) ↦ (polarDouble z, t)` of `ℂ × ℝ` is continuous. -/
theorem continuous_polarModel : Continuous (fun q : ℂ × ℝ => (polarDouble q.1, q.2)) := by
  have h : (fun q : ℂ × ℝ => (polarDouble q.1, q.2)) =
      (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ∘ sqrtScaleModel := funext polarModel_eq
  rw [h]
  exact continuous_sqModel.comp sqrtScaleModel.continuous

/-- Every point off the axis `z = 0` is evenly covered, with two sheets, by
`(z, t) ↦ (polarDouble z, t)`. -/
theorem isEvenlyCovered_polarModel {x : ℂ × ℝ} (hx : x.1 ≠ 0) :
    IsEvenlyCovered (fun q : ℂ × ℝ => (polarDouble q.1, q.2)) x (Fin 2) := by
  have h : (fun q : ℂ × ℝ => (polarDouble q.1, q.2)) =
      (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ∘ sqrtScaleModel := funext polarModel_eq
  rw [h]
  exact (isEvenlyCovered_sqModel hx).comp_homeomorph sqrtScaleModel

/-- A point of the axis `z = 0` has exactly one preimage under `(z, t) ↦ (polarDouble z, t)`. -/
theorem polarModel_eq_axis_iff (q : ℂ × ℝ) (t : ℝ) :
    (polarDouble q.1, q.2) = ((0 : ℂ), t) ↔ q = (0, t) := by
  obtain ⟨z, s⟩ := q
  simp [polarDouble_eq_zero_iff]

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- Near a point `b`, a map `p` is the squaring model `(z, t) ↦ (z², t)` in suitable charts
exactly when it is the angle-doubling model `(z, t) ↦ (polarDouble z, t)` in suitable charts: the
chart upstairs is changed by `(z, t) ↦ (z / √|z|, t)`. -/
theorem exists_charts_sq_iff_polarDouble (p : M → X) (B : Set X) (b : X) :
    (∃ (e : OpenPartialHomeomorph M (ℂ × ℝ)) (e' : OpenPartialHomeomorph X (ℂ × ℝ)),
      b ∈ e'.source ∧ e.source = p ⁻¹' e'.source ∧
      e.target = (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target ∧
      (∀ y ∈ e.source, e' (p y) = ((e y).1 ^ 2, (e y).2)) ∧
      ∀ x ∈ e'.source, x ∈ B ↔ (e' x).1 = 0) ↔
    ∃ (e : OpenPartialHomeomorph M (ℂ × ℝ)) (e' : OpenPartialHomeomorph X (ℂ × ℝ)),
      b ∈ e'.source ∧ e.source = p ⁻¹' e'.source ∧
      e.target = (fun q : ℂ × ℝ => (polarDouble q.1, q.2)) ⁻¹' e'.target ∧
      (∀ y ∈ e.source, e' (p y) = (polarDouble (e y).1, (e y).2)) ∧
      ∀ x ∈ e'.source, x ∈ B ↔ (e' x).1 = 0 := by
  constructor
  · rintro ⟨e, e', hbs, hs, ht, hcomm, hB⟩
    refine ⟨e.trans sqrtScaleModel.symm.toOpenPartialHomeomorph, e', hbs, ?_, ?_, ?_, hB⟩
    · rw [OpenPartialHomeomorph.trans_source, hs]
      ext y
      simp
    · ext q
      simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
        univ_inter, mem_preimage]
      rw [ht, mem_preimage, polarModel_eq]
      rfl
    · intro y hy
      have hy' : y ∈ e.source := by
        rw [OpenPartialHomeomorph.trans_source] at hy
        exact hy.1
      rw [hcomm y hy', sqModel_eq]
      rfl
  · rintro ⟨e, e', hbs, hs, ht, hcomm, hB⟩
    refine ⟨e.trans sqrtScaleModel.toOpenPartialHomeomorph, e', hbs, ?_, ?_, ?_, hB⟩
    · rw [OpenPartialHomeomorph.trans_source, hs]
      ext y
      simp
    · ext q
      simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
        univ_inter, mem_preimage]
      rw [ht, mem_preimage, sqModel_eq]
      rfl
    · intro y hy
      have hy' : y ∈ e.source := by
        rw [OpenPartialHomeomorph.trans_source] at hy
        exact hy.1
      rw [hcomm y hy', polarModel_eq]
      rfl

variable {Y : Type*} [TopologicalSpace Y]

/-- For a Hausdorff space `Y`, every point of `Y × ℂ` off `Y × {0}` is evenly covered, with two
sheets, by `(y, z) ↦ (y, z²)`. -/
theorem isEvenlyCovered_prod_sq [T2Space Y] {x : Y × ℂ} (hx : x.2 ≠ 0) :
    IsEvenlyCovered (fun q : Y × ℂ => (q.1, q.2 ^ 2)) x (Fin 2) := by
  obtain ⟨w, hw⟩ := sq_surjective x.2
  simp only at hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hx (by rw [← hw]; simp)
  have hq : IsQuotientMap (fun q : Y × ℂ => (q.1, q.2 ^ 2)) :=
    (IsOpenMap.id.prodMap isOpenMap_sq).isQuotientMap (by fun_prop) (fun q => by
      obtain ⟨v, hv⟩ := sq_surjective q.2
      exact ⟨(q.1, v), Prod.ext rfl hv⟩)
  have hx' : x = (fun q : Y × ℂ => (q.1, q.2 ^ 2)) (x.1, w) := Prod.ext rfl hw.symm
  rw [hx']
  refine isEvenlyCovered_fin_two_of_involution (τ := fun q : Y × ℂ => (q.1, -q.2)) hq
    (by fun_prop) (fun q => by simp) (fun q q' => ?_) (fun h => hw0 ?_)
  · constructor
    · intro h
      have h' : (q.1, q.2 ^ 2) = (q'.1, q'.2 ^ 2) := h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      rcases (sq_eq_sq_iff q.2 q'.2).1 h2 with h3 | h3
      · exact Or.inl (Prod.ext h1.symm h3)
      · exact Or.inr (Prod.ext h1.symm h3)
    · rintro (rfl | rfl)
      · rfl
      · simp
  · have h2 : -w = w := congrArg Prod.snd h
    exact self_eq_neg.1 h2.symm

/-- Over the domain of a chart `a` of `Y` with values in the line, the map `(y, z) ↦ (y, z²)` of
`Y × ℂ` is `(z, t) ↦ (z², t)` in the coordinates `(y, z) ↦ (z, a y)`, which carry `Y × {0}` to the
axis `z = 0`. -/
theorem exists_charts_prod_sq (a : OpenPartialHomeomorph Y ℝ) {b : Y × ℂ} (hb : b.1 ∈ a.source) :
    ∃ (e e' : OpenPartialHomeomorph (Y × ℂ) (ℂ × ℝ)),
      b ∈ e'.source ∧ e.source = (fun q : Y × ℂ => (q.1, q.2 ^ 2)) ⁻¹' e'.source ∧
      e.target = (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target ∧
      (∀ y ∈ e.source, e' (y.1, y.2 ^ 2) = ((e y).1 ^ 2, (e y).2)) ∧
      ∀ x ∈ e'.source, x.2 = 0 ↔ (e' x).1 = 0 := by
  refine ⟨(a.prod (OpenPartialHomeomorph.refl ℂ)).trans
      (Homeomorph.prodComm ℝ ℂ).toOpenPartialHomeomorph,
    (a.prod (OpenPartialHomeomorph.refl ℂ)).trans
      (Homeomorph.prodComm ℝ ℂ).toOpenPartialHomeomorph, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hb]
  · ext q
    simp
  · ext q
    simp
  · intro y _
    simp
  · intro x _
    simp

/-- Every point of the circle has a neighbourhood homeomorphic to an open subset of the line. -/
theorem exists_chart_circle (φ : Circle) : ∃ a : OpenPartialHomeomorph Circle ℝ, φ ∈ a.source := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective φ
  obtain ⟨e, he, hexp⟩ := isLocalHomeomorph_circleExp t
  refine ⟨e.symm, ?_⟩
  rw [e.symm_source, hexp]
  exact e.map_source he

/-- The points `(√2 a², 2 conj a³)` with `|a|² = 1/2` are the points of the curve
`t ↦ (e^{2it}, e^{-3it}) / √2`. -/
theorem exists_sqrt_two_mul_sq_iff (u v : ℂ) :
    (∃ a : ℂ, ‖a‖ ^ 2 = 1 / 2 ∧ u = (Real.sqrt 2 : ℂ) * a ^ 2 ∧
        v = 2 * (starRingEnd ℂ) a ^ 3) ↔
      ∃ t : ℝ, u = Complex.exp (2 * t * Complex.I) / (Real.sqrt 2 : ℂ) ∧
        v = Complex.exp (-3 * t * Complex.I) / (Real.sqrt 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    rw [h] at h2
    norm_num at h2
  have key : ∀ t : ℝ,
      ‖Complex.exp (t * Complex.I) / (Real.sqrt 2 : ℂ)‖ ^ 2 = 1 / 2 ∧
      (Real.sqrt 2 : ℂ) * (Complex.exp (t * Complex.I) / (Real.sqrt 2 : ℂ)) ^ 2 =
        Complex.exp (2 * t * Complex.I) / (Real.sqrt 2 : ℂ) ∧
      2 * (starRingEnd ℂ) (Complex.exp (t * Complex.I) / (Real.sqrt 2 : ℂ)) ^ 3 =
        Complex.exp (-3 * t * Complex.I) / (Real.sqrt 2 : ℂ) := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    · have h : Complex.exp (2 * t * Complex.I) = Complex.exp (t * Complex.I) ^ 2 := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h, div_pow, h2]
      field_simp
      rw [h2]
    · have h : Complex.exp (-3 * t * Complex.I) =
          (starRingEnd ℂ) (Complex.exp (t * Complex.I)) ^ 3 := by
        rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast
        ring
      have h3 : (Real.sqrt 2 : ℂ) ^ 3 = 2 * (Real.sqrt 2 : ℂ) := by
        rw [pow_succ, h2]
      rw [h, map_div₀, Complex.conj_ofReal, div_pow, h3]
      field_simp
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩
    have hn : ‖a‖ = 1 / Real.sqrt 2 := by
      have h1 : ‖a‖ = Real.sqrt (1 / 2) := by
        rw [← ha, Real.sqrt_sq (norm_nonneg a)]
      rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hae : a = Complex.exp (Complex.arg a * Complex.I) / (Real.sqrt 2 : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I a, hn]
      push_cast
      ring
    refine ⟨Complex.arg a, ?_, ?_⟩
    · rw [← (key (Complex.arg a)).2.1, ← hae]
    · rw [← (key (Complex.arg a)).2.2, ← hae]
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨Complex.exp (t * Complex.I) / (Real.sqrt 2 : ℂ), (key t).1, (key t).2.1.symm,
      (key t).2.2.symm⟩

end BranchedCover
