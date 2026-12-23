import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The bundle of configurations on lines

The Bott–Taubes anomaly is an integral over a bundle on the sphere: over the direction `u` lie the
configurations of the vertices of a Jacobi diagram whose univalent vertices are in their order on
the oriented line `ℝ u`, modulo translations along the line and positive homotheties.  The library
takes the representatives with first leg `0` and last leg `1` over a chart of the sphere.  Here the
bundle is built as a quotient, and the representatives are shown to be the part of it over all
directions but a half meridian.

## Main definitions

* `Checks.AnomalyBundle.Configuration`: a direction and a configuration on its line.
* `Checks.AnomalyBundle.Bundle`: the configurations modulo translations and homotheties.

## Main statement

* `Checks.AnomalyBundle.exists_homeomorph`: the domain of the integral is the bundle over the
  directions off a half meridian.
-/

open Set Topology Jacobi Jacobi.Diagram

noncomputable section

namespace Checks.AnomalyBundle

/-- Euclidean 3-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {t m : ℕ}

variable (t m) in
/-- A direction `u`, increasing parameters of `m + 2` legs on the line `ℝ u`, and the points of `t`
further vertices, all the points distinct. -/
def Configuration : Type :=
  {c : Space × (Fin (m + 2) → ℝ) × (Fin t → Space) // ‖c.1‖ = 1 ∧ StrictMono c.2.1 ∧
    Function.Injective (Sum.elim c.2.2 fun l => c.2.1 l • c.1)}

instance : TopologicalSpace (Configuration t m) := instTopologicalSpaceSubtype

/-- The second configuration is on the same line as the first one, which a positive homothety and
a translation along the line carry to it. -/
def IsMoved (c d : Configuration t m) : Prop :=
  d.1.1 = c.1.1 ∧ ∃ a b : ℝ, 0 < a ∧ (∀ l, d.1.2.1 l = a * c.1.2.1 l + b) ∧
    ∀ v, d.1.2.2 v = a • c.1.2.2 v + b • c.1.1

/-- The homotheties and translations of the lines form a group, so that configurations that they
carry to each other form classes. -/
theorem isMoved_equivalence : Equivalence (IsMoved (t := t) (m := m)) where
  refl c := ⟨rfl, 1, 0, one_pos, by simp, by simp⟩
  symm := by
    rintro c d ⟨h, a, b, ha, hs, hx⟩
    refine ⟨h.symm, a⁻¹, -(a⁻¹ * b), inv_pos.2 ha, fun l => ?_, fun v => ?_⟩
    · rw [hs]
      field_simp
      ring
    · rw [hx, h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, neg_smul,
        add_neg_cancel_right]
  trans := by
    rintro c d e ⟨h, a, b, ha, hs, hx⟩ ⟨h', a', b', ha', hs', hx'⟩
    refine ⟨h'.trans h, a' * a, a' * b + b', mul_pos ha' ha, fun l => ?_, fun v => ?_⟩
    · rw [hs', hs]
      ring
    · rw [hx', hx, h]
      module

variable (t m) in
/-- The bundle: configurations on oriented lines modulo translations along the line and positive
homotheties. -/
def Bundle : Type :=
  Quotient ⟨IsMoved (t := t) (m := m), isMoved_equivalence⟩

instance : TopologicalSpace (Bundle t m) := instTopologicalSpaceQuotient

/-- The class of a configuration. -/
def Bundle.mk (c : Configuration t m) : Bundle t m :=
  Quotient.mk _ c

/-- The projection of the bundle to the sphere. -/
def Bundle.direction : Bundle t m → Space :=
  Quotient.lift (fun c : Configuration t m => c.1.1) fun _ _ h => h.1.symm

/-- The directions that the spherical coordinates miss. -/
def halfMeridian : Set Space :=
  {u | u 1 = 0 ∧ 0 ≤ u 0}

/-- The spherical coordinates of a direction. -/
def polar (u : Space) : ℝ × ℝ :=
  (Real.arccos (u 2), Complex.arg (-⟨u 0, u 1⟩) + Real.pi)

/-- The chart of the sphere. -/
abbrev chart : Set (ℝ × ℝ) :=
  Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)

/-- The spherical coordinates of the chart are found again. -/
theorem polar_lineDirection {q : ℝ × ℝ} (hq : q ∈ chart) : polar (lineDirection q) = q := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine Prod.ext ?_ ?_
  · simpa [polar, lineDirection] using Real.arccos_cos h1.le h2.le
  · have : (-⟨lineDirection q 0, lineDirection q 1⟩ : ℂ) = (Real.sin q.1 : ℂ) *
        (Complex.cos (q.2 - Real.pi : ℝ) + Complex.sin (q.2 - Real.pi : ℝ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi, Real.sin_sub_pi]
      apply Complex.ext <;> simp [lineDirection, -Complex.ofReal_sin, -Complex.ofReal_cos]
    rw [polar, this, Complex.arg_mul_cos_add_sin_mul_I (Real.sin_pos_of_pos_of_lt_pi h1 h2)
      ⟨by linarith, by linarith⟩]
    ring

/-- Off the half meridian the negative of the horizontal part has a continuous argument. -/
theorem neg_mem_slitPlane {u : Space} (h : u ∉ halfMeridian) :
    (-⟨u 0, u 1⟩ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h1 : u 1 = 0
  · exact .inl (by simpa using not_le.1 fun h0 => h ⟨h1, h0⟩)
  · exact .inr (by simpa using h1)

/-- The spherical coordinates are continuous off the half meridian. -/
theorem continuousOn_polar : ContinuousOn polar halfMeridianᶜ := by
  have h (i : Fin 3) : Continuous fun u : Space => u i := by fun_prop
  refine (Real.continuous_arccos.comp (h 2)).continuousOn.prodMk (ContinuousOn.add
    (fun u hu => ContinuousAt.continuousWithinAt ?_) continuousOn_const)
  refine ContinuousAt.comp (f := fun u : Space => (-⟨u 0, u 1⟩ : ℂ))
    (Complex.continuousAt_arg (neg_mem_slitPlane hu)) (Continuous.continuousAt ?_)
  exact (Complex.equivRealProdCLM.symm.continuous.comp ((h 0).prodMk (h 1))).neg

/-- Every direction off the half meridian has its spherical coordinates in the chart. -/
theorem polar_mem {u : Space} (hu : ‖u‖ = 1) (h : u ∉ halfMeridian) :
    polar u ∈ chart ∧ lineDirection (polar u) = u := by
  have hz := neg_mem_slitPlane h
  have hz0 := Complex.slitPlane_ne_zero hz
  have hn : ‖(-⟨u 0, u 1⟩ : ℂ)‖ = √(1 - u 2 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hu
    simp only [Real.norm_eq_abs, sq_abs] at hu
    rw [norm_neg, Complex.norm_def, Complex.normSq_mk]
    congr 1
    linarith
  have hp : 0 < √(1 - u 2 ^ 2) := hn ▸ norm_pos_iff.2 hz0
  have h2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one (u 2)).1 (by linarith [Real.sqrt_pos.1 hp]))
  refine ⟨⟨⟨Real.arccos_pos.2 h2.2, lt_of_le_of_ne (Real.arccos_le_pi _) fun e => ?_⟩, ?_, ?_⟩, ?_⟩
  · exact h2.1.not_ge (Real.arccos_eq_pi.1 e)
  · show 0 < Complex.arg _ + Real.pi
    linarith [Complex.neg_pi_lt_arg (-⟨u 0, u 1⟩)]
  · show Complex.arg _ + Real.pi < 2 * Real.pi
    linarith [lt_of_le_of_ne (Complex.arg_le_pi (-⟨u 0, u 1⟩))
      (Complex.mem_slitPlane_iff_arg.1 hz).1]
  · ext i
    fin_cases i
    · simp [lineDirection, polar, Real.sin_arccos, Real.cos_add_pi, Complex.cos_arg hz0, hn,
        mul_div_cancel₀ _ hp.ne']
    · simp [lineDirection, polar, Real.sin_arccos, Real.sin_add_pi, Complex.sin_arg, hn,
        mul_div_cancel₀ _ hp.ne']
    · simp [lineDirection, polar, Real.cos_arccos h2.1.le h2.2.le]

/-- The configuration that a point of the domain of the integral represents. -/
def ofDomain (D : Diagram (Fin t) (Fin (m + 2))) (c : D.anomalyDomain) : Configuration t m :=
  ⟨(lineDirection c.1.1, lineParameter c.1.2.1, c.1.2.2), norm_lineDirection _, c.2.2.1, c.2.2.2⟩

/-- The length of the part of the line between the first and the last leg. -/
def length (c : Configuration t m) : ℝ :=
  c.1.2.1 (Fin.last _) - c.1.2.1 0

/-- The last leg lies behind the first one. -/
theorem length_pos (c : Configuration t m) : 0 < length c :=
  sub_pos.2 (c.2.2.1 Fin.last_pos)

/-- The coordinates of the configuration with first leg `0` and last leg `1` to which a homothety
and a translation carry the given one. -/
def normalise (c : Configuration t m) : (ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Space) :=
  (polar c.1.1, fun i => (length c)⁻¹ * (c.1.2.1 i.castSucc.succ - c.1.2.1 0),
    fun v => (length c)⁻¹ • (c.1.2.2 v - c.1.2.1 0 • c.1.1))

/-- The first leg of a representative is at `0`. -/
theorem lineParameter_zero (v : Fin m → ℝ) : lineParameter v 0 = 0 :=
  rfl

/-- The last leg of a representative is at `1`. -/
theorem lineParameter_last (v : Fin m → ℝ) : lineParameter v (Fin.last _) = 1 := by
  rw [lineParameter, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

/-- The legs of the normalised configuration. -/
theorem lineParameter_normalise (c : Configuration t m) (l : Fin (m + 2)) :
    lineParameter (normalise c).2.1 l = (length c)⁻¹ * (c.1.2.1 l - c.1.2.1 0) := by
  refine Fin.cases (by simp [lineParameter]) (fun l => ?_) l
  refine Fin.lastCases ?_ (fun l => by simp [lineParameter, normalise]) l
  rw [Fin.succ_last, lineParameter_last, ← length, inv_mul_cancel₀ (length_pos c).ne']

/-- A representative is normalised already. -/
theorem normalise_ofDomain (D : Diagram (Fin t) (Fin (m + 2))) (c : D.anomalyDomain) :
    normalise (ofDomain D c) = c.1 := by
  have hl : length (ofDomain D c) = 1 := by
    show lineParameter c.1.2.1 (Fin.last (m + 1)) - lineParameter c.1.2.1 0 = 1
    rw [lineParameter_last, lineParameter_zero, sub_zero]
  refine Prod.ext (polar_lineDirection c.2.1) (Prod.ext (funext fun i => ?_) (funext fun v => ?_))
  · simp only [normalise, hl]
    simp [ofDomain, lineParameter]
  · simp only [normalise, hl]
    simp [ofDomain, lineParameter]

/-- Configurations of one class have the same representative. -/
theorem normalise_congr {c d : Configuration t m} (h : IsMoved c d) :
    normalise d = normalise c := by
  obtain ⟨h, a, b, ha, hs, hx⟩ := h
  have hl : length d = a * length c := by
    rw [length, length, hs, hs]
    ring
  have := (length_pos c).ne'
  refine Prod.ext (congrArg polar h) (Prod.ext (funext fun i => ?_) (funext fun v => ?_))
  · simp only [normalise, hl, hs]
    field_simp
    ring
  · simp only [normalise, hl, hs, hx, h]
    rw [mul_inv_rev, mul_smul]
    congr 1
    rw [inv_smul_eq_iff₀ ha.ne']
    module

/-- The normalised configuration lies in the domain of the integral. -/
theorem normalise_mem (D : Diagram (Fin t) (Fin (m + 2))) {c : Configuration t m}
    (hc : c.1.1 ∉ halfMeridian) : normalise c ∈ D.anomalyDomain := by
  have h := inv_pos.2 (length_pos c)
  have hu := polar_mem c.2.1 hc
  refine ⟨hu.1, fun i j hij => ?_, fun v w hvw => c.2.2.2 ?_⟩
  · rw [lineParameter_normalise, lineParameter_normalise]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (c.2.2.1 hij) _) h
  · have hp (v) : linePosition (normalise c) v = (length c)⁻¹ •
        (Sum.elim c.1.2.2 (fun l => c.1.2.1 l • c.1.1) v - c.1.2.1 0 • c.1.1) := by
      rcases v with v | l
      · rfl
      · rw [linePosition, Sum.elim_inr, Sum.elim_inr, lineParameter_normalise,
          show lineDirection (normalise c).1 = c.1.1 from hu.2, mul_smul, sub_smul]
    rw [hp, hp] at hvw
    exact sub_left_injective (smul_right_injective _ h.ne' hvw)

/-- A homothety and a translation carry a configuration to its representative. -/
theorem isMoved_ofDomain (D : Diagram (Fin t) (Fin (m + 2))) {c : Configuration t m}
    (hc : c.1.1 ∉ halfMeridian) : IsMoved c (ofDomain D ⟨normalise c, normalise_mem D hc⟩) := by
  refine ⟨(polar_mem c.2.1 hc).2, (length c)⁻¹, -((length c)⁻¹ * c.1.2.1 0),
    inv_pos.2 (length_pos c), fun l => (lineParameter_normalise c l).trans (by ring), fun v => ?_⟩
  show (length c)⁻¹ • (c.1.2.2 v - c.1.2.1 0 • c.1.1) = _
  module

/-- The parameters of the legs are continuous. -/
theorem continuous_parameter (l : Fin (m + 2)) :
    Continuous fun c : Configuration t m => c.1.2.1 l := by
  exact (continuous_apply l).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

/-- The representative depends continuously on the configuration. -/
theorem continuous_normalise :
    Continuous fun c : {c : Configuration t m // c.1.1 ∉ halfMeridian} => normalise c.1 := by
  have hs (l : Fin (m + 2)) := (continuous_parameter (t := t) l).comp
    (continuous_subtype_val (p := fun c => c.1.1 ∉ halfMeridian))
  have hu : Continuous fun c : {c : Configuration t m // c.1.1 ∉ halfMeridian} => c.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hx (v : Fin t) : Continuous fun c : {c : Configuration t m // c.1.1 ∉ halfMeridian} =>
      c.1.1.2.2 v := (continuous_apply v).comp
    (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hl : Continuous fun c : {c : Configuration t m // c.1.1 ∉ halfMeridian} =>
      (length c.1)⁻¹ := ((hs _).sub (hs 0)).inv₀ fun c => (length_pos c.1).ne'
  exact (continuousOn_polar.comp_continuous hu fun c => c.2).prodMk
    ((continuous_pi fun i => hl.mul ((hs _).sub (hs 0))).prodMk
      (continuous_pi fun v => hl.smul ((hx v).sub ((hs 0).smul hu))))

/-- The configuration depends continuously on its coordinates. -/
theorem continuous_ofDomain (D : Diagram (Fin t) (Fin (m + 2))) : Continuous (ofDomain D) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
  · have : Continuous lineDirection := by
      unfold lineDirection
      fun_prop
    exact this.comp (continuous_fst.comp continuous_subtype_val)
  · refine continuous_pi fun l => Fin.cases continuous_const (fun l => ?_) l
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp only [Fin.succ_last, lineParameter_last]
      exact continuous_const
    · simp only [lineParameter, Fin.cons_succ, Fin.snoc_castSucc]
      exact (continuous_apply l).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  · exact continuous_snd.comp (continuous_snd.comp continuous_subtype_val)

/-- The half meridian is closed. -/
theorem isClosed_halfMeridian : IsClosed halfMeridian := by
  have h (i : Fin 3) : Continuous fun u : Space => u i := by fun_prop
  exact (isClosed_eq (h 1) continuous_const).inter (isClosed_le continuous_const (h 0))

/-- The projection of the bundle is continuous. -/
theorem continuous_direction : Continuous (Bundle.direction (t := t) (m := m)) :=
  (continuous_fst.comp continuous_subtype_val).quotient_lift _

/-- **The domain of the integral is the bundle off a half meridian.**  For every diagram the
representatives with first leg `0` and last leg `1`, over the chart of the sphere, are homeomorphic
to the part of the bundle over the directions off a half meridian, each going to its class. -/
theorem exists_homeomorph (D : Diagram (Fin t) (Fin (m + 2))) :
    ∃ e : D.anomalyDomain ≃ₜ {x : Bundle t m // x.direction ∉ halfMeridian},
      ∀ c, (e c).1 = .mk (ofDomain D c) := by
  have hmem (c : D.anomalyDomain) : lineDirection c.1.1 ∉ halfMeridian := by
    rintro ⟨h1, h0⟩
    obtain ⟨⟨hθ, hθ'⟩, hφ, hφ'⟩ := c.2.1
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
    have h1 : Real.sin c.1.1.2 = 0 := by simpa [lineDirection, hs.ne'] using h1
    have h0 : 0 ≤ Real.cos c.1.1.2 := by
      simpa [lineDirection, mul_nonneg_iff_of_pos_left hs] using h0
    have h2 : Real.sin (c.1.1.2 - Real.pi) = 0 := by rw [Real.sin_sub_pi, h1, neg_zero]
    have h3 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h2
    rw [sub_eq_zero.1 h3, Real.cos_pi] at h0
    linarith
  let F (c : D.anomalyDomain) : {x : Bundle t m // x.direction ∉ halfMeridian} :=
    ⟨.mk (ofDomain D c), hmem c⟩
  have hF : Continuous F := (continuous_quotient_mk'.comp (continuous_ofDomain D)).subtype_mk _
  let π (c : {c : Configuration t m // c.1.1 ∉ halfMeridian}) :
      {x : Bundle t m // x.direction ∉ halfMeridian} := ⟨.mk c.1, c.2⟩
  have hπ : IsQuotientMap π := isQuotientMap_quotient_mk'.restrictPreimage_isOpen
    (s := {x : Bundle t m | x.direction ∉ halfMeridian})
    (isClosed_halfMeridian.isOpen_compl.preimage continuous_direction)
  let G (c : {c : Configuration t m // c.1.1 ∉ halfMeridian}) : D.anomalyDomain :=
    ⟨normalise c.1, normalise_mem D c.2⟩
  have hG : Continuous G := continuous_normalise.subtype_mk _
  have hFG (c) : F (G c) = π c :=
    Subtype.ext (Quotient.sound (isMoved_equivalence.symm (isMoved_ofDomain D c.2)))
  have hinj : Function.Injective F := fun c c' h => Subtype.ext <| by
    rw [← normalise_ofDomain D c, ← normalise_ofDomain D c']
    exact normalise_congr (isMoved_equivalence.symm (Quotient.exact (Subtype.ext_iff.1 h)))
  let e := Equiv.ofBijective F ⟨hinj, fun x => by
    obtain ⟨c, rfl⟩ := hπ.surjective x
    exact ⟨G c, hFG c⟩⟩
  refine ⟨⟨e, hF, hπ.continuous_iff.2 (hG.congr fun c => ?_)⟩, fun c => rfl⟩
  exact (e.symm_apply_eq.2 (hFG c).symm).symm

end Checks.AnomalyBundle
