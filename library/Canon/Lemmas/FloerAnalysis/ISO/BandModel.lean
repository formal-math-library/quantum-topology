/-
The quadruple of the lower circles and three waves in bands.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.ISO.StepIsotopy
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# Waves in bands

In common bands round circles the graphs of `t ↦ a sin t + b cos t` for three small vectors
`(a, b)` in general position are three families of circles, each isotopic to the cores off the
avoided set, two of which meet transversally in two points in every band and no three of which
meet.  With the lower circles of a diagram they form a quadruple of families.

## Main results

* `FloerAnalysis.Isotopy.wave`, `FloerAnalysis.Isotopy.bandCurve`: the graphs.
* `FloerAnalysis.Isotopy.IsBandModel`: the hypotheses on three of them.
* `FloerAnalysis.Isotopy.bandQuadruple`: the multi-diagram.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The wave with the coefficients `v` of the sine and of the cosine. -/
def wave (v : ℝ × ℝ) (t : ℝ) : ℝ :=
  v.1 * Real.sin t + v.2 * Real.cos t

/-- A wave is smooth. -/
theorem contDiff_wave (v : ℝ × ℝ) : ContDiff ℝ ∞ (wave v) :=
  (contDiff_const.mul Real.contDiff_sin).add (contDiff_const.mul Real.contDiff_cos)

/-- A wave has period `2π`. -/
theorem periodic_wave (v : ℝ × ℝ) : Periodic (wave v) (2 * π) := fun t => by
  simp [wave]

/-- The derivative of a wave is the wave of the rotated vector. -/
theorem hasDerivAt_wave (v : ℝ × ℝ) (t : ℝ) : HasDerivAt (wave v) (wave (-v.2, v.1) t) t :=
  (((Real.hasDerivAt_sin t).const_mul v.1).add ((Real.hasDerivAt_cos t).const_mul v.2)).congr_deriv
    (by simp [wave]; ring)

/-- A wave is bounded by the sum of its coefficients. -/
theorem abs_wave_le (v : ℝ × ℝ) (t : ℝ) : |wave v t| ≤ |v.1| + |v.2| :=
  (abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t))
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)))

/-- Waves depend linearly on their coefficients. -/
theorem wave_sub (v v' : ℝ × ℝ) (t : ℝ) : wave (v - v') t = wave v t - wave v' t := by
  simp [wave]; ring

/-- A wave and its derivative do not vanish together unless the wave is zero. -/
theorem wave_rotate_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) {t : ℝ} (h : wave v t = 0) :
    wave (-v.2, v.1) t ≠ 0 := by
  intro h'
  simp only [wave] at h h'
  have h1 : v.1 = 0 := by
    linear_combination (Real.sin t) * h + (Real.cos t) * h' - v.1 * Real.sin_sq_add_cos_sq t
  have h2 : v.2 = 0 := by
    linear_combination (Real.cos t) * h - (Real.sin t) * h' - v.2 * Real.sin_sq_add_cos_sq t
  exact hv (Prod.ext h1 h2)

/-- Two waves with independent coefficients have no common zero. -/
theorem det_eq_zero_of_wave_eq_zero {v v' : ℝ × ℝ} {t : ℝ} (h : wave v t = 0)
    (h' : wave v' t = 0) : v.1 * v'.2 - v.2 * v'.1 = 0 := by
  simp only [wave] at h h'
  linear_combination (v'.2 * Real.sin t - v'.1 * Real.cos t) * h -
    (v.2 * Real.sin t - v.1 * Real.cos t) * h' -
    (v.1 * v'.2 - v.2 * v'.1) * Real.sin_sq_add_cos_sq t

/-- The zeros of a non-zero wave are an angle and its translates by multiples of `π`. -/
theorem exists_phase {v : ℝ × ℝ} (hv : v ≠ 0) :
    ∃ φ : ℝ, ∀ t, wave v t = 0 ↔ ∃ k : ℤ, t = φ + k * π := by
  set c : ℂ := ⟨v.1, -v.2⟩ with hc
  have hc0 : c ≠ 0 := fun h0 => hv (Prod.ext (congrArg Complex.re h0)
    (neg_eq_zero.1 (congrArg Complex.im h0)))
  refine ⟨c.arg, fun t => ?_⟩
  have h1 : v.1 = ‖c‖ * Real.cos c.arg := (Complex.norm_mul_cos_arg c).symm
  have h2 : v.2 = -(‖c‖ * Real.sin c.arg) := by
    rw [Complex.norm_mul_sin_arg c]
    simp [hc]
  have e : wave v t = ‖c‖ * Real.sin (t - c.arg) := by
    rw [wave, h1, h2, Real.sin_sub]
    ring
  rw [e, mul_eq_zero, or_iff_right (norm_ne_zero_iff.2 hc0), Real.sin_eq_zero_iff]
  exact exists_congr fun k => ⟨fun h => by linarith, fun h => by linarith⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*} {G : n → ℝ × ℝ → S}
  {K : Set S} {v v' : ℝ × ℝ}

/-- The graph of a wave in a band, as a periodic curve. -/
def waveGraph (G : n → ℝ × ℝ → S) (v : ℝ × ℝ) (i : n) (t : ℝ) : S :=
  G i (t, wave v t)

/-- The graph of a wave in a band, as a circle. -/
def bandCurve (G : n → ℝ × ℝ → S) (v : ℝ × ℝ) (i : n) : Circle → S :=
  Manifold.circleDescent (waveGraph G v i)

/-- The graphs of a small wave form a circle system. -/
theorem IsBandFamily.isCircleSystem_waveGraph [RiemannSurface S] (hG : IsBandFamily K G)
    (hv : |v.1| + |v.2| < 1) : IsCircleSystem K (waveGraph G v) :=
  hG.isCircleSystem le_rfl fun i => ⟨id, wave v, contDiff_id, fun θ => by simp, fun θ => rfl,
    contDiff_wave v, periodic_wave v, fun θ => (abs_wave_le v θ).trans_lt hv,
    fun θ => by
      rw [(hasDerivAt_wave v θ).deriv]
      refine (abs_wave_le _ θ).trans_lt ?_
      simp only [abs_neg]
      linarith,
    fun θ => rfl⟩

/-- The point set of the graph. -/
theorem IsBandFamily.range_bandCurve (hG : IsBandFamily K G) (v : ℝ × ℝ) (i : n) :
    range (bandCurve G v i) = range fun t => G i (t, wave v t) :=
  Manifold.range_circleDescent fun t => by
    simp only [waveGraph, periodic_wave v t, (hG.isBand i).periodic]

/-- The point set of the graph of the zero wave is the core. -/
theorem IsBandFamily.range_bandCurve_zero (hG : IsBandFamily K G) (i : n) :
    range (bandCurve G 0 i) = range fun t => G i (t, 0) := by
  simp [hG.range_bandCurve, wave]

/-- A point on the graphs of two small waves is, in one band, at an angle where they agree. -/
theorem IsBandFamily.exists_eq_of_mem (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) {i j : n} {s t : ℝ}
    (h : waveGraph G v i s = waveGraph G v' j t) :
    i = j ∧ (∃ k : ℤ, s = t + k * (2 * π)) ∧ wave (v - v') t = 0 := by
  have hs := (abs_wave_le v s).trans_lt hv
  have ht := (abs_wave_le v' t).trans_lt hv'
  obtain rfl := hG.eq_of_apply_eq i j (s, wave v s) (t, wave v' t) hs ht h
  obtain ⟨h2, k, hk⟩ := (hG.isBand i).injective (s, wave v s) (t, wave v' t) hs ht h
  simp only at h2 hk
  have hsk : s = t + k * (2 * π) := by linarith
  refine ⟨rfl, ⟨k, hsk⟩, ?_⟩
  rw [wave_sub]
  rw [hsk, (periodic_wave v).int_mul k t] at h2
  linarith

/-- The graphs of two different small waves are transverse. -/
theorem IsBandFamily.isTransverse_waveGraph (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') :
    IsTransverse (waveGraph G v) (waveGraph G v') := by
  intro i j s t h
  obtain ⟨rfl, ⟨k, rfl⟩, h0⟩ := hG.exists_eq_of_mem hv hv' h
  set θ := t + k * (2 * π)
  have hderiv : wave (-v'.2, v'.1) θ = wave (-v'.2, v'.1) t := (periodic_wave _).int_mul k t
  have h0' : wave (v - v') θ = 0 := ((periodic_wave _).int_mul k t).trans h0
  refine (hG.isBand i).signedArea_curveVelocity_ne_zero (q := fun u => (u, wave v u))
    (r := fun u => (u + k * (2 * π), wave v' u)) ((hasDerivAt_id θ).prodMk (hasDerivAt_wave v θ))
    (((hasDerivAt_id t).add_const _).prodMk (hasDerivAt_wave v' t)) EventuallyEq.rfl
    (Eventually.of_forall fun u => ((hG.isBand i).periodic_int k u (wave v' u)).symm) ?_
    ((abs_wave_le v θ).trans_lt hv) ?_
  · refine Prod.ext rfl ?_
    show wave v θ = wave v' t
    rw [← (periodic_wave v').int_mul k t]
    rw [wave_sub] at h0'
    linarith
  · have hne' := wave_rotate_ne_zero (sub_ne_zero.2 hne) h0'
    simp only [one_mul, mul_one, ne_eq]
    intro he
    apply hne'
    have : wave (-(v - v').2, (v - v').1) θ = wave (-v.2, v.1) θ - wave (-v'.2, v'.1) θ := by
      simp [wave]; ring
    rw [this, hderiv]
    linarith

/-- **The crossings of two waves.**  The graphs of two different small waves meet in two points
of every band, at opposite angles. -/
theorem IsBandFamily.exists_crossings (hG : IsBandFamily K G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') :
    ∃ φ : ℝ, ∀ x, x ∈ (⋃ i, range (bandCurve G v i)) ∩ (⋃ i, range (bandCurve G v' i)) ↔
      ∃ i, ∃ t ∈ ({φ, φ + π} : Set ℝ), x = G i (t, wave v t) := by
  obtain ⟨φ, hφ⟩ := exists_phase (sub_ne_zero.2 hne)
  refine ⟨φ, fun x => ⟨?_, ?_⟩⟩
  · simp only [hG.range_bandCurve, mem_inter_iff, mem_iUnion, mem_range]
    rintro ⟨⟨i, s, rfl⟩, j, t, ht⟩
    obtain ⟨rfl, ⟨m, rfl⟩, h0⟩ := hG.exists_eq_of_mem hv hv' ht.symm
    obtain ⟨k, hk⟩ := (hφ t).1 h0
    refine ⟨i, ?_⟩
    rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · refine ⟨φ, by simp, ?_⟩
      rw [show t + m * (2 * π) = φ + (l + m : ℤ) * (2 * π) by rw [hk]; push_cast; ring,
        (periodic_wave v).int_mul _ φ, (hG.isBand i).periodic_int]
    · refine ⟨φ + π, by simp, ?_⟩
      rw [show t + m * (2 * π) = φ + π + (l + m : ℤ) * (2 * π) by rw [hk]; push_cast; ring,
        (periodic_wave v).int_mul _ (φ + π), (hG.isBand i).periodic_int]
  · rintro ⟨i, t, ht, rfl⟩
    have h0 : wave (v - v') t = 0 := by
      refine (hφ t).2 ?_
      rcases ht with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    rw [wave_sub, sub_eq_zero] at h0
    simp only [hG.range_bandCurve, mem_inter_iff, mem_iUnion, mem_range]
    exact ⟨⟨i, t, rfl⟩, i, t, by rw [h0]⟩

variable [RiemannSurface S] {d : ℕ} {H : Fin d → ℝ × ℝ → S}

/-- **The graphs of two small waves are isotopic** off the avoided set, through waves. -/
theorem IsBandFamily.isSmoothCircleIsotopy_bandCurve (hG : IsBandFamily K H)
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) :
    IsSmoothCircleIsotopy K (bandCurve H v) (bandCurve H v') := by
  set V : ℝ → ℝ × ℝ := fun τ => (1 - τ) • v + τ • v'
  set c : Fin d → ℝ × ℝ → S := fun i p => H i (p.2, wave (V p.1) p.2)
  have hper : ∀ i τ, Periodic (fun θ => c i (τ, θ)) (2 * π) := fun i τ θ => by
    simp only [c, periodic_wave (V τ) θ, (hG.isBand i).periodic]
  have hV : ContDiff ℝ ∞ V :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  refine ⟨fun i p => Manifold.circleDescent (fun θ => c i (p.1, θ)) p.2,
    fun i => contMDiff_circleDescent_family ((hG.isBand i).contMDiff.comp
      (contDiff_snd.prodMk (((hV.fst.comp contDiff_fst).mul
        (Real.contDiff_sin.comp contDiff_snd)).add ((hV.snd.comp contDiff_fst).mul
        (Real.contDiff_cos.comp contDiff_snd)))).contMDiff) (hper i), ?_, ?_, fun τ hτ => ?_⟩
  · simp [c, V, comp_def, bandCurve]
    rfl
  · simp [c, V, comp_def, bandCurve]
    rfl
  · have hb : |(V τ).1| + |(V τ).2| < 1 := by
      have h1 : |(V τ).1| ≤ (1 - τ) * |v.1| + τ * |v'.1| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        simp [abs_mul, abs_of_nonneg hτ.1, abs_of_nonneg (sub_nonneg.2 hτ.2)]
      have h2 : |(V τ).2| ≤ (1 - τ) * |v.2| + τ * |v'.2| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        simp [abs_mul, abs_of_nonneg hτ.1, abs_of_nonneg (sub_nonneg.2 hτ.2)]
      set M := max (|v.1| + |v.2|) (|v'.1| + |v'.2|) with hM
      have hM1 : M < 1 := max_lt hv hv'
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left (|v.1| + |v.2|) (|v'.1| + |v'.2|))
          (sub_nonneg.2 hτ.2),
        mul_le_mul_of_nonneg_left (le_max_right (|v.1| + |v.2|) (|v'.1| + |v'.2|)) hτ.1]
    have hs := hG.isCircleSystem_waveGraph hb
    exact ⟨fun i => ⟨hs.isSmoothEmbedding_circleDescent i, by
        rw [Manifold.range_circleDescent (hper i τ)]
        exact disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hs.notMem i θ⟩,
      fun i j hij => by
        simp only [Manifold.range_circleDescent (hper _ τ)]
        exact hs.disjoint hij⟩

section Quadruple

variable {D : PointedDiagram} {z Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {v : Fin 3 → ℝ × ℝ}

/-- Three waves `v` in the bands `G` round circles whose witness with the lower circles is `Q`:
the coefficients are small and in general position, and each graph crosses the lower circles,
off the other two. -/
structure IsBandModel (D : PointedDiagram) (z Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (v : Fin 3 → ℝ × ℝ) : Prop where
  /-- The bands avoid the marked points and the witness. -/
  bands : IsBandFamily (range D.w ∪ z ∪ Q) G
  /-- The witness is finite. -/
  finite : Q.Finite
  /-- The waves stay in the strip. -/
  small : ∀ l, |(v l).1| + |(v l).2| < 1
  /-- The three coefficient vectors are not on a line. -/
  independent : (v 1 - v 0).1 * (v 2 - v 0).2 - (v 1 - v 0).2 * (v 2 - v 0).1 ≠ 0
  /-- Each graph crosses the lower circles. -/
  crosses : ∀ l, CurveFamily.Crosses D.lower (bandCurve G (v l))
  /-- No lower circle passes through a common point of two graphs. -/
  no_triple : ∀ l l', l ≠ l' →
    circleSet D.lower ∩ circleSet (bandCurve G (v l)) ∩ circleSet (bandCurve G (v l')) = ∅
  /-- The cores can be circles of a diagram. -/
  core : IsDiagramFamily D (bandCurve G 0)
  /-- The witness works for the lower circles and the cores. -/
  witness : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0)

namespace IsBandModel

variable (h : IsBandModel D z Q G v)
include h

/-- Three distinct waves are in general position in any order. -/
theorem det_ne_zero {l l' l'' : Fin 3} (h1 : l ≠ l') (h2 : l' ≠ l'') (h3 : l ≠ l'') :
    (v l - v l'').1 * (v l' - v l'').2 - (v l - v l'').2 * (v l' - v l'').1 ≠ 0 := by
  have hi := h.independent
  simp only [Prod.fst_sub, Prod.snd_sub, ne_eq] at hi ⊢
  intro h0
  apply hi
  fin_cases l <;> fin_cases l' <;> fin_cases l'' <;> simp at h1 h2 h3 h0 <;>
    linarith

/-- Two of the waves differ. -/
theorem wave_ne {l l' : Fin 3} (hl : l ≠ l') : v l ≠ v l' := fun e => by
  obtain ⟨l'', h2, h3⟩ : ∃ l'', l' ≠ l'' ∧ l ≠ l'' := by
    fin_cases l <;> fin_cases l' <;> simp at hl <;> decide
  exact h.det_ne_zero hl h2 h3 (by rw [e]; ring)

/-- The graphs are isotopic to the cores off the marked points and the witness. -/
theorem isotopy (l : Fin 3) : IsSmoothCircleIsotopy (range D.w ∪ z ∪ Q) (bandCurve G 0)
    (bandCurve G (v l)) :=
  h.bands.isSmoothCircleIsotopy_bandCurve (by simp) (h.small l)

/-- Each family of graphs can be the circles of a diagram. -/
theorem isDiagramFamily (l : Fin 3) : IsDiagramFamily D (bandCurve G (v l)) := by
  have hs := h.bands.isCircleSystem_waveGraph (h.small l)
  refine h.core.move (finite_range D.w).isClosed subset_rfl (isSmoothCircleIsotopy_mono
    (h.isotopy l) (subset_union_left.trans subset_union_left))
    hs.isSmoothEmbedding_circleDescent fun i j hij => ?_
  simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
  exact hs.disjoint hij

/-- The witness works for the lower circles and each family of graphs. -/
theorem isCircleWitness (l : Fin 3) :
    IsCircleWitness (range D.w) Q D.lower (bandCurve G (v l)) :=
  h.witness.move ((finite_range D.w).union h.finite).isClosed subset_rfl
    (isSmoothCircleIsotopy_mono (h.isotopy l)
      (union_subset (subset_union_left.trans subset_union_left) subset_union_right))

/-- Two families of graphs cross. -/
theorem crosses_graphs {l l' : Fin 3} (hl : l ≠ l') :
    CurveFamily.Crosses (bandCurve G (v l)) (bandCurve G (v l')) := fun i j s t hst =>
  (h.bands.isTransverse_waveGraph (h.small l) (h.small l') (h.wave_ne hl)).velocity_circleDescent
    (h.bands.isCircleSystem_waveGraph (h.small l)) (h.bands.isCircleSystem_waveGraph (h.small l'))
    i j s t hst

/-- No point is on three of the graphs. -/
theorem no_triple_graphs {l l' l'' : Fin 3} (h1 : l ≠ l') (h2 : l' ≠ l'') (h3 : l ≠ l'') :
    circleSet (bandCurve G (v l)) ∩ circleSet (bandCurve G (v l')) ∩
      circleSet (bandCurve G (v l'')) = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hx'⟩, hx''⟩ => h.det_ne_zero h1 h2 h3 ?_
  simp only [circleSet, mem_iUnion, h.bands.range_bandCurve, mem_range] at hx hx' hx''
  obtain ⟨i, s, rfl⟩ := hx
  obtain ⟨j, t, ht⟩ := hx'
  obtain ⟨k, u, hu⟩ := hx''
  obtain ⟨-, -, e1⟩ := h.bands.exists_eq_of_mem (h.small l'') (h.small l) hu
  obtain ⟨-, ⟨m, rfl⟩, e2⟩ := h.bands.exists_eq_of_mem (h.small l'') (h.small l') (hu.trans ht.symm)
  obtain ⟨-, ⟨m', hm'⟩, -⟩ := h.bands.exists_eq_of_mem (h.small l') (h.small l) ht
  rw [hm', (periodic_wave _).int_mul m'] at e2
  refine det_eq_zero_of_wave_eq_zero (t := s) ?_ ?_
  · rw [wave_sub] at e1 ⊢
    linarith
  · rw [wave_sub] at e2 ⊢
    linarith

end IsBandModel

/-- **The quadruple of a band model**: the lower circles and the three families of graphs. -/
abbrev bandQuadruple (h : IsBandModel D z Q G v) : MultiDiagram 4 where
  two_le := by norm_num
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve := Fin.cases D.lower fun l => bandCurve G (v l)
  w := D.w
  curve_isSmoothEmbedding i m := by
    cases i using Fin.cases with
    | zero => exact D.lower_isSmoothEmbedding m
    | succ l => exact (h.isDiagramFamily l).isSmoothEmbedding m
  curve_disjoint i := by
    cases i using Fin.cases with
    | zero => exact D.lower_disjoint
    | succ l => exact (h.isDiagramFamily l).disjoint
  transverse i j hij := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ l' => exact h.crosses l'
    | succ l =>
      cases j using Fin.cases with
      | zero => exact crosses_swap (h.crosses l)
      | succ l' => exact h.crosses_graphs (fun e => hij (congrArg Fin.succ e))
  no_triple_point i j l hij hjl hil m m' m'' := by
    refine eq_empty_of_forall_notMem fun x ⟨⟨hx, hx'⟩, hx''⟩ => ?_
    have hm : ∀ {c : Fin D.d → Circle → D.Surface} {r : Fin D.d}, x ∈ range (c r) →
        x ∈ circleSet c := fun hr => mem_iUnion.2 ⟨_, hr⟩
    replace hx := hm hx
    replace hx' := hm hx'
    replace hx'' := hm hx''
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact hij rfl
      | succ a =>
        cases l using Fin.cases with
        | zero => exact hil rfl
        | succ b =>
          exact eq_empty_iff_forall_notMem.1
            (h.no_triple a b fun e => hjl (congrArg Fin.succ e)) x ⟨⟨hx, hx'⟩, hx''⟩
    | succ a =>
      cases j using Fin.cases with
      | zero =>
        cases l using Fin.cases with
        | zero => exact hjl rfl
        | succ b =>
          exact eq_empty_iff_forall_notMem.1
            (h.no_triple a b fun e => hil (congrArg Fin.succ e)) x ⟨⟨hx', hx⟩, hx''⟩
      | succ b =>
        cases l using Fin.cases with
        | zero =>
          exact eq_empty_iff_forall_notMem.1
            (h.no_triple a b fun e => hij (congrArg Fin.succ e)) x ⟨⟨hx'', hx⟩, hx'⟩
        | succ c =>
          exact eq_empty_iff_forall_notMem.1
            (h.no_triple_graphs (fun e => hij (congrArg Fin.succ e))
              (fun e => hjl (congrArg Fin.succ e)) fun e => hil (congrArg Fin.succ e)) x
            ⟨⟨hx, hx'⟩, hx''⟩
  w_injective := D.w_injective
  w_notMem m i := by
    cases i using Fin.cases with
    | zero => exact fun hm => D.w_notMem m (Or.inl hm)
    | succ l => exact (h.isDiagramFamily l).w_notMem m
  component i := by
    cases i using Fin.cases with
    | zero => exact D.lower_component
    | succ l => exact (h.isDiagramFamily l).component

end Quadruple

end FloerAnalysis.Isotopy
