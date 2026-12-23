import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.ForwardCycle
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.Slice

/-!
# The framing orients the curve of a framed 1-bordism

The curve at height zero of a framed 1-bordism has a tangent vector field without zeros, read off
the framing as its combination with no height.  Over the sheet of the positive point it points
forward in time and over that of the negative point backward, so a bordism from the positive to
the negative point would have an oriented curve whose two ends both run into a compact set.  So
there is none: the orientation of a framed point is an invariant of the 1-morphisms.

## Main results

* `CobordismLow.FramedBordism.isEmpty_positive_negative`: no such bordism.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A function with a positive derivative takes smaller values shortly before. -/
theorem eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x)
    (hf : 0 < f') : ∀ᶠ y in 𝓝[<] x, f y < f x := by
  filter_upwards [((hasDerivAt_iff_tendsto_slope.1 h).mono_left
    (nhdsWithin_mono x fun _ (hy : _ < x) ↦ ne_of_lt hy)).eventually_const_lt hf,
    self_mem_nhdsWithin] with y hy (hyx : y < x)
  rw [slope_def_field, div_pos_iff] at hy
  rcases hy with ⟨-, h2⟩ | ⟨h1, -⟩ <;> linarith

/-- Below a level at which the derivative is positive a function cannot fall. -/
theorem le_of_forall_hasDerivAt_pos {h : ℝ → ℝ} {a s s' : ℝ} (hss : s ≤ s')
    (hd : ∀ u ∈ Icc s s', ∃ h', HasDerivAt h h' u ∧ (h u < a → 0 < h')) (hs : a ≤ h s) :
    a ≤ h s' := by
  have hc : ContinuousOn h (Icc s s') := fun u hu ↦
    (hd u hu).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hss) hc
  by_contra hlt
  have hma : h m < a := lt_of_le_of_lt (isMinOn_iff.1 hmin _ ⟨hss, le_rfl⟩) (not_le.1 hlt)
  have hsm : s < m := lt_of_le_of_ne hm.1 fun e ↦ absurd hs (not_le.2 (e ▸ hma))
  obtain ⟨h', hh', hpos⟩ := hd m hm
  obtain ⟨y, hy, hys⟩ := ((eventually_lt_of_hasDerivAt_pos hh' (hpos hma)).and
    (Ioo_mem_nhdsLT hsm)).exists
  exact absurd (isMinOn_iff.1 hmin y ⟨hys.1.le, hys.2.le.trans hm.2⟩) (not_le.2 hy)

/-- A continuous function without zeros on an open interval keeps the sign it has at a point. -/
theorem mul_pos_of_forall_ne_zero {f : ℝ → ℝ} {a b x y : ℝ} (hf : ContinuousOn f (Ioo a b))
    (hne : ∀ r ∈ Ioo a b, f r ≠ 0) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : 0 < f x * f y := by
  by_contra hle
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Ioo a b, f z = 0 := by
    rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact isPreconnected_Ioo.intermediate_value hy hx hf ⟨h2, h1⟩
    · exact isPreconnected_Ioo.intermediate_value hx hy hf ⟨h1, h2⟩
  exact hne z hz hz0

namespace FramedBordism

variable {X Y : FramedPoints} (M : FramedBordism X Y)

/-- The curve at height zero of a bordism, in times and positions. -/
def levelSet : Set (ℝ × Ambient) := {p | ((0, p) : SurfaceSpace) ∈ M.toSurface.carrier}

/-- The combination of the two framing vectors without height, in times and positions. -/
def senseField (p : ℝ × Ambient) : ℝ × Ambient :=
  (M.toSurface.frame (0, p) 0).1 • (M.toSurface.frame (0, p) 1).2 -
    (M.toSurface.frame (0, p) 1).1 • (M.toSurface.frame (0, p) 0).2

variable {M}

/-- The curve is a submanifold. -/
theorem isSubmanifold_levelSet : IsSubmanifold 1 M.levelSet :=
  isSubmanifold_one_slice M.toSurface.isSubmanifold fun s p hp ↦
    (M.isHeightInvariant.mem_iff s (0, p)).1 hp

/-- The field is continuous along the curve. -/
theorem continuousOn_senseField : ContinuousOn M.senseField M.levelSet := by
  have h : ∀ i, ContinuousOn (fun p ↦ M.toSurface.frame ((0 : ℝ), p) i) M.levelSet := fun i ↦
    (continuous_apply i).comp_continuousOn (M.toSurface.continuousOn_frame.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hp ↦ hp)
  exact ((h 0).fst.smul (h 1).snd).sub ((h 1).fst.smul (h 0).snd)

/-- The field is tangent to the curve. -/
theorem senseField_mem_span {p : ℝ × Ambient} (hp : p ∈ M.levelSet) :
    M.senseField p ∈ Submodule.span ℝ (tangentConeAt ℝ M.levelSet p) := by
  set f := M.toSurface.frame ((0 : ℝ), p)
  have hf := (M.toSurface.isTangentFrame _ hp).2.2
  have hv : (f 0).1 • f 1 - (f 1).1 • f 0 ∈
      Submodule.span ℝ (tangentConeAt ℝ M.toSurface.carrier ((0 : ℝ), p)) :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (hf 1)) (Submodule.smul_mem _ _ (hf 0))
  have h := mapsTo_span_tangentConeAt (t := M.levelSet)
    (hasFDerivWithinAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), p)) (s := M.toSurface.carrier))
    (fun q hq ↦ (M.isHeightInvariant.mem_iff 0 q).1 hq) hv
  simpa [f, senseField] using h

/-- The field has no zero on the curve. -/
theorem senseField_ne_zero {p : ℝ × Ambient} (hp : p ∈ M.levelSet) : M.senseField p ≠ 0 := by
  intro h0
  set f := M.toSurface.frame ((0 : ℝ), p)
  have hcone : ((1, 0) : SurfaceSpace) ∈
      tangentConeAt ℝ M.toSurface.carrier ((0 : ℝ), p) := by
    have := mem_tangentConeAt_of_segment_subset (x := ((0 : ℝ), p))
      (y := ((0 : ℝ), p) + ((1, 0) : SurfaceSpace)) (s := M.toSurface.carrier) (by
        rw [segment_eq_image']
        rintro _ ⟨r, -, rfl⟩
        simpa using (M.isHeightInvariant.mem_iff r ((0 : ℝ), p)).1 hp)
    simpa using this
  obtain ⟨a, ha⟩ := (M.toSurface.isTangentFrame _ hp).exists_sum_smul_eq M.toSurface.isSubmanifold
    (Submodule.subset_span hcone)
  have hz : (-(f 1).1) • f 0 + (f 0).1 • f 1 = 0 := by
    refine Prod.ext (by simp; ring) ?_
    simpa [f, senseField, neg_add_eq_sub] using h0
  have hli := (M.toSurface.isTangentFrame _ hp).2.1
  have hpair : LinearIndependent ℝ ![f 0, f 1] := by
    rwa [show ![f 0, f 1] = f from funext fun i ↦ by fin_cases i <;> rfl]
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hpair _ _ hz
  have := congrArg Prod.fst ha
  simp [Fin.sum_univ_two, f, neg_eq_zero.1 h1, h2] at this

/-- Near each of its points the curve is a line of a chart along which the field keeps its
sense. -/
theorem exists_lineChart {p : ℝ × Ambient} (hp : p ∈ M.levelSet) :
    ∃ (c : SubmanifoldChart 1 M.levelSet) (x₀ : Fin 1 → ℝ) (ε : ℝ) (lam : ℝ → ℝ),
      0 < ε ∧ p ∈ c.source ∧ x₀ = c.coord p ∧
        ∀ r ∈ Ioo (-ε) ε, x₀ + r • 1 ∈ c.domain ∧
          M.senseField (c.param (x₀ + r • 1)) = lam r • fderiv ℝ c.param (x₀ + r • 1) 1 ∧
            0 < lam r * lam 0 := by
  obtain ⟨c, hc⟩ := isSubmanifold_levelSet p hp
  set x₀ := c.coord p
  have hx₀ : x₀ ∈ c.domain := c.coord_mem _ hc
  set line : ℝ → Fin 1 → ℝ := fun r ↦ x₀ + r • (1 : Fin 1 → ℝ)
  have hline : Continuous line := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hline.continuousAt.preimage_mem_nhds
    (c.isOpen_domain.mem_nhds (show line 0 ∈ c.domain by simpa [line] using hx₀)))
  have hdom : ∀ r ∈ Ioo (-ε) ε, line r ∈ c.domain := fun r hr ↦
    hball (by simpa [Real.dist_eq, abs_lt] using hr)
  have hP : ∀ r ∈ Ioo (-ε) ε, c.param (line r) ∈ M.levelSet ∩ c.source :=
    fun r hr ↦ c.param_mem _ (hdom r hr)
  set lam : ℝ → ℝ := fun r ↦
    fderiv ℝ c.coord (c.param (line r)) (M.senseField (c.param (line r))) 0
  have hlam : ContinuousOn lam (Ioo (-ε) ε) := by
    have h1 : ContinuousOn (fun r ↦ c.param (line r)) (Ioo (-ε) ε) :=
      c.contDiffOn_param.continuousOn.comp hline.continuousOn hdom
    refine (continuous_apply 0).comp_continuousOn (ContinuousOn.clm_apply ?_ ?_)
    · exact (c.contDiffOn_coord.continuousOn_fderiv_of_isOpen c.isOpen_source (by simp)).comp h1
        fun r hr ↦ (hP r hr).2
    · exact continuousOn_senseField.comp h1 fun r hr ↦ (hP r hr).1
  have hsplit : ∀ r ∈ Ioo (-ε) ε, M.senseField (c.param (line r)) =
      lam r • fderiv ℝ c.param (line r) 1 := by
    intro r hr
    have h := c.fderiv_param_coord (hP r hr) (senseField_mem_span (hP r hr).1)
    rw [c.coord_param _ (hdom r hr)] at h
    rw [← map_smul]
    refine h.symm.trans (congrArg _ (funext fun i ↦ ?_))
    rw [Fin.eq_zero i]
    simp [lam]
  have hne : ∀ r ∈ Ioo (-ε) ε, lam r ≠ 0 := fun r hr h ↦
    senseField_ne_zero (hP r hr).1 (by rw [hsplit r hr, h, zero_smul])
  have h0ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  exact ⟨c, x₀, ε, lam, hε, hc, rfl, fun r hr ↦
    ⟨hdom r hr, hsplit r hr, mul_pos_of_forall_ne_zero hlam hne hr h0ε⟩⟩

variable (M) in
/-- At each point of the curve an arc runs along the field: a parametrisation on an interval, a
retraction, an open set in which the curve is that arc. -/
theorem exists_arc (p : M.levelSet) : ∃ (φ : ℝ → M.levelSet) (g : ℝ × Ambient → ℝ)
    (O : Set (ℝ × Ambient)), φ 0 = p ∧ IsOpen O ∧ DifferentiableOn ℝ g O ∧
      (∀ u ∈ Ioo (-3 : ℝ) 3, (φ u : ℝ × Ambient) ∈ O ∧ g (φ u) = u ∧
        ∃ l : ℝ, 0 < l ∧ HasDerivAt (fun v ↦ (φ v : ℝ × Ambient)) (l • M.senseField (φ u)) u) ∧
      ∀ q : M.levelSet, (q : ℝ × Ambient) ∈ O → g q ∈ Ioo (-3 : ℝ) 3 ∧ φ (g q) = q := by
  classical
  obtain ⟨c, x₀, ε, lam, hε, hc, hx, hchart⟩ := exists_lineChart p.2
  set line : ℝ → Fin 1 → ℝ := fun r ↦ x₀ + r • (1 : Fin 1 → ℝ)
  have hdom : ∀ r ∈ Ioo (-ε) ε, line r ∈ c.domain := fun r hr ↦ (hchart r hr).1
  have hP : ∀ r ∈ Ioo (-ε) ε, c.param (line r) ∈ M.levelSet ∩ c.source :=
    fun r hr ↦ c.param_mem _ (hdom r hr)
  have h0ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hne : ∀ r ∈ Ioo (-ε) ε, lam r ≠ 0 := fun r hr h ↦ by
    simpa [h] using (hchart r hr).2.2
  -- the speed has the sign of the field
  obtain ⟨κ, hκ0, hκ, hκl⟩ : ∃ κ : ℝ, κ ≠ 0 ∧ |κ| * 3 = ε ∧ 0 < κ * lam 0 := by
    rcases lt_or_gt_of_ne (hne 0 h0ε) with h | h
    · exact ⟨-(ε / 3), by linarith, by rw [abs_neg, abs_of_pos (by positivity)]; ring,
        mul_pos_of_neg_of_neg (by linarith) h⟩
    · exact ⟨ε / 3, by positivity, by rw [abs_of_pos (by positivity)]; ring,
        mul_pos (by positivity) h⟩
  have hu : ∀ u, u ∈ Ioo (-3 : ℝ) 3 ↔ κ * u ∈ Ioo (-ε) ε := by
    intro u
    have hp : 0 < |κ| := abs_pos.2 hκ0
    rw [mem_Ioo, mem_Ioo, ← abs_lt, ← abs_lt, abs_mul, ← hκ, mul_lt_mul_iff_right₀ hp]
  set φ : ℝ → M.levelSet := fun u ↦
    if h : u ∈ Ioo (-3 : ℝ) 3 then ⟨_, (hP _ ((hu u).1 h)).1⟩ else p
  have hφ : ∀ u ∈ Ioo (-3 : ℝ) 3, (φ u : ℝ × Ambient) = c.param (line (κ * u)) :=
    fun u h ↦ by simp only [φ, dif_pos h]
  set g : ℝ × Ambient → ℝ := fun q ↦ (c.coord q 0 - x₀ 0) / κ
  have hgd : DifferentiableOn ℝ g c.source := by
    have h1 : DifferentiableOn ℝ c.coord c.source := c.contDiffOn_coord.differentiableOn (by simp)
    simpa [g, div_eq_mul_inv] using
      ((differentiableOn_pi.1 h1 0).sub_const (x₀ 0)).mul_const κ⁻¹
  set O := c.source ∩ g ⁻¹' Ioo (-3 : ℝ) 3
  have hO : IsOpen O := hgd.continuousOn.isOpen_inter_preimage c.isOpen_source isOpen_Ioo
  have hgφ : ∀ u ∈ Ioo (-3 : ℝ) 3, g (φ u) = u := fun u h ↦ by
    simp only [g, hφ u h, c.coord_param _ (hdom _ ((hu u).1 h)), line, Pi.add_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    field_simp
    ring
  refine ⟨φ, g, O, Subtype.ext ?_, hO, hgd.mono inter_subset_left, fun u h ↦ ⟨?_, hgφ u h, ?_⟩,
    fun q hq ↦ ⟨hq.2, Subtype.ext ?_⟩⟩
  · rw [hφ 0 (by norm_num), mul_zero]
    simpa [line, hx] using c.param_coord _ ⟨p.2, hc⟩
  · exact ⟨by rw [hφ u h]; exact (hP _ ((hu u).1 h)).2,
      show g (φ u) ∈ Ioo (-3 : ℝ) 3 by rwa [hgφ u h]⟩
  · have hr := (hu u).1 h
    refine ⟨κ / lam (κ * u), ?_, ?_⟩
    · rw [show κ / lam (κ * u) = κ * lam 0 / (lam (κ * u) * lam 0) by
        rw [mul_div_mul_right _ _ (hne 0 h0ε)]]
      exact div_pos hκl (hchart _ hr).2.2
    · have hl : HasDerivAt (fun v ↦ line (κ * v)) (κ • (1 : Fin 1 → ℝ)) u := by
        simpa [line] using
          (((hasDerivAt_id u).const_mul κ).smul_const (1 : Fin 1 → ℝ)).const_add x₀
      have hd : HasDerivAt (fun v ↦ c.param (line (κ * v)))
          (fderiv ℝ c.param (line (κ * u)) (κ • 1)) u :=
        HasFDerivAt.comp_hasDerivAt (f := fun v ↦ line (κ * v)) u
          (c.differentiableAt_param (hdom _ hr)).hasFDerivAt hl
      rw [hφ u h, (hchart _ hr).2.1, smul_smul, div_mul_cancel₀ _ (hne _ hr), ← map_smul]
      exact hd.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds h) hφ)
  · rw [hφ _ hq.2]
    refine Eq.trans (congrArg c.param (funext fun i ↦ ?_)) (c.param_coord _ ⟨q.2, hq.1⟩)
    rw [Fin.eq_zero i]
    simp only [line, g, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    field_simp
    ring

/-- Where both ends of the curve are the straight sheets of one point, its part within one of
the times of the bordism is compact. -/
theorem isCompact_timeBand {δ : ℝ} (hδ : 0 < δ)
    (hbef : ∀ p : ℝ × Ambient, p.1 < δ → (p ∈ M.levelSet ↔ p.2 = 0))
    (haft : ∀ p : ℝ × Ambient, M.length - δ < p.1 → (p ∈ M.levelSet ↔ p.2 = 0)) :
    IsCompact {q : M.levelSet | (q : ℝ × Ambient).1 ∈ Icc (-1) (M.length + 1)} := by
  set L := M.length
  have hL : 0 ≤ L := M.length_nonneg
  refine Subtype.isCompact_iff.2 ?_
  have h1 := M.isCompact_slab.image continuous_snd
  convert (h1.union ((isCompact_Icc (a := (-1 : ℝ)) (b := 0)).prod
    (isCompact_singleton (x := (0 : Ambient))))).union ((isCompact_Icc (a := L) (b := L + 1)).prod
      (isCompact_singleton (x := (0 : Ambient)))) using 1
  refine Set.ext fun w ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨v, hv⟩, hvK, rfl⟩
    obtain ⟨h1, h2⟩ : -1 ≤ v.1 ∧ v.1 ≤ L + 1 := hvK
    rcases le_or_gt v.1 0 with ht | ht
    · exact Or.inl (Or.inr ⟨⟨h1, ht⟩, (hbef v (ht.trans_lt hδ)).1 hv⟩)
    · rcases le_or_gt L v.1 with ht' | ht'
      · exact Or.inr ⟨⟨ht', h2⟩, (haft v (by linarith)).1 hv⟩
      · exact Or.inl (Or.inl ⟨((0 : ℝ), v), ⟨hv, rfl, ht.le, ht'.le⟩, rfl⟩)
  · rintro ((⟨z, ⟨hz, hs, ht⟩, hzw⟩ | ⟨ht, hx⟩) | ⟨ht, hx⟩)
    · obtain ⟨ht0, htL⟩ : 0 ≤ z.2.1 ∧ z.2.1 ≤ L := ht
      subst hzw
      exact ⟨⟨z.2, (M.isHeightInvariant.mem_iff 0 _).1 hz⟩,
        show -1 ≤ z.2.1 ∧ z.2.1 ≤ L + 1 from ⟨by linarith, by linarith⟩, rfl⟩
    · exact ⟨⟨w, (hbef _ (lt_of_le_of_lt ht.2 hδ)).2 hx⟩,
        show -1 ≤ w.1 ∧ w.1 ≤ L + 1 from ⟨ht.1, by linarith [ht.2]⟩, rfl⟩
    · exact ⟨⟨w, (haft _ (by linarith [ht.1])).2 hx⟩,
        show -1 ≤ w.1 ∧ w.1 ≤ L + 1 from ⟨by linarith [ht.1], ht.2⟩, rfl⟩

/-- Two arcs along the field which meet run in the same sense: just before the meeting point the
second lies in the first, before that point. -/
theorem exists_forward_overlap {φ ψ : ℝ → M.levelSet} {g : ℝ × Ambient → ℝ}
    {O : Set (ℝ × Ambient)} (hO : IsOpen O) (hg : DifferentiableOn ℝ g O)
    (hφ : ∀ u ∈ Ioo (-3 : ℝ) 3, (φ u : ℝ × Ambient) ∈ O ∧ g (φ u) = u ∧
      ∃ l : ℝ, 0 < l ∧ HasDerivAt (fun v ↦ (φ v : ℝ × Ambient)) (l • M.senseField (φ u)) u)
    (hinv : ∀ q : M.levelSet, (q : ℝ × Ambient) ∈ O → g q ∈ Ioo (-3 : ℝ) 3 ∧ φ (g q) = q)
    {x y : ℝ} (hx : x ∈ Ioo (-3 : ℝ) 3)
    (hψ' : ∃ l : ℝ, 0 < l ∧
      HasDerivAt (fun v ↦ (ψ v : ℝ × Ambient)) (l • M.senseField (ψ y)) y)
    (hxy : φ x = ψ y) {x' : ℝ} (hx' : x' < x) :
    ∃ y' < y, ψ '' Ioo y' y ⊆ φ '' Ioo x' x := by
  obtain ⟨hxO, hgx, l, hl, hdp⟩ := hφ x hx
  obtain ⟨l', hl', hdq⟩ := hψ'
  have hG : HasFDerivAt g (fderiv ℝ g (φ x)) (φ x : ℝ × Ambient) :=
    (hg.differentiableAt (hO.mem_nhds hxO)).hasFDerivAt
  have h1 : l * fderiv ℝ g (φ x) (M.senseField (φ x)) = 1 := by
    have hcomp := (hG.comp_hasDerivAt x hdp).congr_of_eventuallyEq
      (f₁ := fun u ↦ u) (eventually_of_mem (isOpen_Ioo.mem_nhds hx)
        fun u hu ↦ ((hφ u hu).2.1).symm)
    simpa using hcomp.unique (hasDerivAt_id x)
  rw [← hxy] at hdq
  have hψ := hG.comp_hasDerivAt_of_eq y hdq (by rw [hxy])
  have hpos : 0 < fderiv ℝ g (φ x) (l' • M.senseField (φ x)) := by
    have := pos_of_mul_pos_right (lt_of_lt_of_eq one_pos h1.symm) hl.le
    simpa using mul_pos hl' this
  have hval : g (ψ y) = x := by rw [← hxy, hgx]
  have hO' : ∀ᶠ u in 𝓝[<] y, (ψ u : ℝ × Ambient) ∈ O ∧ x' < g (ψ u) := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hdq.continuousAt.preimage_mem_nhds (hO.mem_nhds (hxy ▸ hxO)),
      hψ.continuousAt.eventually_const_lt (show x' < g (ψ y) by rwa [hval])] with u h1 h2
      using ⟨h1, h2⟩
  have hlt := eventually_lt_of_hasDerivAt_pos hψ hpos
  simp only [Function.comp_apply, hval] at hlt
  obtain ⟨y', hy', hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hO'.and hlt)
  refine ⟨y', hy', ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨⟨h2, h3⟩, h4⟩ := hsub hu
  exact ⟨g (ψ u), ⟨h3, h4⟩, (hinv _ h2).2⟩

/-- Near the two ends of a bordism from the positive to the negative point the curve is the line of
height zero, and the field runs forward in time at the first end and backward at the second. -/
theorem exists_senseField_ends
    (M : FramedBordism FramedPoints.positive FramedPoints.negative) :
    ∃ δ > 0, (∀ p : ℝ × Ambient, p.1 < δ →
        (p ∈ M.levelSet ↔ p.2 = 0) ∧ (p ∈ M.levelSet → M.senseField p = (1, 0))) ∧
      ∀ p : ℝ × Ambient, M.length - δ < p.1 →
        (p ∈ M.levelSet ↔ p.2 = 0) ∧ (p ∈ M.levelSet → M.senseField p = (-1, 0)) := by
  obtain ⟨δ, hδ, hleft, hright⟩ := M.exists_collar
  refine ⟨δ, hδ, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨hiff, hfr⟩ := hleft ((0 : ℝ), p) hp
    have hm : p ∈ M.levelSet ↔ p.2 = 0 := hiff.trans (by
      simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton])
    refine ⟨hm, fun h ↦ ?_⟩
    simp only [senseField, hfr]
    simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton, hm.1 h]
  · obtain ⟨hiff, hfr⟩ := hright ((0 : ℝ), p) hp
    have hm : p ∈ M.levelSet ↔ p.2 = 0 := hiff.trans (by
      simp [FramedPoints.sheet, FramedPoints.negative, FramedPoints.singleton])
    refine ⟨hm, fun h ↦ ?_⟩
    simp only [senseField, hfr]
    simp [FramedPoints.sheet, FramedPoints.negative, FramedPoints.singleton, hm.1 h]

/-- There is no framed 1-bordism from the positive point to the negative one. -/
theorem isEmpty_positive_negative :
    IsEmpty (FramedBordism FramedPoints.positive FramedPoints.negative) := by
  refine ⟨fun M ↦ ?_⟩
  obtain ⟨δ, hδ, hbef, haft⟩ := M.exists_senseField_ends
  set L := M.length
  have hL : 0 ≤ L := M.length_nonneg
  choose φ g O h0 hO hg hφ hinv using M.exists_arc
  have hder : ∀ p, ∀ u ∈ Ioo (-3 : ℝ) 3,
      ∃ l : ℝ, 0 < l ∧ HasDerivAt (fun v ↦ (φ p v : ℝ × Ambient)) (l • M.senseField (φ p u)) u :=
    fun p u hu ↦ (hφ p u hu).2.2
  have hcont : ∀ p, ContinuousOn (φ p) (Ioo (-3 : ℝ) 3) := fun p ↦
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 fun u hu ↦
      (hder p u hu).choose_spec.2.continuousAt.continuousWithinAt
  have h23 : Icc (-2 : ℝ) 2 ⊆ Ioo (-3) 3 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have h13 : Icc (-1 : ℝ) 1 ⊆ Ioo (-3) 3 := Icc_subset_Ioo (by norm_num) (by norm_num)
  -- the compact part of the curve between the two ends
  set K : Set M.levelSet := {q | (q : ℝ × Ambient).1 ∈ Icc (-1) (L + 1)}
  have hK : IsCompact K :=
    isCompact_timeBand hδ (fun p hp ↦ (hbef p hp).1) fun p hp ↦ (haft p hp).1
  have htime : ∀ p, ∀ u ∈ Ioo (-3 : ℝ) 3, ∃ l : ℝ, 0 < l ∧
      HasDerivAt (fun v ↦ (φ p v : ℝ × Ambient).1) (l * (M.senseField (φ p u)).1) u := by
    intro p u hu
    obtain ⟨l, hl, hd⟩ := hder p u hu
    exact ⟨l, hl, (ContinuousLinearMap.fst ℝ ℝ Ambient).hasFDerivAt.comp_hasDerivAt u hd⟩
  have hb : ((-1 : ℝ), (0 : Ambient)) ∈ M.levelSet := (hbef _ (by linarith)).1.2 rfl
  set b : M.levelSet := ⟨_, hb⟩
  have hev := mem_of_forward_arcs hK φ h0 (fun p ↦ (hcont p).mono h23) ?_ ?_ ?_
    (b := b) (show b ∈ K from ⟨le_rfl, by show (-1 : ℝ) ≤ L + 1; linarith⟩)
  · -- behind the starting point the time is smaller
    obtain ⟨l, hl, hd⟩ := htime b 0 (by norm_num)
    have h1 : (M.senseField (φ b 0)).1 = 1 := by
      rw [h0]
      exact congrArg Prod.fst ((hbef _ (show (-1 : ℝ) < δ by linarith)).2 hb)
    obtain ⟨u, hu, huK⟩ := ((eventually_lt_of_hasDerivAt_pos hd (by rw [h1]; linarith)).and
      hev).exists
    have : (φ b u : ℝ × Ambient).1 < -1 := by simpa [h0, b] using hu
    exact absurd huK.1 (not_le.2 this)
  · intro p a c ha hc'
    have hsub : Ioo a c ⊆ Ioo (-3 : ℝ) 3 := Ioo_subset_Ioo (by linarith) (by linarith)
    have : φ p '' Ioo a c =
        Subtype.val ⁻¹' (O p ∩ g p ⁻¹' Ioo a c) := by
      ext q
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨h1, h2, -⟩ := hφ p u (hsub hu)
        exact ⟨h1, show g p _ ∈ Ioo a c by rwa [h2]⟩
      · exact fun ⟨h1, h2⟩ ↦ ⟨g p q, h2, (hinv p q h1).2⟩
    rw [this]
    exact ((hg p).continuousOn.isOpen_inter_preimage (hO p) isOpen_Ioo).preimage
      continuous_subtype_val
  · exact fun p q x hx y hy hxy x' hx' ↦
      exists_forward_overlap (hO p) (hg p) (hφ p) (hinv p) (h13 hx) (hder q y (h13 hy)) hxy hx'
  · intro p s hs s' hs' hsK
    obtain ⟨hs0, hs1⟩ : -1 ≤ (φ p s : ℝ × Ambient).1 ∧ (φ p s : ℝ × Ambient).1 ≤ L + 1 := hsK
    have hI : ∀ u ∈ Icc s s', u ∈ Ioo (-3 : ℝ) 3 := fun u hu ↦
      h13 ⟨hs.1.trans hu.1, hu.2.trans hs'.2⟩
    refine ⟨le_of_forall_hasDerivAt_pos (h := fun u ↦ (φ p u : ℝ × Ambient).1)
      (a := -1) hs'.1 (fun u hu ↦ ?_) hs0, ?_⟩
    · obtain ⟨l, hl, hd⟩ := htime p u (hI u hu)
      refine ⟨_, hd, fun hlow ↦ ?_⟩
      rw [((hbef _ (show (φ p u : ℝ × Ambient).1 < δ by linarith)).2 (φ p u).2)]
      simpa using hl
    · refine neg_le_neg_iff.1 (le_of_forall_hasDerivAt_pos (h := fun u ↦ -(φ p u : ℝ × Ambient).1)
        (a := -(L + 1)) hs'.1 (fun u hu ↦ ?_) (neg_le_neg hs1))
      obtain ⟨l, hl, hd⟩ := htime p u (hI u hu)
      refine ⟨_, hd.neg, fun hlow ↦ ?_⟩
      rw [((haft _ (show L - δ < (φ p u : ℝ × Ambient).1 by linarith)).2 (φ p u).2)]
      simpa using hl

end FramedBordism

end CobordismLow
