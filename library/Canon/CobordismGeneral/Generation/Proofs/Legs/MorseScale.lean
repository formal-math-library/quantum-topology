import Canon.CobordismGeneral.Generation.Proofs.Analysis.RowZoom
import Canon.Other.Proofs.Lemmas.Analysis.RegularParameter

/-!
# Small scales at a critical point with rows

Let a function and rows be smooth along fibres on an open set, star-shaped about a critical point
at the origin, whose second derivative, times a sign, is positive on the kernel of the rows and
vanishes at no nonzero vector at which it is orthogonal to that kernel.  Read on the unit sphere at
a scale `x`, the rescaled rows and function tend to the linear and quadratic terms.  So the scales
below which the rows stay submersive, the origin is the only critical point, the critical values on
the fibres of the rows are far from zero against the rows and small rows and values do not reach
the sphere form an open interval at each parameter, which depends on the function and rows there
alone.  At such a scale the same holds on the ball at every zoom, down to the quadratic model.

## Main definitions

* `CobordismGeneral.Generation.IsRowCriticalFamily`: the conditions at the origin.
* `CobordismGeneral.Generation.IsSmallRowScale`, `AllowsRowScale`: the scales.

## Main results

* `CobordismGeneral.Generation.IsRowCriticalFamily.isOpen_allowsRowScale`, `exists_allowsRowScale`,
  `ordConnected_allowsRowScale`, `allowsRowScale_congr`: the allowed scales.
* `CobordismGeneral.Generation.IsRowCriticalFamily.fibreDeriv_zoom_ne_zero`, `strip_lt`,
  `AllowsRowScale.not_confined`, `not_confined_model`: what they give at every zoom.
-/

open Set Filter Function Metric Canon.Bordism
open CobordismLow.DimensionTwo (zoom zoom_zero isSmoothAlongFibres_zoom_of_mem)
open CobordismLow.Sites (zoom_smul)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {P : Type*} [TopologicalSpace P]

/-- A function and rows about a critical point at the origin. -/
structure IsRowCriticalFamily (ε : ℝ) (f : E × P → ℝ) (T : E × P → G) (D : Set (E × P)) :
    Prop where
  /-- The domain is open. -/
  isOpen : IsOpen D
  /-- It is star-shaped about the origin. -/
  star : ∀ q ∈ D, ∀ u ∈ Icc (0 : ℝ) 1, (u • q.1, q.2) ∈ D
  /-- It contains the origin. -/
  zero_mem : ∀ p, ((0 : E), p) ∈ D
  /-- The function is smooth along fibres. -/
  smooth : IsSmoothAlongFibres f D
  /-- So are the rows. -/
  smooth_rows : IsSmoothAlongFibres T D
  /-- The function vanishes at the origin. -/
  apply_zero : ∀ p, f (0, p) = 0
  /-- So do the rows. -/
  rows_zero : ∀ p, T (0, p) = 0
  /-- The origin is critical. -/
  critical : ∀ p, fibreDeriv f (0, p) = 0
  /-- The rows submerse there. -/
  surjective : ∀ p, Surjective (fibreDeriv T (0, p))
  /-- The second derivative has the sign on the kernel of the rows. -/
  pos : ∀ p v, fibreDeriv T (0, p) v = 0 → v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv f) (0, p) v v
  /-- It does not vanish on the nonzero vectors orthogonal to that kernel. -/
  orth : ∀ p v, v ≠ 0 →
    (∀ w, fibreDeriv T (0, p) w = 0 → fibreDeriv (fibreDeriv f) (0, p) v w = 0) →
    fibreDeriv (fibreDeriv f) (0, p) v v ≠ 0

/-- The conditions on the unit sphere at a scale `x`, with a factor `σ` of the bound `S`. -/
structure IsSmallRowScale (ε : ℝ) (f : E × P → ℝ) (T : E × P → G) (D : Set (E × P)) (S : P → ℝ)
    (p : P) (x σ : ℝ) : Prop where
  /-- The ball of the scale is in the domain. -/
  mem : ∀ w ∈ closedBall (0 : E) 1, (x • w, p) ∈ D
  /-- The rows submerse there. -/
  surjective : ∀ w ∈ closedBall (0 : E) 1, Surjective (fibreDeriv T (x • w, p))
  /-- The origin is the only critical point. -/
  noncritical : ∀ w ∈ sphere (0 : E) 1, fibreDeriv (zoom f) (w, p, x) ≠ 0
  /-- Where the rescaled function is critical on the fibre of the rows it is far from zero. -/
  strip : ∀ w ∈ sphere (0 : E) 1,
    ¬ Surjective ((fibreDeriv T (x • w, p)).prod (fibreDeriv (zoom f) (w, p, x))) →
      σ * S p * ‖rowZoom T (w, p, x)‖ ^ 2 < |zoom f (w, p, x)|
  /-- Small rows and values are not on the sphere. -/
  confined : ∀ w ∈ sphere (0 : E) 1,
    ¬ (‖rowZoom T (w, p, x)‖ ≤ σ * S p ∧ ε * zoom f (w, p, x) ≤ σ * S p)

/-- The scales below which all scales and factors are small. -/
def AllowsRowScale (ε : ℝ) (f : E × P → ℝ) (T : E × P → G) (D : Set (E × P)) (S : P → ℝ) (p : P)
    (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ ∀ x ∈ Icc (0 : ℝ) ρ, ∀ σ ∈ Icc (0 : ℝ) ρ, IsSmallRowScale ε f T D S p x σ

variable {ε : ℝ} {f : E × P → ℝ} {T : E × P → G} {D : Set (E × P)} {S : P → ℝ}

omit [TopologicalSpace P] in
/-- The allowed scales at a parameter form an interval. -/
theorem ordConnected_allowsRowScale (p : P) :
    OrdConnected {ρ | AllowsRowScale ε f T D S p ρ} :=
  ⟨fun _ hx _ hy _ hz ↦ ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2.1,
    fun r hr s hs ↦ hy.2.2 r ⟨hr.1, hr.2.trans hz.2⟩ s ⟨hs.1, hs.2.trans hz.2⟩⟩⟩

omit [TopologicalSpace P] in
/-- The allowed scales depend only on the function, rows, domain and bound at the parameter. -/
theorem allowsRowScale_congr {P' : Type*} {f' : E × P' → ℝ} {T' : E × P' → G}
    {D' : Set (E × P')} {S' : P' → ℝ} {p : P} {p' : P'} (hf : ∀ y, f' (y, p') = f (y, p))
    (hT : ∀ y, T' (y, p') = T (y, p)) (hD : ∀ y, (y, p') ∈ D' ↔ (y, p) ∈ D)
    (hS : S' p' = S p) (ρ : ℝ) :
    AllowsRowScale ε f' T' D' S' p' ρ ↔ AllowsRowScale ε f T D S p ρ := by
  have h1 : ∀ y, fibreDeriv T' (y, p') = fibreDeriv T (y, p) := fun y ↦
    congrArg (fun φ ↦ fderiv ℝ φ y) (funext hT)
  have h2 : ∀ y, fibreDeriv (fibreDeriv f') (y, p') = fibreDeriv (fibreDeriv f) (y, p) := fun y ↦
    congrArg (fun φ ↦ fderiv ℝ (fderiv ℝ φ) y) (funext hf)
  have hR : ∀ w x, rowZoom T' (w, p', x) = rowZoom T (w, p, x) := fun w x ↦ by
    simp only [rowZoom, h1]
  have hZ : ∀ w x, zoom f' (w, p', x) = zoom f (w, p, x) := fun w x ↦ by simp only [zoom, h2]
  have hdZ : ∀ w x, fibreDeriv (zoom f') (w, p', x) = fibreDeriv (zoom f) (w, p, x) := fun w x ↦
    congrArg (fun φ ↦ fderiv ℝ φ w) (funext fun e ↦ hZ e x)
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun x _ ↦ forall₂_congr fun σ _ ↦ ?_))
  constructor
  all_goals
    intro h
    constructor
    all_goals intro w hw
    all_goals first
      | simpa only [hD] using h.mem w hw
      | simpa only [h1] using h.surjective w hw
      | simpa only [hdZ] using h.noncritical w hw
      | simpa only [h1, hdZ, hR, hZ, hS] using h.strip w hw
      | simpa only [hR, hZ, hS] using h.confined w hw

section Open

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] (h : IsRowCriticalFamily ε f T D)
include h

/-- The small scales form an open set. -/
theorem IsRowCriticalFamily.isOpen_isSmallRowScale (hS : Continuous S) :
    IsOpen {z : P × ℝ × ℝ | IsSmallRowScale ε f T D S z.1 z.2.1 z.2.2} := by
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  have hU : IsOpen {q : E × P × ℝ | (q.2.2 • q.1, q.2.1) ∈ D} := h.isOpen.preimage (by fun_prop)
  have hR := isSmoothAlongFibres_rowZoom h.isOpen h.star h.smooth_rows
  have hZ := isSmoothAlongFibres_zoom_of_mem h.isOpen h.smooth h.star
  have hcT : ∀ w ∈ closedBall (0 : E) 1,
      ContinuousAt (fun q : (P × ℝ × ℝ) × E ↦ fibreDeriv T (q.1.2.1 • q.2, q.1.1)) (z, w) :=
    fun w hw ↦ ((h.smooth_rows.fibreDeriv h.isOpen).continuousOn.continuousAt
      (h.isOpen.mem_nhds (hz.mem w hw))).comp
        (f := fun q : (P × ℝ × ℝ) × E ↦ (q.1.2.1 • q.2, q.1.1)) (x := (z, w)) (by fun_prop)
  have hat : ∀ {H : Type} [TopologicalSpace H] {g : E × P × ℝ → H},
      ContinuousOn g {q | (q.2.2 • q.1, q.2.1) ∈ D} → ∀ w ∈ sphere (0 : E) 1,
        ContinuousAt (fun q : (P × ℝ × ℝ) × E ↦ g (q.2, q.1.1, q.1.2.1)) (z, w) :=
    fun {H} _ g hg w hw ↦ (hg.continuousAt
      (hU.mem_nhds (hz.mem w (sphere_subset_closedBall hw)))).comp
        (f := fun q : (P × ℝ × ℝ) × E ↦ (q.2, q.1.1, q.1.2.1)) (x := (z, w)) (by fun_prop)
  have hbound : Continuous fun q : (P × ℝ × ℝ) × E ↦ q.1.2.2 * S q.1.1 :=
    (continuous_snd.snd.comp continuous_fst).mul (hS.comp continuous_fst.fst)
  have h₁ : ∀ᶠ z' in 𝓝 z, ∀ w ∈ closedBall (0 : E) 1,
      (z'.2.1 • w, z'.1) ∈ D ∧ Surjective (fibreDeriv T (z'.2.1 • w, z'.1)) :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w hw ↦
      ((Continuous.continuousAt (by fun_prop :
        Continuous fun q : (P × ℝ × ℝ) × E ↦ (q.1.2.1 • q.2, q.1.1))).eventually_mem
          (h.isOpen.mem_nhds (hz.mem w hw))).and
        ((hcT w hw).eventually_mem (Canon.isOpen_setOf_surjective.mem_nhds (hz.surjective w hw)))
  have h₂ : ∀ᶠ z' in 𝓝 z, ∀ w ∈ sphere (0 : E) 1,
      fibreDeriv (zoom f) (w, z'.1, z'.2.1) ≠ 0 ∧
      (¬ Surjective ((fibreDeriv T (z'.2.1 • w, z'.1)).prod
          (fibreDeriv (zoom f) (w, z'.1, z'.2.1))) →
        z'.2.2 * S z'.1 * ‖rowZoom T (w, z'.1, z'.2.1)‖ ^ 2 < |zoom f (w, z'.1, z'.2.1)|) ∧
      ¬ (‖rowZoom T (w, z'.1, z'.2.1)‖ ≤ z'.2.2 * S z'.1 ∧
          ε * zoom f (w, z'.1, z'.2.1) ≤ z'.2.2 * S z'.1) := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have hd := hat (hZ.fibreDeriv hU).continuousOn w hw
    have hr := hat hR.continuousOn w hw
    have hv := hat hZ.continuousOn w hw
    refine (hd.eventually_ne (hz.noncritical w hw)).and (Eventually.and ?_ ?_)
    · by_cases hs : Surjective ((fibreDeriv T (z.2.1 • w, z.1)).prod
          (fibreDeriv (zoom f) (w, z.1, z.2.1)))
      · have hp : ContinuousAt (fun q : (P × ℝ × ℝ) × E ↦ (fibreDeriv T (q.1.2.1 • q.2, q.1.1)).prod
            (fibreDeriv (zoom f) (q.2, q.1.1, q.1.2.1))) (z, w) :=
          ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt).comp
            ((hcT w (sphere_subset_closedBall hw)).prodMk hd)
        exact (hp.eventually_mem (Canon.isOpen_setOf_surjective.mem_nhds hs)).mono
          fun _ hq hne ↦ (hne hq).elim
      · exact ((hbound.continuousAt.mul (hr.norm.pow 2)).eventually_lt hv.abs
          (hz.strip w hw hs)).mono fun _ hq _ ↦ hq
    · rcases not_and_or.1 (hz.confined w hw) with h' | h'
      · exact (hbound.continuousAt.eventually_lt hr.norm (not_le.1 h')).mono
          fun _ hq hle ↦ hq.not_ge hle.1
      · exact (hbound.continuousAt.eventually_lt (continuousAt_const.mul hv) (not_le.1 h')).mono
          fun _ hq hle ↦ hq.not_ge hle.2
  filter_upwards [h₁, h₂] with z' m₁ m₂
  exact ⟨fun w hw ↦ (m₁ w hw).1, fun w hw ↦ (m₁ w hw).2, fun w hw ↦ (m₂ w hw).1,
    fun w hw ↦ (m₂ w hw).2.1, fun w hw ↦ (m₂ w hw).2.2⟩

omit [FiniteDimensional ℝ E] in
/-- The scale zero is small. -/
theorem IsRowCriticalFamily.isSmallRowScale_zero (p : P) :
    IsSmallRowScale ε f T D S p 0 0 := by
  have : CompleteSpace G := FiniteDimensional.complete ℝ G
  have hne : ∀ {w : E}, w ∈ sphere (0 : E) 1 → w ≠ 0 := fun hw e ↦ by simp [e] at hw
  have hd := fibreDeriv_zoom_at_zero h.smooth (h.zero_mem p)
  refine ⟨fun w _ ↦ by simpa using h.zero_mem p, fun w _ ↦ by simpa using h.surjective p,
    fun w hw e ↦ ?_, fun w hw hs ↦ ?_, fun w hw hle ↦ ?_⟩
  · rw [hd] at e
    exact h.orth p w (hne hw) (fun v _ ↦ by rw [e]; rfl) (by rw [e]; rfl)
  · rw [hd, zero_smul] at hs
    rw [zero_mul, zero_mul, zoom_zero]
    refine abs_pos.2 (mul_ne_zero (by norm_num) (h.orth p w (hne hw) fun v hv ↦ ?_))
    by_contra hc
    refine hs fun ⟨g, r⟩ ↦ ?_
    obtain ⟨u, rfl⟩ := h.surjective p g
    set ℓ := fibreDeriv (fibreDeriv f) (0, p) w
    exact ⟨u + ((r - ℓ u) / ℓ v) • v, by simp [hv, hc]⟩
  · obtain ⟨h₁, h₂⟩ := hle
    rw [rowZoom_zero, zero_mul, norm_le_zero_iff] at h₁
    rw [zero_mul, zoom_zero] at h₂
    linarith [h.pos p w h₁ (hne hw)]

/-- The allowed scales form an open set. -/
theorem IsRowCriticalFamily.isOpen_allowsRowScale (hS : Continuous S) :
    IsOpen {z : P × ℝ | AllowsRowScale ε f T D S z.1 z.2} := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  have hev : ∀ᶠ z' in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IsSmallRowScale ε f T D S z'.1 (t.1 * z'.2) (t.2 * z'.2) :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun t ht ↦ by
      have hc : Continuous fun q : (P × ℝ) × ℝ × ℝ ↦ (q.1.1, q.2.1 * q.1.2, q.2.2 * q.1.2) := by
        fun_prop
      exact (hc.continuousAt (x := (z, t))).eventually_mem
        ((h.isOpen_isSmallRowScale hS).mem_nhds (hz.2.2 _
          ⟨mul_nonneg ht.1.1 hz.1.le, mul_le_of_le_one_left hz.1.le ht.1.2⟩ _
          ⟨mul_nonneg ht.2.1 hz.1.le, mul_le_of_le_one_left hz.1.le ht.2.2⟩))
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hz.1),
    continuousAt_snd.eventually (gt_mem_nhds hz.2.1), hev] with z' m₁ m₂ m₃
  refine ⟨m₁, m₂, fun r hr s hs ↦ ?_⟩
  have := m₃ (r / z'.2, s / z'.2) ⟨⟨div_nonneg hr.1 m₁.le, (div_le_one m₁).2 hr.2⟩,
    div_nonneg hs.1 m₁.le, (div_le_one m₁).2 hs.2⟩
  simpa [div_mul_cancel₀ _ m₁.ne'] using this

/-- Each parameter has an allowed scale. -/
theorem IsRowCriticalFamily.exists_allowsRowScale (hS : Continuous S) (p : P) :
    ∃ ρ, AllowsRowScale ε f T D S p ρ := by
  obtain ⟨η, hη, hηS⟩ := Metric.mem_nhds_iff.1 ((Continuous.prodMk_right p).continuousAt
    |>.preimage_mem_nhds ((h.isOpen_isSmallRowScale hS).mem_nhds
      (show (p, (0 : ℝ), (0 : ℝ)) ∈ {z : P × ℝ × ℝ | IsSmallRowScale ε f T D S z.1 z.2.1 z.2.2} from
        h.isSmallRowScale_zero p)))
  have hb : ∀ r ∈ Icc (0 : ℝ) (min (η / 2) (1 / 2)), |r| < η := fun r hr ↦ by
    rw [abs_of_nonneg hr.1]
    linarith [hr.2, min_le_left (η / 2) (1 / 2)]
  refine ⟨min (η / 2) (1 / 2), lt_min (half_pos hη) one_half_pos,
    (min_le_right _ _).trans_lt one_half_lt_one, fun r hr s hs ↦ hηS (a := (r, s)) ?_⟩
  rw [mem_ball, Prod.dist_eq]
  exact max_lt (by simpa using hb r hr) (by simpa using hb s hs)

end Open

section Zoom

variable [CompleteSpace G] (h : IsRowCriticalFamily ε f T D) {p : P} {ρ r : ℝ}
  (hρ : AllowsRowScale ε f T D S p ρ) (hr : r ∈ Icc (0 : ℝ) 1)
include hρ hr

omit [CompleteSpace G] [TopologicalSpace P] in
/-- At an allowed scale and every zoom the rescaled ball is in the domain and the rows submerse
on it. -/
theorem AllowsRowScale.mem_and_surjective {w : E} (hw : ‖w‖ ≤ ρ) :
    (r • w, p) ∈ D ∧ Surjective (fibreDeriv T (r • w, p)) := by
  have hpos := hρ.1
  have hx : r * ρ ∈ Icc (0 : ℝ) ρ :=
    ⟨mul_nonneg hr.1 hpos.le, mul_le_of_le_one_left hpos.le hr.2⟩
  have hs := hρ.2.2 _ hx 0 ⟨le_rfl, hpos.le⟩
  have hmem : ρ⁻¹ • w ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le]
    exact (inv_mul_le_one₀ hpos).2 hw
  have e : (r * ρ) • ρ⁻¹ • w = r • w := by rw [mul_smul, smul_inv_smul₀ hpos.ne']
  exact ⟨e ▸ hs.mem _ hmem, e ▸ hs.surjective _ hmem⟩

omit [CompleteSpace G] [TopologicalSpace P] hρ in
/-- A point of the ball is a multiple of one on the sphere, at a small scale. -/
theorem exists_eq_smul_sphere {w : E} (hw : ‖w‖ ≤ ρ) (hw₀ : w ≠ 0) :
    ∃ θ ∈ sphere (0 : E) 1, w = ‖w‖ • θ ∧ r * ‖w‖ ∈ Icc (0 : ℝ) ρ := by
  have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw₀
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, hn.ne'], (smul_inv_smul₀ hn.ne' w).symm,
    mul_nonneg hr.1 hn.le, ?_⟩
  exact (mul_le_of_le_one_left hn.le hr.2).trans hw

include h

omit [CompleteSpace G] in
/-- The origin is the only critical point of each zoomed function on the ball. -/
theorem IsRowCriticalFamily.fibreDeriv_zoom_ne_zero {w : E} (hw : ‖w‖ ≤ ρ) (hw₀ : w ≠ 0) :
    fibreDeriv (zoom f) (w, p, r) ≠ 0 := by
  obtain ⟨θ, hθ, e, hx⟩ := exists_eq_smul_sphere hr hw hw₀
  have hs := hρ.2.2 _ hx 0 ⟨le_rfl, hρ.1.le⟩
  rw [e, fibreDeriv_zoom_smul h.isOpen h.star h.smooth (h.critical p) (h.zero_mem p)
    (hs.mem θ (sphere_subset_closedBall hθ))]
  exact smul_ne_zero (norm_ne_zero_iff.2 hw₀) (hs.noncritical θ hθ)

omit [CompleteSpace G] in
/-- **Critical values on the fibres of the rows.** Off the origin, where a zoomed function is
critical on the fibre of the rows its value is more than the scale times the bound times the square
of the zoomed rows. -/
theorem IsRowCriticalFamily.strip_lt {w : E} (hw : ‖w‖ ≤ ρ) (hw₀ : w ≠ 0)
    (hns : ¬ Surjective ((fibreDeriv T (r • w, p)).prod (fibreDeriv (zoom f) (w, p, r)))) :
    ρ * S p * ‖rowZoom T (w, p, r)‖ ^ 2 < |zoom f (w, p, r)| := by
  obtain ⟨θ, hθ, e, hx⟩ := exists_eq_smul_sphere hr hw hw₀
  have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw₀
  have hs := hρ.2.2 _ hx ρ ⟨hρ.1.le, le_rfl⟩
  have hd := fibreDeriv_zoom_smul h.isOpen h.star h.smooth (h.critical p) (h.zero_mem p)
    (t := ‖w‖) (hs.mem θ (sphere_subset_closedBall hθ))
  rw [e, hd, smul_smul] at hns
  have hlt := hs.strip θ hθ fun hsur ↦ hns fun ⟨g, c⟩ ↦ by
    obtain ⟨u, hu⟩ := hsur (g, ‖w‖⁻¹ * c)
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hu
    exact ⟨u, by simp [hu.1, hu.2, hn.ne']⟩
  conv_lhs => rw [e, rowZoom_smul, norm_smul, norm_norm, mul_pow]
  conv_rhs => rw [e, zoom_smul, abs_mul, abs_of_pos (pow_pos hn 2)]
  nlinarith [mul_lt_mul_of_pos_left hlt (pow_pos hn 2)]

omit [CompleteSpace G] [TopologicalSpace P] h in
/-- **Confinement.** No zoom has rows and value both small on the sphere of the scale. -/
theorem AllowsRowScale.not_confined {w : E} (hw : ‖w‖ = ρ) :
    ¬ (‖rowZoom T (w, p, r)‖ ≤ ρ ^ 2 * S p ∧ ε * zoom f (w, p, r) ≤ ρ ^ 3 * S p) := by
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ hρ.1.ne')
  obtain ⟨θ, hθ, e, hx⟩ := exists_eq_smul_sphere hr hw.le hw₀
  have hs := hρ.2.2 _ hx ρ ⟨hρ.1.le, le_rfl⟩
  rw [hw] at e hs
  rintro ⟨h₁, h₂⟩
  rw [e, rowZoom_smul, norm_smul, Real.norm_of_nonneg hρ.1.le] at h₁
  rw [e, zoom_smul] at h₂
  refine hs.confined θ hθ ⟨le_of_mul_le_mul_left (h₁.trans_eq (by ring)) hρ.1,
    le_of_mul_le_mul_left (a := ρ ^ 2) (le_trans (le_of_eq ?_) (h₂.trans_eq ?_))
      (pow_pos hρ.1 2)⟩ <;> ring

omit [TopologicalSpace P] hr h in
/-- In the quadratic model small rows and values lie in the open ball of the scale. -/
theorem AllowsRowScale.not_confined_model (hS : 0 ≤ S p) {w : E} (hw : ρ ≤ ‖w‖) :
    ¬ (‖fibreDeriv T (0, p) w‖ ≤ ρ ^ 2 * S p ∧
      ε * (2⁻¹ * fibreDeriv (fibreDeriv f) (0, p) w w) ≤ ρ ^ 3 * S p) := by
  have hn : (0 : ℝ) < ‖w‖ := hρ.1.trans_le hw
  set c := ρ / ‖w‖
  have hc : 0 ≤ c ∧ c ≤ 1 := ⟨(div_pos hρ.1 hn).le, (div_le_one hn).2 hw⟩
  have hcw : ‖c • w‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg hc.1, div_mul_cancel₀ _ hn.ne']
  rintro ⟨h₁, h₂⟩
  refine hρ.not_confined (r := 0) (left_mem_Icc.2 zero_le_one) hcw ⟨?_, ?_⟩
  · rw [rowZoom_zero, map_smul, norm_smul, Real.norm_of_nonneg hc.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans h₁
  · rw [zoom_zero]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hb : (0 : ℝ) ≤ ρ ^ 3 * S p := mul_nonneg (pow_nonneg hρ.1.le 3) hS
    nlinarith [mul_le_mul_of_nonneg_left h₂ (mul_nonneg hc.1 hc.1),
      mul_le_of_le_one_left hb (mul_le_one₀ hc.2 hc.1 hc.2)]

end Zoom

end CobordismGeneral.Generation
