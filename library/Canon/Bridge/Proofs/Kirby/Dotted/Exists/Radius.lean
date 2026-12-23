/-
The radius at which a column meets the hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.ColumnRegion
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The radius of a column

Along each ray of the first coordinate a column meets the hollow ball from one radius on, which
depends continuously on the ray and the second coordinate, and smoothly inside the column.

## Main definitions

* `Kirby.columnDisc`, `Kirby.columnRadius`.

## Main results

* `Kirby.IsColumns.radius_spec`, `Kirby.IsColumns.contDiffAt_columnRadius`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A diffeomorphism of the plane onto the disc of radius `√2 r` carrying the unit disc onto the
disc of radius `r`. -/
def columnDisc (r : ℝ) (z : ℂ) : ℂ := (r * √2 / √(1 + ‖z‖ ^ 2)) • z

/-- The norm of a point of the disc. -/
theorem norm_columnDisc {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖columnDisc r z‖ = r * √2 * ‖z‖ / √(1 + ‖z‖ ^ 2) := by
  rw [columnDisc, norm_smul_of_nonneg (by positivity), div_mul_eq_mul_div]

/-- The disc map is smooth. -/
theorem contDiff_columnDisc (r : ℝ) : ContDiff ℝ ∞ (columnDisc r) :=
  ((contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity)
    fun z => by positivity)).smul contDiff_id

/-- The disc map takes values in the open disc of radius `√2 r`. -/
theorem norm_columnDisc_lt {r : ℝ} (hr : 0 < r) (z : ℂ) : ‖columnDisc r z‖ < r * √2 := by
  rw [norm_columnDisc hr.le, div_lt_iff₀ (by positivity)]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- The disc keeps the unit disc and the unit circle. -/
theorem norm_columnDisc_le_iff {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (‖columnDisc r z‖ ≤ r ↔ ‖z‖ ≤ 1) ∧ (‖columnDisc r z‖ = r ↔ ‖z‖ = 1) ∧
      (‖columnDisc r z‖ < r ↔ ‖z‖ < 1) := by
  have hs : 0 < √(1 + ‖z‖ ^ 2) := by positivity
  have key : ‖columnDisc r z‖ = r * (√2 * ‖z‖ / √(1 + ‖z‖ ^ 2)) := by
    rw [norm_columnDisc hr.le]
    ring
  have hle : √2 * ‖z‖ ≤ √(1 + ‖z‖ ^ 2) ↔ ‖z‖ ≤ 1 := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul zero_le_two,
      Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg z)]
    exact ⟨fun h' => by nlinarith [norm_nonneg z], fun h' => by nlinarith [norm_nonneg z]⟩
  have heq : √2 * ‖z‖ = √(1 + ‖z‖ ^ 2) ↔ ‖z‖ = 1 := by
    refine ⟨fun h' => ?_, fun h' => by rw [h']; norm_num⟩
    have h2 := congrArg (· ^ 2) h'
    simp only [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖z‖ ^ 2 by
      positivity)] at h2
    nlinarith [norm_nonneg z]
  have h1 : ‖columnDisc r z‖ ≤ r ↔ ‖z‖ ≤ 1 := by
    rw [key, mul_le_iff_le_one_right hr, div_le_one hs, hle]
  have h2 : ‖columnDisc r z‖ = r ↔ ‖z‖ = 1 := by
    rw [key, mul_eq_left₀ hr.ne', div_eq_one_iff_eq hs.ne', heq]
  exact ⟨h1, h2, by rw [lt_iff_le_and_ne, h1, ne_eq, h2, ← lt_iff_le_and_ne]⟩

/-- The disc has a differentiable left inverse. -/
theorem columnDisc_leftInverse {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (1 / √(2 * r ^ 2 - ‖columnDisc r z‖ ^ 2)) • columnDisc r z = z := by
  have hq : 2 * r ^ 2 - ‖columnDisc r z‖ ^ 2 = (r * √2 / √(1 + ‖z‖ ^ 2)) ^ 2 := by
    rw [norm_columnDisc hr.le, div_pow, div_pow, mul_pow (r * √2), mul_pow r,
      Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2)]
    field_simp
    ring
  rw [hq, Real.sqrt_sq (by positivity), columnDisc, smul_smul,
    one_div_mul_cancel (by positivity), one_smul]

/-- The disc map is injective. -/
theorem injective_columnDisc {r : ℝ} (hr : 0 < r) : Injective (columnDisc r) := fun z z' e => by
  rw [← columnDisc_leftInverse hr z, e, columnDisc_leftInverse hr z']

/-- The disc map has injective derivative. -/
theorem injective_fderiv_columnDisc {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Injective (fderiv ℝ (columnDisc r) z) := by
  have hlt : 0 < 2 * r ^ 2 - ‖columnDisc r z‖ ^ 2 := by
    have := pow_lt_pow_left₀ (norm_columnDisc_lt hr z) (norm_nonneg _) two_ne_zero
    rw [mul_pow, Real.sq_sqrt zero_le_two] at this
    linarith
  have hg : DifferentiableAt ℝ (fun w : ℂ => (1 / √(2 * r ^ 2 - ‖w‖ ^ 2)) • w)
      (columnDisc r z) := by
    have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖ ^ 2) (columnDisc r z) :=
      (contDiff_norm_sq ℝ (n := ∞)).differentiable (by simp) _
    have hs : DifferentiableAt ℝ (fun w : ℂ => √(2 * r ^ 2 - ‖w‖ ^ 2)) (columnDisc r z) :=
      (hn.const_sub (2 * r ^ 2)).sqrt hlt.ne'
    have hd : DifferentiableAt ℝ (fun w : ℂ => 1 / √(2 * r ^ 2 - ‖w‖ ^ 2)) (columnDisc r z) := by
      simp only [one_div]
      exact hs.inv (Real.sqrt_pos.2 hlt).ne'
    exact hd.smul differentiableAt_id
  have he : (fun w : ℂ => (1 / √(2 * r ^ 2 - ‖w‖ ^ 2)) • w) ∘ columnDisc r = id :=
    funext fun x => columnDisc_leftInverse hr x
  have h := fderiv_comp z hg ((contDiff_columnDisc r).differentiable (by simp) z)
  rw [he, fderiv_id] at h
  intro u v e
  have h1 := DFunLike.congr_fun h u
  have h2 := DFunLike.congr_fun h v
  rw [ContinuousLinearMap.comp_apply] at h1 h2
  rw [e, ← h2] at h1
  exact h1

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] [T2Space W]
  {o : Manifold.Orientation (𝓡 4) W} {f : W → ℝ} {φ : ℝ → W → W} {X : W → E4} {a b : ℝ} {k m : ℕ}
  {c : Fin k → ℂ} {ε δ ρ : ℝ} {Φ : E4 → W} {U : Set E4} {B : Fin m → ℂ × ℂ → W} {q : ℂ × ℂ}

/-- The point at the radius `t` on the ray through a point. -/
def rayPoint (t : ℝ) (q : ℂ × ℂ) : ℂ × ℂ := (t • ‖q.1‖⁻¹ • q.1, q.2)

/-- The point at a radius on a ray has that radius. -/
theorem norm_rayPoint {t : ℝ} (ht : 0 ≤ t) (hu : q.1 ≠ 0) : ‖(rayPoint t q).1‖ = t := by
  rw [rayPoint, norm_smul_of_nonneg ht]
  exact (congrArg (t * ·) (norm_smul_inv_norm (𝕜 := ℝ) hu)).trans (mul_one t)

/-- A point is at its own radius on its ray. -/
theorem rayPoint_norm (hu : q.1 ≠ 0) : rayPoint ‖q.1‖ q = q :=
  Prod.ext (smul_inv_smul₀ (norm_ne_zero_iff.2 hu) q.1) rfl

/-- The point at a radius on a ray depends smoothly on both. -/
theorem contDiffAt_rayPoint (t : ℝ) (hu : q.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℂ => rayPoint x.1 x.2) (t, q) := by
  have hn : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℂ => x.2.1) (t, q) :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  exact (contDiffAt_fst.smul (((hn.norm ℝ hu).inv (norm_ne_zero_iff.2 hu)).smul hn)).prodMk
    (contDiff_snd.comp contDiff_snd).contDiffAt

/-- The radius from which on the column is in the hollow ball on the ray through a point. -/
def columnRadius (φ : ℝ → W → W) (Φ : E4 → W) (c : Fin k → ℂ) (ε : ℝ) (B : ℂ × ℂ → W) (ρ : ℝ)
    (q : ℂ × ℂ) : ℝ :=
  sInf {t | t ∈ Icc ρ⁻¹ ρ ∧ 0 ≤ sideTime φ Φ c ε B (rayPoint t q)}

omit [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] [T2Space W] [TopologicalSpace W] in
/-- The radius depends only on the ray. -/
theorem columnRadius_smul (B : ℂ × ℂ → W) {s : ℝ} (hs : 0 < s) (q : ℂ × ℂ) :
    columnRadius φ Φ c ε B ρ (s • q.1, q.2) = columnRadius φ Φ c ε B ρ q := by
  have h : ∀ t, rayPoint t (s • q.1, q.2) = rayPoint t q := fun t => by
    simp only [rayPoint, norm_smul_of_nonneg hs.le, smul_smul]
    congr 2
    field_simp
  simp only [columnRadius, h]

namespace IsColumns

variable (hC : IsColumns f φ b Φ c ε B δ ρ) (j : Fin m)
include hC

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] [T2Space W] in
/-- On each ray the exit time changes its sign once below the height. -/
theorem radius_spec (hu : q.1 ≠ 0) (hw : ‖q.2‖ ≤ δ) :
    columnRadius φ Φ c ε (B j) ρ q ∈ Ioo ρ⁻¹ ρ ∧
      sideTime φ Φ c ε (B j) (rayPoint (columnRadius φ Φ c ε (B j) ρ q) q) = 0 ∧
      ∀ t ∈ Ioc 0 ρ,
        (0 ≤ sideTime φ Φ c ε (B j) (rayPoint t q) ↔ columnRadius φ Φ c ε (B j) ρ q ≤ t) ∧
        (0 < sideTime φ Φ c ε (B j) (rayPoint t q) ↔ columnRadius φ Φ c ε (B j) ρ q < t) := by
  set g := fun t => sideTime φ Φ c ε (B j) (rayPoint t q)
  have hρ : 0 < ρ := zero_lt_one.trans_le hC.one_le
  have hne : ∀ t : ℝ, 0 < t → (rayPoint t q).1 ≠ 0 := fun t ht => by
    rw [← norm_pos_iff, norm_rayPoint ht.le hu]
    exact ht
  have hg : ∀ t ∈ Ioc 0 ρ, ∃ d > 0, HasDerivAt g d t := fun t ht => by
    have hle : ‖(rayPoint t q).1‖ ≤ ρ := by rw [norm_rayPoint ht.1.le hu]; exact ht.2
    refine ⟨_, ?_, HasFDerivAt.comp_hasDerivAt t (l := sideTime φ Φ c ε (B j))
      (f := fun s => rayPoint s q)
      ((hC.smooth j _ (hne t ht.1) hle hw).differentiableAt (by simp)).hasFDerivAt
      (((hasDerivAt_id t).smul_const (‖q.1‖⁻¹ • q.1)).prodMk (hasDerivAt_const t q.2))⟩
    have he : ((1 : ℝ) • ‖q.1‖⁻¹ • q.1, (0 : ℂ)) =
        t⁻¹ • (((rayPoint t q).1, 0) : ℂ × ℂ) := by
      rw [rayPoint, Prod.smul_mk, smul_zero, inv_smul_smul₀ ht.1.ne', one_smul]
    rw [he, map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.2 ht.1) (hC.radial j _ (hne t ht.1) hle hw)
  have hcont : ContinuousOn g (Ioc 0 ρ) := fun t ht =>
    (hg t ht).elim fun d hd => hd.2.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Ioc 0 ρ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) hcont fun t ht => ?_
    rw [interior_Ioc] at ht
    obtain ⟨d, hd, hder⟩ := hg t ⟨ht.1, ht.2.le⟩
    rwa [hder.deriv]
  have hinv : ρ⁻¹ ≤ ρ := (inv_le_one_of_one_le₀ hC.one_le).trans hC.one_le
  have hsub : Icc ρ⁻¹ ρ ⊆ Ioc 0 ρ := fun t ht => ⟨(inv_pos.2 hρ).trans_le ht.1, ht.2⟩
  have hneg : g ρ⁻¹ < 0 := hC.neg_of_le j _ (hne _ (inv_pos.2 hρ))
    (norm_rayPoint (inv_pos.2 hρ).le hu).le hw
  have hpos : 0 < g ρ := hC.pos_of_le j _ (norm_rayPoint hρ.le hu).ge
    (by rw [norm_rayPoint hρ.le hu]; exact mul_le_mul_of_nonneg_left hw hρ.le)
  obtain ⟨t₀, ht₀, h0⟩ := intermediate_value_Ioo hinv (hcont.mono hsub) ⟨hneg, hpos⟩
  have ht₀' : t₀ ∈ Ioc 0 ρ := hsub (Ioo_subset_Icc_self ht₀)
  have hR : columnRadius φ Φ c ε (B j) ρ q = t₀ := by
    have hset : {t | t ∈ Icc ρ⁻¹ ρ ∧ 0 ≤ g t} = Icc t₀ ρ := by
      ext t
      refine ⟨fun ht => ⟨?_, ht.1.2⟩, fun ht => ⟨⟨ht₀.1.le.trans ht.1, ht.2⟩, ?_⟩⟩
      · exact (hmono.le_iff_le ht₀' (hsub ht.1)).1 (h0 ▸ ht.2)
      · exact h0 ▸ (hmono.le_iff_le ht₀' ⟨ht₀'.1.trans_le ht.1, ht.2⟩).2 ht.1
    rw [show columnRadius φ Φ c ε (B j) ρ q = sInf {t | t ∈ Icc ρ⁻¹ ρ ∧ 0 ≤ g t} from rfl, hset,
      csInf_Icc ht₀.2.le]
  rw [hR]
  exact ⟨ht₀, h0, fun t ht => ⟨h0 ▸ hmono.le_iff_le ht₀' ht, h0 ▸ hmono.lt_iff_lt ht₀' ht⟩⟩

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] [T2Space W] in
/-- The radius is continuous on the closed column. -/
theorem continuousWithinAt_columnRadius (hu : q.1 ≠ 0) (hw : ‖q.2‖ ≤ δ) :
    ContinuousWithinAt (columnRadius φ Φ c ε (B j) ρ) {x | x.1 ≠ 0 ∧ ‖x.2‖ ≤ δ} q := by
  obtain ⟨h1, -, h3⟩ := hC.radius_spec j hu hw
  have hρ : 0 < ρ := zero_lt_one.trans_le hC.one_le
  have hev : ∀ t, t ∈ Ioc 0 ρ →
      ContinuousAt (fun x => sideTime φ Φ c ε (B j) (rayPoint t x)) q := by
    intro t ht
    refine ContinuousAt.comp (g := sideTime φ Φ c ε (B j)) (f := fun x => rayPoint t x)
      (hC.smooth j (rayPoint t q) ?_ ?_ hw).continuousAt
      ((contDiffAt_rayPoint t hu).continuousAt.comp (f := fun x => (t, x))
        (continuousAt_const.prodMk continuousAt_id))
    · rw [← norm_pos_iff, norm_rayPoint ht.1.le hu]
      exact ht.1
    · rw [norm_rayPoint ht.1.le hu]
      exact ht.2
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_or_gt t 0 with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (h0.trans_lt (inv_pos.2 hρ)).trans (hC.radius_spec j hx.1 hx.2).1.1
    · have htI : t ∈ Ioc 0 ρ := ⟨h0, (ht.trans h1.2).le⟩
      have hlt : sideTime φ Φ c ε (B j) (rayPoint t q) < 0 :=
        not_le.1 fun hle => ((h3 t htI).1.1 hle).not_gt ht
      filter_upwards [nhdsWithin_le_nhds ((hev t htI).eventually (eventually_lt_nhds hlt)),
        self_mem_nhdsWithin] with x hx hxS
      exact lt_of_not_ge fun hle => hx.not_ge (((hC.radius_spec j hxS.1 hxS.2).2.2 t htI).1.2 hle)
  · rcases lt_or_ge ρ t with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hC.radius_spec j hx.1 hx.2).1.2.trans h0
    · have htI : t ∈ Ioc 0 ρ := ⟨(inv_pos.2 hρ).trans (h1.1.trans ht), h0⟩
      filter_upwards [nhdsWithin_le_nhds ((hev t htI).eventually
        (eventually_gt_nhds ((h3 t htI).2.2 ht))), self_mem_nhdsWithin] with x hx hxS
      exact ((hC.radius_spec j hxS.1 hxS.2).2.2 t htI).2.1 hx

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] [T2Space W] in
/-- The radius is smooth inside the column. -/
theorem contDiffAt_columnRadius (hu : q.1 ≠ 0) (hw : ‖q.2‖ < δ) :
    ContDiffAt ℝ ∞ (columnRadius φ Φ c ε (B j) ρ) q := by
  obtain ⟨h1, h2, -⟩ := hC.radius_spec j hu hw.le
  set R := columnRadius φ Φ c ε (B j) ρ
  have hR : 0 < R q := (inv_pos.2 (zero_lt_one.trans_le hC.one_le)).trans h1.1
  have hne : (rayPoint (R q) q).1 ≠ 0 := by
    rw [← norm_pos_iff, norm_rayPoint hR.le hu]
    exact hR
  have hle : ‖(rayPoint (R q) q).1‖ ≤ ρ := by rw [norm_rayPoint hR.le hu]; exact h1.2.le
  have hd : HasDerivAt (fun t => sideTime φ Φ c ε (B j) (rayPoint t q))
      (fderiv ℝ (sideTime φ Φ c ε (B j)) (rayPoint (R q) q)
        ((1 : ℝ) • ‖q.1‖⁻¹ • q.1, 0)) (R q) :=
    HasFDerivAt.comp_hasDerivAt (R q) (l := sideTime φ Φ c ε (B j)) (f := fun s => rayPoint s q)
      ((hC.smooth j _ hne hle hw.le).differentiableAt (by simp)).hasFDerivAt
      (((hasDerivAt_id _).smul_const (‖q.1‖⁻¹ • q.1)).prodMk (hasDerivAt_const _ q.2))
  have hnhds : {x : ℂ × ℂ | x.1 ≠ 0 ∧ ‖x.2‖ ≤ δ} ∈ 𝓝 q := by
    filter_upwards [continuousAt_fst.eventually (isOpen_ne.mem_nhds hu),
      (continuous_snd.norm.tendsto q).eventually (eventually_lt_nhds hw)] with x h1' h2'
    exact ⟨h1', h2'.le⟩
  refine contMDiffAt_iff_contDiffAt.1 (Manifold.contMDiffAt_root
    (F := fun t x => sideTime φ Φ c ε (B j) (rayPoint t x)) ?_ hd ?_
    ((hC.continuousWithinAt_columnRadius j hu hw.le).continuousAt hnhds) ?_)
  · exact ContMDiffAt.comp (R q, q) (f := fun x : ℝ × ℂ × ℂ => x)
      (((hC.smooth j _ hne hle hw.le).comp (R q, q) (f := fun x : ℝ × ℂ × ℂ => rayPoint x.1 x.2)
        (contDiffAt_rayPoint (R q) hu)).contMDiffAt)
      (contMDiffAt_fst.prodMk_space contMDiffAt_snd)
  · have he : ((1 : ℝ) • ‖q.1‖⁻¹ • q.1, (0 : ℂ)) =
        (R q)⁻¹ • (((rayPoint (R q) q).1, 0) : ℂ × ℂ) := by
      rw [rayPoint, Prod.smul_mk, smul_zero, inv_smul_smul₀ hR.ne', one_smul]
    rw [he, map_smul, smul_eq_mul]
    exact (mul_pos (inv_pos.2 hR) (hC.radial j _ hne hle hw.le)).ne'
  · filter_upwards [hnhds] with x hx
    exact (hC.radius_spec j hx.1 hx.2).2.1

end IsColumns

end Kirby

end
