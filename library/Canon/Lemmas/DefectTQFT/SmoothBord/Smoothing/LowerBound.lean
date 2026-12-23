import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedCoordinates
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Global

/-!
# The growth of smoothed coordinates on compact sets

In the directions of the large barycentric coordinates smoothed coordinates grow, by definition.
Near each point, and so on a compact set, their growth has a positive lower bound.

## Main results

* `TriangulationB.IsOfClass.exists_forall_le_deriv`: the lower bound on compact sets.
* `TriangulationB.IsOfClass.eventually_isSmoothedAt`: a function that smooths the coordinates at a
  point smooths them near the point.
-/

open Set Filter Topology Metric AbstractSimplicialComplex
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {x : M} {c : Fin T.numVertices → ℝ}
  {γ : ℝ → M} {l : M → Fin T.numVertices → ℝ}

/-- The derivative of a combination of functions along a curve. -/
theorem hasDerivAt_sum_mul {d : Fin T.numVertices → ℝ} (h : HasDerivAt (fun a => l (γ a)) d 0) :
    HasDerivAt (fun a => ∑ v, c v * l (γ a) v) (∑ v, c v * d v) 0 :=
  HasDerivAt.fun_sum fun v _ => (hasDerivAt_pi.1 h v).const_mul (c v)

/-- A bound on the scalar product by the maximum norms. -/
theorem abs_sum_mul_le {N : ℕ} (c d : Fin N → ℝ) : |∑ v, c v * d v| ≤ N * (‖c‖ * ‖d‖) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖c‖ * ‖d‖)
    fun v _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact mul_le_mul (norm_le_pi_norm c v) (norm_le_pi_norm d v) (abs_nonneg _) (norm_nonneg _)

variable [ChartedSpace H M] [IsManifold I 1 M]

/-- The growth of smoothed coordinates in the directions of the large coordinates is bounded below
near each point. -/
theorem IsOfClass.exists_eventually_le_deriv (hT : T.IsOfClass I 1) {ε : ℝ} (hε : 0 < ε)
    (hl : ContMDiffAt I 𝓘(ℝ, Fin T.numVertices → ℝ) 1 l x) (hlx : T.IsSmoothedAt ε l x) :
    ∃ κ > 0, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin T.numVertices → ℝ) 1 l y →
      ∀ c : Fin T.numVertices → ℝ, ∑ v, c v = 0 → (∀ v, c v ≠ 0 → ε ≤ coordinates T y v) →
      ∀ γ : ℝ → M, (∀ᶠ a in 𝓝 0, coordinates T (γ a) = coordinates T y + a • c) →
        κ * ‖c‖ ^ 2 ≤ deriv (fun a => ∑ v, c v * l (γ a) v) 0 := by
  obtain ⟨L, hL⟩ := hT.exists_forall_eventually_norm_sub_le hl
  -- the directions at `x`
  let S : Set (Fin T.numVertices → ℝ) :=
    {c | ∑ v, c v = 0 ∧ ∀ v, coordinates T x v < ε → c v = 0}
  have hScl : IsClosed S := by
    have : S = {c | ∑ v, c v = 0} ∩ ⋂ v, ⋂ _ : coordinates T x v < ε, {c | c v = 0} := by
      ext
      simp [S]
    rw [this]
    exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun v =>
      isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const)
  have hS0 : ∀ c ∈ S, ∀ v, coordinates T x v = 0 → c v = 0 := fun c hc v hv =>
    hc.2 v (by rwa [hv])
  have hpos : ∀ c ∈ sphere (0 : Fin T.numVertices → ℝ) 1 ∩ S, 0 < ∑ v, c v * L c v := by
    rintro c ⟨hc1, hc⟩
    obtain ⟨γ, hγ⟩ := exists_curve (hS0 c hc) hc.1
    have := hlx.deriv_pos c (by rintro rfl; simp at hc1) hc.1
      (fun v hv => not_lt.1 fun h => hv (hc.2 v h)) γ hγ
    rwa [(hasDerivAt_sum_mul (hasDerivAt_of_forall_eventually hL (hS0 c hc) hγ)).deriv] at this
  obtain ⟨κ, hκ, hκS⟩ := ((isCompact_sphere (0 : Fin T.numVertices → ℝ) 1).inter_right
    hScl).exists_forall_le' (f := fun c => ∑ v, c v * L c v) (by fun_prop) hpos
  have hκS' : ∀ c ∈ S, κ * ‖c‖ ^ 2 ≤ ∑ v, c v * L c v := fun c hc => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    have hn : 0 < ‖c‖ := norm_pos_iff.2 hc0
    have h1 := hκS (‖c‖⁻¹ • c) ⟨by simp [norm_smul, hn.ne'], by simp [← Finset.mul_sum, hc.1],
      fun v hv => by simp [hc.2 v hv]⟩
    have h2 : ∑ v, (‖c‖⁻¹ • c) v * L (‖c‖⁻¹ • c) v = (‖c‖ ^ 2)⁻¹ * ∑ v, c v * L c v := by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h2, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
    exact h1
  obtain ⟨η, hη, hηκ⟩ : ∃ η > 0, T.numVertices * η ≤ κ / 2 :=
    ⟨κ / 2 / (T.numVertices + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith⟩
  have hW := hL η hη
  rw [nhds_prod_eq, eventually_prod_self_iff'] at hW
  obtain ⟨W, hW, hWL⟩ := hW
  have hnear : ∀ᶠ y in 𝓝 x, ∀ v, coordinates T x v < ε → coordinates T y v < ε :=
    eventually_all.2 fun v => by
      by_cases hv : coordinates T x v < ε
      · exact ((((continuous_apply v).comp continuous_coordinates).tendsto x).eventually_lt_const
          hv).mono fun y hy _ => hy
      · exact Eventually.of_forall fun _ h => absurd h hv
  refine ⟨κ / 2, half_pos hκ, ?_⟩
  filter_upwards [interior_mem_nhds.2 hW, hnear] with y hy hy' hly c h1 h2 γ hγ
  have hcS : c ∈ S := ⟨h1, fun v hv => by
    by_contra h
    exact absurd (hy' v hv) (not_lt.2 (h2 v h))⟩
  have hcy : ∀ v, coordinates T y v = 0 → c v = 0 := fun v hv => by
    by_contra h
    exact absurd (h2 v h) (by rw [hv]; exact not_le.2 hε)
  obtain ⟨L', hL'⟩ := hT.exists_forall_eventually_norm_sub_le hly
  have hd := hasDerivAt_of_forall_eventually hL' hcy hγ
  have hyW := mem_interior_iff_mem_nhds.1 hy
  have h3 : ‖L' c - L c‖ ≤ η * ‖c‖ := by
    refine norm_sub_le_of_eventually hη.le hγ hd ?_
    filter_upwards [hγ, (tendsto_of_eventually_coordinates hγ) hyW] with a ha haW
    have := hWL _ haW _ (mem_of_mem_nhds hyW) fun v hv => by simp [ha, hS0 c hcS v hv]
    rwa [ha, add_sub_cancel_left, map_smul] at this
  rw [(hasDerivAt_sum_mul hd).deriv]
  have h4 := hκS' c hcS
  have h5 := (abs_le.1 (abs_sum_mul_le c (L' c - L c))).1
  have h6 : ∑ v, c v * (L' c - L c) v = ∑ v, c v * L' c v - ∑ v, c v * L c v := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [h6] at h5
  have h7 : (T.numVertices : ℝ) * (‖c‖ * ‖L' c - L c‖) ≤ κ / 2 * ‖c‖ ^ 2 := by
    calc (T.numVertices : ℝ) * (‖c‖ * ‖L' c - L c‖)
        ≤ T.numVertices * (‖c‖ * (η * ‖c‖)) := by gcongr
      _ = T.numVertices * η * ‖c‖ ^ 2 := by ring
      _ ≤ κ / 2 * ‖c‖ ^ 2 := by gcongr
  linarith

/-- The growth of smoothed coordinates in the directions of the large coordinates is bounded below
on compact sets. -/
theorem IsOfClass.exists_forall_le_deriv (hT : T.IsOfClass I 1) {R : Set M} (hR : IsCompact R)
    {ε : ℝ} (hε : 0 < ε) (hl : ∀ x ∈ R, ContMDiffAt I 𝓘(ℝ, Fin T.numVertices → ℝ) 1 l x)
    (hlR : ∀ x ∈ R, T.IsSmoothedAt ε l x) :
    ∃ κ > 0, ∀ x ∈ R, ∀ c : Fin T.numVertices → ℝ, ∑ v, c v = 0 →
      (∀ v, c v ≠ 0 → ε ≤ coordinates T x v) → ∀ γ : ℝ → M,
      (∀ᶠ a in 𝓝 0, coordinates T (γ a) = coordinates T x + a • c) →
        κ * ‖c‖ ^ 2 ≤ deriv (fun a => ∑ v, c v * l (γ a) v) 0 := by
  refine hR.induction_on ⟨1, one_pos, by simp⟩ ?_ ?_ fun x hx => ?_
  · exact fun s t hst ⟨κ, hκ, h⟩ => ⟨κ, hκ, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨κ, hκ, h⟩ ⟨κ', hκ', h'⟩
    refine ⟨min κ κ', lt_min hκ hκ', fun x hx c h1 h2 γ hγ => ?_⟩
    rcases hx with hx | hx
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (h x hx c h1 h2 γ hγ)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (h' x hx c h1 h2 γ hγ)
  · obtain ⟨κ, hκ, h⟩ := hT.exists_eventually_le_deriv hε (hl x hx) (hlR x hx)
    exact ⟨_, inter_mem_nhdsWithin R h, κ, hκ, fun y hy => hy.2 (hl y hy.1)⟩

/-- A function that smooths the coordinates at a point smooths them near the point. -/
theorem IsOfClass.eventually_isSmoothedAt (hT : T.IsOfClass I 1) {ε : ℝ} (hε : 0 < ε)
    (hl : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, Fin T.numVertices → ℝ) 1 l y)
    (hlx : T.IsSmoothedAt ε l x) : ∀ᶠ y in 𝓝 x, T.IsSmoothedAt ε l y := by
  obtain ⟨κ, hκ, h⟩ := hT.exists_eventually_le_deriv hε hl.self_of_nhds hlx
  filter_upwards [h, hl, ((hl.self_of_nhds.continuousAt.sub
    continuous_coordinates.continuousAt).norm.eventually_lt_const hlx.norm_sub_lt)]
    with y hy hly hlt
  exact ⟨hlt, fun c hc h1 h2 γ hγ => (by positivity [norm_pos_iff.2 hc] : 0 < κ * ‖c‖ ^ 2).trans_le
    (hy hly c h1 h2 γ hγ)⟩

end TriangulationB
