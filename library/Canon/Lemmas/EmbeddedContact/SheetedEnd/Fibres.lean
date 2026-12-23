/-
The values of a curve with multiplicities over one point of the base of a fibred tube.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Branches

/-!
# Fibres

A holomorphic curve that stays near the cylinder over a closed orbit meets each plane across it in
finitely many points: a branch in such a plane would fill it.

## Main definitions

* `EmbeddedContact.Ends.fibre μ r x`: the values of a curve over a point of the base.
* `EmbeddedContact.Ends.IsSheetsAt K A x f`: the values are those of smooth functions.

## Main results

* `EmbeddedContact.Ends.IsFibredTube.eventually_ne`: no branch lies in a plane.
* `EmbeddedContact.Ends.IsFibredTube.finite_fibre`: the values over a point are finitely many.
* `EmbeddedContact.Ends.IsFibredTube.exists_isSheetsAt`: the sheets near a point.
-/

open Complex Filter Topology Function Metric Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {μ : ℝ × ℝ × ℂ → ℕ} {p : ℝ × ℝ × ℂ} {n : ℕ}
  {f : Fin n → ℂ → ℝ × ℝ × ℂ} {k : Fin n → ℕ}

namespace IsBranches

/-- Each branch is injective near the point. -/
theorem injOn (h : IsBranches K μ p f k) (j : Fin n) : ∃ N ∈ 𝓝 (0 : ℂ), InjOn (f j) N := by
  obtain ⟨N, hN, h1⟩ := h.exists_injOn
  refine ⟨_, inter_mem hN (h.apply_ne j), fun z hz w hw hzw => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · by_contra hw0
    exact (hw.2 (Ne.symm hw0)).1 (by rw [← hzw, h.apply_zero])
  · have hw0 : w ≠ 0 := fun hw0 => (hz.2 hz0).1 (by rw [hzw, hw0, h.apply_zero])
    exact congrArg Prod.snd (h1 (x₁ := (j, z)) ⟨hz.1, hz0⟩ (x₂ := (j, w)) ⟨hw.1, hw0⟩ hzw)

/-- The branches lie on the curve. -/
theorem eventually_ne_zero (h : IsBranches K μ p f k) (j : Fin n) :
    ∀ᶠ ζ in 𝓝 (0 : ℂ), μ (f j ζ) ≠ 0 := by
  filter_upwards [h.apply_ne j] with ζ hζ
  rcases eq_or_ne ζ 0 with rfl | h0
  · rw [h.apply_zero, h.apply_eq]
    exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ j, h.pos j⟩).ne'
  · rw [(hζ h0).2]
    exact (h.pos j).ne'

/-- A branch lies in the plane across the cylinder or leaves it at once. -/
theorem eventually_eq_or_ne (h : IsBranches K μ p f k) (hK : IsFibredTube K) (j : Fin n) :
    (∀ᶠ ζ in 𝓝 (0 : ℂ), ((f j ζ).1, (f j ζ).2.1) = (p.1, p.2.1)) ∨
      ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → ((f j ζ).1, (f j ζ).2.1) ≠ (p.1, p.2.1) := by
  rcases CauchyTransform.eventually_eq_or_eventually_ne
    (hK.isCurveAt (h.contDiffAt j) (h.equation j)) with h1 | h1
  · refine Or.inl (h1.mono fun ζ hζ => ?_)
    have h2 := equivRealProdCLM.symm.injective hζ
    rwa [h.apply_zero] at h2
  · refine Or.inr ((eventually_nhdsWithin_iff.1 h1).mono fun ζ hζ h0 h2 => hζ h0 ?_)
    rw [h2, h.apply_zero]

/-- **A branch in a plane** across the cylinder contains a neighbourhood in it. -/
theorem mem_nhds_of_eventually_eq (h : IsBranches K μ p f k) (hK : IsFibredTube K) {j : Fin n}
    (hj : ∀ᶠ ζ in 𝓝 (0 : ℂ), ((f j ζ).1, (f j ζ).2.1) = (p.1, p.2.1)) :
    {z | μ (p.1, p.2.1, z) ≠ 0} ∈ 𝓝 p.2.2 := by
  let g (ζ : ℂ) : ℂ := (f j ζ).2.2
  have hf : ∀ᶠ ζ in 𝓝 (0 : ℂ), f j ζ = (p.1, p.2.1, g ζ) := hj.mono fun ζ hζ => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hζ
    exact Prod.ext h1 (Prod.ext h2 rfl)
  have hg : CauchyTransform.IsCurveAt (fun _ => ContinuousLinearMap.mul ℝ ℂ I) g 0 := {
    smooth := (h.contDiffAt j).self_of_nhds.snd.snd.of_le ENat.LEInfty.out
    field := contDiffAt_const
    sq := .of_forall fun _ a => by simp [← mul_assoc]
    positive := fun a ha => by
      have h1 : (starRingEnd ℂ) a * (I * a) = normSq a * I := by
        rw [normSq_eq_conj_mul_self]
        ring
      simpa [h1] using ha
    equation := by
      filter_upwards [h.contDiffAt j, h.equation j, hf.eventually_nhds] with ζ h1 h2 h3
      have h4 := (h1.differentiableAt (by simp)).hasFDerivAt
      have h5 (v : ℂ) : fderiv ℝ (f j) ζ v = (0, 0, fderiv ℝ g ζ v) := by
        have h6 : HasFDerivAt (f j) _ ζ := ((hasFDerivAt_const p.1 ζ).prodMk
          ((hasFDerivAt_const p.2.1 ζ).prodMk h4.snd.snd)).congr_of_eventuallyEq h3
        rw [h6.fderiv, h4.snd.snd.fderiv]
        rfl
      rw [h5, h5, hK.apply_fibre] at h2
      exact congrArg (fun q : ℝ × ℝ × ℂ => q.2.2) h2 }
  have h1 := CauchyTransform.image_mem_nhds hg (fun h2 => ?_)
    (hf.and (h.eventually_ne_zero j))
  · rw [show g 0 = p.2.2 by simp only [g, h.apply_zero]] at h1
    refine mem_of_superset h1 ?_
    rintro _ ⟨ζ, ⟨h2, h3⟩, rfl⟩
    rwa [h2] at h3
  · have h3 : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), False := by
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [h2, hf, h.apply_ne j] with ζ h4 h5 h6 h7
      refine (h6 h7).1 ?_
      rw [h5, h4]
      simp only [g, h.apply_zero]
    exact h3.exists.choose_spec

/-- If no branch lies in the plane across the cylinder, the curve meets it in isolated points. -/
theorem eventually_eq_of_ne_zero (h : IsBranches K μ p f k)
    (hv : ∀ j, ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → ((f j ζ).1, (f j ζ).2.1) ≠ (p.1, p.2.1)) :
    ∀ᶠ z in 𝓝 p.2.2, μ (p.1, p.2.1, z) ≠ 0 → z = p.2.2 := by
  have h1 : Tendsto (fun z : ℂ => (p.1, p.2.1, z)) (𝓝 p.2.2) (𝓝 p) :=
    (Continuous.prodMk_right _).comp (Continuous.prodMk_right _) |>.tendsto _
  filter_upwards [h1.eventually (h.eventually_exists _ (eventually_all.2 hv))] with z h2 h3
  obtain ⟨j, ζ, h4, h5⟩ := h2 h3
  rcases eq_or_ne ζ 0 with rfl | h6
  · rw [h.apply_zero] at h5
    rw [h5]
  · exact absurd (by rw [h5]) (h4 j h6)

end IsBranches

/-- The values of the curve with multiplicity `μ` over the point `x` of the base. -/
def fibre (μ : ℝ × ℝ × ℂ → ℕ) (r : ℝ) (x : ℝ × ℝ) : Set ℂ := {z | ‖z‖ < r ∧ μ (x.1, x.2, z) ≠ 0}

/-- Near the point `x` of the base the sets `A` are the values of the smooth functions `f`, which
are different and whose graphs have complex tangent planes at `x`. -/
structure IsSheetsAt (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (A : ℝ × ℝ → Set ℂ) (x : ℝ × ℝ)
    {ι : Type*} (f : ι → ℝ × ℝ → ℂ) : Prop where
  injective : Injective fun i => f i x
  contDiffAt (i : ι) : ContDiffAt ℝ ∞ (f i) x
  isComplexSlope (i : ι) : IsComplexSlope K (x.2, f i x) (fderiv ℝ (f i) x)
  eventually_eq : ∀ᶠ x' in 𝓝 x, A x' = range fun i => f i x'

variable {x₀ : ℝ × ℝ} {r : ℝ}

/-- **No branch lies in a plane** across the cylinder, for a curve that does not fill this plane. -/
theorem IsFibredTube.eventually_ne (hK : IsFibredTube K)
    (hb : ∀ z, ‖z‖ < r → ∃ (n : ℕ) (f : Fin n → ℂ → ℝ × ℝ × ℂ) (k : Fin n → ℕ),
      IsBranches K μ (x₀.1, x₀.2, z) f k)
    (h0 : ∀ z ∈ fibre μ r x₀, ‖z‖ ≤ r / 2) {z₀ : ℂ} (hz : ‖z₀‖ < r)
    (h : IsBranches K μ (x₀.1, x₀.2, z₀) f k) (j : Fin n) :
    ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → ((f j ζ).1, (f j ζ).2.1) ≠ x₀ := by
  refine (h.eventually_eq_or_ne hK j).resolve_left fun hj => ?_
  set G : Set ℂ := interior {z | μ (x₀.1, x₀.2, z) ≠ 0} with hG
  have hr : 0 < r := (norm_nonneg _).trans_lt hz
  have h1 : ball (0 : ℂ) r ⊆ G := by
    refine (convex_ball (0 : ℂ) r).isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨z₀, mem_ball_zero_iff.2 hz, mem_interior_iff_mem_nhds.2 (h.mem_nhds_of_eventually_eq hK hj)⟩
        fun z₁ hz₁ => ?_
    obtain ⟨n', f', k', h2⟩ := hb z₁ (mem_ball_zero_iff.1 hz₁.2)
    by_contra h3
    have h4 := h2.eventually_eq_of_ne_zero fun i => (h2.eventually_eq_or_ne hK i).resolve_left
      fun h5 => h3 (mem_interior_iff_mem_nhds.2 (h2.mem_nhds_of_eventually_eq hK h5))
    obtain ⟨z, hz1, hz2⟩ := ((mem_closure_iff_frequently.1 hz₁.1).and_eventually h4).exists
    obtain rfl : z = z₁ := hz2 (interior_subset hz1)
    exact h3 hz1
  have h2 : ‖((3 / 4 * r : ℝ) : ℂ)‖ = 3 / 4 * r := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have h3 : ‖((3 / 4 * r : ℝ) : ℂ)‖ < r := by linarith
  linarith [h0 _ ⟨h3, interior_subset (h1 (mem_ball_zero_iff.2 h3))⟩]

/-- Off the curve the multiplicity vanishes nearby. -/
theorem IsBranches.eventually_eq_zero (h : IsBranches K μ p f k) (h0 : μ p = 0) :
    ∀ᶠ q in 𝓝 p, μ q = 0 := by
  filter_upwards [h.eventually_exists univ univ_mem] with q hq
  by_contra h1
  obtain ⟨j, -⟩ := hq h1
  have h2 := (h.eventually_ne_zero j).self_of_nhds
  exact h2 (by rw [h.apply_zero, h0])

/-- **The values over a point** are finitely many. -/
theorem IsFibredTube.finite_fibre (hK : IsFibredTube K)
    (hb : ∀ z, ‖z‖ < r → ∃ (n : ℕ) (f : Fin n → ℂ → ℝ × ℝ × ℂ) (k : Fin n → ℕ),
      IsBranches K μ (x₀.1, x₀.2, z) f k)
    (h0 : ∀ z ∈ fibre μ r x₀, ‖z‖ ≤ r / 2) : (fibre μ r x₀).Finite := by
  by_contra h1
  obtain ⟨z, hz, h2⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h1
    (isCompact_closedBall (0 : ℂ) (r / 2)) fun z hz => mem_closedBall_zero_iff.2 (h0 z hz)
  obtain ⟨w, hw⟩ := Set.Infinite.nonempty h1
  have hzr : ‖z‖ < r := by linarith [mem_closedBall_zero_iff.1 hz, (norm_nonneg w).trans_lt hw.1]
  obtain ⟨n, f, k, h3⟩ := hb z hzr
  obtain ⟨y, ⟨h4, h5⟩, h6⟩ := ((accPt_iff_frequently.1 h2).and_eventually
    (h3.eventually_eq_of_ne_zero (hK.eventually_ne hb h0 hzr h3))).exists
  exact h4 (h6 h5.2)

/-- **Near a point of the base** the curve is near its values over this point. -/
theorem eventually_exists_of_fibre
    (hb : ∀ z, ‖z‖ < r → ∃ (n : ℕ) (f : Fin n → ℂ → ℝ × ℝ × ℂ) (k : Fin n → ℕ),
      IsBranches K μ (x₀.1, x₀.2, z) f k)
    (h0 : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ fibre μ r x, ‖z‖ ≤ r / 2) {P : ℝ × ℝ × ℂ → Prop}
    (hP : ∀ z ∈ fibre μ r x₀, ∀ᶠ q in 𝓝 (x₀.1, x₀.2, z), μ q ≠ 0 → P q) :
    ∀ᶠ x in 𝓝 x₀, ∀ z ∈ fibre μ r x, P (x.1, x.2, z) := by
  rcases le_or_gt r 0 with hr | hr
  · exact .of_forall fun x z hz => absurd hz.1 (not_lt.2 (hr.trans (norm_nonneg z)))
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ closedBall (0 : ℂ) (r / 2), μ (x.1, x.2, z) ≠ 0 →
      P (x.1, x.2, z) := by
    refine (isCompact_closedBall (0 : ℂ) (r / 2)).eventually_forall_of_forall_eventually
      (P := fun (x : ℝ × ℝ) z => μ (x.1, x.2, z) ≠ 0 → P (x.1, x.2, z)) fun z hz => ?_
    have h2 : ‖z‖ < r := by linarith [mem_closedBall_zero_iff.1 hz]
    have h3 : Tendsto (fun q : (ℝ × ℝ) × ℂ => (q.1.1, q.1.2, q.2)) (𝓝 (x₀, z))
        (𝓝 (x₀.1, x₀.2, z)) := by
      have h4 : Continuous fun q : (ℝ × ℝ) × ℂ => (q.1.1, q.1.2, q.2) := by fun_prop
      exact h4.tendsto _
    refine h3.eventually (p := fun q => μ q ≠ 0 → P q) ?_
    rcases eq_or_ne (μ (x₀.1, x₀.2, z)) 0 with h4 | h4
    · obtain ⟨n, f, k, h5⟩ := hb z h2
      exact (h5.eventually_eq_zero h4).mono fun q h6 h7 => absurd h6 h7
    · exact hP z ⟨h2, h4⟩
  filter_upwards [h1, h0] with x h2 h3 z hz
  exact h2 z (mem_closedBall_zero_iff.2 (h3 z hz)) hz.2

/-- **The sheets** of a curve over the neighbourhood of a point of the base. -/
theorem IsFibredTube.exists_isSheetsAt (hK : IsFibredTube K)
    (hb : ∀ z, ‖z‖ < r → ∃ (n : ℕ) (f : Fin n → ℂ → ℝ × ℝ × ℂ) (k : Fin n → ℕ),
      IsBranches K μ (x₀.1, x₀.2, z) f k)
    (h0 : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ fibre μ r x, ‖z‖ ≤ r / 2) :
    ∃ (l : ℕ) (B : ℝ), (fibre μ r x₀).ncard ≤ l ∧ (fibre μ r x₀ = ∅ → l = 0) ∧
      ((fibre μ r x₀).ncard = l → ∀ z ∈ fibre μ r x₀, ∀ᶠ q in 𝓝 (x₀.1, x₀.2, z),
        μ q ≠ 0 → μ q = μ (x₀.1, x₀.2, z)) ∧
      ∀ᶠ x in 𝓝 x₀, x ≠ x₀ ∨ (fibre μ r x₀).ncard = l → ∃ f : Fin l → ℝ × ℝ → ℂ,
        IsSheetsAt K (fibre μ r) x f ∧
          (x ≠ x₀ → ∀ i, ‖fderiv ℝ (f i) x‖ ≤ B * ‖x - x₀‖ ^ ((l : ℝ)⁻¹ - 1)) := by
  have h0' := h0.self_of_nhds
  have hF := hK.finite_fibre hb h0'
  have := hF.fintype
  choose n f k hf using fun z : fibre μ r x₀ => hb z z.2.1
  have hn (z : fibre μ r x₀) : 0 < n z := by
    refine Nat.pos_of_ne_zero fun h => z.2.2 ?_
    have : IsEmpty (Fin (n z)) := by rw [h]; infer_instance
    rw [(hf z).apply_eq, Finset.univ_eq_empty, Finset.sum_empty]
  let φ (b : Σ z, Fin (n z)) : ℂ → ℝ × ℝ × ℂ := f b.1 b.2
  have hφ0 (b : Σ z, Fin (n z)) : φ b 0 = (x₀.1, x₀.2, b.1.1) := (hf b.1).apply_zero b.2
  have hv (b : Σ z, Fin (n z)) : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → ((φ b ζ).1, (φ b ζ).2.1) ≠ x₀ :=
    hK.eventually_ne hb h0' b.1.2.1 (hf b.1) b.2
  choose N hN hNi using fun b : Σ z, Fin (n z) => (hf b.1).injOn b.2
  choose l B hl hB using fun b : Σ z, Fin (n z) =>
    hK.exists_localSheets ((hf b.1).contDiffAt b.2) ((hf b.1).equation b.2)
      (x₀ := x₀) (by rw [(hf b.1).apply_zero]) (hN b) (hNi b)
      ((eventually_nhdsWithin_iff (s := {0}ᶜ).2 (hv b)).frequently.filter_mono nhdsWithin_le_nhds)
  -- disjoint neighbourhoods of the points of the curve
  obtain ⟨W, hW, hWd⟩ := hF.t2_separation
  choose N' hN' hNi' using fun z : fibre μ r x₀ => (hf z).exists_injOn
  have hc (b : Σ z, Fin (n z)) : ContinuousAt (φ b) 0 :=
    ((hf b.1).contDiffAt b.2).self_of_nhds.continuousAt
  have hU (b : Σ z, Fin (n z)) : ∀ᶠ ζ in 𝓝 (0 : ℂ), (φ b ζ).2.2 ∈ W b.1 ∧ ‖(φ b ζ).2.2‖ < r ∧
      μ (φ b ζ) ≠ 0 ∧ ζ ∈ N' b.1 :=
    ((hc b).snd.snd.eventually_mem ((hW b.1.1).2.mem_nhds (by rw [hφ0]; exact (hW b.1.1).1))).and
      (((hc b).snd.snd.norm.eventually_lt continuousAt_const (by
        rw [hφ0]; exact b.1.2.1)).and (((hf b.1).eventually_ne_zero b.2).and (hN' b.1)))
  choose V hV hVU hVs using fun b => hB b _ (hU b)
  -- the values over the points near `x₀`
  have hcov : ∀ᶠ x in 𝓝 x₀, ∀ z, z ∈ fibre μ r x ↔ ∃ b, ∃ ζ ∈ V b, φ b ζ = (x.1, x.2, z) := by
    refine (eventually_exists_of_fibre hb h0 (P := fun q => ∃ b, ∃ ζ ∈ V b, φ b ζ = q)
      fun z hz => ?_).mono fun x hx z => ⟨hx z, fun ⟨b, ζ, h1, h2⟩ => ?_⟩
    · filter_upwards [(hf ⟨z, hz⟩).eventually_exists (⋂ j, V ⟨⟨z, hz⟩, j⟩)
        (iInter_mem.2 fun j => hV _)] with q hq h1
      obtain ⟨j, ζ, h2, h3⟩ := hq h1
      exact ⟨⟨⟨z, hz⟩, j⟩, ζ, mem_iInter.1 h2 j, h3⟩
    · obtain ⟨-, h3, h4, -⟩ := hVU b h1
      rw [h2] at h3 h4
      exact ⟨h3, h4⟩
  -- counting
  have hcard : (fibre μ r x₀).ncard = Fintype.card (fibre μ r x₀) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hsum (z : fibre μ r x₀) : n z ≤ ∑ j, l ⟨z, j⟩ := by
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun j => l ⟨z, j⟩) 1 fun j _ => hl ⟨z, j⟩
  have hsum1 (z : fibre μ r x₀) : 1 ≤ ∑ j, l ⟨z, j⟩ := (hn z).trans_le (hsum z)
  have hcard1 : (fibre μ r x₀).ncard = ∑ z : fibre μ r x₀, 1 := by
    rw [hcard, Fintype.card_eq_sum_ones]
  have hone (h : (fibre μ r x₀).ncard = ∑ b, l b) (z : fibre μ r x₀) :
      Subsingleton (Fin (n z)) ∧ ∀ j, l ⟨z, j⟩ = 1 := by
    rw [hcard1, Fintype.sum_sigma] at h
    have h1 : 1 = ∑ j, l ⟨z, j⟩ :=
      (Finset.sum_eq_sum_iff_of_le fun z _ => hsum1 z).1 h z (Finset.mem_univ z)
    refine ⟨Fin.subsingleton_iff_le_one.2 ((hsum z).trans_eq h1.symm), fun j => ?_⟩
    exact le_antisymm ((Finset.single_le_sum (f := fun j => l ⟨z, j⟩) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq h1.symm) (hl _)
  refine ⟨∑ b, l b, ∑ b, |B b|, ?_, fun h => ?_, fun h z hz => ?_, ?_⟩
  · rw [hcard1, Fintype.sum_sigma]
    exact Finset.sum_le_sum fun z _ => hsum1 z
  · have : IsEmpty (fibre μ r x₀) := isEmpty_coe_sort.2 h
    simp
  · obtain ⟨h1, -⟩ := hone h ⟨z, hz⟩
    filter_upwards [(hf ⟨z, hz⟩).eventually_exists _
      (eventually_all.2 (hf ⟨z, hz⟩).apply_ne)] with q hq h2
    obtain ⟨j, ζ, h3, rfl⟩ := hq h2
    rcases eq_or_ne ζ 0 with rfl | h4
    · rw [(hf ⟨z, hz⟩).apply_zero]
    · rw [(h3 j h4).2, (hf ⟨z, hz⟩).apply_eq, Fintype.sum_subsingleton _ j]
  filter_upwards [eventually_all.2 hVs, hcov.eventually_nhds, ball_mem_nhds x₀ one_pos]
    with x hx1 hx2 hx4 hx3
  choose g hg1 hg2 hg3 using fun b => hx1 b (hx3.imp_right fun h => (hone h b.1).2 b.2)
  have hinj : Injective fun i : Σ b, Fin (l b) => g i.1 i.2 x := by
    rintro ⟨⟨z, j⟩, i⟩ ⟨⟨z', j'⟩, i'⟩ h
    obtain ⟨ζ, h1, h2⟩ := ((hg3 ⟨z, j⟩).self_of_nhds _).2 ⟨i, rfl⟩
    obtain ⟨ζ', h1', h2'⟩ := ((hg3 ⟨z', j'⟩).self_of_nhds _).2 ⟨i', rfl⟩
    obtain ⟨h3, -, -, h4⟩ := hVU _ h1
    obtain ⟨h3', -, -, h4'⟩ := hVU _ h1'
    have h5 : φ ⟨z, j⟩ ζ = φ ⟨z', j'⟩ ζ' := h2.trans (h2'.trans (by
      rw [show g ⟨z, j⟩ i x = g ⟨z', j'⟩ i' x from h])).symm
    obtain rfl : z = z' := Subtype.ext (hWd.elim_set z.2 z'.2 _ h3 (by rwa [h5]))
    obtain rfl : j = j' := by
      rcases eq_or_ne x x₀ with rfl | hxx
      · exact (hone (hx3.resolve_left (not_not.2 rfl)) z).1.elim j j'
      · have h6 {b : Σ z, Fin (n z)} {ζ w : ℂ} (h7 : φ b ζ = (x.1, x.2, w)) : ζ ≠ 0 := fun h8 => by
          rw [h8, hφ0] at h7
          exact hxx (Prod.ext (congrArg (·.1) h7).symm (congrArg (·.2.1) h7).symm)
        exact congrArg Prod.fst
          (hNi' z (x₁ := (j, ζ)) ⟨h4, h6 h2⟩ (x₂ := (j', ζ')) ⟨h4', h6 h2'⟩ h5)
    exact congrArg (Sigma.mk _) (hg1 _ h)
  let e : Fin (∑ b, l b) ≃ Σ b, Fin (l b) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm
  refine ⟨fun i => g (e i).1 (e i).2, ⟨hinj.comp e.injective, fun i => (hg2 _ _).1,
    fun i => (hg2 _ _).2.1, ?_⟩, fun hxx i => (hg2 _ _).2.2.trans ?_⟩
  · filter_upwards [hx2, eventually_all.2 hg3] with x' h1 h2
    ext z
    rw [h1]
    refine ⟨fun ⟨b, h3⟩ => ?_, fun ⟨i, h3⟩ => ⟨(e i).1, (h2 _ z).2 ⟨(e i).2, h3⟩⟩⟩
    obtain ⟨i, h4⟩ := (h2 b z).1 h3
    exact ⟨e.symm ⟨b, i⟩, (congrArg (fun q : Σ b, Fin (l b) => g q.1 q.2 x')
      (e.apply_symm_apply ⟨b, i⟩)).trans h4⟩
  · have h1 : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx)
    have h2 : l (e i).1 ≤ ∑ b, l b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have h3 : |B (e i).1| ≤ ∑ b, |B b| :=
      Finset.single_le_sum (f := fun b => |B b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    refine mul_le_mul ((le_abs_self _).trans h3) (Real.rpow_le_rpow_of_exponent_ge h1 ?_ ?_)
      (by positivity) (by positivity)
    · rw [← dist_eq_norm]
      exact (mem_ball.1 hx4).le
    · have h4 : (0 : ℝ) < l (e i).1 := by exact_mod_cast hl _
      exact sub_le_sub_right (inv_anti₀ h4 (by exact_mod_cast h2)) 1

end EmbeddedContact.Ends
