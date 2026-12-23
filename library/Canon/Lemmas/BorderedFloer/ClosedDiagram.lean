/-
Bordered Heegaard diagrams on the closed surface.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.PuncturedSurface
import Canon.Lemmas.Manifold3.Handlebody

/-!
# Bordered Heegaard diagrams on the closed surface

The surface of a bordered diagram is a closed surface without a disc.  The curves separate the one
exactly when they separate the other, and a chart about the common point of the loops becomes that
of a bordered diagram after it is shrunk and turned.

## Main results

* `BorderedFloer.IsBorderedDiagram.isConnected_upper`, `BorderedFloer.IsBorderedDiagram.isConnected_lower`:
  the curves do not separate the closed surface.
* `BorderedFloer.exists_isBorderedDiagram`: curves on a closed surface that form a bordered diagram.
-/

open Set Metric Topology

noncomputable section

namespace BorderedFloer

variable {M : Type*} {S : Set M}

theorem sdiff_eq_image_val (T : Set M) : S \ T = (↑) '' {x : S | (x : M) ∉ T} := by
  ext x
  simp [and_comm]

variable [TopologicalSpace M]

/-- A set of a subspace is connected exactly when it is in the whole space. -/
theorem isConnected_image_val {s : Set S} : IsConnected ((↑) '' s : Set M) ↔ IsConnected s :=
  and_congr image_nonempty IsEmbedding.subtypeVal.isInducing.isPreconnected_image

theorem borderedSurface_sdiff_eq_image_val (e : OpenPartialHomeomorph S ℂ) (T : Set M) :
    borderedSurface S e \ T = (↑) '' ({x : S | (x : M) ∉ T} \ e.symm '' ball 0 (1 / 2)) := by
  ext x
  simp only [borderedSurface, mem_sdiff, mem_image, not_exists, not_and, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx, h1⟩, h2⟩
    exact ⟨⟨x, hx⟩, ⟨h2, fun z hz h => h1 z hz (congrArg Subtype.val h)⟩, rfl⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨y.2, fun z hz h => h2 z hz (Subtype.ext h)⟩, h1⟩

variable {g : ℕ} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {e : OpenPartialHomeomorph S ℂ} {z : M}

/-- In a chart about the crossing of the loops that no α-circle enters the α-curves are the axes. -/
theorem mem_lower_iff_of_isCrossingChart {p : M}
    (h : Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) p e)
    (ha : ∀ i, Disjoint (range (a i)) ((↑) '' e.source)) {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
    ((e.symm x : S) : M) ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (l s) ↔ x.im = 0 ∨ x.re = 0 := by
  obtain ⟨h0, h1⟩ := h.2.2 x hx
  rw [← h0, ← h1, mem_union, or_iff_right fun hi => ?_]
  · simp [mem_iUnion, Fin.exists_fin_two]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hi
    exact disjoint_left.1 (ha i) hi ⟨_, e.map_target (h.1 ▸ hx), rfl⟩

namespace IsBorderedDiagram

variable (h : IsBorderedDiagram S a b l e z)
include h

/-- The β-circles are simple closed curves on the surface. -/
theorem upper_isEmbedding (j : Fin (g + 1)) : IsEmbedding (b j) ∧ range (b j) ⊆ S :=
  ⟨(h.upper.1 j).1, (h.upper.1 j).2.trans sdiff_subset⟩

/-- The α-circles and the two loops are simple closed curves on the surface. -/
theorem lower_isEmbedding : (∀ i, IsEmbedding (a i) ∧ range (a i) ⊆ S) ∧
    ∀ s, IsEmbedding (l s) ∧ range (l s) ⊆ S :=
  ⟨fun i => ⟨(h.lower.1 i).1, (h.lower.1 i).2.trans sdiff_subset⟩,
    fun s => ⟨(h.loops.1 s).1, (h.loops.1 s).2.1⟩⟩

/-- The α-circles are disjoint and miss the loops, which meet only at `l 0 1`. -/
theorem lower_disjoint : (Pairwise fun i i' => Disjoint (range (a i)) (range (a i'))) ∧
    (∀ i s, Disjoint (range (a i)) (range (l s))) ∧ range (l 0) ∩ range (l 1) = {l 0 1} ∧
    l 1 1 = l 0 1 :=
  ⟨h.lower.2, fun i s => (h.loops.1 s).2.2 i, h.loops.2⟩

/-- No β-circle enters the chart. -/
theorem notMem_upper {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
    ((e.symm x : S) : M) ∉ ⋃ j, range (b j) := fun hb => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hb
  exact ((h.upper.1 j).2 hj).2 ⟨_, e.map_target (h.isCrossingChart.1 ▸ hx), rfl⟩

/-- The α-curves are the axes of the chart. -/
theorem mem_lower_iff {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
    ((e.symm x : S) : M) ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (l s) ↔ x.im = 0 ∨ x.re = 0 :=
  mem_lower_iff_of_isCrossingChart h.isCrossingChart
    (fun i => disjoint_left.2 fun _ hy => ((h.lower.1 i).2 hy).2) hx

/-- **The β-circles do not separate the closed surface.** -/
theorem isConnected_upper : IsConnected (S \ ⋃ j, range (b j)) := by
  have hc := h.connected.1
  rw [borderedSurface_sdiff_eq_image_val, isConnected_image_val] at hc
  rw [sdiff_eq_image_val, isConnected_image_val]
  refine isConnected_of_sdiff_disc h.isCrossingChart.1 hc fun x hx _ =>
    ⟨(1 / 2 : ℝ), by rw [Complex.norm_real]; norm_num, fun v hv => h.notMem_upper ?_⟩
  refine (convex_ball 0 1).segment_subset (ball_subset_ball (by norm_num) hx) ?_ hv
  rw [mem_ball_zero_iff, Complex.norm_real]
  norm_num

/-- **The α-circles and loops do not separate the closed surface.** -/
theorem isConnected_lower : IsConnected (S \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))) := by
  have hc := h.connected.2
  rw [borderedSurface_sdiff_eq_image_val, isConnected_image_val] at hc
  rw [sdiff_eq_image_val, isConnected_image_val]
  refine isConnected_of_sdiff_disc h.isCrossingChart.1 hc fun x hx hxA => ?_
  have hx1 : x ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hx
  rw [mem_ofPred_eq, h.mem_lower_iff hx1, not_or] at hxA
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h => hxA.1 (by simp [h])
  have hw : ‖(1 / (2 * ‖x‖)) • x‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨(1 / (2 * ‖x‖)) • x, hw, ?_⟩
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  have hv : s • x + t • (1 / (2 * ‖x‖)) • x ∈ ball (0 : ℂ) 1 :=
    convex_ball 0 1 hx1 (mem_ball_zero_iff.2 (by rw [hw]; norm_num)) hs ht hst
  rw [mem_ofPred_eq, h.mem_lower_iff hv, not_or, smul_smul, ← add_smul]
  have hpos : 0 < s + t * (1 / (2 * ‖x‖)) := by
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      subst hst
      positivity
    · positivity
  exact ⟨mul_ne_zero hpos.ne' hxA.1 ∘ (Complex.smul_im _ _).symm.trans,
    mul_ne_zero hpos.ne' hxA.2 ∘ (Complex.smul_re _ _).symm.trans⟩

end IsBorderedDiagram

/-- A simple closed curve that lies on a diameter of a chart about its base point comes back to the
base point along one half of the diameter. -/
theorem exists_sign {c : OpenPartialHomeomorph S ℂ} (hc : c.target = ball 0 1) {γ : Circle → M}
    (hγ : IsEmbedding γ) (hS : range γ ⊆ S) (h1 : ((c.symm 0 : S) : M) = γ 1) {u : ℂ}
    (hu : ∀ x ∈ ball (0 : ℂ) 1, ((c.symm x : S) : M) ∈ range γ → ∃ r : ℝ, x = r * u) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r : ℝ, 0 < r ∧
      (σ * r * u : ℂ) ∈ ball (0 : ℂ) ρ ∧
      γ (Circle.exp (2 * Real.pi * -t)) = ((c.symm (σ * r * u) : S) : M) := by
  let δ : ℝ → S := fun t => ⟨γ (Circle.exp (2 * Real.pi * -t)), hS ⟨_, rfl⟩⟩
  have hδ : Continuous δ := (hγ.continuous.comp (by fun_prop)).subtype_mk _
  have h0t : (0 : ℂ) ∈ c.target := hc ▸ mem_ball_self one_pos
  have hδ0 : δ 0 = c.symm 0 := Subtype.ext (by simp [δ, h1])
  have hs0 : δ 0 ∈ c.source := hδ0 ▸ c.map_target h0t
  have hcδ : ContinuousAt (fun t => c (δ t)) 0 :=
    ContinuousAt.comp (f := δ) (c.continuousAt hs0) hδ.continuousAt
  have hev : ∀ᶠ t in nhds (0 : ℝ), δ t ∈ c.source ∧ c (δ t) ∈ ball (0 : ℂ) ρ :=
    (hδ.continuousAt.eventually_mem (c.open_source.mem_nhds hs0)).and
      (hcδ.eventually_mem (isOpen_ball.mem_nhds (by
        rw [hδ0, c.right_inv h0t]
        exact mem_ball_self hρ)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hI : ∀ t ∈ Ioo (0 : ℝ) (min ε 1), δ t ∈ c.source ∧ c (δ t) ∈ ball (0 : ℂ) ρ :=
    fun t ht => hball (by
      rw [dist_zero_right, Real.norm_of_nonneg ht.1.le]
      exact ht.2.trans_le (min_le_left _ _))
  -- the coordinate on the diameter
  have hr : ∀ t ∈ Ioo (0 : ℝ) (min ε 1), ∃ r : ℝ, c (δ t) = r * u ∧ (r : ℂ) * u ≠ 0 := fun t ht => by
    obtain ⟨hs, -⟩ := hI t ht
    obtain ⟨r, hr⟩ := hu (c (δ t)) (hc ▸ c.map_source hs) (by
      rw [c.left_inv hs]
      exact ⟨_, rfl⟩)
    refine ⟨r, hr, fun h => ?_⟩
    have h2 : δ t = δ 0 := by rw [hδ0, ← h, ← hr, c.left_inv hs]
    have h3 := hγ.injective (congrArg Subtype.val h2)
    rw [neg_zero, mul_zero, Circle.exp_zero, Circle.exp_eq_one] at h3
    obtain ⟨n, hn⟩ := h3
    have h4 : -t = n := by
      have := Real.pi_pos
      field_simp at hn
      linarith
    have h5 : (-1 : ℝ) < n ∧ (n : ℝ) < 0 := by
      rw [← h4]
      constructor <;> linarith [ht.1, ht.2, min_le_right ε 1]
    have h6 : (-1 : ℤ) < n ∧ n < 0 := by exact_mod_cast h5
    omega
  let f : ℝ → ℝ := fun t => (c (δ t) * starRingEnd ℂ u).re
  have hf : ∀ t ∈ Ioo (0 : ℝ) (min ε 1), ∀ r : ℝ, c (δ t) = r * u → f t = r * Complex.normSq u :=
    fun t _ r hr => by
      simp only [f]
      rw [hr, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hfc : ContinuousOn f (Ioo 0 (min ε 1)) := by
    refine Complex.continuous_re.comp_continuousOn (ContinuousOn.mul ?_ continuousOn_const)
    exact c.continuousOn.comp hδ.continuousOn fun t ht => (hI t ht).1
  have hf0 : ∀ t ∈ Ioo (0 : ℝ) (min ε 1), f t ≠ 0 := fun t ht => by
    obtain ⟨r, hr, hru⟩ := hr t ht
    rw [hf t ht r hr]
    rw [mul_ne_zero_iff] at hru
    exact mul_ne_zero (by exact_mod_cast hru.1) (Complex.normSq_pos.2 hru.2).ne'
  have hsign : (∀ t ∈ Ioo (0 : ℝ) (min ε 1), 0 < f t) ∨ ∀ t ∈ Ioo (0 : ℝ) (min ε 1), f t < 0 := by
    by_contra! h
    obtain ⟨⟨t, ht, htf⟩, t', ht', htf'⟩ := h
    obtain ⟨t'', h1, h2⟩ := isPreconnected_Ioo.intermediate_value ht ht' hfc ⟨htf, htf'⟩
    exact hf0 t'' h1 h2
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (∀ t ∈ Ioo (0 : ℝ) (min ε 1), 0 < σ * f t) →
      ∀ t ∈ Ioo (0 : ℝ) (min ε 1), ∃ r : ℝ, 0 < r ∧ (σ * r * u : ℂ) ∈ ball (0 : ℂ) ρ ∧
        γ (Circle.exp (2 * Real.pi * -t)) = ((c.symm (σ * r * u) : S) : M) := fun σ hσ hp t ht => by
    obtain ⟨r, hr, hru⟩ := hr t ht
    have hu0 := Complex.normSq_pos.2 (right_ne_zero_of_mul hru)
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have he : (σ * (σ * r : ℝ) * u : ℂ) = c (δ t) := by
      rw [hr, Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, hσ2, Complex.ofReal_one,
        one_mul]
    refine ⟨σ * r, ?_, he ▸ (hI t ht).2, ?_⟩
    · have := hp t ht
      rw [hf t ht r hr, ← mul_assoc] at this
      exact pos_of_mul_pos_left this hu0.le
    · rw [he, c.left_inv (hI t ht).1]
  rcases hsign with h | h
  · exact ⟨1, Or.inl rfl, min ε 1, lt_min hε one_pos, key 1 (Or.inl rfl) (by simpa using h)⟩
  · exact ⟨-1, Or.inr rfl, min ε 1, lt_min hε one_pos, key (-1) (Or.inr rfl) (by simpa using h)⟩

/-- The plane shrunk by `ρ` and turned along the axes by the signs `σ`. -/
def turn {ρ : ℝ} (hρ : ρ ≠ 0) {σ : Fin 2 → ℝ} (hσ : ∀ s, σ s * σ s = 1) : ℂ ≃ₜ ℂ where
  toFun x := ⟨ρ * σ 0 * x.re, ρ * σ 1 * x.im⟩
  invFun x := ⟨ρ⁻¹ * σ 0 * x.re, ρ⁻¹ * σ 1 * x.im⟩
  left_inv x := Complex.ext
    (by linear_combination ρ⁻¹ * ρ * x.re * hσ 0 + x.re * inv_mul_cancel₀ hρ)
    (by linear_combination ρ⁻¹ * ρ * x.im * hσ 1 + x.im * inv_mul_cancel₀ hρ)
  right_inv x := Complex.ext
    (by linear_combination ρ⁻¹ * ρ * x.re * hσ 0 + x.re * inv_mul_cancel₀ hρ)
    (by linear_combination ρ⁻¹ * ρ * x.im * hσ 1 + x.im * inv_mul_cancel₀ hρ)
  continuous_toFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop

theorem norm_turn {ρ : ℝ} (hρ : 0 < ρ) {σ : Fin 2 → ℝ} (hσ : ∀ s, σ s * σ s = 1) (x : ℂ) :
    ‖turn hρ.ne' hσ x‖ = ρ * ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [turn, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
  linear_combination ρ ^ 2 * x.re ^ 2 * hσ 0 + ρ ^ 2 * x.im ^ 2 * hσ 1

/-- **Curves on a closed surface form a bordered diagram** if they keep apart and cross as there,
and neither family separates the surface: a chart in which the loops cross can be shrunk off the
circles and turned so that the loops end on the positive axes. -/
theorem exists_isBorderedDiagram [T2Space M]
    (hS : Nonempty (S ≃ₜ frontier (Manifold3.handlebody (g + 1))))
    (hb : ∀ j, IsEmbedding (b j) ∧ range (b j) ⊆ S)
    (hbd : Pairwise fun j j' => Disjoint (range (b j)) (range (b j')))
    (hβ : IsConnected (S \ ⋃ j, range (b j)))
    (ha : (∀ i, IsEmbedding (a i) ∧ range (a i) ⊆ S) ∧ ∀ s, IsEmbedding (l s) ∧ range (l s) ⊆ S)
    (had : (Pairwise fun i i' => Disjoint (range (a i)) (range (a i'))) ∧
      (∀ i s, Disjoint (range (a i)) (range (l s))) ∧ range (l 0) ∩ range (l 1) = {l 0 1} ∧
      l 1 1 = l 0 1)
    (hα : IsConnected (S \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))))
    (ht : (∃ c, Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) (l 0 1) c) ∧
      ∀ y ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∩ ⋃ j, range (b j), y ≠ l 0 1 ∧
        ∃ c, Manifold3.IsCrossingChart S ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))
          (⋃ j, range (b j)) y c) :
    ∃ e z, IsBorderedDiagram S a b l e z := by
  obtain ⟨⟨c, hc, hc0, hcx⟩, ht⟩ := ht
  -- a disc about the common point that misses the circles
  have hF : IsClosed ((⋃ i, range (a i)) ∪ ⋃ j, range (b j)) :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range (ha.1 i).1.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun j => (isCompact_range (hb j).1.continuous).isClosed)
  have h0F : ((c.symm 0 : S) : M) ∉ (⋃ i, range (a i)) ∪ ⋃ j, range (b j) := by
    rw [hc0]
    rintro (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (had.2.1 i 0) hi ⟨1, rfl⟩
    · exact (ht _ ⟨Or.inr (mem_iUnion.2 ⟨0, 1, rfl⟩), h⟩).1 rfl
  have h0t : (0 : ℂ) ∈ c.target := hc ▸ mem_ball_self one_pos
  obtain ⟨ρ, hρ, hρF⟩ := Metric.eventually_nhds_iff_ball.1
    (((continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0t)).eventually_mem
      (hF.isOpen_compl.mem_nhds h0F)).and (isOpen_ball.eventually_mem (hc ▸ h0t)))
  -- the halves of the axes on which the loops end
  have hu : ∀ s, ∀ x ∈ ball (0 : ℂ) 1, ((c.symm x : S) : M) ∈ range (l s) →
      ∃ r : ℝ, x = r * (![1, Complex.I] : Fin 2 → ℂ) s := fun s x hx h => by
    fin_cases s
    · exact ⟨x.re, Complex.ext (by simp) (by simpa using (hcx x hx).1.1 h)⟩
    · exact ⟨x.im, Complex.ext (by simpa using (hcx x hx).2.1 h) (by simp)⟩
  have hl1 : ∀ s, ((c.symm 0 : S) : M) = l s 1 := fun s => by
    rw [hc0]
    fin_cases s
    exacts [rfl, had.2.2.2.symm]
  choose σ hσ ε hε hend using fun s => exists_sign hc (ha.2 s).1 (ha.2 s).2 (hl1 s) (hu s) hρ
  have hσ2 : ∀ s, σ s * σ s = 1 := fun s => by rcases hσ s with h | h <;> norm_num [h]
  have hσ0 : ∀ s, σ s ≠ 0 := fun s h => by simpa [h] using hσ2 s
  have hσ1 : ∀ s, |σ s| = 1 := fun s => by rcases hσ s with h | h <;> norm_num [h]
  let L := turn hρ.ne' hσ2
  have hL : ∀ x ∈ ball (0 : ℂ) 1, L x ∈ ball (0 : ℂ) ρ := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_turn hρ hσ2]
    nlinarith
  have hL1 : ∀ x ∈ ball (0 : ℂ) 1, L x ∈ ball (0 : ℂ) 1 := fun x hx => (hρF _ (hL x hx)).2
  let e : OpenPartialHomeomorph S ℂ :=
    ((c.transHomeomorph L.symm).symm.restrOpen (ball 0 1) isOpen_ball).symm
  have hes : ∀ x, e.symm x = c.symm (L x) := fun x => rfl
  have het : e.target = ball 0 1 := by
    refine inter_eq_right.2 fun x hx => ?_
    change L x ∈ c.target
    rw [hc]
    exact hL1 x hx
  have hLre : ∀ x, (L x).re = ρ * σ 0 * x.re := fun x => rfl
  have hLim : ∀ x, (L x).im = ρ * σ 1 * x.im := fun x => rfl
  have hoff : ∀ y, y ∈ (⋃ i, range (a i)) ∪ ⋃ j, range (b j) → y ∉ ((↑) '' e.source : Set M) := by
    rintro _ hy ⟨x, hx, rfl⟩
    refine (hρF _ (hL (e x) (het ▸ e.map_source hx))).1 ?_
    rwa [Function.comp_apply, ← hes, e.left_inv hx]
  have hcross : Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) (l 0 1) e := by
    refine ⟨het, ?_, fun x hx => ?_⟩
    · rw [hes, ← hc0]
      congr 2
      exact Complex.ext (by simp [hLre]) (by simp [hLim])
    · have h := hcx (L x) (hL1 x hx)
      rw [hLre, hLim] at h
      simpa only [hes, mul_eq_zero, hρ.ne', hσ0, false_or] using h
  have hA : ∀ x ∈ ball (0 : ℂ) 1, ((e.symm x : S) : M) ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (l s) ↔
      x.im = 0 ∨ x.re = 0 := fun x => mem_lower_iff_of_isCrossingChart hcross fun i =>
    disjoint_left.2 fun y hy => hoff y (Or.inl (mem_iUnion.2 ⟨i, hy⟩))
  refine ⟨e, ((e.symm (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) / 2) : S) : M), hS,
    ⟨fun j => ⟨(hb j).1, fun y hy => ⟨(hb j).2 hy, hoff y (Or.inr (mem_iUnion.2 ⟨j, hy⟩))⟩⟩, hbd⟩,
    ⟨fun i => ⟨(ha.1 i).1, fun y hy => ⟨(ha.1 i).2 hy, hoff y (Or.inl (mem_iUnion.2 ⟨i, hy⟩))⟩⟩,
      had.1⟩,
    ⟨fun s => ⟨(ha.2 s).1, (ha.2 s).2, fun i => had.2.1 i s⟩, had.2.2⟩, hcross,
    ⟨min (ε 0) (ε 1), lt_min (hε 0) (hε 1), fun t ht => ⟨?_, ?_⟩⟩,
    ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, rfl⟩, fun y hy => (ht y hy).2, ?_, ?_⟩
  · obtain ⟨r, hr, hrρ, h⟩ := hend 0 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    refine ⟨r / ρ, ⟨by positivity, (div_lt_one hρ).2 ?_⟩, h.trans ?_⟩
    · simpa [abs_of_pos hr, hσ1] using hrρ
    · rw [hes]
      congr 2
      exact Complex.ext (by simp [hLre]; field_simp) (by simp [hLim])
  · obtain ⟨r, hr, hrρ, h⟩ := hend 1 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    refine ⟨r / ρ, ⟨by positivity, (div_lt_one hρ).2 ?_⟩, h.trans ?_⟩
    · simpa [abs_of_pos hr, hσ1] using hrρ
    · rw [hes]
      congr 2
      exact Complex.ext (by simp [hLre]) (by simp [hLim]; field_simp)
  · rw [borderedSurface_sdiff_eq_image_val, isConnected_image_val]
    rw [sdiff_eq_image_val, isConnected_image_val] at hβ
    refine isConnected_sdiff_disc het hβ (Or.inl ⟨?_, fun x hx h => ?_⟩)
    · exact (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (hb j).1.continuous).isClosed).isOpen_compl.preimage continuous_subtype_val
    · exact hoff x (Or.inr h) ⟨x, hx, rfl⟩
  · rw [borderedSurface_sdiff_eq_image_val, isConnected_image_val]
    rw [sdiff_eq_image_val, isConnected_image_val] at hα
    refine isConnected_sdiff_disc het hα (Or.inr ⟨fun h => h ((hA 0 (mem_ball_self one_pos)).2
      (Or.inl rfl)), fun x hx h => ?_⟩)
    have hx1 : x ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hx
    rw [mem_ofPred_eq, hA x hx1, not_or] at h
    have hx0 : x ≠ 0 := fun h0 => h.1 (by simp [h0])
    have hp := norm_pushOut_of_le hx0 (mem_ball_zero_iff.1 hx).le
    rw [mem_ofPred_eq, hA _ (mem_ball_zero_iff.2 (by rw [hp]; norm_num)), not_or, pushOut,
      Complex.smul_im, Complex.smul_re]
    have := one_pos.trans_le (le_max_left (1 : ℝ) (1 / (2 * ‖x‖)))
    exact ⟨mul_ne_zero this.ne' h.1, mul_ne_zero this.ne' h.2⟩

/-- The curves of a code cross in its charts. -/
theorem transverse_of_isBorderedCodeAt {m : ℕ} {p₀ : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
    {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) :
    (∃ c, Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) (l 0 1) c) ∧
      ∀ y ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∩ ⋃ j, range (b j), y ≠ l 0 1 ∧
        ∃ c, Manifold3.IsCrossingChart S ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))
          (⋃ j, range (b j)) y c := by
  obtain ⟨⟨hinj, hp0, hp0B, hiff⟩, -, hc, -⟩ := h
  refine ⟨⟨_, (hc p₀).1, (hc p₀).2.1.trans hp0, fun z hz => ?_⟩, fun y hy => ?_⟩
  · have := (hc p₀).2.2 z hz
    rw [if_pos rfl, if_pos rfl] at this
    exact ⟨this.1, this.2.1⟩
  obtain ⟨p, rfl⟩ := (hiff y).2 (.inr hy)
  have hp' : p ≠ p₀ := fun hpp => hp0B (hpp ▸ hy.2)
  refine ⟨fun hpe => hp' (hinj (hpe.trans hp0.symm)), _, (hc p).1, (hc p).2.1, fun z hz => ?_⟩
  have := (hc p).2.2 z hz
  rw [if_neg hp', if_neg hp'] at this
  exact ⟨this.1, this.2.1⟩

/-- The boundary surface of a piece that is a handlebody. -/
theorem nonempty_homeomorph_of_handlebody {C U : Set M} {n : ℕ}
    (h : ∃ f : U ≃ₜ Manifold3.handlebody n,
      ∀ x : U, (x : M) ∈ C ↔ (f x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody n)) :
    Nonempty (↥(C ∩ U) ≃ₜ frontier (Manifold3.handlebody n)) := by
  obtain ⟨f, hf⟩ := h
  have hcl := (Manifold3.isClosed_handlebody n).frontier_subset
  exact ⟨{
    toFun := fun x => ⟨f ⟨x, x.2.2⟩, (hf _).1 x.2.1⟩
    invFun := fun y => ⟨f.symm ⟨y, hcl y.2⟩, (hf _).2 (by simp), (f.symm _).2⟩
    left_inv := fun x => by simp
    right_inv := fun y => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩

/-- Another parametrisation of the boundary of a bordered manifold. -/
theorem IsBorderedStructure.of_parametrisation {bd : Set M} {φ φ' : ℝ × ℝ → M}
    (h : IsBorderedStructure bd φ) (h' : Continuous φ' ∧ range φ' = bd ∧
      ∀ x y, φ' x = φ' y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ))) :
    IsBorderedStructure bd φ' :=
  { h with continuous := h'.1, range_eq := h'.2.1, apply_eq_iff := h'.2.2 }

namespace IsBorderedDiagramOf

variable [T2Space M] {bd C U : Set M} {φ : ℝ × ℝ → M}

section Curves

variable (h : IsBorderedDiagramOf bd φ g C U a b l)
include h

/-- The curves are a bordered diagram on the surface, for some chart and base point. -/
theorem isBorderedDiagram : IsBorderedDiagram (C ∩ U) a b l h.exists_isBorderedDiagram.choose
    h.exists_isBorderedDiagram.choose_spec.choose :=
  h.exists_isBorderedDiagram.choose_spec.choose_spec

/-- The boundary is the image of the plane, modulo the lattice. -/
theorem parametrisation : Continuous φ ∧ range φ = bd ∧
    ∀ x y, φ x = φ y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)) :=
  ⟨h.isBorderedStructure.continuous, h.isBorderedStructure.range_eq,
    h.isBorderedStructure.apply_eq_iff⟩

/-- The β-circles are simple closed curves on the surface. -/
theorem upper_isEmbedding (j : Fin (g + 1)) : IsEmbedding (b j) ∧ range (b j) ⊆ C ∩ U :=
  h.isBorderedDiagram.upper_isEmbedding j

/-- The β-circles are disjoint. -/
theorem upper_disjoint : Pairwise fun j j' => Disjoint (range (b j)) (range (b j')) :=
  h.isBorderedDiagram.upper.2

/-- The β-circles do not separate the surface. -/
theorem upper_connected : IsConnected ((C ∩ U) \ ⋃ j, range (b j)) :=
  h.isBorderedDiagram.isConnected_upper

/-- The α-circles and the two loops are simple closed curves on the surface. -/
theorem lower_isEmbedding : (∀ i, IsEmbedding (a i) ∧ range (a i) ⊆ C ∩ U) ∧
    ∀ s, IsEmbedding (l s) ∧ range (l s) ⊆ C ∩ U :=
  h.isBorderedDiagram.lower_isEmbedding

/-- The α-circles are disjoint and miss the loops, which meet only at `l 0 1`. -/
theorem lower_disjoint : (Pairwise fun i i' => Disjoint (range (a i)) (range (a i'))) ∧
    (∀ i s, Disjoint (range (a i)) (range (l s))) ∧ range (l 0) ∩ range (l 1) = {l 0 1} ∧
    l 1 1 = l 0 1 :=
  h.isBorderedDiagram.lower_disjoint

/-- The α-circles and the two loops do not separate the surface. -/
theorem lower_connected : IsConnected ((C ∩ U) \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))) :=
  h.isBorderedDiagram.isConnected_lower

/-- The loops cross at `l 0 1`, which is on no β-circle, and the β-circles cross the α-circles and
loops elsewhere. -/
theorem transverse :
    (∃ c, Manifold3.IsCrossingChart (C ∩ U) (range (l 0)) (range (l 1)) (l 0 1) c) ∧
      ∀ y ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∩ ⋃ j, range (b j), y ≠ l 0 1 ∧
        ∃ c, Manifold3.IsCrossingChart (C ∩ U) ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))
          (⋃ j, range (b j)) y c := by
  obtain ⟨e, _, h⟩ := h.exists_isBorderedDiagram
  refine ⟨⟨e, h.isCrossingChart⟩, fun y hy => ⟨fun h0 => ?_, h.transverse y hy⟩⟩
  rw [h0, ← h.isCrossingChart.2.1] at hy
  exact h.notMem_upper (mem_ball_self one_pos) hy.2

end Curves

/-- **A bordered diagram from its curves on the closed surface.** -/
theorem of_curves (isBorderedStructure : IsBorderedStructure bd φ) (union_eq_univ : C ∪ U = univ)
    (isClosed : IsClosed C)
    (exists_homeomorph : ∃ f : U ≃ₜ Manifold3.handlebody (g + 1),
      ∀ x : U, (x : M) ∈ C ↔ (f x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (g + 1)))
    (disjoint_boundary : Disjoint U bd)
    (upper_isEmbedding : ∀ j, IsEmbedding (b j) ∧ range (b j) ⊆ C ∩ U)
    (upper_disjoint : Pairwise fun j j' => Disjoint (range (b j)) (range (b j')))
    (upper_bounds : ∀ j, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ U ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ C ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = b j u)
    (upper_connected : IsConnected ((C ∩ U) \ ⋃ j, range (b j)))
    (lower_isEmbedding : (∀ i, IsEmbedding (a i) ∧ range (a i) ⊆ C ∩ U) ∧
      ∀ s, IsEmbedding (l s) ∧ range (l s) ⊆ C ∩ U)
    (lower_disjoint : (Pairwise fun i i' => Disjoint (range (a i)) (range (a i'))) ∧
      (∀ i s, Disjoint (range (a i)) (range (l s))) ∧ range (l 0) ∩ range (l 1) = {l 0 1} ∧
      l 1 1 = l 0 1)
    (exists_cut : ∃ (D : Fin g → closedBall (0 : ℂ) 1 → M)
        (G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M),
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ C ∧ Disjoint (range (D i)) bd ∧
        (∀ z : closedBall (0 : ℂ) 1, D i z ∈ U ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D i z = a i u) ∧
      (Pairwise fun i i' => Disjoint (range (D i)) (range (D i'))) ∧
      (∀ i s, Disjoint (range (D i)) (range (G s))) ∧
      (∀ s, IsEmbedding (G s) ∧ range (G s) ⊆ C ∧ (∀ u r, G s (u, r) ∈ U ↔ r = 0) ∧
        (∀ u r, G s (u, r) ∈ bd ↔ r = 1) ∧ (∀ u, G s (u, 0) = l s u) ∧
        ∀ t : ℝ, G s (Circle.exp (2 * Real.pi * t), 1) = φ (axisPoint s t)) ∧
      (∀ x y, G 0 x = G 1 y ↔ x.1 = 1 ∧ y.1 = 1 ∧ x.2 = y.2) ∧
      Nonempty (↥(C \ (U ∪ bd ∪ (⋃ i, range (D i)) ∪ ⋃ s, range (G s))) ≃ₜ
        ball (0 : ℂ × ℝ) 1))
    (transverse : (∃ c, Manifold3.IsCrossingChart (C ∩ U) (range (l 0)) (range (l 1)) (l 0 1) c) ∧
      ∀ y ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∩ ⋃ j, range (b j), y ≠ l 0 1 ∧
        ∃ c, Manifold3.IsCrossingChart (C ∩ U) ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))
          (⋃ j, range (b j)) y c)
    (lower_connected : IsConnected ((C ∩ U) \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)))) :
    IsBorderedDiagramOf bd φ g C U a b l where
  isBorderedStructure := isBorderedStructure
  exists_isBorderedDiagram := BorderedFloer.exists_isBorderedDiagram
    (nonempty_homeomorph_of_handlebody exists_homeomorph) upper_isEmbedding upper_disjoint
    upper_connected lower_isEmbedding lower_disjoint lower_connected transverse
  union_eq_univ := union_eq_univ
  isClosed := isClosed
  exists_homeomorph := exists_homeomorph
  disjoint_boundary := disjoint_boundary
  upper_bounds := upper_bounds
  exists_cut := exists_cut

end IsBorderedDiagramOf

end BorderedFloer
