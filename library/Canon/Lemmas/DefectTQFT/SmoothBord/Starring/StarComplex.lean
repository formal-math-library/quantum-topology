import Canon.Lemmas.DefectTQFT.Pachner.Linear.Link
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Basic
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.LinearCoordinates

/-!
# The complex of a linear star

A linear star around the origin is described by the coordinates of its points.  Here its simplices
are found again: each is the join of a face of the simplex with the origin inside and of a face of
the link, and the link is a closed chain.

## Main definitions

* `DefectTQFT.Linear.IsStar.core`: the vertices of the simplex with the origin inside.
* `DefectTQFT.Linear.IsStar.IsFace`: the faces of its link.
* `DefectTQFT.Linear.IsStar.facets`: the faces of the link that have top dimension.

## Main results

* `DefectTQFT.Linear.IsStar.affineIndependent`: the vertices of a simplex of the star are
  independent.
* `DefectTQFT.Linear.IsStar.exists_lipschitzWith`: the size of the star is Lipschitz.
* `DefectTQFT.Linear.IsStar.hasVerticesAt`: the coordinates of the star have its vertices.
* `DefectTQFT.Linear.IsStar.exists_link`: the star is the join of the simplex with the origin inside
  and of its link.
-/

open Set Filter Topology Module Manifold

noncomputable section

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {p : Fin N → E}
  {a : Fin N → ℝ} {b : E → Fin N → ℝ} {ρ : E → ℝ}

namespace IsStar

/-- The vertices of the simplex with the origin inside. -/
def core (a : Fin N → ℝ) : Finset (Fin N) := Finset.univ.filter fun i => 0 < a i

/-- The vertices `s` span a face of the link of this simplex. -/
def IsFace (a : Fin N → ℝ) (b : E → Fin N → ℝ) (s : Finset (Fin N)) : Prop :=
  ∃ z, ∀ i ∈ s, a i = 0 ∧ 0 < b z i

theorem mem_core {i : Fin N} : i ∈ core a ↔ 0 < a i := by simp [core]

theorem continuous (h : IsStar p a b ρ) : Continuous b := h.lipschitz.choose_spec.continuous

theorem apply_nonneg (h : IsStar p a b ρ) (z : E) {i : Fin N} (hi : a i = 0) : 0 ≤ b z i := by
  simpa [hi] using h.add_nonneg z i

/-- The coordinates on a simplex of the star. -/
theorem apply_sum_smul_of_pos (h : IsStar p a b ρ) (z : E) {c : Fin N → ℝ} (hc : ∑ i, c i = 0)
    (hs : ∀ i, c i ≠ 0 → 0 < a i ∨ 0 < b z i) (h₀ : ∀ i, a i = 0 → 0 ≤ c i) :
    b (∑ i, c i • p i) = c := by
  set e : Fin N → ℝ := c - b z with he
  have hei : ∀ i, a i = 0 → b z i = 0 → c i = 0 := fun i h₁ h₂ => by
    by_contra h₃
    rcases hs i h₃ with h' | h' <;> simp_all
  have he₀ : ∑ i, e i = 0 := by simp [he, hc, h.sum_eq_zero z]
  have hep : ∑ i, e i • p i = ∑ i, c i • p i - z := by
    simp only [he, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h.sum_apply_smul z]
  have hcl : IsClosed {s : ℝ | b (z + s • ∑ i, e i • p i) = b z + s • e} :=
    isClosed_eq (h.continuous.comp (by fun_prop)) (by fun_prop)
  have key : Icc (0 : ℝ) 1 ⊆ {s : ℝ | b (z + s • ∑ i, e i • p i) = b z + s • e} := by
    refine (hcl.inter isClosed_Icc).Icc_subset_of_forall_exists_gt (by simp) ?_
    rintro x ⟨hx, hx₀, hx₁⟩ y hy
    have hx' : b (z + x • ∑ i, e i • p i) = b z + x • e := hx
    have h₁ := h.apply_add (z + x • ∑ i, e i • p i) e he₀ fun i hi => by
      by_contra! h'
      have hai : a i = 0 := le_antisymm h'.1 (h.nonneg i)
      have h₂ : b (z + x • ∑ i, e i • p i) i = (1 - x) * b z i + x * c i := by
        rw [hx']
        simp only [he, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have h₃ := h.apply_nonneg z hai
      have h₄ := h₀ i hai
      have h₅ : b z i = 0 := by
        by_contra h₅
        have := mul_pos (sub_pos.2 hx₁) (h₃.lt_of_ne' h₅)
        have := mul_nonneg hx₀ h₄
        linarith [h'.2]
      exact hi (by simp [he, h₅, hei i hai h₅])
    have h₂ : Tendsto (fun t : ℝ => (z + x • ∑ i, e i • p i, t)) (𝓝[>] 0)
        (𝓝 (z + x • ∑ i, e i • p i, 0)) :=
      (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht₀, ht₁⟩ := ((h₂.eventually h₁).and (Ioo_mem_nhdsGT (sub_pos.2 hy))).exists
    refine ⟨x + t, ?_, by linarith, by linarith⟩
    show b (z + (x + t) • ∑ i, e i • p i) = b z + (x + t) • e
    rw [add_smul, ← add_assoc, add_smul, ← add_assoc, ← hx', ← ht]
  have h₁ : b (z + (1 : ℝ) • ∑ i, e i • p i) = b z + (1 : ℝ) • e :=
    key (right_mem_Icc.2 zero_le_one)
  rwa [one_smul, one_smul, hep, he, add_sub_cancel, add_sub_cancel] at h₁

theorem apply_sum_smul (h : IsStar p a b ρ) {s : Finset (Fin N)} (hs : IsFace a b s)
    {c : Fin N → ℝ} (hc : ∑ i, c i = 0) (hcs : ∀ i, c i ≠ 0 → 0 < a i ∨ i ∈ s)
    (h₀ : ∀ i, a i = 0 → 0 ≤ c i) : b (∑ i, c i • p i) = c := by
  obtain ⟨z, hz⟩ := hs
  exact h.apply_sum_smul_of_pos z hc (fun i hi => (hcs i hi).imp_right fun hi => (hz i hi).2) h₀

/-- The vertices of a simplex of the star are independent. -/
theorem eq_zero_of_sum_smul (h : IsStar p a b ρ) {s : Finset (Fin N)} (hs : IsFace a b s)
    {e : Fin N → ℝ} (he : ∑ i, e i = 0) (hes : ∀ i, e i ≠ 0 → 0 < a i ∨ i ∈ s)
    (hep : ∑ i, e i • p i = 0) : e = 0 := by
  obtain ⟨z, hz⟩ := hs
  have h₁ := h.apply_add z e he fun i hi => (hes i hi).imp_right fun hi => (hz i hi).2
  have h₂ : Tendsto (fun t : ℝ => (z, t)) (𝓝[>] 0) (𝓝 (z, 0)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht₀⟩ := ((h₂.eventually h₁).and self_mem_nhdsWithin).exists
  simp only [hep, smul_zero, add_zero, left_eq_add] at ht
  exact (smul_eq_zero.1 ht).resolve_left (ne_of_gt ht₀)

theorem affineIndependent (h : IsStar p a b ρ) {s : Finset (Fin N)} (hs : IsFace a b s) :
    AffineIndependent ℝ fun i : ↥(core a ∪ s) => p i := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hwp i
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hwp
  let e : Fin N → ℝ := fun i => if hi : i ∈ core a ∪ s then w ⟨i, hi⟩ else 0
  have he : ∀ i : ↥(core a ∪ s), e i = w i := fun i => dif_pos i.2
  have hes : ∀ i ∉ core a ∪ s, e i = 0 := fun i hi => dif_neg hi
  have h₀ : e = 0 := by
    refine h.eq_zero_of_sum_smul hs ?_ (fun i hi => ?_) ?_
    · rw [← Finset.sum_subset (Finset.subset_univ (core a ∪ s)) fun i _ hi => hes i hi,
        ← Finset.sum_coe_sort]
      simpa only [he] using hw
    · exact (Finset.mem_union.1 (not_not.1 (mt (hes i) hi))).imp_left mem_core.1
    · rw [← Finset.sum_subset (Finset.subset_univ (core a ∪ s)) fun i _ hi => by
        rw [hes i hi, zero_smul], ← Finset.sum_coe_sort]
      simpa only [he] using hwp
  rw [← he, h₀, Pi.zero_apply]

variable [FiniteDimensional ℝ E]

/-- All points have coordinates on a simplex of top dimension. -/
theorem exists_sum_smul_eq (h : IsStar p a b ρ) {s : Finset (Fin N)} (hs : IsFace a b s)
    (hc : (core a ∪ s).card = finrank ℝ E + 1) (x : E) :
    ∃ c : Fin N → ℝ, ∑ i, c i = 1 ∧ (∀ i, c i ≠ 0 → 0 < a i ∨ i ∈ s) ∧ ∑ i, c i • p i = x := by
  have hx : x ∈ affineSpan ℝ (range fun i : ↥(core a ∪ s) => p i) := by
    rw [(h.affineIndependent hs).affineSpan_eq_top_iff_card_eq_finrank_add_one.2
      ((Fintype.card_coe _).trans hc)]
    exact AffineSubspace.mem_top ..
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
  let e : Fin N → ℝ := fun i => if hi : i ∈ core a ∪ s then w ⟨i, hi⟩ else 0
  have he : ∀ i : ↥(core a ∪ s), e i = w i := fun i => dif_pos i.2
  have hes : ∀ i ∉ core a ∪ s, e i = 0 := fun i hi => dif_neg hi
  refine ⟨e, ?_, fun i hi => ?_, ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ (core a ∪ s)) fun i _ hi => hes i hi,
      ← Finset.sum_coe_sort]
    simpa only [he] using hw
  · exact (Finset.mem_union.1 (not_not.1 (mt (hes i) hi))).imp_left mem_core.1
  · rw [← Finset.sum_subset (Finset.subset_univ (core a ∪ s)) fun i _ hi => by
      rw [hes i hi, zero_smul], ← Finset.sum_coe_sort,
      Finset.affineCombination_eq_linear_combination _ _ _ hw]
    simp only [he]

omit [FiniteDimensional ℝ E] in
/-- Vertices that are too few lie in a proper subspace. -/
theorem exists_submodule (h : IsStar p a b ρ) {s : Finset (Fin N)}
    (hc : (core a ∪ s).card ≤ finrank ℝ E) :
    ∃ V : Submodule ℝ E, V ≠ ⊤ ∧ ∀ i ∈ core a ∪ s, p i ∈ V := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < a i := by
    by_contra! h'
    have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h' i
    linarith [h.sum_eq_one]
  have hi₀' : i₀ ∈ core a ∪ s := Finset.mem_union_left _ (mem_core.2 hi₀)
  let V := Submodule.span ℝ ((((core a ∪ s).erase i₀).image p : Finset E) : Set E)
  have hV : ∀ i ∈ core a ∪ s, i ≠ i₀ → p i ∈ V := fun i hi hii => Submodule.subset_span
    (Finset.mem_coe.2 (Finset.mem_image_of_mem p (Finset.mem_erase.2 ⟨hii, hi⟩)))
  refine ⟨V, fun hV' => ?_, fun i hi => ?_⟩
  · have h₁ := finrank_span_finset_le_card (R := ℝ) (((core a ∪ s).erase i₀).image p)
    have h₂ : finrank ℝ V = finrank ℝ E := by rw [hV', finrank_top]
    have h₃ := (Finset.card_image_le (s := (core a ∪ s).erase i₀) (f := p))
    have h₄ := Finset.card_erase_lt_of_mem hi₀'
    exact absurd (h₂.symm.le.trans (h₁.trans h₃)) (by omega)
  · by_cases hii : i = i₀
    · subst hii
      have h₁ : a i • p i = -∑ j ∈ Finset.univ.erase i, a j • p j := by
        rw [eq_neg_iff_add_eq_zero, ← h.sum_smul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h₂ : a i • p i ∈ V := by
        rw [h₁]
        refine V.neg_mem (V.sum_mem fun j hj => ?_)
        rcases (h.nonneg j).eq_or_lt with h' | h'
        · rw [← h', zero_smul]
          exact V.zero_mem
        · exact V.smul_mem _
            (hV j (Finset.mem_union_left _ (mem_core.2 h')) (Finset.mem_erase.1 hj).1)
      exact (V.smul_mem_iff hi₀.ne').1 h₂
    · exact hV i hi hii

/-- The sum of the vertices of a face has these coordinates. -/
def spread (a : Fin N → ℝ) (s : Finset (Fin N)) : Fin N → ℝ := ∑ i ∈ s, (Pi.single i 1 - a)

omit [FiniteDimensional ℝ E] in
theorem sum_spread (h : IsStar p a b ρ) (s : Finset (Fin N)) : ∑ i, spread a s i = 0 := by
  simp only [spread, Finset.sum_apply, Pi.sub_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_sub_distrib, h.sum_eq_one, Finset.sum_pi_single' i (1 : ℝ) Finset.univ]
  simp

omit [FiniteDimensional ℝ E] in
theorem sum_spread_smul (h : IsStar p a b ρ) (s : Finset (Fin N)) :
    ∑ i, spread a s i • p i = ∑ i ∈ s, p i := by
  simp only [spread, Finset.sum_apply, Pi.sub_apply, Finset.sum_smul, sub_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_sub_distrib, h.sum_smul, sub_zero]
  simp [Pi.single_apply, ite_smul]

theorem spread_apply {s : Finset (Fin N)} {i : Fin N} (hi : a i = 0) :
    spread a s i = if i ∈ s then 1 else 0 := by
  simp [spread, hi, Finset.sum_apply, Pi.single_apply]

omit [FiniteDimensional ℝ E] in
theorem spread_ne_zero {s : Finset (Fin N)} {i : Fin N} (h : IsStar p a b ρ)
    (hi : spread a s i ≠ 0) : 0 < a i ∨ i ∈ s := by
  by_contra! h'
  rw [spread_apply (le_antisymm h'.1 (h.nonneg i)), if_neg h'.2] at hi
  exact hi rfl

/-- Every face lies in one of top dimension. -/
theorem exists_facet (h : IsStar p a b ρ) {s : Finset (Fin N)} (hs : IsFace a b s) :
    ∃ t, s ⊆ t ∧ IsFace a b t ∧ (core a ∪ t).card = finrank ℝ E + 1 := by
  classical
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun t => s ⊆ t ∧ IsFace a b t) Finset.card ⟨s, by simp [hs]⟩
  obtain ⟨hst, htf⟩ := (Finset.mem_filter.1 ht).2
  refine ⟨t, hst, htf, le_antisymm ?_ (not_lt.1 fun hlt => ?_)⟩
  · have h₁ := (h.affineIndependent htf).card_le_finrank_succ
    rw [Fintype.card_coe] at h₁
    exact h₁.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  obtain ⟨V, hV, hpV⟩ := h.exists_submodule (Nat.lt_succ_iff.1 hlt)
  obtain ⟨m, -, hm⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hV)
  set y := ∑ i ∈ t, p i with hy
  have hby : b y = spread a t := by
    rw [hy, ← h.sum_spread_smul]
    exact h.apply_sum_smul htf (h.sum_spread t) (fun i => h.spread_ne_zero) fun i hi => by
      rw [spread_apply hi]
      split_ifs <;> norm_num
  have h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ t, 0 < b (y + ε • m) i := by
    refine (Finset.eventually_all t).2 fun i hi => ?_
    have h₂ : Continuous fun ε : ℝ => b (y + ε • m) i :=
      (continuous_apply i).comp (h.continuous.comp (by fun_prop))
    refine (h₂.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_const_lt ?_
    obtain ⟨z, hz⟩ := htf
    rw [zero_smul, add_zero, hby, spread_apply (hz i hi).1, if_pos hi]
    exact one_pos
  obtain ⟨ε, hε, hε₀⟩ := (h₁.and self_mem_nhdsWithin).exists
  let t' := Finset.univ.filter fun i => a i = 0 ∧ 0 < b (y + ε • m) i
  have htt' : t ⊆ t' := fun i hi => by
    obtain ⟨z, hz⟩ := htf
    simp [t', (hz i hi).1, hε i hi]
  have ht' : t = t' := Finset.eq_of_subset_of_card_le htt' <| hmax t' <| by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hst.trans htt', y + ε • m, fun i hi => ?_⟩
    simpa [t'] using hi
  have h₂ : y + ε • m ∈ V := by
    rw [← h.sum_apply_smul (y + ε • m)]
    refine V.sum_mem fun i _ => ?_
    by_cases hi : i ∈ core a ∪ t
    · exact V.smul_mem _ (hpV i hi)
    · rw [Finset.mem_union, mem_core, not_or, not_lt] at hi
      have hai := le_antisymm hi.1 (h.nonneg i)
      have h₃ : ¬ 0 < b (y + ε • m) i := fun h₃ => hi.2 (ht' ▸ by simp [t', hai, h₃])
      rw [le_antisymm (not_lt.1 h₃) (h.apply_nonneg _ hai), zero_smul]
      exact V.zero_mem
  have h₃ : y ∈ V := V.sum_mem fun i hi => hpV i (Finset.mem_union_right _ hi)
  exact hm ((V.smul_mem_iff (ne_of_gt hε₀)).1 ((V.add_mem_iff_right h₃).1 h₂))

omit [FiniteDimensional ℝ E] in
/-- The coordinates near the corner of a face `w`, on a face `s` that contains it. -/
theorem eventually_apply (h : IsStar p a b ρ) {s w : Finset (Fin N)} (hs : IsFace a b s)
    (hw : w ⊆ s) {c : Fin N → ℝ} (hc : ∑ i, c i = 1) (hcs : ∀ i, c i ≠ 0 → 0 < a i ∨ i ∈ s)
    (h₀ : ∀ i ∉ w, a i = 0 → 0 ≤ c i) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      b (∑ i ∈ w, p i + t • ∑ i, c i • p i) = spread a w + t • (c - a) := by
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < 1 + t * c i := by
    refine eventually_all.2 fun i => ?_
    have h₂ : Continuous fun t : ℝ => 1 + t * c i := by fun_prop
    exact (h₂.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_const_lt (by simp)
  filter_upwards [h₁, self_mem_nhdsWithin] with t ht ht₀
  have ht₀ : 0 < t := ht₀
  rw [← h.apply_sum_smul (c := spread a w + t • (c - a)) hs]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_smul, Finset.sum_add_distrib,
      smul_assoc, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, h.sum_spread_smul,
      h.sum_smul, sub_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, h.sum_spread, hc, h.sum_eq_one]
    ring
  · intro i hi
    by_contra! h'
    have h₂ : a i = 0 := le_antisymm h'.1 (h.nonneg i)
    have h₃ : c i = 0 := by
      by_contra h₃
      exact (hcs i h₃).elim h'.1.not_gt h'.2
    refine hi ?_
    rw [Pi.add_apply, spread_apply h₂, if_neg fun h₄ => h'.2 (hw h₄)]
    simp [h₂, h₃]
  · intro i hi
    rw [Pi.add_apply, spread_apply hi]
    simp only [Pi.smul_apply, Pi.sub_apply, hi, sub_zero, smul_eq_mul]
    split_ifs with h₂
    · exact (ht i).le
    · rw [zero_add]
      exact mul_nonneg ht₀.le (h₀ i h₂ hi)

omit [FiniteDimensional ℝ E] in
/-- On the side of the wall `s.erase v` where `s` lies, `s` is the only face. -/
theorem eq_of_nonneg (h : IsStar p a b ρ) {s : Finset (Fin N)} (hs : IsFace a b s) {u v : Fin N}
    (hu : IsFace a b (insert u (s.erase v))) (hus : u ∉ s.erase v) {c : Fin N → ℝ}
    (hc : ∑ i, c i = 1) (hcs : ∀ i, c i ≠ 0 → 0 < a i ∨ i ∈ s) (hcp : ∑ i, c i • p i = p u)
    (hv : 0 ≤ c v) : u = v := by
  have hau : a u = 0 := by
    obtain ⟨z, hz⟩ := hu
    exact (hz u (Finset.mem_insert_self ..)).1
  have h₁ := h.eventually_apply hs (Finset.erase_subset v s) hc hcs fun i hi hai => by
    by_cases h₃ : c i = 0
    · exact h₃.ge
    · have h₄ := (hcs i h₃).resolve_left hai.le.not_gt
      obtain rfl : i = v := by
        by_contra h₅
        exact hi (Finset.mem_erase.2 ⟨h₅, h₄⟩)
      exact hv
  have h₂ := h.eventually_apply hu (Finset.subset_insert u _) (c := Pi.single u 1)
    (by simp [Pi.single_apply]) (fun i hi => .inr <| by
      obtain rfl : i = u := by
        by_contra h'
        exact hi (Pi.single_eq_of_ne h' _)
      exact Finset.mem_insert_self ..) fun i _ _ => by
        rw [Pi.single_apply]
        split_ifs <;> norm_num
  have hsing : ∑ i, (Pi.single u 1 : Fin N → ℝ) i • p i = p u := by
    simp [Pi.single_apply, ite_smul]
  obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
  rw [hcp] at h₁
  rw [hsing, h₁, add_right_inj] at h₂
  have h₃ := congrFun (sub_left_injective (smul_right_injective _ (ne_of_gt ht) h₂)) u
  rw [Pi.single_eq_same] at h₃
  by_contra h₄
  exact hus (Finset.mem_erase.2 ⟨h₄, (hcs u (h₃ ▸ one_ne_zero)).resolve_left hau.le.not_gt⟩)

omit [FiniteDimensional ℝ E] in
/-- Every wall of a face lies in another one. -/
theorem exists_ne_of_mem (h : IsStar p a b ρ) {s : Finset (Fin N)} (hs : IsFace a b s) {v : Fin N}
    (hv : v ∈ s) : ∃ u ≠ v, u ∉ s.erase v ∧ IsFace a b (insert u (s.erase v)) := by
  set w := s.erase v with hw
  have hav : a v = 0 := by
    obtain ⟨z, hz⟩ := hs
    exact (hz v hv).1
  have hws : w ⊆ s := Finset.erase_subset v s
  have hby : b (∑ i ∈ w, p i) = spread a w := by
    rw [← h.sum_spread_smul]
    exact h.apply_sum_smul hs (h.sum_spread w)
      (fun i hi => (h.spread_ne_zero hi).imp_right (@hws i)) fun i hi => by
        rw [spread_apply hi]
        split_ifs <;> norm_num
  have h₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ w, 0 < b (∑ i ∈ w, p i - t • p v) i := by
    refine (Finset.eventually_all w).2 fun i hi => ?_
    have h₂ : Continuous fun t : ℝ => b (∑ i ∈ w, p i - t • p v) i :=
      (continuous_apply i).comp (h.continuous.comp (by fun_prop))
    refine (h₂.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_const_lt ?_
    obtain ⟨z, hz⟩ := hs
    rw [zero_smul, sub_zero, hby, spread_apply (hz i (hws hi)).1, if_pos hi]
    exact one_pos
  obtain ⟨t, ht, ht₀⟩ := (h₁.and self_mem_nhdsWithin).exists
  have ht₀ : 0 < t := ht₀
  set z := ∑ i ∈ w, p i - t • p v with hz
  by_cases hex : ∃ u, u ≠ v ∧ u ∉ w ∧ a u = 0 ∧ 0 < b z u
  · obtain ⟨u, huv, huw, hau, hu⟩ := hex
    refine ⟨u, huv, huw, z, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨hau, hu⟩
    · obtain ⟨z', hz'⟩ := hs
      exact ⟨(hz' i (hws hi)).1, ht i hi⟩
  exfalso
  push Not at hex
  have h₂ : b z - spread a w + t • (Pi.single v 1 - a) = 0 := by
    refine h.eq_zero_of_sum_smul hs ?_ (fun i hi => ?_) ?_
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, h.sum_spread, h.sum_eq_one, h.sum_eq_zero]
      simp [Pi.single_apply]
    · by_contra! h'
      have h₃ : a i = 0 := le_antisymm h'.1 (h.nonneg i)
      have h₄ : i ≠ v := fun h₄ => h'.2 (h₄ ▸ hv)
      have h₅ : i ∉ w := fun h₅ => h'.2 (hws h₅)
      refine hi ?_
      rw [Pi.add_apply, Pi.sub_apply, spread_apply h₃, if_neg h₅,
        le_antisymm (hex i h₄ h₅ h₃) (h.apply_nonneg z h₃)]
      simp [h₃, h₄]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_smul, Finset.sum_add_distrib,
        smul_assoc, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, h.sum_spread_smul,
        h.sum_smul, h.sum_apply_smul, hz]
      simp [Pi.single_apply, ite_smul]
  have h₃ := congrFun h₂ v
  have h₄ := h.apply_nonneg z hav
  rw [Pi.add_apply, Pi.sub_apply, spread_apply hav, if_neg (Finset.notMem_erase v s)] at h₃
  simp only [sub_zero, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, hav, smul_eq_mul, mul_one,
    Pi.zero_apply] at h₃
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem card_core_union {s : Finset (Fin N)} (hs : IsFace a b s) :
    (core a ∪ s).card = (core a).card + s.card := by
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun i hi his => ?_)
  obtain ⟨z, hz⟩ := hs
  exact (mem_core.1 hi).ne' (hz i his).1

/-- Faces of top dimension with a common wall lie on different sides of it. -/
theorem exists_dual (h : IsStar p a b ρ) {s : Finset (Fin N)} (hs : IsFace a b s)
    (hc : (core a ∪ s).card = finrank ℝ E + 1) {v : Fin N} (hv : v ∈ s) :
    ∃ ψ : E →ₗ[ℝ] ℝ, (∀ i ∈ core a ∪ s.erase v, ψ (p i) = 0) ∧ ψ (p v) = 1 ∧
      ∀ u ≠ v, u ∉ s.erase v → IsFace a b (insert u (s.erase v)) → ψ (p u) < 0 := by
  have hws : s.erase v ⊆ s := Finset.erase_subset v s
  have hw : IsFace a b (s.erase v) := by
    obtain ⟨z, hz⟩ := hs
    exact ⟨z, fun i hi => hz i (hws hi)⟩
  have hcw : (core a ∪ s.erase v).card ≤ finrank ℝ E := by
    rw [card_core_union hs] at hc
    rw [card_core_union hw, Finset.card_erase_of_mem hv]
    have := Finset.card_pos.2 ⟨v, hv⟩
    omega
  obtain ⟨V, hV, hpV⟩ := h.exists_submodule hcw
  have hvV : p v ∉ V := fun hvV => hV <| eq_top_iff.2 fun x _ => by
    obtain ⟨c, -, hcs, rfl⟩ := h.exists_sum_smul_eq hs hc x
    refine V.sum_mem fun i _ => ?_
    by_cases hi : c i = 0
    · rw [hi, zero_smul]
      exact V.zero_mem
    · by_cases hiv : i = v
      · exact V.smul_mem _ (hiv ▸ hvV)
      · exact V.smul_mem _ (hpV i (Finset.mem_union.2 ((hcs i hi).imp mem_core.2 fun h' =>
          Finset.mem_erase.2 ⟨hiv, h'⟩)))
  obtain ⟨f, hf, hVf⟩ := Submodule.exists_le_ker_of_notMem hvV
  have hψ : ∀ i ∈ core a ∪ s.erase v, ((f (p v))⁻¹ • f) (p i) = 0 := fun i hi => by
    rw [LinearMap.smul_apply, LinearMap.mem_ker.1 (hVf (hpV i hi)), smul_zero]
  have hψv : ((f (p v))⁻¹ • f) (p v) = 1 := by
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf]
  refine ⟨(f (p v))⁻¹ • f, hψ, hψv, fun u huv hu hus => ?_⟩
  obtain ⟨c, hc₁, hcs, hcp⟩ := h.exists_sum_smul_eq hs hc (p u)
  have h₁ : ((f (p v))⁻¹ • f) (p u) = c v := by
    rw [← hcp, map_sum, Finset.sum_eq_single v]
    · rw [map_smul, hψv, smul_eq_mul, mul_one]
    · intro i _ hiv
      rw [map_smul]
      by_cases hi : c i = 0
      · rw [hi, zero_smul]
      · rw [hψ i (Finset.mem_union.2 ((hcs i hi).imp mem_core.2 fun h' =>
          Finset.mem_erase.2 ⟨hiv, h'⟩)), smul_zero]
    · exact fun h' => (h' (Finset.mem_univ v)).elim
  rw [h₁]
  by_contra! h₂
  exact huv (h.eq_of_nonneg hs hus hu hc₁ hcs hcp h₂)

/-- A wall lies in no third face of top dimension. -/
theorem eq_of_insert (h : IsStar p a b ρ) {s : Finset (Fin N)} (hs : IsFace a b s)
    (hc : (core a ∪ s).card = finrank ℝ E + 1) {v : Fin N} (hv : v ∈ s) {u u' : Fin N} (hu : u ≠ v)
    (hus : u ∉ s.erase v) (huf : IsFace a b (insert u (s.erase v))) (hu' : u' ≠ v)
    (hus' : u' ∉ s.erase v) (huf' : IsFace a b (insert u' (s.erase v))) : u = u' := by
  by_contra hne
  obtain ⟨ψ, hψ, -, hψu⟩ := h.exists_dual hs hc hv
  have hcu : (core a ∪ insert u (s.erase v)).card = finrank ℝ E + 1 := by
    rw [card_core_union huf, Finset.card_insert_of_notMem hus, Finset.card_erase_of_mem hv, ← hc,
      card_core_union hs]
    have := Finset.card_pos.2 ⟨v, hv⟩
    omega
  have he : (insert u (s.erase v)).erase u = s.erase v := Finset.erase_insert hus
  obtain ⟨ψ', hψ', hψv', hψu'⟩ := h.exists_dual huf hcu (Finset.mem_insert_self ..)
  rw [he] at hψ' hψu'
  obtain ⟨c, hc₁, hcs, hcp⟩ := h.exists_sum_smul_eq huf hcu (p u')
  have key : ∀ f : E →ₗ[ℝ] ℝ, (∀ i ∈ core a ∪ s.erase v, f (p i) = 0) →
      f (p u') = c u * f (p u) := fun f hf => by
    rw [← hcp, map_sum, Finset.sum_eq_single u]
    · rw [map_smul, smul_eq_mul]
    · intro i _ hiv
      rw [map_smul]
      by_cases hi : c i = 0
      · rw [hi, zero_smul]
      · rw [hf i (Finset.mem_union.2 ((hcs i hi).imp mem_core.2 fun h' =>
          (Finset.mem_insert.1 h').resolve_left hiv)), smul_zero]
    · exact fun h' => (h' (Finset.mem_univ u)).elim
  have h₁ := key ψ hψ
  have h₂ := key ψ' hψ'
  have h₃ := hψu u hu hus huf
  have h₄ := hψu u' hu' hus' huf'
  have h₅ := hψu' u' (Ne.symm hne) hus' huf'
  rw [hψv', mul_one] at h₂
  nlinarith

/-! ### The size of the star -/

omit [FiniteDimensional ℝ E] in
theorem le_iff (h : IsStar p a b ρ) {z : E} {r : ℝ} : ρ z ≤ r ↔ ∀ i, 0 ≤ b z i + r * a i := by
  constructor
  · intro hr i
    have := mul_le_mul_of_nonneg_right hr (h.nonneg i)
    linarith [h.add_nonneg z i]
  · intro hr
    obtain ⟨i, hi, hi'⟩ := h.exists_eq_zero z
    have := hr i
    by_contra! h'
    nlinarith [mul_pos (sub_pos.2 h') hi]

omit [FiniteDimensional ℝ E] in
theorem exists_lipschitzWith (h : IsStar p a b ρ) : ∃ C, LipschitzWith C ρ := by
  obtain ⟨C, hC⟩ := h.lipschitz
  have hM : ∀ i, 0 ≤ (a i)⁻¹ := fun i => inv_nonneg.2 (h.nonneg i)
  let M : NNReal := ⟨∑ i, (a i)⁻¹, Finset.sum_nonneg fun i _ => hM i⟩
  refine ⟨M * C, LipschitzWith.of_le_add_mul _ fun x y => h.le_iff.2 fun i => ?_⟩
  rcases (h.nonneg i).eq_or_lt with hi | hi
  · rw [← hi, mul_zero, add_zero]
    exact h.apply_nonneg x hi.symm
  · have h₁ : |b x i - b y i| ≤ C * dist x y :=
      (dist_le_pi_dist (b x) (b y) i).trans (hC.dist_le_mul x y)
    have h₂ : (a i)⁻¹ ≤ M :=
      Finset.single_le_sum (f := fun i => (a i)⁻¹) (fun i _ => hM i) (Finset.mem_univ i)
    have h₃ : 1 ≤ M * a i := by
      rw [← inv_mul_cancel₀ hi.ne']
      exact mul_le_mul_of_nonneg_right h₂ hi.le
    have h₄ : 0 ≤ C * dist x y := by positivity
    have h₅ := h.add_nonneg y i
    rw [NNReal.coe_mul]
    nlinarith [neg_abs_le (b x i - b y i), mul_le_mul_of_nonneg_left h₃ h₄]

omit [FiniteDimensional ℝ E] in
/-- The coordinates of the star, prolonged beyond its boundary, are Lipschitz. -/
theorem isLipschitzAt (h : IsStar p a b ρ) (z : E) :
    IsLipschitzAt 𝓘(ℝ, E) (fun z => b z + max 1 (ρ z) • a) z := by
  obtain ⟨C, hC⟩ := h.lipschitz
  obtain ⟨C', hC'⟩ := h.exists_lipschitzWith
  have h₁ := hC.add ((ContinuousLinearMap.toSpanSingleton ℝ a).lipschitz.comp (hC'.const_max 1))
  exact ⟨_, univ, univ_mem, h₁.lipschitzOnWith⟩

omit [FiniteDimensional ℝ E] in
/-- The coordinates of the star change linearly, also near its boundary. -/
theorem hasVerticesAt (h : IsStar p a b ρ) {z : E} (hz : ρ z ≤ 1) :
    HasVerticesAt p (fun z => b z + max 1 (ρ z) • a) z := by
  intro e he hes
  have hes' : ∀ i, e i ≠ 0 → 0 < b z i + a i := fun i hi => by
    simpa [max_eq_left hz] using hes i hi
  have h₁ := h.apply_add z e he fun i hi => by
    by_contra! h'
    linarith [hes' i hi]
  have h₂ : ∀ᶠ q : E × ℝ in 𝓝 (z, 0), ∀ i, e i ≠ 0 → 0 < b q.1 i + a i ∧
      0 < b (q.1 + q.2 • ∑ i, e i • p i) i + a i := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : e i = 0
    · exact .of_forall fun _ h' => (h' hi).elim
    have h₃ : Continuous fun q : E × ℝ => b q.1 i + a i :=
      ((continuous_apply i).comp (h.continuous.comp continuous_fst)).add continuous_const
    have h₄ : Continuous fun q : E × ℝ => b (q.1 + q.2 • ∑ i, e i • p i) i + a i :=
      ((continuous_apply i).comp (h.continuous.comp (by fun_prop))).add continuous_const
    filter_upwards [(h₃.tendsto (z, 0)).eventually_const_lt (hes' i hi),
      (h₄.tendsto (z, 0)).eventually_const_lt (by simpa using hes' i hi)] with q h₅ h₆ _
    exact ⟨h₅, h₆⟩
  filter_upwards [h₁, h₂] with q h₁ h₂
  have h₃ : max 1 (ρ (q.1 + q.2 • ∑ i, e i • p i)) = max 1 (ρ q.1) := by
    refine eq_of_forall_ge_iff fun r => ?_
    rw [max_le_iff, max_le_iff, h.le_iff, h.le_iff]
    refine and_congr_right fun hr => forall_congr' fun i => ?_
    by_cases hi : e i = 0
    · rw [h₁]
      simp [hi]
    · have := mul_le_mul_of_nonneg_right hr (h.nonneg i)
      obtain ⟨h₄, h₅⟩ := h₂ i hi
      exact iff_of_true (by linarith) (by linarith)
  show b _ + _ • a = b _ + _ • a + _
  rw [h₃, h₁]
  abel

/-! ### The link -/

open scoped Classical in
/-- The faces of top dimension. -/
def facets (a : Fin N → ℝ) (b : E → Fin N → ℝ) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun s => IsFace a b s ∧ (core a ∪ s).card = finrank ℝ E + 1

omit [FiniteDimensional ℝ E] in
theorem mem_facets {s : Finset (Fin N)} :
    s ∈ facets a b ↔ IsFace a b s ∧ (core a ∪ s).card = finrank ℝ E + 1 := by simp [facets]

omit [FiniteDimensional ℝ E] in
theorem insert_mem_facets {s : Finset (Fin N)} (hs : s ∈ facets a b) {u v : Fin N} (hv : v ∈ s)
    (hu : u ∉ s.erase v) (huf : IsFace a b (insert u (s.erase v))) :
    insert u (s.erase v) ∈ facets a b := by
  obtain ⟨hs, hc⟩ := mem_facets.1 hs
  refine mem_facets.2 ⟨huf, ?_⟩
  rw [card_core_union huf, Finset.card_insert_of_notMem hu, Finset.card_erase_of_mem hv, ← hc,
    card_core_union hs]
  have := Finset.card_pos.2 ⟨v, hv⟩
  omega

/-- The link of the simplex at the origin has no boundary. -/
theorem sum_facets (h : IsStar p a b ρ) :
    ∑ s ∈ facets a b, ∑ v ∈ s, simplex (s.erase v) = (0 : Chain (Fin N)) := by
  rw [Finset.sum_sigma']
  have hex : ∀ x ∈ (facets a b).sigma fun s => s, ∃ u ≠ x.2, u ∉ x.1.erase x.2 ∧
      IsFace a b (insert u (x.1.erase x.2)) := fun x hx =>
    h.exists_ne_of_mem (mem_facets.1 (Finset.mem_sigma.1 hx).1).1 (Finset.mem_sigma.1 hx).2
  refine Finset.sum_involution (fun x hx => ⟨insert (hex x hx).choose (x.1.erase x.2),
    (hex x hx).choose⟩) (fun x hx => ?_) (fun x hx _ hxx => ?_) (fun x hx => ?_) fun x hx => ?_
  · rw [Finset.erase_insert (hex x hx).choose_spec.2.1]
    exact ZModModule.add_self _
  · exact (hex x hx).choose_spec.1 (congrArg Sigma.snd hxx)
  · obtain ⟨hs, hv⟩ := Finset.mem_sigma.1 hx
    obtain ⟨-, hu, huf⟩ := (hex x hx).choose_spec
    exact Finset.mem_sigma.2 ⟨insert_mem_facets hs hv hu huf, Finset.mem_insert_self ..⟩
  · obtain ⟨s, v⟩ := x
    obtain ⟨hs, hv⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hne, hu, huf⟩ := (hex _ hx).choose_spec
    set u := (hex _ hx).choose with hu_def
    have hm := insert_mem_facets hs hv hu huf
    have he : (insert u (s.erase v)).erase u = s.erase v := Finset.erase_insert hu
    have hx' : (⟨insert u (s.erase v), u⟩ : Σ _ : Finset (Fin N), Fin N) ∈
        (facets a b).sigma fun s => s := Finset.mem_sigma.2 ⟨hm, Finset.mem_insert_self ..⟩
    obtain ⟨hne', hu', huf'⟩ := (hex _ hx').choose_spec
    have h₁ : (hex _ hx').choose = v := by
      obtain ⟨hsf, hsc⟩ := mem_facets.1 hm
      refine h.eq_of_insert hsf hsc (Finset.mem_insert_self ..) hne' hu' huf' hne.symm ?_ ?_
      · rw [he]
        exact Finset.notMem_erase v s
      · rw [he, Finset.insert_erase hv]
        exact (mem_facets.1 hs).1
    show (⟨insert (hex _ hx').choose ((insert u (s.erase v)).erase u), (hex _ hx').choose⟩ :
      Σ _ : Finset (Fin N), Fin N) = ⟨s, v⟩
    rw [h₁, he, Finset.insert_erase hv]

variable [DecidableEq E]

/-- The chain of the faces of top dimension. -/
theorem exists_chain (h : IsStar p a b ρ) (hp : Function.Injective p) : ∃ L : Chain E, bd L = 0 ∧
    ∀ s, s ∈ L.support ↔ ∃ t ∈ facets a b, t.image p = s := by
  let L₀ : Chain (Fin N) := ∑ s ∈ facets a b, simplex s
  have hL₀ : L₀.support = facets a b := by
    ext s
    simp [L₀, Finsupp.single_apply]
  have hinj : ∀ P : Finset (Fin N), Set.InjOn p P := fun P => hp.injOn
  refine ⟨L₀.mapDomain (Finset.image p), ?_, fun s => ?_⟩
  · rw [bd_mapDomain fun s _ => hinj s, map_sum]
    simp only [bd_simplex, h.sum_facets, Finsupp.mapDomain_zero]
  · rw [support_mapDomain (P := Finset.univ) (hinj _) fun s _ => Finset.subset_univ s, hL₀,
      Finset.mem_image]

omit [FiniteDimensional ℝ E] in
/-- Convex weights on a simplex of the star. -/
theorem weights_eq (h : IsStar p a b ρ) (hp : Function.Injective p) {s : Finset (Fin N)}
    (hs : IsFace a b s) {y : E →₀ ℝ} (hy₀ : ∀ v, 0 ≤ y v) (hy₁ : mass y = 1)
    (hys : y.support ⊆ (core a ∪ s).image p) :
    (∀ i, b (point y) i + a i = y (p i)) ∧ ρ (point y) ≤ 1 := by
  have h₀ : ∀ i ∉ core a ∪ s, y (p i) = 0 := fun i hi => by
    by_contra h'
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (hys (Finsupp.mem_support_iff.2 h'))
    exact hi (hp hji ▸ hj)
  have h₁ : ∑ i, y (p i) = 1 := by
    rw [← hy₁, mass_eq_sum hys, Finset.sum_image hp.injOn]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h₀ i hi).symm
  have h₂ : ∑ i, y (p i) • p i = point y := by
    rw [point_eq_sum hys, Finset.sum_image hp.injOn]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [h₀ i hi, zero_smul]).symm
  have h₃ : b (point y) = fun i => y (p i) - a i := by
    have h₄ : ∑ i, (y (p i) - a i) • p i = point y := by
      simp only [sub_smul, Finset.sum_sub_distrib, h.sum_smul, sub_zero, h₂]
    rw [← h₄]
    refine h.apply_sum_smul hs ?_ (fun i hi => ?_) fun i hi => ?_
    · rw [Finset.sum_sub_distrib, h₁, h.sum_eq_one, sub_self]
    · by_contra! h'
      refine hi ?_
      rw [h₀ i fun h₅ => (Finset.mem_union.1 h₅).elim (fun h₅ => h'.1.not_gt (mem_core.1 h₅)) h'.2,
        le_antisymm h'.1 (h.nonneg i), sub_zero]
    · rw [hi, sub_zero]
      exact hy₀ _
  refine ⟨fun i => by rw [h₃, sub_add_cancel], h.le_iff.2 fun i => ?_⟩
  rw [h₃, one_mul, sub_add_cancel]
  exact hy₀ _

omit [FiniteDimensional ℝ E] in
theorem isInner (h : IsStar p a b ρ) (hp : Function.Injective p) :
    IsInner ((core a).image p) 0 := by
  refine ⟨Function.extend p a 0, fun v hv => ?_, ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    rw [hp.extend_apply]
    exact mem_core.1 hi
  · simp only [Finset.sum_image hp.injOn, hp.extend_apply]
    rw [← h.sum_eq_one]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      le_antisymm (not_lt.1 fun h' => hi (mem_core.2 h')) (h.nonneg i)
  · simp only [Finset.sum_image hp.injOn, hp.extend_apply]
    rw [← h.sum_smul]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [le_antisymm (not_lt.1 fun h' => hi (mem_core.2 h')) (h.nonneg i), zero_smul]

/-- **The complex of a linear star** is the join of the simplex with the origin inside and of its
link, which is a closed chain whose simplices lie on different sides of their common walls. -/
theorem exists_link (h : IsStar p a b ρ) (hp : Function.Injective p) : ∃ L : Chain E, bd L = 0 ∧
    (∀ s ∈ L.support, Disjoint ((core a).image p) s ∧
      ((core a).image p ∪ s).card = finrank ℝ E + 1 ∧
        AffineIndependent ℝ ((↑) : ↥((core a).image p ∪ s) → E)) ∧
    (∀ s ∈ L.support, ∀ t ∈ L.support, ∀ v ∈ s, ∀ u ∈ t, s.erase v = t.erase u → v ≠ u →
      ∃ φ : E →ᵃ[ℝ] ℝ, (∀ y ∈ (core a).image p ∪ s.erase v, φ y = 0) ∧ 0 < φ v ∧ φ u < 0) ∧
    point '' weights (join (simplex ((core a).image p)) L) = {z | ρ z ≤ 1} ∧
    IsEmbedded (join (simplex ((core a).image p)) L) ∧
    IsCoordinates p (fun z => b z + max 1 (ρ z) • a) (join (simplex ((core a).image p)) L) := by
  obtain ⟨L, hL₀, hL⟩ := h.exists_chain hp
  have hdis : ∀ s ∈ facets a b, Disjoint ((core a).image p) (s.image p) := fun s hs => by
    rw [Finset.disjoint_image hp]
    refine Finset.disjoint_left.2 fun i hi his => ?_
    obtain ⟨z, hz⟩ := (mem_facets.1 hs).1
    exact (mem_core.1 hi).ne' (hz i his).1
  have hJ : ∀ F, F ∈ (join (simplex ((core a).image p)) L).support ↔
      ∃ s ∈ facets a b, (core a ∪ s).image p = F := fun F => by
    rw [mem_support_join_iff (· ∈ (core a).image p)]
    · simp [hL, Finset.image_union]
    · intro t ht v hv
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at ht
      exact ht ▸ hv
    · intro t ht v hv hv'
      obtain ⟨s, hs, rfl⟩ := (hL t).1 ht
      exact Finset.disjoint_left.1 (hdis s hs) hv' hv
  have hw : ∀ y ∈ weights (join (simplex ((core a).image p)) L),
      (∀ i, b (point y) i + a i = y (p i)) ∧ ρ (point y) ≤ 1 := by
    rintro y ⟨hy₀, hy₁, F, hF, hyF⟩
    obtain ⟨s, hs, rfl⟩ := (hJ F).1 hF
    exact h.weights_eq hp (mem_facets.1 hs).1 hy₀ hy₁ hyF
  have hw' : ∀ y ∈ weights (join (simplex ((core a).image p)) L), ∀ v, y v ≠ 0 → v ∈ range p := by
    rintro y ⟨-, -, F, hF, hyF⟩ v hv
    obtain ⟨s, -, rfl⟩ := (hJ F).1 hF
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hyF (Finsupp.mem_support_iff.2 hv))
    exact ⟨i, rfl⟩
  refine ⟨L, hL₀, fun s hs => ?_, fun s hs t ht v hv u hu hst hne => ?_, ?_, ⟨fun F hF => ?_,
    fun y hy y' hy' hyy' => ?_⟩, ⟨fun y hy i => ?_, fun y hy => h.hasVerticesAt (hw y hy).2,
      fun y _ => h.isLipschitzAt _⟩⟩
  · obtain ⟨s, hf, rfl⟩ := (hL s).1 hs
    obtain ⟨hsf, hsc⟩ := mem_facets.1 hf
    rw [← Finset.image_union, Finset.card_image_of_injective _ hp]
    refine ⟨hdis s hf, hsc, ?_⟩
    have := (h.affineIndependent hsf).range
    refine this.mono ?_
    rintro _ hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨⟨i, hi⟩, rfl⟩
  · obtain ⟨s, hf, rfl⟩ := (hL s).1 hs
    obtain ⟨t, hf', rfl⟩ := (hL t).1 ht
    obtain ⟨v, hvs, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨u, hut, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨hsf, hsc⟩ := mem_facets.1 hf
    have hst' : s.erase v = t.erase u := by
      refine Finset.image_injective hp ?_
      rwa [Finset.image_erase hp, Finset.image_erase hp]
    have hvu : u ≠ v := fun h' => hne (h' ▸ rfl)
    obtain ⟨ψ, hψ, hψv, hψu⟩ := h.exists_dual hsf hsc hvs
    refine ⟨ψ.toAffineMap, fun y hy => ?_, ?_, ?_⟩
    · rw [← Finset.image_erase hp, ← Finset.image_union] at hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact hψ i hi
    · show 0 < ψ (p v)
      rw [hψv]
      exact one_pos
    · refine hψu u hvu ?_ ?_
      · rw [hst']
        exact Finset.notMem_erase u t
      · rw [hst', Finset.insert_erase hut]
        exact (mem_facets.1 hf').1
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (hw y hy).2
    · let s := Finset.univ.filter fun i => a i = 0 ∧ 0 < b z i
      obtain ⟨t, hst, htf, htc⟩ := h.exists_facet (s := s) ⟨z, fun i hi => by simpa [s] using hi⟩
      have h₀ : ∀ i, 0 ≤ b z i + a i := fun i => by simpa using h.le_iff.1 hz i
      have h₁ : ∀ i ∉ core a ∪ t, b z i + a i = 0 := fun i hi => by
        rw [Finset.mem_union, mem_core, not_or, not_lt] at hi
        have hai := le_antisymm hi.1 (h.nonneg i)
        have h₂ : ¬ 0 < b z i := fun h₂ => hi.2 (hst (by simp [s, hai, h₂]))
        rw [hai, add_zero]
        exact le_antisymm (not_lt.1 h₂) (h.apply_nonneg z hai)
      have hinj : ∀ i, Function.extend p (fun i => b z i + a i) 0 (p i) = b z i + a i :=
        fun i => hp.extend_apply _ _ i
      refine ⟨weigh ((core a ∪ t).image p) (Function.extend p (fun i => b z i + a i) 0),
        weigh_mem_weights ((hJ _).2 ⟨t, mem_facets.2 ⟨htf, htc⟩, rfl⟩) (fun v hv => ?_) ?_, ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
        rw [hinj]
        exact h₀ i
      · rw [Finset.sum_image hp.injOn]
        simp only [hinj]
        rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h₁ i hi, Finset.sum_add_distrib,
          h.sum_eq_zero, h.sum_eq_one, zero_add]
      · rw [point_weigh, Finset.sum_image hp.injOn]
        simp only [hinj]
        rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [h₁ i hi, zero_smul]]
        simp only [add_smul, Finset.sum_add_distrib, h.sum_apply_smul, h.sum_smul, add_zero]
  · obtain ⟨s, hs, rfl⟩ := (hJ F).1 hF
    rw [Finset.card_image_of_injective _ hp]
    exact (mem_facets.1 hs).2
  · ext v
    by_cases hv : v ∈ range p
    · obtain ⟨i, rfl⟩ := hv
      rw [← (hw y hy).1, ← (hw y' hy').1, hyy']
    · rw [not_not.1 (mt (hw' y hy v) hv), not_not.1 (mt (hw' y' hy' v) hv)]
  · obtain ⟨h₁, h₂⟩ := hw y hy
    rw [← h₁, Pi.add_apply, Pi.smul_apply, max_eq_left h₂, one_smul]

end IsStar

end DefectTQFT.Linear
