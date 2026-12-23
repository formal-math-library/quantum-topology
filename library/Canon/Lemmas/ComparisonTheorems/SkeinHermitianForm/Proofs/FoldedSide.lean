/-
Two copies of a side of a surface as the result of surgery on the rims of discs of the side.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Basic

/-!
# Surgery on the rims of discs gives two copies of the side

Let a surface cut a closed space into the sides `H` and `V`, and let `B` be what thick discs leave
of `H`.  Suppose that `V` and the thick discs together fold into `B`, so that the points of the
surface outside the thick discs do not move.  Take solid tori about the rims of the discs out of the
space and glue them back with the two angles exchanged, so that the parallels of the rims on the
surface become meridians.  The result is two copies of `H` glued along the surface: the first copy
of `H` is the side itself, the folded part goes into the second copy, and the new solid tori fill
the rest.

## Main definitions

* `ComparisonTheorems.SkeinHermitianForm.IsSlabFold`: coordinates about discs of `H` and the fold.
* `ComparisonTheorems.SkeinHermitianForm.IsRimSurgery`: the surgery on the rims in these coordinates.

## Main result

* `ComparisonTheorems.SkeinHermitianForm.IsSlabFold.exists_surgeryMap`: the map from the result of the
  surgery into two copies of `H`; it is injective, and on `H` outside the tori it is the first
  inclusion.
-/

open Set Metric Function Topology Complex

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

/-- If two continuous maps of a compact space have the same fibres and the first one is onto a
Hausdorff space, then the second one is the first followed by a continuous injective map. -/
theorem exists_continuous_injective_of_fibres {Z M N : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace M] [T2Space M] [TopologicalSpace N] {a : Z → M} {b : Z → N}
    (ha : Continuous a) (hb : Continuous b) (hs : Surjective a)
    (h : ∀ z w, a z = a w ↔ b z = b w) :
    ∃ G : M → N, Continuous G ∧ Injective G ∧ ∀ z, G (a z) = b z := by
  have hq : IsQuotientMap a := ha.isClosedMap.isQuotientMap ha hs
  have key : ∀ z, b (surjInv hs (a z)) = b z := fun z => (h _ _).1 (surjInv_eq hs _)
  refine ⟨fun m => b (surjInv hs m), hq.continuous_iff.2 (hb.congr fun z => (key z).symm),
    fun m m' e => ?_, key⟩
  rw [← surjInv_eq hs m, ← surjInv_eq hs m']
  exact (h _ _).2 e

/-- The region of `ℂ × ℝ` made of the thickened disc `‖v‖ ≤ 1 + ε`, `|x| ≤ ε`. -/
def discBox (ε : ℝ) : Set (ℂ × ℝ) := closedBall 0 (1 + ε) ×ˢ Icc (-ε) ε

variable {X M N : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]

/-- The space `X` is cut into the sides `H` and `V`.  The maps `c i` are disjoint coordinates about
discs of `H`, and the map `θ` folds `K`, which contains `V` and the slabs, into the part `B` of
`H` that the open slabs leave, without moving the points common to `K` and `B`. -/
structure IsSlabFold {n : ℕ} (H V K B : Set X) (c : Fin n → ℂ × ℝ → X) (ε : ℝ) (θ : X → X) :
    Prop where
  pos : 0 < ε
  lt_one : ε < 1
  continuousOn : ∀ i, ContinuousOn (c i) (discBox ε)
  eq_of_eq : ∀ i j, ∀ p ∈ discBox ε, ∀ q ∈ discBox ε, c i p = c j q → i = j ∧ p = q
  mem_fst_iff : ∀ i, ∀ p ∈ discBox ε, c i p ∈ H ↔ ‖p.1‖ ≤ 1
  mem_snd_iff : ∀ i, ∀ p ∈ discBox ε, c i p ∈ V ↔ 1 ≤ ‖p.1‖
  mem_rest_iff : ∀ i, ∀ p ∈ discBox ε, ‖p.1‖ ≤ 1 → (c i p ∈ B ↔ |p.2| = ε)
  rest_subset : B ⊆ H
  snd_subset : V ⊆ K
  mem_folded : ∀ i, ∀ p ∈ discBox ε, c i p ∈ K
  continuous_fold : Continuous θ
  injective_fold : Injective θ
  mapsTo : MapsTo θ K B
  fixed : ∀ x ∈ K, x ∈ B → θ x = x

variable {n : ℕ} {H V K B : Set X} {c : Fin n → ℂ × ℝ → X} {ε : ℝ} {θ : X → X}

/-- The point of the disc coordinates with the radius `2 - ‖v‖` on the ray of `v`. -/
def reflectRim (q : ℂ × ℝ) : ℂ × ℝ := ((2 / ‖q.1‖ - 1) • q.1, q.2)

/-- Reflection in the rim changes the radius `ρ` to `2 - ρ`. -/
theorem norm_reflectRim {q : ℂ × ℝ} (h0 : 0 < ‖q.1‖) (h2 : ‖q.1‖ ≤ 2) :
    ‖(reflectRim q).1‖ = 2 - ‖q.1‖ := by
  have h : 0 ≤ 2 / ‖q.1‖ - 1 := by rw [sub_nonneg, one_le_div h0]; exact h2
  rw [reflectRim, norm_smul, Real.norm_of_nonneg h]
  field_simp

/-- Points of the rim are not moved. -/
theorem reflectRim_of_norm_eq_one {q : ℂ × ℝ} (h : ‖q.1‖ = 1) : reflectRim q = q := by
  rw [reflectRim, h]
  norm_num

/-- Reflection in the rim does not identify points. -/
theorem eq_of_reflectRim_eq {p q : ℂ × ℝ} (hp : 0 < ‖p.1‖) (hp2 : ‖p.1‖ < 2) (hq : 0 < ‖q.1‖)
    (hq2 : ‖q.1‖ < 2) (h : reflectRim p = reflectRim q) : p = q := by
  have h1 : ‖p.1‖ = ‖q.1‖ := by
    have := congrArg (fun r : ℂ × ℝ => ‖r.1‖) h
    simp only [norm_reflectRim hp hp2.le, norm_reflectRim hq hq2.le] at this
    linarith
  have h2 : 2 / ‖q.1‖ - 1 ≠ 0 := by
    have : 1 < 2 / ‖q.1‖ := by rw [one_lt_div hq]; exact hq2
    linarith
  have h3 := congrArg Prod.fst h
  have h4 := congrArg Prod.snd h
  simp only [reflectRim, h1] at h3
  exact Prod.ext (smul_right_injective ℂ h2 h3) h4

namespace IsSlabFold

variable (h : IsSlabFold H V K B c ε θ)
include h

/-- The coordinates have norm less than two. -/
theorem norm_lt_two {q : ℂ × ℝ} (hq : q ∈ discBox ε) : ‖q.1‖ < 2 := by
  have := mem_closedBall_zero_iff.1 hq.1
  linarith [h.lt_one]

/-- Reflection in the rim takes outer points of the region to inner points of it. -/
theorem reflectRim_mem {q : ℂ × ℝ} (hq : q ∈ discBox ε) (h1 : 1 ≤ ‖q.1‖) :
    reflectRim q ∈ discBox ε ∧ ‖(reflectRim q).1‖ = 2 - ‖q.1‖ := by
  have hn := norm_reflectRim (by linarith) (h.norm_lt_two hq).le
  exact ⟨⟨mem_closedBall_zero_iff.2 (by linarith [h.pos]), hq.2⟩, hn⟩

/-- Where the folded part comes to lie in itself it has not been moved. -/
theorem eq_of_fold_eq {k x : X} (hk : k ∈ K) (hx : x ∈ K) (he : θ k = x) : k = x ∧ x ∈ B := by
  have hxB : x ∈ B := he ▸ h.mapsTo hk
  exact ⟨h.injective_fold (he.trans (h.fixed x hx hxB).symm), hxB⟩

end IsSlabFold

/-- The coordinates of a disc in two copies `i₁`, `i₂` of the side `H`: the disc lies in the second
copy, and beyond the rim the coordinates go on in the first one. -/
def unfold (i₁ i₂ : X → N) (c : ℂ × ℝ → X) (q : ℂ × ℝ) : N :=
  if ‖q.1‖ ≤ 1 then i₂ (c q) else i₁ (c (reflectRim q))

section Unfold

variable {i₁ i₂ : X → N} (h : IsSlabFold H V K B c ε θ)
  (hg : ∀ x ∈ H, ∀ y ∈ H, i₁ x = i₂ y ↔ x = y ∧ x ∈ V)
include h hg

omit [TopologicalSpace N] in
/-- The two descriptions of the unfolded coordinates agree on the rim. -/
theorem unfold_of_one_le {i : Fin n} {q : ℂ × ℝ} (hq : q ∈ discBox ε) (h1 : 1 ≤ ‖q.1‖) :
    unfold i₁ i₂ (c i) q = i₁ (c i (reflectRim q)) := by
  unfold unfold
  split_ifs with h2
  · have h3 := le_antisymm h2 h1
    rw [reflectRim_of_norm_eq_one h3]
    exact ((hg _ ((h.mem_fst_iff i q hq).2 h2) _ ((h.mem_fst_iff i q hq).2 h2)).2
      ⟨rfl, (h.mem_snd_iff i q hq).2 h1⟩).symm
  · rfl

/-- The unfolded coordinates are continuous. -/
theorem continuousOn_unfold (h₁ : ContinuousOn i₁ H) (h₂ : ContinuousOn i₂ H) (i : Fin n) :
    ContinuousOn (unfold i₁ i₂ (c i)) (discBox ε) := by
  have hc1 : IsClosed {q : ℂ × ℝ | ‖q.1‖ ≤ 1} := isClosed_le (by fun_prop) continuous_const
  have hc2 : IsClosed {q : ℂ × ℝ | 1 ≤ ‖q.1‖} := isClosed_le continuous_const (by fun_prop)
  have hb : IsClosed (discBox ε) := isClosed_closedBall.prod isClosed_Icc
  have hu : discBox ε = discBox ε ∩ {q : ℂ × ℝ | ‖q.1‖ ≤ 1} ∪ discBox ε ∩ {q | 1 ≤ ‖q.1‖} := by
    rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
    exact fun q _ => (le_total ‖q.1‖ 1 : _ ∨ _)
  rw [hu]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hb.inter hc1) (hb.inter hc2)
  · refine (h₂.comp ((h.continuousOn i).mono inter_subset_left) fun q hq =>
      (h.mem_fst_iff i q hq.1).2 hq.2).congr fun q hq => if_pos hq.2
  · have hr : ContinuousOn reflectRim (discBox ε ∩ {q : ℂ × ℝ | 1 ≤ ‖q.1‖}) := by
      have h0 : ContinuousOn (fun q : ℂ × ℝ => 2 / ‖q.1‖) (discBox ε ∩ {q : ℂ × ℝ | 1 ≤ ‖q.1‖}) :=
        continuousOn_const.div (by fun_prop) fun q hq => (zero_lt_one.trans_le hq.2).ne'
      exact ((h0.sub continuousOn_const).smul continuousOn_fst).prodMk continuousOn_snd
    refine (h₁.comp ((h.continuousOn i).comp hr fun q hq => (h.reflectRim_mem hq.1 hq.2).1)
      fun q hq => ?_).congr fun q hq => unfold_of_one_le h hg hq.1 hq.2
    obtain ⟨hm, hn⟩ := h.reflectRim_mem hq.1 hq.2
    exact (h.mem_fst_iff i _ hm).2 (by linarith [show 1 ≤ ‖q.1‖ from hq.2])

omit [TopologicalSpace N] in
/-- The unfolded coordinates in the second copy. -/
theorem eq_unfold_iff_snd (hi₂ : InjOn i₂ H) {y : X} (hy : y ∈ H) {i : Fin n} {q : ℂ × ℝ}
    (hq : q ∈ discBox ε) : i₂ y = unfold i₁ i₂ (c i) q ↔ ‖q.1‖ ≤ 1 ∧ y = c i q := by
  by_cases h1 : ‖q.1‖ ≤ 1
  · rw [unfold, if_pos h1]
    exact ⟨fun e => ⟨h1, hi₂ hy ((h.mem_fst_iff i q hq).2 h1) e⟩, fun e => congrArg i₂ e.2⟩
  · have h2 := (not_le.1 h1).le
    obtain ⟨hm, hn⟩ := h.reflectRim_mem hq h2
    refine iff_of_false (fun e => h1 ?_) fun e => h1 e.1
    rw [unfold_of_one_le h hg hq h2] at e
    have h3 := ((hg _ ((h.mem_fst_iff i _ hm).2 (by linarith)) _ hy).1 e.symm).2
    have := (h.mem_snd_iff i _ hm).1 h3
    linarith

omit [TopologicalSpace N] in
/-- The unfolded coordinates in the first copy. -/
theorem eq_unfold_iff_fst (hi₁ : InjOn i₁ H) {x : X} (hx : x ∈ H) {i : Fin n} {q : ℂ × ℝ}
    (hq : q ∈ discBox ε) :
    i₁ x = unfold i₁ i₂ (c i) q ↔ 1 ≤ ‖q.1‖ ∧ x = c i (reflectRim q) := by
  by_cases h1 : 1 ≤ ‖q.1‖
  · obtain ⟨hm, hn⟩ := h.reflectRim_mem hq h1
    rw [unfold_of_one_le h hg hq h1]
    exact ⟨fun e => ⟨h1, hi₁ hx ((h.mem_fst_iff i _ hm).2 (by linarith)) e⟩,
      fun e => congrArg i₁ e.2⟩
  · have h2 := (not_le.1 h1).le
    refine iff_of_false (fun e => h1 ?_) fun e => h1 e.1
    rw [unfold, if_pos h2] at e
    obtain ⟨rfl, h3⟩ := (hg _ hx _ ((h.mem_fst_iff i q hq).2 h2)).1 e
    exact (h.mem_snd_iff i q hq).1 h3

omit [TopologicalSpace N] in
/-- The unfolded coordinates are injective. -/
theorem eq_of_unfold_eq (hi₁ : InjOn i₁ H) (hi₂ : InjOn i₂ H) {i j : Fin n} {p q : ℂ × ℝ}
    (hp : p ∈ discBox ε) (hq : q ∈ discBox ε)
    (e : unfold i₁ i₂ (c i) p = unfold i₁ i₂ (c j) q) : i = j ∧ p = q := by
  by_cases h1 : ‖p.1‖ ≤ 1
  · rw [unfold, if_pos h1, eq_unfold_iff_snd h hg hi₂ ((h.mem_fst_iff i p hp).2 h1) hq] at e
    exact h.eq_of_eq i j p hp q hq e.2
  · have h2 := (not_le.1 h1).le
    obtain ⟨hm, hn⟩ := h.reflectRim_mem hp h2
    rw [unfold_of_one_le h hg hp h2,
      eq_unfold_iff_fst h hg hi₁ ((h.mem_fst_iff i _ hm).2 (by linarith)) hq] at e
    obtain ⟨hm', -⟩ := h.reflectRim_mem hq e.1
    obtain ⟨rfl, h3⟩ := h.eq_of_eq i j _ hm _ hm' e.2
    exact ⟨rfl, eq_of_reflectRim_eq (by linarith) (h.norm_lt_two hp) (by linarith [e.1])
      (h.norm_lt_two hq) h3⟩

end Unfold

/-- Points of the region about a disc: for `s` in `[0, π]` the parameter `r` runs from the axis
through the slab to the outer half of the tube with the radius `ε` about the rim. -/
def slabPoint (ε : ℝ) (u : ℝ → ℂ) (s r t : ℝ) : ℂ × ℝ :=
  ((r * (1 + ε * Real.sin s)) • u t, ε * Real.cos s)

section SlabPoint

variable {u : ℝ → ℂ} (hu : ∀ t, ‖u t‖ = 1)
  (hut : ∀ t t', u t = u t' ↔ exp (t * I) = exp (t' * I))
  {s r t s' r' t' : ℝ}

include hu in
/-- The radius of a point of the region. -/
theorem norm_slabPoint (hε : 0 < ε) (hs : s ∈ Icc 0 Real.pi) (hr : 0 ≤ r) :
    ‖(slabPoint ε u s r t).1‖ = r * (1 + ε * Real.sin s) := by
  have := mul_nonneg hε.le (Real.sin_nonneg_of_mem_Icc hs)
  rw [slabPoint, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]

include hu in
/-- The points lie in the region. -/
theorem slabPoint_mem (hε : 0 < ε) (hs : s ∈ Icc 0 Real.pi) (hr : r ∈ Icc (0 : ℝ) 1) :
    slabPoint ε u s r t ∈ discBox ε := by
  have h0 := mul_nonneg hε.le (Real.sin_nonneg_of_mem_Icc hs)
  refine ⟨mem_closedBall_zero_iff.2 ?_, ?_, ?_⟩
  · rw [norm_slabPoint hu hε hs hr.1]
    nlinarith [hr.2, Real.sin_le_one s]
  · show -ε ≤ ε * Real.cos s
    nlinarith [Real.neg_one_le_cos s]
  · show ε * Real.cos s ≤ ε
    nlinarith [Real.cos_le_one s]

include hu hut in
/-- The parameters of a point of the region. -/
theorem slabPoint_eq_iff (hε : 0 < ε) (hs : s ∈ Icc 0 Real.pi) (hs' : s' ∈ Icc 0 Real.pi)
    (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    slabPoint ε u s r t = slabPoint ε u s' r' t' ↔
      s = s' ∧ (r : ℂ) / 2 * exp (t * I) = r' / 2 * exp (t' * I) := by
  have hp : ∀ {s}, s ∈ Icc 0 Real.pi → 0 < 1 + ε * Real.sin s := fun hs => by
    have := mul_nonneg hε.le (Real.sin_nonneg_of_mem_Icc hs)
    linarith
  have hexp : (r : ℂ) / 2 * exp (t * I) = r' / 2 * exp (t' * I) ↔
      r = r' ∧ (r = 0 ∨ exp (t * I) = exp (t' * I)) := by
    constructor
    · intro e
      have h1 := congrArg norm e
      simp only [norm_mul, norm_exp_ofReal_mul_I, norm_div, norm_real, Real.norm_of_nonneg hr,
        Real.norm_of_nonneg hr', mul_one, Complex.norm_ofNat] at h1
      have h2 : r = r' := by linarith
      subst h2
      refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => ?_⟩
      exact mul_left_cancel₀ (by simpa using h0) e
    · rintro ⟨rfl, rfl | h1⟩
      · simp
      · rw [h1]
  rw [hexp]
  constructor
  · intro e
    have h1 := congrArg (fun q : ℂ × ℝ => ‖q.1‖) e
    simp only [norm_slabPoint hu hε hs hr, norm_slabPoint hu hε hs' hr'] at h1
    have h2 : s = s' := Real.injOn_cos hs hs' (mul_left_cancel₀ hε.ne' (congrArg Prod.snd e))
    subst h2
    have h3 := mul_right_cancel₀ (hp hs).ne' h1
    subst h3
    refine ⟨rfl, rfl, or_iff_not_imp_left.2 fun h0 => (hut t t').1 ?_⟩
    exact smul_right_injective ℂ (mul_ne_zero h0 (hp hs).ne') (congrArg Prod.fst e)
  · rintro ⟨rfl, rfl, rfl | h1⟩
    · simp [slabPoint]
    · rw [slabPoint, (hut t t').2 h1, slabPoint]

end SlabPoint

/-- The map `f`, read on the closed set `E` outside the tubes with the radius `ε` about the rims of
the discs, and the solid tori `ν i`, read where `‖v‖ ≤ 1 / 2`, present `M` as the space `X` with the
tubes taken out and glued back with the two angles exchanged.  The angle along the `i`-th rim is
given by the map `u i` to the unit circle. -/
structure IsRimSurgery (c : Fin n → ℂ × ℝ → X) (ε : ℝ) (u : Fin n → ℝ → ℂ) (E : Set X) (f : X → M)
    (ν : Fin n → ℝ × ℂ → M) : Prop where
  continuous_angle : ∀ i, Continuous (u i)
  norm_angle : ∀ i t, ‖u i t‖ = 1
  angle_eq_iff : ∀ i t t', u i t = u i t' ↔ exp (t * I) = exp (t' * I)
  isClosed : IsClosed E
  continuousOn : ContinuousOn f E
  injOn : InjOn f E
  outside : ∀ i, ∀ q ∈ discBox ε, c i q ∈ E → ε ^ 2 ≤ (‖q.1‖ - 1) ^ 2 + q.2 ^ 2
  continuousOn_tube : ∀ i, ContinuousOn (ν i) (univ ×ˢ closedBall 0 (1 / 2))
  tube_eq_iff : ∀ i j, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) (1 / 2),
    ∀ q' ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) (1 / 2),
      ν i q = ν j q' ↔ i = j ∧ q.2 = q'.2 ∧ exp (q.1 * I) = exp (q'.1 * I)
  eq_tube_iff : ∀ i, ∀ p ∈ E, ∀ s t : ℝ, ∀ r ∈ Icc (0 : ℝ) 1,
    f p = ν i (s, r / 2 * exp (t * I)) ↔
      r = 1 ∧ p = c i ((1 - ε * Real.sin s) • u i t, ε * Real.cos s)
  cover : ∀ m, (∃ p ∈ E, f p = m) ∨
    ∃ i, ∃ s t : ℝ, ∃ r ∈ Icc (0 : ℝ) 1, ν i (s, r / 2 * exp (t * I)) = m

/-- Every angle is one in `[0, 2 π]`. -/
theorem exists_mem_Icc_exp_eq (t : ℝ) :
    ∃ t' ∈ Icc (0 : ℝ) (2 * Real.pi), exp (t' * I) = exp (t * I) := by
  refine ⟨toIcoMod Real.two_pi_pos 0 t, ?_, ?_⟩
  · have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    exact ⟨this.1, by linarith [this.2]⟩
  · rw [toIcoMod, exp_eq_exp_iff_exists_int]
    refine ⟨-toIcoDiv Real.two_pi_pos 0 t, ?_⟩
    push_cast [zsmul_eq_mul]
    ring

/-- Every angle is one in `[0, π]` or the opposite of one. -/
theorem exists_mem_Icc_exp_eq_or (s : ℝ) :
    ∃ s' ∈ Icc (0 : ℝ) Real.pi, exp (s' * I) = exp (s * I) ∨ exp (-s' * I) = exp (s * I) := by
  obtain ⟨t, ht, he⟩ := exists_mem_Icc_exp_eq s
  by_cases h : t ≤ Real.pi
  · exact ⟨t, ⟨ht.1, h⟩, Or.inl he⟩
  · refine ⟨2 * Real.pi - t, ⟨by linarith [ht.2], by linarith⟩, Or.inr ?_⟩
    rw [← he, exp_eq_exp_iff_exists_int]
    refine ⟨-1, ?_⟩
    push_cast
    ring

/-- Two points of the upper half circle that are opposite in sign are the same end of it. -/
theorem eq_and_sin_eq_zero_of_exp_neg_eq {s s' : ℝ} (hs : s ∈ Icc 0 Real.pi)
    (hs' : s' ∈ Icc 0 Real.pi) (h : exp (-s * I) = exp (s' * I)) :
    s = s' ∧ Real.sin s = 0 := by
  have h1 := congrArg re h
  have h2 := congrArg im h
  rw [← ofReal_neg, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_neg] at h1
  rw [← ofReal_neg, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg] at h2
  have h3 := Real.sin_nonneg_of_mem_Icc hs
  have h4 := Real.sin_nonneg_of_mem_Icc hs'
  exact ⟨Real.injOn_cos hs hs' h1, by linarith⟩

/-- At an end of the upper half circle the sign of the angle does not matter. -/
theorem exp_neg_eq_of_sin_eq_zero {s : ℝ} (h : Real.sin s = 0) : exp (-s * I) = exp (s * I) := by
  apply Complex.ext
  · rw [← ofReal_neg, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [← ofReal_neg, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg, h, neg_zero]

/-- **Surgery on the rims of discs of the side `H` gives two copies of `H`.** -/
theorem IsSlabFold.exists_surgeryMap [CompactSpace X] [T2Space M] {i₁ i₂ : X → N} {E : Set X}
    {u : Fin n → ℝ → ℂ} {f : X → M} {ν : Fin n → ℝ × ℂ → M} (h : IsSlabFold H V K B c ε θ)
    (hS : IsRimSurgery c ε u E f ν) (hH : IsClosed H) (hV : IsClosed V) (hHV : H ∪ V = univ)
    (hEB : ∀ x ∈ E, x ∈ H → x ∈ V → x ∈ B) (h₁ : ContinuousOn i₁ H) (h₂ : ContinuousOn i₂ H)
    (hi₁ : InjOn i₁ H) (hi₂ : InjOn i₂ H)
    (hg : ∀ x ∈ H, ∀ y ∈ H, i₁ x = i₂ y ↔ x = y ∧ x ∈ V) :
    ∃ G : M → N, Continuous G ∧ Injective G ∧ ∀ p ∈ E, p ∈ H → G (f p) = i₁ p := by
  have hε := h.pos
  have hθH : ∀ x ∈ K, θ x ∈ H := fun x hx => h.rest_subset (h.mapsTo hx)
  -- the parameters of a solid torus
  let S : Type := Fin n × Icc (0 : ℝ) Real.pi × Icc (0 : ℝ) 1 × Icc (0 : ℝ) (2 * Real.pi)
  let Q : S → ℂ × ℝ := fun σ => slabPoint ε (u σ.1) σ.2.1 σ.2.2.1 σ.2.2.2
  let w : S → ℂ := fun σ => (σ.2.2.1 : ℝ) / 2 * exp ((σ.2.2.2 : ℝ) * I)
  have hQm : ∀ σ, Q σ ∈ discBox ε := fun σ =>
    slabPoint_mem (hS.norm_angle _) hε σ.2.1.2 σ.2.2.1.2
  have hQn : ∀ σ, ‖(Q σ).1‖ = σ.2.2.1 * (1 + ε * Real.sin σ.2.1) := fun σ =>
    norm_slabPoint (hS.norm_angle _) hε σ.2.1.2 σ.2.2.1.2.1
  have hQK : ∀ σ, c σ.1 (Q σ) ∈ K := fun σ => h.mem_folded _ _ (hQm σ)
  have hsin : ∀ σ : S, 0 ≤ ε * Real.sin σ.2.1 := fun σ =>
    mul_nonneg hε.le (Real.sin_nonneg_of_mem_Icc σ.2.1.2)
  have hw : ∀ σ, w σ ∈ closedBall (0 : ℂ) (1 / 2) := fun σ => by
    rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, norm_div, norm_real,
      Real.norm_of_nonneg σ.2.2.1.2.1, Complex.norm_ofNat, mul_one]
    linarith [σ.2.2.1.2.2]
  have hQ : ∀ σ τ : S, σ.1 = τ.1 → (Q σ = Q τ ↔ (σ.2.1 : ℝ) = τ.2.1 ∧ w σ = w τ) := by
    rintro ⟨i, s, r, t⟩ ⟨j, s', r', t'⟩ rfl
    exact slabPoint_eq_iff (hS.norm_angle i) (hS.angle_eq_iff i) hε s.2 s'.2 r.2.1 r'.2.1
  have hcQ : ∀ σ τ : S, c σ.1 (Q σ) = c τ.1 (Q τ) ↔
      σ.1 = τ.1 ∧ (σ.2.1 : ℝ) = τ.2.1 ∧ w σ = w τ := fun σ τ => by
    constructor
    · intro e
      obtain ⟨h1, h2⟩ := h.eq_of_eq _ _ _ (hQm σ) _ (hQm τ) e
      exact ⟨h1, (hQ σ τ h1).1 h2⟩
    · rintro ⟨h1, h2⟩
      rw [(hQ σ τ h1).2 h2, h1]
  -- a point of the region on the rim of a slab or outside the tubes
  have hends : ∀ σ : S, ε ^ 2 ≤ (‖(Q σ).1‖ - 1) ^ 2 + (Q σ).2 ^ 2 → 1 ≤ ‖(Q σ).1‖ →
      (σ.2.2.1 : ℝ) = 1 := fun σ h1 h2 => by
    have h3 : (Q σ).2 = ε * Real.cos σ.2.1 := rfl
    have h4 := Real.sin_sq_add_cos_sq (σ.2.1 : ℝ)
    have h5 : (ε * Real.sin σ.2.1) ^ 2 ≤ (‖(Q σ).1‖ - 1) ^ 2 := by
      rw [h3] at h1
      nlinarith
    have h6 := (sq_le_sq₀ (hsin σ) (by linarith)).1 h5
    rw [hQn] at h6
    have h7 := σ.2.2.1.2.2
    nlinarith [hsin σ]
  -- the ends of a slab
  have hface : ∀ σ : S, ‖(Q σ).1‖ ≤ 1 → (c σ.1 (Q σ) ∈ B ↔ Real.sin σ.2.1 = 0) := fun σ h1 => by
    rw [h.mem_rest_iff _ _ (hQm σ) h1, show (Q σ).2 = ε * Real.cos σ.2.1 from rfl, abs_mul,
      abs_of_pos hε, mul_eq_left₀ hε.ne', ← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs,
      ← sq_eq_zero_iff]
    have := Real.sin_sq_add_cos_sq (σ.2.1 : ℝ)
    constructor <;> intro <;> linarith
  have hfix : ∀ σ : S, ‖(Q σ).1‖ ≤ 1 → Real.sin σ.2.1 = 0 → θ (c σ.1 (Q σ)) = c σ.1 (Q σ) :=
    fun σ h1 h2 => h.fixed _ (hQK σ) ((hface σ h1).2 h2)
  have hV' : ∀ x ∈ V, x ∈ K := fun x hx => h.snd_subset hx
  let a : (↥(E ∩ H) ⊕ ↥(E ∩ V)) ⊕ (S ⊕ S) → M :=
    Sum.elim (Sum.elim (fun p => f p) fun p => f p)
      (Sum.elim (fun σ => ν σ.1 (-σ.2.1, w σ)) fun σ => ν σ.1 (σ.2.1, w σ))
  let b : (↥(E ∩ H) ⊕ ↥(E ∩ V)) ⊕ (S ⊕ S) → N :=
    Sum.elim (Sum.elim (fun p => i₁ p) fun p => i₂ (θ p))
      (Sum.elim (fun σ => i₂ (θ (c σ.1 (Q σ)))) fun σ => unfold i₁ i₂ (c σ.1) (Q σ))
  have : CompactSpace ↥(E ∩ H) := isCompact_iff_compactSpace.1 (hS.isClosed.inter hH).isCompact
  have : CompactSpace ↥(E ∩ V) := isCompact_iff_compactSpace.1 (hS.isClosed.inter hV).isCompact
  have : CompactSpace S := inferInstanceAs
    (CompactSpace (Fin n × Icc (0 : ℝ) Real.pi × Icc (0 : ℝ) 1 × Icc (0 : ℝ) (2 * Real.pi)))
  have hQc : ∀ i, Continuous fun τ : Icc (0 : ℝ) Real.pi × Icc (0 : ℝ) 1 × Icc (0 : ℝ)
      (2 * Real.pi) => Q (i, τ) := fun i => by
    have := hS.continuous_angle i
    simp only [Q, slabPoint]
    fun_prop
  have ha : Continuous a := by
    refine .sumElim (.sumElim (hS.continuousOn.comp_continuous continuous_subtype_val
      fun p => p.2.1) (hS.continuousOn.comp_continuous continuous_subtype_val fun p => p.2.1))
      (.sumElim (continuous_prod_of_discrete_left.2 fun i => ?_)
        (continuous_prod_of_discrete_left.2 fun i => ?_)) <;>
    exact (hS.continuousOn_tube i).comp_continuous (by fun_prop) fun τ => ⟨mem_univ _, hw (i, τ)⟩
  have hb : Continuous b := by
    refine .sumElim (.sumElim (h₁.comp_continuous continuous_subtype_val fun p => p.2.2)
      (h₂.comp_continuous (h.continuous_fold.comp continuous_subtype_val)
        fun p => hθH _ (hV' _ p.2.2)))
      (.sumElim (continuous_prod_of_discrete_left.2 fun i => ?_)
        (continuous_prod_of_discrete_left.2 fun i => ?_))
    · exact h₂.comp_continuous (h.continuous_fold.comp ((h.continuousOn i).comp_continuous (hQc i)
        fun τ => hQm (i, τ))) fun τ => hθH _ (hQK (i, τ))
    · exact (continuousOn_unfold h hg h₁ h₂ i).comp_continuous (hQc i) fun τ => hQm (i, τ)
  have hs : Surjective a := by
    intro m
    rcases hS.cover m with ⟨p, hp, rfl⟩ | ⟨i, s, t, r, hr, rfl⟩
    · rcases hHV.ge (mem_univ p) with hpH | hpV
      exacts [⟨Sum.inl (Sum.inl ⟨p, hp, hpH⟩), rfl⟩, ⟨Sum.inl (Sum.inr ⟨p, hp, hpV⟩), rfl⟩]
    · obtain ⟨t', ht', het⟩ := exists_mem_Icc_exp_eq t
      obtain ⟨s', hs', hes⟩ := exists_mem_Icc_exp_eq_or s
      let σ : S := (i, ⟨s', hs'⟩, ⟨r, hr⟩, ⟨t', ht'⟩)
      have hwσ : w σ = r / 2 * exp (t * I) := by rw [← het]
      rcases hes with hes | hes
      · exact ⟨Sum.inr (Sum.inr σ), (hS.tube_eq_iff i i _ ⟨mem_univ _, hw σ⟩ _ ⟨mem_univ _,
          hwσ ▸ hw σ⟩).2 ⟨rfl, hwσ, hes⟩⟩
      · refine ⟨Sum.inr (Sum.inl σ), (hS.tube_eq_iff i i _ ⟨mem_univ _, hw σ⟩ _ ⟨mem_univ _,
          hwσ ▸ hw σ⟩).2 ⟨rfl, hwσ, ?_⟩⟩
        rw [← hes, ofReal_neg]
  -- the fibres of the two maps agree
  have k12 : ∀ p ∈ E ∩ H, ∀ q ∈ E ∩ V, f p = f q ↔ i₁ p = i₂ (θ q) := fun p hp q hq => by
    rw [hS.injOn.eq_iff hp.1 hq.1, hg _ hp.2 _ (hθH _ (hV' _ hq.2))]
    constructor
    · rintro rfl
      exact ⟨(h.fixed p (hV' p hq.2) (hEB p hp.1 hp.2 hq.2)).symm, hq.2⟩
    · rintro ⟨e, hpV⟩
      exact (h.eq_of_fold_eq (hV' _ hq.2) (hV' _ hpV) e.symm).1.symm
  have hone : ∀ σ : S, (σ.2.2.1 : ℝ) = 1 → ‖(Q σ).1‖ = 1 + ε * Real.sin σ.2.1 := fun σ hr => by
    rw [hQn, hr, one_mul]
  have m₁ : ∀ p ∈ E, ∀ σ : S,
      f p = ν σ.1 (-σ.2.1, w σ) ↔ (σ.2.2.1 : ℝ) = 1 ∧ p = c σ.1 (Q σ) := fun p hp σ => by
    rw [hS.eq_tube_iff σ.1 p hp (-σ.2.1) σ.2.2.2 σ.2.2.1 σ.2.2.1.2]
    refine and_congr_right fun hr => ?_
    rw [Real.sin_neg, Real.cos_neg, mul_neg, sub_neg_eq_add,
      show Q σ = (((σ.2.2.1 : ℝ) * (1 + ε * Real.sin σ.2.1)) • u σ.1 σ.2.2.2,
        ε * Real.cos σ.2.1) from rfl, hr, one_mul]
  have m₂ : ∀ p ∈ E, ∀ σ : S, f p = ν σ.1 (σ.2.1, w σ) ↔
      (σ.2.2.1 : ℝ) = 1 ∧ p = c σ.1 (reflectRim (Q σ)) := fun p hp σ => by
    rw [hS.eq_tube_iff σ.1 p hp σ.2.1 σ.2.2.2 σ.2.2.1 σ.2.2.1.2]
    refine and_congr_right fun hr => ?_
    have h1 := hsin σ
    rw [reflectRim, hone σ hr, show Q σ = (((σ.2.2.1 : ℝ) * (1 + ε * Real.sin σ.2.1)) •
      u σ.1 σ.2.2.2, ε * Real.cos σ.2.1) from rfl, hr, one_mul, smul_smul,
      show (2 / (1 + ε * Real.sin σ.2.1) - 1) * (1 + ε * Real.sin σ.2.1) =
        1 - ε * Real.sin σ.2.1 by field_simp; ring]
  have hexp : ∀ σ τ : S, exp ((σ.2.1 : ℝ) * I) = exp ((τ.2.1 : ℝ) * I) ↔
      (σ.2.1 : ℝ) = τ.2.1 := fun σ τ => by
    refine ⟨fun e => Real.injOn_cos σ.2.1.2 τ.2.1.2 ?_, fun e => by rw [e]⟩
    rw [← exp_ofReal_mul_I_re, e, exp_ofReal_mul_I_re]
  have k13 : ∀ p ∈ E ∩ H, ∀ σ : S,
      f p = ν σ.1 (-σ.2.1, w σ) ↔ i₁ p = i₂ (θ (c σ.1 (Q σ))) := fun p hp σ => by
    rw [m₁ p hp.1, hg _ hp.2 _ (hθH _ (hQK σ))]
    constructor
    · rintro ⟨hr, rfl⟩
      have h1 := (h.mem_fst_iff _ _ (hQm σ)).1 hp.2
      have h2 := hone σ hr
      have h3 := hsin σ
      refine ⟨(hfix σ h1 ?_).symm, (h.mem_snd_iff _ _ (hQm σ)).2 (by linarith)⟩
      exact (mul_eq_zero.1 (by linarith : ε * Real.sin σ.2.1 = 0)).resolve_left hε.ne'
    · rintro ⟨e, hpV⟩
      obtain ⟨rfl, -⟩ := h.eq_of_fold_eq (hQK σ) (hV' _ hpV) e.symm
      exact ⟨hends σ (hS.outside _ _ (hQm σ) hp.1) ((h.mem_snd_iff _ _ (hQm σ)).1 hpV), rfl⟩
  have k14 : ∀ p ∈ E ∩ H, ∀ σ : S,
      f p = ν σ.1 (σ.2.1, w σ) ↔ i₁ p = unfold i₁ i₂ (c σ.1) (Q σ) := fun p hp σ => by
    rw [m₂ p hp.1, eq_unfold_iff_fst h hg hi₁ hp.2 (hQm σ)]
    constructor
    · rintro ⟨hr, e⟩
      exact ⟨by linarith [hone σ hr, hsin σ], e⟩
    · rintro ⟨h1, rfl⟩
      obtain ⟨h2, h3⟩ := h.reflectRim_mem (hQm σ) h1
      have h4 := hS.outside _ _ h2 hp.1
      rw [h3] at h4
      exact ⟨hends σ (h4.trans_eq (by rw [reflectRim]; ring)) h1, rfl⟩
  have k23 : ∀ p ∈ E ∩ V, ∀ σ : S,
      f p = ν σ.1 (-σ.2.1, w σ) ↔ i₂ (θ p) = i₂ (θ (c σ.1 (Q σ))) := fun p hp σ => by
    rw [m₁ p hp.1, hi₂.eq_iff (hθH _ (hV' _ hp.2)) (hθH _ (hQK σ)), h.injective_fold.eq_iff,
      and_iff_right_iff_imp]
    rintro rfl
    exact hends σ (hS.outside _ _ (hQm σ) hp.1) ((h.mem_snd_iff _ _ (hQm σ)).1 hp.2)
  have k24 : ∀ p ∈ E ∩ V, ∀ σ : S,
      f p = ν σ.1 (σ.2.1, w σ) ↔ i₂ (θ p) = unfold i₁ i₂ (c σ.1) (Q σ) := fun p hp σ => by
    rw [m₂ p hp.1, eq_unfold_iff_snd h hg hi₂ (hθH _ (hV' _ hp.2)) (hQm σ)]
    constructor
    · rintro ⟨hr, rfl⟩
      have h1 := hone σ hr
      have h2 := hsin σ
      obtain ⟨h3, h4⟩ := h.reflectRim_mem (hQm σ) (by linarith)
      have h5 := (h.mem_snd_iff _ _ h3).1 hp.2
      have h6 : ‖(Q σ).1‖ = 1 := by linarith
      rw [reflectRim_of_norm_eq_one h6]
      exact ⟨h6.le, hfix σ h6.le ((mul_eq_zero.1
        (by linarith : ε * Real.sin σ.2.1 = 0)).resolve_left hε.ne')⟩
    · rintro ⟨h1, e⟩
      obtain ⟨rfl, -⟩ := h.eq_of_fold_eq (hV' _ hp.2) (hQK σ) e
      have h2 := (h.mem_snd_iff _ _ (hQm σ)).1 hp.2
      exact ⟨hends σ (hS.outside _ _ (hQm σ) hp.1) h2,
        by rw [reflectRim_of_norm_eq_one (le_antisymm h1 h2)]⟩
  have ht : ∀ (σ τ : S) (s s' : ℝ), ν σ.1 (s, w σ) = ν τ.1 (s', w τ) ↔
      σ.1 = τ.1 ∧ w σ = w τ ∧ exp (s * I) = exp (s' * I) := fun σ τ s s' =>
    hS.tube_eq_iff _ _ _ ⟨mem_univ _, hw σ⟩ _ ⟨mem_univ _, hw τ⟩
  have k33 : ∀ σ τ : S, ν σ.1 (-σ.2.1, w σ) = ν τ.1 (-τ.2.1, w τ) ↔
      i₂ (θ (c σ.1 (Q σ))) = i₂ (θ (c τ.1 (Q τ))) := fun σ τ => by
    rw [ht, hi₂.eq_iff (hθH _ (hQK σ)) (hθH _ (hQK τ)), h.injective_fold.eq_iff, hcQ,
      and_comm (a := w σ = w τ), ← hexp σ τ, ofReal_neg, ofReal_neg, neg_mul, neg_mul, exp_neg,
      exp_neg, inv_inj]
  have k34 : ∀ σ τ : S, ν σ.1 (-σ.2.1, w σ) = ν τ.1 (τ.2.1, w τ) ↔
      i₂ (θ (c σ.1 (Q σ))) = unfold i₁ i₂ (c τ.1) (Q τ) := fun σ τ => by
    rw [ht, eq_unfold_iff_snd h hg hi₂ (hθH _ (hQK σ)) (hQm τ), ofReal_neg]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := eq_and_sin_eq_zero_of_exp_neg_eq σ.2.1.2 τ.2.1.2 h3
      have h6 : ‖(Q σ).1‖ ≤ 1 := by
        rw [hQn, h5, mul_zero, add_zero, mul_one]
        exact σ.2.2.1.2.2
      rw [← (hQ σ τ h1).2 ⟨h4, h2⟩, ← h1]
      exact ⟨h6, hfix σ h6 h5⟩
    · rintro ⟨h1, e⟩
      obtain ⟨h2, h3⟩ := h.eq_of_fold_eq (hQK σ) (hQK τ) e
      obtain ⟨h4, h5, h6⟩ := (hcQ σ τ).1 h2
      refine ⟨h4, h6, ?_⟩
      rw [h5]
      exact exp_neg_eq_of_sin_eq_zero ((hface τ h1).1 h3)
  have k44 : ∀ σ τ : S, ν σ.1 (σ.2.1, w σ) = ν τ.1 (τ.2.1, w τ) ↔
      unfold i₁ i₂ (c σ.1) (Q σ) = unfold i₁ i₂ (c τ.1) (Q τ) := fun σ τ => by
    rw [ht, hexp, and_comm (a := w σ = w τ)]
    constructor
    · rintro ⟨h1, h2⟩
      rw [(hQ σ τ h1).2 h2, h1]
    · intro e
      obtain ⟨h1, h2⟩ := eq_of_unfold_eq h hg hi₁ hi₂ (hQm σ) (hQm τ) e
      exact ⟨h1, (hQ σ τ h1).1 h2⟩
  have hab : ∀ z w, a z = a w ↔ b z = b w := by
    rintro ((p | p) | (σ | σ)) ((q | q) | (τ | τ))
    exacts [(hS.injOn.eq_iff p.2.1 q.2.1).trans (hi₁.eq_iff p.2.2 q.2.2).symm,
      k12 p p.2 q q.2, k13 p p.2 τ, k14 p p.2 τ,
      eq_comm.trans ((k12 q q.2 p p.2).trans eq_comm),
      (hS.injOn.eq_iff p.2.1 q.2.1).trans ((hi₂.eq_iff (hθH _ (hV' _ p.2.2))
        (hθH _ (hV' _ q.2.2))).trans h.injective_fold.eq_iff).symm, k23 p p.2 τ, k24 p p.2 τ,
      eq_comm.trans ((k13 q q.2 σ).trans eq_comm), eq_comm.trans ((k23 q q.2 σ).trans eq_comm),
      k33 σ τ, k34 σ τ, eq_comm.trans ((k14 q q.2 σ).trans eq_comm),
      eq_comm.trans ((k24 q q.2 σ).trans eq_comm), eq_comm.trans ((k34 τ σ).trans eq_comm), k44 σ τ]
  obtain ⟨G, hG, hGi, hGa⟩ := exists_continuous_injective_of_fibres ha hb hs hab
  exact ⟨G, hG, hGi, fun p hp hpH => hGa (Sum.inl (Sum.inl ⟨p, hp, hpH⟩))⟩

end ComparisonTheorems.SkeinHermitianForm
