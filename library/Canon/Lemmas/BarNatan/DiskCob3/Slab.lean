/-
Cutting a cobordism at a level.
-/
import Canon.BarNatan.Bracket.DiskCob3

/-!
# Cutting a topological cobordism at a level

A cobordism that is vertical near the level `1 / 2` is the composite of its upper and its lower
half.

## Main results

* `BarNatan.DiskCob3.IsCobordism.comp_heights`, `BarNatan.DiskCob3.IsCobordism.slab`: the part
  between two levels is a cobordism.
* `BarNatan.DiskCob3.exists_homMk_eq_comp_homMk`, `BarNatan.DiskCob3.exists_homMk_eq_homMk_comp`: a
  cobordism with a known lower or upper half.
-/

open Set Metric Topology Filter CategoryTheory
open TopManifold (HasFlatChartAt)

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack mem_solidCylinder mem_stack mem_stack_of_lt mem_stack_of_gt)

variable {B : Set ℂ} {S S' T T' : DiskCob3 B} {C : Set (ℂ × ℝ)}

/-- The part of a cobordism between two levels at which it is vertical is a cobordism, also with
other heights. -/
theorem IsCobordism.comp_heights (hC : IsCobordism S S' C) (u : ℝ ≃o ℝ) (h₀ : 0 ≤ u 0)
    (h₁ : u 1 ≤ 1) (hT : ∀ᶠ t in 𝓝[≤] (u 1), ∀ z, ((z, t) ∈ C ↔ z ∈ T.curve))
    (hT' : ∀ᶠ t in 𝓝[≥] (u 0), ∀ z, ((z, t) ∈ C ↔ z ∈ T'.curve)) :
    IsCobordism T T' {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.1, u p.2) ∈ C} := by
  let g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.refl ℂ).prodCongr u.toHomeomorph
  have hmul : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨h₀.trans (u.monotone ht.1), (u.monotone ht.2).trans h₁⟩
  have hsub : {p : ℂ × ℝ | p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.1, u p.2) ∈ C} ⊆ solidCylinder :=
    fun p hp => ⟨(hC.subset_solidCylinder hp.2).1, hp.1⟩
  have hcont : Continuous u := u.toHomeomorph.continuous
  refine ⟨?_, hsub, ?_, ?_, ?_, ?_⟩
  · refine (isCompact_closedBall 0 1 |>.prod isCompact_Icc).of_isClosed_subset ?_ hsub
    exact (isClosed_Icc.preimage continuous_snd).inter
      (hC.isCompact.isClosed.preimage g.continuous)
  · rintro ⟨z, t⟩ ⟨ht, hp⟩ hp'
    have hp'' := mem_interior_solidCylinder.1 hp'
    have h1 := (hC.isFlat _ hp (mem_interior_solidCylinder.2 ⟨hp''.1, h₀.trans_lt
      (u.strictMono hp''.2.1), (u.strictMono hp''.2.2).trans_le h₁⟩)).image_homeomorph g.symm
    rw [show ((z, t).1, u (z, t).2) = g (z, t) from rfl, g.symm_apply_apply] at h1
    refine h1.of_inter_eq isOpen_interior hp' ?_
    ext ⟨w, s⟩
    rw [g.image_symm]
    exact and_congr_left fun hs => (and_iff_right (interior_subset hs).2).symm
  · have h1 : Tendsto u (𝓝[≤] 1) (𝓝[≤] (u 1)) := tendsto_nhdsWithin_iff.2
      ⟨(hcont.tendsto 1).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht =>
        u.monotone ht⟩
    filter_upwards [h1.eventually hT, Icc_mem_nhdsLE zero_lt_one] with t ht ht' z
    exact (and_iff_right ht').trans (ht z)
  · have h1 : Tendsto u (𝓝[≥] 0) (𝓝[≥] (u 0)) := tendsto_nhdsWithin_iff.2
      ⟨(hcont.tendsto 0).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht =>
        u.monotone ht⟩
    filter_upwards [h1.eventually hT', Icc_mem_nhdsGE zero_lt_one] with t ht ht' z
    exact (and_iff_right ht').trans (ht z)
  · filter_upwards [hC.wall] with r hr b hb t ht
    exact (and_iff_right ht).trans (hr b hb _ (hmul t ht))

/-- The part of a cobordism between two levels at which it is vertical is a cobordism. -/
theorem IsCobordism.slab (hC : IsCobordism S S' C) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hT : ∀ᶠ t in 𝓝[≤] b, ∀ z, ((z, t) ∈ C ↔ z ∈ T.curve))
    (hT' : ∀ᶠ t in 𝓝[≥] a, ∀ z, ((z, t) ∈ C ↔ z ∈ T'.curve)) :
    IsCobordism T T' {p | p.2 ∈ Icc (0 : ℝ) 1 ∧ (p.1, a + (b - a) * p.2) ∈ C} := by
  let u : ℝ ≃o ℝ := (OrderIso.mulLeft₀ (b - a) (sub_pos.2 hab)).trans (OrderIso.addLeft a)
  have h0 : u 0 = a := (congrArg (a + ·) (mul_zero (b - a))).trans (add_zero a)
  have h1 : u 1 = b := (congrArg (a + ·) (mul_one (b - a))).trans (add_sub_cancel a b)
  exact hC.comp_heights u (h0 ▸ ha) (h1 ▸ hb) (h1 ▸ hT) (h0 ▸ hT')

/-- A set in the cylinder is the stack of its two halves. -/
theorem eq_stack {U D : Set (ℂ × ℝ)} (hC : C ⊆ solidCylinder) (hU : U ⊆ solidCylinder)
    (hD : D ⊆ solidCylinder) (h : ∀ z t, 0 ≤ t → t ≤ 1 / 2 → ((z, t) ∈ C ↔ (z, 2 * t) ∈ D))
    (h' : ∀ z t, 1 / 2 ≤ t → t ≤ 1 → ((z, t) ∈ C ↔ (z, 2 * t - 1) ∈ U)) : C = stack U D := by
  ext ⟨z, t⟩
  rcases lt_trichotomy t (1 / 2) with ht | ht | ht
  · rw [mem_stack_of_lt hU ht]
    rcases le_or_gt 0 t with h0 | h0
    · exact h z t h0 ht.le
    · exact iff_of_false (fun hp => by linarith [(mem_solidCylinder.1 (hC hp)).2.1])
        fun hp => by linarith [(mem_solidCylinder.1 (hD hp)).2.1]
  · rw [mem_stack, ← h z t (by linarith) ht.le, ← h' z t ht.ge (by linarith), or_self]
  · rw [mem_stack_of_gt hD ht]
    rcases le_or_gt t 1 with h0 | h0
    · exact h' z t ht.le h0
    · exact iff_of_false (fun hp => by linarith [(mem_solidCylinder.1 (hC hp)).2.2])
        fun hp => by linarith [(mem_solidCylinder.1 (hU hp)).2.2]

/-- A cobordism with the lower half `D` that is vertical above the middle level is the composite of
a cobordism and `D`. -/
theorem exists_homMk_eq_comp_homMk (hC : IsCobordism S S' C) {D : Set (ℂ × ℝ)}
    (hD : IsCobordism T S' D) (h : ∀ z t, 0 ≤ t → t < 1 / 2 → ((z, t) ∈ C ↔ (z, 2 * t) ∈ D))
    (hT : ∀ᶠ t : ℝ in 𝓝[≥] (1 / 2), ∀ z, ((z, t) ∈ C ↔ z ∈ T.curve)) :
    ∃ f : S ⟶ T, homMk C hC = f ≫ homMk D hD := by
  have hU := hC.slab (by norm_num) (by norm_num) le_rfl hC.top hT
  refine ⟨homMk _ hU, ?_⟩
  rw [homMk_comp_homMk]
  congr 1
  refine eq_stack hC.subset_solidCylinder hU.subset_solidCylinder hD.subset_solidCylinder
    (fun z t ht ht' => ?_) fun z t ht ht' => ?_
  · rcases ht'.lt_or_eq with ht' | rfl
    · exact h z t ht ht'
    · rw [hT.self_of_nhdsWithin self_mem_Ici z, mul_one_div_cancel two_ne_zero,
        hD.top.self_of_nhdsWithin self_mem_Iic z]
  have h1 : (1 / 2 : ℝ) + (1 - 1 / 2) * (2 * t - 1) = t := by ring
  simp only [mem_ofPred_eq, h1]
  exact (and_iff_right ⟨by linarith, by linarith⟩).symm

/-- A cobordism with the upper half `D` that is vertical below the middle level is the composite of
`D` and a cobordism. -/
theorem exists_homMk_eq_homMk_comp (hC : IsCobordism S S' C) {D : Set (ℂ × ℝ)}
    (hD : IsCobordism S T D) (h : ∀ z t, 1 / 2 < t → t ≤ 1 → ((z, t) ∈ C ↔ (z, 2 * t - 1) ∈ D))
    (hT : ∀ᶠ t : ℝ in 𝓝[≤] (1 / 2), ∀ z, ((z, t) ∈ C ↔ z ∈ T.curve)) :
    ∃ f : T ⟶ S', homMk C hC = homMk D hD ≫ f := by
  have hL := hC.slab (a := 0) le_rfl (by norm_num) (by norm_num) hT hC.bottom
  refine ⟨homMk _ hL, ?_⟩
  rw [homMk_comp_homMk]
  congr 1
  refine eq_stack hC.subset_solidCylinder hD.subset_solidCylinder hL.subset_solidCylinder
    (fun z t ht ht' => ?_) fun z t ht ht' => ?_
  · have h1 : (0 : ℝ) + (1 / 2 - 0) * (2 * t) = t := by ring
    simp only [mem_ofPred_eq, h1]
    exact (and_iff_right ⟨by linarith, by linarith⟩).symm
  · rcases ht.lt_or_eq with ht | rfl
    · exact h z t ht ht'
    · rw [hT.self_of_nhdsWithin self_mem_Iic z, mul_one_div_cancel two_ne_zero, sub_self,
        hD.bottom.self_of_nhdsWithin self_mem_Ici z]

end BarNatan.DiskCob3
