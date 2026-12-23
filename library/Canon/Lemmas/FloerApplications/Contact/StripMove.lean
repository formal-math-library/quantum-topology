/-
A bijection of a surface moving the middle lines of disjoint strips.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Disc

/-!
# Moving the middle lines of strips

In disjoint open strips with continuous inverses the middle lines are moved onto given graphs by
a continuous bijection of the space that is the identity off the strips and keeps each of their
cross sections.

## Main definitions

* `FarFloer.Contact.crossMove γ`: the move of the box.

## Main results

* `FarFloer.Contact.exists_stripMove`: the move of the space.
-/

open Set Function Filter Topology

noncomputable section

namespace FarFloer.Contact

open BandedDisc (stripBox)

/-- The move of the box that takes the middle line to the graph of `γ` and fixes the points at
height one and more. -/
def crossMove (γ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + γ p.1 * max (1 - |p.2|) 0)

variable {γ : ℝ → ℝ}

/-- The move is continuous. -/
theorem continuous_crossMove (h : Continuous γ) : Continuous (crossMove γ) := by
  unfold crossMove
  fun_prop

/-- Points at height one and more are fixed. -/
theorem crossMove_of_one_le {p : ℝ × ℝ} (h : 1 ≤ |p.2|) : crossMove γ p = p := by
  rw [crossMove, max_eq_right (by linarith), mul_zero, add_zero]

/-- The move is injective. -/
theorem injective_crossMove (hγ : ∀ x, |γ x| < 1) : Injective (crossMove γ) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  obtain ⟨hx, h2⟩ := Prod.ext_iff.1 h
  obtain rfl : x = y := hx
  refine Prod.ext rfl (by_contra fun hne : a ≠ b => ?_)
  have h3 : |a - b| = |γ x| * |max (1 - |b|) 0 - max (1 - |a|) 0| := by
    rw [← abs_mul]
    refine congrArg _ ?_
    simp only [crossMove] at h2
    linarith
  have h4 : |max (1 - |b|) 0 - max (1 - |a|) 0| ≤ |a - b| :=
    (abs_max_sub_max_le_abs _ _ _).trans (by
      rw [show 1 - |b| - (1 - |a|) = |a| - |b| by ring]
      exact abs_abs_sub_abs_le_abs_sub a b)
  have h5 := abs_pos.2 (sub_ne_zero.2 hne)
  nlinarith [hγ x, abs_nonneg (γ x)]

/-- The move maps the box onto itself. -/
theorem image_crossMove (hc : Continuous γ) (hγ : ∀ x, |γ x| < 1) :
    crossMove γ '' stripBox = stripBox := by
  have hfix : ∀ (x : ℝ) {b : ℝ}, 1 ≤ |b| → crossMove γ (x, b) = (x, b) := fun x b h =>
    crossMove_of_one_le h
  have hin : ∀ x a : ℝ, |a| < 1 → |(crossMove γ (x, a)).2| < 1 := fun x a ha => by
    show |a + γ x * max (1 - |a|) 0| < 1
    rw [max_eq_left (by linarith)]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - |a| by linarith)]
    nlinarith [hγ x, abs_nonneg (γ x)]
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨⟨x, a⟩, hp, rfl⟩
    rcases le_or_gt 1 |a| with h | h
    · rw [hfix x h]; exact hp
    · have h' := abs_lt.1 (hin x a h)
      exact ⟨hp.1, by linarith [h'.1], by linarith [h'.2]⟩
  · rcases le_or_gt 1 |q.2| with h | h
    · exact ⟨q, hq, hfix q.1 h⟩
    · have h' := abs_lt.1 h
      have hm : ContinuousOn (fun a => (crossMove γ (q.1, a)).2) (Icc (-1) 1) :=
        (continuous_snd.comp ((continuous_crossMove hc).comp
          (continuous_const.prodMk continuous_id))).continuousOn
      obtain ⟨a, ha, hq'⟩ := intermediate_value_Icc (by norm_num) hm
        (show q.2 ∈ Icc ((crossMove γ (q.1, -1)).2) ((crossMove γ (q.1, 1)).2) by
          rw [hfix q.1 (by simp), hfix q.1 (by simp)]
          exact ⟨h'.1.le, h'.2.le⟩)
      exact ⟨(q.1, a), ⟨hq.1, by linarith [ha.1], by linarith [ha.2]⟩, Prod.ext rfl hq'⟩

/-- **Moving the middle lines.**  In disjoint open strips with continuous inverses a continuous
bijection moves each strip by the move of its box and fixes the other points. -/
theorem exists_stripMove {P : Type*} [TopologicalSpace P] [T2Space P] {ι : Type*} [Finite ι]
    {S : ι → ℝ × ℝ → P} {H : ι → P → ℝ × ℝ} (hS : ∀ i, ContinuousOn (S i) stripBox)
    (ho : ∀ i, IsOpen (S i '' stripBox)) (hH : ∀ i, ContinuousOn (H i) (S i '' stripBox))
    (hHS : ∀ i, ∀ p ∈ stripBox, H i (S i p) = p)
    (hd : Pairwise fun i j => Disjoint (S i '' stripBox) (S j '' stripBox))
    {γ : ι → ℝ → ℝ} (hc : ∀ i, Continuous (γ i)) (hγ : ∀ i x, |γ i x| < 1) :
    ∃ K : P → P, Continuous K ∧ Bijective K ∧
      (∀ i, ∀ p ∈ stripBox, K (S i p) = S i (crossMove (γ i) p)) ∧
      ∀ y, (∀ i, y ∉ S i '' stripBox) → K y = y := by
  classical
  let K : P → P := fun y => if h : ∃ i, y ∈ S i '' stripBox then
    S h.choose (crossMove (γ h.choose) (H h.choose y)) else y
  have hoff : ∀ y, (∀ i, y ∉ S i '' stripBox) → K y = y := fun y h =>
    dif_neg fun ⟨i, hi⟩ => h i hi
  have hon : ∀ i, ∀ p ∈ stripBox, K (S i p) = S i (crossMove (γ i) p) := fun i p hp => by
    have h : ∃ k, S i p ∈ S k '' stripBox := ⟨i, p, hp, rfl⟩
    have he : h.choose = i := by
      by_contra hne
      exact disjoint_left.1 (hd hne) h.choose_spec ⟨p, hp, rfl⟩
    simp only [K, dif_pos h, he, hHS i p hp]
  have hmaps : ∀ i, ∀ p ∈ stripBox, crossMove (γ i) p ∈ stripBox := fun i p hp =>
    (image_crossMove (hc i) (hγ i)).le (mem_image_of_mem _ hp)
  have hinj : ∀ i, InjOn (S i) stripBox := fun i p hp q hq h => by
    rw [← hHS i p hp, ← hHS i q hq, h]
  refine ⟨K, continuous_iff_continuousAt.2 fun y => ?_, ⟨fun y z h => ?_, fun y => ?_⟩, hon, hoff⟩
  · by_cases hy : ∃ i, y ∈ S i '' stripBox
    · obtain ⟨i, hi⟩ := hy
      have hev : (fun z => S i (crossMove (γ i) (H i z))) =ᶠ[𝓝 y] K := by
        filter_upwards [(ho i).mem_nhds hi] with z hz
        obtain ⟨p, hp, rfl⟩ := hz
        rw [hon i p hp, hHS i p hp]
      refine ContinuousAt.congr ?_ hev
      refine ((hS i).comp ((continuous_crossMove (hc i)).comp_continuousOn (hH i)) ?_).continuousAt
        ((ho i).mem_nhds hi)
      rintro _ ⟨p, hp, rfl⟩
      rw [comp_apply, hHS i p hp]
      exact hmaps i p hp
    · let C : Set P := ⋃ i, S i '' (Icc 0 1 ×ˢ Icc (-1) 1)
      have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ⊆ stripBox := fun p hp =>
        ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
        ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((hS i).mono hsub)).isClosed
      have hyC : y ∈ Cᶜ := fun h => hy (by
        obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
        exact ⟨i, p, hsub hp, rfl⟩)
      refine continuousAt_id.congr ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hyC] with z hz
      by_cases hz' : ∃ i, z ∈ S i '' stripBox
      · obtain ⟨i, p, hp, rfl⟩ := hz'
        rw [hon i p hp, crossMove_of_one_le ?_]
        · rfl
        · by_contra! h
          exact hz (mem_iUnion.2 ⟨i, p, ⟨hp.1, abs_le.1 h.le⟩, rfl⟩)
      · exact (hoff z fun i hi => hz' ⟨i, hi⟩).symm
  · by_cases hy : ∃ i, y ∈ S i '' stripBox <;> by_cases hz : ∃ i, z ∈ S i '' stripBox
    · obtain ⟨i, p, hp, rfl⟩ := hy
      obtain ⟨k, q, hq, rfl⟩ := hz
      rw [hon i p hp, hon k q hq] at h
      obtain rfl : i = k := by_contra fun hne =>
        disjoint_left.1 (hd hne) ⟨_, hmaps i p hp, rfl⟩ ⟨_, hmaps k q hq, h.symm⟩
      rw [injective_crossMove (hγ i) (hinj i (hmaps i p hp) (hmaps i q hq) h)]
    · obtain ⟨i, p, hp, rfl⟩ := hy
      rw [hon i p hp, hoff z fun i hi => hz ⟨i, hi⟩] at h
      exact absurd ⟨i, _, hmaps i p hp, h⟩ hz
    · obtain ⟨i, p, hp, rfl⟩ := hz
      rw [hon i p hp, hoff y fun i hi => hy ⟨i, hi⟩] at h
      exact absurd ⟨i, _, hmaps i p hp, h.symm⟩ hy
    · rwa [hoff y fun i hi => hy ⟨i, hi⟩, hoff z fun i hi => hz ⟨i, hi⟩] at h
  · by_cases hy : ∃ i, y ∈ S i '' stripBox
    · obtain ⟨i, p, hp, rfl⟩ := hy
      obtain ⟨q, hq, rfl⟩ := (image_crossMove (hc i) (hγ i)).ge hp
      exact ⟨S i q, hon i q hq⟩
    · exact ⟨y, hoff y fun i hi => hy ⟨i, hi⟩⟩

end FarFloer.Contact
