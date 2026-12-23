/-
Two sides of a set that is flat in charts, from germs on a dense part of it.
-/
import Canon.Knot.StateSurface.Proofs.FibreTrackPaths
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Two sides of a flat set from germs on a dense part

A set that is the level zero of the height in charts of convex image has, in each such chart, two
connected halves beside it.  If on a dense part of the set it is told which half is the positive
one, and each chart agrees with this at all points of that part in it, the halves of small charts
make two disjoint open sides of the set.

## Main definitions

* `SkeinStructure.StateSurface.halfSign`: the two signs, which name the halves of a chart.

## Main results

* `SkeinStructure.StateSurface.exists_sides_of_germs`
-/

noncomputable section

open Set Filter Topology Metric

namespace SkeinStructure.StateSurface

section Halves

variable {M : Type*} [TopologicalSpace M] {e : OpenPartialHomeomorph M (ℂ × ℝ)} {q : M}

/-- The sign of a half of a chart. -/
def halfSign (κ : Bool) : ℝ := if κ then 1 else -1

/-- The sign of a half is not zero. -/
theorem halfSign_ne_zero (κ : Bool) : halfSign κ ≠ 0 := by cases κ <;> simp [halfSign]

/-- A point of a chart is in one half at most. -/
theorem eq_of_mem_chartHalf {κ κ' : Bool} (h : q ∈ chartHalf e (halfSign κ))
    (h' : q ∈ chartHalf e (halfSign κ')) : κ = κ' := by
  have a := h.2
  have b := h'.2
  cases κ <;> cases κ' <;> simp [halfSign] at a b ⊢ <;> linarith

/-- A point of a half is off the level zero. -/
theorem snd_ne_zero_of_mem_chartHalf {ε : ℝ} (h : q ∈ chartHalf e ε) : (e q).2 ≠ 0 :=
  fun h0 => by simpa [h0] using h.2

/-- A point off the level zero is in one of the halves. -/
theorem exists_mem_chartHalf (hq : q ∈ e.source) (h0 : (e q).2 ≠ 0) :
    ∃ κ, q ∈ chartHalf e (halfSign κ) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · exact ⟨false, hq, by simpa [halfSign] using h⟩
  · exact ⟨true, hq, by simpa [halfSign] using h⟩

/-- A chart restricts to a chart of convex image inside a given neighbourhood of a point. -/
theorem exists_chart_convex (hq : q ∈ e.source) {O : Set M} (hO : O ∈ 𝓝 q) :
    ∃ e' : OpenPartialHomeomorph M (ℂ × ℝ), q ∈ e'.source ∧ e'.source ⊆ O ∩ e.source ∧
      Convex ℝ e'.target ∧ ∀ p ∈ e'.source, e' p = e p := by
  have hnhds : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e q) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hq))
      ((e.continuousAt_symm (e.map_source hq)).preimage_mem_nhds (by rwa [e.left_inv hq]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨(e.symm.restrOpen (ball (e q) r) isOpen_ball).symm, ?_, ?_, ?_, fun p _ => rfl⟩
  · simp [hq, hr]
  · intro p hp
    replace hp : p ∈ e.source ∩ e ⁻¹' ball (e q) r := hp
    refine ⟨?_, hp.1⟩
    have := (hball hp.2).2
    rwa [mem_preimage, e.left_inv hp.1] at this
  · simp only [OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.restrOpen_source,
      OpenPartialHomeomorph.symm_source]
    rw [inter_eq_right.2 fun w hw => (hball hw).1]
    exact convex_ball _ _

end Halves

variable {M : Type*} [MetricSpace M]

/-- Germs of sides on a dense part of a set flat in charts, with which each chart agrees, make two
open sides of the set. -/
theorem exists_sides_of_germs {F S S₀ : Set M} (P : M → M → Prop) (hSF : S ⊆ F) (hS₀ : S₀ ⊆ S)
    (hdense : S ⊆ closure S₀)
    (h : ∀ x ∈ S, ∃ (e : OpenPartialHomeomorph M (ℂ × ℝ)) (b : Bool), x ∈ e.source ∧
      (∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0) ∧
      ∀ y ∈ e.source ∩ S₀, ∀ᶠ q in 𝓝 y, q ∉ F → (q ∈ chartHalf e (halfSign b) ↔ P y q)) :
    ∃ U : Bool → Set M, (∀ κ, IsOpen (U κ)) ∧ Disjoint (U true) (U false) ∧
      (∀ x ∈ S, ∃ N ∈ 𝓝 x, N \ F ⊆ U true ∪ U false) ∧ (∀ x ∈ S, ∀ κ, x ∈ closure (U κ)) ∧
      ∀ y ∈ S₀, ∀ κ, ∀ᶠ q in 𝓝 y, q ∉ F → (q ∈ U κ ↔ (κ = true ↔ P y q)) := by
  choose e b hx hzero hgerm using fun x : S => h x x.2
  choose ρ hρ hρball using fun x : S =>
    Metric.mem_nhds_iff.1 ((e x).open_source.mem_nhds (hx x))
  choose g hxg hgsub hgconv hgeq using fun x : S =>
    exists_chart_convex (hx x) (ball_mem_nhds (x : M) (div_pos (hρ x) (three_pos : (0 : ℝ) < 3)))
  -- the halves of the small charts, and those of the charts, agree
  have hhalf : ∀ (x : S) q κ, q ∈ (g x).source →
      (q ∈ chartHalf (g x) (halfSign κ) ↔ q ∈ chartHalf (e x) (halfSign κ)) := fun x q κ hq => by
    simp only [chartHalf, mem_ofPred_eq, hgeq x q hq, hq, (hgsub x hq).2, true_and]
  let H : S → Bool → Set M := fun x κ => chartHalf (g x) (halfSign (if κ then b x else !b x))
  have hsrc : ∀ x κ, H x κ ⊆ (g x).source := fun x κ => fun _ h => h.1
  have hFne : ∀ (x : S) κ q, q ∈ H x κ → q ∉ F := fun x κ q hq hqF => by
    have h0 := snd_ne_zero_of_mem_chartHalf ((hhalf x q _ (hsrc x κ hq)).1 hq)
    exact h0 ((hzero x q (hgsub x (hsrc x κ hq)).2).1 hqF)
  have hHP : ∀ (x : S), ∀ y ∈ (g x).source ∩ S₀, ∀ κ, ∀ᶠ q in 𝓝 y, q ∉ F →
      (q ∈ H x κ ↔ (κ = true ↔ P y q)) := by
    intro x y hy κ
    filter_upwards [hgerm x y ⟨(hgsub x hy.1).2, hy.2⟩, (g x).open_source.mem_nhds hy.1]
      with q hq hqs hqF
    rw [show q ∈ H x κ ↔ _ from hhalf x q _ hqs, ← hq hqF]
    cases κ
    · obtain ⟨κ', hκ'⟩ := exists_mem_chartHalf (hgsub x hqs).2
        (mt (hzero x q (hgsub x hqs).2).2 hqF)
      constructor
      · intro hn
        simp only [Bool.false_eq_true, false_iff]
        exact fun hb => by simpa using eq_of_mem_chartHalf hn hb
      · intro hn
        simp only [Bool.false_eq_true, false_iff] at hn
        rcases eq_or_ne κ' (b x) with rfl | hne
        · exact absurd hκ' hn
        · simpa [Bool.eq_not_iff.2 hne] using hκ'
    · simp
  -- of two charts that meet the larger one contains the smaller one
  have key : ∀ x z : S, ρ z ≤ ρ x → ∀ q κ κ', q ∈ H x κ → q ∈ H z κ' → κ = κ' := by
    intro x z hle q κ κ' hq hq'
    have hsub : (g z).source ⊆ (e x).source := fun p hp => hρball x <| by
      have h1 : dist q (x : M) < ρ x / 3 := (hgsub x (hsrc x κ hq)).1
      have h2 : dist q (z : M) < ρ z / 3 := (hgsub z (hsrc z κ' hq')).1
      have h3 : dist p (z : M) < ρ z / 3 := (hgsub z hp).1
      rw [mem_ball]
      linarith [dist_triangle p (z : M) (x : M), dist_triangle (z : M) q (x : M),
        dist_comm q (z : M)]
    -- the half at `q` of the smaller chart is in one half of the larger one
    have hcov : H z κ' ⊆ chartHalf (e x) (halfSign true) ∪ chartHalf (e x) (halfSign false) :=
        fun p hp => by
      obtain ⟨κ'', h''⟩ := exists_mem_chartHalf (hsub (hsrc z κ' hp))
        (mt (hzero x p (hsub (hsrc z κ' hp))).2 (hFne z κ' p hp))
      cases κ''
      exacts [Or.inr h'', Or.inl h'']
    obtain ⟨β, hβ⟩ : ∃ β, H z κ' ⊆ chartHalf (e x) (halfSign β) := by
      rcases (isPreconnected_chartHalf (hgconv z) _).subset_or_subset isOpen_chartHalf
          isOpen_chartHalf (disjoint_left.2 fun p ht hf => by
            simpa using eq_of_mem_chartHalf ht hf) hcov with hh | hh
      exacts [⟨_, hh⟩, ⟨_, hh⟩]
    obtain rfl : (if κ then b x else !b x) = β :=
      eq_of_mem_chartHalf ((hhalf x q _ (hsrc x κ hq)).1 hq) (hβ hq')
    -- compare at a point of the dense part in the smaller chart
    obtain ⟨y, hys, hyS⟩ :=
      mem_closure_iff.1 (hdense z.2) (g z).source (g z).open_source (hxg z)
    have hcl : y ∈ closure (H z κ') := mem_closure_chartHalf (halfSign_ne_zero _) hys
      ((congrArg Prod.snd (hgeq z y hys)).trans
        ((hzero z y (hgsub z hys).2).1 (hSF (hS₀ hyS))))
    obtain ⟨p, hp, h1, h2⟩ := mem_closure_iff_nhds.1 hcl _
      ((hgerm x y ⟨hsub hys, hyS⟩).and (hHP z y ⟨hys, hyS⟩ κ')) |>.imp
        fun p hp => (⟨hp.2, hp.1⟩ : p ∈ H z κ' ∧ _)
    have hpF := hFne z κ' p hp
    have e2 := (h2 hpF).1 hp
    have e1 := h1 hpF
    have e3 : p ∈ chartHalf (e x) (halfSign (if κ then b x else !b x)) := hβ hp
    cases κ <;> cases κ' <;> simp_all
    · simpa using eq_of_mem_chartHalf e1 e3
  refine ⟨fun κ => ⋃ x, H x κ, fun κ => isOpen_iUnion fun x => isOpen_chartHalf,
    disjoint_left.2 fun q ht hf => ?_, fun x hxS => ⟨_, (g ⟨x, hxS⟩).open_source.mem_nhds (hxg _),
      fun q hq => ?_⟩, fun x hxS κ => ?_, fun y hy κ => ?_⟩
  · obtain ⟨x, hx'⟩ := mem_iUnion.1 ht
    obtain ⟨z, hz'⟩ := mem_iUnion.1 hf
    rcases le_total (ρ z) (ρ x) with hle | hle
    · simpa using key x z hle q _ _ hx' hz'
    · simpa using key z x hle q _ _ hz' hx'
  · obtain ⟨hq, hqF⟩ := hq
    obtain ⟨κ, hκ⟩ := exists_mem_chartHalf (e := g ⟨x, hxS⟩) hq (by
      rw [hgeq _ q hq]
      exact mt (hzero _ q (hgsub _ hq).2).2 hqF)
    rcases eq_or_ne κ (b ⟨x, hxS⟩) with rfl | hne
    · exact Or.inl (mem_iUnion.2 ⟨⟨x, hxS⟩, by simpa [H] using hκ⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨x, hxS⟩, by simpa [H, Bool.eq_not_iff.2 hne] using hκ⟩)
  · refine closure_mono (subset_iUnion (fun z => H z κ) ⟨x, hxS⟩)
      (mem_closure_chartHalf (halfSign_ne_zero _) (hxg _) ?_)
    rw [hgeq _ _ (hxg _)]
    exact (hzero _ x (hx _)).1 (hSF hxS)
  · filter_upwards [hHP ⟨y, hS₀ hy⟩ y ⟨hxg _, hy⟩ κ,
      (g ⟨y, hS₀ hy⟩).open_source.mem_nhds (hxg _)] with q hq hqs hqF
    refine ⟨fun hU => ?_, fun hP => mem_iUnion.2 ⟨_, (hq hqF).2 hP⟩⟩
    obtain ⟨z, hz⟩ := mem_iUnion.1 hU
    refine (hq hqF).1 ?_
    obtain ⟨κ', hκ'⟩ := exists_mem_chartHalf (e := g ⟨y, hS₀ hy⟩) hqs (by
      rw [hgeq _ q hqs]
      exact mt (hzero _ q (hgsub _ hqs).2).2 hqF)
    obtain ⟨κ₁, rfl⟩ : ∃ κ₁ : Bool, (if κ₁ then b ⟨y, hS₀ hy⟩ else !b ⟨y, hS₀ hy⟩) = κ' := by
      rcases eq_or_ne κ' (b ⟨y, hS₀ hy⟩) with rfl | hne
      exacts [⟨true, rfl⟩, ⟨false, (Bool.eq_not_iff.2 hne).symm⟩]
    rcases le_total (ρ z) (ρ ⟨y, hS₀ hy⟩) with hle | hle
    · rw [← key _ z hle q κ₁ κ hκ' hz]; exact hκ'
    · rw [key z _ hle q κ κ₁ hz hκ']; exact hκ'

end SkeinStructure.StateSurface
