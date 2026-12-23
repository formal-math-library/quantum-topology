/-
The word of a path that crosses the discs finitely many times.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.FaceTree
import Mathlib.Data.Finset.Sort

/-!
# The word of a path crossing the discs

A path that meets the middle discs at finitely many parameters, passing each time from one side of
the disc to the other, has for word the product of its letters in their order.  When the word has
one letter for each crossing, consecutive crossings do not cancel.

## Main results

* `SkeinStructure.Guts.DiscSystem.word_eq_prod_letters`.
* `SkeinStructure.Guts.DiscSystem.letter_ne_of_length_eq`.
-/

open Set Topology Metric Filter FreeGroup
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

variable (D) in
/-- The open half of the slab of a disc on one of its sides. -/
def half (l : Fin m × Bool) : Set X :=
  D.slab l.1 '' {p | if l.2 then 0 < p.2 else p.2 < 0}

/-- A half slab misses the middles of the discs. -/
theorem notMem_middle_of_mem_half {l : Fin m × Bool} {x : X} (hx : x ∈ D.half l) :
    x ∉ D.middle := by
  obtain ⟨p, hp, rfl⟩ := hx
  simp only [middle, mem_iUnion, not_exists]
  rintro j ⟨q, hq, e⟩
  obtain rfl : j = l.1 := by
    by_contra h
    exact disjoint_left.1 (D.disjoint_range h) ⟨q, rfl⟩ ⟨p, e.symm⟩
  cases (D.isOpenEmbedding_slab l.1).injective e
  obtain ⟨i, b⟩ := l
  cases b <;> simp_all [mem_ofPred_eq]

variable [T2Space X]

/-- The primitive of a disc on a half of its slab. -/
theorem crossings_g_half {l : Fin m × Bool} {x : X} (hx : x ∈ D.half l) :
    D.crossings.g (some l.1) x = if l.2 then of l.1 else 1 := by
  obtain ⟨i, b⟩ := l
  obtain ⟨p, hp, rfl⟩ := hx
  simp only [crossings, Option.elim_some, (D.isOpenEmbedding_slab i).injective.mem_set_image]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, mem_ofPred_eq] at hp ⊢
  · rw [if_neg hp.not_ge]
  · rw [if_pos hp.le]

variable {a b : X} {γ : Path a b} {T : Finset I} {letter : I → Fin m × Bool}

/-- The crossing data: the parameters in the middle discs, and at each the side of arrival. -/
structure Crossing (γ : Path a b) (T : Finset I) (letter : I → Fin m × Bool) : Prop where
  /-- The ends are off the middle discs. -/
  zero_notMem : 0 ∉ T
  /-- The ends are off the middle discs. -/
  one_notMem : 1 ∉ T
  /-- The other parameters are off the middle discs. -/
  notMem_middle : ∀ s ∉ T, γ s ∉ D.middle
  /-- A crossing point lies in the middle disc of its letter. -/
  mem_middle : ∀ s ∈ T, ∃ z, D.slab (letter s).1 (z, 0) = γ s
  /-- The letter is the side after the crossing. -/
  right : ∀ s ∈ T, ∀ᶠ t in 𝓝 s, s < t → γ t ∈ D.half (letter s)
  /-- The opposite side comes before it. -/
  left : ∀ s ∈ T, ∀ᶠ t in 𝓝 s, t < s → γ t ∈ D.half ((letter s).1, !(letter s).2)

/-- **The word of a path crossing the discs is the product of its letters.** -/
theorem word_eq_prod_letters (h : D.Crossing γ T letter) :
    D.word γ = FreeGroup.mk ((T.sort (· ≤ ·)).map letter) := by
  classical
  have hs : (T.sort (· ≤ ·)).Pairwise (· < ·) := (T.sortedLT_sort).pairwise
  let keep : I → I → Bool := fun u s => decide (s < u ∨ (s = u ∧ (letter s).2 = true))
  let ψ : I → FreeGroup (Fin m) := fun u =>
    (D.crossings.lift γ u).val * (FreeGroup.mk (((T.sort (· ≤ ·)).filter (keep u)).map letter))⁻¹
  suffices hψ : IsLocallyConstant ψ by
    have := hψ.apply_eq_of_preconnectedSpace 0 1
    have h0 : (T.sort (· ≤ ·)).filter (keep 0) = [] := List.filter_eq_nil_iff.2 fun s hs' => by
      have : s ≠ 0 := fun e => h.zero_notMem (e ▸ (Finset.mem_sort _).1 hs')
      simp [keep, this]
    have h1 : (T.sort (· ≤ ·)).filter (keep 1) = T.sort (· ≤ ·) :=
      List.filter_eq_self.2 fun s hs' => by
        have : s ≠ 1 := fun e => h.one_notMem (e ▸ (Finset.mem_sort _).1 hs')
        simp [keep, lt_of_le_of_ne unitInterval.le_one' this]
    simp only [ψ, h0, h1, D.crossings.lift_zero, D.crossings.lift_one, List.map_nil, one_mul,
      ← one_eq_mk, inv_one] at this
    exact (mul_inv_eq_one.1 this.symm :)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_
  have hval : ∀ o, γ u ∈ D.crossings.U o → ∀ᶠ t in 𝓝 u, (D.crossings.lift γ t).val =
      (D.crossings.lift γ u).val * (D.crossings.g o (γ u))⁻¹ * D.crossings.g o (γ t) := by
    intro o ho
    filter_upwards [(D.crossings.lift γ).continuous.continuousAt.preimage_mem_nhds
      ((D.crossings.isOpen_sheet o
        ((D.crossings.lift γ u).val * (D.crossings.g o (γ u))⁻¹)).mem_nhds
          ⟨by rwa [D.crossings.pt_lift], by rw [D.crossings.pt_lift, inv_mul_cancel_right]⟩)]
      with t ht
    have := ht.2
    rwa [D.crossings.pt_lift] at this
  have hfar : ∀ᶠ t in 𝓝 u, ∀ s ∈ T, s ≠ u → (s < t ↔ s < u) ∧ s ≠ t := by
    rw [eventually_all_finset]
    intro s _
    rcases lt_trichotomy s u with hlt | rfl | hgt
    · filter_upwards [Ioi_mem_nhds hlt] with t ht _
      exact ⟨iff_of_true ht hlt, ne_of_lt ht⟩
    · exact Eventually.of_forall fun t ht => absurd rfl ht
    · filter_upwards [Iio_mem_nhds hgt] with t ht _
      exact ⟨iff_of_false ht.not_gt hgt.not_gt, ne_of_gt ht⟩
  by_cases hu : u ∈ T
  · obtain ⟨z, hz⟩ := h.mem_middle u hu
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((Finset.mem_sort (· ≤ ·)).2 hu)
    have hp := hl ▸ hs
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp
    obtain ⟨-, ⟨hp₂, -⟩, hp₁⟩ := hp
    have hg : D.crossings.g (some (letter u).1) (γ u) = of (letter u).1 := by
      rw [← hz]
      show (if _ then _ else _) = _
      exact if_pos ⟨(z, 0), show (0 : ℝ) ≤ 0 from le_rfl, rfl⟩
    filter_upwards [hfar, hval (some (letter u).1) ⟨_, hz⟩, h.left u hu, h.right u hu]
      with t ht hv hL hR
    have hmem : ∀ s ∈ l₁ ++ u :: l₂, s ∈ T := fun s hs' =>
      (Finset.mem_sort (· ≤ ·)).1 (hl ▸ hs')
    have e₁ : ∀ v, (v = t ∨ v = u) → l₁.filter (keep v) = l₁ := fun v hv' =>
      List.filter_eq_self.2 fun s hs' => by
        have hlt : s < u := (hp₁ s hs').1
        have h' := ht s (hmem s (List.mem_append_left _ hs')) hlt.ne
        rcases hv' with rfl | rfl
        · simp [keep, h'.1.2 hlt]
        · simp [keep, hlt]
    have e₂ : ∀ v, (v = t ∨ v = u) → l₂.filter (keep v) = [] := fun v hv' =>
      List.filter_eq_nil_iff.2 fun s hs' => by
        have hlt : u < s := hp₂ s hs'
        have h' := ht s (hmem s (List.mem_append_right _ (List.mem_cons_of_mem _ hs'))) hlt.ne'
        rcases hv' with rfl | rfl
        · have hn : ¬ s < v := fun h'' => hlt.not_gt (h'.1.1 h'')
          simp [keep, h'.2, not_lt.1 hn]
        · simp [keep, hlt.not_gt, hlt.ne']
    simp only [ψ, hl, List.filter_append, e₁ t (Or.inl rfl), e₁ u (Or.inr rfl), List.filter_cons,
      e₂ t (Or.inl rfl), e₂ u (Or.inr rfl)]
    have hmk : ∀ (A : List (Fin m × Bool)) (i : Fin m) (c : Bool), FreeGroup.mk (A ++ [(i, c)]) =
        FreeGroup.mk A * if c then of i else (of i)⁻¹ := fun A i c => by
      cases c <;> rfl
    rw [hv, hg]
    rcases lt_trichotomy t u with hlt | rfl | hgt
    · rw [show keep t u = false by simp [keep, hlt.not_gt, hlt.ne'],
        crossings_g_half (l := ((letter u).1, !(letter u).2)) (hL hlt)]
      rcases hb : letter u with ⟨i, _ | _⟩ <;> simp [keep, hb, hmk, mul_assoc]
    · simp [← hg]
    · rw [show keep t u = true by simp [keep, hgt], crossings_g_half (l := letter u) (hR hgt)]
      rcases hb : letter u with ⟨i, _ | _⟩ <;> simp [keep, hb, hmk, mul_assoc]
  · filter_upwards [hfar, hval none (h.notMem_middle u hu)] with t ht hv
    have e : (T.sort (· ≤ ·)).filter (keep t) = (T.sort (· ≤ ·)).filter (keep u) :=
      List.filter_congr fun s hs' => by
        have hsT := (Finset.mem_sort (· ≤ ·)).1 hs'
        have hsu : s ≠ u := fun e => hu (e ▸ hsT)
        simp [keep, (ht s hsT hsu).1, (ht s hsT hsu).2, hsu]
    have hn : ∀ x, D.crossings.g none x = 1 := fun _ => rfl
    simp [ψ, e, hv, hn]

/-- **Without cancellation consecutive crossings are not inverse.** -/
theorem letter_ne_of_length_eq (h : D.Crossing γ T letter)
    (hlen : (D.word γ).toWord.length = T.card) {s t : I} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t)
    (hnone : ∀ u ∈ T, ¬ (s < u ∧ u < t)) :
    letter t ≠ ((letter s).1, !(letter s).2) := by
  classical
  have hred : IsReduced ((T.sort (· ≤ ·)).map letter) := by
    rw [isReduced_iff_reduce_eq]
    refine (reduce.red.sublist).eq_of_length ?_
    rw [← toWord_mk, ← word_eq_prod_letters h, hlen]
    simp
  have hsort : (T.sort (· ≤ ·)).Pairwise (· < ·) := (T.sortedLT_sort).pairwise
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem ((Finset.mem_sort (· ≤ ·)).2 hs)
  have htl : t ∈ l₁ ++ s :: l₂ := hl ▸ (Finset.mem_sort (· ≤ ·)).2 ht
  have hp := hl ▸ hsort
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hp
  obtain ⟨-, ⟨hp₂, hp₂'⟩, hp₁⟩ := hp
  have ht₂ : t ∈ l₂ := by
    simp only [List.mem_append, List.mem_cons] at htl
    rcases htl with h' | rfl | h'
    · exact absurd (hp₁ t h').1 hst.not_gt
    · exact absurd hst (lt_irrefl _)
    · exact h'
  obtain _ | ⟨u, l₃⟩ := l₂
  · simp at ht₂
  obtain rfl : u = t := by
    rcases List.mem_cons.1 ht₂ with rfl | h'
    · rfl
    · refine absurd ⟨hp₂ u (List.mem_cons_self ..), (List.pairwise_cons.1 hp₂').1 t h'⟩
        (hnone u ?_)
      exact (Finset.mem_sort (· ≤ ·)).1 (hl ▸ by simp)
  have h2 := hred.infix (L₁ := [letter s, letter u]) ⟨l₁.map letter, l₃.map letter, by simp [hl]⟩
  intro e
  rw [e] at h2
  simp at h2

end SkeinStructure.Guts.DiscSystem

end
