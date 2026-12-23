/-
Coefficients of elements of the algebra of a pointed matched circle.
-/
import Canon.BorderedFloer.BorderedAlgebra

/-!
# Coefficients at an idempotent and a set of chords

The coefficient of `I(s) a(ρ)` is linear in the element.  Multiplying by an idempotent on the left
selects the pairs `s`, on the right the pairs occupied after the chords, which are `s` without the
pairs of the initial points together with those of the final points.

## Main results

* `BorderedFloer.MatchedAlgebra.coeffAt_idempotent_mul`, `coeffAt_mul_idempotent`: products with
  idempotents.
* `BorderedFloer.MatchedAlgebra.coeffAt_one`: the coefficients of one.
-/

namespace BorderedFloer

open Finset Strand PointedMatchedCircle

namespace MatchedAlgebra

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The pairs at the final end of a section. -/
theorem image_target {f : Strand (4 * k)} (hf : Z.IsSection f) :
    f.target.image Z.matching =
      (f.source.image Z.matching \ f.moving.image fun c => Z.matching c.1) ∪
        f.moving.image fun c => Z.matching c.2 := by
  ext i
  simp only [mem_image, mem_union, mem_sdiff, moving, mem_filter, mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨m, hm⟩ := mem_target.1 hj
    by_cases hmj : m = j
    · subst hmj
      refine .inl ⟨⟨m, mem_source.2 ⟨m, hm⟩, rfl⟩, ?_⟩
      rintro ⟨c, ⟨hc, hne⟩, he⟩
      have e : c.1 = m := hf.1 (mem_source.2 ⟨_, hc⟩) (mem_source.2 ⟨m, hm⟩) he
      rw [e, hm] at hc
      exact hne (e.trans (Option.some.inj hc))
    · exact .inr ⟨(m, j), ⟨hm, hmj⟩, rfl⟩
  · rintro (⟨⟨m, hm, rfl⟩, hnot⟩ | ⟨c, ⟨hc, -⟩, rfl⟩)
    · obtain ⟨j, hj⟩ := mem_source.1 hm
      by_cases hmj : m = j
      · subst hmj
        exact ⟨m, mem_target.2 ⟨m, hj⟩, rfl⟩
      · exact absurd ⟨(m, j), ⟨hj, hmj⟩, rfl⟩ hnot
    · exact ⟨c.2, mem_target.2 ⟨c.1, hc⟩, rfl⟩

/-- An element multiplied by `I(s)` on the right keeps the terms whose final pairs are `s`. -/
theorem mul_idempotent_apply (a : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
    (h : Strand (4 * k)) :
    (a * idempotent Z s).toStrands h =
      if h.target.image Z.matching = s then a.toStrands h else 0 := by
  classical
  change (a.toStrands * (idempotent Z s).toStrands) h = _
  have key : ∀ f g : Strand (4 * k),
      (if Composable f g ∧ f.comp g = h then a.toStrands f * (idempotent Z s).toStrands g else 0) =
        if Composable f g ∧ f.comp g = h then
          (if h.target.image Z.matching = s then
            a.toStrands f * (1 : MatchedAlgebra Z).toStrands g else 0) else 0 := fun f g => by
    by_cases hc : Composable f g ∧ f.comp g = h
    · rw [if_pos hc, if_pos hc]
      obtain ⟨hc, rfl⟩ := hc
      rw [(target_comp hc.1).1, idempotent_apply, one_apply]
      simp only [moving_eq_empty]
      by_cases hg : g.IsHorizontal
      · have e : g.target = g.source := by
          rw [hg.eq_idStrand, (target_idStrand _).1, (target_idStrand _).2.1]
        rw [e]
        by_cases hs : g.source.image Z.matching = s <;> simp [hs]
      · simp [hg]
    · rw [if_neg hc, if_neg hc]
  rw [StrandsAlgebra.mul_apply]
  simp only [key]
  split_ifs with hs
  · exact congrFun (congrArg MatchedAlgebra.toStrands (_root_.mul_one a)) h
  · simp

/-- The coefficient is additive. -/
theorem coeffAt_add (a b : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    (a + b).coeffAt s ρ = a.coeffAt s ρ + b.coeffAt s ρ := by
  unfold coeffAt
  split_ifs
  · rfl
  · rfl

/-- Multiplying by an idempotent on the left selects the initial pairs. -/
theorem coeffAt_idempotent_mul (b : MatchedAlgebra Z) (i s : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    (idempotent Z i * b).coeffAt s ρ = if s = i then b.coeffAt s ρ else 0 := by
  unfold coeffAt
  by_cases h : ∃ f, Z.IsSection f ∧ f.moving = ρ ∧ f.source.image Z.matching = s
  · rw [dif_pos h, dif_pos h, idempotent_mul_apply, h.choose_spec.2.2]
  · simp [dif_neg h]

/-- Multiplying by an idempotent on the right selects the pairs occupied after the chords. -/
theorem coeffAt_mul_idempotent (a : MatchedAlgebra Z) (i s : Finset (Fin (2 * k)))
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    (a * idempotent Z i).coeffAt s ρ =
      if (s \ ρ.image fun c => Z.matching c.1) ∪ ρ.image (fun c => Z.matching c.2) = i then
        a.coeffAt s ρ else 0 := by
  unfold coeffAt
  by_cases h : ∃ f, Z.IsSection f ∧ f.moving = ρ ∧ f.source.image Z.matching = s
  · rw [dif_pos h, dif_pos h, mul_idempotent_apply, image_target h.choose_spec.1,
      h.choose_spec.2.1, h.choose_spec.2.2]
  · simp [dif_neg h]

/-- Over every set of pairs there is a horizontal section. -/
theorem exists_horizontal_section (s : Finset (Fin (2 * k))) :
    ∃ f : Strand (4 * k), Z.IsSection f ∧ f.moving = ∅ ∧ f.source.image Z.matching = s := by
  classical
  have hsurj : Function.Surjective Z.matching := fun i => by
    by_contra h
    have h0 := Z.card_fiber i
    rw [Finset.card_eq_two] at h0
    obtain ⟨a, b, -, hab⟩ := h0
    have : a ∈ univ.filter fun p => Z.matching p = i := hab ▸ Finset.mem_insert_self a _
    exact h ⟨a, (Finset.mem_filter.1 this).2⟩
  choose g hg using hsurj
  refine ⟨idStrand (s.image g), ⟨?_, ?_⟩, (moving_eq_empty _).2 (idStrand_isHorizontal _), ?_⟩
  · rw [(target_idStrand _).2.1]
    intro a ha b hb e
    simp only [coe_image, Set.mem_image] at ha hb
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨j, -, rfl⟩ := hb
    rw [hg, hg] at e
    rw [e]
  · rw [(target_idStrand _).1]
    intro a ha b hb e
    simp only [coe_image, Set.mem_image] at ha hb
    obtain ⟨i, -, rfl⟩ := ha
    obtain ⟨j, -, rfl⟩ := hb
    rw [hg, hg] at e
    rw [e]
  · rw [(target_idStrand _).2.1, Finset.image_image]
    exact (Finset.image_congr fun i _ => hg i).trans Finset.image_id

/-- One has coefficient one without chords and zero otherwise. -/
theorem coeffAt_one (s : Finset (Fin (2 * k))) (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    (1 : MatchedAlgebra Z).coeffAt s ρ = if ρ = ∅ then 1 else 0 := by
  classical
  by_cases hρ : ρ = ∅
  · subst hρ
    obtain ⟨f, hf, hm, hs⟩ := exists_horizontal_section (Z := Z) s
    rw [if_pos rfl, ← hm, ← hs, coeffAt_eq _ hf, one_apply, if_pos ⟨hf, hm⟩]
  · rw [if_neg hρ]
    unfold coeffAt
    by_cases h : ∃ f, Z.IsSection f ∧ f.moving = ρ ∧ f.source.image Z.matching = s
    · rw [dif_pos h, one_apply, if_neg fun e => hρ (h.choose_spec.2.1 ▸ e.2)]
    · rw [dif_neg h]

end MatchedAlgebra

end BorderedFloer
