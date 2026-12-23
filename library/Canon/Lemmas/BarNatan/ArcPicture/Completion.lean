/-
Additional strings that join the circles of a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Flows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Sym.Card
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Additional strings that join the circles of a picture

Strings between marked points with one label are added to a picture until all its circles are
joined. With as few strings as possible, no flow runs through them, so the picture keeps its
labelling.

## Main results

* `BarNatan.IsLabelling.exists_completion`

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace BarNatan

/-- In front of the marked point `x` there are the places `(i, x)` with `i < M`, and the last place
`(M, x)` is the marked point itself. For every pair of marked points in the set `E` a string joins a
place in front of one with a place in front of the other. -/
def addStrings {D : Type*} [DecidableEq D] (α : Perm D) (E : Finset (Sym2 D)) {M : ℕ}
    (e : D ≃ Fin M) (d : Fin (M + 1) × D) : Fin (M + 1) × D :=
  Fin.lastCases (motive := fun _ => Fin (M + 1) × D) (Fin.last M, α d.2)
    (fun i => if s(d.2, e.symm i) ∈ E then ((e d.2).castSucc, e.symm i) else (i.castSucc, d.2)) d.1

/-- **Completion of a picture.** Strings between places in front of marked points with one label
join all the circles, and the picture keeps its labelling. -/
theorem IsLabelling.exists_completion {D C R : Type*} [Fintype D] [DecidableEq D] [DecidableEq C]
    {v : D → C} {σ α : Perm D} {ρ : D → R} (h : IsLabelling v σ α ρ)
    (hconn : ∀ f : R → ZMod 2, (∀ d, f (ρ (α d)) = f (ρ d)) → ∀ d e, f (ρ d) = f (ρ e))
    (hσ : ∀ u : D → ZMod 2, (∀ d, u (σ d) = u d) → ∀ d e, v d = v e → u d = u e) {M : ℕ}
    (e : D ≃ Fin M) {τ : Perm (Fin (M + 1) × D)}
    (hτ : τ = prodShear (finRotate (M + 1)) fun j => if j = Fin.last M then σ else Equiv.refl _) :
    ∃ β : Perm (Fin (M + 1) × D), IsLabelling (fun d => v d.2) τ β (fun d => ρ d.2) ∧
      (∀ u : Fin (M + 1) × D → ZMod 2, (∀ d, u (τ d) = u d) → (∀ d, u (β d) = u d) →
        ∀ d e, u d = u e) ∧
      ∀ x, β (Fin.last M, x) = (Fin.last M, α x) := by
  classical
  let P : Finset (Sym2 D) → Prop := fun E => (∀ x y, s(x, y) ∈ E → ρ x = ρ y) ∧
    ∀ u : D → ZMod 2, (∀ d, u (σ d) = u d) → (∀ d, u (α d) = u d) →
      (∀ x y, s(x, y) ∈ E → u x = u y) → ∀ x y, u x = u y
  obtain ⟨E, ⟨hEρ, hE⟩, hmin⟩ : ∃ E, P E ∧ ∀ E', P E' → E.card ≤ E'.card := by
    have h0 : P {p | ∀ x y, p = s(x, y) → ρ x = ρ y} := by
      refine ⟨fun x y hxy => (Finset.mem_filter.1 hxy).2 x y rfl, fun u hu hu' hu2 x y => ?_⟩
      obtain ⟨f, rfl⟩ := (Function.factorsThrough_iff (f := ρ) u).1 fun x y hxy =>
        hu2 x y (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x' y' h' => by
          rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hxy, hxy.symm]⟩)
      exact hconn f hu' x y
    obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image (Finset.univ.filter P) Finset.card
      ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
    exact ⟨E, (Finset.mem_filter.1 hE).2, fun E' hE' =>
      hmin E' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE'⟩)⟩
  have hlast : ∀ x, addStrings α E e (Fin.last M, x) = (Fin.last M, α x) := fun x => by
    simp [addStrings]
  have hcast : ∀ i x, addStrings α E e (i.castSucc, x) = if s(x, e.symm i) ∈ E
      then ((e x).castSucc, e.symm i) else (i.castSucc, x) := fun i x => by
    simp [addStrings]
  have hinv : Function.Involutive (addStrings α E e) := by
    rintro ⟨j, x⟩
    induction j using Fin.lastCases with
    | last => rw [hlast, hlast, h.flip]
    | cast i =>
      rw [hcast]
      split_ifs with h1
      · rw [hcast, e.symm_apply_apply, if_pos (Sym2.eq_swap ▸ h1), e.apply_symm_apply]
      · rw [hcast, if_neg h1]
  have hτl : ∀ x, τ (Fin.last M, x) = (0, σ x) := fun x => by
    simp [hτ, prodShear]
  have hτc : ∀ (i : Fin M) x, τ (i.castSucc, x) = (i.succ, x) := fun i x => by
    simp [hτ, prodShear, i.castSucc_ne_last]
  refine ⟨hinv.toPerm, ⟨hinv, ?_, ?_⟩, ?_, hlast⟩
  · rintro ⟨j, x⟩
    show ρ (τ (addStrings α E e (j, x))).2 = ρ x
    induction j using Fin.lastCases with
    | last => rw [hlast, hτl, h.face]
    | cast i =>
      rw [hcast]
      split_ifs with h1
      · rw [hτc, hEρ _ _ h1]
      · rw [hτc]
  · intro z hz
    -- a flow vanishes on the additional strings
    have h0 : ∀ (i : Fin M) x, z (i.castSucc, x) = 0 := by
      intro i x
      by_cases h1 : s(x, e.symm i) ∈ E
      swap
      · exact hz.fixed _ ((hcast i x).trans (if_neg h1))
      by_cases h2 : x = e.symm i
      · refine hz.fixed _ ((hcast i x).trans ?_)
        rw [if_pos h1, ← h2, show e x = i by rw [h2, e.apply_symm_apply]]
      obtain ⟨u, hu, hu', hu2, hne⟩ : ∃ u : D → ZMod 2, (∀ d, u (σ d) = u d) ∧
          (∀ d, u (α d) = u d) ∧ (∀ x' y', s(x', y') ∈ E.erase s(x, e.symm i) → u x' = u y') ∧
            u x ≠ u (e.symm i) := by
        by_contra! h3
        refine (Finset.card_erase_lt_of_mem h1).not_ge (hmin _ ⟨fun x' y' h' =>
          hEρ _ _ (Finset.mem_of_mem_erase h'), fun u hu hu' hu2 => hE u hu hu' fun x' y' h' => ?_⟩)
        by_cases h4 : s(x', y') = s(x, e.symm i)
        · rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h3 u hu hu' hu2, (h3 u hu hu' hu2).symm]
        · exact hu2 x' y' (Finset.mem_erase.2 ⟨h4, h'⟩)
      have h3 : ∑ d, z d * u d.2 = 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image v) (g := fun d => v d.2)
          fun d _ => Finset.mem_image_of_mem v (Finset.mem_univ d.2)]
        refine Finset.sum_eq_zero fun c hc => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hc
        rw [Finset.sum_congr rfl fun d hd => congrArg (z d * ·)
          (hσ u hu d.2 y (Finset.mem_filter.1 hd).2), ← Finset.sum_mul, hz.sum, zero_mul]
      have h5 : addStrings α E e (i.castSucc, x) = ((e x).castSucc, e.symm i) := by
        rw [hcast, if_pos h1]
      have h6 : u x + u (e.symm i) = 1 := by
        revert hne
        generalize u x = a
        generalize u (e.symm i) = b
        revert a b
        decide
      have h7 : ((e x).castSucc, e.symm i) ≠ (i.castSucc, x) := fun h =>
        h2 (Prod.ext_iff.1 h).2.symm
      have h4 : ∑ d, (z d * u d.2 + if d = (i.castSucc, x) then z (i.castSucc, x) else 0) = 0 := by
        refine Finset.sum_involution (fun d _ => addStrings α E e d) (fun d _ => ?_)
          (fun d _ hd hd' => ?_) (fun _ _ => Finset.mem_univ _) fun d _ => hinv d
        · have hflip : ∀ d, z (addStrings α E e d) = z d := hz.flip
          have h8 := hflip (i.castSucc, x)
          rw [h5] at h8
          by_cases hd : d = (i.castSucc, x)
          · rw [hd, h5, if_pos rfl, if_neg h7, h8]
            linear_combination z (i.castSucc, x) * (h6 + CharTwo.two_eq_zero (R := ZMod 2))
          by_cases hd' : addStrings α E e d = (i.castSucc, x)
          · rw [hd', if_neg hd, if_pos rfl, ← hinv d, hd', h5, h8]
            linear_combination z (i.castSucc, x) * (h6 + CharTwo.two_eq_zero (R := ZMod 2))
          rw [if_neg hd, if_neg hd', hflip, add_zero, add_zero,
            show u (addStrings α E e d).2 = u d.2 from ?_, CharTwo.add_self_eq_zero]
          obtain ⟨j, x'⟩ := d
          induction j using Fin.lastCases with
          | last => rw [hlast, hu']
          | cast j =>
            rw [hcast]
            split_ifs with h9
            · refine (hu2 _ _ (Finset.mem_erase.2 ⟨fun h10 => ?_, h9⟩)).symm
              rcases Sym2.eq_iff.1 h10 with ⟨rfl, h11⟩ | ⟨rfl, h11⟩
              · exact hd (by rw [e.symm.injective h11])
              · exact hd' (by rw [hcast, if_pos h9, h11, e.apply_symm_apply])
            · rfl
        · have h8 : d ≠ (i.castSucc, x) := fun h => h7 (by rw [← h5, ← h, hd'])
          rw [hz.fixed d hd', if_neg h8] at hd
          simp at hd
      rw [Finset.sum_add_distrib, h3, zero_add, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _)] at h4
      exact h4
    obtain ⟨f, hf⟩ := h.potential (fun x => z (Fin.last M, x)) {
      flip := fun x => by rw [← hlast]; exact hz.flip _
      fixed := fun x hx => hz.fixed _ ((hlast x).trans (by rw [hx]))
      sum := fun c => by
        have h1 := hz.sum c
        rw [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_castSucc] at h1
        simpa [h0, Finset.sum_filter] using h1 }
    refine ⟨f, fun ⟨j, x⟩ => ?_⟩
    show f (ρ x) + f (ρ (addStrings α E e (j, x)).2) = z (j, x)
    induction j using Fin.lastCases with
    | last => rw [hlast, hf]
    | cast i =>
      rw [hcast, h0]
      split_ifs with h1
      · rw [← hEρ _ _ h1, CharTwo.add_self_eq_zero]
      · rw [CharTwo.add_self_eq_zero]
  · intro u hu hu' d d'
    have h1 : ∀ (j : Fin (M + 1)) x, u (j, x) = u (0, x) := fun j x => by
      induction j using Fin.induction with
      | zero => rfl
      | succ i ih => rw [← hτc, hu, ih]
    have h2 := hE (fun x => u (0, x)) (fun x => by rw [← hτl, hu, h1])
      (fun x => by rw [← h1 (Fin.last M), ← hlast, ← h1 (Fin.last M)]; exact hu' _)
      (fun x y hxy => by
        have h3 := hu' ((e y).castSucc, x)
        rw [Function.Involutive.coe_toPerm, hcast, e.symm_apply_apply, if_pos hxy,
          h1 (e x).castSucc, h1 (e y).castSucc] at h3
        exact h3.symm)
    rw [← Prod.mk.eta (p := d), ← Prod.mk.eta (p := d'), h1, h1 d'.1]
    exact h2 _ _

end BarNatan
