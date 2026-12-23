/-
The bordered algebra as a differential algebra over its idempotents.
-/
import Canon.BorderedFloer.GroundedAlgebra
import Canon.BorderedFloer.MatchedAlgebra

/-!
# The bordered algebra over its ring of idempotents

The idempotents `I(s)` of `A(Z)`, for the sets `s` of pairs, are nonzero orthogonal cycles with
sum one, so `A(Z)` is a differential algebra over the ground ring that they span.

## Main definition

* `BorderedFloer.borderedDGA Z`: this differential algebra.
-/

namespace BorderedFloer

open Finset Strand PointedMatchedCircle

namespace MatchedAlgebra

variable {k : ℕ} {Z : PointedMatchedCircle k}

open Classical in
/-- The coefficients of `I(s)`. -/
theorem idempotent_apply (s : Finset (Fin (2 * k))) (f : Strand (4 * k)) :
    (idempotent Z s).toStrands f =
      if Z.IsSection f ∧ f.IsHorizontal ∧ f.source.image Z.matching = s then 1 else 0 :=
  rfl

open Classical in
/-- The coefficients of one. -/
theorem one_apply (f : Strand (4 * k)) :
    (1 : MatchedAlgebra Z).toStrands f = if Z.IsSection f ∧ f.moving = ∅ then 1 else 0 :=
  rfl

/-- Multiplying by `I(s)` on the left keeps the terms whose initial pairs are those of `s`. -/
theorem idempotent_mul_apply (a : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
    (h : Strand (4 * k)) :
    (idempotent Z s * a).toStrands h =
      if h.source.image Z.matching = s then a.toStrands h else 0 := by
  classical
  change ((idempotent Z s).toStrands * a.toStrands) h = _
  have key : ∀ f g : Strand (4 * k),
      (if Composable f g ∧ f.comp g = h then (idempotent Z s).toStrands f * a.toStrands g else 0) =
        if Composable f g ∧ f.comp g = h then
          (if h.source.image Z.matching = s then
            (1 : MatchedAlgebra Z).toStrands f * a.toStrands g else 0) else 0 := fun f g => by
    split_ifs with hc hs
    · obtain ⟨hc, rfl⟩ := hc
      rw [(target_comp hc.1).2] at hs
      simp [idempotent_apply, one_apply, moving_eq_empty, hs]
    · obtain ⟨hc, rfl⟩ := hc
      rw [idempotent_apply]
      rw [(target_comp hc.1).2] at hs
      simp [hs]
    · rfl
  rw [StrandsAlgebra.mul_apply]
  simp only [key]
  split_ifs with hs
  · exact (congrFun (congrArg MatchedAlgebra.toStrands (_root_.one_mul a)) h)
  · simp

/-- The idempotents are orthogonal. -/
theorem idempotent_mul_idempotent (s t : Finset (Fin (2 * k))) :
    idempotent Z s * idempotent Z t = if s = t then idempotent Z s else 0 := by
  classical
  apply toStrands_injective
  ext h
  rw [idempotent_mul_apply]
  split_ifs with h1 h2 h2
  · subst h2; rfl
  · rw [idempotent_apply, if_neg fun e => h2 (h1.symm.trans e.2.2)]
    rfl
  · rw [idempotent_apply, if_neg fun e => h1 e.2.2]
  · rfl

/-- The idempotents sum to one. -/
theorem sum_idempotent : ∑ s, idempotent Z s = 1 := by
  classical
  apply toStrands_injective
  ext h
  let ev : MatchedAlgebra Z →+ ZMod 2 :=
    { toFun := fun a => a.toStrands h, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ s, idempotent Z s) = ev 1
  rw [map_sum]
  change ∑ s, (idempotent Z s).toStrands h = (1 : MatchedAlgebra Z).toStrands h
  simp only [idempotent_apply, one_apply, moving_eq_empty]
  by_cases hh : Z.IsSection h ∧ h.IsHorizontal <;> simp [hh, ← and_assoc]

/-- The idempotents are cycles. -/
theorem differential_idempotent (s : Finset (Fin (2 * k))) :
    differential (idempotent Z s) = 0 := by
  classical
  apply toStrands_injective
  ext h
  change StrandsAlgebra.differential (idempotent Z s).toStrands h = 0
  rw [StrandsAlgebra.differential_apply]
  refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun σ hσ => ?_
  rw [idempotent_apply]
  split_ifs with h1 h2 <;> try rfl
  have h0 := (target_idStrand f.source).2.2
  rw [← h2.2.1.eq_idStrand, Strand.inv, Finset.card_eq_zero] at h0
  simp [h0] at hσ

/-- No idempotent is zero: over every set of pairs there is a set of points with one of each. -/
theorem idempotent_ne_zero (s : Finset (Fin (2 * k))) : idempotent Z s ≠ 0 := fun e => by
  classical
  have hsurj : Function.Surjective Z.matching := fun i => by
    obtain ⟨p, hp⟩ := card_pos.1 ((Z.card_fiber i).symm ▸ two_pos)
    exact ⟨p, (mem_filter.1 hp).2⟩
  obtain ⟨g, hg⟩ := hsurj.hasRightInverse
  have hinj : Set.InjOn Z.matching (s.image g) := by
    rw [coe_image]
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h
    rw [hg, hg] at h
    rw [h]
  have him : (idStrand (s.image g)).source.image Z.matching = s := by
    rw [(target_idStrand _).2.1, image_image, (funext hg : Z.matching ∘ g = id), image_id]
  have h := idempotent_apply (Z := Z) s (idStrand (s.image g))
  rw [e, if_pos ⟨by simpa only [IsSection, target_idStrand, and_self] using hinj,
    idStrand_isHorizontal _, him⟩] at h
  exact zero_ne_one h

end MatchedAlgebra

/-- The bordered algebra `A(Z)` as a differential algebra over the ring of its idempotents.

See more: lot-bordered-heegaard-floer p.31
Convention: all summands `A(Z, i)` together, so the ground ring has an idempotent `I(s)` for every set `s` of pairs, of any size. -/
noncomputable def borderedDGA {k : ℕ} (Z : PointedMatchedCircle k) :
    GroundedDGA (MatchedAlgebra Z) (Finset (Fin (2 * k))) where
  d := MatchedAlgebra.differential
  d_d := MatchedAlgebra.differential_differential
  d_mul := MatchedAlgebra.differential_mul
  ι := MatchedAlgebra.idempotent Z
  ι_mul_ι := MatchedAlgebra.idempotent_mul_idempotent
  sum_ι := MatchedAlgebra.sum_idempotent
  d_ι := MatchedAlgebra.differential_idempotent
  ι_ne_zero := MatchedAlgebra.idempotent_ne_zero

end BorderedFloer
