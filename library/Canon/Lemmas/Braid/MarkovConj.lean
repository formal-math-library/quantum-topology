import Canon.Lemmas.Braid.BlockTwist
import Canon.Lemmas.Braid.ShuffleWord

/-!
# Moving a run of crossings to the last strand

Let `s 0, …, s (m - 1)` satisfy Artin's braid relations, and let `c = s (p + 1) * ⋯ * s (p + k)`
be the run that carries the strand `p + 1` across the `k` strands on its right. Conjugation by
`c` turns the run `s 0 * ⋯ * s p` over the first `p + 2` strands into a braid in which only
one crossing, `s (p + k)`, touches the last strand:

`c⁻¹ * (s 0 * ⋯ * s p) * c = (s 0 * ⋯ * s (p - 1)) * e * s (p + k) * e⁻¹`,
with `e = s p * ⋯ * s (p + k - 1)`,

and likewise for the run of the inverses. In the braid groups the factors other than `s (p + k)`
come from the braid group with one strand fewer, which is the form in which the second Markov
move applies.

## Main results

* `Garside.ArtinFamily.inv_ascRun_mul_ascRun_mul_ascRun`,
  `Garside.ArtinFamily.inv_ascRun_mul_inv_descRun_mul_ascRun`: the two identities for a family in
  a group.
* `Braid.BraidGroup.inv_ascRun_mul_ascRun_mul_ascRun_σNat`,
  `Braid.BraidGroup.inv_ascRun_mul_inv_descRun_mul_ascRun_σNat`: the same in the braid group on
  `m + 2` strands, with the braids on the first `m + 1` strands written through the inclusion.
* `Braid.BraidGroup.inclSucc_evalWord`, `Braid.BraidGroup.inclSucc_ascRun`,
  `Braid.BraidGroup.inclSucc_descRun`: the inclusion `B_n → B_{n+1}` on words and runs.
-/

namespace Garside

variable {G : Type*} [Group G] {s : ℕ → G} {m : ℕ}

namespace ArtinFamily

/-- The run over the first `p` strands commutes with a run that starts two strands later. -/
theorem commute_ascRun_ascRun (h : ArtinFamily s m) {p k : ℕ} (hk : p + k + 1 ≤ m) :
    Commute (ascRun s 0 p) (ascRun s (p + 1) k) :=
  commute_ascRun fun j hj hjk =>
    (commute_ascRun fun i _ hi => (h.comm i j (by omega) (by omega)).symm).symm

/-- The descending run over the first `p` strands commutes with a run that starts two strands
later. -/
theorem commute_descRun_ascRun (h : ArtinFamily s m) {p k : ℕ} (hk : p + k + 1 ≤ m) :
    Commute (descRun s 0 p) (ascRun s (p + 1) k) :=
  commute_ascRun fun j hj hjk =>
    (commute_descRun fun i _ hi => (h.comm i j (by omega) (by omega)).symm).symm

/-- The run over the first `p + 2` strands, conjugated by the run that carries the strand
`p + 1` across `k` strands, is a braid in which one crossing touches the last strand:
`(s (p + 1) * ⋯ * s (p + k))⁻¹ * (s 0 * ⋯ * s p) * (s (p + 1) * ⋯ * s (p + k)) =
(s 0 * ⋯ * s (p - 1)) * (s p * ⋯ * s (p + k - 1)) * s (p + k) * (s p * ⋯ * s (p + k - 1))⁻¹`. -/
theorem inv_ascRun_mul_ascRun_mul_ascRun (h : ArtinFamily s m) {p k : ℕ} (hk : p + k + 1 ≤ m) :
    (ascRun s (p + 1) k)⁻¹ * ascRun s 0 (p + 1) * ascRun s (p + 1) k =
      ascRun s 0 p * ascRun s p k * s (p + k) * (ascRun s p k)⁻¹ := by
  have hc := (h.commute_ascRun_ascRun hk).inv_right
  have key := h.inv_ascRun_mul_mul_ascRun hk
  rw [ascRun_succ, zero_add]
  calc (ascRun s (p + 1) k)⁻¹ * (ascRun s 0 p * s p) * ascRun s (p + 1) k
      = ((ascRun s (p + 1) k)⁻¹ * ascRun s 0 p) * s p * ascRun s (p + 1) k := by group
    _ = ascRun s 0 p * ((ascRun s (p + 1) k)⁻¹ * s p * ascRun s (p + 1) k) := by
        rw [← hc.eq]; group
    _ = ascRun s 0 p * ascRun s p k * s (p + k) * (ascRun s p k)⁻¹ := by
        rw [key]; group

/-- The run of the inverses over the first `p + 2` strands, conjugated by the run that carries
the strand `p + 1` across `k` strands, is a braid in which one crossing touches the last strand:
`(s (p + 1) * ⋯ * s (p + k))⁻¹ * (s p * ⋯ * s 0)⁻¹ * (s (p + 1) * ⋯ * s (p + k)) =
(s (p - 1) * ⋯ * s 0)⁻¹ * (s p * ⋯ * s (p + k - 1)) * (s (p + k))⁻¹ *
(s p * ⋯ * s (p + k - 1))⁻¹`. -/
theorem inv_ascRun_mul_inv_descRun_mul_ascRun (h : ArtinFamily s m) {p k : ℕ}
    (hk : p + k + 1 ≤ m) :
    (ascRun s (p + 1) k)⁻¹ * (descRun s 0 (p + 1))⁻¹ * ascRun s (p + 1) k =
      (descRun s 0 p)⁻¹ * ascRun s p k * (s (p + k))⁻¹ * (ascRun s p k)⁻¹ := by
  have hc := (h.commute_descRun_ascRun hk).inv_left.inv_right
  have key := congrArg (fun x => x⁻¹) (h.inv_ascRun_mul_mul_ascRun hk)
  simp only [mul_inv_rev, inv_inv] at key
  rw [descRun_succ, zero_add, mul_inv_rev]
  calc (ascRun s (p + 1) k)⁻¹ * ((descRun s 0 p)⁻¹ * (s p)⁻¹) * ascRun s (p + 1) k
      = ((ascRun s (p + 1) k)⁻¹ * (descRun s 0 p)⁻¹) * (s p)⁻¹ * ascRun s (p + 1) k := by group
    _ = (descRun s 0 p)⁻¹ * ((ascRun s (p + 1) k)⁻¹ * ((s p)⁻¹ * ascRun s (p + 1) k)) := by
        rw [← hc.eq]; group
    _ = (descRun s 0 p)⁻¹ * ascRun s p k * (s (p + k))⁻¹ * (ascRun s p k)⁻¹ := by
        rw [key]; group

end ArtinFamily

end Garside

namespace Braid

namespace BraidGroup

open Garside

/-- The inclusion `B_n → B_{n+1}` on the value of a word in the generators of `B_n`. -/
theorem inclSucc_evalWord {n : ℕ} {u : List (ℕ × Bool)} (hu : ∀ x ∈ u, x.1 + 1 < n) :
    inclSucc n (evalWord (σNat n) u) = evalWord (σNat (n + 1)) u := by
  induction u with
  | nil => exact map_one _
  | cons x u ih =>
    have hx := hu x List.mem_cons_self
    rw [evalWord_cons, map_mul, ih fun y hy => hu y (List.mem_cons_of_mem _ hy), evalWord_cons]
    congr 1
    obtain ⟨i, e⟩ := x
    cases e
    · rw [evalLetter_false, map_inv, inclSucc_σNat (by omega), evalLetter_false]
    · rw [evalLetter_true, inclSucc_σNat (by omega), evalLetter_true]

/-- The inclusion `B_n → B_{n+1}` on a run of generators of `B_n`. -/
theorem inclSucc_ascRun {n a j : ℕ} (h : a + j + 1 ≤ n) :
    inclSucc n (ascRun (σNat n) a j) = ascRun (σNat (n + 1)) a j := by
  rw [map_ascRun]
  exact ascRun_congr fun i _ hi => inclSucc_σNat (by omega)

/-- The inclusion `B_n → B_{n+1}` on a descending run of generators of `B_n`. -/
theorem inclSucc_descRun {n a j : ℕ} (h : a + j + 1 ≤ n) :
    inclSucc n (descRun (σNat n) a j) = descRun (σNat (n + 1)) a j := by
  rw [map_descRun]
  exact descRun_congr fun i _ hi => inclSucc_σNat (by omega)

/-- On `m + 2` strands, the run `σ_0 ⋯ σ_{l'}` conjugated by the run `c = σ_{l'+1} ⋯ σ_m` that
carries the strand `l' + 1` to the last place: `c⁻¹ * (σ_0 ⋯ σ_{l'}) * c = ι(x * e) * σ_m * ι(e)⁻¹`
with `x = σ_0 ⋯ σ_{l'-1}` and `e = σ_{l'} ⋯ σ_{m-1}` braids on the first `m + 1` strands. -/
theorem inv_ascRun_mul_ascRun_mul_ascRun_σNat {m l' : ℕ} (hl : l' ≤ m) {i : Fin (m + 2 - 1)}
    (hi : i.val = m) :
    (ascRun (σNat (m + 2)) (l' + 1) (m - l'))⁻¹ * ascRun (σNat (m + 2)) 0 (l' + 1) *
        ascRun (σNat (m + 2)) (l' + 1) (m - l') =
      inclSucc (m + 1) (ascRun (σNat (m + 1)) 0 l' * ascRun (σNat (m + 1)) l' (m - l')) * σ i *
        (inclSucc (m + 1) (ascRun (σNat (m + 1)) l' (m - l')))⁻¹ := by
  rw [map_mul, inclSucc_ascRun (by omega), inclSucc_ascRun (by omega),
    (artinFamily_σNat (m + 2)).inv_ascRun_mul_ascRun_mul_ascRun (p := l') (k := m - l')
      (by omega), show l' + (m - l') = i.val by omega, σNat_val]

/-- On `m + 2` strands, the run `σ_0⁻¹ ⋯ σ_{l'}⁻¹` of inverses conjugated by the run
`c = σ_{l'+1} ⋯ σ_m` that carries the strand `l' + 1` to the last place:
`c⁻¹ * (σ_{l'} ⋯ σ_0)⁻¹ * c = ι(y * e) * σ_m⁻¹ * ι(e)⁻¹` with `y = (σ_{l'-1} ⋯ σ_0)⁻¹` and
`e = σ_{l'} ⋯ σ_{m-1}` braids on the first `m + 1` strands. -/
theorem inv_ascRun_mul_inv_descRun_mul_ascRun_σNat {m l' : ℕ} (hl : l' ≤ m)
    {i : Fin (m + 2 - 1)} (hi : i.val = m) :
    (ascRun (σNat (m + 2)) (l' + 1) (m - l'))⁻¹ * (descRun (σNat (m + 2)) 0 (l' + 1))⁻¹ *
        ascRun (σNat (m + 2)) (l' + 1) (m - l') =
      inclSucc (m + 1) ((descRun (σNat (m + 1)) 0 l')⁻¹ * ascRun (σNat (m + 1)) l' (m - l')) *
        (σ i)⁻¹ * (inclSucc (m + 1) (ascRun (σNat (m + 1)) l' (m - l')))⁻¹ := by
  rw [map_mul, map_inv, inclSucc_descRun (by omega), inclSucc_ascRun (by omega),
    (artinFamily_σNat (m + 2)).inv_ascRun_mul_inv_descRun_mul_ascRun (p := l') (k := m - l')
      (by omega), show l' + (m - l') = i.val by omega, σNat_val]

end BraidGroup

end Braid
