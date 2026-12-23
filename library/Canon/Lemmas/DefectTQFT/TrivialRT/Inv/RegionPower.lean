import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Net

/-!
# The power of the insertion of a region

The insertion of a region `X` enters to the power `2 χ(X) - χ(∂X)` with `∂X` the part of `X` in the
ends.  The simplices of the region are those of `X` without its frontier, which consists of simplices
of surfaces, lines and points.  Without the frontier the sum of `(-1) ^ dim` is minus the Euler
characteristic for three-manifolds and the Euler characteristic for surfaces.  So the simplices of
surfaces enter with the sign `(-1) ^ dim` and those of regions with the sign `(-1) ^ (dim + 1)`.

## Main results

* `DefectTQFT.prod_regionAt_eq_zpow`: the power in which the insertion of a region enters.
* `DefectTQFT.regionAt_tetrahedron`: a region with one tetrahedron, an open ball.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0} {E : NetEnds k}
  {φ : kˣ}

/-- Let `R` be the simplices of a region and `B` those of its frontier.  Together they form a compact
three-manifold, and its boundary, the frontier with the part of `R` in the ends, has twice its Euler
characteristic.  Then the factors of the simplices in `R` multiply to the insertion to the power
`2 χ - χ'`, where `χ` is the Euler characteristic of the manifold and `χ'` that of its part in the
ends. -/
theorem prod_regionAt_eq_zpow {R B : Finset (Finset ℕ)}
    (hR : ∀ s ∈ R, K.label s = some (regionLabel φ)) (hd : Disjoint R B)
    (hB : ∑ s ∈ R with s ∈ E.faces, (-1 : ℤ) ^ (s.card + 1) + ∑ s ∈ B, (-1 : ℤ) ^ (s.card + 1) =
      2 * ∑ s ∈ R ∪ B, (-1 : ℤ) ^ (s.card + 1)) :
    ∏ s ∈ R, regionAt K E s =
      ((φ ^ (2 * ∑ s ∈ R ∪ B, (-1 : ℤ) ^ (s.card + 1) -
        ∑ s ∈ R with s ∈ E.faces, (-1 : ℤ) ^ (s.card + 1)) : kˣ) : k) := by
  have hprod : ∀ s ∈ R, regionAt K E s =
      ((zpowersHom kˣ φ (.ofAdd ((-1) ^ s.card * E.weight s)) : kˣ) : k) := fun s hs => by
    rw [regionAt, hR s hs]
    rfl
  have hsum : ∑ s ∈ R, (-1 : ℤ) ^ s.card * E.weight s =
      ∑ s ∈ R with s ∈ E.faces, (-1 : ℤ) ^ (s.card + 1) -
        2 * ∑ s ∈ R, (-1 : ℤ) ^ (s.card + 1) := by
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [NetEnds.weight]
    split_ifs <;> ring
  rw [prod_congr rfl hprod, ← Units.coe_prod, ← map_prod, ← ofAdd_sum, hsum]
  rw [sum_union hd] at hB ⊢
  rw [show 2 * (∑ s ∈ R, (-1 : ℤ) ^ (s.card + 1) + ∑ s ∈ B, (-1 : ℤ) ^ (s.card + 1)) -
    ∑ s ∈ R with s ∈ E.faces, (-1 : ℤ) ^ (s.card + 1) =
      ∑ s ∈ R with s ∈ E.faces, (-1 : ℤ) ^ (s.card + 1) -
        2 * ∑ s ∈ R, (-1 : ℤ) ^ (s.card + 1) by linarith]
  rfl

/-- A region with one tetrahedron and no other simplex is an open ball.  Its insertion enters to the
power two, twice the Euler characteristic of the ball. -/
theorem regionAt_tetrahedron {t : Finset ℕ} (ht : K.label t = some (regionLabel φ))
    (h4 : t.card = 4) (hE : t ∉ E.faces) :
    regionAt K E t = ((φ ^ (2 * ∑ s ∈ t.powerset.erase ∅, (-1 : ℤ) ^ (s.card + 1)) : kˣ) : k) ∧
      ∑ s ∈ t.powerset.erase ∅, (-1 : ℤ) ^ (s.card + 1) = 1 := by
  have hne : t ≠ ∅ := by
    rintro rfl
    simp at h4
  have hmem : t ∈ t.powerset.erase ∅ := by simp [hne]
  have hsum : ∑ s ∈ t.powerset.erase ∅, (-1 : ℤ) ^ (s.card + 1) = 1 := by
    have h := sum_erase_add (s := t.powerset) (f := fun s : Finset ℕ => (-1 : ℤ) ^ (s.card + 1))
      (empty_mem_powerset t)
    have h0 := sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.2 hne)
    simp only [pow_succ, ← sum_mul, h0, card_empty, pow_zero] at h ⊢
    linarith
  have hends : ({t} : Finset (Finset ℕ)).filter (· ∈ E.faces) = ∅ := by simp [hE]
  have h := prod_regionAt_eq_zpow (K := K) (E := E) (φ := φ) (R := {t})
    (B := (t.powerset.erase ∅).erase t) (by simpa using ht) (by simp) (by
      have h2 := sum_erase_add (s := t.powerset.erase ∅)
        (f := fun s : Finset ℕ => (-1 : ℤ) ^ (s.card + 1)) hmem
      rw [hends, ← insert_eq, insert_erase hmem, hsum, sum_empty]
      rw [hsum, h4] at h2
      norm_num at h2
      linarith)
  rw [prod_singleton, hends, ← insert_eq, insert_erase hmem, sum_empty, sub_zero] at h
  exact ⟨h, hsum⟩

end DefectTQFT
