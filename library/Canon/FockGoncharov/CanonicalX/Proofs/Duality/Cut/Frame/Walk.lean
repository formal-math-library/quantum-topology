import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Branch
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading.Degree
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# Walks around the faces

A walk of left turns that closes up runs around one hole some number of times. The vector of its
edges has shear zero, and its weight at an exponent is that number times the degree at the hole.
The face beside a branch runs around the branch once, so the vector of the outer face of a tree
is such a walk.

## Main definitions

* `walkVec`: the edges of a walk of left turns, with multiplicity.

## Main results

* `shear_walkVec`, `exists_pairing_walkVec`: closed walks.
* `Branch.Hangs.exists_walk`: the face beside a branch.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- The edges of the first `n` ends of the walk of left turns from `s`. -/
def walkVec (Γ : TrivalentRibbonGraph E) (s : E × Bool) (n : ℕ) : E → ℤ :=
  ∑ i ∈ Finset.range n, Pi.single (Γ.left^[i] s).1 1

/-- A walk without steps has the class zero. -/
theorem walkVec_zero (s : E × Bool) : walkVec Γ s 0 = 0 := rfl

/-- The class of a walk, one step taken off at its start. -/
theorem walkVec_succ (s : E × Bool) (n : ℕ) :
    walkVec Γ s (n + 1) = Pi.single s.1 1 + walkVec Γ (Γ.left s) n := by
  rw [walkVec, Finset.sum_range_succ', add_comm]
  rfl

/-- Two walks one after the other. -/
theorem walkVec_add (s : E × Bool) (a b : ℕ) :
    walkVec Γ s (a + b) = walkVec Γ s a + walkVec Γ (Γ.left^[a] s) b := by
  induction a generalizing s with
  | zero => simp [walkVec_zero]
  | succ a ih =>
    rw [Nat.succ_add, walkVec_succ, walkVec_succ, ih, add_assoc]
    rfl

/-- **The face beside a branch** runs from the oriented edge to the opposite one and meets the
edges of the branch as often as its class says. -/
theorem Branch.Hangs.exists_walk {d : E × Bool} {t : Branch E} (ht : t.Hangs Γ d) :
    ∃ n : ℕ, Γ.left^[n] (Γ.left d) = otherEnd d ∧ walkVec Γ (Γ.left d) n = t.vec := by
  have turn : ∀ {z y : E × Bool}, Γ.rot y = otherEnd z → Γ.left z = y := fun h =>
    (left_eq_iff Γ _ _).2 h
  induction t generalizing d with
  | loop l =>
    obtain ⟨e1, e2, e3⟩ := ht
    refine ⟨1, ?_, ?_⟩
    · show Γ.left (Γ.left d) = otherEnd d
      rw [turn e3, turn (e1.trans (otherEnd_otherEnd_eq l).symm)]
    · rw [walkVec_succ, walkVec_zero, add_zero, turn e3]
      rfl
  | band a b h =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := ht
    have h2 : Γ.left b = otherEnd a := turn e4
    refine ⟨2, ?_, ?_⟩
    · show Γ.left (Γ.left (Γ.left d)) = otherEnd d
      rw [turn e3, h2, turn (e1.trans (otherEnd_otherEnd_eq a).symm)]
    · rw [walkVec_succ, walkVec_succ, walkVec_zero, add_zero, turn e3, h2]
      exact add_comm _ _
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨⟨r₁, r₂, r₃⟩, g₁, g₂⟩ := ht
    obtain ⟨n₁, c₁, v₁⟩ := ih₁ g₁
    obtain ⟨n₂, c₂, v₂⟩ := ih₂ g₂
    have h₂ : Γ.left (otherEnd p₂) = p₁ := turn (r₂.trans (otherEnd_otherEnd_eq p₂).symm)
    have h₁ : Γ.left (otherEnd p₁) = otherEnd d := turn (r₁.trans (otherEnd_otherEnd_eq p₁).symm)
    have w₂ : Γ.left^[n₂ + 2] p₂ = p₁ := by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', c₂, h₂]
    have w₁ : Γ.left^[n₁ + 2] p₁ = otherEnd d := by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', c₁, h₁]
    have around : ∀ (p : E × Bool) (n : ℕ) (u : Branch E),
        Γ.left^[n] (Γ.left p) = otherEnd p → walkVec Γ (Γ.left p) n = u.vec →
        walkVec Γ p (n + 2) = u.vec + 2 • Pi.single p.1 1 := fun p n u c v => by
      rw [walkVec_succ, walkVec_add _ n 1, v, c, walkVec_succ, walkVec_zero]
      show _ = _ + 2 • (Pi.single p.1 1 : E → ℤ)
      rw [two_nsmul, show (otherEnd p).1 = p.1 from rfl]
      abel
    refine ⟨(n₂ + 2) + (n₁ + 2), ?_, ?_⟩
    · rw [turn r₃, add_comm, Function.iterate_add_apply, w₂, w₁]
    · rw [turn r₃, walkVec_add, w₂, around p₂ n₂ t₂ c₂ v₂, around p₁ n₁ t₁ c₁ v₁, Branch.vec,
        smul_add]
      abel

variable [Fintype E]

/-- How often a walk of left turns passes an end. -/
private def passes (Γ : TrivalentRibbonGraph E) (s : E × Bool) (n : ℕ) (z : E × Bool) : ℤ :=
  ∑ i ∈ Finset.range n, if Γ.left^[i] s = z then 1 else 0

open Classical in
/-- A closed walk of left turns passes the ends at its hole equally often and no other end. -/
private theorem passes_eq {s : E × Bool} {n : ℕ} (hs : Γ.left^[n] s = s) (z : E × Bool) :
    passes Γ s n z = if Γ.hole z = Γ.hole s then passes Γ s n s else 0 := by
  have step : ∀ y, passes Γ s n (Γ.left y) = passes Γ s n y := fun y => by
    set g : ℕ → ℤ := fun i => if Γ.left^[i] s = Γ.left y then 1 else 0
    have h := (Finset.sum_range_succ' g n).symm.trans (Finset.sum_range_succ g n)
    have h0 : g n = g 0 := by
      show ite _ _ _ = ite _ _ _
      rw [hs]
      rfl
    have h1 : ∀ i, g (i + 1) = if Γ.left^[i] s = y then 1 else 0 := fun i => by
      simp only [g, Function.iterate_succ_apply', Γ.left.injective.eq_iff]
    rw [h0, add_left_inj] at h
    simp only [h1] at h
    exact h.symm
  split_ifs with hz
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, (Γ.left ^ i) s = z := by
      obtain ⟨i, -, hi⟩ := (Quotient.exact hz.symm : Γ.left.SameCycle s z).exists_pow_eq'
      exact ⟨i, hi⟩
    rw [← hi]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, step, ih]
  · refine Finset.sum_eq_zero fun i hi => if_neg fun e => hz ?_
    rw [← e]
    clear hi e
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hole_left_eq, ih]

variable {s : E × Bool} {n : ℕ} (hs : Γ.left^[n] s = s)

omit [Fintype E] in
/-- The class of a walk counts its passages at the two ends of each edge. -/
private theorem walkVec_apply (s : E × Bool) (n : ℕ) (e : E) :
    walkVec Γ s n e = passes Γ s n (e, false) + passes Γ s n (e, true) := by
  simp only [walkVec, passes, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize Γ.left^[i] s = y
  obtain ⟨k, b⟩ := y
  by_cases hk : k = e <;> cases b <;> simp [hk, Ne.symm]

include hs in
/-- A closed walk has shear zero. -/
theorem shear_walkVec : shear Γ (walkVec Γ s n) = 0 := by
  classical
  set t : Γ.Hole → ℤ := fun p => if p = Γ.hole s then passes Γ s n s else 0 with ht
  have hw : walkVec Γ s n = fun e => t (Γ.hole (e, false)) + t (Γ.hole (e, true)) :=
    funext fun e => by rw [walkVec_apply, passes_eq hs, passes_eq hs (e, true)]
  rw [hw, shear_holeLoops]

include hs in
/-- The weight of a closed walk is a non-negative multiple of the degree at its hole. -/
theorem exists_pairing_walkVec :
    ∃ k : ℤ, 0 ≤ k ∧ (∀ m : E → ℤ, pairing (walkVec Γ s n) m =
      k * monomialDegree Γ m (Γ.hole s)) ∧
      ((∀ i < n, i ≠ 0 → Γ.left^[i] s ≠ s) → 0 < n → k = 1) := by
  classical
  refine ⟨passes Γ s n s, Finset.sum_nonneg fun i _ => by split_ifs <;> simp, fun m => ?_,
    fun h hn => ?_⟩
  · simp only [pairing, monomialDegree, Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [walkVec_apply, passes_eq hs, passes_eq hs (e, true)]
    split_ifs <;> ring
  · rw [passes, Finset.sum_eq_single 0]
    · simp
    · exact fun i hi hi0 => if_neg (h i (Finset.mem_range.1 hi) hi0)
    · simp [hn.ne']

end ConjectureProofs.FGDuality.Cut
