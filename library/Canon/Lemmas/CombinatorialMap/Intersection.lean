import Canon.Lemmas.CombinatorialMap.Cycles

/-!
# Two closed curves on a planar map cross each other as often from the left as from the right

A finite combinatorial map is a finite type `D` of darts with a permutation `σ` (the rotation of
the darts around each vertex, counterclockwise) and a fixed-point-free involution `α` (the two
darts of each edge).  We consider maps in which a strand arriving at a vertex along the dart `d`
leaves it along `σ (σ d)`, as in a link diagram, and an orientation of all strands: a function
`out` on darts telling whether the strand leaves the vertex along this dart.

Let `A` and `B` be two sets of darts, each a union of strands.  Walking along `B`, every time we
leave a vertex along a dart `d` the dart `σ d` is the end, on our left, of the strand crossing us
there.  The main result `CombinatorialMapB.card_cross_leftward_eq_rightward` says that on a map of
genus zero the strands of `A` cross `B` as often towards the left as towards the right: the
intersection number of two closed curves on the sphere vanishes.
-/

namespace CombinatorialMapB

variable {D : Type*}

/-- The signed indicator of a union of oriented strands: `1` on the darts along which a strand of
`A` leaves a vertex, `-1` on those along which it arrives, and `0` away from `A`. -/
def strandChain (out : D → Bool) (A : D → Prop) [DecidablePred A] (d : D) : ℚ :=
  if A d then (if out d = true then 1 else -1) else 0

/-- The signed indicator of a union of strands changes sign under the edge involution. -/
theorem strandChain_edge {α : Equiv.Perm D} {out : D → Bool} (hout : ∀ d, out (α d) = !out d)
    {A : D → Prop} [DecidablePred A] (hA : ∀ d, A (α d) ↔ A d) (d : D) :
    strandChain out A (α d) = -strandChain out A d := by
  unfold strandChain
  by_cases h : A d
  · rw [if_pos h, if_pos ((hA d).2 h), hout d]
    cases out d <;> simp
  · rw [if_neg h, if_neg (fun h' => h ((hA d).1 h')), neg_zero]

/-- The signed indicator of a union of strands changes sign on passing through a vertex. -/
theorem strandChain_through {σ : Equiv.Perm D} {out : D → Bool}
    (hout : ∀ d, out (σ (σ d)) = !out d) {A : D → Prop} [DecidablePred A]
    (hA : ∀ d, A (σ (σ d)) ↔ A d) (d : D) :
    strandChain out A (σ (σ d)) = -strandChain out A d := by
  unfold strandChain
  by_cases h : A d
  · rw [if_pos h, if_pos ((hA d).2 h), hout d]
    cases out d <;> simp
  · rw [if_neg h, if_neg (fun h' => h ((hA d).1 h')), neg_zero]

variable [Fintype D]

/-- The signed indicator of a union of strands sums to zero against every function on vertices:
it is a one-cycle. -/
theorem sum_mul_strandChain {σ : Equiv.Perm D} {out : D → Bool}
    (hout : ∀ d, out (σ (σ d)) = !out d) {A : D → Prop} [DecidablePred A]
    (hA : ∀ d, A (σ (σ d)) ↔ A d) {u : D → ℚ} (hu : ∀ d, u (σ d) = u d) :
    ∑ d, u d * strandChain out A d = 0 := by
  have h := Equiv.sum_comp (σ * σ) (fun d => u d * strandChain out A d)
  have h' : ∀ d, u ((σ * σ) d) * strandChain out A ((σ * σ) d) =
      -(u d * strandChain out A d) := by
    intro d
    rw [Equiv.Perm.mul_apply, strandChain_through hout hA, hu, hu]
    ring
  simp only [h', Finset.sum_neg_distrib] at h
  linarith

/-- **The intersection number of two closed curves on a planar map vanishes.** Let `σ` and `α` be
permutations of a finite type of darts, `α` a fixed-point-free involution, with
`V + F = E + 2 c` (Euler characteristic two on every connected component).  Let `out` be an
orientation of the strands (it changes along every edge and on passing through a vertex from `d`
to `σ (σ d)`), and let `A`, `B` be sets of darts that are unions of strands.  Then the number of
darts `d` of `B` pointing out of their vertex such that `σ d` is a dart of `A` pointing out equals
the number of those such that `σ d` is a dart of `A` pointing in. -/
theorem card_cross_leftward_eq_rightward [DecidableEq D] (σ α : Equiv.Perm D)
    (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    (euler : numOrbits ({σ} : Set (Equiv.Perm D)) + numOrbits ({σ * α} : Set (Equiv.Perm D)) =
      numOrbits ({α} : Set (Equiv.Perm D)) + 2 * numOrbits ({σ, α} : Set (Equiv.Perm D)))
    (out : D → Bool) (hout_edge : ∀ d, out (α d) = !out d)
    (hout_through : ∀ d, out (σ (σ d)) = !out d)
    (A B : D → Prop) [DecidablePred A] [DecidablePred B]
    (hA_edge : ∀ d, A (α d) ↔ A d) (hA_through : ∀ d, A (σ (σ d)) ↔ A d)
    (hB_edge : ∀ d, B (α d) ↔ B d) (hB_through : ∀ d, B (σ (σ d)) ↔ B d) :
    (Finset.univ.filter fun d => B d ∧ out d = true ∧ A (σ d) ∧ out (σ d) = true).card =
      (Finset.univ.filter fun d => B d ∧ out d = true ∧ A (σ d) ∧ out (σ d) = false).card := by
  obtain ⟨g, hg, hzg⟩ := exists_face_potential (K := ℚ) σ α hα hα' euler (strandChain out A)
    (strandChain_edge hout_edge hA_edge)
    (fun u hu => sum_mul_strandChain hout_through hA_through hu)
  -- the potential takes the same value at `σ d` and at `α d`
  have hgσ : ∀ d, g (σ d) = g (α d) := by
    intro d
    have := hg (α d)
    rwa [hα] at this
  -- the chain at the left neighbour of `d`, in terms of the potential
  have hz : ∀ d, strandChain out A (σ d) = g (α d) - g ((σ * σ) d) := by
    intro d
    rw [hzg (σ d), ← hgσ (σ d), hgσ d, Equiv.Perm.mul_apply]
  -- both parts of the telescoping sum are the sum of the potential over the in-darts of `B`
  have hsum1 : ∑ d ∈ Finset.univ.filter (fun d => B d ∧ out d = true), g (α d) =
      ∑ e ∈ Finset.univ.filter (fun e => B e ∧ out e = false), g e := by
    refine Finset.sum_equiv α ?_ (fun _ _ => rfl)
    intro d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hB_edge d, hout_edge d]
    cases out d <;> simp
  have hsum2 : ∑ d ∈ Finset.univ.filter (fun d => B d ∧ out d = true), g ((σ * σ) d) =
      ∑ e ∈ Finset.univ.filter (fun e => B e ∧ out e = false), g e := by
    refine Finset.sum_equiv (σ * σ) ?_ (fun _ _ => rfl)
    intro d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
      hB_through d, hout_through d]
    cases out d <;> simp
  have hzero : ∑ d ∈ Finset.univ.filter (fun d => B d ∧ out d = true),
      strandChain out A (σ d) = 0 := by
    simp only [hz, Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
  -- rewrite the vanishing sum as a difference of two cardinalities
  have hsplit : ∀ d, strandChain out A (σ d) =
      (if A (σ d) ∧ out (σ d) = true then (1 : ℚ) else 0) -
        (if A (σ d) ∧ out (σ d) = false then (1 : ℚ) else 0) := by
    intro d
    unfold strandChain
    by_cases h : A (σ d) <;> cases out (σ d) <;> simp [h]
  simp only [hsplit, Finset.sum_sub_distrib] at hzero
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
    sub_eq_zero] at hzero
  have hcast := Nat.cast_injective (R := ℚ) hzero
  have e1 : (Finset.univ.filter fun d => B d ∧ out d = true ∧ A (σ d) ∧ out (σ d) = true) =
      Finset.univ.filter fun d => (B d ∧ out d = true) ∧ A (σ d) ∧ out (σ d) = true := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have e2 : (Finset.univ.filter fun d => B d ∧ out d = true ∧ A (σ d) ∧ out (σ d) = false) =
      Finset.univ.filter fun d => (B d ∧ out d = true) ∧ A (σ d) ∧ out (σ d) = false := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  rw [e1, e2]
  exact hcast

end CombinatorialMapB
