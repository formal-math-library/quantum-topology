/-
The factorization of a one-manifold with boundary.
-/
import Canon.KhovanovRozansky.ClosedGraph
import Canon.KhovanovRozansky.ExtCategory
import Canon.Topology.Knot.KhovanovRozansky.Cobordism

/-!
# The factorization `C(N)` of a one-manifold with boundary

Let `I` be a finite set with a balanced orientation map `s`.  Khovanov and Rozansky attach to an
oriented one-manifold `N` with boundary `I`, whose orientation induces `s`, a graded factorization
`C(N)` of the potential `w(I, s) = ∑ s(i) xᵢⁿ⁺¹`: the tensor product of the factorization `L^i_j`
of an arc for every arc of `N` from `j` to `i` and of the factorization `A⟨1⟩` of a circle for
every circle of `N`.

## Main definitions

* `KhovanovRozansky.OneManifold.componentFactors`: the factors of the components of `N`, the
  arcs being listed along a list of their starting points.
* `KhovanovRozansky.OneManifold.factorizationB`: the factorization `C(N)`.
-/

open MatrixFactorization

namespace KhovanovRozansky

namespace OneManifold

variable {I : Type} [Fintype I] {s : I → ℤˣ} {hs : IsBalanced s}

/-- The factors of the components of a one-manifold `N`, over the polynomial ring in the
variables at all the boundary points: for every point `t` of a list `l` of boundary points of
sign `-1`, the factorization `L^i_t` of the arc of `N` that starts at `t` and ends at `i`, and
then the factorization `A⟨1⟩` of a circle, once for every circle of `N`. -/
noncomputable def componentFactors (N : OneManifold I s hs) (n : ℕ) (l : List {i // s i = -1}) :
    List (Σ w : MvPolynomial I ℚ, GradedFactorization I n w) :=
  l.map (fun t => ⟨_, arcFactorizationB n (N.arcs t).1 t.1⟩) ++
    List.replicate N.circles ⟨0, loopFactor I n⟩

/-- The potentials of the factors of the components of a one-manifold, the arcs being listed
along a list in which every boundary point of sign `-1` occurs once, add up to the potential
`w(I, s)`. -/
theorem sum_componentFactors (N : OneManifold I s hs) (n : ℕ) {l : List {i // s i = -1}}
    (hl : l.Nodup) (hl' : ∀ t, t ∈ l) :
    ((N.componentFactors n l).map Sigma.fst).sum = signedPotential n s := by
  classical
  have key : ∀ i, ((s i : ℤ) : MvPolynomial I ℚ) * MvPolynomial.X i ^ (n + 1) =
      (if s i = 1 then MvPolynomial.X i ^ (n + 1) else 0)
        - (if s i = -1 then MvPolynomial.X i ^ (n + 1) else 0) := by
    intro i
    rcases Int.units_eq_one_or (s i) with h | h <;>
      simp only [h, Units.val_one, Units.val_neg, Int.reduceNeg, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul, ↓reduceIte, units_ne_neg_self, neg_units_ne_self, sub_zero, zero_sub]
  have hl'' : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun t =>
    List.mem_toFinset.2 (hl' t)
  have hsum : (l.map fun t : {i // s i = -1} =>
        (MvPolynomial.X (N.arcs t).1 : MvPolynomial I ℚ) ^ (n + 1)
          - MvPolynomial.X t.1 ^ (n + 1)).sum
      = ∑ t : {i // s i = -1},
          ((MvPolynomial.X (N.arcs t).1 : MvPolynomial I ℚ) ^ (n + 1)
            - MvPolynomial.X t.1 ^ (n + 1)) := by
    rw [← List.sum_toFinset _ hl, hl'']
  rw [componentFactors, List.map_append, List.sum_append, List.map_map, List.map_replicate,
    List.sum_replicate, smul_zero, add_zero]
  refine Eq.trans (by exact hsum) ?_
  have hw : signedPotential n s
      = ∑ h : {i // s i = 1}, (MvPolynomial.X h.1 : MvPolynomial I ℚ) ^ (n + 1)
        - ∑ t : {i // s i = -1}, (MvPolynomial.X t.1 : MvPolynomial I ℚ) ^ (n + 1) := by
    rw [signedPotential, Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_subtype _ (p := fun i => s i = 1) (by simp only [Finset.mem_filter,
        Finset.mem_univ, true_and, implies_true]),
      Finset.sum_subtype _ (p := fun i => s i = -1) (by simp only [Finset.mem_filter,
        Finset.mem_univ, true_and, implies_true])]
  rw [hw, Finset.sum_sub_distrib,
    N.arcs.sum_comp fun h => (MvPolynomial.X h.1 : MvPolynomial I ℚ) ^ (n + 1)]

/-- The factorization `C(N)` of an oriented one-manifold `N` with boundary the finite set `I`,
whose orientation induces the orientation map `s` on `I`: the tensor product of one factor for
every component of `N`, the factorization `L^i_j` of an arc for every arc of `N` from the boundary
point `j` to the boundary point `i`, and the factorization `A⟨1⟩` of a circle for every circle
of `N`.  It is a graded factorization, over the polynomial ring in the variables `xᵢ` at the
points `i` of `I`, of the potential `w(I, s) = ∑ s(i) xᵢⁿ⁺¹`.

See more: khovanov-rozansky-matrix-factorizations-i p.95
See more: khovanov-rozansky-matrix-factorizations-i p.95
Convention: `n` is any natural number (the source takes `n ≥ 1`); the factors are taken over the polynomial ring in the variables at all points of `I` and tensored over it (the source tensors over `ℚ`); the arcs come in a chosen order, then the circles; any other order gives an isomorphic factorization. -/
noncomputable def factorizationB (N : OneManifold I s hs) (n : ℕ) :
    GradedFactorization I n (signedPotential n s) :=
  (tensorList n (N.componentFactors n Finset.univ.toList)).ofEq
    (N.sum_componentFactors n (Finset.nodup_toList _) fun t =>
      Finset.mem_toList.2 (Finset.mem_univ t))

/-- The factorization `C(N)` is the tensor product of the factors of the components of `N`
along the list of the starting points of the arcs that was chosen for it. -/
theorem factorizationB_eq_of_toList_eq (N : OneManifold I s hs) (n : ℕ)
    {l : List {i // s i = -1}} (h : Finset.univ.toList = l) :
    N.factorizationB n = (tensorList n (N.componentFactors n l)).ofEq
      (N.sum_componentFactors n (h ▸ Finset.nodup_toList _) fun t =>
        h ▸ Finset.mem_toList.2 (Finset.mem_univ t)) := by
  subst h
  rfl

end OneManifold

end KhovanovRozansky
