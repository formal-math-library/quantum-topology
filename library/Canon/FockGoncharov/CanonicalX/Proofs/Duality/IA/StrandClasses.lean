import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.Strands

/-!
# Parallel strands of an `A`-point

Strands with the same route stay parallel, and a product over a class of parallel strands is a
power of the product over one of them.

## Main results

* `prod_filter_routeClass`: the product over a class.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section ClassProduct


variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}
  (l : ATropicalPoint Γ)

/-- The product of the values of a function over the strands of the curve through the strand
`s`, once around the curve in the direction of `s`. -/
def orbitProd {M : Type*} [CommMonoid M] (φ : (E × Bool) × ℕ → M) (s : (E × Bool) × ℕ) : M :=
  ((List.range (l.route s).length).map fun i => φ (l.next^[i] s)).prod

omit [Fintype E] [DecidableEq E] in
/-- Two closed paths have the same class exactly when one is the other, or the other run
backwards, read from another oriented edge. -/
theorem routeClass_eq_iff (r r' : List (E × Bool)) :
    routeClass r = routeClass r' ↔ r ~r r' ∨ r ~r r'.reverse.map otherEnd := by
  unfold routeClass
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact Or.inl (Cycle.coe_eq_coe.1 h)
    · rw [Cycle.reverse_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h
      exact Or.inr h
  · rintro (h | h)
    · have e : (r : Cycle (E × Bool)) = r' := Cycle.coe_eq_coe.2 h
      exact Or.inl ⟨e, by rw [e]⟩
    · have e : (r : Cycle (E × Bool)) = (r'.reverse.map otherEnd : List (E × Bool)) :=
        Cycle.coe_eq_coe.2 h
      refine Or.inr ⟨by rw [Cycle.reverse_coe, Cycle.map_coe]; exact e, ?_⟩
      rw [e, Cycle.reverse_coe, Cycle.map_coe]
      congr 1
      simp [List.map_reverse, Function.comp_def, otherEnd_otherEnd_eq]

/-- Strands with the same closed path run along the same oriented edge. -/
theorem fst_eq_of_route_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands) (hv : v ∈ l.strands)
    (h : l.route u = l.route v) : u.1 = v.1 := by
  obtain ⟨r, hr⟩ := route_eq_cons l hu
  obtain ⟨r', hr'⟩ := route_eq_cons l hv
  rw [hr, hr'] at h
  exact (List.cons.inj h).1

/-- Strands with the same closed path run along the same oriented edges at every step of their
curves. -/
theorem fst_iterate_eq_of_route_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands)
    (hv : v ∈ l.strands) (h : l.route u = l.route v) (i : ℕ) :
    (l.next^[i] u).1 = (l.next^[i] v).1 :=
  fst_eq_of_route_eq l (iterate_mem_strands l i hu) (iterate_mem_strands l i hv)
    (by rw [route_iterate l i hu, route_iterate l i hv, h])

/-- Two strands along one oriented edge that take the same turn keep their distance: the
positions of the strands that follow them differ by as much as their own positions. -/
theorem snd_next_sub_snd_next {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands) (hv : v ∈ l.strands)
    (h0 : u.1 = v.1) (h1 : (l.next u).1 = (l.next v).1) :
    ((l.next u).2 : ℤ) - (l.next v).2 = (u.2 : ℤ) - v.2 := by
  obtain ⟨d, a⟩ := u
  obtain ⟨d', b⟩ := v
  obtain rfl : d = d' := h0
  have ha : a < l.width d := (mem_strands l _).1 hu
  have hb : b < l.width d := (mem_strands l _).1 hv
  have hw : l.width d = l.bundle d + l.bundle (otherEnd (Γ.right d)) := rfl
  have h2 := width_right l d
  by_cases hA : a < l.bundle d <;> by_cases hB : b < l.bundle d
  · have e1 : l.next (d, a) = (Γ.left d, a) := if_pos hA
    have e2 : l.next (d, b) = (Γ.left d, b) := if_pos hB
    rw [e1, e2]
  · have e1 : l.next (d, a) = (Γ.left d, a) := if_pos hA
    have e2 : l.next (d, b) = (Γ.right d, l.width (Γ.right d) + b - l.width d) := if_neg hB
    rw [e1, e2] at h1
    exact absurd h1 (left_ne_right Γ d)
  · have e1 : l.next (d, a) = (Γ.right d, l.width (Γ.right d) + a - l.width d) := if_neg hA
    have e2 : l.next (d, b) = (Γ.left d, b) := if_pos hB
    rw [e1, e2] at h1
    exact absurd h1.symm (left_ne_right Γ d)
  · have e1 : l.next (d, a) = (Γ.right d, l.width (Γ.right d) + a - l.width d) := if_neg hA
    have e2 : l.next (d, b) = (Γ.right d, l.width (Γ.right d) + b - l.width d) := if_neg hB
    rw [e1, e2]
    show ((l.width (Γ.right d) + a - l.width d : ℕ) : ℤ) -
      ((l.width (Γ.right d) + b - l.width d : ℕ) : ℤ) = (a : ℤ) - b
    omega

/-- Two strands with the same closed path keep their distance all along their curves. -/
theorem snd_iterate_sub_of_route_eq {u v : (E × Bool) × ℕ} (hu : u ∈ l.strands)
    (hv : v ∈ l.strands) (h : l.route u = l.route v) (i : ℕ) :
    ((l.next^[i] u).2 : ℤ) - (l.next^[i] v).2 = (u.2 : ℤ) - v.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := fst_iterate_eq_of_route_eq l hu hv h (i + 1)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h1 ⊢
    rw [← ih]
    exact snd_next_sub_snd_next l (iterate_mem_strands l i hu) (iterate_mem_strands l i hv)
      (fst_iterate_eq_of_route_eq l hu hv h i) h1

/-- **A curve of a lamination does not run several times around one closed
path**: a strand met from the strand `s` along its curve that has the closed path of `s` is `s`
itself. -/
theorem eq_of_route_iterate_eq {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) (n : ℕ)
    (h : l.route (l.next^[n] s) = l.route s) : l.next^[n] s = s := by
  have ht := iterate_mem_strands l n hs
  have h1 : (l.next^[n] s).1 = s.1 := fst_eq_of_route_eq l ht hs h
  have key : ∀ q : ℕ, (l.next^[q * n] s).1 = s.1 ∧
      ((l.next^[q * n] s).2 : ℤ) = s.2 + q * (((l.next^[n] s).2 : ℤ) - s.2) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have e : l.next^[(q + 1) * n] s = l.next^[q * n] (l.next^[n] s) := by
        rw [Nat.succ_mul, Function.iterate_add_apply]
      rw [e]
      refine ⟨(fst_iterate_eq_of_route_eq l ht hs h (q * n)).trans ih.1, ?_⟩
      have h2 := snd_iterate_sub_of_route_eq l ht hs h (q * n)
      push_cast
      linarith [ih.2]
  have hlt : ∀ q : ℕ, ((l.next^[q * n] s).2 : ℤ) < l.width s.1 := by
    intro q
    have h3 := (mem_strands l _).1 (iterate_mem_strands l (q * n) hs)
    rw [(key q).1] at h3
    exact_mod_cast h3
  have hδ : ((l.next^[n] s).2 : ℤ) - s.2 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h3 := (key (s.2 + 1)).2
      have h4 : (0 : ℤ) ≤ ((l.next^[(s.2 + 1) * n] s).2 : ℤ) := Int.natCast_nonneg _
      have h5 : ((s.2 + 1 : ℕ) : ℤ) * (((l.next^[n] s).2 : ℤ) - s.2) ≤
          ((s.2 + 1 : ℕ) : ℤ) * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      push_cast at h3 h5
      linarith
    · have h3 := (key (l.width s.1)).2
      have h4 := hlt (l.width s.1)
      have h5 : ((l.width s.1 : ℕ) : ℤ) * 1 ≤
          ((l.width s.1 : ℕ) : ℤ) * (((l.next^[n] s).2 : ℤ) - s.2) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
      have h6 : (0 : ℤ) ≤ (s.2 : ℤ) := Int.natCast_nonneg _
      linarith
  exact Prod.ext h1 (by omega)

/-- The strand that follows a strand does not run back along the same edge. -/
theorem fst_next_ne_otherEnd (u : (E × Bool) × ℕ) : (l.next u).1 ≠ otherEnd u.1 := by
  unfold ATropicalPoint.next
  split_ifs
  · intro h
    have h1 : Γ.rot (Γ.left u.1) = otherEnd u.1 := rot_left Γ u.1
    have h2 : Γ.left u.1 = otherEnd u.1 := h
    rw [h2] at h1
    exact Γ.rot_ne _ h1
  · intro h
    have h2 : Γ.right u.1 = otherEnd u.1 := h
    rw [right_apply] at h2
    exact Γ.rot_ne _ h2

/-- A strand that returns to itself after `N` steps, run in the opposite direction and followed
for `k` steps, is the strand `k` steps before the return, run in the opposite direction. -/
theorem iterate_srev_of_iterate_eq {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) {N : ℕ}
    (hN : l.next^[N] s = s) {k : ℕ} (hk : k ≤ N) :
    l.next^[k] (srev l s) = srev l (l.next^[N - k] s) := by
  have h1 := next_iterate_srev l k (iterate_mem_strands l (N - k) hs)
  rw [← Function.iterate_add_apply l.next k (N - k) s, Nat.add_sub_cancel' hk, hN] at h1
  exact h1

/-- **No curve of a lamination is isotopic to itself run backwards**: the
closed path of a strand is not its own reverse, from whichever oriented edge it is read. -/
theorem not_isRotated_route_reverse {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    ¬ (l.route s ~r (l.route s).reverse.map otherEnd) := by
  rintro ⟨c, hc⟩
  obtain ⟨P, -, hper, -⟩ := exists_period l hs
  have hsr := srev_mem_strands l hs
  have h1 : l.route (l.next^[c] s) = l.route (l.next (srev l s)) := by
    rw [route_iterate l c hs, hc, route_next l hsr, route_srev l hs]
  have h2 := fst_iterate_eq_of_route_eq l (iterate_mem_strands l c hs)
    (next_mem_strands l hsr) h1
  have star : ∀ i ≤ P, (l.next^[i + c] s).1 = otherEnd (l.next^[P - i] s).1 := by
    intro i hi
    have h3 := h2 i
    rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply,
      iterate_srev_of_iterate_eq l hs hper (by omega : i + 1 ≤ P + 1)] at h3
    have h4 : P + 1 - (i + 1) = P - i := by omega
    rw [h4] at h3
    exact h3
  have hred : ∀ i, l.next^[i + c] s = l.next^[i + c % (P + 1)] s := by
    intro i
    have h5 : i + c = i + c % (P + 1) + (P + 1) * (c / (P + 1)) := by
      rw [add_assoc, Nat.mod_add_div]
    rw [h5, Function.iterate_add_apply,
      Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (P + 1) s from hper)]
  have hc' : c % (P + 1) < P + 1 := Nat.mod_lt _ (Nat.succ_pos P)
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' (P - c % (P + 1))
  · have h5 := star m (by omega)
    rw [hred, show m + c % (P + 1) = P - m by omega] at h5
    exact otherEnd_ne _ h5.symm
  · have h5 := star (m + 1) (by omega)
    rw [hred, show m + 1 + c % (P + 1) = P - (m + 1) + 1 by omega,
      Function.iterate_succ_apply'] at h5
    exact fst_next_ne_otherEnd l _ h5

/-- The strands met from a strand before its curve closes up have different closed paths: the
closed path of a curve, read from two of its oriented edges, is read in two different ways. -/
theorem eq_of_route_iterate_eq_route_iterate {b : (E × Bool) × ℕ} (hb : b ∈ l.strands)
    {j j' : ℕ} (hj : j < (l.route b).length) (hj' : j' < (l.route b).length)
    (h : l.route (l.next^[j] b) = l.route (l.next^[j'] b)) : j = j' := by
  wlog hle : j ≤ j' generalizing j j'
  · exact (this hj' hj h.symm (by omega)).symm
  obtain ⟨P, hP, hper, hmin⟩ := exists_period l hb
  have hlen : (l.route b).length = P + 1 := by
    rw [route_eq_map l hP hper hmin]
    simp
  rw [hlen] at hj hj'
  have e0 : l.next^[j' - j] (l.next^[j] b) = l.next^[j'] b := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  have e1 : l.next^[j' - j] (l.next^[j] b) = l.next^[j] b :=
    eq_of_route_iterate_eq l (iterate_mem_strands l j hb) (j' - j) (by rw [e0, h])
  have e2 : l.next^[j' - j] b = b := by
    have e3 := congrArg (l.next^[P + 1 - j]) e1
    have e4 : l.next^[P + 1 - j] (l.next^[j] b) = b := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : j ≤ P + 1), hper]
    have e5 : l.next^[P + 1 - j] (l.next^[j' - j] (l.next^[j] b)) = l.next^[j' - j] b := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show P + 1 - j + (j' - j) + j = j' - j + (P + 1) by omega,
        Function.iterate_add_apply, hper]
    rw [e4, e5] at e3
    exact e3
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, j' - j = k + 1 := ⟨j' - j - 1, by omega⟩
  rw [hk] at e2
  exact hmin k (by omega) e2

/-- The product of a function that depends only on the closed path of a strand over the strands
whose closed path is that of the strand `b`, read from any of its oriented edges: the product
once around the curve of `b`, to the power of the number of curves parallel to it. -/
theorem prod_filter_isRotated_route {M : Type*} [CommMonoid M] (φ : (E × Bool) × ℕ → M)
    (hφ : ∀ s ∈ l.strands, ∀ t ∈ l.strands, l.route s = l.route t → φ s = φ t)
    {b : (E × Bool) × ℕ} (hb : b ∈ l.strands) :
    ∏ t ∈ l.strands.filter fun t => l.route t ~r l.route b, φ t =
      orbitProd l φ b ^ l.mult b := by
  have hunion : (l.strands.filter fun t => l.route t ~r l.route b) =
      (Finset.range (l.route b).length).biUnion fun j =>
        l.strands.filter fun t => l.route t = l.route (l.next^[j] b) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨ht, hrot⟩
      obtain ⟨j, hj⟩ := hrot.symm
      refine ⟨j % (l.route b).length,
        Nat.mod_lt _ (List.length_pos_iff.2 (route_ne_nil l hb)), ht, ?_⟩
      rw [route_iterate l _ hb, List.rotate_mod, hj]
    · rintro ⟨j, -, ht, hj⟩
      refine ⟨ht, ?_⟩
      rw [hj, route_iterate l j hb]
      have hrot : l.route b ~r (l.route b).rotate j := ⟨j, rfl⟩
      exact hrot.symm
  rw [hunion, Finset.prod_biUnion]
  · have hinner : ∀ j ∈ Finset.range (l.route b).length,
        ∏ t ∈ l.strands.filter (fun t => l.route t = l.route (l.next^[j] b)), φ t =
          φ (l.next^[j] b) ^ l.mult b := by
      intro j _
      rw [Finset.prod_eq_pow_card (b := φ (l.next^[j] b))]
      · rw [← mult_iterate l j hb]
        rfl
      · intro t ht
        rw [Finset.mem_filter] at ht
        exact hφ t ht.1 _ (iterate_mem_strands l j hb) ht.2
    rw [Finset.prod_congr rfl hinner, Finset.prod_pow, orbitProd,
      ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  · intro j hj j' hj' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    rw [Finset.mem_filter] at ht ht'
    exact hne (eq_of_route_iterate_eq_route_iterate l hb (Finset.mem_range.1 hj)
      (Finset.mem_range.1 hj') (ht.2.symm.trans ht'.2))

/-- **The strands of a class of parallel curves.** Let `φ` be a function on
the strands with values in a commutative monoid that depends only on the closed path of the
strand. The product of `φ` over the strands of the curves parallel to the curve of the strand
`a`, in both directions, is the product of `φ` once around the curve of `a` in each of the two
directions, to the power of the number of these curves. -/
theorem prod_filter_routeClass {M : Type*} [CommMonoid M] (φ : (E × Bool) × ℕ → M)
    (hφ : ∀ s ∈ l.strands, ∀ t ∈ l.strands, l.route s = l.route t → φ s = φ t)
    {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) :
    ∏ t ∈ l.strands.filter fun t => routeClass (l.route t) = routeClass (l.route a), φ t =
      (orbitProd l φ a * orbitProd l φ (srev l a)) ^ l.mult a := by
  have hsa := srev_mem_strands l ha
  have hrev : l.route (srev l a) ~r (l.route a).reverse.map otherEnd := ⟨1, route_srev l ha⟩
  have hfilter : (l.strands.filter fun t => routeClass (l.route t) = routeClass (l.route a)) =
      (l.strands.filter fun t => l.route t ~r l.route a) ∪
        (l.strands.filter fun t => l.route t ~r l.route (srev l a)) := by
    rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro t _
    rw [routeClass_eq_iff]
    exact or_congr Iff.rfl ⟨fun h => h.trans hrev.symm, fun h => h.trans hrev⟩
  rw [hfilter, Finset.prod_union, prod_filter_isRotated_route l φ hφ ha,
    prod_filter_isRotated_route l φ hφ hsa, mult_srev l ha, mul_pow]
  rw [Finset.disjoint_filter]
  intro t _ h1 h2
  exact not_isRotated_route_reverse l ha ((h1.symm.trans h2).trans hrev)

end ClassProduct

end ConjectureProofs.FGDuality.IA
