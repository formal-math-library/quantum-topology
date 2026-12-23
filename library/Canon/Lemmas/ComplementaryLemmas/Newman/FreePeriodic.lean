/-
Invariant maps of free periodic homeomorphisms have degree zero modulo the period.
-/
import Canon.Lemmas.ComplementaryLemmas.Newman.Push
import Canon.Lemmas.Manifold.PeriodicQuotient

/-!
# Invariant maps of free periodic homeomorphisms

Let `f` be a map of an open piece `X` of `ℝⁿ`, `n > 0`, with `f^p = id`, whose powers `f^i`,
`0 < i < p`, have no fixed point.  Let `α` be a class of `H_n(X | K; ℤ/p)`, for a compact set `K`,
with `f_* α = α`.  Every continuous map `Φ` with `Φ ∘ f = Φ` sends `α` to zero.  Indeed `Φ` factors
through the orbit space, a manifold along whose compact subsets classes are detected by points; at a
point of the orbit space the image of `α` is the sum of the `p` equal contributions of the points of
an orbit.

## Main results

* `ComplementaryLemmas.Newman.push_eq_zero_of_free`
-/

open AlgebraicTopology Function Set Topology
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Newman

variable {p : ℕ} {X : Type} [TopologicalSpace X] {f : C(X, X)}

/-- The powers of a continuous map. -/
def iter (f : C(X, X)) (i : ℕ) : C(X, X) :=
  ⟨f^[i], f.continuous.iterate i⟩

/-- A class kept by a map is kept by its powers. -/
theorem push_iter_eq {R : Type} [CommRing R] {K : Set X} (hfK : f ⁻¹' K ⊆ K) {n : ℕ}
    {α : homologyAlong R K n} (hα : push R f hfK n α = α) (i : ℕ) (hi : iter f i ⁻¹' K ⊆ K) :
    push R (iter f i) hi n α = α := by
  induction i with
  | zero => exact push_id R rfl hi n α
  | succ i ih =>
    have hi' : iter f i ⁻¹' K ⊆ K := by
      clear ih hi
      induction i with
      | zero => exact Subset.rfl
      | succ i ih => exact fun x hx => hfK (ih hx)
    have h := push_push R (f := f) (g := iter f i) (k := iter f (i + 1)) rfl hfK hi' n α
    rw [hα, ih hi'] at h
    exact h.symm

/-- **Invariant maps of free periodic maps have degree zero modulo the period.** -/
theorem push_eq_zero_of_free [NeZero p] [T2Space X] {d : ℕ}
    {j : X → EuclideanSpace ℝ (Fin (d + 1))} (hj : IsOpenEmbedding j)
    (hper : ∀ x, f^[p] x = x) (hfree : ∀ x i, 0 < i → i < p → f^[i] x ≠ x)
    {K : Set X} (hK : IsCompact K) (hfK : f ⁻¹' K ⊆ K) {α : homologyAlong (ZMod p) K (d + 1)}
    (hα : push (ZMod p) f hfK (d + 1) α = α) {Y : Type} [TopologicalSpace Y] {B : Set Y}
    {Φ : C(X, Y)} (hΦ : ∀ x, Φ (f x) = Φ x) (hB : Φ ⁻¹' B ⊆ K) :
    push (ZMod p) Φ hB (d + 1) α = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact push_eq_zero _ _ _ (fun x => hX.elim x) _ _
  -- the orbit space
  let _ := hj.singletonChartedSpace
  have : LocallyCompactSpace X := hj.locallyCompactSpace
  obtain ⟨M, _, _, _, _, π, _, hq, -, hact⟩ := Manifold.exists_periodicQuotient
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))) (n := 0) p (contMDiff_zero_iff.2 f.continuous)
    hper hfree
  have hπf : ∀ i x, π (f^[i] x) = π x := by
    intro i x
    have h1 : ∀ y, π (f y) = π y := by
      intro y
      by_cases hp : p = 1
      · have := hper y
        rw [hp] at this
        exact congrArg π this
      · refine hq.apply_eq_iff_mem_orbit.2 ⟨Multiplicative.ofAdd (1 : ZMod p), ?_⟩
        have : Fact (1 < p) := ⟨lt_of_le_of_ne (NeZero.one_le) (Ne.symm hp)⟩
        change Multiplicative.ofAdd (1 : ZMod p) • y = f y
        rw [hact, toAdd_ofAdd, ZMod.val_one]
        rfl
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', h1, ih]
  have hfib : ∀ x y, π x = π y → ∃ i < p, f^[i] y = x := by
    intro x y hxy
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 hxy
    exact ⟨g.toAdd.val, ZMod.val_lt _, (hact g y).symm.trans hg⟩
  have hinj : ∀ i, Injective f^[i] := fun i => by
    refine Injective.iterate (fun x y hxy => ?_) i
    rw [← hper x, ← hper y, ← Nat.sub_add_cancel (NeZero.one_le : 1 ≤ p), iterate_succ_apply,
      iterate_succ_apply, hxy]
  have hdist : ∀ x i k, i < p → k < p → f^[i] x = f^[k] x → i = k := by
    have : ∀ x i k, i < k → k < p → f^[i] x ≠ f^[k] x := fun x i k hik hk h => by
      refine hfree x (k - i) (Nat.sub_pos_of_lt hik) (by omega) (hinj i ?_)
      rw [← iterate_add_apply, Nat.add_sub_cancel' hik.le, h]
    intro x i k hi hk h
    rcases lt_trichotomy i k with h' | h' | h'
    · exact (this x i k h' hk h).elim
    · exact h'
    · exact (this x k i h' hi h.symm).elim
  have hsub : ∀ i, iter f i ⁻¹' K ⊆ K := by
    intro i
    induction i with
    | zero => exact Subset.rfl
    | succ i ih => exact fun x hx => hfK (ih hx)
  have hmem : ∀ i x, x ∈ K → f^[i] x ∈ K := by
    intro i x hx
    have h1 : ∀ y ∈ K, f y ∈ K := fun y hy => by
      refine hsub (p - 1) (?_ : f^[p - 1] (f y) ∈ K)
      rw [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel NeZero.one_le, hper]
      exact hy
    induction i with
    | zero => exact hx
    | succ i ih => rw [iterate_succ_apply']; exact h1 _ ih
  let q : C(X, M) := ⟨π, hq.continuous⟩
  have hqK : q ⁻¹' (q '' K) ⊆ K := by
    rintro x ⟨y, hy, hyx⟩
    obtain ⟨i, -, rfl⟩ := hfib x y hyx.symm
    exact hmem i y hy
  -- the image of the class in the orbit space is zero
  have hβ : push (ZMod p) q hqK (d + 1) α = 0 := by
    refine isDetectedAlong_of_charts (ZMod p) (fun z => ⟨chartAt (EuclideanSpace ℝ (Fin (d + 1))) z,
      mem_chart_source _ z⟩) (hK.image q.continuous) _ ?_
    rintro _ ⟨x, hx, rfl⟩
    -- the orbit of `x`
    let O : Set X := q ⁻¹' {q x}
    have hO : O.Finite := (finite_range fun i : Fin p => f^[i] x).subset fun y hy => by
      obtain ⟨i, hi, rfl⟩ := hfib y x hy
      exact ⟨⟨i, hi⟩, rfl⟩
    have hxO : x ∈ O := rfl
    have hOK : O ⊆ K := fun y hy => hqK ⟨x, hx, hy.symm⟩
    have hiO : ∀ i, iter f i ⁻¹' O ⊆ O := fun i y hy => (hπf i y).symm.trans hy
    obtain ⟨ν, hν, hν0⟩ := exists_restrict_eq_of_finite hO hxO (d + 1)
      ((homologyAlong.restrict (ZMod p) (singleton_subset_iff.2 hx) (d + 1)).hom α)
    -- the class along the orbit is the sum of the translates of the part at `x`
    have key : (homologyAlong.restrict (ZMod p) hOK (d + 1)).hom α =
        ∑ i ∈ Finset.range p, push (ZMod p) (iter f i) (hiO i) (d + 1) ν := by
      refine sub_eq_zero.1 (isDetectedAlong_of_charts (ZMod p)
        (fun z => ⟨chartAt (EuclideanSpace ℝ (Fin (d + 1))) z, mem_chart_source _ z⟩) hO.isCompact _
        fun y hy => ?_)
      obtain ⟨k, hk, rfl⟩ := hfib y x hy
      rw [map_sub, map_sum, Finset.sum_eq_single k, homologyAlong.restrict_restrict, restrict_push]
      · -- the translate that meets the point
        have h1 : iter f k ⁻¹' {f^[k] x} ⊆ ({x} : Set X) := fun z hz => hinj k hz
        rw [← push_restrict (ZMod p) (singleton_subset_iff.2 hxO) h1, hν, push_restrict,
          ← restrict_push (ZMod p) (hsub k) (singleton_subset_iff.2 (hOK hy)),
          push_iter_eq hfK hα k (hsub k), sub_self]
      · -- the other translates
        intro i hi hik
        rw [restrict_push]
        have hip := Finset.mem_range.1 hi
        have hik' : f^[i] (f^[p - i + k] x) = f^[k] x := by
          rw [← iterate_add_apply, ← add_assoc, Nat.add_sub_cancel' hip.le, iterate_add_apply, hper]
        have hy' : f^[p - i + k] x ∈ O := hπf _ x
        have hne : f^[p - i + k] x ≠ x := fun h => hik (hdist x i k hip hk (by rw [← hik', h]))
        have h1 : iter f i ⁻¹' {f^[k] x} ⊆ ({f^[p - i + k] x} : Set X) := fun z hz =>
          hinj i ((show f^[i] z = f^[k] x from hz).trans hik'.symm)
        rw [← push_restrict (ZMod p) (singleton_subset_iff.2 hy') h1, hν0 _ hy' hne, map_zero]
      · exact fun h => (h (Finset.mem_range.2 hk)).elim
    have hsum : ∀ i, push (ZMod p) q (Subset.refl O) (d + 1)
        (push (ZMod p) (iter f i) (hiO i) (d + 1) ν) = push (ZMod p) q (Subset.refl O) (d + 1) ν :=
      fun i => push_push (ZMod p) (g := q) (ContinuousMap.ext (hπf i)) (hiO i) _ (d + 1) ν
    rw [restrict_push, ← push_restrict (ZMod p) hOK (Subset.refl O), key, map_sum,
      Finset.sum_congr rfl fun i _ => hsum i, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul (ZMod p), CharP.cast_eq_zero, zero_smul]
  -- the map factors through the orbit space
  let Ψ : C(M, Y) := Topology.IsQuotientMap.lift (f := q) hq.toIsQuotientMap Φ fun x y hxy => by
    obtain ⟨i, -, rfl⟩ := hfib x y hxy
    clear hxy
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', hΦ, ih]
  have hΨ : Ψ.comp q = Φ := Topology.IsQuotientMap.lift_comp (f := q) hq.toIsQuotientMap Φ _
  have hΨB : Ψ ⁻¹' B ⊆ q '' K := by
    intro z hz
    obtain ⟨x, rfl⟩ := hq.surjective z
    exact ⟨x, hB (by rw [← hΨ]; exact hz), rfl⟩
  rw [← push_push (ZMod p) hΨ hqK hΨB (d + 1) α, hβ, map_zero]

end ComplementaryLemmas.Newman
