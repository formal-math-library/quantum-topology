import Canon.Cluster.FeedTransformation
import Canon.Cluster.SymplecticDouble
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.FeedExamples
import Canon.Lemmas.Cluster.LocalValue
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-!
# Points of the tori of the symplectic double

The coordinates of the tori of the symplectic double of a feed are rational functions on the
torus of the feed.  A point of that torus at which the mutations along a walk are defined has
coordinates in the torus at the end of the walk, computed by the mutation formulas, and the two
points of the tori give the same point of the symplectic double.  This file proves this by
evaluating rational functions in the local ring of the point, and draws the consequences used
by the tests of `Cluster.Feed.symplecticDouble` and of the positive and unitary parts: positive
points lie in every torus, the tori of a feed with zero exchange matrix have the same ring of
functions, and a walk may be shortened by removing a mutation applied twice.
-/

namespace Cluster.Feed

open MvPolynomial RationalFeed.ClusterTransformation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The torus at the empty walk has the exchange matrix of the feed and the coordinate
functions as coordinates. -/
theorem doubleChart_nil (f : Feed I) :
    doubleChart f [] =
      (f.ε, (fun k => algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleField I) (X (Sum.inl k)),
        fun k => algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleField I) (X (Sum.inr k)))) :=
  rfl

/-- A further mutation mutates the exchange matrix and the coordinates. -/
theorem doubleChart_cons (f : Feed I) (k : I) (w : List I) :
    doubleChart f (k :: w) =
      (matrixMutation id (doubleChart f w).1 k,
        doubleMutation (doubleChart f w).1 k (doubleChart f w).2) :=
  rfl

section Mutation

variable {K : Type*} [Field K]

/-- The new coordinate `B_k` of a mutation in the direction `k`. -/
theorem doubleMutation_fst_self (ε : Matrix I I ℤ) (k : I) (p : (I → K) × (I → K)) :
    (doubleMutation ε k p).1 k =
      (∏ j, p.1 j ^ (-ε k j).toNat + p.2 k * ∏ j, p.1 j ^ (ε k j).toNat) /
        (p.1 k * (1 + p.2 k)) :=
  Function.update_self ..

/-- A mutation in the direction `k` keeps the coordinates `B_i` with `i ≠ k`. -/
theorem doubleMutation_fst_of_ne (ε : Matrix I I ℤ) {k i : I} (h : i ≠ k)
    (p : (I → K) × (I → K)) : (doubleMutation ε k p).1 i = p.1 i :=
  Function.update_of_ne h ..

/-- The new coordinate `X_k` of a mutation in the direction `k`. -/
theorem doubleMutation_snd_self (ε : Matrix I I ℤ) (k : I) (p : (I → K) × (I → K)) :
    (doubleMutation ε k p).2 k = (p.2 k)⁻¹ :=
  if_pos rfl

/-- The new coordinates `X_i` with `i ≠ k` of a mutation in the direction `k`. -/
theorem doubleMutation_snd_of_ne (ε : Matrix I I ℤ) {k i : I} (h : i ≠ k)
    (p : (I → K) × (I → K)) :
    (doubleMutation ε k p).2 i = p.2 i * (1 + p.2 k ^ (-(ε i k).sign)) ^ (-ε i k) :=
  if_neg h

/-- If `x` and `1 + x` are not zero, then `1 + x ^ (-sgn e)` is not zero for an integer
`e ≠ 0`. -/
theorem one_add_zpow_neg_sign_ne_zero {x : K} (hx : x ≠ 0) (h1 : 1 + x ≠ 0) {e : ℤ}
    (he : e ≠ 0) : 1 + x ^ (-e.sign) ≠ 0 := by
  rcases lt_or_gt_of_ne he with h | h
  · rwa [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one]
  · rw [Int.sign_eq_one_of_pos h, zpow_neg, zpow_one]
    intro h2
    apply h1
    have h3 : (1 + x⁻¹) * x = 0 := by rw [h2, zero_mul]
    rw [add_mul, one_mul, inv_mul_cancel₀ hx] at h3
    rw [add_comm]
    exact h3

/-- Evaluation commutes with a mutation.  Let `θ` be a ring homomorphism to a field `K`,
defined on a subring of a field that contains the inverse of each of its elements with a
nonzero value.  If the coordinates `c` have the values `p`, and `p.1 k`, `p.2 k` and
`1 + p.2 k` are not zero, then the mutated coordinates have the mutated values. -/
theorem hasValue_doubleMutation {F : Type*} [Field F] {S : Subring F} {θ : S →+* K}
    (hloc : ∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹) (ε : Matrix I I ℤ) (k : I)
    {c : (I → F) × (I → F)} {p : (I → K) × (I → K)}
    (hB : ∀ i, HasValue θ (c.1 i) (p.1 i)) (hX : ∀ i, HasValue θ (c.2 i) (p.2 i))
    (hBk : p.1 k ≠ 0) (hXk : p.2 k ≠ 0) (h1 : 1 + p.2 k ≠ 0) :
    (∀ i, HasValue θ ((doubleMutation ε k c).1 i) ((doubleMutation ε k p).1 i)) ∧
      ∀ i, HasValue θ ((doubleMutation ε k c).2 i) ((doubleMutation ε k p).2 i) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hi : i = k
    · subst hi
      rw [doubleMutation_fst_self, doubleMutation_fst_self]
      refine HasValue.div hloc ?_ ((hB i).mul (HasValue.one.add (hX i)))
        (mul_ne_zero hBk h1)
      exact (HasValue.prod _ fun j _ => (hB j).pow _).add
        ((hX i).mul (HasValue.prod _ fun j _ => (hB j).pow _))
    · rw [doubleMutation_fst_of_ne ε hi, doubleMutation_fst_of_ne ε hi]
      exact hB i
  · by_cases hi : i = k
    · subst hi
      rw [doubleMutation_snd_self, doubleMutation_snd_self]
      exact hloc _ _ (hX i) hXk
    · rw [doubleMutation_snd_of_ne ε hi, doubleMutation_snd_of_ne ε hi]
      by_cases he : ε i k = 0
      · rw [he, neg_zero, zpow_zero, zpow_zero]
        exact (hX i).mul HasValue.one
      · exact (hX i).mul (HasValue.zpow hloc
          (HasValue.one.add (HasValue.zpow hloc (hX k) hXk _))
          (one_add_zpow_neg_sign_ne_zero hXk h1 he) _)

end Mutation

section Points

variable {K : Type*} [Field K]

/-- The coordinates, in the torus at the end of the walk `w`, of the point with the coordinates
`p` in the torus of the feed `f`: the mutations of the walk are applied to `p` one after the
other. -/
noncomputable def chartPoint (f : Feed I) (p : (I → K) × (I → K)) :
    List I → (I → K) × (I → K)
  | [] => p
  | k :: w => doubleMutation (doubleChart f w).1 k (chartPoint f p w)

/-- The coordinates of a point in the torus at the empty walk. -/
theorem chartPoint_nil (f : Feed I) (p : (I → K) × (I → K)) : chartPoint f p [] = p :=
  rfl

/-- The coordinates of a point after a further mutation. -/
theorem chartPoint_cons (f : Feed I) (p : (I → K) × (I → K)) (k : I) (w : List I) :
    chartPoint f p (k :: w) = doubleMutation (doubleChart f w).1 k (chartPoint f p w) :=
  rfl

/-- Evaluation in a local ring commutes with the mutations along a walk.  If the coordinate
functions of the torus of the feed have the values `p`, and at every step `k` of the walk the
coordinates `B_k`, `X_k` and the number `1 + X_k` of the point reached so far are not zero,
then the coordinates of the torus at the end of the walk have the values `chartPoint f p w`. -/
theorem hasValue_doubleChart {S : Subring (DoubleField I)} {θ : S →+* K}
    (hloc : ∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹) (f : Feed I)
    (p : (I → K) × (I → K)) (hB : ∀ i, HasValue θ ((doubleChart f []).2.1 i) (p.1 i))
    (hX : ∀ i, HasValue θ ((doubleChart f []).2.2 i) (p.2 i)) (w : List I)
    (hw : ∀ u k, (k :: u) <:+ w → (chartPoint f p u).1 k ≠ 0 ∧ (chartPoint f p u).2 k ≠ 0 ∧
      1 + (chartPoint f p u).2 k ≠ 0) :
    (∀ i, HasValue θ ((doubleChart f w).2.1 i) ((chartPoint f p w).1 i)) ∧
      ∀ i, HasValue θ ((doubleChart f w).2.2 i) ((chartPoint f p w).2 i) := by
  induction w with
  | nil => exact ⟨hB, hX⟩
  | cons k w ih =>
    obtain ⟨ihB, ihX⟩ := ih fun u j h => hw u j (h.trans (List.suffix_cons k w))
    obtain ⟨h1, h2, h3⟩ := hw w k (List.suffix_refl _)
    exact hasValue_doubleMutation hloc _ k ihB ihX h1 h2 h3

omit [Fintype I] [DecidableEq I] in
/-- If the coordinates `c` of a torus have nonzero values `q` for a ring homomorphism `θ`
defined on a subring that contains the inverse of each of its elements with a nonzero value,
then the ring of functions of the torus lies in this subring, and `θ` restricts to the point of
the torus with the coordinates `q`. -/
theorem chartRing_le_of_hasValue {S : Subring (DoubleField I)} {θ : S →+* K}
    (hloc : ∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹)
    {c : (I → DoubleField I) × (I → DoubleField I)} {q : (I → K) × (I → K)}
    (hB : ∀ i, HasValue θ (c.1 i) (q.1 i)) (hX : ∀ i, HasValue θ (c.2 i) (q.2 i))
    (hq : ∀ i, q.1 i ≠ 0 ∧ q.2 i ≠ 0) :
    ∃ h : chartRing c ≤ S, (∀ i, θ (Subring.inclusion h (chartRing.coordB c i)) = q.1 i) ∧
      ∀ i, θ (Subring.inclusion h (chartRing.coordX c i)) = q.2 i := by
  have h : chartRing c ≤ S := by
    refine Subring.closure_le.2 ?_
    rintro z (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (hB i).1
    · exact (hloc _ _ (hB i) (hq i).1).1
    · exact (hX i).1
    · exact (hloc _ _ (hX i) (hq i).2).1
  refine ⟨h, fun i => ?_, fun i => ?_⟩
  · obtain ⟨h', e⟩ := hB i
    exact e
  · obtain ⟨h', e⟩ := hX i
    exact e

/-- A point of the torus of a feed lies in the torus at the end of every walk along which it
stays in the tori: there are a subring `S` of the field of rational functions and a ring
homomorphism `θ : S → K` such that, for every walk `w` along which the coordinates of the point
and the numbers `1 + X_k` at the steps `k` do not vanish, the ring of functions of the torus at
the end of `w` lies in `S` and `θ` takes the values `chartPoint f p w` at its coordinates. -/
theorem exists_point_along (f : Feed I) (p : (I → K) × (I → K)) :
    ∃ (S : Subring (DoubleField I)) (θ : S →+* K), ∀ w : List I,
      (∀ u k, (k :: u) <:+ w → 1 + (chartPoint f p u).2 k ≠ 0) →
      (∀ u, u <:+ w → ∀ i, (chartPoint f p u).1 i ≠ 0 ∧ (chartPoint f p u).2 i ≠ 0) →
      ∃ h : chartRing (doubleChart f w).2 ≤ S,
        (∀ i, θ (Subring.inclusion h (chartRing.coordB _ i)) = (chartPoint f p w).1 i) ∧
          ∀ i, θ (Subring.inclusion h (chartRing.coordX _ i)) = (chartPoint f p w).2 i := by
  obtain ⟨S, θ, hv, hloc⟩ := exists_hasValue_local (Sum.elim p.1 p.2)
  refine ⟨S, θ, fun w h1 h2 => ?_⟩
  have h3 := hasValue_doubleChart hloc f p (fun i => hv (Sum.inl i)) (fun i => hv (Sum.inr i)) w
    fun u k hu => ⟨(h2 u ((List.suffix_cons k u).trans hu) k).1,
      (h2 u ((List.suffix_cons k u).trans hu) k).2, h1 u k hu⟩
  exact chartRing_le_of_hasValue hloc h3.1 h3.2 (h2 w (List.suffix_refl w))

/-- The torus of a feed has a point with any given nonzero coordinates in a field. -/
theorem exists_base_point (f : Feed I) (b x : I → K) (hb : ∀ i, b i ≠ 0) (hx : ∀ i, x i ≠ 0) :
    ∃ ψ : chartRing (doubleChart f []).2 →+* K,
      (∀ i, ψ (chartRing.coordB _ i) = b i) ∧ ∀ i, ψ (chartRing.coordX _ i) = x i := by
  obtain ⟨S, θ, h⟩ := exists_point_along f (b, x)
  obtain ⟨h', hB, hX⟩ := h [] (fun u k hu => absurd (List.suffix_nil.1 hu) (List.cons_ne_nil k u))
    fun u hu i => by
      rw [List.suffix_nil.1 hu]
      exact ⟨hb i, hx i⟩
  exact ⟨θ.comp (Subring.inclusion h'), hB, hX⟩

omit [Fintype I] in
/-- A point of a torus is determined by its coordinates. -/
theorem chartRing_hom_ext {c : (I → DoubleField I) × (I → DoubleField I)}
    (ψ₁ ψ₂ : chartRing c →+* K)
    (hB : ∀ i, ψ₁ (chartRing.coordB c i) = ψ₂ (chartRing.coordB c i))
    (hX : ∀ i, ψ₁ (chartRing.coordX c i) = ψ₂ (chartRing.coordX c i)) : ψ₁ = ψ₂ := by
  have key : ∀ (z : DoubleField I) (hz : z ∈ chartRing c) (hz' : z⁻¹ ∈ chartRing c),
      ψ₁ ⟨z, hz⟩ = ψ₂ ⟨z, hz⟩ → ψ₁ ⟨z⁻¹, hz'⟩ = ψ₂ ⟨z⁻¹, hz'⟩ := fun z hz hz' h => by
    by_cases h0 : z = 0
    · subst h0
      have e : (⟨(0 : DoubleField I)⁻¹, hz'⟩ : chartRing c) = ⟨0, hz⟩ := Subtype.ext inv_zero
      rw [e, h]
    · rw [HasValue.map_inv_of_mem ψ₁ hz hz' h0, HasValue.map_inv_of_mem ψ₂ hz hz' h0, h]
  refine ringHom_closure_ext ψ₁ ψ₂ ?_
  rintro z (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact hB i
  · exact key _ _ _ (hB i)
  · exact hX i
  · exact key _ _ _ (hX i)

omit [Fintype I] [DecidableEq I] in
/-- A point of a torus has a nonzero coordinate `B_i` if the function `B_i` is not zero. -/
theorem coordB_ne_zero {c : (I → DoubleField I) × (I → DoubleField I)} (ψ : chartRing c →+* K)
    (i : I) (h : c.1 i ≠ 0) : ψ (chartRing.coordB c i) ≠ 0 := by
  intro h0
  have hz : (c.1 i)⁻¹ ∈ chartRing c :=
    Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have h1 : chartRing.coordB c i * ⟨(c.1 i)⁻¹, hz⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h)
  have h2 := congrArg ψ h1
  rw [map_mul, h0, zero_mul, map_one] at h2
  exact zero_ne_one h2

omit [Fintype I] [DecidableEq I] in
/-- A point of a torus has a nonzero coordinate `X_i` if the function `X_i` is not zero. -/
theorem coordX_ne_zero {c : (I → DoubleField I) × (I → DoubleField I)} (ψ : chartRing c →+* K)
    (i : I) (h : c.2 i ≠ 0) : ψ (chartRing.coordX c i) ≠ 0 := by
  intro h0
  have hz : (c.2 i)⁻¹ ∈ chartRing c := Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  have h1 : chartRing.coordX c i * ⟨(c.2 i)⁻¹, hz⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h)
  have h2 := congrArg ψ h1
  rw [map_mul, h0, zero_mul, map_one] at h2
  exact zero_ne_one h2

/-- A point of the torus of a feed has nonzero coordinates. -/
theorem base_coord_ne_zero (f : Feed I) (ψ : chartRing (doubleChart f []).2 →+* K) (i : I) :
    ψ (chartRing.coordB _ i) ≠ 0 ∧ ψ (chartRing.coordX _ i) ≠ 0 :=
  ⟨coordB_ne_zero ψ i (algebraMap_X_ne_zero _), coordX_ne_zero ψ i (algebraMap_X_ne_zero _)⟩

end Points

section Positive

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A mutation carries positive coordinates to positive coordinates. -/
theorem doubleMutation_pos (ε : Matrix I I ℤ) (k : I) {p : (I → K) × (I → K)}
    (hB : ∀ i, 0 < p.1 i) (hX : ∀ i, 0 < p.2 i) :
    (∀ i, 0 < (doubleMutation ε k p).1 i) ∧ ∀ i, 0 < (doubleMutation ε k p).2 i := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hi : i = k
    · subst hi
      rw [doubleMutation_fst_self]
      exact div_pos (add_pos (Finset.prod_pos fun j _ => pow_pos (hB j) _)
        (mul_pos (hX i) (Finset.prod_pos fun j _ => pow_pos (hB j) _)))
        (mul_pos (hB i) (add_pos one_pos (hX i)))
    · rw [doubleMutation_fst_of_ne ε hi]
      exact hB i
  · by_cases hi : i = k
    · subst hi
      rw [doubleMutation_snd_self]
      exact inv_pos.2 (hX i)
    · rw [doubleMutation_snd_of_ne ε hi]
      exact mul_pos (hX i) (zpow_pos (add_pos one_pos (zpow_pos (hX k) _)) _)

/-- A point with positive coordinates in the torus of a feed has positive coordinates in the
torus at the end of every walk. -/
theorem chartPoint_pos (f : Feed I) {p : (I → K) × (I → K)} (hB : ∀ i, 0 < p.1 i)
    (hX : ∀ i, 0 < p.2 i) (w : List I) :
    (∀ i, 0 < (chartPoint f p w).1 i) ∧ ∀ i, 0 < (chartPoint f p w).2 i := by
  induction w with
  | nil => exact ⟨hB, hX⟩
  | cons k w ih => exact doubleMutation_pos _ k ih.1 ih.2

/-- A positive point of the torus of a feed lies in every torus: there are a subring `S` of the
field of rational functions and a ring homomorphism `θ : S → K` such that, for every walk `w`,
the ring of functions of the torus at the end of `w` lies in `S` and `θ` takes the values
`chartPoint f p w` at its coordinates. -/
theorem exists_positive_point (f : Feed I) (p : (I → K) × (I → K)) (hB : ∀ i, 0 < p.1 i)
    (hX : ∀ i, 0 < p.2 i) :
    ∃ (S : Subring (DoubleField I)) (θ : S →+* K), ∀ w : List I,
      ∃ h : chartRing (doubleChart f w).2 ≤ S,
        (∀ i, θ (Subring.inclusion h (chartRing.coordB _ i)) = (chartPoint f p w).1 i) ∧
          ∀ i, θ (Subring.inclusion h (chartRing.coordX _ i)) = (chartPoint f p w).2 i := by
  obtain ⟨S, θ, h⟩ := exists_point_along f p
  exact ⟨S, θ, fun w => h w
    (fun u k _ => (add_pos one_pos ((chartPoint_pos f hB hX u).2 k)).ne')
    fun u _ i => ⟨((chartPoint_pos f hB hX u).1 i).ne', ((chartPoint_pos f hB hX u).2 i).ne'⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The point of the symplectic double at which a point of a torus lies, for a point of the
torus that is the restriction of a ring homomorphism `θ` defined on a larger subring: the
restriction of `θ` to the ring of functions of the symplectic double. -/
theorem doublePoint_comp_inclusion (f : Feed I) (w : List I) {S : Subring (DoubleField I)}
    (θ : S →+* K) (h : chartRing (doubleChart f w).2 ≤ S) :
    doublePoint f w (θ.comp (Subring.inclusion h)) =
      θ.comp (Subring.inclusion
        ((iInf_le (fun w : List I => chartRing (doubleChart f w).2) w).trans h)) :=
  rfl

/-- A positive point of the torus of a feed is a positive point of every torus, with the
coordinates given by the mutation formulas, and all these points of the tori give the same
point of the symplectic double. -/
theorem exists_positive_family (f : Feed I) (b x : I → K) (hb : ∀ i, 0 < b i)
    (hx : ∀ i, 0 < x i) :
    ∃ ψ : ∀ w : List I, chartRing (doubleChart f w).2 →+* K,
      (∀ i, ψ [] (chartRing.coordB _ i) = b i) ∧ (∀ i, ψ [] (chartRing.coordX _ i) = x i) ∧
      (∀ w, doublePoint f w (ψ w) = doublePoint f [] (ψ [])) ∧
      (∀ w k, ((fun i => ψ (k :: w) (chartRing.coordB _ i),
          fun i => ψ (k :: w) (chartRing.coordX _ i)) : (I → K) × (I → K)) =
        doubleMutation (doubleChart f w).1 k
          (fun i => ψ w (chartRing.coordB _ i), fun i => ψ w (chartRing.coordX _ i))) ∧
      ∀ w i, 0 < ψ w (chartRing.coordB _ i) ∧ 0 < ψ w (chartRing.coordX _ i) := by
  obtain ⟨S, θ, h⟩ := exists_positive_point f (b, x) hb hx
  choose hle hB hX using h
  have e : ∀ w, ((fun i => θ (Subring.inclusion (hle w) (chartRing.coordB _ i)),
      fun i => θ (Subring.inclusion (hle w) (chartRing.coordX _ i))) : (I → K) × (I → K)) =
      chartPoint f (b, x) w := fun w => Prod.ext (funext (hB w)) (funext (hX w))
  refine ⟨fun w => θ.comp (Subring.inclusion (hle w)), hB [], hX [],
    fun w => (doublePoint_comp_inclusion f w θ (hle w)).trans
      (doublePoint_comp_inclusion f [] θ (hle [])).symm, fun w k => ?_, fun w i => ?_⟩
  · have e1 := e (k :: w)
    rw [chartPoint_cons, ← e w] at e1
    exact e1
  · have h1 := (chartPoint_pos f (p := (b, x)) hb hx w).1 i
    have h2 := (chartPoint_pos f (p := (b, x)) hb hx w).2 i
    rw [← hB w i] at h1
    rw [← hX w i] at h2
    exact ⟨h1, h2⟩

end Positive

section Zero

variable {K : Type*} [Field K]

/-- For the zero exchange matrix, the mutation in the direction `k` inverts the coordinates
`B_k` and `X_k` and keeps the others, where `1 + X_k` is not zero. -/
theorem doubleMutation_zero (k : I) (p : (I → K) × (I → K)) (h1 : 1 + p.2 k ≠ 0) :
    doubleMutation (0 : Matrix I I ℤ) k p =
      (Function.update p.1 k (p.1 k)⁻¹, Function.update p.2 k (p.2 k)⁻¹) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · show Function.update p.1 k _ = Function.update p.1 k _
    congr 1
    simp only [Matrix.zero_apply, neg_zero, Int.toNat_zero, pow_zero, Finset.prod_const_one,
      mul_one]
    rw [mul_comm, ← div_div, div_self h1, one_div]
  · show (doubleMutation (0 : Matrix I I ℤ) k p).2 i = Function.update p.2 k (p.2 k)⁻¹ i
    by_cases hi : i = k
    · subst hi
      rw [doubleMutation_snd_self, Function.update_self]
    · rw [doubleMutation_snd_of_ne _ hi, Function.update_of_ne hi, Matrix.zero_apply, neg_zero,
        zpow_zero, mul_one]

/-- The tori of a feed with zero exchange matrix: at the end of every walk the exchange matrix
is zero, and every coordinate is a coordinate function of the torus of the feed or its
inverse. -/
theorem doubleChart_of_ε_eq_zero (f : Feed I) (hf : f.ε = 0) (w : List I) :
    (doubleChart f w).1 = 0 ∧ ∀ k,
      ((doubleChart f w).2.1 k = (doubleChart f []).2.1 k ∨
        (doubleChart f w).2.1 k = ((doubleChart f []).2.1 k)⁻¹) ∧
      ((doubleChart f w).2.2 k = (doubleChart f []).2.2 k ∨
        (doubleChart f w).2.2 k = ((doubleChart f []).2.2 k)⁻¹) := by
  induction w with
  | nil => exact ⟨hf, fun k => ⟨Or.inl rfl, Or.inl rfl⟩⟩
  | cons k w ih =>
    obtain ⟨h0, h⟩ := ih
    have hX0 : (doubleChart f []).2.2 k ≠ 0 := algebraMap_X_ne_zero _
    have hX1 : 1 + (doubleChart f []).2.2 k ≠ 0 := one_add_algebraMap_X_ne_zero _
    have h1 : 1 + (doubleChart f w).2.2 k ≠ 0 := by
      rcases (h k).2 with e | e
      · rw [e]
        exact hX1
      · rw [e]
        exact one_add_inv_ne_zero hX0 hX1
    rw [doubleChart_cons, h0, matrixMutation_zero, doubleMutation_zero k _ h1]
    refine ⟨rfl, fun j => ?_⟩
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      refine ⟨?_, ?_⟩
      · rcases (h j).1 with e | e
        · exact Or.inr (congrArg _ e)
        · exact Or.inl (by rw [e, inv_inv])
      · rcases (h j).2 with e | e
        · exact Or.inr (congrArg _ e)
        · exact Or.inl (by rw [e, inv_inv])
    · simp only [Function.update_of_ne hj]
      exact h j

omit [Fintype I] [DecidableEq I] in
/-- The coordinates of a torus and their inverses are functions on the torus. -/
theorem coord_mem_chartRing (c : (I → DoubleField I) × (I → DoubleField I)) (k : I) :
    c.1 k ∈ chartRing c ∧ (c.1 k)⁻¹ ∈ chartRing c ∧ c.2 k ∈ chartRing c ∧
      (c.2 k)⁻¹ ∈ chartRing c :=
  ⟨Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨k, rfl⟩))),
    Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))),
    Subring.subset_closure (Or.inl (Or.inr ⟨k, rfl⟩)),
    Subring.subset_closure (Or.inr ⟨k, rfl⟩)⟩

/-- The tori of a feed with zero exchange matrix have the same ring of functions. -/
theorem chartRing_of_ε_eq_zero (f : Feed I) (hf : f.ε = 0) (w : List I) :
    chartRing (doubleChart f w).2 = chartRing (doubleChart f []).2 := by
  have h := (doubleChart_of_ε_eq_zero f hf w).2
  apply le_antisymm
  · refine Subring.closure_le.2 ?_
    rintro z (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rcases (h i).1 with e | e
      · rw [e]
        exact (coord_mem_chartRing _ i).1
      · rw [e]
        exact (coord_mem_chartRing _ i).2.1
    · show ((doubleChart f w).2.1 i)⁻¹ ∈ _
      rcases (h i).1 with e | e
      · rw [e]
        exact (coord_mem_chartRing _ i).2.1
      · rw [e, inv_inv]
        exact (coord_mem_chartRing _ i).1
    · rcases (h i).2 with e | e
      · rw [e]
        exact (coord_mem_chartRing _ i).2.2.1
      · rw [e]
        exact (coord_mem_chartRing _ i).2.2.2
    · show ((doubleChart f w).2.2 i)⁻¹ ∈ _
      rcases (h i).2 with e | e
      · rw [e]
        exact (coord_mem_chartRing _ i).2.2.2
      · rw [e, inv_inv]
        exact (coord_mem_chartRing _ i).2.2.1
  · refine Subring.closure_le.2 ?_
    rintro z (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rcases (h i).1 with e | e
      · rw [← e]
        exact (coord_mem_chartRing _ i).1
      · rw [← inv_inv ((doubleChart f []).2.1 i), ← e]
        exact (coord_mem_chartRing _ i).2.1
    · show ((doubleChart f []).2.1 i)⁻¹ ∈ _
      rcases (h i).1 with e | e
      · rw [← e]
        exact (coord_mem_chartRing _ i).2.1
      · rw [← e]
        exact (coord_mem_chartRing _ i).1
    · rcases (h i).2 with e | e
      · rw [← e]
        exact (coord_mem_chartRing _ i).2.2.1
      · rw [← inv_inv ((doubleChart f []).2.2 i), ← e]
        exact (coord_mem_chartRing _ i).2.2.2
    · show ((doubleChart f []).2.2 i)⁻¹ ∈ _
      rcases (h i).2 with e | e
      · rw [← e]
        exact (coord_mem_chartRing _ i).2.2.2
      · rw [← e]
        exact (coord_mem_chartRing _ i).2.2.1

/-- The ring of functions of the symplectic double of a feed with zero exchange matrix is the
ring of functions of the torus of the feed. -/
theorem doubleRing_of_ε_eq_zero (f : Feed I) (hf : f.ε = 0) :
    doubleRing f = chartRing (doubleChart f []).2 :=
  le_antisymm (iInf_le _ []) (le_iInf fun w => (chartRing_of_ε_eq_zero f hf w).ge)

/-- Every point of the symplectic double of a feed with zero exchange matrix lies in the torus
of the feed. -/
theorem exists_base_of_ε_eq_zero (f : Feed I) (hf : f.ε = 0) (φ : doubleRing f →+* K) :
    ∃ ψ : chartRing (doubleChart f []).2 →+* K, φ = doublePoint f [] ψ :=
  ⟨φ.comp (Subring.inclusion (doubleRing_of_ε_eq_zero f hf).ge), RingHom.ext fun _ => rfl⟩

/-- For a feed with zero exchange matrix, two points of the torus of the feed that give the
same point of the symplectic double are equal. -/
theorem doublePoint_nil_injective_of_ε_eq_zero (f : Feed I) (hf : f.ε = 0) :
    Function.Injective (doublePoint f (K := K) []) := by
  intro ψ₁ ψ₂ h
  ext ⟨z, hz⟩
  have hz' : z ∈ doubleRing f := (doubleRing_of_ε_eq_zero f hf).ge hz
  exact congrArg (fun φ : doubleRing f →+* K => φ ⟨z, hz'⟩) h

/-- For a feed with zero exchange matrix, a point of the torus at the end of a walk that lies
at the same point of the symplectic double as a point of the torus of the feed has the same
coordinates up to inversion. -/
theorem chart_values_of_ε_eq_zero (f : Feed I) (hf : f.ε = 0) (w : List I)
    (ψ : chartRing (doubleChart f w).2 →+* K) (ψ₀ : chartRing (doubleChart f []).2 →+* K)
    (h : doublePoint f w ψ = doublePoint f [] ψ₀) (k : I) :
    (ψ (chartRing.coordB _ k) = ψ₀ (chartRing.coordB _ k) ∨
        ψ (chartRing.coordB _ k) = (ψ₀ (chartRing.coordB _ k))⁻¹) ∧
      (ψ (chartRing.coordX _ k) = ψ₀ (chartRing.coordX _ k) ∨
        ψ (chartRing.coordX _ k) = (ψ₀ (chartRing.coordX _ k))⁻¹) := by
  have hR := doubleRing_of_ε_eq_zero f hf
  have hw := chartRing_of_ε_eq_zero f hf w
  -- the two points agree on the functions of the torus of the feed
  have key : ∀ (z : DoubleField I) (hz : z ∈ chartRing (doubleChart f w).2)
      (hz' : z ∈ chartRing (doubleChart f []).2), ψ ⟨z, hz⟩ = ψ₀ ⟨z, hz'⟩ := fun z hz hz' =>
    congrArg (fun φ : doubleRing f →+* K => φ ⟨z, hR.ge hz'⟩) h
  have hc := (doubleChart_of_ε_eq_zero f hf w).2 k
  have m := coord_mem_chartRing (doubleChart f []).2 k
  refine ⟨?_, ?_⟩
  · rcases hc.1 with e | e
    · left
      have e1 : chartRing.coordB (doubleChart f w).2 k = ⟨_, hw.ge m.1⟩ := Subtype.ext e
      rw [e1]
      exact key _ _ m.1
    · right
      have e1 : chartRing.coordB (doubleChart f w).2 k = ⟨_, hw.ge m.2.1⟩ := Subtype.ext e
      rw [e1, key _ _ m.2.1]
      exact HasValue.map_inv_of_mem ψ₀ m.1 m.2.1 (algebraMap_X_ne_zero _)
  · rcases hc.2 with e | e
    · left
      have e1 : chartRing.coordX (doubleChart f w).2 k = ⟨_, hw.ge m.2.2.1⟩ := Subtype.ext e
      rw [e1]
      exact key _ _ m.2.2.1
    · right
      have e1 : chartRing.coordX (doubleChart f w).2 k = ⟨_, hw.ge m.2.2.2⟩ := Subtype.ext e
      rw [e1, key _ _ m.2.2.2]
      exact HasValue.map_inv_of_mem ψ₀ m.2.2.1 m.2.2.2 (algebraMap_X_ne_zero _)

end Zero

section Involution

/-- The exchange matrix of the torus at the end of a walk is the exchange matrix of a feed. -/
theorem exists_rationalFeed_doubleChart (f : Feed I) (w : List I) :
    ∃ g : RationalFeed I, g.ε = (doubleChart f w).1 := by
  induction w with
  | nil => exact ⟨⟨f.ε, fun i => f.d i, fun i => by exact_mod_cast f.d_pos i, f.skew⟩, rfl⟩
  | cons k w ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨mutation g k, ?_⟩
    rw [doubleChart_cons, ← hg]
    ext i j
    simp only [mutation, mutationMatrix, matrixMutation, Matrix.of_apply, id]
    by_cases h : i = k ∨ j = k
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]

/-- The exchange matrices of the tori have zero diagonal. -/
theorem doubleChart_diag (f : Feed I) (w : List I) (k : I) : (doubleChart f w).1 k k = 0 := by
  obtain ⟨g, hg⟩ := exists_rationalFeed_doubleChart f w
  rw [← hg]
  have h := g.skew k k
  have hd := (g.d_pos k).ne'
  have h2 : (g.ε k k : ℚ) / g.d k = 0 := by linarith
  rcases div_eq_zero_iff.1 h2 with h3 | h3
  · exact_mod_cast h3
  · exact absurd h3 hd

variable {K : Type*} [Field K]

/-- The mutation in a direction `k` is an involution: for an exchange matrix `ε` with
`ε k k = 0`, mutating a point for `ε` and then for the mutated matrix gives the point back,
if its coordinates `B_k` and `X_k`, the number `1 + X_k` and the numerator of the new
coordinate `B_k` are not zero. -/
theorem doubleMutation_doubleMutation (ε : Matrix I I ℤ) (k : I) (hε : ε k k = 0)
    (p : (I → K) × (I → K)) (hB : p.1 k ≠ 0) (hX : p.2 k ≠ 0) (hX1 : 1 + p.2 k ≠ 0)
    (hN : ∏ j, p.1 j ^ (-ε k j).toNat + p.2 k * ∏ j, p.1 j ^ (ε k j).toNat ≠ 0) :
    doubleMutation (matrixMutation id ε k) k (doubleMutation ε k p) = p := by
  have hrow : ∀ j, matrixMutation id ε k k j = -ε k j := fun j =>
    matrixMutation_of_eq id ε k k j (Or.inl rfl)
  have hcol : ∀ i, matrixMutation id ε k i k = -ε i k := fun i =>
    matrixMutation_of_eq id ε k i k (Or.inr rfl)
  have hprod1 : ∀ c : K, ∏ j, Function.update p.1 k c j ^ (-matrixMutation id ε k k j).toNat =
      ∏ j, p.1 j ^ (ε k j).toNat := fun c => by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hrow, neg_neg]
    by_cases hj : j = k
    · subst hj
      rw [hε, Int.toNat_zero, pow_zero, pow_zero]
    · rw [Function.update_of_ne hj]
  have hprod2 : ∀ c : K, ∏ j, Function.update p.1 k c j ^ (matrixMutation id ε k k j).toNat =
      ∏ j, p.1 j ^ (-ε k j).toNat := fun c => by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hrow]
    by_cases hj : j = k
    · subst hj
      rw [hε, neg_zero, Int.toNat_zero, pow_zero, pow_zero]
    · rw [Function.update_of_ne hj]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · by_cases hi : i = k
    · subst hi
      rw [doubleMutation_fst_self]
      have e1 : (doubleMutation ε i p).1 = Function.update p.1 i
          ((∏ j, p.1 j ^ (-ε i j).toNat + p.2 i * ∏ j, p.1 j ^ (ε i j).toNat) /
            (p.1 i * (1 + p.2 i))) := rfl
      rw [e1, hprod1, hprod2, Function.update_self, doubleMutation_snd_self]
      have h1 : (1 : K) + (p.2 i)⁻¹ ≠ 0 := one_add_inv_ne_zero hX hX1
      rw [div_eq_iff (mul_ne_zero (div_ne_zero hN (mul_ne_zero hB hX1)) h1)]
      field_simp
      ring
    · rw [doubleMutation_fst_of_ne _ hi, doubleMutation_fst_of_ne _ hi]
  · by_cases hi : i = k
    · subst hi
      rw [doubleMutation_snd_self, doubleMutation_snd_self, inv_inv]
    · rw [doubleMutation_snd_of_ne _ hi, doubleMutation_snd_self, doubleMutation_snd_of_ne _ hi,
        hcol, Int.sign_neg, neg_neg, neg_neg, inv_zpow', mul_assoc]
      by_cases h0 : ε i k = 0
      · rw [h0, neg_zero, zpow_zero, mul_one, mul_one]
      · rw [← zpow_add₀ (one_add_zpow_neg_sign_ne_zero hX hX1 h0), neg_add_cancel, zpow_zero,
          mul_one]

/-- The coordinates of the tori are regular and positive at the point of the torus of the feed
whose coordinates are all `1`: there are a subring `S` of the field of rational functions that
contains the inverse of each of its elements with a nonzero value, and a ring homomorphism
`θ : S → ℚ`, such that the coordinates of the torus at the end of every walk lie in `S` and
have positive values. -/
theorem exists_hasValue_doubleChart_pos (f : Feed I) :
    ∃ (S : Subring (DoubleField I)) (θ : S →+* ℚ),
      (∀ z r, HasValue θ z r → r ≠ 0 → HasValue θ z⁻¹ r⁻¹) ∧ ∀ w : List I,
        ∃ q : (I → ℚ) × (I → ℚ), (∀ i, 0 < q.1 i) ∧ (∀ i, 0 < q.2 i) ∧
          (∀ i, HasValue θ ((doubleChart f w).2.1 i) (q.1 i)) ∧
            ∀ i, HasValue θ ((doubleChart f w).2.2 i) (q.2 i) := by
  obtain ⟨S, θ, hv, hloc⟩ := exists_hasValue_local (K := ℚ) fun _ : I ⊕ I => 1
  have hpos := chartPoint_pos f (p := ((fun _ => 1, fun _ => 1) : (I → ℚ) × (I → ℚ)))
    (fun _ => one_pos) fun _ => one_pos
  refine ⟨S, θ, hloc, fun w => ⟨chartPoint f (fun _ => 1, fun _ => 1) w, (hpos w).1, (hpos w).2,
    hasValue_doubleChart hloc f ((fun _ => 1, fun _ => 1) : (I → ℚ) × (I → ℚ))
      (fun i => hv (Sum.inl i)) (fun i => hv (Sum.inr i)) w
      fun u k _ => ⟨((hpos u).1 k).ne', ((hpos u).2 k).ne',
        (add_pos one_pos ((hpos u).2 k)).ne'⟩⟩⟩

/-- Two successive mutations in the same direction give the torus back: a walk and the walk
obtained from it by removing such a pair of steps at its end have the same torus. -/
theorem doubleChart_cons_cons (f : Feed I) (k : I) (w : List I) :
    doubleChart f (k :: k :: w) = doubleChart f w := by
  obtain ⟨S, θ, hloc, h⟩ := exists_hasValue_doubleChart_pos f
  obtain ⟨q, hq1, hq2, hB, hX⟩ := h w
  rw [doubleChart_cons, doubleChart_cons]
  refine Prod.ext (matrixMutation_matrixMutation id _ k) ?_
  refine doubleMutation_doubleMutation _ k (doubleChart_diag f w k) _
    ((hB k).ne_zero (hq1 k).ne') ((hX k).ne_zero (hq2 k).ne')
    ((HasValue.one.add (hX k)).ne_zero (add_pos one_pos (hq2 k)).ne') ?_
  exact HasValue.ne_zero ((HasValue.prod _ fun j _ => (hB j).pow _).add
    ((hX k).mul (HasValue.prod _ fun j _ => (hB j).pow _)))
    (add_pos (Finset.prod_pos fun j _ => pow_pos (hq1 j) _)
      (mul_pos (hq2 k) (Finset.prod_pos fun j _ => pow_pos (hq1 j) _))).ne'

/-- Every torus is the torus at the end of a walk without backtracking: a walk in which no two
successive steps have the same direction. -/
theorem exists_isChain_doubleChart (f : Feed I) (w : List I) :
    ∃ w' : List I, w'.IsChain (· ≠ ·) ∧ doubleChart f w' = doubleChart f w := by
  induction w with
  | nil => exact ⟨[], List.isChain_nil, rfl⟩
  | cons k w ih =>
    obtain ⟨w', hw', e⟩ := ih
    have e' : doubleChart f (k :: w') = doubleChart f (k :: w) := by
      rw [doubleChart_cons, doubleChart_cons, e]
    cases w' with
    | nil => exact ⟨[k], List.isChain_singleton k, e'⟩
    | cons j u =>
      by_cases hjk : k = j
      · subst hjk
        exact ⟨u, hw'.tail, (doubleChart_cons_cons f k u).symm.trans e'⟩
      · exact ⟨k :: j :: u, List.IsChain.cons_cons hjk hw', e'⟩

/-- The ring of functions of the symplectic double is the intersection of the rings of
functions of the tori at the ends of the walks without backtracking, that is, of the tori
attached to the vertices of the tree of mutations. -/
theorem doubleRing_eq_iInf_isChain (f : Feed I) :
    doubleRing f =
      ⨅ w : {w : List I // w.IsChain (· ≠ ·)}, chartRing (doubleChart f w.1).2 := by
  apply le_antisymm
  · exact le_iInf fun w => iInf_le (fun w : List I => chartRing (doubleChart f w).2) w.1
  · refine le_iInf fun w => ?_
    obtain ⟨w', hw', e⟩ := exists_isChain_doubleChart f w
    rw [← e]
    exact iInf_le (fun w : {w : List I // w.IsChain (· ≠ ·)} => chartRing (doubleChart f w.1).2)
      ⟨w', hw'⟩

end Involution

section ZeroParts

/-- A complex number `z` satisfies `conj z / z = 1` if and only if it is real and not zero. -/
theorem conj_div_self_eq_one_iff {z : ℂ} :
    starRingEnd ℂ z / z = 1 ↔ z ≠ 0 ∧ z.im = 0 := by
  constructor
  · intro h
    have hz : z ≠ 0 := by
      rintro rfl
      rw [div_zero] at h
      exact zero_ne_one h
    exact ⟨hz, Complex.conj_eq_iff_im.1 ((div_eq_one_iff_eq hz).1 h)⟩
  · rintro ⟨hz, h⟩
    rw [Complex.conj_eq_iff_im.2 h, div_self hz]

/-- The inverse of a complex number is real if and only if the number is real. -/
theorem inv_im_eq_zero_iff {z : ℂ} : z⁻¹.im = 0 ↔ z.im = 0 := by
  rw [Complex.inv_im, div_eq_zero_iff, neg_eq_zero, Complex.normSq_eq_zero]
  constructor
  · rintro (h | rfl)
    · exact h
    · rfl
  · exact Or.inl

/-- The unitary part of the symplectic double of a feed with zero exchange matrix, in the torus
of the feed: a point of the torus lies in the unitary part if and only if its coordinates `B_k`
have absolute value `1` and its coordinates `X_k` are real. -/
theorem mem_doubleUnitaryPart_of_ε_eq_zero (f : Feed I) (hf : f.ε = 0)
    (ψ : chartRing (doubleChart f []).2 →+* ℂ) :
    doublePoint f [] ψ ∈ doubleUnitaryPart f ↔
      ∀ k, ‖ψ (chartRing.coordB _ k)‖ = 1 ∧ (ψ (chartRing.coordX _ k)).im = 0 := by
  constructor
  · rintro ⟨w, ψ', hU, e⟩ k
    have hv := chart_values_of_ε_eq_zero f hf w ψ' ψ e.symm k
    obtain ⟨hB, hX⟩ := hU k
    beta_reduce at hB
    simp only [(doubleChart_of_ε_eq_zero f hf w).1, Matrix.zero_apply, zpow_zero,
      Finset.prod_const_one] at hX
    have hX' := (conj_div_self_eq_one_iff.1 hX).2
    refine ⟨?_, ?_⟩
    · rcases hv.1 with e1 | e1
      · rw [← e1]
        exact hB
      · rw [e1, norm_inv, inv_eq_one] at hB
        exact hB
    · rcases hv.2 with e1 | e1
      · rw [← e1]
        exact hX'
      · rw [e1] at hX'
        exact inv_im_eq_zero_iff.1 hX'
  · intro h
    refine ⟨[], ψ, fun k => ⟨(h k).1, ?_⟩, rfl⟩
    have e0 : (doubleChart f []).1 = 0 := hf
    simp only [e0, Matrix.zero_apply, zpow_zero, Finset.prod_const_one]
    exact conj_div_self_eq_one_iff.2 ⟨(base_coord_ne_zero f ψ k).2, (h k).2⟩

/-- The positive part of the symplectic double of a feed with zero exchange matrix, in the
torus of the feed: a real point of the torus lies in the positive part if and only if its
coordinates are positive. -/
theorem mem_positivePart_of_ε_eq_zero (f : Feed I) (hf : f.ε = 0)
    (ψ : chartRing (doubleChart f []).2 →+* ℝ) :
    doublePoint f [] ψ ∈ (doublePositiveUnitaryParts f).1 ↔
      ∀ k, 0 < ψ (chartRing.coordB _ k) ∧ 0 < ψ (chartRing.coordX _ k) := by
  constructor
  · rintro ⟨w, ψ', hP, e⟩ k
    have hv := chart_values_of_ε_eq_zero f hf w ψ' ψ e.symm k
    obtain ⟨hB, hX⟩ := hP k
    refine ⟨?_, ?_⟩
    · rcases hv.1 with e1 | e1
      · rw [← e1]
        exact hB
      · rw [e1] at hB
        exact inv_pos.1 hB
    · rcases hv.2 with e1 | e1
      · rw [← e1]
        exact hX
      · rw [e1] at hX
        exact inv_pos.1 hX
  · intro h
    exact ⟨[], ψ, h, rfl⟩

end ZeroParts

end Cluster.Feed
