/-
The unnormalized Jones polynomials of the cables of a framed link with more and more negative
twists stabilise.
-/
import Canon.Diagram.BlackboardDiagram
import Canon.Khovanov.ColouredHomology.CutCable
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.SublinkCode
import Canon.Lemmas.LinkPoly.JonesParity
import Canon.Lemmas.LinkPoly.ScaledBracket
import Canon.Lemmas.StateSum.Extreme
import Canon.Lemmas.WRT.LinkSumUnique
import Canon.LinkPoly.UnnormalizedJones

/-!
# The limit of the cables of a link with many negative twists

Let `L` be a framed link in `ℝ³` with a colour `n l` on the component `l`, and let `P m` be a
blackboard diagram of `L` with `m` negative twists added to every component.  The unnormalized
Jones polynomial of the parallel cable of `P m` with `n l` copies of the component `l`, with
`m ∑ n l (n l - 1)` added to the exponents, agrees in high degree with one Laurent polynomial when
`m` is large.  Indeed `z ^ n` is `S_n` plus a combination of the `S_e` with `e < n`, a twist
multiplies the bracket of the colour `S_e` by `(-1) ^ e A ^ (e (e + 2))`, and after the writhe is
taken off, the colours below the top are pushed away in degree by every twist.

## Main results

* `Knot.FramedLink.IsotopicB.isotopicB_twist_sub`: framed links isotopic to twists of one link.
* `Diagram.PD.bracketAt_cable_eq_sum_chebyshevS`: the bracket of a cable in Chebyshev colours.
* `Diagram.PD.exists_coeff_unnormalizedJones_cable_eq`: the limit.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot.FramedLink

variable {k : ℕ}

/-- Two framed links of `ℝ³` isotopic to twists of one framed link by `s` and by `t` turns differ
by a twist by `s - t` turns. -/
theorem IsotopicB.isotopicB_twist_sub
    {L G G' : FramedLink (EuclideanSpace ℝ (Fin 3)) k} {s t : Fin k → ℤ}
    (h : G.IsotopicB (L.twist s)) (h' : G'.IsotopicB (L.twist t)) :
    G.IsotopicB (G'.twist (s - t)) := by
  refine isotopic_of_isotopic_toLink_of_linkingIntegral_eq ?_ ?_
  · rw [twist_toLink]
    exact h.toLink.trans h'.toLink.symm
  obtain ⟨ε₁, hε₁, h1⟩ := h.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, h2⟩ := L.exists_pos_forall_linkingIntegral_pushoff_twist s
  obtain ⟨ε₃, hε₃, h3⟩ := L.exists_pos_forall_linkingIntegral_pushoff_twist t
  obtain ⟨ε₄, hε₄, h4⟩ := h'.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₅, hε₅, h5⟩ := G'.exists_pos_forall_linkingIntegral_pushoff_twist (s - t)
  refine ⟨min (min ε₁ ε₂) (min ε₃ (min ε₄ ε₅)), lt_min (lt_min hε₁ hε₂)
    (lt_min hε₃ (lt_min hε₄ hε₅)), fun ε hε hle i => ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3, l4, l5⟩ := hle
  have e1 : linkingIntegral (G.toFun i) (G.pushoff i ε) =
      linkingIntegral (L.toFun i) ((L.twist s).pushoff i ε) := h1 ε hε l1 i
  have e2 := h2 ε hε l2 i
  have e3 := h3 ε hε l3 i
  have e4 : linkingIntegral (G'.toFun i) (G'.pushoff i ε) =
      linkingIntegral (L.toFun i) ((L.twist t).pushoff i ε) := h4 ε hε l4 i
  have e5 := h5 ε hε l5 i
  change linkingIntegral (G.toFun i) (G.pushoff i ε) =
    linkingIntegral (G'.toFun i) ((G'.twist (s - t)).pushoff i ε)
  rw [e5, e1, e2, e4, e3, Pi.sub_apply, Int.cast_sub]
  ring

end Knot.FramedLink

namespace LinkPoly

open Diagram Polynomial

variable {R : Type*} [CommRing R]

/-- The power `X ^ n` is `S_n` plus a combination of the `S_i` with `i < n`. -/
theorem exists_X_pow_eq_sum_chebyshevS (R : Type*) [CommRing R] (n : ℕ) :
    ∃ c : ℕ → R, c n = 1 ∧
      (X : R[X]) ^ n = ∑ i ∈ Finset.range (n + 1), C (c i) * Chebyshev.S R (i : ℤ) := by
  induction n with
  | zero => exact ⟨fun _ => 1, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, he⟩ := ih
    set u : ℕ → R := fun i => if i = 0 then 0 else c (i - 1) with hu
    set v : ℕ → R := fun i => if i + 1 ≤ n then c (i + 1) else 0 with hv
    refine ⟨fun i => u i + v i, by simp [hu, hv, hc], ?_⟩
    have hmul : ∀ i : ℤ, (X : R[X]) * Chebyshev.S R i =
        Chebyshev.S R (i + 1) + Chebyshev.S R (i - 1) := fun i => by
      rw [Chebyshev.S_sub_one]
      ring
    have h1 : ∑ i ∈ Finset.range (n + 1 + 1), C (u i) * Chebyshev.S R (i : ℤ) =
        ∑ i ∈ Finset.range (n + 1), C (c i) * Chebyshev.S R ((i : ℤ) + 1) := by
      rw [Finset.sum_range_succ']
      simp [hu]
    have h2 : ∑ i ∈ Finset.range (n + 1 + 1), C (v i) * Chebyshev.S R (i : ℤ) =
        ∑ i ∈ Finset.range (n + 1), C (c i) * Chebyshev.S R ((i : ℤ) - 1) := by
      rw [Finset.sum_range_succ' (fun i => C (c i) * Chebyshev.S R ((i : ℤ) - 1)) n]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [hv, Nat.cast_zero, zero_sub, Chebyshev.S_neg_one, mul_zero, add_zero,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [if_neg (by omega), if_neg (by omega), map_zero, zero_mul, add_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i hi => by
        rw [if_pos (by have := Finset.mem_range.1 hi; omega)]
    simp only [map_add, add_mul, Finset.sum_add_distrib, h1, h2]
    rw [pow_succ', he, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, hmul, mul_add]

/-- The scaled state sum in `q = -A⁻²` is the Kauffman state sum at `A` times `(-A ^ 3)` to minus
the writhe. -/
theorem unnormalizedJonesAt_eq_mul_bracketAt (A q : Rˣ) (hq : q = -A⁻¹ ^ 2) (D : PD)
    (o : D.Orientation) :
    unnormalizedJonesAt q D o =
      (((-A ^ 3) ^ (-D.writhe o) : Rˣ) : R) * bracketAt A D := by
  classical
  set p := (Finset.univ.filter fun c => D.sign o c = 1).card with hp
  set x := (Finset.univ.filter fun c => D.sign o c = -1).card with hx
  have hfil : (Finset.univ.filter fun c => ¬ D.sign o c = 1) =
      Finset.univ.filter fun c => D.sign o c = -1 := by
    refine Finset.filter_congr fun c _ => ?_
    rcases D.sign_eq_one_or o c with h | h <;> simp [h]
  have hn : D.numCrossings = p + x := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Crossing))
      fun c => D.sign o c = 1
    rw [hfil, Finset.card_univ] at h
    rw [hp, hx, h]
    exact (Fintype.card_fin _).symm
  have hw : D.writhe o = (p : ℤ) - x := by
    rw [PD.writhe, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => D.sign o c = 1),
      hfil, Finset.sum_congr rfl fun c hc => (Finset.mem_filter.1 hc).2,
      Finset.sum_congr rfl fun c hc => (Finset.mem_filter.1 hc).2]
    simp [hp, hx]
    ring
  have hunit : (-A ^ 3) ^ (-D.writhe o) = ((-A ^ 3)⁻¹) ^ p * (-A ^ 3) ^ x := by
    rw [hw, neg_sub, zpow_sub, zpow_natCast, zpow_natCast, inv_pow, mul_comm]
  have hqi : q⁻¹ = -A ^ 2 := by
    rw [hq, inv_neg, inv_pow, inv_inv]
  have key := pow_mul_qSum A q hq D
  have hq' : qBracketAt q D = ((A⁻¹ : Rˣ) : R) ^ D.numCrossings * bracketAt A D := by
    rw [← key, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
    rfl
  rw [unnormalizedJonesAt, hq', hunit, ← hp, ← hx, hn, hqi, hq, inv_neg, ← inv_pow]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg]
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  generalize (A : R) = a at hab ⊢
  generalize ((A⁻¹ : Rˣ) : R) = b at hab ⊢
  have h4 : (-a ^ 2) ^ (2 * x) * b ^ x = a ^ (3 * x) := by
    rw [neg_pow, pow_mul (-1 : R), neg_one_sq, one_pow, one_mul, ← pow_mul,
      show 2 * (2 * x) = 3 * x + x by ring, pow_add, mul_assoc, ← mul_pow, hab, one_pow, mul_one]
  calc (-1) ^ x * (-b ^ 2) ^ p * (-a ^ 2) ^ (2 * x) * (b ^ (p + x) * bracketAt A D)
      = (-1) ^ (x + p) * b ^ (3 * p) * ((-a ^ 2) ^ (2 * x) * b ^ x) * bracketAt A D := by
        rw [neg_pow (b ^ 2)]; ring
    _ = (-1) ^ (x + p) * b ^ (3 * p) * a ^ (3 * x) * bracketAt A D := by rw [h4]
    _ = _ := by rw [neg_pow (b ^ 3), neg_pow (a ^ 3)]; ring

/-- The scaled state sum commutes with maps of rings. -/
theorem map_unnormalizedJonesAt {S : Type*} [CommRing S] (φ : R →+* S) (q : Rˣ) (D : PD)
    (o : D.Orientation) :
    φ (unnormalizedJonesAt q D o) = unnormalizedJonesAt (Units.map (φ : R →* S) q) D o := by
  simp [unnormalizedJonesAt, qBracketAt]

open LaurentPolynomial in
/-- Putting `-A⁻²` for the variable carries the coefficient at `j` to the degree `-2 j`, with the
sign `(-1) ^ j`. -/
theorem coeff_eval₂_neg_inv_sq (A : ℤ[T;T⁻¹]ˣ) (hA : A = (isUnit_T (R := ℤ) 1).unit)
    (f : ℤ[T;T⁻¹]) (j : ℤ) :
    (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-A⁻¹ ^ 2) f).coeff (-2 * j) =
      (((-1 : ℤˣ) ^ j : ℤˣ) : ℤ) * f.coeff j := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]
  | C_mul_T i a =>
    have hz : ((((-A⁻¹ ^ 2 : ℤ[T;T⁻¹]ˣ)) ^ i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        LaurentPolynomial.C ((((-1 : ℤˣ) ^ i : ℤˣ) : ℤ)) * T (-2 * i) := by
      have e : (-A⁻¹ ^ 2 : ℤ[T;T⁻¹]ˣ) =
          Units.map (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]).toMonoidHom (-1) * A ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_two, inv_pow, ← sq]
        refine Units.ext ?_
        simp
      rw [e, mul_zpow, ← map_zpow, ← zpow_mul, hA, Units.val_mul, val_unit_T_zpow, one_mul,
        Units.coe_map]
      rfl
    have e2 : (Int.castRingHom ℤ[T;T⁻¹]) a = LaurentPolynomial.C a := by simp
    rw [eval₂_C_mul_T, hz, e2, ← mul_assoc, ← map_mul, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl, mul_comm]
    · rw [if_neg h, if_neg (by omega), mul_zero]

end LinkPoly

namespace Diagram.PD

open Polynomial StateSum

variable {k : ℕ}

/-- The bracket of a cable is the combination of the multi-brackets in Chebyshev colours given by
the expansions of the powers of `X`. -/
theorem bracketAt_cable_eq_sum_chebyshevS {R : Type*} [CommRing R] [Nontrivial R] (A : Rˣ)
    (P : PD) (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (c : Fin k → ℕ → R)
    (hc : ∀ i, (X : R[X]) ^ n i =
      ∑ j ∈ Finset.range (n i + 1), Polynomial.C (c i j) * Chebyshev.S R (j : ℤ)) :
    LinkPoly.bracketAt A (P.cable fun a => n (e a)) =
      ∑ j ∈ Fintype.piFinset fun i => Finset.range (n i + 1),
        (∏ i, c i (j i)) * LinkPoly.multiBracketAt A P fun a => Chebyshev.S R (j (e a)) := by
  classical
  let Φ : MultilinearMap R (fun _ : P.Component => R[X]) R :=
    { toFun := LinkPoly.multiBracketAt A P
      map_update_add' := fun p i x y => by convert LinkPoly.multiBracketAt_update_add A P p i x y
      map_update_smul' := fun p i r x => by
        rw [smul_eq_mul]
        convert LinkPoly.multiBracketAt_update_smul A P p i r x }
  let Ψ := Φ.domDomCongr e
  rw [← LinkPoly.multiBracketAt_monomial A P fun a => n (e a)]
  have h0 : LinkPoly.multiBracketAt A P (fun a => (X : R[X]) ^ n (e a)) =
      Ψ fun i => ∑ j ∈ Finset.range (n i + 1),
        Polynomial.C (c i j) * Chebyshev.S R (j : ℤ) := by
    simp only [← hc]
    rfl
  rw [h0, Ψ.map_sum_finset]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.C_mul']
  rw [Ψ.map_smul_univ (fun i => c i (j i)) fun i => Chebyshev.S R (j i : ℤ)]
  rfl

open LaurentPolynomial in
/-- **The cables of a link with many negative twists have a limit.**  If `P m` is a blackboard
diagram of `L` twisted `-m` times on every component, then for every bound `M` and every large
`m` the unnormalized Jones polynomial of the cable of `P m` with `n l` parallel copies of the
component `l`, moved up by `m ∑ n l (n l - 1)`, has from the degree `M` on the coefficients of
one Laurent polynomial. -/
theorem exists_coeff_unnormalizedJones_cable_eq
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) (n : Fin k → ℕ) (P : ℕ → PD)
    (o : ∀ m, (P m).Orientation) (e : ∀ m, (P m).Component ≃ Fin k)
    (hP : ∀ m, (P m).IsBlackboardDiagramOf (o m) (L.twist fun _ => -(m : ℤ)) (e m))
    (oE : ∀ m, ((P m).cable (colourMult (e m) n)).Orientation)
    (hoE : ∀ m x, (oE m).out x =
      (o m).out (((P m).cableTriple (colourMult (e m) n) x.1).1, x.2)) :
    ∃ p : ℤ[T;T⁻¹], ∀ M : ℤ, ∃ K : ℕ, ∀ m ≥ K, ∀ q ≥ M,
      (LinkPoly.unnormalizedJones ((P m).cable (colourMult (e m) n)) (oE m)).coeff
          (q - m * ∑ l, (n l : ℤ) * ((n l : ℤ) - 1)) = p.coeff q := by
  classical
  choose G D comp par hLG hB hM he using hP
  -- the twist relations between the diagrams and the first one
  have hD : ∀ m, (D m).IsProjectionOf (G m).toLink := fun m => (hB m).1
  set H : ∀ m, Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k :=
    fun m => horizontalFramed (G m).toLink (hD m).deriv_horizontal with hH
  have hHL : ∀ m, (H m).IsotopicB (L.twist fun _ => -(m : ℤ)) := fun m =>
    ((hD m).isotopic_horizontalFramed (hB m).2).symm.trans (hLG m).symm
  have hHH : ∀ m, (H m).IsotopicB ((H 0).twist fun _ => -(m : ℤ)) := fun m => by
    have h := (hHL m).isotopicB_twist_sub (hHL 0)
    have e0 : ((fun _ => -(m : ℤ)) - fun _ : Fin k => -((0 : ℕ) : ℤ)) = fun _ => -(m : ℤ) :=
      funext fun _ => by simp
    rwa [e0] at h
  set lk : ℕ → Fin k → Fin k → ℤ :=
    fun m a b => (P m).linking (o m) ((e m).symm a) ((e m).symm b) with hlk
  have hlkrel : ∀ m a b, lk m a b = lk 0 a b - if a = b then (m : ℤ) else 0 := by
    intro m a b
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      simp only [hlk]
      have hh : ∀ (m' : ℕ) i t, (H m').framing i t 2 = 0 ∧
          inner ℝ ((H m').framing i t) (deriv ((H m').toFun i) t) = 0 :=
        fun m' i t => ⟨rfl, inner_leftNormal_self _⟩
      obtain ⟨ε₁, hε₁, h1⟩ := (hD m).exists_pos_linkingIntegral_pushoff_eq (K := H m) (hh m) a
      obtain ⟨ε₂, hε₂, h2⟩ := (hD 0).exists_pos_linkingIntegral_pushoff_eq (K := H 0) (hh 0) a
      obtain ⟨ε₃, hε₃, h3⟩ := (hHH m).exists_pos_forall_linkingIntegral_pushoff_eq
      obtain ⟨ε₄, hε₄, h4⟩ := (H 0).exists_pos_forall_linkingIntegral_pushoff_twist
        fun _ => -(m : ℤ)
      set ε := min (min ε₁ ε₂) (min ε₃ ε₄) with hε
      have hε0 : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
      have e1 := h1 ε hε0 ((min_le_left _ _).trans (min_le_left _ _))
      have e2 := h2 ε hε0 ((min_le_left _ _).trans (min_le_right _ _))
      have e3 : Knot.linkingIntegral ((H m).toFun a) ((H m).pushoff a ε) =
          Knot.linkingIntegral ((H 0).toFun a)
            (((H 0).twist fun _ => -(m : ℤ)).pushoff a ε) :=
        h3 ε hε0 ((min_le_right _ _).trans (min_le_left _ _)) a
      have e4 := h4 ε hε0 ((min_le_right _ _).trans (min_le_right _ _)) a
      rw [e3, e4, e2, ← (hM 0).linking_symm_self (e 0) (he 0) a,
        ← (hM m).linking_symm_self (e m) (he m) a] at e1
      have e5 : (4 * Real.pi) * (((P 0).linking (o 0) ((e 0).symm a) ((e 0).symm a) : ℝ) - m) =
          (4 * Real.pi) * ((P m).linking (o m) ((e m).symm a) ((e m).symm a) : ℝ) := by
        rw [← e1]; push_cast; ring
      have := mul_left_cancel₀ (by positivity) e5
      exact_mod_cast this.symm
    · rw [if_neg hab, sub_zero]
      simp only [hlk]
      rw [(hM m).linking_eq (hD m) (e m) (he m) ((e m).symm.injective.ne hab),
        (hM 0).linking_eq (hD 0) (e 0) (he 0) ((e 0).symm.injective.ne hab)]
      simp only [Equiv.apply_symm_apply]
      exact (hHH m).toLink.linkingNumber_eq a b
  obtain ⟨A, hA⟩ : ∃ A : ℤ[T;T⁻¹]ˣ, A = (isUnit_T (R := ℤ) 1).unit := ⟨_, rfl⟩
  -- the colours
  set Mb : (Fin k → ℕ) → ℕ → ℤ[T;T⁻¹] := fun j m => LinkPoly.multiBracketAt A (P m)
    fun a => Chebyshev.S ℤ[T;T⁻¹] (j (e m a)) with hMb
  have hMbrel : ∀ j m, Mb j m =
      ((∏ i, WRT.twistFactor A (j i) ^ (-(m : ℤ)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * Mb j 0 := by
    intro j m
    obtain ⟨w₀, hw₀, hf₀⟩ := (H 0).exists_pos_isBandFamily
    obtain ⟨w₁, hw₁, hf₁⟩ := ((H 0).twist fun _ => -(m : ℤ)).exists_pos_isBandFamily
    obtain ⟨w₂, hw₂, hf₂⟩ := (H m).exists_pos_isBandFamily
    simp only [hMb]
    rw [← Skein.bracket_thread_horizontalFramed A (hM m) (he m) (hD m)
        (fun i => Chebyshev.S ℤ[T;T⁻¹] (j i)) hw₂ (hf₂ w₂ hw₂ le_rfl),
      ← Skein.bracket_thread_horizontalFramed A (hM 0) (he 0) (hD 0)
        (fun i => Chebyshev.S ℤ[T;T⁻¹] (j i)) hw₀ (hf₀ w₀ hw₀ le_rfl),
      (hHH m).thread_bandOfWidth_eq _ A hw₂ hw₁ (hf₂ w₂ hw₂ le_rfl) (hf₁ w₁ hw₁ le_rfl),
      Skein.bracket_thread_twist_chebyshevS hA (H 0) _ j hw₀ (hf₀ w₀ hw₀ le_rfl) hw₁
        (hf₁ w₁ hw₁ le_rfl)]
    rfl
  -- the expansion of the powers
  choose c hctop hcexp using fun i => LinkPoly.exists_X_pow_eq_sum_chebyshevS ℤ[T;T⁻¹] (n i)
  set S := Fintype.piFinset fun i => Finset.range (n i + 1) with hS
  -- the writhes of the cables
  set W : ℤ := ∑ a, ∑ b, (n a : ℤ) * n b * lk 0 a b with hW
  have hwr : ∀ m, ((P m).cable (colourMult (e m) n)).writhe (oE m) =
      W - m * ∑ i, (n i : ℤ) * n i := by
    intro m
    rw [writhe_cable_eq_sum_linking (o m) (oE m) (hoE m)]
    have h1 : ∑ a, ∑ b, (colourMult (e m) n a : ℤ) * colourMult (e m) n b *
        (P m).linking (o m) a b = ∑ a, ∑ b, (n a : ℤ) * n b * lk m a b := by
      refine Fintype.sum_equiv (e m) _ _ fun a => Fintype.sum_equiv (e m) _ _ fun b => ?_
      simp [hlk]
    rw [h1, hW]
    simp only [hlkrel m, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  -- the terms
  set Q : (Fin k → ℕ) → ℤ[T;T⁻¹] :=
    fun j => (((-A ^ 3) ^ (-W) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * ((∏ i, c i (j i)) * Mb j 0) with hQ
  set d : (Fin k → ℕ) → ℤ :=
    fun j => ∑ i, (3 * ((n i : ℤ) * n i) - (j i : ℤ) * ((j i : ℤ) + 2)) with hd
  set ς : (Fin k → ℕ) → ℤˣ := fun j => ∏ i, (-1) ^ (n i * n i + j i) with hς
  set N : ℤ := ∑ l, (n l : ℤ) * ((n l : ℤ) - 1) with hN
  have hsum : ∀ m : ℕ,
      LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-A⁻¹ ^ 2)
          (LinkPoly.unnormalizedJones ((P m).cable (colourMult (e m) n)) (oE m)) =
        ∑ j ∈ S, T ((m : ℤ) * d j) *
          (LaurentPolynomial.C (((ς j) ^ (m : ℤ) : ℤˣ) : ℤ) * Q j) := by
    intro m
    have hu : Units.map ((LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-A⁻¹ ^ 2) :
        ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit =
        -A⁻¹ ^ 2 := by
      refine Units.ext ?_
      rw [Units.coe_map, IsUnit.unit_spec]
      simp
    rw [LinkPoly.unnormalizedJones, LinkPoly.map_unnormalizedJonesAt, hu,
      LinkPoly.unnormalizedJonesAt_eq_mul_bracketAt A _ rfl, hwr m,
      bracketAt_cable_eq_sum_chebyshevS A (P m) (e m) n c hcexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hunit : (-A ^ 3) ^ (-(W - m * ∑ i, (n i : ℤ) * n i)) *
          ∏ i, WRT.twistFactor A (j i) ^ (-(m : ℤ)) =
        A ^ ((m : ℤ) * d j) *
          Units.map (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]).toMonoidHom ((ς j) ^ (m : ℤ)) *
            (-A ^ 3) ^ (-W) := by
      set z : ℤ[T;T⁻¹]ˣ := Units.map (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]).toMonoidHom (-1)
        with hz
      have hneg : (-1 : ℤ[T;T⁻¹]ˣ) = z := Units.ext (by simp [hz])
      have h3 : -A ^ 3 = z * A ^ (3 : ℤ) := by
        rw [← hneg, neg_one_mul, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
      have hμ : ∀ i, WRT.twistFactor A i = z ^ (i : ℤ) * A ^ ((i : ℤ) * ((i : ℤ) + 2)) := by
        intro i
        rw [WRT.twistFactor, hneg, zpow_natCast,
          show (i : ℤ) * ((i : ℤ) + 2) = ((i * (i + 2) : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      have hzinv : z⁻¹ = z := Units.ext (by simp [hz])
      simp only [hμ, hς, map_zpow, map_prod, map_pow, ← hz]
      rw [neg_sub, zpow_sub, zpow_neg, h3, mul_comm _ ((z * A ^ (3 : ℤ)) ^ W)⁻¹, mul_assoc,
        mul_comm _ ((z * A ^ (3 : ℤ)) ^ W)⁻¹]
      congr 1
      have hzs : ∀ (a : ℤ[T;T⁻¹]ˣ) (f : Fin k → ℤ), a ^ (∑ i, f i) = ∏ i, a ^ f i := by
        intro a f
        refine Finset.induction_on (Finset.univ : Finset (Fin k)) (by simp) fun i s his ih => ?_
        rw [Finset.sum_insert his, Finset.prod_insert his, zpow_add, ih]
      rw [hd, ← Finset.prod_zpow, Finset.mul_sum, Finset.mul_sum, hzs, hzs,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast z (n i * n i + j i), mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul,
        ← zpow_mul, ← zpow_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add, mul_comm]
      congr 1
      · congr 1; ring
      · have e1 : ∀ a : ℤ, z ^ a = z ^ (-a) := fun a => by rw [zpow_neg, ← inv_zpow, hzinv]
        rw [show ((n i * n i + j i : ℕ) : ℤ) * (m : ℤ) =
            (m : ℤ) * ((n i : ℤ) * n i) + (m : ℤ) * j i by push_cast; ring,
          zpow_add, zpow_add, e1 ((m : ℤ) * j i)]
        congr 2
        ring
    have hAz : ∀ z : ℤ, ((A ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T z := fun z => by
      rw [hA, LinkPoly.val_unit_T_zpow, one_mul]
    have h4 := congrArg (fun u : ℤ[T;T⁻¹]ˣ => (u : ℤ[T;T⁻¹])) hunit
    simp only [Units.val_mul, hAz, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe] at h4
    calc (((-A ^ 3) ^ (-(W - m * ∑ i, (n i : ℤ) * n i)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          ((∏ i, c i (j i)) * Mb j m)
        = (((-A ^ 3) ^ (-(W - m * ∑ i, (n i : ℤ) * n i)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
            ((∏ i, WRT.twistFactor A (j i) ^ (-(m : ℤ)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
              ((∏ i, c i (j i)) * Mb j 0) := by rw [hMbrel j m]; ring
      _ = _ := by rw [h4, hQ]; ring
  -- the top colour
  have htop : n ∈ S := Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_self _)
  have hdtop : d n = 2 * N := by
    rw [hd, hN, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hςtop : ς n = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    exact Even.neg_one_pow (by simp [Nat.even_add, Nat.even_mul])
  have hgap : ∀ j ∈ S, j ≠ n → 1 ≤ d j - 2 * N := by
    intro j hj hne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
    rw [← hdtop, hd, ← Finset.sum_sub_distrib]
    have hle : ∀ i, (j i : ℤ) ≤ n i := fun i => by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hj i))
    have hlt : (j i₀ : ℤ) + 1 ≤ n i₀ := by
      have := hle i₀
      omega
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ i₀))
    · nlinarith [Int.natCast_nonneg (j i₀)]
    · nlinarith [hle i, Int.natCast_nonneg (j i)]
  set p : ℤ[T;T⁻¹] := LaurentPolynomial.invert
    (AddMonoidAlgebra.ofCoeff ((Q n).coeff.comapDomain (fun x : ℤ => 2 * x)
      (fun x _ y _ h => mul_left_cancel₀ (two_ne_zero' ℤ) h))) with hp
  set p' : ℤ[T;T⁻¹] := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset p.coeff.support (fun q => (((-1 : ℤˣ) ^ q : ℤˣ) : ℤ) * p.coeff q)
      fun q hq => Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hq)) with hp'
  refine ⟨p', fun M => ?_⟩
  set B : ℕ := S.sup fun j => (Q j).coeff.support.sup fun x => x.natAbs with hB'
  refine ⟨(-2 * M + B + 1).toNat, fun m hm q hq => ?_⟩
  have hmB : -2 * M + B + 1 ≤ (m : ℤ) := le_trans (Int.self_le_toNat _) (by exact_mod_cast hm)
  have key := LinkPoly.coeff_eval₂_neg_inv_sq A hA
    (LinkPoly.unnormalizedJones ((P m).cable (colourMult (e m) n)) (oE m)) (q - m * N)
  rw [hsum m, AddMonoidAlgebra.coeff_sum, Finset.sum_apply'] at key
  rw [Finset.sum_eq_single n] at key
  · rw [coeff_T_mul, hdtop, hςtop, one_zpow, Units.val_one, map_one, one_mul,
      show -2 * (q - m * N) - (m : ℤ) * (2 * N) = -2 * q by ring] at key
    have hev : Even ((m : ℤ) * N) := by
      refine Even.mul_left (Finset.even_sum _ fun i _ => ?_) _
      exact Int.even_mul_pred_self _
    have hsgn : ((-1 : ℤˣ) ^ (q - m * N) : ℤˣ) = (-1) ^ q := by
      obtain ⟨r, hr⟩ := hev
      rw [zpow_sub, hr, ← two_mul, zpow_mul, show ((-1 : ℤˣ)) ^ (2 : ℤ) = 1 from rfl, one_zpow,
        inv_one, mul_one]
    rw [hsgn] at key
    have hp1 : p.coeff q = (Q n).coeff (-2 * q) := by
      simp only [hp, LaurentPolynomial.invert_apply]
      change (Q n).coeff (2 * -q) = (Q n).coeff (-2 * q)
      congr 1
      ring
    simp only [hp', AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply, hp1]
    rw [key, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  · intro j hj hne
    rw [coeff_T_mul, ← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply]
    suffices h0 : (Q j).coeff (-2 * (q - m * N) - m * d j) = 0 by rw [h0, smul_zero]
    by_contra hne0
    have hmem := Finsupp.mem_support_iff.2 hne0
    have hb : ((-2 * (q - m * N) - m * d j).natAbs : ℤ) ≤ B := by
      exact_mod_cast le_trans (Finset.le_sup (f := fun x : ℤ => x.natAbs) hmem)
        (Finset.le_sup (f := fun j => (Q j).coeff.support.sup fun x : ℤ => x.natAbs) hj)
    have hg := hgap j hj hne
    have hmg : (m : ℤ) * 1 ≤ (m : ℤ) * (d j - 2 * N) :=
      mul_le_mul_of_nonneg_left hg (Int.natCast_nonneg m)
    have : -2 * (q - m * N) - (m : ℤ) * d j = -2 * q - (m : ℤ) * (d j - 2 * N) := by ring
    omega
  · exact fun h => absurd htop h

end Diagram.PD
