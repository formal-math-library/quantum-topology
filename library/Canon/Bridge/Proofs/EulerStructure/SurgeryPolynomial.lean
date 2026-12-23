/-
The parity of the exponents of the Alexander–Conway function and the polynomial of a charge.
-/
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorresRelation

/-!
# The polynomial of a charge

A shift of one variable of the Alexander–Conway function by `π i` multiplies it by the parity of
one plus the linking of that component with the others.  So, times the monomial of integers of
that parity, it is a Laurent polynomial in the squares of the variables; for a knot, after the
factor `t ^ 2 - 1`.

* `Canon.BraidGroup.IsLabelledClosure.odd_card_add_framingNumber`: the strands of one component
  and its writhe.
* `Canon.squaresHom_castExponents`: evaluation of integral exponents.
* `Canon.Link.IsAlexanderConwayFunction.apply_add_single`: the shift of one variable.
* `Canon.Link.IsAlexanderConwayFunction.exists_laurent_eq`: the polynomial.
-/

noncomputable section

open Complex AddMonoidAlgebra
open scoped Real

namespace Canon

open BraidGroup BraidWord CableFormula

/-- The strands of one component of a labelled closure and its framing number have an odd sum. -/
theorem BraidGroup.IsLabelledClosure.odd_card_add_framingNumber {n : ℕ} {w : BraidWord n}
    {F : SpatialFramedLink} {c : Fin n → Fin F.numComponents}
    (h : IsLabelledClosure (ofWord w) F c) (j : Fin F.numComponents) :
    Odd (((Finset.univ.filter fun p => c p = j).card : ℤ) + F.framingNumber j) := by
  classical
  let K : SpatialFramedLink := ⟨⟨1, fun _ => F.curve j, fun _ => F.smooth j, fun _ => F.periodic j,
    fun _ => F.deriv_ne_zero j, fun _ _ s t e => ⟨Subsingleton.elim _ _, (F.eq_imp j j s t e).2⟩⟩,
    fun _ => F.framing j, fun _ => F.isFraming j⟩
  obtain ⟨w', -, cV, hV, -⟩ := h.exists_deletion K (ι := fun _ => j)
    (fun a b _ => Subsingleton.elim (α := Fin 1) a b) (fun _ => rfl) (fun _ => rfl)
    (fun p => if c p = j then 1 else 0) (fun p => by split_ifs <;> simp)
    (fun p => by
      rw [Set.range_const]
      split_ifs with hp <;> simp [hp])
  have key : ∀ {N : ℕ} (V : BraidWord N) (cV : Fin N → Fin K.numComponents),
      IsLabelledClosure (ofWord V) K cV → N ≠ 0 → Odd ((N : ℤ) + K.framingNumber 0) := by
    intro N V cV hV hN
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have h1 : (-1 : ℂ) ^ (k + 1 + V.length) = -1 := hV.neg_one_pow_strands.trans (pow_one _)
    have hodd : Odd (k + 1 + V.length) := (Nat.even_or_odd _).resolve_left fun he => by
      rw [he.neg_one_pow] at h1
      norm_num at h1
    have hone : ((fun i : Fin K.numComponents => if i = 0 then (1 : ℤ) else 0) ∘ cV) =
        fun _ => 1 := funext fun p => if_pos (Subsingleton.elim (α := Fin 1) _ _)
    have hf : ((K.framingNumber 0 : ℤ) : ZMod 2) = (V.length : ZMod 2) := by
      rw [hV.framingNumber_eq_crossingLabelSum, hone, crossingLabelSum_eq_sum, Int.cast_sum]
      rw [Finset.sum_congr rfl fun c _ => show ((((if (V.get c).2 then (1 : ℤ) else -1) •
        ((1 : ℤ) * 1) : ℤ)) : ZMod 2) = 1 by split_ifs <;> simp]
      simp
    refine ZMod.intCast_eq_one_iff_odd.1 ?_
    push_cast
    rw [hf]
    exact_mod_cast ZMod.natCast_eq_one_iff_odd.2 hodd
  have hsum : ∑ p, (if c p = j then 1 else 0) = (Finset.univ.filter fun p => c p = j).card :=
    (Finset.card_filter _ _).symm
  rw [← hsum]
  refine key _ cV hV ?_
  rw [hsum]
  obtain ⟨p, hp⟩ := h.surjective j
  exact Finset.card_ne_zero.2 ⟨p, by simp [hp]⟩

/-- The value of a Laurent polynomial at the squares of the variables is the sum over its
terms. -/
theorem squaresHom_castExponents {m : ℕ} (s : Fin m → ℂ)
    (P : AddMonoidAlgebra ℤ (Fin m → ℤ)) :
    squaresHom s (castExponents P) =
      P.coeff.sum fun v c => (c : ℂ) * exp (2 * ∑ j, (v j : ℂ) * s j) := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P P' hP hP' =>
    rw [map_add, map_add, hP, hP', AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]
  | single v c =>
    rw [castExponents_single, squaresHom_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    simp

namespace Link.IsAlexanderConwayFunction

variable {L : Link} {f : (Fin L.numComponents → ℂ) → ℂ}

/-- A shift of the variable of the component `j` by `π i`. -/
theorem apply_add_single (hf : L.IsAlexanderConwayFunction f) (j : Fin L.numComponents) (k : ℤ)
    (hk : (2 : ℤ) ∣ k + 1 + ∑ l, if h : j = l then 0 else L.linkingNumber h)
    {u : Fin L.numComponents → ℂ} (hu : ∀ i, exp (2 * u i) ≠ 1) :
    exp (k * (π * I)) * f (u + Pi.single j (π * I)) = f u := by
  classical
  obtain ⟨L₁, hiso, hg⟩ := L.exists_isIsotopic_isGeneric
  obtain ⟨⟨L', φ, hφ⟩, rfl, -⟩ :=
    (L₁.blackboard hg.immersed).exists_isIsotopic_toLink_eq hiso.symm
  obtain ⟨N, β, c, hc⟩ := BraidGroup.exists_isLabelledClosure ⟨L', φ, hφ⟩
  obtain ⟨w, rfl⟩ := BraidGroup.ofWord_surjective β
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
    obtain ⟨p, -⟩ := hc.surjective ⟨0, Nat.pos_of_ne_zero hf.1.1⟩
    exact ⟨N - 1, by have := p.isLt; omega⟩
  let F : SpatialFramedLink := ⟨L', φ, hφ⟩
  have hc' : IsLabelledClosure (ofWord w) F c := hc
  set u' := u + Pi.single j ((π : ℂ) * I) with hu'
  have hne : ∀ x : ℂ, exp (2 * x) ≠ 1 → exp x ≠ exp (-x) := fun x hx e => hx (by
    rw [two_mul, exp_add]
    nth_rewrite 1 [e]
    rw [← exp_add, neg_add_cancel, exp_zero])
  have hsq : ∀ i, exp (2 * u' i) = exp (2 * u i) := fun i => by
    rw [hu', Pi.add_apply, mul_add, exp_add, Pi.single_apply]
    split_ifs with hi
    · rw [show (2 : ℂ) * (π * I) = 2 * π * I by ring, exp_two_pi_mul_I, mul_one]
    · rw [mul_zero, exp_zero, mul_one]
  have e0 := hf.2 φ hφ n w c hc u (hne _ (hu _))
  have e1 := hf.2 φ hφ n w c hc u' (hne _ (by rw [hsq]; exact hu _))
  -- the crossing sum is linear in the colours
  have hsymm : ∀ a b, F.linkingMatrix a b = F.linkingMatrix b a := fun a b => by
    by_cases h : a = b
    · rw [h]
    · simp only [SpatialFramedLink.linkingMatrix, dif_neg h, dif_neg (Ne.symm h),
        Link.linkingNumber]
      exact linkingNumber_comm (L'.areDisjointLoops (Ne.symm h))
  have hcs : ∀ v : Fin L'.numComponents → ℂ, crossingSum w (v ∘ c) =
      ∑ a, v a * ((∑ b, F.linkingMatrix a b : ℤ) : ℂ) := fun v => by
    rw [crossingSum_eq_crossingLabelSum, hc'.crossingLabelSum_eq (fun x y => by ring) v]
    simp only [zsmul_eq_mul, Int.cast_sum, Finset.mul_sum, add_div, mul_add,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => (F.linkingMatrix a b : ℂ) * (v b / 2)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsymm b a]
    ring
  have hrow : ∑ b, F.linkingMatrix j b =
      F.framingNumber j + ∑ l, if h : j = l then 0 else L'.linkingNumber h := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), dif_pos rfl, zero_add]
    refine congrArg₂ (· + ·) (dif_pos rfl) (Finset.sum_congr rfl fun l hl => ?_)
    rw [SpatialFramedLink.linkingMatrix, dif_neg (Finset.ne_of_mem_erase hl).symm,
      dif_neg (Finset.ne_of_mem_erase hl).symm]
  -- the strands of the component
  let δ : ℤ := if c (Fin.last n) = j then 1 else 0
  let A : ℤ := (Finset.univ.filter fun p => c p = j).card
  have hcount : (∑ p : Fin n, (u' (c p.castSucc) - u (c p.castSucc))) =
      ((A - δ : ℤ) : ℂ) * (π * I) := by
    have h : ∀ p, u' (c p) - u (c p) = ((if c p = j then 1 else 0 : ℤ) : ℂ) * (π * I) := fun p => by
      by_cases hp : c p = j <;> simp [hu', hp]
    simp only [h, ← Finset.sum_mul, ← Int.cast_sum]
    congr 2
    have hA : A = ∑ p, if c p = j then 1 else 0 := by simp [A]
    rw [hA, Fin.sum_univ_castSucc]
    simp [δ]
  set X := ∑ p : Fin n, u (c p.castSucc) - crossingSum w (u ∘ c) with hX
  set m₀ : ℤ := A - δ - ∑ b, F.linkingMatrix j b
  have hX' : ∑ p : Fin n, u' (c p.castSucc) - crossingSum w (u' ∘ c) = X + m₀ * (π * I) := by
    have hcs' : crossingSum w (u' ∘ c) = crossingSum w (u ∘ c) +
        ((∑ b, F.linkingMatrix j b : ℤ) : ℂ) * (π * I) := by
      simp only [hcs, hu', Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [hcs', hX, Int.cast_sub (A - δ), sub_mul, ← hcount, Finset.sum_sub_distrib]
    ring
  have hd : exp (u' (c (Fin.last n))) - exp (-u' (c (Fin.last n))) = exp (δ * (π * I)) *
      (exp (u (c (Fin.last n))) - exp (-u (c (Fin.last n)))) := by
    by_cases hq : c (Fin.last n) = j
    · have hq' : u' (c (Fin.last n)) = u (c (Fin.last n)) + π * I := by simp [hu', hq]
      rw [hq', neg_add, exp_add, exp_add, exp_neg (π * I), exp_pi_mul_I]
      simp [δ, hq, exp_pi_mul_I]
      ring
    · simp [δ, hu', hq]
  have hT : (fun p => Units.mk0 (exp (2 * (u' ∘ c) p)) (exp_ne_zero _)) =
      fun p => Units.mk0 (exp (2 * (u ∘ c) p)) (exp_ne_zero _) :=
    funext fun p => Units.ext (hsq (c p))
  rw [BraidWord.potentialNumerator] at e0 e1
  simp only [Function.comp_apply] at e0 e1 hT
  rw [hd, hX', hT, exp_add] at e1
  rw [← hX] at e0
  have hpar : exp ((k + m₀ + δ : ℤ) * ((π : ℂ) * I)) = 1 := by
    obtain ⟨a, ha⟩ : (2 : ℤ) ∣ k + m₀ + δ := by
      obtain ⟨b, hb⟩ := hk
      obtain ⟨d, hd'⟩ := hc'.odd_card_add_framingNumber j
      exact ⟨b + d - F.framingNumber j - ∑ l, if h : j = l then 0 else L'.linkingNumber h, by
        simp only [m₀, A, hrow]
        linear_combination hb + hd'⟩
    rw [ha]
    push_cast
    rw [show (2 : ℂ) * a * (π * I) = a * (2 * π * I) by ring, exp_int_mul, exp_two_pi_mul_I,
      one_zpow]
  have hδ : exp ((δ : ℂ) * (π * I)) * exp (δ * (π * I)) = 1 := by
    by_cases hq : c (Fin.last n) = j <;> simp [δ, hq, exp_pi_mul_I]
  push_cast at hpar
  rw [add_mul, add_mul, exp_add, exp_add] at hpar
  refine mul_right_cancel₀ (sub_ne_zero.2 (hne _ (hu (c (Fin.last n))))) ?_
  linear_combination (exp (k * (π * I)) * exp (δ * (π * I))) * e1 +
    (f u * (exp (u (c (Fin.last n))) - exp (-u (c (Fin.last n))))) * hpar -
    (exp (k * (π * I)) * f u' * (exp (u (c (Fin.last n))) - exp (-u (c (Fin.last n))))) * hδ -
    (exp (k * (π * I)) * exp (δ * (π * I)) * exp (m₀ * (π * I))) * e0

/-- **The polynomial of a charge.**  For integers `k j` of the parity of one plus the linking of
the component `j` with the others, the monomial of `k` times the function, for a knot times
`t ^ 2 - 1`, is a Laurent polynomial in the squares of the variables. -/
theorem exists_laurent_eq (hf : L.IsAlexanderConwayFunction f) (k : Fin L.numComponents → ℤ)
    (hk : ∀ j, (2 : ℤ) ∣ k j + 1 + ∑ l, if h : j = l then 0 else L.linkingNumber h) :
    ∃ Q : AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ),
      ∀ s : Fin L.numComponents → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
        (if L.numComponents = 1 then ∏ j, (exp (2 * s j) - 1) else 1) *
            ((∏ j, exp ((k j : ℂ) * s j)) * f s) =
          Q.coeff.sum fun v c => (c : ℂ) * exp (2 * ∑ j, (v j : ℂ) * s j) := by
  classical
  obtain ⟨-, p, hp, -, rfl⟩ := id hf.1
  obtain ⟨-, -, -, ⟨Δ, κ, -, rfl⟩, -⟩ := hp
  let t : Fin L.numComponents → ℤ := fun j => k j + κ j + if L.numComponents = 1 then 1 else 0
  have hval : ∀ s : Fin L.numComponents → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
      (if L.numComponents = 1 then ∏ j, (exp (2 * s j) - 1) else 1) *
        ((∏ j, exp ((k j : ℂ) * s j)) *
        alexanderConwayValue (single (fun i => (κ i : ℚ) / 2) 1 * rationalExponents Δ) s) =
      exp (∑ j, (t j : ℂ) * s j) * squaresHom s (castExponents Δ) := fun s hs => by
    have hκ : 2 * ∑ j, (((κ j : ℚ) / 2 : ℚ) : ℂ) * s j = ∑ j, (κ j : ℂ) * s j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [alexanderConwayValue, ← squaresHom_apply, map_mul, squaresHom_single,
      show rationalExponents Δ = castExponents Δ from rfl, ← exp_sum, hκ]
    have hsum : ∑ j, (t j : ℂ) * s j = (∑ j, (k j : ℂ) * s j) + (∑ j, (κ j : ℂ) * s j) +
        ∑ j, (if L.numComponents = 1 then 1 else 0 : ℂ) * s j := by
      simp only [t, Int.cast_add, apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero,
        add_mul, Finset.sum_add_distrib]
    rw [hsum, exp_add, exp_add]
    split_ifs with hm
    · have h2 : ∀ j, exp (2 * s j) - 1 = exp (1 * s j) * (exp (s j) - exp (-s j)) := fun j => by
        rw [one_mul, mul_sub, ← exp_add, ← exp_add, add_neg_cancel, exp_zero, two_mul]
      have hden : (∏ j, (exp (s j) - exp (-s j))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.2 fun j _ h => hs j ?_
        rw [← sub_eq_zero, h2, h, mul_zero]
      rw [Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_mul_distrib, ← exp_sum]
      field_simp
    · simp
      ring
  by_cases h0 : ∀ s : Fin L.numComponents → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
      squaresHom s (castExponents Δ) = 0
  · exact ⟨0, fun s hs => by rw [hval s hs, h0 s hs]; simp⟩
  push Not at h0
  obtain ⟨s₀, hs₀, hΔ⟩ := h0
  have heven : ∀ j, ∃ b : ℤ, t j = 2 * b := fun j => by
    set s₁ := s₀ + Pi.single j ((π : ℂ) * I) with hs₁
    have hsq : ∀ i, exp (2 * s₁ i) = exp (2 * s₀ i) := fun i => by
      rw [hs₁, Pi.add_apply, mul_add, exp_add, Pi.single_apply]
      split_ifs with hi
      · rw [show (2 : ℂ) * (π * I) = 2 * π * I by ring, exp_two_pi_mul_I, mul_one]
      · rw [mul_zero, exp_zero, mul_one]
    have hlin : ∀ z : Fin L.numComponents → ℤ, exp (∑ i, (z i : ℂ) * s₁ i) =
        exp (∑ i, (z i : ℂ) * s₀ i) * exp (z j * (π * I)) := fun z => by
      rw [← exp_add]
      simp [hs₁, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite]
    have hΔ₁ : squaresHom s₁ (castExponents Δ) = squaresHom s₀ (castExponents Δ) := by
      rw [squaresHom_castExponents, squaresHom_castExponents]
      refine Finsupp.sum_congr fun v _ => congrArg _ ?_
      simp only [Finset.mul_sum, exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_left_comm, exp_int_mul, hsq, ← exp_int_mul]
      ring_nf
    have h₁ := hval s₁ fun i => by rw [hsq]; exact hs₀ i
    rw [hΔ₁, hlin t] at h₁
    simp only [hsq, ← exp_sum, hlin k] at h₁
    have hshift := hf.apply_add_single j (k j) (hk j) hs₀
    rw [← hs₁] at hshift
    rw [show exp (∑ i, (k i : ℂ) * s₀ i) * exp ((k j : ℂ) * (π * I)) * alexanderConwayValue
        (single (fun i => (κ i : ℚ) / 2) 1 * rationalExponents Δ) s₁ =
      exp (∑ i, (k i : ℂ) * s₀ i) * alexanderConwayValue
        (single (fun i => (κ i : ℚ) / 2) 1 * rationalExponents Δ) s₀ by
      rw [mul_assoc, hshift], exp_sum, hval s₀ hs₀] at h₁
    have h1 : exp ((t j : ℂ) * (π * I)) = 1 :=
      mul_left_cancel₀ (mul_ne_zero (exp_ne_zero (∑ i, (t i : ℂ) * s₀ i)) hΔ)
        (by linear_combination h₁.symm)
    obtain ⟨b, hb⟩ := exp_eq_one_iff.1 h1
    refine ⟨b, Int.cast_injective (α := ℂ) ?_⟩
    push_cast
    exact mul_right_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)
      (hb.trans (by ring))
  choose b hb using heven
  refine ⟨single b 1 * Δ, fun s hs => ?_⟩
  rw [hval s hs, ← squaresHom_castExponents, map_mul, map_mul, castExponents_single,
    squaresHom_single]
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hb j]; push_cast; ring

end Link.IsAlexanderConwayFunction

end Canon

end
