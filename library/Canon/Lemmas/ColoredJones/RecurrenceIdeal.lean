/-
The coloured Jones function of a braid word satisfies a recurrence.
-/
import Canon.ColoredJones.KnotFunction
import Canon.QHolonomic.TorusAction
import Canon.Lemmas.ColoredJones.OneColour
import Canon.Lemmas.ColoredJones.StateSumMultisum
import Canon.Lemmas.QHolonomic.ProperSum
import Canon.Lemmas.QHolonomic.RecurrenceGenerators

/-!
# A recurrence of the coloured Jones function in every colour

The function `ℤ → K[t, t⁻¹]` of a braid word vanishes at `0` and is odd. For positive colours it
is a multisum of a `q`-proper function, so both it and its reflection have linear growth of the
spaces of shifts; two-variable families of shifts are then linearly dependent, and clearing
denominators gives a nonzero operator of the quantum torus that kills the function at every
integer.

## Main results

* `QHolonomic.recurrenceIdeal_ne_bot_of_hasGrowth`: linear growth gives a nonzero recurrence
  ideal.
* `ColoredJones.hasGrowth_wordFunction`: linear growth of the function of a braid word.
* `ColoredJones.recurrenceIdeal_wordFunction_ne_bot`: the recurrence ideal of the function of a
  braid word is not zero.
-/

noncomputable section

open LaurentPolynomial Finset

namespace QHolonomic

section Growth

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Kˣ} {d : ℕ}
  {F G : (ι → ℤ) → K}

/-- The difference of two functions of bounded growth has bounded growth. -/
theorem HasGrowth.sub (hF : HasGrowth v d F) (hG : HasGrowth v d G) :
    HasGrowth v d (F - G) := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨C', hC'⟩ := hG
  refine ⟨C + C', fun m => ?_⟩
  have := finiteDimensional_shiftSpan v m F
  have := finiteDimensional_shiftSpan v m G
  have hle : shiftSpan v m (F - G) ≤ shiftSpan v m F ⊔ shiftSpan v m G := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    have h : (fun x => qchar v a x * (F - G) (x + b)) =
        (fun x => qchar v a x * F (x + b)) - fun x => qchar v a x * G (x + b) := by
      funext x
      simp [mul_sub]
    rw [h]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨a, b, ha, hb, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨a, b, ha, hb, rfl⟩))
  refine (Submodule.finrank_mono hle).trans ?_
  refine ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq _ _).le).trans ?_
  rw [add_mul]
  exact Nat.add_le_add (hC m) (hC' m)

/-- The reflection of a function of bounded growth has bounded growth. -/
theorem HasGrowth.comp_neg (hF : HasGrowth v d F) : HasGrowth v d fun x => F (-x) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨C, fun m => le_trans ?_ (hC m)⟩
  have := finiteDimensional_shiftSpan v m F
  have hle : shiftSpan v m (fun x => F (-x)) ≤
      (shiftSpan v m F).map (LinearMap.funLeft K K fun x : ι → ℤ => -x) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, ha, hb, rfl⟩
    refine ⟨fun x => qchar v (-a) x * F (x + -b),
      Submodule.subset_span ⟨-a, -b, ?_, ?_, rfl⟩, ?_⟩
    · simpa [mem_box] using (mem_box.1 ha)
    · simpa [mem_box] using (mem_box.1 hb)
    · funext x
      simp [LinearMap.funLeft_apply, qchar, neg_add_rev, add_comm]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

end Growth

/-- A function with values in a domain that becomes, in a field containing the domain, a function
of linear growth for a unit `v` with `v ^ e = t`, `e = ±1`, has a nonzero recurrence ideal. -/
theorem recurrenceIdeal_ne_bot_of_hasGrowth {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (t : Rˣ) {v : Kˣ} {e : ℤ} (he : e = 1 ∨ e = -1)
    (hv : Units.map (algebraMap R K).toMonoidHom t = v ^ e) {f : ℤ → R}
    (hf : HasGrowth v 1 fun x : Unit → ℤ => algebraMap R K (f (x ()))) :
    recurrenceIdeal t f ≠ ⊥ := by
  classical
  obtain ⟨C, hC⟩ := hf
  set N := C + 1
  set S : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  -- the shifts `f ↦ t ^ (2 a n) f (n + b)` are linearly dependent
  let w : S → (Unit → ℤ) → K := fun p x =>
    qchar v (fun _ => 2 * (e * p.1.1)) x * algebraMap R K (f (x () + p.1.2))
  have hw : ∀ p, w p ∈ shiftSpan v (2 * N) fun x : Unit → ℤ => algebraMap R K (f (x ())) := by
    rintro ⟨⟨a, b⟩, hp⟩
    simp only [S, Finset.mem_product, Finset.mem_Icc] at hp
    refine Submodule.subset_span ⟨fun _ => 2 * (e * a), fun _ => b, ?_, ?_, rfl⟩
    · rw [mem_box]
      rintro -
      rcases he with rfl | rfl <;> rw [abs_le] <;> push_cast <;> omega
    · rw [mem_box]
      rintro -
      rw [abs_le]
      push_cast
      omega
  have := finiteDimensional_shiftSpan v (2 * N) fun x : Unit → ℤ => algebraMap R K (f (x ()))
  have hdep : ¬ LinearIndependent K w := fun h => by
    have h2 : LinearIndependent K fun p => (⟨w p, hw p⟩ :
        shiftSpan v (2 * N) fun x : Unit → ℤ => algebraMap R K (f (x ()))) :=
      LinearIndependent.of_comp (Submodule.subtype _) h
    have h3 := h2.fintype_card_le_finrank.trans (hC (2 * N))
    rw [Fintype.card_coe, Finset.card_product, Int.card_Icc, pow_one,
      show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega] at h3
    have hN : N = C + 1 := rfl
    nlinarith
  obtain ⟨c, hc, p₀, hp₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) c
  choose c' hc' using hd
  have hcoef : ∀ p, algebraMap R K (c' p) = algebraMap R K (d : R) * c p := fun p => by
    rw [hc' p, Algebra.smul_def]
  intro hbot
  let P : Skein.QuantumTorus R t Skein.detForm :=
    ∑ p : S, (c' p * ((t ^ (-(p.1.1 * p.1.2)) : Rˣ) : R)) •
      Skein.QuantumTorus.e t Skein.detForm (p.1.2, p.1.1)
  have hP : P ∈ recurrenceIdeal t f := by
    show torusAction t P f = 0
    funext n
    refine IsFractionRing.injective R K ?_
    have h := congrArg (fun g => algebraMap R K (d : R) * g (fun _ => n)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      Finset.mul_sum] at h
    simp only [P, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, torusAction_e, Pi.zero_apply, map_zero]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
    have hz : ∀ k : ℤ, algebraMap R K ((t ^ k : Rˣ) : R) = ((v ^ (e * k) : Kˣ) : K) := fun k => by
      rw [zpow_mul, ← hv, ← map_zpow]
      rfl
    have hexp : ((v ^ (e * -(p.1.1 * p.1.2)) : Kˣ) : K) *
        ((v ^ (e * (2 * p.1.1 * n + p.1.2 * p.1.1)) : Kˣ) : K) =
          qchar v (fun _ : Unit => 2 * (e * p.1.1)) fun _ => n := by
      rw [← Units.val_mul, ← zpow_add, qchar]
      congr 2
      simp only [Finset.univ_unique, Finset.sum_singleton]
      ring
    simp only [w, map_mul, hz, hcoef]
    rw [← hexp]
    ring
  rw [hbot, Ideal.mem_bot] at hP
  have hrepr := congrArg (fun Q => (Skein.QuantumTorus.basis t Skein.detForm).repr Q
    (p₀.1.2, p₀.1.1)) hP
  simp only [P, map_sum, map_smul, ← Skein.QuantumTorus.basis_apply, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, map_zero,
    Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hrepr
  rw [Finset.sum_eq_single p₀ (fun q _ hq => if_neg fun h => hq ?_) (by simp), if_pos rfl,
    Units.mul_left_eq_zero] at hrepr
  · have h0 : algebraMap R K (d : R) * c p₀ = 0 := by rw [← hcoef, hrepr, map_zero]
    exact hp₀ ((mul_eq_zero.1 h0).resolve_left
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2))
  · exact Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

end QHolonomic

namespace ColoredJones

open QHolonomic

/-- The coloured Jones function of a braid word has linear growth over the field of fractions,
for the image of `t⁻¹`. -/
theorem hasGrowth_wordFunction {A : Type*} [CommRing A] [IsDomain A]
    (t : A[T;T⁻¹]ˣ) (ht : (t : A[T;T⁻¹]) = T 1) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    HasGrowth (Units.map (algebraMap A[T;T⁻¹] (FractionRing A[T;T⁻¹])).toMonoidHom t⁻¹) 1
      fun x : Unit → ℤ =>
        algebraMap A[T;T⁻¹] (FractionRing A[T;T⁻¹]) (wordFunction A m w (x ())) := by
  let K := FractionRing A[T;T⁻¹]
  let ι := algebraMap A[T;T⁻¹] K
  let φ : ℤ[T;T⁻¹] →+* K :=
    ι.comp (eval₂ (Int.castRingHom A[T;T⁻¹]) (isUnit_T (-1)).unit)
  let s : Kˣ := Units.map ι.toMonoidHom t⁻¹
  have hinv : ((t⁻¹ : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [ht, ← T_add]
    simp
  have hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := by
    intro n hn h
    have h1 : ((t⁻¹ ^ n : A[T;T⁻¹]ˣ) : A[T;T⁻¹]) = 1 := IsFractionRing.injective _ K <| by
      have := congrArg Units.val h
      simp only [s, ← map_zpow, Units.coe_map, Units.val_one] at this
      rw [map_one]
      exact this
    rw [inv_zpow', laurent_val_zpow t ht] at h1
    have := congrArg LaurentPolynomial.degree h1
    rw [← T_zero, degree_T, degree_T, WithBot.coe_inj] at this
    omega
  have hφ : φ (T 1) = s := by
    change ι (eval₂ _ _ (T 1)) = _
    rw [eval₂_T, zpow_one, IsUnit.unit_spec, ← hinv]
    rfl
  obtain ⟨F, hF, hFval⟩ := exists_isQMultisum_quantumTrace φ hφ hs (fun _ : Fin m => ()) w
    (funext fun _ => rfl)
  -- the function on the positive colours, with the framing taken off
  let G : (Unit → ℤ) → K := fun x =>
    F x * (((s ^ ((x () * x () - 1) * wordExponent w) : Kˣ) : K) * heav K (x () - 1))
  have hG : HasGrowth s 1 G := by
    have h1 : IsQProper s fun x : Unit → ℤ =>
        ((s ^ ((x () * x () - 1) * wordExponent w) : Kˣ) : K) := by
      have := (isQProper_bilin_aff (K := K) s ((isAff_coord ()).const_mul (wordExponent w))
        (isAff_coord ())).mul (isQProper_const s (((s ^ (-wordExponent w)) : Kˣ) : K))
      convert this using 1
      funext x
      simp only [Pi.mul_apply]
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    have h2 : IsQProper s fun x : Unit → ℤ => heav K (x () - 1) :=
      (isQProperOne_heav s hs).comp_aff ((isAff_coord ()).sub (isAff_const 1))
    have h := (hF.mul_isQProper (h1.mul h2)).hasGrowth
    rwa [Fintype.card_unit] at h
  have hval : ∀ x : Unit → ℤ, ι (wordFunction A m w (x ())) = G x - G (-x) := by
    intro x
    have key : ∀ N : ℕ, 1 ≤ N → ι (eval₂ (Int.castRingHom A[T;T⁻¹]) (isUnit_T (-1)).unit
        (unnormalized N m w)) = G fun _ => (N : ℤ) := fun N hN => by
      have h := hFval fun _ => N
      rw [quantumTrace_const_eq_framed] at h
      change φ (unnormalized N m w) = _
      rw [unnormalized, map_mul, h]
      simp only [G, heav]
      rw [if_pos (by omega), mul_one, mul_comm (F _)]
      congr 1
      rw [← sq]
      exact map_T φ hφ _
    have hG0 : ∀ y : Unit → ℤ, y () ≤ 0 → G y = 0 := fun y hy => by
      simp [G, heav, show ¬ (1 : ℤ) ≤ y () by omega]
    rcases lt_trichotomy (x ()) 0 with hx | hx | hx
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, x () = -(N : ℤ) := ⟨(x ()).natAbs, by omega⟩
      rw [hG0 x hx.le, zero_sub, wordFunction, Int.sign_eq_neg_one_of_neg hx, neg_one_zsmul,
        map_neg, hN, Int.natAbs_neg, Int.natAbs_natCast, key N (by omega)]
      congr 2
      funext i
      simp [Subsingleton.elim i (), hN]
    · rw [hG0 x hx.le, hG0 (-x) (by simp [hx]), sub_zero, wordFunction, hx, Int.sign_zero,
        zero_smul, map_zero]
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, x () = (N : ℤ) := ⟨(x ()).natAbs, by omega⟩
      rw [hG0 (-x) (by simp [hx.le]), sub_zero, wordFunction, Int.sign_eq_one_of_pos hx,
        one_zsmul, hN, Int.natAbs_natCast, key N (by omega)]
      congr 1
      funext i
      simp [Subsingleton.elim i (), hN]
  have := hG.sub hG.comp_neg
  convert this using 1
  exact funext hval

/-- The recurrence ideal of the coloured Jones function of a braid word on at least one or on no
strand is not zero. -/
theorem recurrenceIdeal_wordFunction_ne_bot {A : Type*} [CommRing A] [IsDomain A]
    (t : A[T;T⁻¹]ˣ) (ht : (t : A[T;T⁻¹]) = T 1) (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    recurrenceIdeal t (wordFunction A m w) ≠ ⊥ :=
  recurrenceIdeal_ne_bot_of_hasGrowth t (e := -1) (Or.inr rfl) (by simp)
    (hasGrowth_wordFunction t ht m w)

end ColoredJones

end
