import Canon.Lemmas.ColoredJones.FramedNormalized
import Canon.Lemmas.ColoredJones.QHolonomic

/-!
# The quotient of the framed coloured Jones polynomial is `q`-holonomic in the colour

The quantum trace of a braid word all of whose strands carry the colour `N` is the value on the
unknot, the quantum integer `[N]`, times `ColoredJones.framedNormalized N m w`. Over the field of
fractions the quantum trace agrees with a multisum of a `q`-proper function of `N`, and the
inverse of the bracket `{N} = v^N - v^{-N}` for `N ≥ 1`, extended by zero, is the `q`-proper
function `{N - 1}! / {N}!`. So the quotient agrees with a multisum of a `q`-proper function too,
and it is a `q`-holonomic function of the colour over the `q`-Weyl algebra with coefficients in
`ℤ[q, q⁻¹]`, with `s⁻¹` substituted for `T` as for the quantum trace.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open LaurentPolynomial QHolonomic

noncomputable section

namespace ColoredJones

variable {S : Type*} [CommRing S] [Algebra ℤ[T;T⁻¹] S] (s : Sˣ)
  (hs : (s : S) ^ 4 = algebraMap ℤ[T;T⁻¹] S (T 1))

/-- The bracket `{N}` times the quotient of the framed polynomial by the polynomial of the unknot
is the bracket `{1}` times the quantum trace, on at least one strand. -/
theorem brace_mul_framedNormalized (N : ℕ) {m : ℕ} (hm : m ≠ 0) (w : List (Fin (m - 1) × Bool)) :
    brace N * framedNormalized N m w = brace 1 * quantumTraceB w (fun _ => N) := by
  rw [brace_eq_qInt, brace_eq_qInt, mul_assoc, qInt_mul_framedNormalized N hm,
    quantumTrace_const_eq_framed]
  have h1 : QuantumGroup.qInt v 1 = 1 := by simp [QuantumGroup.qInt]
  rw [h1, mul_one]

include hs in
/-- The quotient of the framed coloured Jones polynomial of a braid word by the polynomial of
the unknot is a `q`-holonomic function of the colour: on at least one strand, for a
`ℤ[q, q⁻¹]`-algebra `S` with a unit `s` such that `s ^ 4 = q`, the function that sends `N` to
`ColoredJones.framedNormalized N m w` with `s⁻¹` substituted for `T` is `q`-holonomic over the
`q`-Weyl algebra with coefficients in `ℤ[q, q⁻¹]`. -/
theorem isQHolonomic_framedNormalized {m : ℕ} (hm : m ≠ 0) (w : List (Fin (m - 1) × Bool)) :
    IsQHolonomic (T 1 : ℤ[T;T⁻¹]) fun n : Unit → ℕ =>
      LaurentPolynomial.eval₂ (Int.castRingHom S) s⁻¹ (framedNormalized (n ()) m w) := by
  have hinj : Function.Injective (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
    IsFractionRing.injective _ _
  obtain ⟨t, ht⟩ := isUnit_T (R := ℤ) 1
  set v : (FractionRing ℤ[T;T⁻¹])ˣ :=
    Units.map (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).toMonoidHom t with hvdef
  have hv : (v : FractionRing ℤ[T;T⁻¹]) = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) := by
    rw [hvdef, Units.coe_map, ht]
    rfl
  have hzpow : ∀ n : ℤ, ((v ^ n : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T n) := by
    intro n
    rw [hvdef, ← map_zpow, Units.coe_map, val_zpow_of_val_eq_T ht]
    rfl
  have hroot : ∀ n : ℤ, n ≠ 0 → v⁻¹ ^ n ≠ 1 := by
    intro n hn h
    have h1 : ((v ^ (-n) : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) = 1 := by
      rw [zpow_neg, ← inv_zpow, h, Units.val_one]
    rw [hzpow] at h1
    have h2 : (T (-n) : ℤ[T;T⁻¹]) = 1 := hinj (by rw [map_one]; exact h1)
    exact T_ne_one (neg_ne_zero.2 hn) h2
  set φ : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹] :=
    (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])).comp (invert (R := ℤ)).toAlgHom.toRingHom
    with hφdef
  have hφ : φ (T 1) = ((v⁻¹ : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) := by
    have h1 := hzpow (-1)
    rw [zpow_neg, zpow_one] at h1
    rw [h1]
    simp [hφdef]
  obtain ⟨F, hF, hFval⟩ := exists_isQMultisum_quantumTrace φ hφ hroot (fun _ : Fin m => ()) w
    (funext fun _ => rfl)
  -- the inverse of the bracket `{N}` for `N ≥ 1`, extended by zero, times the bracket `{1}`
  set C : (Unit → ℤ) → FractionRing ℤ[T;T⁻¹] := fun x =>
    brc (v⁻¹ ^ 2) 1 * (qFact (v⁻¹ ^ 2) (x () - 1) * qFactInv (v⁻¹ ^ 2) (x ())) with hC
  have hCproper : IsQProper v⁻¹ C := by
    have h1 := (isQProperOne_qFact v⁻¹ hroot 2).comp_form
      (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()) (-1)
    have h2 := (isQProperOne_qFactInv v⁻¹ hroot (e := 2) two_ne_zero).comp_form
      (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()) 0
    have h3 := (isQProper_const (ι := Unit) v⁻¹ (brc (v⁻¹ ^ 2) 1)).mul (h1.mul h2)
    refine (congrArg (IsQProper v⁻¹) ?_).mp h3
    funext x
    simp [hC, sub_eq_add_neg]
  have hval : ∀ n : Unit → ℕ,
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert (framedNormalized (n ()) m w)) =
        F (fun i => (n i : ℤ)) * C (fun i => (n i : ℤ)) := by
    intro n
    have hφval : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        (invert (framedNormalized (n ()) m w)) = φ (framedNormalized (n ()) m w) := rfl
    rw [hφval]
    rcases Nat.eq_zero_or_pos (n ()) with h0 | hpos
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      have hq : qFact (v⁻¹ ^ 2) (((n () : ℕ) : ℤ) - 1) = 0 :=
        qFact_of_neg _ (by rw [h0]; norm_num)
      rw [h0, framedNormalized_zero_succ, map_zero, hC]
      simp only
      rw [hq]
      ring
    · have hmul := congrArg φ (brace_mul_framedNormalized (n ()) hm w)
      rw [map_mul, map_mul, map_brace φ hφ, map_brace φ hφ, hFval] at hmul
      have hb : brc (v⁻¹ ^ 2) ((n () : ℕ) : ℤ) ≠ 0 :=
        brc_ne_zero v⁻¹ hroot two_ne_zero (by positivity)
      have hN1 : (0 : ℤ) ≤ ((n () : ℕ) : ℤ) - 1 := by
        have : (1 : ℤ) ≤ ((n () : ℕ) : ℤ) := by exact_mod_cast hpos
        linarith
      have hq0 : qFact (v⁻¹ ^ 2) (((n () : ℕ) : ℤ) - 1) ≠ 0 :=
        qFact_ne_zero v⁻¹ hroot two_ne_zero hN1
      have hsucc := qFact_succ (v⁻¹ ^ 2) hN1
      rw [sub_add_cancel] at hsucc
      have hinv : qFact (v⁻¹ ^ 2) (((n () : ℕ) : ℤ) - 1) * qFactInv (v⁻¹ ^ 2) ((n () : ℕ) : ℤ) =
          (brc (v⁻¹ ^ 2) ((n () : ℕ) : ℤ))⁻¹ := by
        rw [qFactInv, if_pos (by positivity), hsucc, mul_inv, mul_left_comm,
          mul_inv_cancel₀ hq0, mul_one]
      rw [hC]
      simp only
      rw [hinv]
      field_simp
      linear_combination hmul
  have h := isQHolonomic_eval₂_of_hasGrowth s hs hv (hF.mul_isQProper hCproper).hasGrowth.inv
    (g := fun n : Unit → ℕ => invert (framedNormalized (n ()) m w)) hval
  simpa only [eval₂_inv_eq_eval₂_invert] using h

end ColoredJones

end
