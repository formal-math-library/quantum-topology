import Canon.Lemmas.ComplementaryLemmas.BorelDouble.Chebyshev
import Canon.RepresentationTheory.QuantumGroup.SlTwo.BorelDouble

/-!
# Central elements of the double of the quantum Borel algebra at a root of unity

Let `q` be a primitive `N`-th root of unity in a field `k`, with `N > 1` odd.  The algebra
`D_q B` (`QuantumSl2.BorelDouble q`) has the central elements

* `H = K^(-1/2) L^(-1/2)` (`QuantumSl2.BorelDouble.boundaryElement q`),
* `γ = -(q - q⁻¹)² C H`, for the Casimir element `C` (`QuantumSl2.BorelDouble.casimir q`),
* the `N`-th powers of the generators.

A character of the `N`-th powers is a pair `g = (g₊, g₋)` of triangular matrices
(`QuantumSl2.TriangularPair.ofCharacter`).  For every character `χ` of the centre, or of any
subalgebra with these elements, `T_N (χ γ) = - tr (g₋⁻¹ g₊)` and `(χ H) ^ N` is the upper left entry
of `g₋ g₊`.

## Main results

* `ComplementaryLemmas.BorelDouble.adjoin_pow_le_center`, `boundaryElement_mem_center`,
  `casimir_mem_center`: these elements are central.
* `ComplementaryLemmas.BorelDouble.aeval_chebyshev_puncture`: the Chebyshev polynomial `T_N (-γ)`.
* `ComplementaryLemmas.BorelDouble.eval_chebyshev_character`,
  `ComplementaryLemmas.BorelDouble.character_boundaryElement_pow`: the two equations.
-/

open Polynomial QuantumSl2 QuantumSl2.BorelDouble QuantumSl2.BorelGenerator

namespace ComplementaryLemmas.BorelDouble

variable {k : Type*} [Field k] (q : kˣ)

section Relations

/-- The defining relations hold in `D_q B`. -/
theorem mkAlgHom_eq_of_rel {x y : FreeAlgebra k BorelGenerator} (h : BorelRel q x y) :
    RingQuot.mkAlgHom k (BorelRel q) x = RingQuot.mkAlgHom k (BorelRel q) y :=
  RingQuot.mkAlgHom_rel k h

theorem kHalf_mul_kHalfInv : gen q kHalf * gen q kHalfInv = 1 := by
  simpa [QuantumSl2.BorelDouble.gen] using mkAlgHom_eq_of_rel q .kHalf_mul_inv

theorem kHalfInv_mul_kHalf : gen q kHalfInv * gen q kHalf = 1 := by
  simpa [QuantumSl2.BorelDouble.gen] using mkAlgHom_eq_of_rel q .inv_mul_kHalf

theorem lHalf_mul_lHalfInv : gen q lHalf * gen q lHalfInv = 1 := by
  simpa [QuantumSl2.BorelDouble.gen] using mkAlgHom_eq_of_rel q .lHalf_mul_inv

theorem lHalfInv_mul_lHalf : gen q lHalfInv * gen q lHalf = 1 := by
  simpa [QuantumSl2.BorelDouble.gen] using mkAlgHom_eq_of_rel q .inv_mul_lHalf

theorem kHalf_commute_lHalf : Commute (gen q kHalf) (gen q lHalf) := by
  simpa [QuantumSl2.BorelDouble.gen, Commute, SemiconjBy] using mkAlgHom_eq_of_rel q .kHalf_lHalf

theorem E_mul_kHalf : gen q E * gen q kHalf = ((q⁻¹ : kˣ) : k) • (gen q kHalf * gen q E) := by
  simpa [QuantumSl2.BorelDouble.gen] using mkAlgHom_eq_of_rel q .E_kHalf

theorem E_mul_lHalf : gen q E * gen q lHalf = (q : k) • (gen q lHalf * gen q E) := by
  simpa [QuantumSl2.BorelDouble.gen] using mkAlgHom_eq_of_rel q .E_lHalf

theorem F_mul_kHalf : gen q F * gen q kHalf = (q : k) • (gen q kHalf * gen q F) := by
  simpa [QuantumSl2.BorelDouble.gen] using mkAlgHom_eq_of_rel q .F_kHalf

theorem F_mul_lHalf : gen q F * gen q lHalf = ((q⁻¹ : kˣ) : k) • (gen q lHalf * gen q F) := by
  simpa [QuantumSl2.BorelDouble.gen] using mkAlgHom_eq_of_rel q .F_lHalf

theorem smul_E_mul_F_sub :
    ((q : k) - ((q⁻¹ : kˣ) : k)) • (gen q E * gen q F - gen q F * gen q E) =
      gen q kHalf ^ 2 - gen q lHalf ^ 2 := by
  simpa [QuantumSl2.BorelDouble.gen] using mkAlgHom_eq_of_rel q .E_F

theorem kHalfInv_commute_lHalf : Commute (gen q kHalfInv) (gen q lHalf) := by
  let u : (BorelDouble q)ˣ := ⟨_, _, kHalf_mul_kHalfInv q, kHalfInv_mul_kHalf q⟩
  exact Commute.units_inv_left (u := u) (kHalf_commute_lHalf q)

theorem kHalf_commute_lHalfInv : Commute (gen q kHalf) (gen q lHalfInv) := by
  let u : (BorelDouble q)ˣ := ⟨_, _, lHalf_mul_lHalfInv q, lHalfInv_mul_lHalf q⟩
  exact Commute.units_inv_right (u := u) (kHalf_commute_lHalf q)

theorem kHalfInv_commute_lHalfInv : Commute (gen q kHalfInv) (gen q lHalfInv) := by
  let u : (BorelDouble q)ˣ := ⟨_, _, lHalf_mul_lHalfInv q, lHalfInv_mul_lHalf q⟩
  exact Commute.units_inv_right (u := u) (kHalfInv_commute_lHalf q)

theorem E_mul_kHalfInv : gen q E * gen q kHalfInv = (q : k) • (gen q kHalfInv * gen q E) := by
  simpa using mul_inv_eq_smul (q⁻¹).ne_zero (kHalf_mul_kHalfInv q) (kHalfInv_mul_kHalf q)
    (E_mul_kHalf q)

theorem E_mul_lHalfInv :
    gen q E * gen q lHalfInv = ((q⁻¹ : kˣ) : k) • (gen q lHalfInv * gen q E) := by
  simpa using mul_inv_eq_smul q.ne_zero (lHalf_mul_lHalfInv q) (lHalfInv_mul_lHalf q)
    (E_mul_lHalf q)

theorem F_mul_kHalfInv :
    gen q F * gen q kHalfInv = ((q⁻¹ : kˣ) : k) • (gen q kHalfInv * gen q F) := by
  simpa using mul_inv_eq_smul q.ne_zero (kHalf_mul_kHalfInv q) (kHalfInv_mul_kHalf q)
    (F_mul_kHalf q)

theorem F_mul_lHalfInv : gen q F * gen q lHalfInv = (q : k) • (gen q lHalfInv * gen q F) := by
  simpa using mul_inv_eq_smul (q⁻¹).ne_zero (lHalf_mul_lHalfInv q) (lHalfInv_mul_lHalf q)
    (F_mul_lHalf q)

end Relations

section Centre

/-- An element that commutes with the generators is central. -/
theorem mem_center_of_commute_gen {z : BorelDouble q} (h : ∀ g, Commute (gen q g) z) :
    z ∈ Subalgebra.center k (BorelDouble q) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  change Commute x z
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (BorelRel q) x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | grade1 g => exact h g
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

/-- The element `K^(-1/2) L^(-1/2)` is central. -/
theorem boundaryElement_mem_center :
    boundaryElement q ∈ Subalgebra.center k (BorelDouble q) := by
  refine mem_center_of_commute_gen q fun g => ?_
  rw [boundaryElement]
  cases g with
  | kHalf =>
    exact .mul_right ((kHalf_mul_kHalfInv q).trans (kHalfInv_mul_kHalf q).symm)
      (kHalf_commute_lHalfInv q)
  | kHalfInv => exact .mul_right (.refl _) (kHalfInv_commute_lHalfInv q)
  | lHalf =>
    exact .mul_right (kHalfInv_commute_lHalf q).symm
      ((lHalf_mul_lHalfInv q).trans (lHalfInv_mul_lHalf q).symm)
  | lHalfInv => exact .mul_right (kHalfInv_commute_lHalfInv q).symm (.refl _)
  | E =>
    rw [Commute, SemiconjBy, ← mul_assoc, E_mul_kHalfInv, smul_mul_assoc, mul_assoc,
      E_mul_lHalfInv, mul_smul_comm, smul_smul, Units.mul_inv, one_smul, mul_assoc]
  | F =>
    rw [Commute, SemiconjBy, ← mul_assoc, F_mul_kHalfInv, smul_mul_assoc, mul_assoc,
      F_mul_lHalfInv, mul_smul_comm, smul_smul, Units.inv_mul, one_smul, mul_assoc]

theorem sub_inv_ne_zero (hq : (q : k) ^ 2 ≠ 1) : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := fun h => hq <| by
  rw [sq]
  nth_rw 2 [sub_eq_zero.1 h]
  exact q.mul_inv

/-- The Casimir element is central. -/
theorem casimir_mem_center (hq : (q : k) ^ 2 ≠ 1) :
    casimir q ∈ Subalgebra.center k (BorelDouble q) := by
  refine mem_center_of_commute_gen q fun g => ?_
  have hEF := commute_casimir (sub_inv_ne_zero q hq) (smul_E_mul_F_sub q)
    (mul_pow_eq_smul (E_mul_kHalf q) 2) (mul_pow_eq_smul (E_mul_lHalf q) 2)
    (mul_pow_eq_smul (F_mul_kHalf q) 2) (mul_pow_eq_smul (F_mul_lHalf q) 2)
  have h {u : BorelDouble q} (hu : Commute u (gen q E * gen q F)) (hK : Commute u (gen q kHalf))
      (hL : Commute u (gen q lHalf)) : Commute u (casimir q) :=
    hu.add_right
      ((((hL.pow_right 2).smul_right _).add_right ((hK.pow_right 2).smul_right _)).smul_right _)
  cases g with
  | kHalf =>
    exact h (commute_mul_of_smul (c := q⁻¹) (E_mul_kHalf q) (by simpa using F_mul_kHalf q))
      (.refl _) (kHalf_commute_lHalf q)
  | kHalfInv =>
    exact h (commute_mul_of_smul (E_mul_kHalfInv q) (F_mul_kHalfInv q))
      ((kHalfInv_mul_kHalf q).trans (kHalf_mul_kHalfInv q).symm) (kHalfInv_commute_lHalf q)
  | lHalf =>
    exact h (commute_mul_of_smul (E_mul_lHalf q) (F_mul_lHalf q)) (kHalf_commute_lHalf q).symm
      (.refl _)
  | lHalfInv =>
    exact h (commute_mul_of_smul (c := q⁻¹) (E_mul_lHalfInv q) (by simpa using F_mul_lHalfInv q))
      (kHalf_commute_lHalfInv q).symm ((lHalfInv_mul_lHalf q).trans (lHalf_mul_lHalfInv q).symm)
  | E => exact hEF.1
  | F => exact hEF.2

variable {N : ℕ}

/-- A primitive root of unity of odd order `N ≠ 1` is not `±1`. -/
theorem sq_ne_one (hq : IsPrimitiveRoot (q : k) N) (hN : Odd N) (hN1 : N ≠ 1) :
    (q : k) ^ 2 ≠ 1 := fun h => by
  rcases (Nat.dvd_prime Nat.prime_two).1 (hq.dvd_of_pow_eq_one 2 h) with h | rfl
  exacts [hN1 h, absurd hN (by decide)]

/-- At a root of unity of odd order `N ≠ 1` the `N`-th powers of the generators are central. -/
theorem gen_pow_mem_center (hq : IsPrimitiveRoot (q : k) N) (hN : Odd N) (hN1 : N ≠ 1)
    (g : BorelGenerator) : gen q g ^ N ∈ Subalgebra.center k (BorelDouble q) := by
  have hc : q ^ N = 1 := Units.ext (by simpa using hq.pow_eq_one)
  have hc' : q⁻¹ ^ N = 1 := by rw [inv_pow, hc, inv_one]
  have hp : IsPrimitiveRoot ((q : k) ^ 2) N := hq.pow_of_coprime 2 (Nat.coprime_two_left.2 hN)
  have hN' : 1 < N := by have := hN.pos; omega
  have hδ := sub_inv_ne_zero q (sq_ne_one q hq hN hN1)
  have hEK := commute_pow_of_smul hc' (E_mul_kHalf q)
  have hEK' := commute_pow_of_smul hc (E_mul_kHalfInv q)
  have hEL := commute_pow_of_smul hc (E_mul_lHalf q)
  have hEL' := commute_pow_of_smul hc' (E_mul_lHalfInv q)
  have hFK := commute_pow_of_smul hc (F_mul_kHalf q)
  have hFK' := commute_pow_of_smul hc' (F_mul_kHalfInv q)
  have hFL := commute_pow_of_smul hc' (F_mul_lHalf q)
  have hFL' := commute_pow_of_smul hc (F_mul_lHalfInv q)
  have hKK := (kHalf_mul_kHalfInv q).trans (kHalfInv_mul_kHalf q).symm
  have hLL := (lHalf_mul_lHalfInv q).trans (lHalfInv_mul_lHalf q).symm
  have hKL := kHalf_commute_lHalf q
  have hKL' := kHalf_commute_lHalfInv q
  have hK'L := kHalfInv_commute_lHalf q
  have hK'L' := kHalfInv_commute_lHalfInv q
  have hinv : ((q⁻¹ : kˣ) : k) ^ 2 = ((q : k) ^ 2)⁻¹ := by rw [Units.val_inv_eq_inv_val, inv_pow]
  have hp0 := hp.ne_zero hN.pos.ne'
  have hEF : Commute (gen q E) (gen q F ^ N) := by
    refine commute_pow_of_isPrimitiveRoot hp hN' hδ (smul_E_mul_F_sub q) ?_ ?_
    · rw [mul_pow_eq_smul (F_mul_kHalf q), smul_smul, inv_mul_cancel₀ hp0, one_smul]
    · rw [mul_pow_eq_smul (F_mul_lHalf q), hinv, smul_smul, mul_inv_cancel₀ hp0, one_smul]
  have hFE : Commute (gen q F) (gen q E ^ N) := by
    refine commute_pow_of_isPrimitiveRoot hp hN' hδ (K := gen q lHalf ^ 2)
      (L := gen q kHalf ^ 2) ?_ ?_ ?_
    · rw [← neg_sub (gen q E * gen q F), smul_neg, smul_E_mul_F_sub, neg_sub]
    · rw [mul_pow_eq_smul (E_mul_lHalf q), smul_smul, inv_mul_cancel₀ hp0, one_smul]
    · rw [mul_pow_eq_smul (E_mul_kHalf q), hinv, smul_smul, mul_inv_cancel₀ hp0, one_smul]
  refine mem_center_of_commute_gen q fun g' => ?_
  cases g <;> cases g' <;>
  first
    | exact (Commute.refl _).pow_right N
    | exact hEK.1 | exact hEK.2 | exact hEK'.1 | exact hEK'.2 | exact hEL.1 | exact hEL.2
    | exact hEL'.1 | exact hEL'.2 | exact hFK.1 | exact hFK.2 | exact hFK'.1 | exact hFK'.2
    | exact hFL.1 | exact hFL.2 | exact hFL'.1 | exact hFL'.2 | exact hEF | exact hFE
    | exact Commute.pow_right hKK N | exact Commute.pow_right hKK.symm N
    | exact Commute.pow_right hLL N | exact Commute.pow_right hLL.symm N
    | exact hKL.pow_right N | exact hKL.symm.pow_right N | exact hKL'.pow_right N
    | exact hKL'.symm.pow_right N | exact hK'L.pow_right N | exact hK'L.symm.pow_right N
    | exact hK'L'.pow_right N | exact hK'L'.symm.pow_right N

/-- The Chebyshev polynomial `T_N` of `(q - q⁻¹)² C H`, for the Casimir element `C` and
`H = K^(-1/2) L^(-1/2)`. -/
theorem aeval_chebyshev_puncture (hq : IsPrimitiveRoot (q : k) N) (hN : Odd N)
    (hN1 : N ≠ 1) :
    aeval (((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 • (casimir q * boundaryElement q)) (Chebyshev.C k N) =
      (((q : k) - ((q⁻¹ : kˣ) : k)) ^ N) ^ 2 •
          (gen q E ^ N * gen q F ^ N * (gen q kHalfInv ^ N * gen q lHalfInv ^ N)) +
        (gen q kHalfInv ^ N * gen q lHalf ^ N + gen q kHalf ^ N * gen q lHalfInv ^ N) := by
  have hp : IsPrimitiveRoot ((q : k) ^ 2) N := hq.pow_of_coprime 2 (Nat.coprime_two_left.2 hN)
  have hN0 : 0 < N := hN.pos
  have hδ : ((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (sub_inv_ne_zero q (sq_ne_one q hq hN hN1))
  set δ := (q : k) - ((q⁻¹ : kˣ) : k) with hδdef
  have hab : gen q kHalfInv * gen q lHalf * (gen q kHalf * gen q lHalfInv) = 1 := by
    rw [mul_assoc, ← mul_assoc (gen q lHalf), ← (kHalf_commute_lHalf q).eq, mul_assoc,
      lHalf_mul_lHalfInv, mul_one, kHalfInv_mul_kHalf]
  have hba : gen q kHalf * gen q lHalfInv * (gen q kHalfInv * gen q lHalf) = 1 := by
    rw [mul_assoc, ← mul_assoc (gen q lHalfInv), ← (kHalfInv_commute_lHalfInv q).eq, mul_assoc,
      lHalfInv_mul_lHalf, mul_one, kHalf_mul_kHalfInv]
  have hu : ((q : k) • (gen q kHalfInv * gen q lHalf)) *
      (((q⁻¹ : kˣ) : k) • (gen q kHalf * gen q lHalfInv)) = 1 := by
    rw [smul_mul_smul_comm, hab, Units.mul_inv, one_smul]
  have hu' : (((q⁻¹ : kˣ) : k) • (gen q kHalf * gen q lHalfInv)) *
      ((q : k) • (gen q kHalfInv * gen q lHalf)) = 1 := by
    rw [smul_mul_smul_comm, hba, Units.inv_mul, one_smul]
  have hE : gen q E * ((q : k) • (gen q kHalfInv * gen q lHalf)) =
      ((q : k) ^ 2) • (((q : k) • (gen q kHalfInv * gen q lHalf)) * gen q E) := by
    rw [mul_smul_comm, smul_mul_assoc, smul_comm, ← mul_assoc, E_mul_kHalfInv, smul_mul_assoc,
      mul_assoc, E_mul_lHalf, mul_smul_comm, smul_smul, ← sq, mul_assoc]
    exact smul_comm _ _ _
  have hZ (x : BorelDouble q) : Commute x (boundaryElement q) :=
    Subalgebra.mem_center_iff.1 (boundaryElement_mem_center q) x
  have hKZ : gen q kHalf ^ 2 * boundaryElement q = gen q kHalf * gen q lHalfInv := by
    rw [boundaryElement, sq, mul_assoc, ← mul_assoc (gen q kHalf) (gen q kHalfInv),
      kHalf_mul_kHalfInv, one_mul]
  have hLZ : gen q lHalf ^ 2 * boundaryElement q = gen q kHalfInv * gen q lHalf := by
    rw [boundaryElement, (kHalfInv_commute_lHalfInv q).eq, sq, mul_assoc,
      ← mul_assoc (gen q lHalf) (gen q lHalfInv), lHalf_mul_lHalfInv, one_mul,
      (kHalfInv_commute_lHalf q).eq]
  have hF : (δ ^ 2 • (gen q F * boundaryElement q)) * ((q : k) • (gen q kHalfInv * gen q lHalf)) =
      ((q : k) ^ 2)⁻¹ • (((q : k) • (gen q kHalfInv * gen q lHalf)) *
        (δ ^ 2 • (gen q F * boundaryElement q))) := by
    have h : gen q F * (gen q kHalfInv * gen q lHalf) =
        ((q : k) ^ 2)⁻¹ • (gen q kHalfInv * gen q lHalf * gen q F) := by
      rw [← mul_assoc, F_mul_kHalfInv, smul_mul_assoc, mul_assoc, F_mul_lHalf, mul_smul_comm,
        smul_smul, ← sq, mul_assoc, Units.val_inv_eq_inv_val, inv_pow]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_assoc, ← (hZ _).eq, ← mul_assoc, h,
      smul_mul_assoc, mul_assoc, smul_comm, mul_comm (δ ^ 2)]
  have hEF : gen q E * (δ ^ 2 • (gen q F * boundaryElement q)) -
      (δ ^ 2 • (gen q F * boundaryElement q)) * gen q E =
      ((q : k) ^ 2 - 1) • (((q⁻¹ : kˣ) : k) • (gen q kHalf * gen q lHalfInv)) -
        (1 - ((q : k) ^ 2)⁻¹) • ((q : k) • (gen q kHalfInv * gen q lHalf)) := by
    have h1 : ((q : k) ^ 2 - 1) * ((q⁻¹ : kˣ) : k) = δ := by
      rw [hδdef, Units.val_inv_eq_inv_val]
      field_simp
    have h2 : (1 - ((q : k) ^ 2)⁻¹) * (q : k) = δ := by
      rw [hδdef, Units.val_inv_eq_inv_val]
      field_simp
    rw [mul_smul_sub_smul_mul _ (hZ _), sq δ, mul_smul, ← smul_mul_assoc,
      smul_E_mul_F_sub, sub_mul, hKZ, hLZ, smul_smul, smul_smul, h1, h2]
    exact smul_sub _ _ _
  have h := ComplementaryLemmas.BorelDouble.aeval_chebyshev_casimir hp hN0 hu hu' hE hF hEF
  have hx : δ ^ 2 • (casimir q * boundaryElement q) =
      gen q E * (δ ^ 2 • (gen q F * boundaryElement q)) +
        ((q : k) • (gen q kHalfInv * gen q lHalf) +
          ((q⁻¹ : kˣ) : k) • (gen q kHalf * gen q lHalfInv)) := by
    rw [casimir, ← hδdef, add_mul, smul_mul_assoc, smul_add, smul_smul, mul_inv_cancel₀ hδ,
      one_smul, add_mul, smul_mul_assoc, smul_mul_assoc, hKZ, hLZ, mul_smul_comm, mul_assoc]
  have hq' : ((q⁻¹ : kˣ) : k) ^ N = 1 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, hq.pow_eq_one, inv_one]
  rw [hx, h, smul_pow, smul_pow, smul_pow, hq.pow_eq_one, hq', one_smul, one_smul,
    (hZ _).mul_pow, boundaryElement,
    (kHalfInv_commute_lHalfInv q).mul_pow, (kHalfInv_commute_lHalf q).mul_pow,
    (kHalf_commute_lHalfInv q).mul_pow, mul_smul_comm, ← pow_mul, ← pow_mul, mul_comm 2 N,
    mul_assoc]

/-- At a root of unity of odd order `N ≠ 1` the subalgebra of the `N`-th powers of the generators is
central. -/
theorem adjoin_pow_le_center (hq : IsPrimitiveRoot (q : k) N) (hN : Odd N) (hN1 : N ≠ 1) :
    Algebra.adjoin k {gen q kHalf ^ N, gen q kHalfInv ^ N, gen q lHalf ^ N, gen q lHalfInv ^ N,
      gen q E ^ N, gen q F ^ N} ≤ Subalgebra.center k (BorelDouble q) := by
  refine Algebra.adjoin_le ?_
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact gen_pow_mem_center q hq hN hN1 _

end Centre

section Character

open scoped MatrixGroups

variable {N : ℕ} {S : Subalgebra k (BorelDouble q)}
  (hS : Algebra.adjoin k {gen q kHalf ^ N, gen q kHalfInv ^ N, gen q lHalf ^ N,
    gen q lHalfInv ^ N, gen q E ^ N, gen q F ^ N} ≤ S) (χ : S →ₐ[k] k)

/-- Let `S` be a subalgebra of `D_q B` that contains the `N`-th powers of the generators and
`γ = -(q - q⁻¹)² C H`, for instance the centre.  For a character `χ` of `S` with the pair
`g = (g₊, g₋)` of values on the `N`-th powers, `T_N (χ γ) = - tr (g₋⁻¹ g₊)`. -/
theorem eval_chebyshev_character (hq : IsPrimitiveRoot (q : k) N) (hN : Odd N) (hN1 : N ≠ 1)
    (hγ : -(((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 • (casimir q * boundaryElement q)) ∈ S) :
    (Chebyshev.C k N).eval (χ ⟨_, hγ⟩) =
      -Matrix.trace ((TriangularPair.ofCharacter q N (χ.comp (Subalgebra.inclusion hS))).phi :
        Matrix (Fin 2) (Fin 2) k) := by
  set δ := (q : k) - ((q⁻¹ : kˣ) : k) with hδ
  have hmem (g : BorelGenerator) : gen q g ^ N ∈ S :=
    hS (Algebra.subset_adjoin (by cases g <;> simp))
  let c (g : BorelGenerator) : k := χ ⟨gen q g ^ N, hmem g⟩
  have hg1 : ((TriangularPair.ofCharacter q N (χ.comp (Subalgebra.inclusion hS))).1.1 :
      Matrix (Fin 2) (Fin 2) k) = !![c kHalfInv, -δ ^ N * c E * c kHalfInv; 0, c kHalf] := rfl
  have hg2 : ((TriangularPair.ofCharacter q N (χ.comp (Subalgebra.inclusion hS))).1.2 :
      Matrix (Fin 2) (Fin 2) k) = !![c lHalfInv, 0; δ ^ N * c lHalfInv * c F, c lHalf] := rfl
  have hγ' : δ ^ 2 • (casimir q * boundaryElement q) ∈ S := by simpa using neg_mem hγ
  have hneg : χ ⟨_, hγ⟩ = -χ ⟨_, hγ'⟩ := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← map_add, ← map_zero χ]
    exact congrArg χ (Subtype.ext (neg_add_cancel _))
  have h1 : aeval (⟨_, hγ'⟩ : S) (Chebyshev.C k N) =
      (δ ^ N) ^ 2 • ((⟨_, hmem E⟩ : S) * ⟨_, hmem F⟩ * (⟨_, hmem kHalfInv⟩ * ⟨_, hmem lHalfInv⟩)) +
        (⟨_, hmem kHalfInv⟩ * ⟨_, hmem lHalf⟩ + ⟨_, hmem kHalf⟩ * ⟨_, hmem lHalfInv⟩) :=
    Subtype.ext <| (aeval_algHom_apply S.val _ _).symm.trans
      (aeval_chebyshev_puncture q hq hN hN1)
  have h2 := congrArg χ h1
  rw [← aeval_algHom_apply, coe_aeval_eq_eval] at h2
  rw [hneg, Chebyshev.C_eval_neg, hN.neg_one_pow, neg_one_mul, h2, TriangularPair.phi,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, hg1, hg2,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  simp only [map_add, map_mul, map_smul, smul_eq_mul]
  change -((δ ^ N) ^ 2 * (c E * c F * (c kHalfInv * c lHalfInv)) +
    (c kHalfInv * c lHalf + c kHalf * c lHalfInv)) = _
  ring

/-- Let `S` be a subalgebra of `D_q B` that contains the `N`-th powers of the generators and
`H = K^(-1/2) L^(-1/2)`, for instance the centre.  For a character `χ` of `S` with the pair
`g = (g₊, g₋)` of values on the `N`-th powers, `(χ H) ^ N` is the upper left entry of `g₋ g₊`. -/
theorem character_boundaryElement_pow (hb : boundaryElement q ∈ S) :
    χ ⟨boundaryElement q, hb⟩ ^ N =
      ((TriangularPair.ofCharacter q N (χ.comp (Subalgebra.inclusion hS))).1.2 *
        (TriangularPair.ofCharacter q N (χ.comp (Subalgebra.inclusion hS))).1.1 :
          SL(2, k)).1 0 0 := by
  have hmem (g : BorelGenerator) : gen q g ^ N ∈ S :=
    hS (Algebra.subset_adjoin (by cases g <;> simp))
  have h1 : (⟨boundaryElement q, hb⟩ : S) ^ N = ⟨_, hmem kHalfInv⟩ * ⟨_, hmem lHalfInv⟩ :=
    Subtype.ext ((kHalfInv_commute_lHalfInv q).mul_pow N)
  rw [← map_pow, h1, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two]
  change _ = χ ⟨_, hmem lHalfInv⟩ * χ ⟨_, hmem kHalfInv⟩ + 0 * 0
  ring

end Character

end ComplementaryLemmas.BorelDouble
