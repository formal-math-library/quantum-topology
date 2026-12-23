/-
The Ohtsuki series of surgery on an algebraically split framed link.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.EvenColours
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LaurentSeries
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.OddColourValue
import Canon.Lemmas.WRT.OhtsukiCongruence.Inverse
import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.Skein.Slide.KirbyValue
import Mathlib.Data.Int.NatAbs
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Ohtsuki's congruences for algebraically split links

For a framed link with diagonal linking matrix, all framings `f_i` nonzero, there is one series
that is congruent modulo `(ζ - 1) ^ ((p - 1) / 2)` to `(|∏ f_i| / p)` times the surgery ratio in
the colours of odd dimension, for every large prime `p`.

Route: after Ohtsuki and Habiro, the cyclotomic expansion of the link with quadratic Gauss sums
replaced by the formal Gaussian transform.

## Main results

* `Canon.SpatialFramedLink.exists_series_oddColourValue_of_diagonal`
-/

noncomputable section

open Finset CyclotomicAdic LaurentPolynomial OhtsukiGauss

namespace Canon

/-- Two diagrams of one framed link have the same surgery ratio in the colours of odd
dimension. -/
theorem LinkDiagram.RepresentsFramed.oddColourValue_eq {D E : LinkDiagram}
    {F : SpatialFramedLink} (hD : D.RepresentsFramed F) (hE : E.RepresentsFramed F) (r : ℕ)
    (a : ℂˣ) : D.oddColourValue r a = E.oddColourValue r a := by
  rw [LinkDiagram.oddColourValue, LinkDiagram.oddColourValue, hD.indices_eq_inertia.1,
    hD.indices_eq_inertia.2, hE.indices_eq_inertia.1, hE.indices_eq_inertia.2,
    hD.bracketEval_evenKirbyBracket_eq, hE.bracketEval_evenKirbyBracket_eq]

variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)

/-- The bracket in the colours of odd dimension, through an expansion in the cyclotomic basis. -/
theorem LinkDiagram.bracketEval_evenKirbyBracket_eq_sum {D : LinkDiagram}
    {g : D.Component → ℤ} {c : (D.Component → ℕ) → ℤ[T;T⁻¹]}
    (hexp : ∀ (N : ℕ) (n : D.Component → ℕ), (∀ x, Even (n x)) → (∀ x, n x < N) →
      ∃ H : ℤ[T;T⁻¹],
        quantumSquare H = ∑ q ∈ Fintype.piFinset fun _ => range N,
          c q * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (q x) (n x) ∧
        D.coloredBracket (fun x => (n x : ℤ)) =
          T (∑ x, g x * ((n x : ℤ) * (n x + 2))) * quantumSquare (quantumSquare H))
    (hp2 : p ≠ 2) {a : ℂˣ} (ha : (a : ℂ) ^ 4 = ζ) :
    bracketEval a (D.evenKirbyBracket p) = ∑ q ∈ Fintype.piFinset fun _ => range p,
      bracketEval (halfRoot hζ) (c q) * ∏ x, colourSum hζ (g x) (q x) := by
  classical
  set v := halfRoot hζ
  simp only [evenKirbyBracket, map_sum, colourSum, ← Fin.sum_univ_eq_sum_range, Fintype.prod_sum,
    mul_sum]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun col => ?_
  obtain ⟨H, hH, hb⟩ := hexp p (fun x => 2 * (col x : ℕ)) (fun x => even_two_mul _)
    fun x => by have := (col x).2; omega
  rw [show (fun x => 2 * ((col x : ℕ) : ℤ)) = fun x => ((2 * (col x : ℕ) : ℕ) : ℤ) from
    funext fun x => by push_cast; rfl, map_mul, map_prod, hb, map_mul, bracketEval_T,
    bracketEval_quantumSquare, bracketEval_quantumSquare, sq_sq_eq hζ ha hp2,
    ← bracketEval_quantumSquare, hH, map_sum, mul_sum, mul_sum]
  have hpow : ∀ (e : D.Component → ℤ) (t : Finset D.Component),
      (a : ℂ) ^ (∑ x ∈ t, e x) = ∏ x ∈ t, (a : ℂ) ^ e x := fun e t => by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons x t hx ih => rw [sum_cons, prod_cons, zpow_add₀ a.ne_zero, ih]
  refine sum_congr rfl fun q _ => ?_
  rw [hpow, map_mul, map_prod]
  simp only [bracketEval_unknotColourValue_two_mul hζ ha hp2, bracketEval_cyclotomicBasis,
    prod_mul_distrib]
  rw [prod_congr rfl fun (x : D.Component) _ => show
    (a : ℂ) ^ (g x * (((2 * (col x : ℕ) : ℕ) : ℤ) * (((2 * (col x : ℕ) : ℕ) : ℤ) + 2))) =
      character hζ ((g x * ((col x : ℕ) * ((col x : ℕ) + 1)) : ℤ) : ZMod p) by
    rw [character_intCast hζ, show g x * (((2 * (col x : ℕ) : ℕ) : ℤ) * (((2 * (col x : ℕ) : ℕ) : ℤ) + 2)) =
      ((4 : ℕ) : ℤ) * (g x * ((col x : ℕ) * ((col x : ℕ) + 1))) by push_cast; ring, zpow_mul,
      zpow_natCast, ha]]
  ring

/-- The Legendre symbol of `|f|` times those of `f` and of its sign is `1`. -/
theorem legendre_natAbs_mul {f : ℤ} (hf : ¬ (p : ℤ) ∣ f) :
    legendre p (f.natAbs : ZMod p) * (legendre p (f : ZMod p) * legendre p (f.sign : ZMod p)) =
      1 := by
  have hne : (f : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [mul_left_comm, ← map_mul,
    show (f.natAbs : ZMod p) * (f.sign : ZMod p) = f by
      rw [← Int.cast_natCast, ← Int.cast_mul, mul_comm, Int.sign_mul_natAbs]]
  rw [← map_mul, ← sq]
  simp [quadraticChar_sq_one' hne]

/-- The ratio of the colour sum for the framing `f` to the one for its sign. -/
theorem colourSum_div_colourSum_sign (hp2 : p ≠ 2) {f : ℤ} (hf : ¬ (p : ℤ) ∣ f) {k : ℕ}
    (hk : 2 * k + 1 < p) :
    colourSum hζ f k / colourSum hζ f.sign 0 = legendre p (f : ZMod p) * legendre p (f.sign : ZMod p) *
      (termValue hζ f k * (termValue hζ f.sign 0)⁻¹) := by
  have hf0 : f ≠ 0 := fun h => hf (h ▸ dvd_zero _)
  have hs : ¬ (p : ℤ) ∣ f.sign := fun h => hp.out.ne_one (Nat.dvd_one.1 (by
    simpa [Int.natAbs_sign_of_ne_zero hf0] using Int.natAbs_dvd_natAbs.2 h))
  have hne : (f.sign : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hne' : (f : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsq : legendre p (f.sign : ZMod p) * legendre p (f.sign : ZMod p) = 1 := by
    rw [← map_mul, ← sq]; simp [quadraticChar_sq_one' hne]
  have h1 := two_mul_colourSum hζ hp2 hf hk
  have h2 := two_mul_colourSum hζ hp2 hs (k := 0) (by have := hp.out.two_le; omega)
  have hG := sum_addChar_sq_ne_zero hζ hp2 hne
  rw [sum_addChar_sq hζ hp2 hne'] at h1
  rw [sum_addChar_sq hζ hp2 hne] at h2 hG
  have hroot := root_sub_one_ne_zero hζ
  have hG' := right_ne_zero_of_mul hG
  rw [← mul_div_mul_left (colourSum hζ f k) _ (mul_ne_zero (two_ne_zero (α := ℂ)) hroot),
    show 2 * (ζ - 1) * colourSum hζ f k = 2 * colourSum hζ f k * (ζ - 1) by ring, h1,
    show 2 * (ζ - 1) * colourSum hζ f.sign 0 = 2 * colourSum hζ f.sign 0 * (ζ - 1) by ring, h2,
    ← div_eq_mul_inv, mul_assoc (legendre p (f : ZMod p)), mul_div_assoc]
  rw [show gaussSum (legendre p) (character hζ) * termValue hζ f k /
      (legendre p (f.sign : ZMod p) * gaussSum (legendre p) (character hζ) *
        termValue hζ f.sign 0) = (legendre p (f.sign : ZMod p))⁻¹ *
      (termValue hζ f k / termValue hζ f.sign 0) by field_simp,
    inv_eq_of_mul_eq_one_right hsq, mul_assoc]

namespace LinkDiagram

variable {D : LinkDiagram} {g : D.Component → ℤ} {c : (D.Component → ℕ) → ℤ[T;T⁻¹]}

omit hp in
/-- The coefficient of the trivial colours is `1` at `v = 1`. -/
theorem constantCoeff_laurentSeries_coefficient_zero
    (hexp : ∀ (N : ℕ) (n : D.Component → ℕ), (∀ x, Even (n x)) → (∀ x, n x < N) →
      ∃ H : ℤ[T;T⁻¹],
        quantumSquare H = ∑ q ∈ Fintype.piFinset fun _ => range N,
          c q * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (q x) (n x) ∧
        D.coloredBracket (fun x => (n x : ℤ)) =
          T (∑ x, g x * ((n x : ℤ) * (n x + 2))) * quantumSquare (quantumSquare H)) :
    PowerSeries.constantCoeff (laurentSeries (c fun _ => 0)) = 1 := by
  classical
  set ε : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) with hε
  have hqs : ∀ f, ε (quantumSquare f) = ε f := fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => simp [map_add, hf, hg]
    | C_mul_T n a => simp [ε, quantumSquare, map_mul, eval₂_T, T_unit_zpow]
  obtain ⟨H, hH, hb⟩ := hexp 1 (fun _ => 0) (fun _ => ⟨0, rfl⟩) fun _ => one_pos
  simp only [Nat.cast_zero, zero_mul, mul_zero, sum_const_zero, T_zero, one_mul] at hb
  rw [coloredBracket_zero, kauffmanBracket_cable_zero] at hb
  have hq0 : (Fintype.piFinset fun _ : D.Component => range 1) = {fun _ => 0} := by
    ext q
    simp [funext_iff]
  rw [hq0, sum_singleton] at hH
  have h := congrArg ε hH
  have h' := congrArg ε hb
  rw [map_one, hqs, hqs] at h'
  rw [hqs, map_mul, map_prod] at h
  simp only [cyclotomicBasis_zero_zero, map_one, prod_const_one, mul_one] at h
  rw [constantCoeff_laurentSeries, ← hε, ← h, ← h', Int.cast_one]

/-- The Legendre symbol times the surgery ratio, as a sum over the cyclotomic basis. -/
theorem jacobiSym_mul_oddColourValue_eq (hp2 : p ≠ 2)
    (hlk : D.doubledLinkingMatrix = Matrix.diagonal fun x => 2 * g x)
    (hdiv : ∀ q x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * q x + 1 : ℕ) (q x) *
        qNat (isUnit_T (R := ℤ) 1).unit (q x + 1) ∣ c q)
    (hexp : ∀ (N : ℕ) (n : D.Component → ℕ), (∀ x, Even (n x)) → (∀ x, n x < N) →
      ∃ H : ℤ[T;T⁻¹],
        quantumSquare H = ∑ q ∈ Fintype.piFinset fun _ => range N,
          c q * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (q x) (n x) ∧
        D.coloredBracket (fun x => (n x : ℤ)) =
          T (∑ x, g x * ((n x : ℤ) * (n x + 2))) * quantumSquare (quantumSquare H))
    (hg : ∀ x, ¬ (p : ℤ) ∣ g x) {a : ℂˣ} (ha : (a : ℂ) ^ 4 = ζ) :
    (jacobiSym ((∏ x, (g x).natAbs : ℕ) : ℤ) p : ℂ) * D.oddColourValue p a =
      ∑ q ∈ Fintype.piFinset fun _ : D.Component => range ((p - 1) / 2),
        bracketEval (halfRoot hζ) (c q) *
          ∏ x, termValue hζ (g x) (q x) * (termValue hζ (g x).sign 0)⁻¹ := by
  classical
  have hg0 : ∀ x, g x ≠ 0 := fun x h => hg x (h ▸ dvd_zero _)
  obtain ⟨hpos, hneg⟩ := indices_of_diagonal hlk
  have hden : bracketEval a (curl.evenKirbyBracket p) ^ D.positiveIndex *
      bracketEval a (curl.mirror.evenKirbyBracket p) ^ D.negativeIndex =
      ∏ x, colourSum hζ (g x).sign 0 := by
    rw [bracketEval_evenKirbyBracket_curl hζ ha hp2,
      bracketEval_evenKirbyBracket_curl_mirror hζ ha hp2, hpos, hneg,
      Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
      ← prod_filter_mul_prod_filter_not univ fun x => 0 < g x,
      prod_congr rfl fun x hx => show colourSum hζ (g x).sign 0 = colourSum hζ 1 0 by
        rw [Int.sign_eq_one_of_pos (mem_filter.1 hx).2], prod_const,
      prod_congr rfl fun x hx => show colourSum hζ (g x).sign 0 = colourSum hζ (-1) 0 by
        rw [Int.sign_eq_neg_one_of_neg (lt_of_le_of_ne (not_lt.1 (mem_filter.1 hx).2)
          (hg0 _))], prod_const]
    congr 3
    · ext y; simp
    · ext y
      have := hg0 y
      simp
      omega
  have hJ : (jacobiSym ((∏ x, (g x).natAbs : ℕ) : ℤ) p : ℂ) =
      ∏ x, legendre p ((g x).natAbs : ZMod p) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast, Nat.cast_prod,
      map_prod, Int.cast_prod]
    exact prod_congr rfl fun x _ => rfl
  rw [oddColourValue, hden, bracketEval_evenKirbyBracket_eq_sum hζ hexp hp2 ha, hJ, sum_div,
    mul_sum]
  refine (sum_subset (fun q hq => Fintype.mem_piFinset.2 fun y => mem_range.2 (by
    have := mem_range.1 (Fintype.mem_piFinset.1 hq y); omega)) fun q hq hq' => ?_).symm.trans
      (sum_congr rfl fun q hq => ?_)
  · obtain ⟨y, hy⟩ : ∃ y, (p - 1) / 2 ≤ q y := by
      by_contra! h
      exact hq' (Fintype.mem_piFinset.2 fun y => mem_range.2 (h y))
    have hyp := mem_range.1 (Fintype.mem_piFinset.1 hq y)
    obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two hp2
    rcases Nat.lt_or_ge (q y + 1) p with hlt | hge
    · rw [bracketEval_half_eq_zero hζ (k := q y) (by omega) (by omega) (hdiv q y)]
      ring
    · have h0 : colourSum hζ (g y) (q y) = 0 := sum_eq_zero fun i hi => by
        rw [cyclotomicBasis_eq_zero_of_lt _ (by have := mem_range.1 hi; omega)]
        ring
      rw [show ∏ x, colourSum hζ (g x) (q x) = 0 from prod_eq_zero (mem_univ y) h0]
      ring
  · rw [mul_div_assoc, ← prod_div_distrib, mul_left_comm, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun y _ => ?_
    have := mem_range.1 (Fintype.mem_piFinset.1 hq y)
    rw [colourSum_div_colourSum_sign hζ hp2 (hg _) (by omega), ← mul_assoc,
      legendre_natAbs_mul (hg _), one_mul]

end LinkDiagram

namespace SpatialFramedLink

/-- The series of the ratio of colour sums. -/
def ratioSeries (f : ℤ) (k : ℕ) : PowerSeries ℚ :=
  termSeries f k * (termSeries f.sign 0)⁻¹

/-- The ratio for the trivial basis element begins with `1 / |f|`. -/
theorem constantCoeff_ratioSeries_zero {f : ℤ} (hf : f ≠ 0) :
    PowerSeries.constantCoeff (ratioSeries f 0) = (f.natAbs : ℚ)⁻¹ := by
  rw [ratioSeries, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_termSeries_zero,
    constantCoeff_termSeries_zero]
  rcases lt_or_gt_of_ne hf with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Nat.cast_natAbs, abs_of_neg h]
    push_cast
    field_simp
  · rw [Int.sign_eq_one_of_pos h, Nat.cast_natAbs, abs_of_pos h]
    push_cast
    field_simp

variable {D : LinkDiagram}

/-- The expansion, read as a series, from the coefficients `c` and the framings `g`. -/
def expansionSeries (g : D.Component → ℤ) (c : (D.Component → ℕ) → ℤ[T;T⁻¹]) (N : ℕ) :
    PowerSeries ℚ :=
  ∑ q ∈ Fintype.piFinset fun _ : D.Component => range N,
    laurentSeries (c q) * ∏ y, ratioSeries (g y) (q y)

/-- The coefficient of `X ^ n` involves the basis elements up to `n` alone. -/
theorem coeff_expansionSeries_eq {g : D.Component → ℤ} {c : (D.Component → ℕ) → ℤ[T;T⁻¹]}
    (hdiv : ∀ q x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * q x + 1 : ℕ) (q x) *
      qNat (isUnit_T (R := ℤ) 1).unit (q x + 1) ∣ c q) {n N : ℕ} (hN : n < N) :
    PowerSeries.coeff n (expansionSeries g c N) =
      PowerSeries.coeff n (expansionSeries g c (n + 1)) := by
  classical
  simp only [expansionSeries, map_sum]
  refine (sum_subset (fun q hq => Fintype.mem_piFinset.2 fun y => mem_range.2
    ((mem_range.1 (Fintype.mem_piFinset.1 hq y)).trans_le hN)) fun q _ hq => ?_).symm
  obtain ⟨y, hy⟩ : ∃ y, n + 1 ≤ q y := by
    by_contra! h
    exact hq (Fintype.mem_piFinset.2 fun y => mem_range.2 (h y))
  exact PowerSeries.X_pow_dvd_iff.1 ((X_pow_dvd_laurentSeries (hdiv q y)).mul_right _) n hy

/-- The series of the expansion in the cyclotomic basis. -/
def expansionLimit (g : D.Component → ℤ) (c : (D.Component → ℕ) → ℤ[T;T⁻¹]) : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (expansionSeries g c (n + 1))

/-- Ohtsuki's congruences for the series of an expansion in the cyclotomic basis, at every large
prime. -/
theorem isCongr_expansionLimit {g : D.Component → ℤ} {c : (D.Component → ℕ) → ℤ[T;T⁻¹]}
    (hlk : D.doubledLinkingMatrix = Matrix.diagonal fun x => 2 * g x)
    (hdiv : ∀ q x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * q x + 1 : ℕ) (q x) *
      qNat (isUnit_T (R := ℤ) 1).unit (q x + 1) ∣ c q)
    (hexp : ∀ (N : ℕ) (n : D.Component → ℕ), (∀ x, Even (n x)) → (∀ x, n x < N) →
      ∃ H : ℤ[T;T⁻¹],
        quantumSquare H = ∑ q ∈ Fintype.piFinset fun _ => range N,
          c q * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (q x) (n x) ∧
        D.coloredBracket (fun x => (n x : ℤ)) =
          T (∑ x, g x * ((n x : ℤ) * (n x + 2))) * quantumSquare (quantumSquare H))
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hg : ∀ x, ¬ (p : ℤ) ∣ g x) {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) :
    IsCongr p ((a : ℂ) ^ 4) ((p - 1) / 2) (expansionLimit g c)
      ((jacobiSym ((∏ x, (g x).natAbs : ℕ) : ℤ) p : ℂ) * D.oddColourValue p a) := by
  classical
  have hp : p.Prime := Fact.out
  have hg0 : ∀ x, g x ≠ 0 := fun x h => hg x (h ▸ dvd_zero _)
  have hζ : IsPrimitiveRoot ((a : ℂ) ^ 4) p := by
    rw [show 4 = 2 * 2 from rfl, pow_mul]
    exact (ha.pow (by have := hp.pos; omega) rfl).pow_of_coprime 2
      ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  rw [LinkDiagram.jacobiSym_mul_oddColourValue_eq hζ hp2 hlk hdiv hexp hg rfl]
  have hsum : IsCongr p ((a : ℂ) ^ 4) ((p - 1) / 2)
      (expansionSeries g c ((p - 1) / 2))
      (∑ q ∈ Fintype.piFinset fun _ : D.Component => range ((p - 1) / 2),
        bracketEval (halfRoot hζ) (c q) *
          ∏ y, termValue hζ (g y) (q y) * (termValue hζ (g y).sign 0)⁻¹) := by
    refine isCongr_sum _ _ _ fun q hq =>
      ((isCongr_bracketEval hζ hp2 (c q)).mono (by omega)).mul (isCongr_prod _ _ _ fun y _ => ?_)
    have := mem_range.1 (Fintype.mem_piFinset.1 hq y)
    have hs : ¬ (p : ℤ) ∣ (g y).sign := fun h => hp.ne_one (Nat.dvd_one.1 (by
      simpa [Int.natAbs_sign_of_ne_zero (hg0 y)] using Int.natAbs_dvd_natAbs.2 h))
    exact ((isCongr_termValue hζ hp2 (hg _) (by omega)).mono (by omega)).mul
      ((isCongr_inv_termValue_zero hζ hp2 hs).mono (by omega))
  have hcoeff : ∀ k : ℕ, k < (p - 1) / 2 → PowerSeries.coeff k (expansionLimit g c) =
      PowerSeries.coeff k (expansionSeries g c ((p - 1) / 2)) := fun k hk => by
    rw [expansionLimit, PowerSeries.coeff_mk, coeff_expansionSeries_eq hdiv hk]
  refine ⟨fun k hk => (hcoeff k hk).symm ▸ hsum.1 k hk, ?_⟩
  rw [partialSum]
  simp only [sum_congr rfl fun (k : ℕ) hk => congrArg
    (fun (y : ℚ) => (y : ℂ) * ((a : ℂ) ^ 4 - 1) ^ k) (hcoeff k (mem_range.1 hk))]
  exact hsum.2

/-- Ohtsuki's congruences for surgery on an algebraically split framed link with nonzero
framings. -/
theorem exists_series_oddColourValue_of_diagonal (L : SpatialFramedLink)
    (g : Fin L.numComponents → ℤ) (hg0 : ∀ i, g i ≠ 0)
    (hL : L.linkingMatrix = Matrix.diagonal g) :
    ∃ (x : PowerSeries ℚ) (P : ℕ),
      PowerSeries.constantCoeff x = ((∏ i, g i).natAbs : ℚ)⁻¹ ∧
      ∀ (p : ℕ) [Fact p.Prime], P < p → ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * p) →
        ∀ D : LinkDiagram, D.RepresentsFramed L →
          IsCongr p ((a : ℂ) ^ 4) ((p - 1) / 2) x
            ((jacobiSym ((∏ i, g i).natAbs : ℤ) p : ℂ) * D.oddColourValue p a) := by
  classical
  obtain ⟨D₀, hD₀⟩ := L.exists_representsFramed
  obtain ⟨κ, c, hlk, hdiv, hexp⟩ := L.exists_evenColour_expansion g hL hD₀
  have hnat : (∏ i, g i).natAbs = ∏ y, (g (κ y)).natAbs := by
    rw [← κ.prod_comp]
    exact map_prod Int.natAbsHom _ _
  refine ⟨expansionLimit (g ∘ κ) c, 2 + ∑ i, (g i).natAbs, ?_, fun p hp hP a ha D hD => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expansionLimit, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, expansionSeries,
      show (Fintype.piFinset fun _ : D₀.Component => range (0 + 1)) = {fun _ => 0} by
        ext q; simp [funext_iff],
      sum_singleton, map_mul, map_prod,
      LinkDiagram.constantCoeff_laurentSeries_coefficient_zero hexp, one_mul, hnat, Nat.cast_prod,
      ← prod_inv_distrib]
    exact prod_congr rfl fun y _ => constantCoeff_ratioSeries_zero (hg0 (κ y))
  have hp2 : p ≠ 2 := by omega
  have hgp : ∀ i, ¬ (p : ℤ) ∣ g i := fun i hd => by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 (hg0 i)) (Int.natCast_dvd.1 hd)
    have h2 := single_le_sum (f := fun i => (g i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  rw [hD.oddColourValue_eq hD₀, hnat]
  exact isCongr_expansionLimit hlk hdiv hexp p hp2 (fun x => hgp _) ha

end SpatialFramedLink

end Canon
