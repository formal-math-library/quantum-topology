/-
The coloured invariants of a knot, twisted, are functions of a² and q².
-/
import Canon.KnotContact.Proofs.ConjectureProofs.BraidingParity
import Canon.Lemmas.Homfly.SymmetricColoured.QDeformedExists
import Canon.Lemmas.Homfly.SymmetricColoured.ValueFormula
import Canon.Lemmas.Homfly.SymmetricColoured.WeightTraceMultisum

/-!
# Integrality of the coloured invariants of a knot

The state sum of a word with an even number of letters does not see the sign of `v`, and
`colourDim` of a vector of total `k n` changes by `(-1) ^ (k n)` under `v ↦ -v` and under
`a ↦ -a`. So for a knot presented by a word of writhe zero on `k` strands `a ^ (k n) q ^ (k n) P n`
is fixed by both changes of sign and lies in `ℚ(a², q²)`: this is the clause on integer exponents
of `KnotContact.aenv_conjecture`.
-/

noncomputable section

open scoped Manifold
open Finset Homfly Homfly.SymColour

namespace ConjectureProofs.AENV

section States

variable {K : Type*} [Field K] {k : ℕ}

/-- The pairing of two families of monomials over the increasing pairs of strands. -/
def statesPair (f g : Fin k → ℕ →₀ ℕ) : ℕ :=
  ∑ s, ∑ t, if s < t then pairW (f s) (g t) else 0

/-- The pairing is additive in the first family. -/
theorem statesPair_add_left (f f' g : Fin k → ℕ →₀ ℕ) :
    statesPair (f + f') g = statesPair f g + statesPair f' g := by
  simp only [statesPair, Pi.add_apply, map_add, AddMonoidHom.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by split_ifs <;> simp

/-- The pairing is additive in the second family. -/
theorem statesPair_add_right (f g g' : Fin k → ℕ →₀ ℕ) :
    statesPair f (g + g') = statesPair f g + statesPair f g' := by
  simp only [statesPair, Pi.add_apply, map_add, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by split_ifs <;> simp

/-- The pairing with one strand on the left. -/
theorem statesPair_single_left (L : Fin k) (x : ℕ →₀ ℕ) (g : Fin k → ℕ →₀ ℕ) :
    statesPair (Pi.single L x) g = pairW x (∑ t, if L < t then g t else 0) := by
  rw [statesPair, sum_eq_single L (fun s _ hs => by simp [hs]) (by simp), map_sum,
    Pi.single_eq_same]
  exact sum_congr rfl fun t _ => by split_ifs <;> simp

/-- The pairing with one strand on the right. -/
theorem statesPair_single_right (R : Fin k) (y : ℕ →₀ ℕ) (f : Fin k → ℕ →₀ ℕ) :
    statesPair f (Pi.single R y) = pairW (∑ s, if s < R then f s else 0) y := by
  rw [statesPair, map_sum, AddMonoidHom.finsetSum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single R (fun t _ ht => by simp [ht]) (by simp), Pi.single_eq_same]
  split_ifs <;> simp

/-- Exchanging the monomials of two neighbouring strands within their sum. -/
theorem statesPair_update (l : Fin (k - 1) × Bool) (f : Fin k → ℕ →₀ ℕ) (p q : ℕ →₀ ℕ)
    (h : p + q = f (siteLeft l) + f (siteRight l)) :
    let g := Function.update (Function.update f (siteLeft l) p) (siteRight l) q
    statesPair f f + pairW p q =
      statesPair g g + pairW (f (siteLeft l)) (f (siteRight l)) := by
  classical
  intro g
  set L : Fin k := siteLeft l with hL
  set R : Fin k := siteRight l with hR
  have hne : L ≠ R := siteLeft_ne_siteRight l
  have hLR : (R : ℕ) = L + 1 := rfl
  set base := Function.update (Function.update f L 0) R 0 with hbase
  have key : ∀ (u : Fin k → ℕ →₀ ℕ), (∀ j, j ≠ L → j ≠ R → u j = f j) →
      u = base + Pi.single L (u L) + Pi.single R (u R) := by
    intro u hu
    funext j
    by_cases h1 : j = R
    · subst h1
      simp [hbase, hne.symm]
    · by_cases h2 : j = L
      · subst h2
        simp [hbase, hne]
      · simp [hbase, h1, h2, hu j h2 h1]
  have bL : base L = 0 := by simp [hbase, hne]
  have bR : base R = 0 := by simp [hbase]
  have hlow : (∑ s, if s < R then base s else 0) = ∑ s, if s < L then base s else 0 := by
    refine sum_congr rfl fun s _ => ?_
    rcases eq_or_ne s L with rfl | hs
    · simp [bL]
    · have : (s : ℕ) ≠ L := fun e => hs (Fin.ext e)
      simp only [Fin.lt_def]
      exact if_congr (by omega) rfl rfl
  have hup : (∑ t, if L < t then base t else 0) = ∑ t, if R < t then base t else 0 := by
    refine sum_congr rfl fun t _ => ?_
    rcases eq_or_ne t R with rfl | ht
    · simp [bR]
    · have : (t : ℕ) ≠ R := fun e => ht (Fin.ext e)
      simp only [Fin.lt_def]
      exact if_congr (by omega) rfl rfl
  have expand : ∀ x y : ℕ →₀ ℕ,
      statesPair (base + Pi.single L x + Pi.single R y) (base + Pi.single L x + Pi.single R y) =
        statesPair base base + pairW (∑ s, if s < L then base s else 0) (x + y) +
          pairW (x + y) (∑ t, if R < t then base t else 0) + pairW x y := by
    intro x y
    have es : ∀ (A B : Fin k) (u w : ℕ →₀ ℕ), statesPair (Pi.single A u) (Pi.single B w) =
        if A < B then pairW u w else 0 := by
      intro A B u w
      rw [statesPair_single_left,
        sum_eq_single B (fun t _ ht => by simp [ht]) (by simp), Pi.single_eq_same]
      split_ifs <;> simp
    have hlt : L < R := Fin.lt_def.2 (by omega)
    simp only [statesPair_add_left, statesPair_add_right, es, lt_irrefl, if_false, hlt, if_true,
      not_lt.2 hlt.le, statesPair_single_left L x base, statesPair_single_left R y base,
      statesPair_single_right L x base, statesPair_single_right R y base, hlow, hup, map_add,
      AddMonoidHom.add_apply]
    ring
  have gj : ∀ j, j ≠ L → j ≠ R → g j = f j := fun j h1 h2 => by
    show Function.update (Function.update f L p) R q j = f j
    simp [h1, h2]
  have gL : g L = p := by
    show Function.update (Function.update f L p) R q L = p
    simp [hne]
  have gR : g R = q := by
    show Function.update (Function.update f L p) R q R = q
    simp
  have e2 := key g gj
  rw [gL, gR] at e2
  have F1 :=
    (congrArg (fun u => statesPair u u) (key f fun _ _ _ => rfl)).trans (expand (f L) (f R))
  have F2 := (congrArg (fun u => statesPair u u) e2).trans (expand p q)
  rw [← h] at F1
  omega

/-- The states with the given number of boxes on every strand. -/
def levelStates (k n : ℕ) : Set (Fin k → ℕ →₀ ℕ) :=
  {f | ∀ j, (f j).degree = n}

/-- The diagonal change of signs of a combination of states. -/
def stateGauge (K : Type*) [Field K] (k : ℕ) :
    ((Fin k → ℕ →₀ ℕ) →₀ K) →ₗ[K] ((Fin k → ℕ →₀ ℕ) →₀ K) :=
  Finsupp.linearCombination K fun f => Finsupp.single f ((-1 : K) ^ (statesPair f f : ℤ))

/-- The gauge on a single state. -/
theorem stateGauge_single (f : Fin k → ℕ →₀ ℕ) (c : K) :
    stateGauge K k (Finsupp.single f c) =
      Finsupp.single f ((-1 : K) ^ (statesPair f f : ℤ) * c) := by
  simp [stateGauge, mul_comm]

/-- The gauge at one state. -/
theorem stateGauge_apply (T : (Fin k → ℕ →₀ ℕ) →₀ K) (f : Fin k → ℕ →₀ ℕ) :
    stateGauge K k T f = (-1 : K) ^ (statesPair f f : ℤ) * T f := by
  classical
  induction T using Finsupp.induction_linear with
  | zero => simp
  | add S S' h h' => simp [h, h', mul_add]
  | single g c =>
    rw [stateGauge_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hg
    · rw [hg]
    · rw [mul_zero]

/-- A letter at the negated parameter, with the numbers of boxes of its image. -/
theorem symSite_neg (v : Kˣ) (n : ℕ) (l : Fin (k - 1) × Bool) {T : (Fin k → ℕ →₀ ℕ) →₀ K}
    (hT : T ∈ Finsupp.supported K K (levelStates k n)) :
    symSite (-v) l (stateGauge K k T) =
        (-1 : K) ^ ((n : ℤ) * n) • stateGauge K k (symSite v l T) ∧
      symSite v l T ∈ Finsupp.supported K K (levelStates k n) := by
  classical
  set x := siteLeft l
  set y := siteRight l
  have hpair : ∀ f ∈ levelStates k n,
      sitePair (-v) l (f x) (f y) = (-1 : K) ^ ((n : ℤ) * n + pairW (f x) (f y)) •
        pairGauge K (sitePair v l (f x) (f y)) ∧
      sitePair v l (f x) (f y) ∈ Finsupp.supported K K (pairsOf (f x + f y) n) := by
    intro f hf
    unfold sitePair
    split_ifs
    · have := symBraid_neg v (f x) (f y)
      rw [hf x, hf y] at this
      exact this
    · have := symBraidInv_neg v (f x) (f y)
      rw [hf x, hf y] at this
      exact this
  have hsingle : ∀ f ∈ levelStates k n,
      symSite (-v) l (stateGauge K k (Finsupp.single f 1)) =
          (-1 : K) ^ ((n : ℤ) * n) • stateGauge K k (symSite v l (Finsupp.single f 1)) ∧
        symSite v l (Finsupp.single f 1) ∈ Finsupp.supported K K (levelStates k n) := by
    intro f hf
    obtain ⟨e, hs⟩ := hpair f hf
    rw [stateGauge_single, mul_one, ← Finsupp.smul_single_one f ((-1 : K) ^ (statesPair f f : ℤ)),
      map_smul, symSite_single, symSite_single, e]
    set upd := fun p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) => Function.update (Function.update f x p.1) y p.2
    refine ⟨?_, ?_⟩
    · rw [Finsupp.mapDomain_smul, smul_smul]
      rw [Finsupp.supported_eq_span_single] at hs
      refine LinearMap.eqOn_span'
        (f := ((-1 : K) ^ (statesPair f f : ℤ) *
            (-1 : K) ^ ((n : ℤ) * n + pairW (f x) (f y))) •
          (Finsupp.lmapDomain K K upd).comp (pairGauge K))
        (g := (-1 : K) ^ ((n : ℤ) * n) • (stateGauge K k).comp (Finsupp.lmapDomain K K upd)) ?_ hs
      rintro _ ⟨⟨p, q⟩, ⟨hpq, -⟩, rfl⟩
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, pairGauge_single,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, stateGauge_single, mul_one,
        Finsupp.smul_single, smul_eq_mul]
      congr 1
      simp only [← zpow_add₀ (show (-1 : K) ≠ 0 by simp)]
      have := congrArg (Nat.cast : ℕ → ℤ) (statesPair_update l f p q hpq)
      push_cast at this
      exact negOne_zpow_congr ⟨(statesPair f f : ℤ) + pairW p q -
        statesPair (upd (p, q)) (upd (p, q)), by simp only [upd, x, y] at this ⊢; linarith⟩
    · intro g hg
      obtain ⟨p, hp, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support (mem_coe.1 hg))
      obtain ⟨hsum, hdeg⟩ := hs (mem_coe.2 hp)
      intro j
      have hq : p.2.degree = n := by
        have := congrArg Finsupp.degree hsum
        rw [map_add, map_add, hdeg, hf x, hf y] at this
        omega
      simp only [upd]
      by_cases h1 : j = y
      · subst h1
        simp [hq]
      · by_cases h2 : j = x
        · subst h2
          simp [h1, hdeg]
        · simp [h1, h2, hf j]
  rw [Finsupp.supported_eq_span_single] at hT
  refine ⟨?_, ?_⟩
  · refine LinearMap.eqOn_span' (f := (symSite (-v) l).comp (stateGauge K k))
      (g := (-1 : K) ^ ((n : ℤ) * n) • (stateGauge K k).comp (symSite v l)) ?_ hT
    rintro _ ⟨f, hf, rfl⟩
    exact (hsingle f hf).1
  · refine (Submodule.map_span_le (symSite v l) _ _).2 ?_ (Submodule.mem_map_of_mem hT)
    rintro _ ⟨f, hf, rfl⟩
    exact (hsingle f hf).2

/-- A word at the negated parameter. -/
theorem symWord_neg (v : Kˣ) (n : ℕ) : ∀ (w : List (Fin (k - 1) × Bool))
    {T : (Fin k → ℕ →₀ ℕ) →₀ K}, T ∈ Finsupp.supported K K (levelStates k n) →
      symWord (-v) w (stateGauge K k T) =
        (-1 : K) ^ ((n : ℤ) * n * w.length) • stateGauge K k (symWord v w T)
  | [], T, _ => by simp [symWord]
  | l :: w, T, hT => by
    obtain ⟨e, hm⟩ := symSite_neg v n l hT
    simp only [symWord, LinearMap.comp_apply, e, map_smul, symWord_neg v n w hm, smul_smul,
      ← zpow_add₀ (show (-1 : K) ≠ 0 by simp), List.length_cons]
    congr 2
    push_cast
    ring

/-- **The weight traces of a word with an even number of letters do not see the sign of `v`.** -/
theorem weightTrace_neg (v : Kˣ) (n : ℕ) (w : List (Fin (k - 1) × Bool)) (hw : Even w.length)
    (μ : ℕ →₀ ℕ) : weightTrace (-v) n w μ = weightTrace v n w μ := by
  classical
  refine sum_congr rfl fun f hf => ?_
  have hlev : f ∈ levelStates k n := fun j => by
    have := (mem_filter.1 hf).2 j
    rwa [Finsupp.degree_apply]
  have h := DFunLike.congr_fun
    (symWord_neg v n w (Finsupp.single_mem_supported K (1 : K) hlev)) f
  rw [stateGauge_single, mul_one, ← Finsupp.smul_single_one f ((-1 : K) ^ (statesPair f f : ℤ)),
    map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    stateGauge_apply, smul_eq_mul, smul_eq_mul,
    (((Int.even_coe_nat _).2 hw).mul_left ((n : ℤ) * n)).neg_one_zpow, one_mul] at h
  exact mul_left_cancel₀ (zpow_ne_zero _ (by simp)) h

/-- A shifted quantum integer at the negated parameter. -/
theorem shiftedQInt_neg_unit (v a : Kˣ) (c : ℤ) :
    shiftedQInt (-v) a c = (-1 : K) ^ (c + 1) * shiftedQInt v a c := by
  simp only [shiftedQInt, Units.val_mul, val_neg_zpow, Units.val_neg, inv_neg,
    zpow_neg (-1 : K), ← inv_zpow, inv_one]
  rw [zpow_add₀ (by simp), zpow_one, neg_sub_neg, ← neg_sub (v : K), div_neg]
  ring

/-- A shifted quantum integer at the negated `a`. -/
theorem shiftedQInt_neg_var (v a : Kˣ) (c : ℤ) :
    shiftedQInt v (-a) c = -shiftedQInt v a c := by
  simp only [shiftedQInt, Units.val_mul, Units.val_neg, inv_neg]
  ring

/-- `colourDim` at the negated parameter. -/
theorem colourDim_neg_unit (v a : Kˣ) (k : ℕ) (l : ℕ → ℕ) :
    colourDim (-v) a k l = (-1 : K) ^ (∑ i ∈ range k, (l i : ℤ)) * colourDim v a k l := by
  have h1 : (-1 : K) ≠ 0 := by simp
  have e : ∀ i, ∀ j ∈ Ico (i + 1) k,
      qInt (-v) ((l i : ℤ) - l j + j - i) / qInt (-v) ((j : ℤ) - i) =
        (-1 : K) ^ ((l i : ℤ) + l j) *
          (qInt v ((l i : ℤ) - l j + j - i) / qInt v ((j : ℤ) - i)) := by
    intro i j _
    rw [qInt_neg_unit, qInt_neg_unit, mul_div_mul_comm, ← zpow_sub₀ h1]
    exact congrArg (· * _) (negOne_zpow_congr ⟨-(l j : ℤ), by ring⟩)
  have e' : ∀ i t : ℕ, shiftedQInt (-v) a ((t : ℤ) - i) / qInt (-v) ((k : ℤ) - i + t) =
      (-1 : K) ^ (k : ℤ) * (shiftedQInt v a ((t : ℤ) - i) / qInt v ((k : ℤ) - i + t)) := by
    intro i t
    rw [shiftedQInt_neg_unit, qInt_neg_unit, mul_div_mul_comm, ← zpow_sub₀ h1]
    exact congrArg (· * _) (negOne_zpow_congr ⟨-(k : ℤ), by ring⟩)
  have es : ∀ (s : Finset ℕ) (g : ℕ → ℤ), ∏ i ∈ s, (-1 : K) ^ g i = (-1 : K) ^ (∑ i ∈ s, g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ h1]
  rw [colourDim, colourDim]
  simp only [prod_congr rfl (e _), e', prod_mul_distrib, es, mul_assoc]
  rw [show ∀ a b c d : K, a * (b * (c * d)) = a * c * (b * d) from fun a b c d => by ring,
    ← zpow_add₀ h1]
  congr 1
  refine negOne_zpow_congr ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  -- the pairs give `(k - 1) |l|` and the rows `k |l|`
  have hk : ∑ i ∈ range k, ∑ j ∈ Ico (i + 1) k, ((l i : ℤ) + l j) =
      ((k : ℤ) - 1) * ∑ i ∈ range k, (l i : ℤ) := by
    clear e e' es
    induction k with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ (fun i => (l i : ℤ)), Ico_self, sum_empty, add_zero]
      rw [sum_congr rfl fun i hi => sum_Ico_succ_top (by rw [mem_range] at hi; omega) _,
        sum_add_distrib, ih, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hk ⊢
  rw [hk, ← sum_mul]
  exact ⟨((k : ℤ) - 1) * ∑ i ∈ range k, (l i : ℤ), by ring⟩

/-- `colourDim` at the negated `a`. -/
theorem colourDim_neg_var (v a : Kˣ) (k : ℕ) (l : ℕ → ℕ) :
    colourDim v (-a) k l = (-1 : K) ^ (∑ i ∈ range k, l i) * colourDim v a k l := by
  simp only [colourDim, shiftedQInt_neg_var, neg_div, prod_neg, card_range, prod_mul_distrib,
    prod_pow_eq_pow_sum]
  ring

/-- The rows of `rowVectors` have their total. -/
theorem sum_extendRows {S : ℕ} {l : Fin k → ℕ} (hl : l ∈ rowVectors k S) :
    ∑ i ∈ range k, extendRows l i = S := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [extendRows, Fin.is_lt, dif_pos, Fin.eta]
  exact (mem_piAntidiag.1 (mem_filter.1 hl).1).1

/-- **The coloured sum at the negated parameter.** -/
theorem colouredSum_neg_unit (v a : Kˣ) (n : ℕ) (w : List (Fin (k - 1) × Bool))
    (hw : Even w.length) :
    colouredSum (-v) a n w = (-1 : K) ^ (k * n) * colouredSum v a n w := by
  rw [colouredSum, colouredSum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [colourDim_neg_unit]
  simp only [alternatingTrace, weightTraceInt, weightTrace_neg v n w hw]
  rw [← Nat.cast_sum, zpow_natCast, sum_extendRows hl]
  ring

/-- **The coloured sum at the negated `a`.** -/
theorem colouredSum_neg_var (v a : Kˣ) (n : ℕ) (w : List (Fin (k - 1) × Bool)) :
    colouredSum v (-a) n w = (-1 : K) ^ (k * n) * colouredSum v a n w := by
  rw [colouredSum, colouredSum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [colourDim_neg_var, sum_extendRows hl]
  ring

/-- A word of writhe zero has an even number of letters. -/
theorem even_length_of_wordWrithe (w : List (Fin (k - 1) × Bool))
    (hw : QuantumInvariant.wordWrithe w = 0) : Even w.length := by
  rw [QuantumInvariant.wordWrithe, Braid.BraidGroup.toAdd_exponentSum_mk, sub_eq_zero,
    Nat.cast_inj] at hw
  refine ⟨w.countP fun x => x.2 = true, ?_⟩
  rw [List.length_eq_countP_add_countP fun x => decide (x.2 = true)]
  congr 1
  rw [hw]
  exact List.countP_congr fun x _ => by simp

end States

open MvPolynomial in
/-- **Fixed elements.** An element of `ℚ(a, q)` fixed by `a ↦ -a` and by `q ↦ -q` is a rational
function of `a²` and `q²`. -/
theorem mem_closure_sq {x : AQField} (σ : Fin 2 → AQField →+* AQField)
    (hσ : ∀ e i, σ e (algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X i)) =
      (if i = e then -1 else 1) * algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X i))
    (hx : ∀ e, σ e x = x) :
    x ∈ Subfield.closure
      ({(AQField.a : AQField) ^ 2, (AQField.q : AQField) ^ 2} : Set AQField) := by
  classical
  set F := Subfield.closure ({(AQField.a : AQField) ^ 2, (AQField.q : AQField) ^ 2} : Set AQField)
    with hF
  set ι := algebraMap (MvPolynomial (Fin 2) ℚ) AQField
  let τ : Fin 2 → MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := fun e =>
    aeval fun i => (if i = e then -1 else 1) * X i
  have hcomm : ∀ e p, σ e (ι p) = ι (τ e p) := by
    intro e p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show τ e (C c) = C c by simp [τ]]
      exact DFunLike.congr_fun (RingHom.ext_rat (((σ e).comp ι).comp C) (ι.comp C)) c
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, hσ,
        show τ e (X i) = (if i = e then -1 else 1) * X i by simp [τ]]
      split_ifs <;> simp
  have hmon : ∀ e (p : MvPolynomial (Fin 2) ℚ) d,
      (τ e p).coeff d = (-1 : ℚ) ^ (d e) * p.coeff d := by
    intro e p d
    induction p using MvPolynomial.induction_on' with
    | monomial u c =>
      have : τ e (monomial u c) = monomial u ((-1 : ℚ) ^ (u e) * c) := by
        rw [monomial_eq, monomial_eq, map_mul, map_finsuppProd]
        simp only [τ, aeval_C, map_pow, aeval_X, mul_pow, Finsupp.prod, prod_mul_distrib]
        have : (∏ i ∈ u.support, (if i = e then -1 else 1 : MvPolynomial (Fin 2) ℚ) ^ u i) =
            (-1) ^ (u e) := by
          rw [prod_eq_single e (fun i _ hi => by simp [hi]) (fun he => by
            simp [Finsupp.notMem_support_iff.1 he]), if_pos rfl]
        rw [this, MvPolynomial.algebraMap_eq, map_mul, map_pow, map_neg, map_one]
        ring
      rw [this, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h]
      · rw [mul_zero]
    | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]
  have hττ : ∀ e e' p, τ e (τ e' p) = τ e' (τ e p) := fun e e' p => by
    ext d
    simp only [hmon]
    ring
  have hτ2 : ∀ e p, τ e (τ e p) = p := fun e p => by
    ext d
    rw [hmon, hmon, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hfix : ∀ p : MvPolynomial (Fin 2) ℚ, (∀ e, τ e p = p) → ι p ∈ F := by
    intro p hp
    rw [p.as_sum, map_sum]
    refine sum_mem fun d hd => ?_
    have heven : ∀ e, Even (d e) := by
      intro e
      by_contra h
      have h1 := hmon e p d
      rw [hp e, (Nat.not_even_iff_odd.1 h).neg_one_pow] at h1
      exact mem_support_iff.1 hd (by linarith)
    rw [monomial_eq, map_mul, map_finsuppProd]
    refine mul_mem ?_ (prod_mem fun i _ => ?_)
    · rw [show ι (C (p.coeff d)) = ((p.coeff d : ℚ) : AQField) from
        DFunLike.congr_fun (RingHom.ext_rat (ι.comp C) (Rat.castHom AQField)) _]
      exact SubfieldClass.ratCast_mem F _
    · obtain ⟨m, hm⟩ := heven i
      show ι (X i ^ d i) ∈ F
      rw [map_pow, hm, ← two_mul, pow_mul]
      refine pow_mem (Subfield.subset_closure ?_) _
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  obtain ⟨⟨p, d⟩, hpd⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) x
  set d₀ : MvPolynomial (Fin 2) ℚ := (d : MvPolynomial (Fin 2) ℚ)
  set N := d₀ * τ 0 d₀ * (τ 1 d₀ * τ 1 (τ 0 d₀)) with hN
  have hN0 : N ≠ 0 := by
    have hd0 : d₀ ≠ 0 := nonZeroDivisors.ne_zero d.2
    have hinj : ∀ e, Function.Injective (τ e) := fun e =>
      Function.LeftInverse.injective (hτ2 e)
    have h := fun (e : Fin 2) {z : MvPolynomial (Fin 2) ℚ} (hz : z ≠ 0) =>
      (map_ne_zero_iff (τ e) (hinj e)).2 hz
    exact mul_ne_zero (mul_ne_zero hd0 (h 0 hd0)) (mul_ne_zero (h 1 hd0) (h 1 (h 0 hd0)))
  have hNfix : ∀ e, τ e N = N := by
    intro e
    fin_cases e
    · simp only [hN, map_mul, Fin.zero_eta, hττ 0 1, hτ2]
      ring
    · simp only [hN, map_mul, Fin.mk_one, hτ2]
      ring
  set M := p * τ 0 d₀ * (τ 1 d₀ * τ 1 (τ 0 d₀)) with hM
  have hxN : x * ι N = ι M := by
    rw [hN, hM, map_mul, map_mul, map_mul ι (p * _), map_mul ι p, ← hpd]
    ring
  have hMfix : ∀ e, τ e M = M := by
    intro e
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField
    show ι (τ e M) = ι M
    rw [← hcomm, ← hxN, map_mul, hx, hcomm, hNfix]
  have hNne : ι N ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hN0
  rw [show x = ι M / ι N by rw [← hxN, mul_div_cancel_right₀ _ hNne]]
  exact div_mem (hfix M hMfix) (hfix N hNfix)

open MvPolynomial in
/-- **Integer exponents.** For some `c`, `d` the values `a ^ (c n) q ^ (d n) P n` of a knot are
rational functions of `a²` and `q²`. -/
theorem exists_integral {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly K P) :
    ∃ c d : ℤ, ∀ n : ℕ, ((AQField.a ^ (c * n) * AQField.q ^ (d * n) : AQFieldˣ) : AQField) * P n ∈
      Subfield.closure ({(AQField.a : AQField) ^ 2, (AQField.q : AQField) ^ 2} : Set AQField) := by
  obtain ⟨k, w, -, -, hw, hval⟩ := exists_word_eq_colouredSum hP
  have hinj : ∀ e : Fin 2, Function.Injective
      (aeval (fun i => (if i = e then -1 else 1) * X i) :
        MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ) := fun e =>
    Function.LeftInverse.injective (g := aeval fun i => (if i = e then -1 else 1) * X i) fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]
        split_ifs <;> simp
  let σ : Fin 2 → AQField →+* AQField := fun e =>
    IsFractionRing.map (A := MvPolynomial (Fin 2) ℚ) (B := MvPolynomial (Fin 2) ℚ)
      (j := (aeval (fun i => (if i = e then -1 else 1) * X i) :
        MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ).toRingHom) (hinj e)
  have hσ : ∀ e i, σ e (algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X i)) =
      (if i = e then -1 else 1) * algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X i) := by
    intro e i
    simp only [σ, IsFractionRing.map, IsLocalization.map_eq]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_mul]
    split_ifs <;> simp
  have ha : ∀ e, σ e (AQField.a : AQField) =
      ((if (0 : Fin 2) = e then -AQField.a else AQField.a : AQFieldˣ) : AQField) := fun e => by
    refine (hσ e 0).trans ?_
    split_ifs <;> simp [AQField.a, AQField.var]
  have hq : ∀ e, σ e (AQField.q : AQField) =
      ((if (1 : Fin 2) = e then -AQField.q else AQField.q : AQFieldˣ) : AQField) := fun e => by
    refine (hσ e 1).trans ?_
    split_ifs <;> simp [AQField.q, AQField.var]
  have hsum : ∀ e n, σ e (P n) = (-1 : AQField) ^ (k * n) * P n := by
    intro e n
    let A := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) AQField
    let φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] AQField :=
      AlgHom.comp A (aeval fun i => (if i = e then -1 else 1) * X i)
    have hsp : ∀ p, Specialises φ (algebraMap (MvPolynomial (Fin 2) ℚ) AQField p)
        (σ e (algebraMap (MvPolynomial (Fin 2) ℚ) AQField p)) := fun p => by
      have h := Specialises.algebraMap (φ := φ) p
      simp only [σ, IsFractionRing.map, IsLocalization.map_eq]
      exact h
    have hall : ∀ {x y}, Specialises φ x y → y = σ e x := fun {x y} h => by
      obtain ⟨p, d, hd, he, hp⟩ := h
      have hp' := (hsp p).unique (Specialises.algebraMap p)
      have hd' := (hsp d).unique (Specialises.algebraMap d)
      rw [← hp', ← he, map_mul, hd'] at hp
      exact (mul_right_cancel₀ hd hp).symm
    have hnot : ¬ IsOfFinOrder (if (1 : Fin 2) = e then -AQField.q else AQField.q) := by
      have h0 : ¬ IsOfFinOrder AQField.q :=
        QuantumInvariant.not_isOfFinOrder_of_transcendental _ transcendental_q
      split_ifs
      · intro h
        obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
        refine h0 (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * m, by omega, ?_⟩)
        rw [← Even.neg_pow ⟨m, two_mul m⟩ AQField.q, mul_comm, pow_mul, h1, one_pow]
      · exact h0
    have h := hall (specialises_colouredSum (φ := φ) (v := AQField.q) (a := AQField.a)
      (v' := if (1 : Fin 2) = e then -AQField.q else AQField.q)
      (a' := if (0 : Fin 2) = e then -AQField.a else AQField.a)
      (hq e ▸ hsp (X 1)) (ha e ▸ hsp (X 0)) hnot n w)
    rw [hval n, ← h]
    fin_cases e
    · simpa using colouredSum_neg_var AQField.q AQField.a n w
    · simpa using colouredSum_neg_unit AQField.q AQField.a n w (even_length_of_wordWrithe w hw)
  refine ⟨k, k, fun n => mem_closure_sq σ hσ fun e => ?_⟩
  rw [map_mul, hsum, ← mul_zpow, ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_pow,
    Units.val_mul, map_mul, ha, hq]
  rw [← mul_assoc, ← mul_pow]
  congr 2
  fin_cases e <;> simp

end ConjectureProofs.AENV

end
