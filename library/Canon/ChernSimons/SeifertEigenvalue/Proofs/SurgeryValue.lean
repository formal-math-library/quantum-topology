/-
The surgery formula of U(N) on a star of chains as the normalised sum of the chains.
-/
import Canon.ChernSimons.SeifertEigenvalue.Proofs.ColourSum
import Canon.ChernSimons.SeifertEigenvalue.Proofs.StarGraph
import Canon.ChernSimons.UnitaryPlumbing.Forest
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Normalisation

/-!
# The surgery formula on a star

The surgery formula on the star of chains is the normalised sum over the colours of the centre and
the chains, each chain with the parities of its colours.

## Main definitions

* `ChernSimons.starParity`, `ChernSimons.starChains`

## Main results

* `ChernSimons.unitaryPlumbingValue_seifertStar_eq_normalised`
-/

noncomputable section

open Finset Canon Matrix

namespace ChernSimons

open FurtherTheory.UnitaryPlumbing

variable {N : ℕ}

/-- The scale `i ^ K l ^ (-N/2)` of the `S`-matrix. -/
def smatrixScale (N l : ℕ) : ℂ :=
  pairPhase N / ((Real.sqrt l : ℂ)) ^ N

/-- Twice the number of pairs. -/
theorem pairCount_mul_two (N : ℕ) : 2 * (pairCount N : ℂ) = (N : ℂ) * ((N : ℂ) - 1) := by
  have h := SinhGaussian.sum_pairs_add (N := N) fun _ => (1 : ℂ)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [pairCount, Nat.cast_sum, mul_sum]
  simp only [one_add_one_eq_two] at h
  rw [sum_congr rfl fun i _ => mul_comm (2 : ℂ) _]
  linear_combination h

/-- The `S`-matrix is the scaled pairing. -/
theorem unitarySMatrix_cast (N k : ℕ) (x y : Fin N → ℚ) :
    unitarySMatrix N k (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) =
      smatrixScale N (k + N) * colourPairing (k + N) x y := by
  have hK : N * (N - 1) / 2 = pairCount N := by
    have h := pairCount_mul_two N
    rcases N with _ | m
    · simp [pairCount]
    · rw [Nat.add_sub_cancel]
      have h' : 2 * pairCount (m + 1) = (m + 1) * m := by
        apply Nat.cast_injective (R := ℂ)
        push_cast at h ⊢
        linear_combination h
      omega
  rw [unitarySMatrix, smatrixScale, colourPairing, pairPhase, hK,
    show Complex.I ^ pairCount N = Complex.exp (Real.pi * Complex.I / 2 * pairCount N) by
      rw [show (Real.pi : ℂ) * Complex.I / 2 * pairCount N =
        (pairCount N : ℂ) * (Real.pi / 2 * Complex.I) by ring, Complex.exp_nat_mul,
        Complex.exp_pi_div_two_mul_I]]
  congr 2
  · ext i j
    simp only [of_apply, expPiI_apply]
    congr 1
    push_cast
    ring

/-- The vacuum is the half sum of the roots. -/
theorem weylVector_eq_cast (N : ℕ) : weylVector N = fun i => ((rootHalf i : ℚ) : ℝ) := by
  funext i
  rw [weylVector, rootHalf]
  push_cast
  ring

/-- The powers of the twists. -/
theorem unitaryTwist_zpow (N k : ℕ) (x : Fin N → ℚ) (w : ℤ) :
    unitaryTwist N k (fun i => (x i : ℝ)) ^ w =
      (∏ i, expPiI ((w : ℚ) * x i ^ 2 / (k + N : ℕ))) *
        expPiI (-((w : ℚ) * ((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12)) / (k + N : ℕ)) := by
  rw [unitaryTwist, prod_expPiI, ← AddChar.map_add_eq_mul, expPiI_apply, ← Complex.exp_int_mul,
    weylVector_eq_cast]
  congr 1
  have h := congrArg (fun r : ℚ => (r : ℂ)) (sum_rootHalf_sq (N := N))
  push_cast at h ⊢
  rw [h, ← sum_div, ← mul_sum]
  ring

/-- The phase of a change of framing is the phase of a curl. -/
theorem unitaryFramingPhase_eq_curlPhase (N k : ℕ) (hl : 0 < k + N) :
    unitaryFramingPhase N k = curlPhase N (k + N) := by
  rw [unitaryFramingPhase, curlPhase, pairPhase, expPiI_apply, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hl' : ((k + N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have hP := pairCount_mul_two N
  push_cast at hl' ⊢
  field_simp
  linear_combination (-24 * ((k : ℂ) + N)) * hP

variable {n : ℕ} (a : Fin n → List ℤ) {p q : Fin n → ℤ}
  (hch : ∀ j, IsSurgeryChain (p j) (q j) (a j)) (c₀ : Fin (1 + ∑ j, (a j).length) → ℤ)

/-- The parities of the colours of a star. -/
def starParity (N k : ℕ) (v : StarVertex a) : ℤ :=
  chamberParity N (((k : ℤ) + 1) * c₀ (starVertex a v))

/-- The chains of a star with the parities of their colours. -/
def starChains (N k : ℕ) (j : Fin n) : List (ℤ × ℤ) :=
  List.ofFn fun i : Fin (a j).length => ((a j).get i, starParity a c₀ N k (.inr ⟨j, i⟩))

/-- The framings of the chains of a star. -/
theorem map_fst_starChains (N k : ℕ) (j : Fin n) : (starChains a c₀ N k j).map Prod.fst = a j := by
  rw [starChains, List.map_ofFn]
  exact List.ofFn_get (a j)

/-- The assignments of colours, by centre and legs. -/
def starAssignment (α : Type*) :
    (Fin (1 + ∑ j, (a j).length) → α) ≃ α × (∀ j, Fin (a j).length → α) where
  toFun m := (m (starVertex a (.inl 0)), fun j i => m (starVertex a (.inr ⟨j, i⟩)))
  invFun x v := match (starVertex a).symm v with
    | .inl _ => x.1
    | .inr s => x.2 s.1 s.2
  left_inv m := by
    funext v
    obtain ⟨u, rfl⟩ := (starVertex a).surjective v
    rcases u with u | s
    · obtain rfl := Subsingleton.elim u 0
      simp
    · simp
  right_inv x := by simp

open Classical in
/-- A sum over the colours of the vertices as one over assignments of increasing tuples. -/
theorem sum_piFinset_eq_sum_increasing {s l : ℕ} (G : (Fin s → Fin N → Fin l) → ℂ) :
    ∑ m ∈ Fintype.piFinset fun _ : Fin s =>
        (univ.filter fun m : Fin N → Fin l => ∀ i j, i < j → m i < m j), G m =
      ∑ m : Fin s → IncreasingTuple N l, G fun v => (m v).1 := by
  refine sum_bij' (fun m hm v => ⟨m v, (mem_filter.1 (Fintype.mem_piFinset.1 hm v)).2⟩)
    (fun m _ v => (m v).1) (fun _ _ => mem_univ _) (fun m _ => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl
  exact Fintype.mem_piFinset.2 fun v => mem_filter.2 ⟨mem_univ _, (m v).2⟩

open Classical in
/-- The edges of a star. -/
theorem edges_seifertStar :
    (univ.filter fun e : Fin (1 + ∑ j, (a j).length) × Fin (1 + ∑ j, (a j).length) =>
        e.1 < e.2 ∧ (seifertStar 0 hch).graph.Adj e.1 e.2) =
      univ.image fun s => (starVertex a (starParent a s), starVertex a (.inr s)) := by
  ext ⟨v, w⟩
  obtain ⟨x, rfl⟩ := (starVertex a).surjective v
  obtain ⟨y, rfl⟩ := (starVertex a).surjective w
  simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, adj_seifertStar,
    (starVertex a).injective.eq_iff]
  constructor
  · rintro ⟨hlt, ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩⟩
    · exact ⟨s, rfl, rfl⟩
    · exact absurd hlt (starVertex_parent_lt a s).asymm
  · rintro ⟨s, rfl, rfl⟩
    exact ⟨starVertex_parent_lt a s, Or.inl ⟨s, rfl, rfl⟩⟩

/-- The colour of the parent along a leg. -/
theorem legColours_parent {l : ℕ} (d : StarVertex a → ℤ)
    (u : IncreasingTuple N l) (c : ∀ j, Fin (a j).length → IncreasingTuple N l) (j : Fin n)
    (i : Fin (a j).length) :
    legColours (fun i => d (.inr ⟨j, i⟩)) (shiftedColour (d (.inl 0)) u.1) (c j) i.castSucc =
      Sum.elim (fun _ => shiftedColour (d (.inl 0)) u.1)
        (fun s => shiftedColour (d (.inr s)) (c s.1 s.2).1) (starParent a ⟨j, i⟩) := by
  unfold starParent
  split_ifs with h
  · have : i.castSucc = 0 := Fin.ext h
    simp [this, legColours]
  · have : i.castSucc = Fin.succ ⟨(i : ℕ) - 1, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢; omega)
    rw [this, legColours, Fin.cons_succ]
    rfl

open Classical in
/-- **The surgery formula on a star is the normalised sum of its chains.** -/
theorem unitaryPlumbingValue_seifertStar_eq_normalised {k K : ℕ} (hne : ∀ j, a j ≠ [])
    (hn : n = K + 2) (hl : 0 < k + N)
    (hdet : (seifertStar 0 hch).linkingMatrix.det ≠ 0)
    (hc₀ : ∀ v, (seifertStar 0 hch).linkingMatrix.mulVec c₀ v ≡
      (seifertStar 0 hch).weight v [ZMOD 2]) :
    (unitaryVacuumEntry N k : ℂ) * unitaryPlumbingValue N k (seifertStar 0 hch)
        (seifertStar_isAcyclic 0 hch) hdet c₀ hc₀ =
      normalisedStarValue N (k + N) (starChains a c₀ N k) 0 (starParity a c₀ N k (.inl 0)) K
        ((seifertStar 0 hch).linkingMatrix.map (Int.cast : ℤ → ℝ)).signature := by
  set σ := ((seifertStar 0 hch).linkingMatrix.map (Int.cast : ℤ → ℝ)).signature
  set d := starParity a c₀ N k with hd
  set C := smatrixScale N (k + N) with hC
  set E : ℚ := (N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 with hE
  have hlen : ∀ j, (starChains a c₀ N k j).length = (a j).length := fun j => List.length_ofFn ..
  have hsum : ∀ j, ((starChains a c₀ N k j).map Prod.fst).sum = ∑ i : Fin (a j).length, (a j).get i :=
    fun j => by rw [map_fst_starChains, ← List.sum_ofFn, List.ofFn_get]
  -- the sum over the colours of the centre and the chains
  have hraw : rawStarValue N (k + N) (starChains a c₀ N k) 0 (d (.inl 0)) K =
      (N.factorial : ℂ) ^ ((∑ j, (a j).length) + 1) * ∑ u : IncreasingTuple N (k + N),
        ∑ c : ∀ j, Fin (a j).length → IncreasingTuple N (k + N),
          (∏ j, (∏ i : Fin (a j).length,
              (∏ t, expPiI (((a j).get i : ℚ) *
                  shiftedColour (d (.inr ⟨j, i⟩)) (c j i).1 t ^ 2 / (k + N : ℕ))) *
                colourPairing (k + N)
                  (legColours (fun i => d (.inr ⟨j, i⟩)) (shiftedColour (d (.inl 0)) u.1) (c j)
                    i.castSucc)
                  (legColours (fun i => d (.inr ⟨j, i⟩)) (shiftedColour (d (.inl 0)) u.1) (c j)
                    i.succ)) *
              colourPairing (k + N)
                (legColours (fun i => d (.inr ⟨j, i⟩)) (shiftedColour (d (.inl 0)) u.1) (c j)
                  (Fin.last _)) rootHalf) /
            colourPairing (k + N) (shiftedColour (d (.inl 0)) u.1) rootHalf ^ K := by
    set F : (Fin N → Fin (k + N)) → ℂ := fun u =>
      (∏ j, chainDetValue (k + N) (starChains a c₀ N k j) (shiftedColour (d (.inl 0)) u)) /
        colourPairing (k + N) (shiftedColour (d (.inl 0)) u) rootHalf ^ K
    have hperm : ∀ c (τ : Equiv.Perm (Fin N)), F (c ∘ τ) = F c := fun c τ => by
      have hx : shiftedColour (d (.inl 0)) (c ∘ τ) = shiftedColour (d (.inl 0)) c ∘ τ := rfl
      simp only [F, hx, chainDetValue_comp_perm, colourPairing_comp_perm, prod_mul_distrib,
        prod_const, card_univ, Fintype.card_fin, mul_pow, hn, pow_add]
      have hs : ((Equiv.Perm.sign τ : ℤ) : ℂ) ^ 2 = 1 := by
        rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
      rw [hs, mul_one, mul_div_mul_left _ _
        (pow_ne_zero _ (Int.cast_ne_zero.2 (Units.ne_zero _)))]
    have h := sum_injective_eq_factorial_mul F hperm
    have hF : rawStarValue N (k + N) (starChains a c₀ N k) 0 (d (.inl 0)) K =
        ∑ u : Fin N → Fin (k + N) with Function.Injective u, F u := by
      refine sum_congr rfl fun u _ => ?_
      simp only [F, ← chainDetValue_nil_eq, Int.cast_zero, zero_mul, zero_div,
        AddChar.map_zero_eq_one, prod_const_one, one_mul]
      rfl
    rw [hF, h, pow_succ' (N.factorial : ℂ), mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [F, starChains]
    rw [prod_congr rfl fun j _ => chainDetValue_eq_sum_increasing (k + N) _ _ _, prod_mul_distrib,
      prod_pow_eq_pow_sum, mul_div_assoc, Fintype.prod_sum, sum_div]
  have hph : expPiI (-((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12 * ((0 : ℤ) +
        ∑ j, ((∑ i : Fin (a j).length, (a j).get i : ℤ) : ℚ))) / (k + N : ℕ)) =
      ∏ j, ∏ i : Fin (a j).length, expPiI (-(((a j).get i : ℚ) *
        ((N : ℚ) * ((N : ℚ) ^ 2 - 1) / 12)) / (k + N : ℕ)) := by
    simp only [prod_expPiI, ← sum_div, sum_neg_distrib, ← sum_mul]
    congr 1
    push_cast
    ring
  -- the colours as rational tuples
  have hcol : ∀ (v : Fin (1 + (∑ j, (a j).length))) (m : Fin N → Fin (k + N)),
      residueColour (chamberParity N (((k : ℤ) + 1) * c₀ v)) m =
        fun i => ((shiftedColour (chamberParity N (((k : ℤ) + 1) * c₀ v)) m i : ℚ) : ℝ) := fun v m => by
    funext i
    simp [residueColour, shiftedColour]
  have hinj : Function.Injective fun s : Σ j, Fin (a j).length =>
      (starVertex a (starParent a s), starVertex a (.inr s)) := fun s t h =>
    Sum.inr_injective ((starVertex a).injective (congrArg Prod.snd h))
  rw [vacuum_mul_unitaryPlumbingValue_eq_sum_residues hl, normalisedStarValue, hraw]
  simp only [edges_seifertStar a hch]
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_sigma,
    sum_piFinset_eq_sum_increasing, unitaryFramingPhase_eq_curlPhase N k hl,
    ← (starAssignment a (IncreasingTuple N (k + N))).symm.sum_comp, Fintype.sum_prod_type,
    _root_.zpow_neg]
  simp only [prod_image hinj.injOn, hlen, hsum, Fintype.card_fin]
  rw [hph]
  rw [show (1 : ℤ) + ((∑ j, (a j).length : ℕ) : ℤ) - ((1 + (∑ j, (a j).length) : ℕ) : ℤ) = 0 by omega, zpow_zero,
    mul_one, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  -- the summand at an assignment
  rw [← (starVertex a).prod_comp, Fintype.prod_sum_type, Fin.prod_univ_one, Fintype.prod_sigma,
    Fintype.prod_sigma]
  simp only [starAssignment, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply, hcol, weylVector_eq_cast,
    unitarySMatrix_cast, unitaryTwist_zpow, degree_seifertStar a hch hne, weight_inl, weight_inr, ← hC]
  have hpar : ∀ j i, shiftedColour (chamberParity N (((k : ℤ) + 1) *
      c₀ (starVertex a (starParent a ⟨j, i⟩)))) (match starParent a ⟨j, i⟩ with
        | .inl _ => u
        | .inr s => c s.1 s.2).1 =
      legColours (fun i => d (.inr ⟨j, i⟩)) (shiftedColour (d (.inl 0)) u.1) (c j) i.castSucc :=
    fun j i => by
      rw [legColours_parent]
      rcases starParent a ⟨j, i⟩ with x | s
      · rw [Subsingleton.elim x 0]; rfl
      · rfl
  have hsucc : ∀ j i, shiftedColour (chamberParity N (((k : ℤ) + 1) *
      c₀ (starVertex a (.inr ⟨j, i⟩)))) (c j i).1 =
      legColours (fun i => d (.inr ⟨j, i⟩)) (shiftedColour (d (.inl 0)) u.1) (c j) i.succ :=
    fun j i => by rw [legColours, Fin.cons_succ]; rfl
  simp only [colourPairing_comm _ rootHalf, Int.cast_zero, zero_mul, neg_zero, zero_div,
    AddChar.map_zero_eq_one, prod_const_one, mul_one]
  have hlast : ∀ j, ∏ i : Fin (a j).length,
      (C * colourPairing (k + N)
          (legColours (fun i => d (.inr ⟨j, i⟩)) (shiftedColour (d (.inl 0)) u.1) (c j) i.succ)
          rootHalf) ^
        (2 - ((if (i : ℕ) + 1 < (a j).length then 2 else 1 : ℕ) : ℤ)) =
      C * colourPairing (k + N)
        (legColours (fun i => d (.inr ⟨j, i⟩)) (shiftedColour (d (.inl 0)) u.1) (c j) (Fin.last _))
        rootHalf := fun j => by
    have hj := List.length_pos_iff.2 (hne j)
    rw [Fintype.prod_eq_single ⟨(a j).length - 1, by omega⟩ fun i hi => by
      have : (i : ℕ) + 1 < (a j).length := by
        have := i.isLt
        have : (i : ℕ) ≠ (a j).length - 1 := fun h => hi (Fin.ext h)
        omega
      simp [this], show Fin.last (a j).length = Fin.succ ⟨(a j).length - 1, by omega⟩ from
        Fin.ext (by simp; omega)]
    simp [show ¬ (a j).length - 1 + 1 < (a j).length by omega]
  simp only [hd, starParity] at hlast hpar hsucc ⊢
  simp only [prod_mul_distrib, hsucc, hpar, hlast, prod_pow_eq_pow_sum, prod_const, card_univ,
    Fintype.card_fin, prod_expPiI, hn]
  rw [← smatrixScale, ← hC, show (2 : ℤ) - ((K + 2 : ℕ) : ℤ) = -(K : ℤ) by push_cast; ring,
    _root_.zpow_neg, zpow_natCast, mul_pow]
  have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  have hC0 : C ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _
    (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hl)).ne'))
  simp only [σ]
  field_simp
  have hnorm : ∀ (j : Fin n) (i : Fin (a j).length),
      -(((a j).get i : ℚ) * (N : ℚ) * ((N : ℚ) ^ 2 - 1) / ((k + N : ℕ) * 12)) =
        -((N : ℚ) * ((N : ℚ) ^ 2 - 1) * ((a j).get i : ℚ) / ((k + N : ℕ) * 12)) :=
    fun j i => by ring
  simp only [hnorm, pow_add]
  ring

end ChernSimons

end
