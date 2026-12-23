/-
Tests for the HOMFLY-PT invariants coloured by symmetric powers.
-/
import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.FurtherTheory.ColouredHomfly.TrivialBraid
import Canon.Lemmas.Homfly.Satellite.EmptyPattern
import Canon.Lemmas.Homfly.SymmetricColoured.LeftTrefoilValue
import Canon.Lemmas.Homfly.SymmetricColoured.TrefoilValue
import Canon.Lemmas.Homfly.SymmetricColoured.UnknotQDeformed
import Canon.Lemmas.Homfly.SymmetricColoured.ValueFormula
import Canon.Lemmas.QuiverSeries.Bridge.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests for symmetrically coloured invariants

* every knot and every link has them, unreduced and reduced, and they are unique;
* the unknot has the product formula, so its reduced invariants are one;
* unlinked circles have the product of their values, so every component has the colour, and one
  division by the unknot gives the reduced invariants;
* both trefoils in colour one, which tells `a` from `a⁻¹`: the left-handed one has the positive
  powers of `a` of KRSS, and inverting `a` and `q` in the value of the right-handed one, the
  change to the convention of Stošić and Wedrich, gives that value;
* the product formula in the `q`-Pochhammer form, in colours zero and one, and its recurrence.
-/

noncomputable section

namespace Homfly.SymmetricColouredSanity

open Set
open scoped Manifold
open SymColour

/-- Every knot has symmetrically coloured invariants. -/
theorem exists_knot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ P, IsSymmetricColouredHomfly K P :=
  exists_isSymmetricColouredHomfly K

/-- They are unique. -/
theorem unique_knot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {P P' : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly K P) (hP' : IsSymmetricColouredHomfly K P') : P = P' := by
  funext r
  obtain ⟨L, hL, hs, hy⟩ := hP r
  obtain ⟨L', hL', hs', hy'⟩ := hP' r
  exact isSatelliteValue_unique hL hL' (hs 0 L rfl rfl) (hs' 0 L' rfl rfl) hy hy'

/-- Every link, with any number of components, has symmetrically coloured invariants. -/
theorem exists_link {k : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ P, IsSymmetricColouredHomfly L P :=
  QuiverSeries.SkeinModel.exists_isSymmetricColouredHomfly L

/-- They do not depend on the framed lift, the tubes, the closure of the idempotent or the
functional: a link with any number of components has only one family. -/
theorem unique_link {k : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    {P P' : ℕ → AQField} (hP : IsSymmetricColouredHomfly L P)
    (hP' : IsSymmetricColouredHomfly L P') : P = P' :=
  QuiverSeries.eq_of_isSymmetricColouredHomfly hP hP'

/-- Every link has exactly one family of reduced invariants. -/
theorem existsUnique_reduced {k : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃! P, IsReducedSymmetricColouredHomfly L P := by
  obtain ⟨P, hP⟩ := QuiverSeries.SkeinModel.exists_isReducedSymmetricColouredHomfly L
  refine ⟨P, hP, fun P' hP' => funext fun r => ?_⟩
  exact mul_right_cancel₀ (QuiverSeries.SkeinModel.symmetricUnknotValue_ne_zero r)
    (congrFun (unique_link L hP' hP) r)

/-- The unknot has the product formula. -/
theorem unknot : IsSymmetricColouredHomfly Knot.unknot symmetricUnknotValue :=
  isSymmetricColouredHomfly_unknot

/-- The reduced invariants of the unknot are one. -/
theorem unknot_reduced : IsReducedSymmetricColouredHomfly Knot.unknot fun _ => 1 := by
  show IsSymmetricColouredHomfly Knot.unknot fun r => 1 * symmetricUnknotValue r
  simpa using unknot

/-- **Unlinked circles**: the closure of the trivial braid on `k` strands has in every colour the
`k`-th power of the value of the unknot. -/
theorem trivialBraid {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : Braid.IsClosedBraid ([] : List (Fin (k - 1) × Bool)) L) :
    IsSymmetricColouredHomfly L fun r => symmetricUnknotValue r ^ k := by
  obtain ⟨P, hP⟩ := exists_link L
  exact (funext (FurtherTheory.ColouredHomfly.apply_of_isClosedBraid_nil hL hP)) ▸ hP

/-- Two unlinked circles exist; their unreduced invariants are the squares of those of the unknot,
and their reduced invariants are those of the unknot, unreduced. -/
theorem exists_unlink_two : ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
    Braid.IsClosedBraid ([] : List (Fin (2 - 1) × Bool)) L ∧
      IsSymmetricColouredHomfly L (fun r => symmetricUnknotValue r ^ 2) ∧
      IsReducedSymmetricColouredHomfly L symmetricUnknotValue := by
  obtain ⟨L, hL⟩ := Braid.ClosedBraid.exists_isClosedBraid_of_card (k := 2)
    ([] : List (Fin (2 - 1) × Bool)) (by decide)
  refine ⟨L, hL, trivialBraid hL, ?_⟩
  simpa only [IsReducedSymmetricColouredHomfly, sq] using trivialBraid hL

/-- The right-handed trefoil in colour one: `(a - a⁻¹)/(q - q⁻¹) (a⁻² (q² + q⁻²) - a⁻⁴)`. -/
theorem rightTrefoil_colour_one {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly Knot.rightTrefoil P) :
    P 1 = ((AQField.a : AQField) - (AQField.a : AQField)⁻¹) /
        ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) *
      (((AQField.q : AQField) ^ 2 + ((AQField.q : AQField) ^ 2)⁻¹) / (AQField.a : AQField) ^ 2 -
        1 / (AQField.a : AQField) ^ 4) := by
  have hv := zpow_ne_one_of_independent independent_AQField
  have hS : shiftBrc AQField.a AQField.q (-1) ≠ 0 := shiftBrc_ne_zero independent_AQField (-1)
  have hb : ∀ n : ℤ, n ≠ 0 → QHolonomic.brc AQField.q n ≠ 0 := fun n hn => by
    simpa using QHolonomic.brc_ne_zero AQField.q hv one_ne_zero (n := n) hn
  have h1 := hb 1 one_ne_zero
  have h2 := hb 2 two_ne_zero
  have h3 := hb 3 (by norm_num)
  rw [eq_trefoilSeq hP, trefoilSeq, torusMoment, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, torusFactor_eq_prod AQField.a hv,
    Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [QHolonomic.brc, shiftBrc, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val] at hS h1 h2 h3 ⊢
  have hq := (AQField.q).ne_zero
  have ha := (AQField.a).ne_zero
  norm_num [zpow_ofNat, zpow_neg] at hS h1 h2 h3 ⊢
  generalize (AQField.q : AQField) = q at *
  generalize (AQField.a : AQField) = a at *
  have e1 : q - q⁻¹ = (q ^ 2 - 1) / q := by field_simp
  have e2 : q ^ 2 - (q ^ 2)⁻¹ = (q ^ 2 - 1) * (q ^ 2 + 1) / q ^ 2 := by field_simp; ring
  have e3 : q ^ 3 - (q ^ 3)⁻¹ = (q ^ 2 - 1) * (q ^ 4 + q ^ 2 + 1) / q ^ 3 := by field_simp; ring
  have e4 : a * q⁻¹ - q * a⁻¹ = (a ^ 2 - q ^ 2) / (a * q) := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at hS
  rw [e1, e2, e3, e4]
  simp only [div_ne_zero_iff, mul_ne_zero_iff] at h1 h2 h3 hS
  obtain ⟨⟨-, hc⟩, -⟩ := h2
  obtain ⟨⟨-, hd⟩, -⟩ := h3
  have h0 := h1.1
  have h4 := hS.1
  have hd' : 1 + q ^ 2 + q ^ 4 ≠ 0 := fun h => hd (by linear_combination h)
  field_simp
  ring_nf
  field_simp
  ring

/-- The product in colour zero. -/
theorem unknotValue_zero : symmetricUnknotValue 0 = 1 := by simp [symmetricUnknotValue]

/-- The product in colour one: `(a - a⁻¹) / (q - q⁻¹)`. -/
theorem unknotValue_one : symmetricUnknotValue 1 =
    ((AQField.a : AQField) - (AQField.a : AQField)⁻¹) /
      ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) := by
  simp [symmetricUnknotValue]

/-- The product in the Pochhammer form `a ^ (-r) q ^ r (a²; q²)_r / (q²; q²)_r`. -/
theorem unknotValue_pochhammer (r : ℕ) : symmetricUnknotValue r =
    (AQField.q : AQField) ^ r / (AQField.a : AQField) ^ r *
      (∏ k ∈ Finset.range r,
        (1 - (AQField.a : AQField) ^ 2 * ((AQField.q : AQField) ^ 2) ^ k)) /
      ∏ k ∈ Finset.range r, (1 - ((AQField.q : AQField) ^ 2) ^ (k + 1)) := by
  have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
  have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
  have hd : ∀ k : ℕ, 1 - ((AQField.q : AQField) ^ 2) ^ (k + 1) ≠ 0 := fun k h => by
    refine independent_AQField 0 ((2 * (k + 1) : ℕ) : ℤ) (Or.inr (by omega)) (Units.ext ?_)
    rw [zpow_zero, one_mul, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, Units.val_one]
    exact (sub_eq_zero.1 h).symm
  induction r with
  | zero => simp [symmetricUnknotValue]
  | succ r ih =>
    rw [symmetricUnknotValue] at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      pow_succ (AQField.q : AQField) r, pow_succ (AQField.a : AQField) r]
    have hfac : (((AQField.a * AQField.q ^ r : AQFieldˣ) : AQField) -
        ↑(AQField.a * AQField.q ^ r)⁻¹) /
        (((AQField.q ^ (r + 1) : AQFieldˣ) : AQField) - ↑(AQField.q ^ (r + 1))⁻¹) =
        (AQField.q : AQField) / (AQField.a : AQField) *
          (1 - (AQField.a : AQField) ^ 2 * ((AQField.q : AQField) ^ 2) ^ r) /
            (1 - ((AQField.q : AQField) ^ 2) ^ (r + 1)) := by
      have hd' : (AQField.q : AQField) ^ (r + 1) - ((AQField.q : AQField) ^ (r + 1))⁻¹ ≠ 0 := by
        intro h0
        refine hd r ?_
        have h1 := congrArg ((AQField.q : AQField) ^ (r + 1) * ·) (sub_eq_zero.1 h0)
        simp only [mul_inv_cancel₀ (pow_ne_zero (r + 1) hq)] at h1
        rw [sub_eq_zero, ← h1]
        ring
      rw [div_eq_div_iff (by simpa only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
        using hd') (hd r)]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      field_simp
      ring
    rw [hfac, div_mul_div_comm]
    congr 1
    field_simp

/-- The colour `S^0` has no cells. -/
lemma card_symmetricColour_zero : (symmetricColour 0).cells.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨i, j⟩ h
  have := YoungDiagram.mem_iff_lt_rowLen.1 h
  rw [rowLen_symmetricColour] at this
  split at this <;> omega

/-- In colour zero every invariant is one. -/
theorem colour_zero {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly L P) : P 0 = 1 := by
  obtain ⟨L', -, -, E, hE, Q, X, hQ, hX, hy⟩ := hP 0
  rw [← hy]
  exact value_pushMap_isIdempotentClosure_of_card_eq_zero card_symmetricColour_zero hQ
    hE.isEmbeddingFamily hX

/-- In colour zero every reduced invariant is one. -/
theorem reduced_colour_zero {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {P : ℕ → AQField} (hP : IsReducedSymmetricColouredHomfly L P) : P 0 = 1 := by
  simpa [unknotValue_zero] using colour_zero (L := L) hP

/-- The empty link has the unreduced invariant one in every colour. -/
theorem empty_link {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} {P : ℕ → AQField}
    (hP : IsSymmetricColouredHomfly L P) (r : ℕ) : P r = 1 := by
  obtain ⟨L', -, -, E, hE, Q, X, -, hX, hy⟩ := hP r
  have hempty : ClosedSkein.pushMap hE.isEmbeddingFamily 1 AQField.a⁻¹
      ((AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField))
      (fun _ => ClosedSkein.mk 1 AQField.a⁻¹ _ (ClosedLink.empty Annulus.region)) =
      ClosedSkein.mk 1 AQField.a⁻¹ _ (ClosedLink.empty univ) := by
    rw [ClosedSkein.pushMap_mk]
    refine congrArg (fun q => ClosedSkein.proj univ _ _ _ (Finsupp.single q 1))
      (IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_)
    refine (hE.isEmbeddingFamily.points_pushUnion
      fun _ => (ClosedLink.empty Annulus.region).2).trans ?_
    simp [ClosedLink.empty, FramedCurves.points]
  rw [← hy, show (fun _ : Fin 0 => Q) =
    fun _ => ClosedSkein.mk 1 AQField.a⁻¹ _ (ClosedLink.empty Annulus.region) from
      funext fun i => i.elim0, hempty, hX]

/-- The reduction is one division by the unknot whatever the number of components: the reduced
invariants of the empty link are the inverses of those of the unknot. -/
theorem empty_link_reduced {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} {P : ℕ → AQField}
    (hP : IsReducedSymmetricColouredHomfly L P) (r : ℕ) : P r * symmetricUnknotValue r = 1 :=
  empty_link (L := L) hP r

/-- The constant sequence one is not the invariant of the unknot. -/
theorem not_constant_one : ¬ IsSymmetricColouredHomfly Knot.unknot fun _ => 1 := by
  intro h
  have h1 := congrFun (unique_knot _ h unknot) 1
  rw [unknotValue_one] at h1
  have hq : (AQField.q : AQField) - (AQField.q : AQField)⁻¹ ≠ 0 := fun h0 => by
    rw [h0, div_zero] at h1
    exact one_ne_zero h1
  rw [eq_div_iff hq, one_mul] at h1
  have h2 : ((AQField.q : AQField) - (AQField.a : AQField)) *
      (1 + ((AQField.a : AQField) * (AQField.q : AQField))⁻¹) = 0 := by
    have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
    have hq0 : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
    field_simp at h1 ⊢
    linear_combination h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · refine independent_AQField (-1) 1 (Or.inl (by omega)) (Units.ext ?_)
    rw [sub_eq_zero] at h3
    simp [h3]
  · refine independent_AQField (-2) (-2) (Or.inl (by omega)) (Units.ext ?_)
    have h4 : ((AQField.a : AQField) * (AQField.q : AQField))⁻¹ = -1 := by
      linear_combination h3
    have h5 : (((AQField.a : AQField) * (AQField.q : AQField))⁻¹) ^ 2 = 1 := by
      rw [h4]; ring
    rw [mul_inv, mul_pow] at h5
    simpa [zpow_neg, zpow_ofNat, inv_pow] using h5

/-- The reduced invariant of the right-handed trefoil in colour one:
`a⁻² (q² + q⁻²) - a⁻⁴`, with positive powers of `a` for the left-handed one. -/
theorem rightTrefoil_reduced_colour_one {P : ℕ → AQField}
    (hP : IsReducedSymmetricColouredHomfly Knot.rightTrefoil P) :
    P 1 = ((AQField.q : AQField) ^ 2 + ((AQField.q : AQField) ^ 2)⁻¹) / (AQField.a : AQField) ^ 2 -
      1 / (AQField.a : AQField) ^ 4 := by
  refine mul_right_cancel₀ (QuiverSeries.SkeinModel.symmetricUnknotValue_ne_zero 1) ?_
  refine (rightTrefoil_colour_one hP).trans ?_
  rw [unknotValue_one, mul_comm]

/-- The left-handed trefoil in colour one has the value of KRSS for `3₁` at `t = -1`:
`a² q⁻² + a² q² - a⁴`, reduced. -/
theorem leftTrefoil_reduced_colour_one {P : ℕ → AQField}
    (hP : IsReducedSymmetricColouredHomfly Knot.leftTrefoil P) :
    P 1 = (AQField.a : AQField) ^ 2 / (AQField.q : AQField) ^ 2 +
      (AQField.a : AQField) ^ 2 * (AQField.q : AQField) ^ 2 - (AQField.a : AQField) ^ 4 := by
  refine mul_right_cancel₀ (QuiverSeries.SkeinModel.symmetricUnknotValue_ne_zero 1) ?_
  refine (eq_leftTrefoil_colouredSum (P := fun r => P r * symmetricUnknotValue r) hP 1).trans ?_
  have hv := zpow_ne_one_of_independent independent_AQField
  have hS : shiftBrc AQField.a AQField.q (-1) ≠ 0 := shiftBrc_ne_zero independent_AQField (-1)
  have hb : ∀ n : ℤ, n ≠ 0 → QHolonomic.brc AQField.q n ≠ 0 := fun n hn => by
    simpa using QHolonomic.brc_ne_zero AQField.q hv one_ne_zero (n := n) hn
  have h1 := hb 1 one_ne_zero
  have h2 := hb 2 two_ne_zero
  have h3 := hb 3 (by norm_num)
  rw [colouredSum_inv_cube_one hv hS, unknotValue_one]
  simp only [torusFactor_eq_prod AQField.a hv, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [QHolonomic.brc, shiftBrc, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Units.val_inv_eq_inv_val] at hS h1 h2 h3 ⊢
  have hq := (AQField.q).ne_zero
  have ha := (AQField.a).ne_zero
  norm_num [zpow_ofNat, zpow_neg] at hS h1 h2 h3 ⊢
  generalize (AQField.q : AQField) = q at *
  generalize (AQField.a : AQField) = a at *
  have e1 : q - q⁻¹ = (q ^ 2 - 1) / q := by field_simp
  have e2 : q ^ 2 - (q ^ 2)⁻¹ = (q ^ 2 - 1) * (q ^ 2 + 1) / q ^ 2 := by field_simp; ring
  have e3 : q ^ 3 - (q ^ 3)⁻¹ = (q ^ 2 - 1) * (q ^ 4 + q ^ 2 + 1) / q ^ 3 := by field_simp; ring
  have e4 : a * q⁻¹ - q * a⁻¹ = (a ^ 2 - q ^ 2) / (a * q) := by field_simp
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at hS
  rw [e1, e2, e3, e4]
  simp only [div_ne_zero_iff, mul_ne_zero_iff] at h1 h2 h3 hS
  obtain ⟨⟨-, hc⟩, -⟩ := h2
  obtain ⟨⟨-, hd⟩, -⟩ := h3
  have h0 := h1.1
  have h4 := hS.1
  have hd' : 1 + q ^ 2 + q ^ 4 ≠ 0 := fun h => hd (by linear_combination h)
  field_simp
  ring_nf
  field_simp
  ring

/-- Inverting `a` and `q` in the value of the right-handed trefoil gives that of the left-handed
one: the two conventions for the sign of a curl differ by this mirror. -/
theorem trefoils_reduced_colour_one {P P' : ℕ → AQField}
    (hP : IsReducedSymmetricColouredHomfly Knot.rightTrefoil P)
    (hP' : IsReducedSymmetricColouredHomfly Knot.leftTrefoil P') :
    let F : AQField → AQField → AQField := fun a q => (q ^ 2 + (q ^ 2)⁻¹) / a ^ 2 - 1 / a ^ 4
    P 1 = F (AQField.a : AQField) (AQField.q : AQField) ∧
      P' 1 = F (AQField.a : AQField)⁻¹ (AQField.q : AQField)⁻¹ ∧ P 1 ≠ P' 1 := by
  intro F
  refine ⟨rightTrefoil_reduced_colour_one hP, ?_, fun h => ?_⟩
  · rw [leftTrefoil_reduced_colour_one hP']
    simp only [F, inv_pow, inv_inv, one_mul, div_eq_mul_inv]
    ring
  · rw [rightTrefoil_reduced_colour_one hP, leftTrefoil_reduced_colour_one hP'] at h
    have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
    have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
    field_simp at h
    have h2 : (MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 1 ^ 4 + 1) - MvPolynomial.X 1 ^ 2 :
        MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.X 0 ^ 6 * (1 + MvPolynomial.X 1 ^ 4) -
          MvPolynomial.X 0 ^ 8 * MvPolynomial.X 1 ^ 2 :=
      IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField (by
        simp only [AQField.a, AQField.q, AQField.var, Units.val_mk0] at h
        simp only [map_mul, map_sub, map_add, map_pow, map_one]
        linear_combination h)
    have := congrArg (MvPolynomial.eval ![(2 : ℚ), 1]) h2
    norm_num at this

/-- The constant sequence one is not the reduced invariant of the right-handed trefoil. -/
theorem not_reduced_rightTrefoil_one :
    ¬ IsReducedSymmetricColouredHomfly Knot.rightTrefoil fun _ => 1 := by
  intro h
  have h1 := rightTrefoil_reduced_colour_one h
  have ha : (AQField.a : AQField) ≠ 0 := AQField.a.ne_zero
  have hq : (AQField.q : AQField) ≠ 0 := AQField.q.ne_zero
  field_simp at h1
  have h2 : (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) =
      MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 1 ^ 4 + 1) - MvPolynomial.X 1 ^ 2 :=
    IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField (by
      simp only [AQField.a, AQField.q, AQField.var, Units.val_mk0] at h1
      simp only [map_mul, map_sub, map_add, map_pow, map_one]
      linear_combination h1)
  have := congrArg (MvPolynomial.eval ![(1 : ℚ), 2]) h2
  norm_num at this

/-- The zero sequence is not the reduced invariant of the unknot. -/
theorem not_reduced_zero : ¬ IsReducedSymmetricColouredHomfly Knot.unknot fun _ => 0 :=
  fun h => zero_ne_one (α := AQField) (reduced_colour_zero h)

end Homfly.SymmetricColouredSanity

end
