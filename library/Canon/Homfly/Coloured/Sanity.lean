/-
Tests of the HOMFLY-PT invariants coloured by partitions.
-/
import Canon.Homfly.Coloured
import Canon.Homfly.SymmetricColoured
import Canon.Lemmas.Homfly.SymmetricColoured.ValueFormula
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.TrivialColour
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Lemmas.QuantumInvariant.TypeACabling.ColouredValue
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.LMOV.Cable.Evaluation
import Canon.QuantumInvariant.ClosureSurgery.Sanity

/-!
# Tests of the coloured invariants

* a link has at most one family of invariants and has one, so that the substitution `t = q ^ N`
  gives a two-variable invariant; for knots it comes from skein theory;
* the invariant coloured by empty partitions is `1`;
* on knots they are the skein values of the satellites by the closed idempotents;
* the unknot coloured by the box has the value `(a - a⁻¹) / (q - q⁻¹)`, and by the row of `r`
  boxes the product of Liu and Peng;
* the positive Hopf link coloured by boxes has the value `a (a - a⁻¹) + δ²`, with `δ` the value of
  the unknot: the power from the linking number is there and has the right sign.
-/

noncomputable section

namespace Homfly.ColouredSanity

open QuantumGroup MvPolynomial SymColour
open scoped Manifold

/-- The parameter of `ℚ(s)`. -/
def param : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The parameter is not a root of unity. -/
theorem not_isOfFinOrder_param : ¬ IsOfFinOrder param :=
  QuantumInvariant.not_isOfFinOrder_of_transcendental param transcendental_t.1

/-- The value at a rank is the value under the substitution `a = u ^ N`, `q = u`. -/
theorem hasValueAtRank_iff (n : ℕ) (x : AQField) (y : RatFunc ℚ) :
    HasValueAtRank (n + 1) x y ↔
      Specialises (powHom (param ^ (n + 1)) ((n + 1 : ℕ) : ℤ)) x y := by
  have h : atRank (n + 1) = powHom (param ^ (n + 1)) ((n + 1 : ℕ) : ℤ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [atRank, powHom, aeval_X, aeval_X, zpow_natCast]
    fin_cases i <;> simp [param, ← pow_mul]
  rw [HasValueAtRank, Specialises, h]

/-- There is at most one family of coloured invariants. -/
theorem isColouredHomfly_unique {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {W W' : (Fin k → YoungDiagram) → AQField} (h : IsColouredHomfly L W)
    (h' : IsColouredHomfly L W') : W = W' := by
  funext A
  refine eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  obtain ⟨n, ⟨y, hy, hW⟩, ⟨y', hy', hW'⟩, hn⟩ :=
    ((h A).and ((h' A).and (Filter.eventually_ge_atTop B))).exists
  rw [hasValueAtRank_iff] at hW hW'
  rw [QuantumInvariant.IsLinkValue.unique hy' hy] at hW'
  refine ⟨_, _, _, ?_, ?_, hW, hW'⟩
  · rw [Units.val_pow_eq_pow_val]
    exact transcendental_t.2.pow n.succ_pos
  · simp only [Int.natAbs_natCast]
    omega

/-- The invariant coloured by empty partitions is `1`. -/
theorem isColouredHomfly_bot {k : ℕ} (hk : 0 < k)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {W : (Fin k → YoungDiagram) → AQField} (h : IsColouredHomfly L W) :
    W (fun _ => ⊥) = 1 := by
  classical
  refine eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  obtain ⟨n, ⟨y, hy, hW⟩, hn⟩ := ((h fun _ => ⊥).and (Filter.eventually_ge_atTop B)).exists
  rw [hasValueAtRank_iff] at hW
  have hy1 : y = 1 := by
    obtain ⟨hs, m, w, e, hfc, N, ρ, col, hρ, hcol, w₀, hw₀, rfl⟩ := hy
    have hwt : ∀ c : Fin k, (fun j : Fin n => (((⊥ : YoungDiagram).rowLen j : ℕ) : ℤ) -
        (⊥ : YoungDiagram).rowLen ((j : ℕ) + 1)) = 0 := fun _ => by
      funext j
      have hrow : ∀ i, (⊥ : YoungDiagram).rowLen i = 0 := fun i => by
        by_contra hne
        exact YoungDiagram.notMem_bot _
          (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne) : (i, 0) ∈ _)
      simp [hrow]
    obtain ⟨a, ha⟩ := hcol ⟨0, hk⟩
    rw [hwt ⟨0, hk⟩] at ha
    refine Eq.trans (congrArg _ (funext fun j => funext fun μ => ?_))
      (QuantumInvariant.braidValue_single_zero _ _ (fun i hi =>
        QuantumInvariant.pow_index_pow_ne_one _ _ hw₀.isFiniteType hs i hi) hρ hw₀ ⟨a, ha⟩ w)
    obtain ⟨c, rfl⟩ := hfc.bijective_naming.2 j
    simp only [hwt c, Pi.single_apply, eq_comm (a := μ)]
    by_cases hμ : (0 : Fin n → ℤ) = μ
    · rw [if_pos hμ, if_pos ⟨c, rfl, hμ⟩]
    · rw [if_neg hμ, if_neg fun ⟨c', _, hc'⟩ => hμ hc']
  have hcor : linkingCorrection L (fun _ => ⊥) = 0 := by
    simp [linkingCorrection]
  rw [hy1, hcor, zpow_zero, mul_one] at hW
  refine ⟨_, _, 1, ?_, ?_, hW, Specialises.one⟩
  · rw [Units.val_pow_eq_pow_val]
    exact transcendental_t.2.pow n.succ_pos
  · simp only [Int.natAbs_natCast]
    omega

/-- The zero family is not the family of invariants of any link. -/
theorem not_isColouredHomfly_zero {k : ℕ} (hk : 0 < k)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ¬ IsColouredHomfly L (fun _ => 0) := fun h =>
  zero_ne_one (isColouredHomfly_bot hk h)

/-- On knots the skein values of the satellites by the closed idempotents are the invariants. -/
theorem isColouredHomfly_of_satellite {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (hL : L'.toLink = K)
    (hsl : L'.IsSelfLinkingNumber 0) {W : (Fin 1 → YoungDiagram) → AQField}
    (hW : ∀ A, IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' (A 0) (W A)) :
    IsColouredHomfly K W := by
  intro A
  filter_upwards [Filter.eventually_ge_atTop ((A 0).colLen 0)] with n hn
  obtain ⟨y, hy⟩ := QuantumInvariant.exists_isLinkValue (CartanDatum.typeA n) param
    (CartanDatum.isFiniteType_typeA n) not_isOfFinOrder_param ⟨K.toSphere, fun _ => 0⟩
    (fun c i => ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1))
    (fun c => isDominant_rows (A c) n)
  refine ⟨y, hy, (hasValueAtRank_iff n _ _).2 ?_⟩
  have hcor : linkingCorrection K A = 0 := by simp [linkingCorrection]
  rw [hcor, zpow_zero, one_mul]
  refine specialises_linkValue hL hsl (hW A) (by omega) rfl ?_
  have e : (fun _ : Fin 1 => fun i : Fin n => ((A 0).rowLen i : ℤ) - (A 0).rowLen ((i : ℕ) + 1)) =
      fun (c : Fin 1) (i : Fin n) => ((A c).rowLen i : ℤ) - (A c).rowLen ((i : ℕ) + 1) :=
    funext fun c => by rw [Subsingleton.elim c 0]
  rw [e]
  exact hy

/-- Every knot has coloured invariants. -/
theorem exists_isColouredHomfly_knot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ W, IsColouredHomfly K W := by
  obtain ⟨L', hL, hsl⟩ := exists_framing_selfLinking_zero K
  choose W hW using fun A : Fin 1 → YoungDiagram => exists_isSatelliteValue L' (A 0)
  exact ⟨W, isColouredHomfly_of_satellite hL hsl hW⟩

/-- The powers of `q ^ (1/N)` cancel for every link and colouring: the two-variable invariant
exists and is unique. -/
theorem existsUnique_isColouredHomfly {k : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) : ∃! W, IsColouredHomfly L W :=
  existsUnique_of_exists_of_unique
    (let ⟨_, _, _, _, _, _, _, hW⟩ := LMOV.Cable.exists_isColouredHomfly_colouredValue L
     ⟨_, hW⟩)
    fun _ _ => isColouredHomfly_unique

/-- The unknot coloured by a row of `r` boxes has the value
`∏ (a q ^ c - a⁻¹ q ^ (-c)) / (q ^ h - q ^ (-h))` over the boxes. -/
theorem isColouredHomfly_unknot_row {W : (Fin 1 → YoungDiagram) → AQField}
    (h : IsColouredHomfly Knot.unknot W) (r : ℕ) :
    W (fun _ => symmetricColour r) = symmetricUnknotValue r := by
  obtain ⟨L', hL, hsl, hy⟩ := isSymmetricColouredHomfly_unknot r
  have hsl' := hsl 0 L' rfl rfl
  classical
  choose V hV using fun A : Fin 1 → YoungDiagram => exists_isSatelliteValue L' (A 0)
  rw [isColouredHomfly_unique h (isColouredHomfly_of_satellite hL hsl' hV)]
  exact isSatelliteValue_unique hL hL hsl' hsl' (hV _) hy

/-- The unknot coloured by the box has the value `(a - a⁻¹) / (q - q⁻¹)`. -/
theorem isColouredHomfly_unknot_box {W : (Fin 1 → YoungDiagram) → AQField}
    (h : IsColouredHomfly Knot.unknot W) :
    W (fun _ => symmetricColour 1) =
      ((AQField.a : AQField) - ((AQField.a⁻¹ : AQFieldˣ) : AQField)) /
        ((AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField)) := by
  rw [isColouredHomfly_unknot_row h 1]
  simp [symmetricUnknotValue]

/-- The weight of the box is the first fundamental weight. -/
theorem box_weight (n : ℕ) :
    (fun j : Fin n => ((symmetricColour 1).rowLen j : ℤ) -
      (symmetricColour 1).rowLen ((j : ℕ) + 1)) = fun j : Fin n => if j.val = 0 then 1 else 0 := by
  funext j
  simp only [rowLen_symmetricColour]
  split_ifs <;> simp_all

/-- The word of the positive Hopf link. -/
abbrev hopfWord : List (Fin (2 - 1) × Bool) := [(0, true), (0, true)]

/-- The positive Hopf link, the closed braid of `σ₀ σ₀`. -/
def hopf : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Braid.ClosedBraid.closedBraid hopfWord id Braid.existsUnique_sameCycle_sq

/-- The Hopf link has linking number `1`. -/
theorem linkingNumber_hopf : hopf.linkingNumber 0 1 = 1 := by
  rw [← Knot.Link.sphereLinkingNumber_toSphere]
  exact (Braid.isFramedClosure_sq Braid.existsUnique_sameCycle_sq).sphereLinkingNumber_hopf
    (a := (0 : Fin 2)) (b := 1) (by decide)

/-- With boxes on both components the power for the Hopf link is `s²`. -/
theorem linkingCorrection_hopf : linkingCorrection hopf (fun _ => symmetricColour 1) = 2 := by
  have hcard : (symmetricColour 1).card = 1 := by decide
  simp [linkingCorrection, Fin.sum_univ_two, linkingNumber_hopf, hcard]

/-- With boxes on both components the power for the Hopf link of linking number `-1` is `s⁻²`. -/
theorem linkingCorrection_hopfLink :
    linkingCorrection Knot.hopfLink (fun _ => symmetricColour 1) = -2 := by
  have hcard : (symmetricColour 1).card = 1 := by decide
  simp [linkingCorrection, Fin.sum_univ_two,
    Knot.Link.linkingNumber_hopfLink (show (0 : Fin 2) ≠ 1 by decide), hcard]

/-- The value of the Hopf link coloured by boxes for `sl_(n+1)`. -/
theorem exists_isLinkValue_hopf (n : ℕ) :
    ∃ d y : RatFunc ℚ,
      d * ((param : RatFunc ℚ) ^ (n + 1) - ((param : RatFunc ℚ) ^ (n + 1))⁻¹) =
        (param : RatFunc ℚ) ^ ((n + 1) ^ 2) - ((param : RatFunc ℚ) ^ ((n + 1) ^ 2))⁻¹ ∧
      (param : RatFunc ℚ) ^ 2 * y = (param : RatFunc ℚ) ^ ((n + 1) ^ 2) *
          ((param : RatFunc ℚ) ^ ((n + 1) ^ 2) - ((param : RatFunc ℚ) ^ ((n + 1) ^ 2))⁻¹) +
          d ^ 2 ∧
      QuantumInvariant.IsLinkValue (CartanDatum.typeA n) param ⟨hopf.toSphere, fun _ => 0⟩
        (fun _ j => ((symmetricColour 1).rowLen j : ℤ) -
          (symmetricColour 1).rowLen ((j : ℕ) + 1)) y := by
  classical
  have hs := not_isOfFinOrder_param
  have hC := CartanDatum.isFiniteType_typeA n
  have hq : ∀ m : ℕ, m ≠ 0 → (param ^ (CartanDatum.typeA n).index) ^ m ≠ 1 :=
    fun m hm => QuantumInvariant.pow_index_pow_ne_one _ param hC hs m hm
  obtain ⟨ρ, hE, hF, hK⟩ := QuantumInvariant.exists_chain_generators (n := n)
    (param ^ (CartanDatum.typeA n).index)
    (QuantumInvariant.pow_index_sub_inv_ne_zero (CartanDatum.typeA n) param hC hs)
  have hρ := QuantumInvariant.isHighestWeightSum_of_chain_generators param ρ hE hF hK
  obtain ⟨w₀, hw₀⟩ := (CartanDatum.exists_isLongestWord_iff (CartanDatum.typeA n)).2 hC
  set G := ρ (Uq.K _ _ _ (-(CartanDatum.typeA n).twoRho)) with hG
  set c := QuantumInvariant.vectorCrossing param (n := n) with hc
  have hbr : braiding (CartanDatum.typeA n) param ρ ρ w₀ = c :=
    QuantumInvariant.braiding_eq_vectorCrossing param ρ hs hE hF hK w₀ hw₀
  set X : RatFunc ℚ := (param : RatFunc ℚ) with hX
  have hX0 : X ≠ 0 := param.ne_zero
  set A : RatFunc ℚ := X ^ ((n + 1) ^ 2) with hA
  have hA0 : A ≠ 0 := pow_ne_zero _ hX0
  have htr : G.trace * (X ^ (n + 1) - (X ^ (n + 1))⁻¹) = A - A⁻¹ := by
    have h := QuantumInvariant.trace_K_neg_twoRho_mul param ρ hK
    simpa [QuantumInvariant.hS, QuantumInvariant.hV, hA, hX] using h
  -- the partial trace of the crossing is the twist
  have hpt : ∀ a b, ∑ x, ∑ y, G y x * c (a, x) (b, y) =
      X⁻¹ * A * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (RatFunc ℚ)) a b := fun a b => by
    have h := partialTrace_braiding (CartanDatum.typeA n) param ρ hq _ hρ w₀ hw₀ a b
    rw [hbr, QuantumInvariant.scaledCasimir_vector] at h
    rw [h]
    congr 1
    rw [Units.val_zpow_eq_zpow_val, hA, eq_inv_mul_iff_mul_eq₀ hX0, ← hX, ← zpow_natCast,
      ← zpow_one_add₀ hX0]
    push_cast
    congr 1
    ring
  have hsum : ∑ a, ∑ b, ∑ a', ∑ b', G a a' * G b b' * c (a', b') (a, b) =
      X⁻¹ * A * G.trace := by
    have e : ∀ a a', ∑ b, ∑ b', G a a' * G b b' * c (a', b') (a, b) =
        G a a' * (X⁻¹ * A * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (RatFunc ℚ)) a' a) :=
      fun a a' => by
        rw [← hpt a' a, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_congr rfl fun a' _ => e a a', Finset.sum_eq_single a]
    · simp [mul_comm]
    · intro a' _ h
      simp [Matrix.one_apply_ne h]
    · simp
  have hone : ∑ a, ∑ b, ∑ a', ∑ b', G a a' * G b b' *
      (1 : Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) (RatFunc ℚ))
        (a', b') (a, b) = G.trace ^ 2 := by
    simp only [Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and,
      Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
    rw [sq, Matrix.trace, Finset.sum_mul_sum]
    rfl
  let ω : ReshetikhinTuraev.Component hopfWord → (Fin n → ℤ) → RatFunc ℚ := fun j μ =>
    if ∃ k : Fin 2, ReshetikhinTuraev.Component.mk hopfWord k = j ∧
      (fun i : Fin n => ((symmetricColour 1).rowLen i : ℤ) -
        (symmetricColour 1).rowLen ((i : ℕ) + 1)) = μ then 1 else 0
  have hω : ∀ k, ω (ReshetikhinTuraev.Component.mk hopfWord k)
      (fun i : Fin n => if i.val = 0 then 1 else 0) = 1 := fun k =>
    if_pos ⟨k, rfl, box_weight n⟩
  refine ⟨G.trace, _, htr, ?_, hs, 2, hopfWord,
    fun k => ReshetikhinTuraev.Component.mk _ k,
    Braid.isFramedClosure_sq Braid.existsUnique_sameCycle_sq, n + 1, ρ, _, hρ,
    fun _ => ⟨0, (box_weight n).symm⟩, w₀, hw₀, rfl⟩
  rw [hbr, QuantumInvariant.braidValue_two_strands_of_mk_ne _ _ _ _ _ _ Braid.component_mk_sq_ne]
  have htwo : QuantumInvariant.twoStrandOp c hopfWord =
      (X⁻¹ * (X ^ (n + 1) - (X ^ (n + 1))⁻¹)) • c + (X⁻¹ * X⁻¹) • 1 := by
    simp only [QuantumInvariant.twoStrandOp, if_true, one_mul]
    exact QuantumInvariant.vectorCrossing_mul_self param
  show X ^ 2 * (∑ a, ∑ b, ω _ _ * ω _ _ * ∑ a', ∑ b', G a a' * G b b' *
    QuantumInvariant.twoStrandOp c hopfWord (a', b') (a, b)) = _
  simp only [hω, one_mul, htwo, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  simp only [mul_left_comm _ (X⁻¹ * (X ^ (n + 1) - (X ^ (n + 1))⁻¹)),
    mul_left_comm _ (X⁻¹ * X⁻¹), ← Finset.mul_sum]
  rw [hsum, hone]
  linear_combination (norm := (field_simp; ring)) A * htr

/-- The positive Hopf link coloured by boxes has the value `a (a - a⁻¹) + δ²`, where `δ` is the
value of the unknot. -/
theorem isColouredHomfly_hopf_box {W : (Fin 2 → YoungDiagram) → AQField}
    (h : IsColouredHomfly hopf W) :
    W (fun _ => symmetricColour 1) =
      (AQField.a : AQField) * ((AQField.a : AQField) - ((AQField.a⁻¹ : AQFieldˣ) : AQField)) +
        (((AQField.a : AQField) - ((AQField.a⁻¹ : AQFieldˣ) : AQField)) /
          ((AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField))) ^ 2 := by
  refine eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  obtain ⟨n, ⟨y', hy', hW⟩, hn⟩ :=
    ((h fun _ => symmetricColour 1).and (Filter.eventually_ge_atTop B)).exists
  obtain ⟨d, y, hd, hval, hy⟩ := exists_isLinkValue_hopf n
  rw [hasValueAtRank_iff, QuantumInvariant.IsLinkValue.unique hy' hy] at hW
  rw [linkingCorrection_hopf] at hW
  refine ⟨_, _, _, ?_, ?_, hW, ?_⟩
  · rw [Units.val_pow_eq_pow_val]
    exact transcendental_t.2.pow n.succ_pos
  · simp only [Int.natAbs_natCast]
    omega
  set u := param ^ (n + 1) with hu
  have hua : ((u ^ ((n + 1 : ℕ) : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      (param : RatFunc ℚ) ^ ((n + 1) ^ 2) := by
    rw [zpow_natCast, hu]
    simp [← pow_mul, sq]
  have huq : ((u : (RatFunc ℚ)ˣ) : RatFunc ℚ) = (param : RatFunc ℚ) ^ (n + 1) := by simp [hu]
  have hqne : (param : RatFunc ℚ) ^ (n + 1) - ((param : RatFunc ℚ) ^ (n + 1))⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro e
    refine not_isOfFinOrder_param (isOfFinOrder_iff_pow_eq_one.2
      ⟨(n + 1) + (n + 1), by omega, Units.ext ?_⟩)
    rw [Units.val_pow_eq_pow_val, Units.val_one, pow_add]
    nth_rw 1 [e]
    exact inv_mul_cancel₀ (pow_ne_zero _ param.ne_zero)
  have ha := specialises_a u ((n + 1 : ℕ) : ℤ)
  have hqq := specialises_q u ((n + 1 : ℕ) : ℤ)
  rw [hua] at ha
  rw [huq] at hqq
  have hai := ha.inv (pow_ne_zero _ param.ne_zero)
  have hqi := hqq.inv (pow_ne_zero _ param.ne_zero)
  have key := (ha.mul (ha.sub hai)).add (((ha.sub hai).div (hqq.sub hqi) hqne).pow 2)
  rw [← hd, mul_div_cancel_right₀ _ hqne, hd, ← hval] at key
  simpa [Units.val_inv_eq_inv_val, zpow_ofNat, param] using key

/-- Linking is seen: the Hopf link has invariants, and with boxes their value is not that of two
split unknots, the square of the value of one. -/
theorem exists_hopf_box_ne_split :
    ∃ W, IsColouredHomfly hopf W ∧ W (fun _ => symmetricColour 1) ≠
      (((AQField.a : AQField) - ((AQField.a⁻¹ : AQFieldˣ) : AQField)) /
        ((AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField))) ^ 2 := by
  obtain ⟨W, hW, -⟩ := existsUnique_isColouredHomfly hopf
  refine ⟨W, hW, fun e => ?_⟩
  rw [isColouredHomfly_hopf_box hW, add_eq_right, mul_eq_zero, sub_eq_zero] at e
  have ha : (AQField.a : AQField) * (AQField.a : AQField) = 1 := by
    nth_rw 2 [e.resolve_left AQField.a.ne_zero]
    exact Units.mul_inv _
  have h1 : (MvPolynomial.X 0 * MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = 1 :=
    IsFractionRing.injective _ AQField (by simpa [AQField.a, AQField.var] using ha)
  simpa using congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) h1

end Homfly.ColouredSanity

end
