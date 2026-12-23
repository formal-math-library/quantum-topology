/-
Tests of the DAHA-Jones values of iterated torus knots.
-/
import Canon.DAHA.TypeA.IteratedJones
import Canon.DAHA.TypeA.JonesPolynomial.Sanity
import Canon.DAHA.TypeA.Macdonald.Sanity
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Gaussian
import Canon.Lemmas.DAHA.TypeA.SigmaWord
import Canon.Lemmas.FurtherTheory.IteratedJones.CableValues
import Canon.Lemmas.SkeinStructure.EllipticHall.RankValue

/-!
# Tests of the iterated DAHA-Jones values

Pairs and words:

* a pair has a word exactly when its first entry is positive and its entries are coprime;
* the value does not depend on the words of the pairs.

Values at one box for every `N`, up to a monomial:

* the unknot, given by no pairs or by the pair `(1, 0)`, has `1 + t + ⋯ + t^(N-1)`;
* the trefoil, given by the pair `(3, 2)`, has that times `1 + q t - q t^N`;
* the `(2, 13)`-cable of the trefoil, given by the pairs `(3, 2), (2, 1)`, has that times a
  polynomial in `q`, `t` and `t^N`, which for `GL₂` and `q = t` is the Jones polynomial of the knot.

Other values:

* for `GL₂` the trefoil at a row and at a column of two boxes;
* for `GL₁` the pairs `(2, 1), (1, 1)` give `q^(-3/2)` and the pairs `(1, 1), (2, 1)` give `q^(-3)`,
  so the last pair acts first.

Properties:

* the pairs `(1, 1), (a, b)` have the value of the pair `(a, a + b)`;
* for one pair the quotient by the value of the unknot is the DAHA-Jones polynomial of the torus
  knot, up to a power of `t^(1/2)`.
-/

noncomputable section

namespace DAHA.TypeA.IteratedJonesTests

open FurtherTheory.IteratedJones

variable {K : Type*} [Field K] {n : ℕ}

/-- The Macdonald polynomial of one box is the sum of the variables. -/
theorem isMacdonald_box_iff (q v : Kˣ) (P : Laurent K n) :
    IsMacdonaldPolynomial q v MacdonaldSanity.box P ↔ P = variableSum K n := by
  refine isMacdonaldPolynomial_box_iff q v _ ?_ ?_ ?_ _
  · simp only [MacdonaldSanity.box, YoungDiagram.colLen, Nat.find_eq_iff]
    exact ⟨fun h => absurd (YoungDiagram.mem_ofRowLens.1 h).1 (by simp),
      fun m hm h => h (by
        obtain rfl : m = 0 := by omega
        exact YoungDiagram.mem_ofRowLens.2 ⟨by simp, by simp⟩)⟩
  · simp [MacdonaldSanity.box_rowLen]
  · intro j hj
    simp [MacdonaldSanity.box_rowLen, hj.ne']

/-- Example: the letter `τ₋` is a word of the pair `(1, 1)`. -/
theorem isCableWord_minus : IsCableWord (1, 1) (FreeGroup.of 1) := by
  simp [IsCableWord, JonesPolynomialSanity.modularImage_values.2.1]

/-- Example: the word `τ₊τ₋` is a word of the pair `(2, 1)`. -/
theorem isCableWord_plus_minus : IsCableWord (2, 1) (FreeGroup.of 0 * FreeGroup.of 1) := by
  simp [IsCableWord, JonesPolynomialSanity.modularImage_values.1,
    JonesPolynomialSanity.modularImage_values.2.1]

/-- Example: the word `τ₊τ₋²` is a word of the pair `(3, 2)`. -/
theorem isCableWord_trefoil : IsCableWord (3, 2) trefoilWord := by
  simp [IsCableWord, modularImage_trefoilWord]

/-- Non-examples: the word `τ₊⁻¹τ₋τ₊⁻¹`, of the column `(0, 1)`, is no word of that pair, and the
empty word none of `(1, 1)`. -/
theorem not_isCableWord :
    ¬ IsCableWord (0, 1)
        ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) ∧ ¬ IsCableWord (1, 1) 1 := by
  simp [IsCableWord]

/-- A pair has a word exactly when its first entry is positive and its entries are coprime. -/
theorem exists_isCableWord_iff (p : ℤ × ℤ) :
    (∃ g, IsCableWord p g) ↔ 0 < p.1 ∧ Int.gcd p.1 p.2 = 1 := by
  constructor
  · rintro ⟨g, hp, rfl⟩
    exact ⟨hp, SkeinStructure.Deformation.deg_column g⟩
  · rintro ⟨hp, hco⟩
    obtain ⟨g, h0, h1⟩ := SkeinStructure.Deformation.exists_word_column (p := p) hco
    exact ⟨g, hp, Prod.ext h0.symm h1.symm⟩

/-- A word of a pair is a word of the torus knot of that type. -/
theorem isTorusKnotWord_of_isCableWord {p : ℤ × ℤ} {g : FreeGroup (Fin 2)} (h : IsCableWord p g) :
    IsTorusKnotWord p.1 p.2 g :=
  Or.inl ⟨(congrArg Prod.fst h.2).symm, (congrArg Prod.snd h.2).symm⟩

/-- Words of the same pairs give the same iterate at a symmetric polynomial, a symmetric one. -/
theorem foldr_cableMap_eq (r v : Kˣ) {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    ∀ {ms : List (ℤ × ℤ)} {gs gs' : List (FreeGroup (Fin 2))},
      List.Forall₂ IsCableWord ms gs → List.Forall₂ IsCableWord ms gs' →
      gs.foldr (cableMap n r v) f = gs'.foldr (cableMap n r v) f ∧
        ∀ i, simpleSwap i (gs.foldr (cableMap n r v) f) = gs.foldr (cableMap n r v) f := by
  intro ms gs gs' h
  induction h generalizing gs' with
  | nil =>
    intro h'
    cases h'
    exact ⟨rfl, hf⟩
  | @cons p g ms gs hp _ ih =>
    intro h'
    cases h' with
    | @cons _ g' _ gs' hp' h' =>
      obtain ⟨he, hs⟩ := ih h'
      simp only [List.foldr_cons, ← he, cableMap]
      refine ⟨?_, fun i => ?_⟩
      · rw [tauWord_eq_scalarTauWord, scalarTauWord_ofLaurent_eq (by rw [mul_one, sq]) hs
          (congrArg Prod.fst (hp.2.symm.trans hp'.2)) (congrArg Prod.snd (hp.2.symm.trans hp'.2))]
      · rw [tauWord_eq_scalarTauWord]
        exact simpleSwap_polynomialRep (scalarTauWord_commute
          (fun i _ => (commute_tUnit_ofLaurent hs i).symm) g) (fun j => map_one _) i

/-- The value does not depend on the choice of the words of the pairs. -/
theorem iteratedJonesValue_congr {r v : Kˣ} {μ : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) {ms : List (ℤ × ℤ)}
    {gs gs' : List (FreeGroup (Fin 2))} (h : List.Forall₂ IsCableWord ms gs)
    (h' : List.Forall₂ IsCableWord ms gs') :
    iteratedJonesValue n r v hP h = iteratedJonesValue n r v hP h' :=
  congrArg (evalPow v) (foldr_cableMap_eq r v hP.symmetric h h').1

/-- Value: with no pairs one box gives `1 + t + ⋯ + t^(N-1)`. -/
theorem iteratedJonesValue_nil_box {r v : Kˣ} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (r ^ 2) v MacdonaldSanity.box P) :
    iteratedJonesValue n r v hP List.Forall₂.nil =
      ∑ j ∈ Finset.range (n + 1), ((v : K) ^ 2) ^ j := by
  obtain rfl := (isMacdonald_box_iff _ _ _).1 hP
  exact evalPow_variableSum

/-- Value: for `GL₂` over `ℚ` at `t^(1/2) = 2` one box gives `1 + t = 5`. -/
theorem iteratedJonesValue_box_five :
    ∀ μ : YoungDiagram, ∀ hP : IsMacdonaldPolynomial ((1 : ℚˣ) ^ 2) (Units.mk0 (2 : ℚ) two_ne_zero)
        μ (variableSum ℚ 1),
      iteratedJonesValue 1 1 (Units.mk0 (2 : ℚ) two_ne_zero) hP
        (List.Forall₂.nil (R := IsCableWord)) = 5 := by
  intro μ hP
  simp [iteratedJonesValue, variableSum, evalPow_single, mon, eps, Fin.sum_univ_two]
  norm_num

/-- Value: the unknot, given by any words of the pair `(1, 0)`, has the value of `P_λ`. -/
theorem iteratedJonesValue_unknot {r v : Kˣ} {μ : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) {g : FreeGroup (Fin 2)}
    (h : List.Forall₂ IsCableWord [(1, 0)] [g]) :
    iteratedJonesValue n r v hP h = evalPow v P := by
  rw [iteratedJonesValue_congr hP h
    (gs' := [1]) (List.forall₂_cons.2 ⟨by simp [IsCableWord], .nil⟩)]
  simp [iteratedJonesValue, cableMap, polynomialRep_ofLaurent]

/-- Value: the trefoil at one box, for every `N`. -/
theorem iteratedJonesValue_trefoil {r v : Kˣ} (hv : (v : K) ^ 2 ≠ 1) {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (r ^ 2) v MacdonaldSanity.box P) {gs : List (FreeGroup (Fin 2))}
    (h : List.Forall₂ IsCableWord [(3, 2)] gs) {q t : K} (hq : q = (r : K) ^ 2)
    (ht : t = (v : K) ^ 2) :
    iteratedJonesValue n r v hP h = ((r⁻¹ ^ 6 * v⁻¹ ^ (2 * n) : Kˣ) : K) *
      (∑ j ∈ Finset.range (n + 1), t ^ j) * (1 + q * t - q * t ^ (n + 1)) := by
  rw [iteratedJonesValue_congr hP h (List.forall₂_cons.2 ⟨isCableWord_trefoil, .nil⟩)]
  obtain rfl := (isMacdonald_box_iff _ _ _).1 hP
  refine (evalPow_trefoil (q := r ^ 2) (c := r) hv).trans ?_
  rw [hq, ht, Units.val_pow_eq_pow_val r, ← inv_pow r, ← pow_mul]

/-- Value: the `(2, 13)`-cable of the trefoil at one box, for every `N`. -/
theorem iteratedJonesValue_cable {r v : Kˣ} (hv : (v : K) ^ 2 ≠ 1) {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (r ^ 2) v MacdonaldSanity.box P) {gs : List (FreeGroup (Fin 2))}
    (h : List.Forall₂ IsCableWord [(3, 2), (2, 1)] gs) {q t a : K} (hq : q = (r : K) ^ 2)
    (ht : t = (v : K) ^ 2) (ha : a = t ^ (n + 1)) :
    iteratedJonesValue n r v hP h = ((r⁻¹ ^ 26 * v⁻¹ ^ (5 * n) : Kˣ) : K) *
      (∑ j ∈ Finset.range (n + 1), t ^ j) *
        (1 + q * t + q ^ 2 * t + q ^ 2 * t ^ 2 + q ^ 3 * t + q ^ 3 * t ^ 2 + q ^ 3 * t ^ 3 +
          2 * q ^ 4 * t ^ 2 + q ^ 4 * t ^ 3 + q ^ 4 * t ^ 4 + 2 * q ^ 5 * t ^ 3 + q ^ 5 * t ^ 4 +
          q ^ 5 * t ^ 5 + 2 * q ^ 6 * t ^ 4 + q ^ 6 * t ^ 5 + q ^ 6 * t ^ 6 + q ^ 7 * t ^ 5 +
          q ^ 7 * t ^ 6 + q ^ 7 * t ^ 7 + q ^ 8 * t ^ 8 -
        a * (q + q ^ 2 + q ^ 2 * t + q ^ 3 + 2 * q ^ 3 * t + q ^ 3 * t ^ 2 + 3 * q ^ 4 * t +
          2 * q ^ 4 * t ^ 2 + q ^ 4 * t ^ 3 + q ^ 5 * t + 4 * q ^ 5 * t ^ 2 + 2 * q ^ 5 * t ^ 3 +
          q ^ 5 * t ^ 4 + q ^ 6 * t ^ 2 + 4 * q ^ 6 * t ^ 3 + 2 * q ^ 6 * t ^ 4 + q ^ 6 * t ^ 5 +
          q ^ 7 * t ^ 3 + 3 * q ^ 7 * t ^ 4 + 2 * q ^ 7 * t ^ 5 + q ^ 7 * t ^ 6 + q ^ 8 * t ^ 5 +
          q ^ 8 * t ^ 6 + q ^ 8 * t ^ 7) +
        a ^ 2 * (q ^ 3 + q ^ 4 + q ^ 4 * t + q ^ 5 + 2 * q ^ 5 * t + q ^ 5 * t ^ 2 +
          2 * q ^ 6 * t + 2 * q ^ 6 * t ^ 2 + q ^ 6 * t ^ 3 + 2 * q ^ 7 * t ^ 2 +
          2 * q ^ 7 * t ^ 3 + q ^ 7 * t ^ 4 + q ^ 8 * t ^ 3 + q ^ 8 * t ^ 4 + q ^ 8 * t ^ 5) -
        a ^ 3 * (q ^ 6 + q ^ 7 * t + q ^ 8 * t ^ 2)) := by
  rw [iteratedJonesValue_congr hP h (List.forall₂_cons.2 ⟨isCableWord_trefoil,
    List.forall₂_cons.2 ⟨isCableWord_plus_minus, .nil⟩⟩)]
  obtain rfl := (isMacdonald_box_iff _ _ _).1 hP
  refine (evalPow_cable (q := r ^ 2) (c := r) hv).trans ?_
  rw [ha, hq, ht, Units.val_pow_eq_pow_val r, ← inv_pow r, ← pow_mul]
  rfl

/-- Value: for `GL₂` and `q = t` the `(2, 13)`-cable of the trefoil has `1 + t` times its Jones
polynomial, up to a monomial. -/
theorem iteratedJonesValue_cable_jones {v : Kˣ} (hv : (v : K) ^ 2 ≠ 1) {P : Laurent K 1}
    (hP : IsMacdonaldPolynomial (v ^ 2) v MacdonaldSanity.box P) {gs : List (FreeGroup (Fin 2))}
    (h : List.Forall₂ IsCableWord [(3, 2), (2, 1)] gs) {t : K} (ht : t = (v : K) ^ 2) :
    iteratedJonesValue 1 v v hP h = ((v⁻¹ ^ 31 : Kˣ) : K) * (1 + t) * (1 + t ^ 2 + t ^ 4 - t ^ 5 +
      t ^ 6 - 2 * t ^ 7 + t ^ 8 - 2 * t ^ 9 + 2 * t ^ 10 - t ^ 11) := by
  rw [iteratedJonesValue_cable hv hP h ht ht rfl, Finset.sum_range_succ, Finset.sum_range_one,
    mul_one, ← pow_add]
  ring

/-- Value: the trefoil at a row of two boxes, for `GL₂`.  The factor `1 + t² + k t` is the value of
`P_(2)` and the last one Cherednik's superpolynomial of that colour at `a = -t²`. -/
theorem iteratedJonesValue_trefoil_row {r v : Kˣ} (hr : (r : K) ^ 2 ≠ 1) (hv : (v : K) ^ 2 ≠ 1)
    (hrv : 1 - (r : K) ^ 2 * (v : K) ^ 2 ≠ 0) {q t k : K} (hq : q = (r : K) ^ 2)
    (ht : t = (v : K) ^ 2) (hk : k = (1 + q) * (1 - t) / (1 - q * t)) :
    ∃ hP : IsMacdonaldPolynomial (r ^ 2) v MacdonaldSanity.twoBox
        (mon ![2, 0] + mon ![0, 2] + k • mon ![1, 1] : Laurent K 1),
      ∀ {gs : List (FreeGroup (Fin 2))} (h : List.Forall₂ IsCableWord [(3, 2)] gs),
        iteratedJonesValue 1 r v hP h = ((r⁻¹ ^ 24 * v⁻¹ ^ 4 : Kˣ) : K) * (1 + t ^ 2 + k * t) *
          (1 + q ^ 2 * t + q ^ 3 * t + q ^ 4 * t ^ 2 -
            t ^ 2 * (q ^ 2 + q ^ 3 + q ^ 4 * t + q ^ 5 * t) + t ^ 4 * q ^ 5) := by
  have hP : IsMacdonaldPolynomial (r ^ 2) v MacdonaldSanity.twoBox
      (mon ![2, 0] + mon ![0, 2] + k • mon ![1, 1] : Laurent K 1) := by
    rw [hk, hq, ht, ← Units.val_pow_eq_pow_val r]
    exact MacdonaldSanity.isMacdonald_two_two_variables (r ^ 2) v (by simpa using hrv)
      (by simpa using hr)
  refine ⟨hP, fun h => ?_⟩
  rw [iteratedJonesValue_congr hP h (List.forall₂_cons.2 ⟨isCableWord_trefoil, .nil⟩)]
  exact evalPow_trefoil_row r hv hrv hq ht hk

/-- Value: for the trefoil and one column of two boxes `GL₂` gives `q⁻⁶ t³`. -/
theorem iteratedJonesValue_trefoil_column {r v : Kˣ} {P : Laurent K 1}
    (hP : IsMacdonaldPolynomial (r ^ 2) v twoBoxColumn P) {gs : List (FreeGroup (Fin 2))}
    (h : List.Forall₂ IsCableWord [(3, 2)] gs) :
    iteratedJonesValue 1 r v hP h = ((r ^ (-12 : ℤ) * v ^ (6 : ℤ) : Kˣ) : K) := by
  rw [iteratedJonesValue_congr hP h (List.forall₂_cons.2 ⟨isCableWord_trefoil, .nil⟩)]
  simp only [iteratedJonesValue, List.foldr_cons, List.foldr_nil, cableMap]
  rw [eq_of_isMacdonaldPolynomial_column_two hP, tauWord_eq_scalarTauWord,
    polynomialRep_trefoil_product, map_smul, smul_eq_mul, Units.val_mul]
  congr 1
  · rw [← zpow_natCast, ← zpow_mul]
    norm_num
  · simp [evalPow_single, mon, Fin.sum_univ_two]

/-- Value and order of iteration: for `GL₁` at one box the pairs `(2, 1)` and `(1, 1)` in the two
orders give `q^(-3/2)` and `q^(-3)`. -/
theorem iteratedJonesValue_order {r v : Kˣ} {P : Laurent K 0}
    (hP : IsMacdonaldPolynomial (r ^ 2) v MacdonaldSanity.box P) {gs gs' : List (FreeGroup (Fin 2))}
    (h : List.Forall₂ IsCableWord [(2, 1), (1, 1)] gs)
    (h' : List.Forall₂ IsCableWord [(1, 1), (2, 1)] gs') :
    iteratedJonesValue 0 r v hP h = (↑r⁻¹ : K) ^ 3 ∧
      iteratedJonesValue 0 r v hP h' = (↑r⁻¹ : K) ^ 6 := by
  rw [iteratedJonesValue_congr hP h (List.forall₂_cons.2 ⟨isCableWord_plus_minus,
      List.forall₂_cons.2 ⟨isCableWord_minus, .nil⟩⟩),
    iteratedJonesValue_congr hP h' (List.forall₂_cons.2 ⟨isCableWord_minus,
      List.forall₂_cons.2 ⟨isCableWord_plus_minus, .nil⟩⟩)]
  obtain rfl := (isMacdonald_box_iff _ _ _).1 hP
  exact ⟨evalPow_plus_minus r v, evalPow_minus_plus r v⟩

/-- Order of iteration: for `GL₁` over `ℚ` at `q^(1/2) = 2` the pairs `(2, 1), (1, 1)` give `1/8`,
and not `1/64`. -/
theorem iteratedJonesValue_eighth :
    ∀ μ : YoungDiagram, ∀ hP : IsMacdonaldPolynomial ((Units.mk0 (2 : ℚ) two_ne_zero) ^ 2) 1 μ
        (variableSum ℚ 0),
      ∀ h : List.Forall₂ IsCableWord
        [(2, 1), (1, 1)] [FreeGroup.of 0 * FreeGroup.of 1, FreeGroup.of 1],
      iteratedJonesValue 0 (Units.mk0 (2 : ℚ) two_ne_zero) 1 hP h = 1 / 8 := by
  intro μ hP h
  refine (evalPow_plus_minus (Units.mk0 (2 : ℚ) two_ne_zero) 1).trans ?_
  norm_num

/-- Value: for `GL₁` over `ℚ` at `q^(1/2) = 2` the pair `(1, 1)` gives `1/2`. -/
theorem iteratedJonesValue_half :
    ∀ μ : YoungDiagram, ∀ hP : IsMacdonaldPolynomial ((Units.mk0 (2 : ℚ) two_ne_zero) ^ 2) 1 μ
        (variableSum ℚ 0),
      ∀ h : List.Forall₂ IsCableWord [(1, 1)] [FreeGroup.of 1],
      iteratedJonesValue 0 (Units.mk0 (2 : ℚ) two_ne_zero) 1 hP h = 1 / 2 := by
  intro μ hP h
  refine (evalPow_minus (Units.mk0 (2 : ℚ) two_ne_zero) 1).trans ?_
  norm_num

/-- A pair `(1, 1)` in front of a pair `(a, b)` changes the framing: the two have the value of the
pair `(a, a + b)`. -/
theorem iteratedJonesValue_one_one_cons {r v : Kˣ} {μ : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) {a b : ℤ} {ms : List (ℤ × ℤ)}
    {gs gs' : List (FreeGroup (Fin 2))} (h : List.Forall₂ IsCableWord ((1, 1) :: (a, b) :: ms) gs)
    (h' : List.Forall₂ IsCableWord ((a, a + b) :: ms) gs') :
    iteratedJonesValue n r v hP h = iteratedJonesValue n r v hP h' := by
  cases h with
  | @cons _ g₁ _ _ h₁ h =>
    cases h with
    | @cons _ g₂ _ gs h₂ h =>
      have hg : IsCableWord (a, a + b) (FreeGroup.of 1 * g₂) := by
        obtain ⟨hpos, he⟩ := h₂
        rw [Prod.mk.injEq] at he
        refine ⟨hpos, ?_⟩
        rw [map_mul, Matrix.SpecialLinearGroup.coe_mul,
          JonesPolynomialSanity.modularImage_values.2.1]
        simp [Matrix.mul_apply, Fin.sum_univ_two, ← he.1, ← he.2]
      rw [iteratedJonesValue_congr hP (List.forall₂_cons.2 ⟨h₁, List.forall₂_cons.2 ⟨h₂, h⟩⟩)
          (List.forall₂_cons.2 ⟨isCableWord_minus, List.forall₂_cons.2 ⟨h₂, h⟩⟩),
        iteratedJonesValue_congr hP h' (List.forall₂_cons.2 ⟨hg, h⟩)]
      exact congrArg (evalPow v) (wordAction_minus_comp (q := r ^ 2) (c := r) g₂ _)

/-- One pair: over the value of the unknot the value is the DAHA-Jones polynomial of the torus knot,
up to a power of `t^(1/2)`. -/
theorem isJonesPolynomial_iteratedJonesValue {r v : Kˣ} {μ : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) (h0 : evalPow v P ≠ 0) {p : ℤ × ℤ}
    {gs : List (FreeGroup (Fin 2))} (h : List.Forall₂ IsCableWord [p] gs) :
    IsJonesPolynomial n r v p.1 p.2 μ (((v ^ (-(n * (p.1 - 1) * μ.card : ℤ)) : Kˣ) : K) *
      (iteratedJonesValue n r v hP h / evalPow v P)) := by
  cases h with
  | @cons _ g _ _ h h' =>
    cases h'
    have hd := mem_degreePart_of_isMacdonaldPolynomial hP
    have hD := wordAction_mem_degreePart (q := r ^ 2) (v := v) r g hd one_mem_degreePart
    have hz : ((v ^ (-((n : ℤ) * μ.card)) : Kˣ) : K) ≠ 0 := Units.ne_zero _
    refine ⟨P, g, hP, ?_, ⟨(congrArg Prod.fst h.2).symm, (congrArg Prod.snd h.2).symm⟩, ?_⟩
    · rw [evalRho_eq_smul_evalPow v hd]
      exact mul_ne_zero hz h0
    · refine (congrArg (· / evalRho v P) (evalRho_eq_smul_evalPow v hD)).trans ?_
      have he : v ^ (-((n : ℤ) * (p.1 * μ.card + 0))) / v ^ (-((n : ℤ) * μ.card)) =
          v ^ (-(n * (p.1 - 1) * μ.card : ℤ)) := by
        rw [div_eq_mul_inv, ← zpow_sub]
        congr 1
        ring
      rw [evalRho_eq_smul_evalPow v hd, mul_div_mul_comm, ← Units.val_div_eq_div_val, ← he,
        congrArg Prod.fst h.2]
      rfl

/-- For independent parameters the value of the unknot is not zero. -/
theorem evalPow_ne_zero {r v : Kˣ} (hgen : IndependentParameters (r ^ 2) v) {μ : YoungDiagram}
    {P : Laurent K n} (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) : evalPow v P ≠ 0 := by
  have h := SkeinStructure.evalRho_ne_zero_of_isMacdonaldPolynomial hgen hP
  rw [evalRho_eq_smul_evalPow v (mem_degreePart_of_isMacdonaldPolynomial hP)] at h
  exact right_ne_zero_of_mul h

end DAHA.TypeA.IteratedJonesTests

end
