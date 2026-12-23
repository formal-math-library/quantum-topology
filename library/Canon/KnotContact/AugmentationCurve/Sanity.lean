/-
Tests of the augmentation variety and polynomial in two variables.
-/
import Canon.KnotContact.AugmentationCurve
import Canon.Lemmas.APolynomial.Examples
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Checks.AlgebraicSet.PureParts
import Canon.Lemmas.KnotContact.ReducibleAugmentation
import Canon.Lemmas.KnotContact.UnknotAugmentation
import Canon.Lemmas.NgDGA.TrefoilCurve

/-!
# Tests of the augmentation curve

The word without letters on one strand, whose closure is the unknot: its variety is the union of
the lines `λ = 1` and `μ = -1` and its polynomial is `(λ - 1) (μ + 1)` up to sign; wrong
candidates; the right-handed trefoil has the point `(1/8, 2)` of the curve `λ μ³ = 1` and not its
mirror `(8, 2)`, its whole variety is the union of the three curves and its polynomial is
`(λ - 1) (μ + 1) (λ μ³ - 1)` up to sign. For every word closing to a knot the polynomial
exists, is unique up to sign, is divisible by `(λ - 1) (μ + 1)` and cuts out the irreducible
components of greatest dimension where these are curves; other words have an empty variety and no
polynomial.
-/

namespace KnotContact

open MvPolynomial

private theorem generator_one (x : {p : Fin 1 × Fin 1 // p.1 ≠ p.2}) : False :=
  x.2 (Subsingleton.elim _ _)

/-- The DGA of the unknot has an augmentation at the points of the torus with
`(λ - 1) (μ + 1) = 0`. -/
theorem mem_augmentationSet_one (p : Fin 2 → ℂ) :
    ![p 0, -p 1, 1, 1] ∈ augmentationSet 1 [] ↔
      p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ (p 0 - 1) * (p 1 + 1) = 0 := by
  constructor
  · rintro ⟨-, lam, μ, U, V, h, ε, -, hd⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp at h0 h1 h2 h3
    have hU : U = 1 := Units.ext h2.symm
    have hV : V = 1 := Units.ext h3.symm
    subst hU hV
    have hc := hd (FreeAlgebra.ι ℂ (.c 0 0))
    simp [differential, differentialGen, triangleMatrix, leftMatrix, longitudeDiagonal,
      ← FreeGroup.one_eq_mk] at hc
    have h1' : p 1 = -(μ : ℂ) := by rw [← h1, neg_neg]
    refine ⟨by rw [h0]; exact lam.ne_zero, by rw [h1']; simp, ?_⟩
    rw [h0, h1']
    linear_combination -hc
  · rintro ⟨h0, h1, h⟩
    refine ⟨isKnotWord_one, Units.mk0 _ h0, Units.mk0 _ (neg_ne_zero.2 h1), 1, 1, by simp,
      FreeAlgebra.lift ℂ fun _ => 0, fun g _ => by simp, fun x => ?_⟩
    rw [differential]
    induction x using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 g =>
      rcases g with a | b | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · exact (generator_one a).elim
      · exact (generator_one b).elim
      all_goals
        obtain rfl := Subsingleton.elim i 0
        obtain rfl := Subsingleton.elim j 0
      · simp [differentialGen, triangleMatrix, leftMatrix, longitudeDiagonal,
          ← FreeGroup.one_eq_mk]
        linear_combination -h
      · simp [differentialGen, triangleMatrix, rightMatrix, longitudeDiagonal,
          ← FreeGroup.one_eq_mk]
        field_simp
        linear_combination h
      · rw [NgDGA.signedDer_ι]
        simp only [differentialGen]
        erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
        simp [triangleMatrix]
      · rw [NgDGA.signedDer_ι]
        simp only [differentialGen]
        erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
        simp [triangleMatrix]
    | mul a b ha hb => simp [NgDGA.signedDer_mul, ha, hb]
    | add a b ha hb => simp [ha, hb]

/-- The variety of the unknot: the points of the torus on the two lines. -/
theorem mem_augmentationVariety_one (p : Fin 2 → ℂ) :
    p ∈ augmentationVariety 1 [] ↔ p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ (p 0 - 1) * (p 1 + 1) = 0 := by
  rw [augmentationVariety_eq]
  exact mem_augmentationSet_one p

/-- The Zariski closure of the variety of the unknot is the union of the lines `λ = 1` and
`μ = -1`. -/
theorem mem_closure_augmentationVariety_one (p : Fin 2 → ℂ) :
    p ∈ zeroLocus ℂ (vanishingIdeal ℂ (augmentationVariety 1 [])) ↔
      (p 0 - 1) * (p 1 + 1) = 0 := by
  rw [augmentationVariety_eq]
  constructor
  · intro hp
    have hf : ((X 0 - 1) * (X 1 + 1) : MvPolynomial (Fin 2) ℂ) ∈
        vanishingIdeal ℂ {p : Fin 2 → ℂ | ![p 0, -p 1, 1, 1] ∈ augmentationSet 1 []} :=
      mem_vanishingIdeal_iff.2 fun x hx => by simpa using ((mem_augmentationSet_one x).1 hx).2.2
    simpa using hp _ hf
  · intro hp f hf
    rw [mem_vanishingIdeal_iff] at hf
    rw [PlaneLocus.eq_cons p]
    rcases mul_eq_zero.1 hp with h | h
    · rw [sub_eq_zero.1 h]
      have := PlaneLocus.aeval_eq_zero_of_forall_ne_zero (p := f) (Polynomial.C 1) Polynomial.X
        (fun t ht => by
          rw [Polynomial.eval_C, Polynomial.eval_X]
          exact hf _ ((mem_augmentationSet_one _).2 ⟨by simp, by simpa using ht, by simp⟩)) (p 1)
      simpa using this
    · rw [eq_neg_of_add_eq_zero_left h]
      have := PlaneLocus.aeval_eq_zero_of_forall_ne_zero (p := f) Polynomial.X (Polynomial.C (-1))
        (fun t ht => by
          rw [Polynomial.eval_C, Polynomial.eval_X]
          exact hf _ ((mem_augmentationSet_one _).2 ⟨by simpa using ht, by simp, by simp⟩)) (p 0)
      simpa using this

/-- The closure is the zero set of `(λ - 1) (μ + 1)`. -/
theorem closure_augmentationVariety_one :
    zeroLocus ℂ (vanishingIdeal ℂ (augmentationVariety 1 [])) =
      zeroLocus ℂ (Ideal.span {((X 0 - 1) * (X 1 + 1) : MvPolynomial (Fin 2) ℂ)}) := by
  ext p
  rw [mem_closure_augmentationVariety_one, zeroLocus_span]
  simp

private theorem squarefree_one :
    Squarefree ((X 0 - 1) * (X 1 + 1) : MvPolynomial (Fin 2) ℂ) := by
  refine PlaneLocus.squarefree_X_sub_one_mul (Irreducible.squarefree ?_) 1 (by norm_num)
  refine PlaneLocus.irreducible_of_coeff_single_eq_one ?_ 1 ?_
  · refine (totalDegree_add _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact max_le le_rfl (Nat.zero_le _)
  · rw [coeff_add, coeff_one, if_neg (PlaneLocus.zero_ne_single 1), add_zero, coeff_X, if_pos rfl]

/-- Both components are curves. -/
theorem purePart_augmentationVariety_one :
    purePart ℂ 1 (augmentationVariety 1 []) = {p | (p 0 - 1) * (p 1 + 1) = 0} := by
  rw [← purePart_zeroLocus_vanishingIdeal, closure_augmentationVariety_one,
    purePart_one_zeroLocus_span_singleton squarefree_one.ne_zero,
    ← closure_augmentationVariety_one]
  ext p
  exact mem_closure_augmentationVariety_one p

/-- The polynomial of the unknot is `(λ - 1) (μ + 1)`. -/
theorem isTwoVariableAugmentationPolynomial_unknot :
    IsTwoVariableAugmentationPolynomial 1 [] ((X 0 - 1) * (X 1 + 1)) := by
  refine isTwoVariableAugmentationPolynomial_iff.2 ⟨isKnotWord_one, .inr
    ⟨?_, fun d => PlaneLocus.isUnit_of_C_dvd_of_isUnit_eval ![2, 0] (by simp), ?_, ?_⟩⟩
  · exact ⟨![1, 0], by rw [purePart_augmentationVariety_one]; simp⟩
  · simpa using squarefree_one
  · rw [purePart_augmentationVariety_one, zeroLocus_span]
    ext p
    simp

private theorem eq_of_isTwoVariable {A : MvPolynomial (Fin 2) ℤ}
    (h : IsTwoVariableAugmentationPolynomial 1 [] A) (p : Fin 2 → ℂ) :
    (p 0 - 1) * (p 1 + 1) = 0 ↔ aeval p A = 0 := by
  obtain ⟨-, ⟨he, -⟩ | ⟨-, -, -, hz⟩⟩ := isTwoVariableAugmentationPolynomial_iff.1 h
  · rw [purePart_augmentationVariety_one] at he
    exact absurd he (Set.Nonempty.ne_empty ⟨![1, 0], by simp⟩)
  · rw [purePart_augmentationVariety_one, zeroLocus_span] at hz
    have := Set.ext_iff.1 hz p
    simp [eval_map] at this
    simpa [aeval_def] using this.symm

/-- Wrong candidates for the unknot: `0`, the factor `λ - 1` alone, and `(λ - 1) (μ - 1)`. -/
theorem not_isTwoVariableAugmentationPolynomial_unknot :
    ¬ IsTwoVariableAugmentationPolynomial 1 [] 0 ∧
      ¬ IsTwoVariableAugmentationPolynomial 1 [] (X 0 - 1) ∧
      ¬ IsTwoVariableAugmentationPolynomial 1 [] ((X 0 - 1) * (X 1 - 1)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (eq_of_isTwoVariable h ![2, 2]).2 (by simp)
    norm_num at this
  · have := (eq_of_isTwoVariable h ![2, -1]).1 (by simp)
    norm_num at this
  · have := (eq_of_isTwoVariable h ![2, 1]).2 (by simp)
    norm_num at this

/-- The coefficients have to be coprime. -/
theorem not_isTwoVariableAugmentationPolynomial_double :
    ¬ IsTwoVariableAugmentationPolynomial 1 [] (2 * ((X 0 - 1) * (X 1 + 1))) := by
  rintro ⟨-, ⟨-, h⟩ | ⟨-, -, h, -⟩⟩
  · simpa using congrArg (eval ![2, 2]) h
  · exact absurd (h 2 (by rw [map_ofNat]; exact dvd_mul_right _ _)) (by decide)

private theorem longitudeDiagonal_trefoil (lam μ : ℂˣ) (i : Fin 2) :
    longitudeDiagonal 2 lam μ 1 1 trefoilWord i =
      if i = 0 then lam * μ ^ 3 else 1 := by
  have he : Multiplicative.toAdd (Braid.BraidGroup.exponentSum 2
      (Braid.BraidGroup.mk 2 (FreeGroup.mk trefoilWord))) = 3 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; decide
  fin_cases i <;> simp [longitudeDiagonal, he]

set_option maxHeartbeats 800000 in
/-- The trefoil of the positive braid `σ₁³` has the point `(1/8, 2)` of `λ μ³ = 1`. -/
theorem mem_augmentationVariety_trefoil :
    (![1/8, 2] : Fin 2 → ℂ) ∈ augmentationVariety 2 trefoilWord := by
  rw [augmentationVariety_eq]
  refine ⟨isKnotWord_trefoilWord, Units.mk0 (1/8) (by norm_num),
    Units.mk0 (-2) (by norm_num), 1, 1, by simp,
    FreeAlgebra.lift ℂ fun g => if g.degree = 0 then 1 else 0, fun g hg => by simp [hg],
    fun x => ?_⟩
  rw [differential]
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 g =>
    rw [NgDGA.signedDer_ι]
    rcases g with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
    all_goals simp only [differentialGen, longitudeDiagonal_trefoil]
    all_goals fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (simp [trefoilWord, Generator.degree, braidAction, letterAction, crossingImage, cord,
          leftMatrix, rightMatrix, letterLeft, letterRight, blockMatrix, letterFst, letterSnd,
          Matrix.mul_apply, Fin.sum_univ_two, triangleMatrix, ofCord]
         done)
      | (erw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_apply]
         simp [Generator.degree, triangleMatrix, Fin.sum_univ_two]
         done)
      | (simp [trefoilWord, Generator.degree, braidAction, letterAction, crossingImage, cord,
          leftMatrix, rightMatrix, letterLeft, letterRight, blockMatrix, letterFst, letterSnd,
          Matrix.mul_apply, Fin.sum_univ_two, triangleMatrix, ofCord]
         norm_num
         done)
  | mul a b ha hb =>
    rw [NgDGA.signedDer_mul, map_add, map_mul, map_mul, ha, hb, mul_zero, zero_mul, add_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- The mirror point `(8, 2)` is not augmentable for the right-handed trefoil. -/
theorem not_mem_augmentationSet_trefoil_mirror :
    ![8, -2, 1, 1] ∉ augmentationSet 2 trefoilWord := by
  rintro ⟨-, lam, μ, U, V, h, ε, -, hd⟩
  have hl := congrFun h 0
  have hm := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp at hl hm h2 h3
  have hU : U = 1 := Units.ext h2.symm
  have hV : V = 1 := Units.ext h3.symm
  subst hU hV
  have hb := hd (FreeAlgebra.ι ℂ (.b ⟨(0, 1), by decide⟩))
  have hc0 := hd (FreeAlgebra.ι ℂ (.c 1 0))
  have hc1 := hd (FreeAlgebra.ι ℂ (.c 1 1))
  simp only [differential, NgDGA.signedDer_ι, differentialGen, longitudeDiagonal_trefoil]
    at hb hc0 hc1
  simp [trefoilWord, braidAction, letterAction, crossingImage, cord, leftMatrix, letterLeft,
    blockMatrix, letterFst, letterSnd, Matrix.mul_apply, Fin.sum_univ_two, triangleMatrix, ofCord,
    ← hl, ← hm] at hb hc0 hc1
  norm_num at hb hc0 hc1
  generalize ε (FreeAlgebra.ι ℂ (Generator.a ⟨(0, 1), _⟩)) = x at hb hc0 hc1
  generalize ε (FreeAlgebra.ι ℂ (Generator.a ⟨(1, 0), _⟩)) = y at hb hc0 hc1
  have hx : x = 64 * y := by linear_combination hb
  subst hx
  have key : y = -1 / 20 := by grind
  subst key
  norm_num at hc0

/-- The whole variety of the right-handed trefoil: the points of the torus on the curves `λ = 1`,
`μ = -1` and `λ μ³ = 1`, as Ng computes. -/
theorem augmentationVariety_trefoil_eq :
    augmentationVariety 2 [(0, true), (0, true), (0, true)] =
      {p | p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ (p 0 - 1) * (p 1 + 1) * (p 0 * p 1 ^ 3 - 1) = 0} :=
  Set.ext mem_augmentationVariety_trefoil_iff

/-- The polynomial of the right-handed trefoil is `(λ - 1) (μ + 1) (λ μ³ - 1)`. -/
theorem isTwoVariableAugmentationPolynomial_rightTrefoil :
    IsTwoVariableAugmentationPolynomial 2 [(0, true), (0, true), (0, true)]
      ((X 0 - 1) * (X 1 + 1) * (X 0 * X 1 ^ 3 - 1)) :=
  isTwoVariableAugmentationPolynomial_trefoil

/-- It is told from the mirror: `(8, 2)`, on `λ = μ³`, is no point of the right-handed trefoil. -/
theorem mirror_not_mem_augmentationVariety_trefoil :
    (![8, 2] : Fin 2 → ℂ) ∉ augmentationVariety 2 [(0, true), (0, true), (0, true)] := by
  rw [mem_augmentationVariety_trefoil_iff]
  norm_num

/-- A repeated factor is excluded. -/
theorem not_isTwoVariableAugmentationPolynomial_square :
    ¬ IsTwoVariableAugmentationPolynomial 1 [] ((X 0 - 1) ^ 2 * (X 1 + 1)) := by
  rintro ⟨-, ⟨-, h⟩ | ⟨-, -, -, hs, -⟩⟩
  · simpa using congrArg (eval ![2, 2]) h
  · have h1 : IsUnit (X 0 - 1 : MvPolynomial (Fin 2) ℂ) := hs _
      ⟨X 1 + 1, by simp only [map_mul, map_pow, map_sub, map_add, map_X, map_one]; ring⟩
    have := h1.map (eval (![1, 0] : Fin 2 → ℂ))
    simp at this

private theorem not_isKnotWord_two_strands : ¬ IsKnotWord 2 [] := fun h => by
  have h01 := h.2 0 1
  rw [← FreeGroup.one_eq_mk, map_one, map_one, Equiv.Perm.sameCycle_one] at h01
  exact absurd h01 (by decide)

/-- Knots only: the word on no strand and the word without letters on two strands, whose closure
has two components, have an empty variety and no polynomial, not even `0`. -/
theorem not_isTwoVariableAugmentationPolynomial_of_not_knot (A : MvPolynomial (Fin 2) ℤ) :
    (augmentationVariety 0 [] = ∅ ∧ ¬ IsTwoVariableAugmentationPolynomial 0 [] A) ∧
      augmentationVariety 2 [] = ∅ ∧ ¬ IsTwoVariableAugmentationPolynomial 2 [] A := by
  have h0 : ¬ IsKnotWord 0 [] := fun h => lt_irrefl 0 h.1
  exact ⟨⟨Set.eq_empty_of_forall_notMem fun p hp => h0 hp.1, fun h => h0 h.1⟩,
    Set.eq_empty_of_forall_notMem fun p hp => not_isKnotWord_two_strands hp.1,
    fun h => not_isKnotWord_two_strands h.1⟩

/-- The polynomial in two variables exists for every word closing to a knot and is unique up to
sign. -/
theorem isTwoVariableAugmentationPolynomial_unique {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) :
    (∃ A, IsTwoVariableAugmentationPolynomial n w A) ∧
      ∀ A B, IsTwoVariableAugmentationPolynomial n w A →
        IsTwoVariableAugmentationPolynomial n w B → B = A ∨ B = -A := by
  refine ⟨exists_isTwoVariableAugmentationPolynomial hw, fun A B hA hB => ?_⟩
  obtain ⟨-, ⟨he, rfl⟩ | ⟨hne, hd, hs, hz⟩⟩ := isTwoVariableAugmentationPolynomial_iff.1 hA <;>
    obtain ⟨-, ⟨he', rfl⟩ | ⟨hne', hd', hs', hz'⟩⟩ := isTwoVariableAugmentationPolynomial_iff.1 hB
  · exact Or.inl rfl
  · exact absurd he hne'.ne_empty
  · exact absurd he' hne.ne_empty
  · exact PlaneLocus.eq_or_eq_neg_of_zeroLocus_eq hd hd' hs hs' (hz.trans hz'.symm)

open Checks.PureParts Checks.PureComponents in
private theorem dim_component {V Z : Set (Fin 2 → ℂ)}
    (hZ : IsClosureComponent (polynomialFunctions ℂ (Fin 2)) V Z) :
    ∃ d : ℕ, d ≤ 2 ∧ AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z = d := by
  have h := isBasicOpen (K := ℂ) (σ := Fin 2)
  have := h.finiteType
  obtain ⟨Q, hQ, rfl⟩ := (isClosureComponent_iff h.exists_eq_apply V Z).1 hZ
  have hp := hQ.1.1
  rw [AlgebraicSet.dim_eq_ringKrullDim_quotient _ h.exists_eq_apply
      (AlgebraicSet.isClosed_zeroLocus _ _),
    AlgebraicSet.vanishingIdeal_zeroLocus_of_isRadical _ h.exists_eq_apply hp.isRadical,
    ← h.ringKrullDim_quotient_comap Q]
  have h2 : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ Q.comap h.polyHom) ≤ (2 : ℕ) :=
    (ringKrullDim_quotient_le _).trans_eq ringKrullDim_fin_two
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1
    (ne_bot_of_le_ne_bot (by simp) (ringKrullDim_nonneg_of_nontrivial
      (R := MvPolynomial (Fin 2) ℂ ⧸ Q.comap h.polyHom)))
  rw [← hd] at h2 ⊢
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1
    (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) (WithBot.coe_le_coe.1 h2))
  exact ⟨k, ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 h2), rfl⟩

open Checks.PureParts Checks.PureComponents in
/-- The polynomial in two variables from the set `T` of the irreducible components of greatest
dimension of the Zariski closure of the augmentation variety: if they are curves it vanishes
exactly on their union, and otherwise it is `0`. -/
theorem isTwoVariableAugmentationPolynomial_iff_greatest_dimension {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w) (A : MvPolynomial (Fin 2) ℤ)
    (T : Set (Set (Fin 2 → ℂ)))
    (hT : ∀ Z, Z ∈ T ↔
      IsClosureComponent (polynomialFunctions ℂ (Fin 2)) (augmentationVariety n w) Z ∧
        ∀ Z', IsClosureComponent (polynomialFunctions ℂ (Fin 2)) (augmentationVariety n w) Z' →
          AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z' ≤
            AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z) :
    IsTwoVariableAugmentationPolynomial n w A ↔
      ((∀ Z ∈ T, AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z = 1) →
        (∀ d : ℤ, C d ∣ A → IsUnit d) ∧ Squarefree (map (Int.castRingHom ℂ) A) ∧
          {p : Fin 2 → ℂ | aeval p A = 0} = ⋃₀ T) ∧
      (¬ (∀ Z ∈ T, AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z = 1) → A = 0) := by
  set V := augmentationVariety n w with hV
  have hz : zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) =
      {p : Fin 2 → ℂ | aeval p A = 0} := by
    ext p
    simp [zeroLocus_span, eval_map, aeval_def]
  have hmem {d : ℕ} {Z : Set (Fin 2 → ℂ)}
      (hZ : IsClosureComponent (polynomialFunctions ℂ (Fin 2)) V Z)
      (hd : AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z = d) : (purePart ℂ d V).Nonempty :=
    hZ.1.1.1.imp fun x hx => mem_purePart_iff.2 ⟨Z, hZ, hd, hx⟩
  have hgreatest {d : ℕ} (hd : ∀ e, d < e → e ≤ 2 → purePart ℂ e V = ∅) {Z : Set (Fin 2 → ℂ)}
      (hZ : IsClosureComponent (polynomialFunctions ℂ (Fin 2)) V Z)
      (hZd : AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z = d) : Z ∈ T :=
    (hT Z).2 ⟨hZ, fun Z' hZ' => by
      obtain ⟨e, he, hZe⟩ := dim_component hZ'
      rw [hZd, hZe]
      refine WithBot.coe_le_coe.2 (ENat.natCast_le_natCast.2 (not_lt.1 fun hlt => ?_))
      exact (hmem hZ' hZe).ne_empty (hd e hlt he)⟩
  have hno {d : ℕ} (hd1 : d ≠ 1) (hd : ∀ e, d < e → e ≤ 2 → purePart ℂ e V = ∅)
      (hne : (purePart ℂ d V).Nonempty) :
      ¬ ∀ Z ∈ T, AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z = 1 := fun h => by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨Z, hZ, hZd, -⟩ := mem_purePart_iff.1 hx
    have := h Z (hgreatest hd hZ hZd)
    rw [hZd] at this
    exact hd1 (by exact_mod_cast this)
  by_cases h2 : (purePart ℂ 2 V).Nonempty
  · have hno := hno (by decide) (fun e h h' => absurd h' h.not_ge) h2
    simp [hno, IsTwoVariableAugmentationPolynomial, ← hV, h2, hw, h2.ne_empty]
  rw [Set.not_nonempty_iff_eq_empty] at h2
  have hle {Z : Set (Fin 2 → ℂ)}
      (hZ : IsClosureComponent (polynomialFunctions ℂ (Fin 2)) V Z) :
      ∃ d : ℕ, d ≤ 1 ∧ AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z = d := by
    obtain ⟨d, hd, hZd⟩ := dim_component hZ
    refine ⟨d, Nat.le_of_lt_succ (hd.lt_of_ne ?_), hZd⟩
    rintro rfl
    exact (hmem hZ hZd).ne_empty h2
  by_cases h1 : (purePart ℂ 1 V).Nonempty
  · obtain ⟨x, hx⟩ := id h1
    obtain ⟨Z₁, hZ₁, hd₁, -⟩ := mem_purePart_iff.1 hx
    have hiff (Z : Set (Fin 2 → ℂ)) : Z ∈ T ↔
        IsClosureComponent (polynomialFunctions ℂ (Fin 2)) V Z ∧
          AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z = (1 : ℕ) := by
      refine ⟨fun hZ => ⟨((hT Z).1 hZ).1, ?_⟩, fun h => hgreatest
        (fun e h h' => by interval_cases e; exact h2) h.1 h.2⟩
      obtain ⟨d, hd, hZd⟩ := hle ((hT Z).1 hZ).1
      have := ((hT Z).1 hZ).2 Z₁ hZ₁
      rw [hd₁, hZd] at this
      rw [hZd, hd.antisymm (by exact_mod_cast this)]
    have hU : purePart ℂ 1 V = ⋃₀ T := by
      ext y
      rw [Checks.PureParts.mem_purePart_iff, Set.mem_sUnion]
      simp only [hiff, and_assoc]
    have hyes : ∀ Z ∈ T, AlgebraicSet.dim (polynomialFunctions ℂ (Fin 2)) Z = 1 :=
      fun Z hZ => by simpa using ((hiff Z).1 hZ).2
    rw [IsTwoVariableAugmentationPolynomial, ← hV, hz, ← hU, eq_true hyes, h2]
    simp [h1, hw, h1.ne_empty]
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    have h0 : (purePart ℂ 0 V).Nonempty := by
      have hp : ![1, -1] ∈ V := ⟨hw, by simpa using line_mem_augmentationPairs hw (1 : ℂˣ)⟩
      have := zeroLocus_vanishingIdeal_eq_union_purePart V
      rw [h1, h2, Set.union_empty, Set.union_empty] at this
      exact ⟨_, this.subset fun f hf => mem_vanishingIdeal_iff.1 hf _ hp⟩
    have hno := hno (by decide) (fun e h h' => by interval_cases e <;> assumption) h0
    simp [hno, IsTwoVariableAugmentationPolynomial, ← hV, h2, hw, h1]

/-- Ng's two lines: for every word closing to a knot the variety contains the lines `λ = 1` and
`μ = -1` of the torus, the first from the reducible representations, so `(λ - 1) (μ + 1)`
divides the polynomial. -/
theorem lines_of_augmentationVariety {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) :
    (∀ p : Fin 2 → ℂ, p 0 ≠ 0 → p 1 ≠ 0 → (p 0 = 1 ∨ p 1 = -1) →
        p ∈ augmentationVariety n w) ∧
      ∀ A, IsTwoVariableAugmentationPolynomial n w A →
        ((X 0 - 1) * (X 1 + 1) : MvPolynomial (Fin 2) ℂ) ∣ map (Int.castRingHom ℂ) A := by
  have hline : ∀ p : Fin 2 → ℂ, p 0 ≠ 0 → p 1 ≠ 0 → (p 0 = 1 ∨ p 1 = -1) →
      p ∈ augmentationVariety n w := by
    intro p h0 h1 h
    rw [augmentationVariety_eq]
    show ![p 0, -p 1, 1, 1] ∈ augmentationSet n w
    rcases h with h | h
    · exact (mem_augmentationSet_iff w _).2 ⟨hw, 1, Units.mk0 _ (neg_ne_zero.2 h1), 1, 1,
        by simp [h], isAugmentablePoint_reducible _ hw⟩
    · simpa [h] using line_mem_augmentationPairs hw (Units.mk0 _ h0)
  refine ⟨hline, ?_⟩
  rintro A ⟨-, ⟨-, rfl⟩ | ⟨-, hne, -, -, hz⟩⟩
  · simp
  obtain ⟨F, hF, hTF⟩ := exists_finite_subset_purePart_one_union hne
  set g := map (Int.castRingHom ℂ) A
  have hgT : ∀ p ∈ augmentationVariety n w, p ∉ F → aeval p g = 0 := fun p hp hpF => by
    rcases hTF hp with h | h
    · rw [← hz] at h
      exact h g (Ideal.mem_span_singleton_self g)
    · exact absurd h hpF
  refine dvd_of_squarefree_of_forall_aeval squarefree_one fun x hx => ?_
  simp at hx
  rcases hx with hx | hx
  · have h0 : aeval ![1, x 1] g = 0 := by
      set P : Polynomial ℂ := aeval ![Polynomial.C 1, Polynomial.X] g
      have hP : ∀ t, P.eval t = aeval ![1, t] g := fun t => by
        rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
        congr 2
        funext i
        fin_cases i <;> simp
      have h0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (by
        refine Set.Infinite.mono ?_ ((hF.image fun p => p 1).insert 0).infinite_compl
        intro b hb
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hb
        show P.eval b = 0
        rw [hP]
        exact hgT _ (hline _ (by simp) (by simpa using hb.1) (Or.inl (by simp)))
          fun h => hb.2 ⟨_, h, by simp⟩)
      rw [← hP, h0, Polynomial.eval_zero]
    rw [PlaneLocus.eq_cons x, sub_eq_zero.1 hx]
    exact h0
  · rw [PlaneLocus.eq_cons x, eq_neg_of_add_eq_zero_left hx]
    refine aeval_eq_zero_of_infinite (Set.Infinite.mono ?_
      ((hF.image fun p => p 0).insert 0).infinite_compl) _
    intro b hb
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hb
    exact hgT _ (hline _ (by simpa using hb.1) (by simp) (Or.inr (by simp)))
      fun h => hb.2 ⟨_, h, by simp⟩

end KnotContact
