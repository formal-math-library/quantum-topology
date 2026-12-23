import Canon.FiniteTypeFoundations.LMOFunctor.Gaussian
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SmallPairings
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ChordPairs
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TwoVertices
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ChordStack

/-!
# The unknots with framing `1` and `-1` are told apart

The framed unknot series of `Φ = 1 + [t₀₁, t₁₂]` and of `Φ = 1` differ, in the terms with two
trivalent vertices, by the bubble times the Gaussian. So their integrals differ in degree one by a
theta graph divided by the framing: no function of the square of the framing.

## Main results

* `LMOExamples.unknotIntegral_one_ne`: the two integrals differ for one of the two series.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open StrandChord Jacobi

/-- The series `ν ♯ Z(○ε)` of a series on three strands, on one interval. -/
abbrev framedSeries (Φ : CompletedChordAlgebra ℚ (Fin 3)) (ε : ℤ) :=
  completedChordsToJacobi ℚ (fun _ : Fin 1 => false)
    (nu Φ * (nu Φ * GradedCompletion.exp ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ 0 0)))

/-- Its inverse symmetrisation, integrated along the component. -/
abbrev unknotIntegral (Φ : CompletedChordAlgebra ℚ (Fin 3)) (ε : ℤ) : JacobiSeries ℚ Empty :=
  gaussianIntegralAlong (Matrix.of fun _ _ : Fin 1 => (ε : ℚ))
    (JacobiSeries.recolour ℚ Sum.inr (openSeries (framedSeries Φ ε)))

/-- The bubble on one colour. -/
abbrev bubbleValue : DiagramSpace ℚ (Fin 1) := DiagramSpace.of ℚ bubble fun _ => (0 : Fin 1)

/-- The strut on one colour. -/
abbrev selfStrut : DiagramSpace ℚ (Fin 1) := DiagramSpace.strut ℚ 0 0

theorem skeleton_free (x : Fin 1) : skeletonKinds (fun _ : Fin 1 => false) x = SiteKind.interval ∨
    skeletonKinds (fun _ : Fin 1 => false) x = SiteKind.asterisk :=
  Or.inl rfl

/-- The difference of the two pairs of chords, under any further chords, is minus half the bubble
times their struts. -/
theorem openTwo_crossMinusSide_mul (z : ChordAlgebra ℚ (Fin 1)) :
    openTwo (Fin 1) (chordsToJacobi ℚ _ (crossMinusSide.1 * z)) =
      (-1 / 2 : ℚ) • (strutPart _ (chordsToJacobi ℚ (fun _ => false) z) * bubbleValue) := by
  have h : chordsToJacobi ℚ (fun _ : Fin 1 => false) crossMinusSide.1 =
      (-1 / 2 : ℚ) • TangleSpace.of ℚ _ bubbleDiagram := by
    have h2 := congrArg (fun x => (2 : ℚ)⁻¹ • x) two_smul_crossMinusSide
    simp only [smul_smul, smul_neg] at h2
    rw [inv_mul_cancel₀ two_ne_zero, one_smul] at h2
    rw [h2, ← neg_smul]
    norm_num
  rw [chordsToJacobi_mul ℚ skeleton_free, h, map_smul, map_smul,
    openTwo_stack _ card_bubbleDiagram, of_bubbleDiagram]

/-- The difference of the two pairs of chords has no term without vertices. -/
theorem strutPart_crossMinusSide_mul (z : ChordAlgebra ℚ (Fin 1)) :
    strutPart _ (chordsToJacobi ℚ (fun _ => false) (crossMinusSide.1 * z)) = 0 := by
  have h := congrArg (strutPart (skeletonKinds fun _ : Fin 1 => false)) two_smul_crossMinusSide
  rw [map_smul, map_neg, strutPart_of, strutValue_of_vertex _ none, neg_zero, smul_eq_zero] at h
  rw [chordsToJacobi_mul ℚ skeleton_free, strutPart_stack, h.resolve_left two_ne_zero, mul_zero]

/-- A power of the chord from the strand to itself is a power of the strut. -/
theorem strutPart_chord_pow (n : ℕ) :
    strutPart _ (chordsToJacobi ℚ (fun _ => false)
      (ChordAlgebra.of ℚ (Fin 1) (StrandChord.Diagram.chord 0 0) ^ n)) = selfStrut ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one (ChordAlgebra.of ℚ (Fin 1)), chordsToJacobi_of, strutPart_of,
      strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty (Fin 0)))]
    have : IsEmpty (chordTangle (1 : StrandChord.Diagram (Fin 1))).V :=
      inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (chordTangle (1 : StrandChord.Diagram (Fin 1))).L :=
      ⟨fun z => by simpa [StrandChord.Raw.points] using z.2⟩
    exact SmallPairings.of_eq_one _ _
  | succ n ih =>
    rw [pow_succ, pow_succ, chordsToJacobi_mul ℚ skeleton_free, strutPart_stack, ih,
      chordsToJacobi_of, strutPart_of, strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty (Fin 0))),
      mul_comm]
    have : IsEmpty (chordTangle (StrandChord.Diagram.chord (0 : Fin 1) 0)).V :=
      inferInstanceAs (IsEmpty (Fin 0))
    have hL : Fintype.card (chordTangle (StrandChord.Diagram.chord (0 : Fin 1) 0)).L = 2 := by
      change Fintype.card {z // z ∈ Raw.points (StrandChord.Diagram.chord (0 : Fin 1) 0).chords} = 2
      rw [Fintype.card_coe]
      decide
    rw [SmallPairings.of_eq_strut _ _ (Fintype.equivFinOfCardEq hL)]
    exact congrArg (selfStrut ^ n * ·) (congrArg₂ (DiagramSpace.strut ℚ) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _))

/-- A homogeneous factor shifts the terms of a product. -/
theorem component_ofHomogeneous_mul {k : ℕ} (a : ChordAlgebra.degreePart ℚ (Fin 1) k)
    (x : CompletedChordAlgebra ℚ (Fin 1)) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) d
        (GradedCompletion.ofHomogeneous _ k a * x) =
      if k ≤ d then a.1 * GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) (d - k) x
      else 0 := by
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  split_ifs with h
  · rw [Finset.sum_eq_single k]
    · rw [GradedCompletion.component_ofHomogeneous_self]
    · intro i _ hi
      rw [GradedCompletion.component_ofHomogeneous, if_neg hi, zero_mul]
    · intro hk
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h)) hk
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [GradedCompletion.component_ofHomogeneous, if_neg, zero_mul]
    have := Finset.mem_range.1 hi
    omega

/-- The strut of one colour as a Gaussian. -/
theorem component_expStruts_fin_one (a : ℚ) (n : ℕ) :
    GradedCompletion.component _ n
        (JacobiSeries.expStruts ℚ (Matrix.of fun _ _ : Fin 1 => a)) =
      ((n.factorial : ℚ)⁻¹ * a ^ n) • selfStrut ^ n := by
  rw [JacobiSeries.expStruts, GradedCompletion.component_exp_ofHomogeneous_one]
  simp only [DiagramSpace.strutsOfMatrix, Fintype.sum_unique, Fin.default_eq_zero, Matrix.of_apply,
    smul_pow, smul_smul, Algebra.algebraMap_self, RingHom.id_apply]

/-- The struts of the framing exponential. -/
theorem strutPart_frameExp (ε : ℤ) (n : ℕ) :
    strutPart _ (chordsToJacobi ℚ (fun _ => false)
        (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) n
          (GradedCompletion.exp ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0)))) =
      GradedCompletion.component _ n
        (JacobiSeries.expStruts ℚ (Matrix.of fun _ _ : Fin 1 => (ε : ℚ) / 2)) := by
  have hd : (StrandChord.Diagram.chord (0 : Fin 1) 0).degree = 1 :=
    StrandChord.Diagram.degree_chord 0 0
  have hh : (ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0 =
      GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℚ (Fin 1)) 1
        ⟨((ε : ℚ) / 2) • ChordAlgebra.of ℚ _ (StrandChord.Diagram.chord 0 0),
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hd, rfl⟩)⟩ := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_smul, CompletedChordAlgebra.halfChord, CompletedChordAlgebra.ofDiagram, map_smul,
      GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous]
    simp only [hd]
    split_ifs
    · rw [smul_smul, div_eq_mul_inv]
      rfl
    · rw [smul_zero, smul_zero]
  rw [hh, GradedCompletion.component_exp_ofHomogeneous_one, component_expStruts_fin_one]
  simp only [map_smul, smul_pow, strutPart_chord_pow, smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- The value `ν` of `1 + [t₀₁, t₁₂]` as a series. -/
theorem nu_probe_mul :
    nu probe * (1 + GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℚ (Fin 1)) 2
      crossMinusSide) = 1 := by
  rw [nu, compositeValue_zigzag_probe]
  refine Ring.inverse_mul_cancel _ (GradedCompletion.isUnit_of_component_zero_eq_one _ ?_)
  rw [map_add, GradedCompletion.component_zero_one, GradedCompletion.component_ofHomogeneous,
    if_neg (by decide), add_zero]

/-- The square of the inverse of `1 + Y`, to first order in `Y`. -/
theorem square_sub_one {A : Type*} [Ring A] [Algebra ℚ A] (N Y F : A) (h : N - 1 = 0 - Y * N) :
    N * (N * F) - F = (-2 : ℚ) • (Y * F) + Y * (Y * (N * (N + (1 + 1)) * F)) := by
  have e1 : N * (N * F) - F = (N - 1) * ((N + 1) * F) := by
    simp only [sub_mul, one_mul, add_mul, mul_add]
    abel
  have e2 : N * (N + 1) = (1 + 1) + (N - 1) * (N + (1 + 1)) := by
    simp only [sub_mul, one_mul, mul_add, mul_one]
    abel
  rw [e1, h, zero_sub, neg_mul, mul_assoc Y N, ← mul_assoc N (N + 1), e2, h, zero_sub]
  simp only [neg_mul, add_mul, mul_assoc, mul_add, mul_neg, one_mul]
  module

/-- **The terms with two vertices of the difference of the framed series.** -/
theorem openTwo_framedSeries_sub (ε : ℤ) (d : ℕ) :
    openTwo (Fin 1) ((framedSeries probe ε).1 d) - openTwo (Fin 1) ((framedSeries 1 ε).1 d) =
      if 2 ≤ d then GradedCompletion.component _ (d - 2)
        (JacobiSeries.expStruts ℚ (Matrix.of fun _ _ : Fin 1 => (ε : ℚ) / 2)) * bubbleValue
      else 0 := by
  set F := GradedCompletion.exp ((ε : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0)
  set Y := GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℚ (Fin 1)) 2 crossMinusSide
  set N := nu probe with hN
  have h1 : nu (1 : CompletedChordAlgebra ℚ (Fin 3)) = 1 := by
    have h := nu_algebraMap (R := ℚ) (c := 1) (c' := 1) (one_mul 1)
    rwa [map_one, map_one] at h
  have hY : (1 + Y) * N = 1 := by
    have hu : IsUnit (1 + Y) := GradedCompletion.isUnit_of_component_zero_eq_one _ (by
      rw [map_add, GradedCompletion.component_zero_one, GradedCompletion.component_ofHomogeneous,
        if_neg (by decide), add_zero])
    rw [hN, nu, compositeValue_zigzag_probe]
    exact Ring.mul_inverse_cancel _ hu
  have hN1 : N - 1 = 0 - Y * N := by
    rw [add_mul, one_mul] at hY
    rw [sub_eq_sub_iff_add_eq_add, zero_add, hY]
  have hex := square_sub_one N Y F hN1
  rw [← map_sub, completedChordsToJacobi_apply, completedChordsToJacobi_apply, h1, one_mul, one_mul,
    ← map_sub, ← map_sub, hex, map_add, map_smul, component_ofHomogeneous_mul,
    component_ofHomogeneous_mul]
  split_ifs with hd
  · rw [map_add, map_smul, map_add, map_smul, openTwo_crossMinusSide_mul,
      openTwo_crossMinusSide_mul, strutPart_frameExp, smul_smul, component_ofHomogeneous_mul]
    split_ifs
    · rw [strutPart_crossMinusSide_mul, zero_mul, smul_zero, add_zero]
      norm_num
    · rw [map_zero, map_zero, zero_mul, smul_zero, add_zero]
      norm_num
  · simp only [smul_zero, add_zero, map_zero]

/-- A disjoint strut does not change the number of vertices. -/
theorem keepTwo_strut_mul (x : DiagramSpace ℚ (Fin 1)) :
    keepTwo (Fin 1) (selfStrut * x) = selfStrut * keepTwo (Fin 1) x := by
  refine LinearMap.congr_fun (f := (keepTwo (Fin 1)).comp (LinearMap.mulLeft ℚ selfStrut))
    (g := (LinearMap.mulLeft ℚ selfStrut).comp (keepTwo (Fin 1)))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, keepTwo_of]
  rw [selfStrut, DiagramSpace.strut_eq_of_strutGraph, DiagramSpace.of_mul_of, keepTwo_of]
  rw [Fintype.card_sum, Fintype.card_eq_zero (α := Empty), Nat.zero_add, mul_ite, mul_zero,
    DiagramSpace.of_mul_of]

/-- A power of the strut times a diagram. -/
theorem keepTwo_strut_pow_mul (n : ℕ) (x : DiagramSpace ℚ (Fin 1)) :
    keepTwo (Fin 1) (selfStrut ^ n * x) = selfStrut ^ n * keepTwo (Fin 1) x := by
  induction n with
  | zero => rw [pow_zero, one_mul, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, keepTwo_strut_mul, ih, mul_assoc]

/-- A power of the strut is one graph without vertices. -/
theorem strut_pow_eq_of (n : ℕ) : ∃ (W M : Type) (_ : Fintype W) (_ : Fintype M)
    (H : Jacobi.Diagram W M), IsEmpty W ∧ Fintype.card M = 2 * n ∧
      selfStrut ^ n = DiagramSpace.of ℚ H fun _ => (0 : Fin 1) := by
  induction n with
  | zero =>
    exact ⟨Fin 0, Fin 0, inferInstance, inferInstance, Jacobi.Diagram.nil _ _, inferInstance, rfl,
      (pow_zero _).trans ((DiagramSpace.one_def).trans
        (congrArg _ (funext fun l => Fin.elim0 l)))⟩
  | succ n ih =>
    obtain ⟨W, M, _, _, H, hW, hM, e⟩ := ih
    refine ⟨Empty ⊕ W, Fin 2 ⊕ M, inferInstance, inferInstance, DiagramSpace.strutGraph.sum H,
      inferInstance, by rw [Fintype.card_sum, hM, Fintype.card_fin]; omega, ?_⟩
    rw [pow_succ', e, selfStrut, DiagramSpace.strut_eq_of_strutGraph, DiagramSpace.of_mul_of]
    exact congrArg _ (funext fun l => Subsingleton.elim _ _)

/-- **In degree one of a pairing with struts only the terms with two vertices count.** -/
theorem degreeProj_pairing_keepTwo (y : DiagramSpace ℚ (Fin 1)) (j : ℕ) :
    DiagramSpace.degreeProj 1 (DiagramSpace.pairing ℚ Empty Empty (Fin 1)
        (DiagramSpace.recolour ℚ Sum.inr y) (DiagramSpace.recolour ℚ Sum.inr (selfStrut ^ j))) =
      DiagramSpace.degreeProj 1 (DiagramSpace.pairing ℚ Empty Empty (Fin 1)
        (DiagramSpace.recolour ℚ Sum.inr (keepTwo (Fin 1) y))
        (DiagramSpace.recolour ℚ Sum.inr (selfStrut ^ j))) := by
  classical
  obtain ⟨W, M, _, _, H, hW, -, e⟩ := strut_pow_eq_of j
  rw [e, DiagramSpace.recolour_of]
  let T := ((DiagramSpace.degreeProj (k := ℚ) 1).comp
    ((DiagramSpace.pairing ℚ Empty Empty (Fin 1)).flip
      (DiagramSpace.of ℚ H (Sum.inr ∘ fun _ => (0 : Fin 1))))).comp
      (DiagramSpace.recolour ℚ (Sum.inr (α := Empty) (β := Fin 1))).toLinearMap
  refine LinearMap.congr_fun (f := T) (g := T.comp (keepTwo (Fin 1)))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) y
  rw [show (T.comp (keepTwo (Fin 1))) (DiagramSpace.of ℚ G col) =
    T (keepTwo _ (DiagramSpace.of ℚ G col)) from rfl, keepTwo_of]
  split_ifs with h
  · rfl
  · rw [map_zero]
    simp only [T, LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
      DiagramSpace.recolour_of]
    rw [DiagramSpace.pairing_of_of, map_sum]
    refine Finset.sum_eq_zero fun φ _ => ?_
    rw [map_smul, DiagramSpace.degreeProj_of, if_neg, smul_zero]
    have : IsEmpty {z : L ⊕ M // φ.matching z = z} := ⟨fun z => by
      rcases φ.colour z with e | e <;> exact e.elim⟩
    simp only [Fintype.card_sum, Fintype.card_eq_zero (α := W),
      Fintype.card_eq_zero (α := {z : L ⊕ M // φ.matching z = z}), add_zero]
    omega

/-- The bubble meets one strut. -/
theorem crossEval_pairing_bubbleValue (j : ℕ) :
    DiagramSpace.crossEval ℚ (fun _ => 0) (DiagramSpace.recolour ℚ (Sum.elim id Empty.elim)
      (DiagramSpace.degreeProj 1 (DiagramSpace.pairing ℚ Empty Empty (Fin 1)
        (DiagramSpace.recolour ℚ Sum.inr bubbleValue)
        (DiagramSpace.recolour ℚ Sum.inr (selfStrut ^ j))))) = if j = 1 then -12 else 0 := by
  classical
  split_ifs with hj
  · subst hj
    have hp : ∀ z : DiagramSpace ℚ (Empty ⊕ Empty), z =
        DiagramSpace.pairing ℚ Empty Empty (Fin 1)
          (DiagramSpace.of ℚ bubble fun _ : Fin 2 => Sum.inr (0 : Fin 1))
          (DiagramSpace.strut ℚ (Sum.inr 0) (Sum.inr 0)) →
        DiagramSpace.degreeProj 1 z = z := by
      rintro z rfl
      rw [DiagramSpace.strut_eq_of_strutGraph, DiagramSpace.pairing_of_of, map_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      have : IsEmpty {z : Fin 2 ⊕ Fin 2 // φ.matching z = z} := ⟨fun z => by
        rcases φ.colour z with e | e <;> exact e.elim⟩
      rw [map_smul, DiagramSpace.degreeProj_of, if_pos (by simp)]
    rw [pow_one, DiagramSpace.recolour_of, selfStrut, DiagramSpace.strut_eq_of_strutGraph,
      DiagramSpace.recolour_of,
      show (Sum.inr ∘ ![(0 : Fin 1), 0] : Fin 2 → Empty ⊕ Fin 1) = ![Sum.inr 0, Sum.inr 0] from
        funext fun i => by fin_cases i <;> rfl,
      ← DiagramSpace.strut_eq_of_strutGraph]
    rw [show (Sum.inr ∘ fun _ : Fin 2 => (0 : Fin 1)) =
      (fun _ : Fin 2 => (Sum.inr 0 : Empty ⊕ Fin 1)) from rfl, hp _ rfl,
      DiagramSpace.crossEval_recolour, crossEval_pairing_bubble]
  · obtain ⟨W, M, _, _, H, hW, hM, e⟩ := strut_pow_eq_of j
    rw [e, DiagramSpace.recolour_of, DiagramSpace.recolour_of,
      DiagramSpace.pairing_of_of_eq_zero bubble H ?_, map_zero, map_zero, map_zero]
    refine ⟨fun φ => hj ?_⟩
    have h1 := Fintype.card_congr φ.1
    have h2 : ∀ {L : Type} [Fintype L] (c : L → Empty ⊕ Fin 1),
        Fintype.card (DiagramSpace.GlueLeg c) = Fintype.card L := fun c =>
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun l => by
        rcases c l with x | x
        · exact x.elim
        · rfl)
    rw [h2, h2, hM, Fintype.card_fin] at h1
    omega

/-- **The degree one terms for the two series differ by the theta graph over the framing.** -/
theorem crossEval_unknotIntegral_sub (ε : ℤ) (hε : ε * ε = 1) :
    DiagramSpace.crossEval ℚ (fun _ => 0)
        (GradedCompletion.component _ 1 (unknotIntegral probe ε)) -
      DiagramSpace.crossEval ℚ (fun _ => 0)
        (GradedCompletion.component _ 1 (unknotIntegral 1 ε)) = 6 * ε := by
  set L : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => (ε : ℚ)
  have hL : L⁻¹ = L := Matrix.inv_eq_right_inv (by
    ext i j
    fin_cases i
    fin_cases j
    simp only [L, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq]
    exact_mod_cast hε)
  set Em := JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L)
  set Ep := JacobiSeries.expStruts ℚ (Matrix.of fun _ _ : Fin 1 => (ε : ℚ) / 2)
  set Δ := openSeries (framedSeries probe ε) - openSeries (framedSeries 1 ε)
  have hkeep : ∀ i, keepTwo (Fin 1) (GradedCompletion.component _ i (Em * Δ)) =
      if i = 2 then bubbleValue else 0 := by
    intro i
    have hΔ : ∀ d, keepTwo (Fin 1) (GradedCompletion.component _ d Δ) =
        if 2 ≤ d then GradedCompletion.component _ (d - 2) Ep * bubbleValue else 0 := fun d => by
      rw [map_sub, map_sub, ← openTwo_framedSeries_sub ε d, openSeries, openSeries,
        component_ofOpenSeries, component_ofOpenSeries]
      rfl
    have hB : bubbleValue ∈ DiagramSpace.degreePart ℚ (Fin 1) 2 :=
      DiagramSpace.of_mem_degreePart _ _ (by simp)
    have hone : Em * Ep = 1 := by
      rw [show Ep = JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L) from
        congrArg (JacobiSeries.expStruts ℚ)
          (show (Matrix.of fun _ _ : Fin 1 => (ε : ℚ) / 2) = (1 / 2 : ℚ) • L by
            ext a b; simp [L]; ring)]
      exact SmallPairings.expStruts_mul_expStruts_neg _ _ (by rw [← add_smul]; norm_num)
    rw [GradedCompletion.component_mul, map_sum]
    rw [show (if i = 2 then bubbleValue else 0) = GradedCompletion.component _ i
        (Em * (Ep * GradedCompletion.ofHomogeneous _ 2 ⟨_, hB⟩)) by
      rw [← mul_assoc, hone, one_mul, GradedCompletion.component_ofHomogeneous]]
    rw [GradedCompletion.component_mul _ Em]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show GradedCompletion.component _ p.1 Em =
        ((p.1.factorial : ℚ)⁻¹ * ((-1 / 2 : ℚ) * ε) ^ p.1) • selfStrut ^ p.1 from
      (congrArg (fun A => GradedCompletion.component _ p.1 (JacobiSeries.expStruts ℚ A))
        (show (-1 / 2 : ℚ) • L = Matrix.of fun _ _ : Fin 1 => (-1 / 2 : ℚ) * ε by ext a b; simp [L])).trans (component_expStruts_fin_one _ _)]
    rw [smul_mul_assoc, map_smul, keepTwo_strut_pow_mul, hΔ, smul_mul_assoc]
    refine congrArg (fun z => _ • (selfStrut ^ p.1 * z)) ?_
    rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    split_ifs with hd
    · rw [Finset.sum_eq_single (p.2 - 2), show p.2 - (p.2 - 2) = 2 by omega,
        GradedCompletion.component_ofHomogeneous_self]
      · intro q hq hne
        have := Finset.mem_range.1 hq
        rw [GradedCompletion.component_ofHomogeneous, if_neg (by omega), mul_zero]
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
    · exact (Finset.sum_eq_zero fun q hq => by
        rw [GradedCompletion.component_ofHomogeneous, if_neg (by omega), mul_zero]).symm
  rw [← map_sub, ← map_sub]
  have hlin : unknotIntegral probe ε - unknotIntegral 1 ε =
      JacobiSeries.recolour ℚ (Sum.elim id Empty.elim) (JacobiSeries.pairing ℚ Empty Empty (Fin 1)
        (JacobiSeries.recolour ℚ Sum.inr (Em * Δ))
        (JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((-1 / 2 : ℚ) • L⁻¹)))) := by
    have hrem : JacobiSeries.recolour ℚ Sum.inr (Em * Δ) =
        gaussianRemainder L (JacobiSeries.recolour ℚ (Sum.inr (α := Empty))
            (openSeries (framedSeries probe ε))) -
          gaussianRemainder L (JacobiSeries.recolour ℚ (Sum.inr (α := Empty))
            (openSeries (framedSeries 1 ε))) := by
      rw [gaussianRemainder, gaussianRemainder, map_mul, map_sub, mul_sub]
    rw [hrem, map_sub, LinearMap.sub_apply, map_sub]
    rfl
  rw [hlin, JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.component_pairing,
    map_sum, map_sum, map_sum, hL]
  have hstep : ∀ i j, DiagramSpace.crossEval ℚ (fun _ => 0)
      (DiagramSpace.recolour ℚ (Sum.elim id Empty.elim) (DiagramSpace.degreeProj 1
        (DiagramSpace.pairing ℚ Empty Empty (Fin 1)
          (GradedCompletion.component _ i (JacobiSeries.recolour ℚ Sum.inr (Em * Δ)))
          (GradedCompletion.component _ j (JacobiSeries.recolour ℚ Sum.inr Em))))) =
      if i = 2 ∧ j = 1 then 6 * (ε : ℚ) else 0 := by
    intro i j
    rw [JacobiSeries.recolour, GradedCompletion.component_map, GradedCompletion.component_map,
      show GradedCompletion.component _ j Em =
        ((j.factorial : ℚ)⁻¹ * ((-1 / 2 : ℚ) * ε) ^ j) • selfStrut ^ j from
      (congrArg (fun A => GradedCompletion.component _ j (JacobiSeries.expStruts ℚ A))
        (show (-1 / 2 : ℚ) • L = Matrix.of fun _ _ : Fin 1 => (-1 / 2 : ℚ) * ε by ext a b; simp [L])).trans (component_expStruts_fin_one _ _)]
    simp only [map_smul]
    rw [degreeProj_pairing_keepTwo, hkeep]
    by_cases hi : i = 2
    · rw [if_pos hi, crossEval_pairing_bubbleValue]
      by_cases hj : j = 1
      · subst hj
        simp [hi]
        ring
      · simp [hj]
    · simp [hi]
  simp only [map_sum]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j).trans ?_
  rw [Finset.sum_eq_single 2]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- **The integrals of the unknots with framings `±1` differ**, for `1` or for `1 + [t₀₁, t₁₂]`,
already in degree one. -/
theorem unknotIntegral_one_ne :
    ∃ Φ : CompletedChordAlgebra ℚ (Fin 3),
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1 ∧
        unknotIntegral Φ 1 ≠ unknotIntegral Φ (-1) := by
  by_contra! h
  have hp := h probe component_zero_probe
  have h1 := h 1 GradedCompletion.component_zero_one
  have e := crossEval_unknotIntegral_sub 1 rfl
  rw [hp, h1, crossEval_unknotIntegral_sub (-1) rfl] at e
  norm_num at e

end FiniteTypeFoundations.LMOExamples

end
