/-
Tests for the complexes of elementary braids, braid words and full twists.
-/
import Canon.Khovanov.JonesWenzlProjector.TwistComplex
import Canon.Khovanov.ColouredHomology.CrossingComplex
import Canon.Khovanov.JonesWenzlProjector.Decategorification
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.LetterMoves
import Canon.Lemmas.BarNatan.JonesWenzl.LocalMoves
import Canon.Lemmas.BarNatan.JonesWenzl.StackDiagrams
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexUnits
import Canon.Lemmas.BarNatan.JonesWenzl.SignedCrossing

/-!
# Tests for twist complexes

The complex of one crossing is the turnback shifted by `-1` in degree `-1`, a nonzero saddle, and
the unshifted identity in degree `0`; the twist on one strand is trivial and the twist on two
strands has two crossings.
-/

namespace BarNatan

open CategoryTheory

namespace TwistComplexSanity

/-- The shifted smoothing of the `b`-resolution of a crossing of two strands. -/
noncomputable abbrev resolved (b : Bool) : ShiftedDotted ℤ (2 + 2) :=
  ((crossingArcs (n := 2) 0 (by decide)).shiftedDotOp
    (isDrawable_crossingArcs (n := 2) 0 (by decide))).obj (holeSmoothing ℤ b)

/-- The `0`-resolution is the turnback with shift `-1` and the `1`-resolution the identity without
shift. -/
theorem resolved_spec :
    ((resolved false).smoothing.toDiagram = TemperleyLiebB.Diagram.cupCap 0 (by decide) ∧
      (resolved false).smoothing.loopCount = 0 ∧ (resolved false).shift = -1) ∧
    ((resolved true).smoothing.toDiagram = TemperleyLiebB.Diagram.id 2 ∧
      (resolved true).smoothing.loopCount = 0 ∧ (resolved true).shift = 0) :=
  ⟨⟨show ((crossingArcs (n := 2) 0 (by decide)).smoothing fun _ =>
        crossingSmoothing true false).toDiagram (m := 2) (n := 2) = _ by decide +kernel,
      show ((crossingArcs (n := 2) 0 (by decide)).smoothing fun _ =>
        crossingSmoothing true false).loopCount = 0 by decide +kernel,
      Fin.sum_univ_one fun _ => (-1 : ℤ)⟩,
    show ((crossingArcs (n := 2) 0 (by decide)).smoothing fun _ =>
        crossingSmoothing true true).toDiagram (m := 2) (n := 2) = _ by decide +kernel,
      show ((crossingArcs (n := 2) 0 (by decide)).smoothing fun _ =>
        crossingSmoothing true true).loopCount = 0 by decide +kernel,
      Fin.sum_univ_one fun _ => (0 : ℤ)⟩

/-- The crossing in the second place of three strands turns back there. -/
theorem crossingArcs_second :
    ((crossingArcs (n := 3) 1 (by decide)).smoothing fun _ =>
        crossingSmoothing true false).toDiagram (m := 3) (n := 3) =
      TemperleyLiebB.Diagram.cupCap 1 (by decide) ∧
    ((crossingArcs (n := 3) 1 (by decide)).smoothing fun _ =>
        crossingSmoothing true true).toDiagram (m := 3) (n := 3) = TemperleyLiebB.Diagram.id 3 := by
  constructor <;> decide +kernel

/-- A formal sum that is one object has that object as its only summand. -/
theorem summand_of_eq_embedding {k : ℕ} {M : Mat_ (ShiftedDotted ℤ k)} {Z : ShiftedDotted ℤ k}
    (h : M = (Mat_.embedding (ShiftedDotted ℤ k)).obj Z) :
    ∃ i : M.ι, M.X i = Z ∧ ∀ j, j = i := by
  subst h
  exact ⟨PUnit.unit, rfl, fun _ => rfl⟩

/-- The complex of a crossing of two strands has two summands: `e{-1}` in degree `-1` and `1` in
degree `0`. -/
theorem crossingComplex_summands :
    (∃ i : ((crossingComplex ℤ (n := 2) 0 (by decide)).X (-1)).ι,
      ((crossingComplex ℤ (n := 2) 0 (by decide)).X (-1)).X i = resolved false ∧ ∀ j, j = i) ∧
    (∃ i : ((crossingComplex ℤ (n := 2) 0 (by decide)).X 0).ι,
      ((crossingComplex ℤ (n := 2) 0 (by decide)).X 0).X i = resolved true ∧ ∀ j, j = i) ∧
    ∀ p : ℤ, p ≠ -1 → p ≠ 0 →
      IsEmpty ((crossingComplex ℤ (n := 2) 0 (by decide)).X p).ι := by
  refine ⟨summand_of_eq_embedding ?_, summand_of_eq_embedding ?_, fun p h1 h2 =>
    isEmpty_of_isZero (HomologicalComplex.isZero_double_X _ _ p h1 h2)⟩
  · exact (if_pos rfl : (crossingComplex ℤ (n := 2) 0 (by decide)).X (-1) = _)
  · exact ((if_neg (by decide)).trans (if_pos rfl) :
      (crossingComplex ℤ (n := 2) 0 (by decide)).X 0 = _)

/-- The only identity summand of a crossing is in degree `0` without shift, and the turnback is
shifted by its degree. -/
theorem crossingComplex_shift (x : Σ p, ((crossingComplex ℤ (n := 2) 0 (by decide)).X p).ι) :
    (((crossingComplex ℤ (n := 2) 0 (by decide)).X x.1).X x.2).shift = x.1 := by
  obtain ⟨p, i⟩ := x
  obtain ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩, he⟩ := crossingComplex_summands
  by_cases h1 : p = -1
  · subst h1
    rw [hua i]
    exact (congrArg ShiftedDotted.shift ha).trans resolved_spec.1.2.2
  · by_cases h2 : p = 0
    · subst h2
      rw [hub i]
      exact (congrArg ShiftedDotted.shift hb).trans resolved_spec.2.2.2
    · exact ((he p h1 h2).false i).elim

/-- The saddle put into the disk of an elementary braid is that of the bracket of a crossing. -/
theorem holeSaddle_eq_bracketSaddle (R : Type) [CommRing R] :
    (holeSaddle R 0).hom = (bracketSaddle R true).hom :=
  rfl

/-- The smoothings put into the disk of an elementary braid are the terms of the bracket of a
crossing with both shifts lowered by `1`. -/
theorem holeSmoothing_eq (R : Type) [CommRing R] (b : Bool) :
    holeSmoothing R b 0 =
      ShiftedDotted.of R (crossingSmoothing true b) ((if b then (1 : ℤ) else 0) - 1) := by
  cases b <;> rfl

/-- The saddle of the hole is a saddle. -/
theorem isSaddle_holeSaddle :
    ShiftedDotted.IsSaddle (R := ℤ) (O := crossingSmoothing true false)
      (O' := crossingSmoothing true true) (m := -1) (m' := 0) (holeSaddle ℤ 0) :=
  haveI : IsEmpty (crossingSmoothing true false).Loop := inferInstanceAs (IsEmpty (Fin 0))
  haveI : IsEmpty (crossingSmoothing true true).Loop := inferInstanceAs (IsEmpty (Fin 0))
  ⟨crossingCob true false true, rfl, rfl, degree_crossingCob true false true,
    Cobordism.meetsBoundary_of_isEmpty _⟩

/-- The differential of a crossing is not zero: under a cap it splits a circle off. -/
theorem crossingSaddle_ne_zero :
    crossingSaddle (n := 2) ℤ 0 (by decide) ≠ 0 := by
  intro h
  let f : resolved false ⟶ resolved true :=
    ((crossingArcs (n := 2) 0 (by decide)).shiftedDotOp
      (isDrawable_crossingArcs (n := 2) 0 (by decide))).map (holeSaddle ℤ)
  have hf0 : f = 0 := (Mat_.embedding (ShiftedDotted ℤ (2 + 2))).map_injective
    (h.trans (Functor.map_zero _ _ _).symm)
  let P : Bool → ∀ _ : Fin 1, Smoothing 4 := fun b _ => crossingSmoothing true b
  let B := (crossingArcs (n := 2) 0 (by decide)).smoothing (P false)
  let B' := (crossingArcs (n := 2) 0 (by decide)).smoothing (P true)
  have hB : IsEmpty B.Loop :=
    Fintype.card_eq_zero_iff.1 (show B.loopCount = 0 from resolved_spec.1.2.1)
  have hB' : IsEmpty B'.Loop :=
    Fintype.card_eq_zero_iff.1 (show B'.loopCount = 0 from resolved_spec.2.2.1)
  have hs : ShiftedDotted.IsSaddle (O := B) (O' := B') (m := ∑ _i : Fin 1, (-1 : ℤ))
      (m' := ∑ _i : Fin 1, (0 : ℤ)) f :=
    ShiftedDotted.IsSaddle.map (crossingArcs (n := 2) 0 (by decide))
      (isDrawable_crossingArcs (n := 2) 0 (by decide)) 0 (P := P false) (P' := P true)
      (a := fun _ => -1) (a' := fun _ => 0) (holeSaddle ℤ) isSaddle_holeSaddle
      (fun i hi => absurd (Subsingleton.elim i 0) hi) (Or.inl hB)
  let cap : Smoothing (2 + 0) :=
    Smoothing.ofDiagram (TemperleyLiebB.Diagram.capAt 0 (le_refl 0))
  let Q : Bool → ∀ i : Fin 2, Smoothing (stackSizes 2 2 0 i) := fun b i => match i with
    | ⟨0, _⟩ => cap
    | ⟨1, _⟩ => if b then B' else B
  let a : Bool → Fin 2 → ℤ := fun b i => match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => ∑ _i : Fin 1, (if b then (0 : ℤ) else -1)
  let g : ∀ i : Fin 2, ShiftedDotted.of ℤ (Q false i) (a false i) ⟶
      ShiftedDotted.of ℤ (Q true i) (a true i) := fun i => match i with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => f
  have hm := ShiftedDotted.IsSaddle.map (stackArcs 2 2 0) (isDrawable_stackArcs 2 2 0) 1
    (P := Q false) (P' := Q true) (a := a false) (a' := a true) g
    hs (fun i hi => by
      match i with
      | ⟨0, _⟩ =>
        refine ⟨inferInstanceAs (IsEmpty (Fin 0)), Smoothing.Iso.refl cap, ?_⟩
        exact (Cob3Dotl.homMk_id ℤ cap).symm.trans (congrArg (Cob3Dotl.homMk ℤ)
          (congrArg DottedCobordism.ofCobordism
            (Cobordism.transport_refl (Cobordism.id cap)).symm))
      | ⟨1, _⟩ => exact absurd rfl hi)
    (Or.inr (Fintype.card_eq_zero_iff.1 (show ((stackArcs 2 2 0).smoothing (Q true)).loopCount = 0
      by decide +kernel)))
  have hO : IsEmpty ((stackArcs 2 2 0).smoothing (Q true)).Loop :=
    Fintype.card_eq_zero_iff.1 (show ((stackArcs 2 2 0).smoothing (Q true)).loopCount = 0
      by decide +kernel)
  obtain ⟨T, hT⟩ := ShiftedDotted.exists_twoSummands_merge (R := ℤ)
    (O := (stackArcs 2 2 0).smoothing (Q true)) (B := (stackArcs 2 2 0).smoothing (Q false))
    (m := -2) (m' := ∑ i, a false i) (m'' := ∑ i, a true i)
    (fun q => by revert q; decide +kernel)
    (Fintype.equivOfCardEq ((Fintype.card_fin 1).trans
      (show ((stackArcs 2 2 0).smoothing (Q false)).loopCount = 1 by decide +kernel).symm))
    (by simp [a, Fin.sum_univ_two]) (by simp [a, Fin.sum_univ_two]) _ hm
  have hg : ((stackArcs 2 2 0).shiftedDotOp (isDrawable_stackArcs 2 2 0)).map
      (X := fun i => ShiftedDotted.of ℤ (Q false i) (a false i))
      (Y := fun i => ShiftedDotted.of ℤ (Q true i) (a true i)) g = 0 :=
    (isSlotAdditive_stackOp (R := ℤ) (a := 2) (b := 2) (c := 0)).map_eq_zero g 1 hf0
  have h1 := T.inr_snd
  rw [hT] at h1
  exact id_shiftedDotted_ne_zero _
    (h1.symm.trans ((congrArg (T.inr ≫ ·) hg).trans Limits.comp_zero))

/-- The complex of a crossing does not split: its differential is not zero. -/
theorem crossingComplex_d_ne_zero :
    (crossingComplex ℤ (n := 2) 0 (by decide)).d (-1) 0 ≠ 0 := by
  intro h
  rw [crossingComplex, HomologicalComplex.double_d _ _ (by decide)] at h
  refine crossingSaddle_ne_zero ?_
  simpa using (congrArg (fun u =>
    (HomologicalComplex.doubleXIso₀ _ _).inv ≫ u ≫
      (HomologicalComplex.doubleXIso₁ _ _ (show (-1 : ℤ) ≠ 0 by decide)).hom) h)

/-- The complex of a crossing has finitely many summands, so finite type. -/
theorem isFiniteType_crossingComplex :
    IsFiniteType (crossingComplex ℤ (n := 2) 0 (by decide)) := by
  obtain ⟨⟨a, -, hua⟩, ⟨b, -, hub⟩, he⟩ := crossingComplex_summands
  have : Finite (Σ p, ((crossingComplex ℤ (n := 2) 0 (by decide)).X p).ι) := by
    refine Set.finite_univ_iff.1 (((Set.finite_singleton _).insert _).subset
      (s := {⟨-1, a⟩, ⟨0, b⟩}) ?_)
    rintro ⟨p, i⟩ -
    by_cases h1 : p = -1
    · subst h1
      exact Or.inl (congrArg (Sigma.mk _) (hua i))
    · by_cases h2 : p = 0
      · subst h2
        exact Or.inr (congrArg (Sigma.mk _) (hub i))
      · exact ((he p h1 h2).false i).elim
  exact ⟨boundedAbove_crossingComplex _ _ _, fun _ => Set.toFinite _⟩

/-- The class of a crossing of two strands is `1 - q⁻¹ e`, the Kauffman bracket's expansion of
the crossing. -/
theorem eulerClass_crossingComplex :
    eulerClass (crossingComplex ℤ (n := 2) 0 (by decide)) isFiniteType_crossingComplex =
      TemperleyLiebB.TL.basis (LaurentSeries ℚ) loopSeries 2 (TemperleyLiebB.Diagram.id 2) -
        HahnSeries.single (-1 : ℤ) (1 : ℚ) •
          TemperleyLiebB.TL.basis (LaurentSeries ℚ) loopSeries 2
            (TemperleyLiebB.Diagram.cupCap 0 (by decide)) := by
  classical
  obtain ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩, he⟩ := crossingComplex_summands
  let C := crossingComplex ℤ (n := 2) 0 (by decide)
  let x : Σ p, (C.X p).ι := ⟨-1, a⟩
  let y : Σ p, (C.X p).ι := ⟨0, b⟩
  have hxy : x ≠ y := fun h => absurd (congrArg Sigma.fst h) (by decide : (-1 : ℤ) ≠ 0)
  have hall : ∀ z : Σ p, (C.X p).ι, z = x ∨ z = y := by
    rintro ⟨p, i⟩
    by_cases h1 : p = -1
    · subst h1
      exact Or.inl (congrArg (Sigma.mk _) (hua i))
    · by_cases h2 : p = 0
      · subst h2
        exact Or.inr (congrArg (Sigma.mk _) (hub i))
      · exact ((he p h1 h2).false i).elim
  have hx : (C.X x.1).X x.2 = resolved false := ha
  have hy : (C.X y.1).X y.2 = resolved true := hb
  have hsx : (resolved false).series = HahnSeries.single (-1 : ℤ) (1 : ℚ) := by
    rw [ShiftedDotted.series, resolved_spec.1.2.1, resolved_spec.1.2.2, pow_zero, mul_one]
  have hsy : (resolved true).series = 1 := by
    rw [ShiftedDotted.series, resolved_spec.2.2.1, resolved_spec.2.2.2, pow_zero, mul_one]
    exact HahnSeries.single_zero_one
  have key : ∀ E m, eulerCoeff C E m =
      (if TemperleyLiebB.Diagram.cupCap 0 (by decide) = E
        then -(HahnSeries.single (-1 : ℤ) (1 : ℚ)).coeff m else 0) +
      (if TemperleyLiebB.Diagram.id 2 = E then (1 : LaurentSeries ℚ).coeff m else 0) := by
    intro E m
    rw [eulerCoeff, finsum_eq_sum_of_support_subset _ (s := {x, y})
      (fun z _ => by rcases hall z with rfl | rfl <;> simp), Finset.sum_pair hxy, hx, hy,
      resolved_spec.1.1, resolved_spec.2.1, hsx, hsy]
    congr 1
    · split_ifs with h
      · simp [x]
      · rfl
    · split_ifs with h
      · simp [y]
      · rfl
  have hne : TemperleyLiebB.Diagram.cupCap (n := 2) 0 (by decide) ≠
      TemperleyLiebB.Diagram.id 2 := by decide
  rw [eulerClass, Finset.sum_eq_add_of_mem (TemperleyLiebB.Diagram.id 2)
    (TemperleyLiebB.Diagram.cupCap (n := 2) 0 (by decide)) (Finset.mem_univ _) (Finset.mem_univ _)
    hne.symm, sub_eq_add_neg]
  · congr 1
    · convert one_smul (LaurentSeries ℚ) _ using 2
      ext m
      exact (key _ m).trans (by rw [if_neg hne, if_pos rfl, zero_add])
    · rw [← neg_smul]
      congr 1
      ext m
      exact (key _ m).trans (by rw [if_pos rfl, if_neg hne.symm, add_zero]; rfl)
  · intro E _ hE
    rw [show HahnSeries.ofSuppBddBelow (eulerCoeff C E)
      (bddBelow_support_eulerCoeff isFiniteType_crossingComplex E) = 0 from by
        ext m
        exact (key E m).trans (by rw [if_neg hE.2.symm, if_neg hE.1.symm, add_zero]; rfl),
      zero_smul]

/-! ### Words -/

/-- The empty word gives the identity tangle. -/
theorem braidWordComplex_nil (n : ℕ) :
    braidWordComplex ℤ (n := n) [] =
      diagramComplex ℤ _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) :=
  rfl

/-- A letter at the front is a crossing stacked on top. -/
theorem braidWordComplex_cons {n : ℕ} (i : Fin (n - 1)) (w : List (Fin (n - 1))) :
    braidWordComplex ℤ (i :: w) =
      stackComplex (Or.inl rfl) (crossingComplex ℤ i (by omega)) (braidWordComplex ℤ w)
        (boundedAbove_crossingComplex ℤ i (by omega)) (boundedAbove_braidWordComplex ℤ w) :=
  rfl

/-- A word of one letter gives the complex of that crossing. -/
theorem braidWordComplex_singleton {n : ℕ} (i : Fin (n - 1)) :
    Nonempty (braidWordComplex ℤ [i] ≅ crossingComplex ℤ i (by omega)) :=
  nonempty_stackComplex_id_right (R := ℤ) (Or.inl rfl) _
    (boundedAbove_crossingComplex ℤ i (by omega)) (boundedAbove_diagramComplex ℤ _ _)

/-- The word of the `k`-th power of the full twist has `k n (n - 1)` letters. -/
theorem length_fullTwistWord (n k : ℕ) : (fullTwistWord n k).length = n * k * (n - 1) := by
  simp [fullTwistWord]

/-- The full twist on three strands is `(σ₁ σ₂) ^ 3`. -/
theorem fullTwistWord_three : fullTwistWord 3 1 = [0, 1, 0, 1, 0, 1] := by
  decide

/-- The full twist on two strands is `σ₁ ^ 2`. -/
theorem fullTwistWord_two : fullTwistWord 2 1 = [0, 0] := by
  decide

/-- The zeroth power is the identity tangle. -/
theorem twistComplex_zero (n : ℕ) :
    twistComplex ℤ n 0 = diagramComplex ℤ _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) := by
  have h : fullTwistWord n 0 = [] := by simp [fullTwistWord]
  rw [show twistComplex ℤ n 0 = braidWordComplex ℤ (fullTwistWord n 0) from rfl, h]
  rfl

/-- One strand has no crossing. -/
theorem twistComplex_one_strand (k : ℕ) :
    twistComplex ℤ 1 k = diagramComplex ℤ _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 1)) := by
  have h : fullTwistWord 1 k = [] := List.eq_nil_of_length_eq_zero (by simp [fullTwistWord])
  rw [twistComplex_natCast, h]
  rfl

/-- The full twist on three strands is the word of six crossings `(σ₁ σ₂) ^ 3`, not
`(σ₁ σ₂) ^ 2`; the square of it has twelve. -/
theorem twistComplex_three :
    twistComplex ℤ 3 1 = braidWordComplex ℤ [0, 1, 0, 1, 0, 1] ∧
      twistComplex ℤ 3 2 = braidWordComplex ℤ [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] := by
  constructor <;> exact congrArg (braidWordComplex ℤ) (by decide)

/-- The twist complexes are zero in positive degrees, and so are all braid words. -/
theorem isZero_braidWordComplex_of_pos {n : ℕ} (w : List (Fin (n - 1))) (r : ℤ) (hr : 0 < r) :
    Limits.IsZero ((braidWordComplex ℤ w).X r) := by
  have key : ∀ (w : List (Fin (n - 1))) (r : ℤ), 0 < r →
      IsEmpty ((braidWordComplex ℤ w).X r).ι := by
    intro w
    induction w with
    | nil =>
      exact fun r hr => isEmpty_of_isZero (HomologicalComplex.isZero_single_obj_X _ 0 _ r hr.ne')
    | cons i w ih =>
      refine fun r hr => ⟨fun z => ?_⟩
      change ((stackComplex (Or.inl rfl) (crossingComplex ℤ i (by omega))
        (braidWordComplex ℤ w) (boundedAbove_crossingComplex ℤ i (by omega))
        (boundedAbove_braidWordComplex ℤ w)).X r).ι at z
      obtain ⟨z, hz⟩ := z
      rw [Fin.sum_univ_two] at hz
      have h0 : ((z 0).1 : ℤ) ≤ 0 := by
        by_contra h
        exact (z 0).1.2 (HomologicalComplex.isZero_double_X _
          (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) _ (by omega) (by omega))
      have h1 : ((z 1).1 : ℤ) ≤ 0 := by
        by_contra h
        exact (ih _ (not_le.1 h)).false (z 1).2
      omega
  have := key w r hr
  exact isZero_mat_of_isEmpty _

/-! ### Negative numbers of rotations -/

/-- The inverse letter is the crossing of the other sign with the same shift for its crossing. -/
theorem inverseCrossingComplex_eq_signedCrossing {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    inverseCrossingComplex ℤ i h = signedCrossing ℤ i h false (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) :=
  rfl

open ShiftedDotted in
/-- **A crossing and its inverse cancel**: their stack is the identity tangle shifted by `-1` in
degree `-1`, two crossings' shares of the degree shift. -/
theorem crossingComplex_inverse_cancel {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    Nonempty (HomotopyEquiv
      (stackComplex (Or.inl rfl) (crossingComplex ℤ i h) (inverseCrossingComplex ℤ i h)
        (boundedAbove_crossingComplex ℤ i h) (boundedAbove_inverseCrossingComplex ℤ i h))
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) (-1)).obj ((Mat_.embedding _).obj
        (ShiftedDotted.of ℤ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) (-1))))) := by
  have hc : StepsByOne (ComplexShape.up ℤ) := Or.inl rfl
  have hT : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  have d := fun o b s => crossingObj_diagram (R := ℤ) h o b s
  have ee := cupCap_comp_cupCap h
  have h00 := stackObj_of_diagrams (d true false (-1)) (d false false (-1))
    (P := TemperleyLiebB.Diagram.cupCap i h)
    ⟨TemperleyLiebB.Diagram.id_comp _, TemperleyLiebB.Diagram.loops_id_left _⟩
  have h01 := stackObj_of_diagrams (d true false (-1)) (d false true (-1 + 1)) ee
  have h11 := stackObj_of_diagrams (d true true (-1 + 1)) (d false true (-1 + 1))
    (P := TemperleyLiebB.Diagram.cupCap i h)
    ⟨TemperleyLiebB.Diagram.comp_id _, TemperleyLiebB.Diagram.loops_id_right _⟩
  have h10 := stackObj_of_diagrams (d true true (-1 + 1)) (d false false (-1))
    (P := TemperleyLiebB.Diagram.id n)
    ⟨TemperleyLiebB.Diagram.id_comp _, TemperleyLiebB.Diagram.loops_id_left _⟩
  obtain ⟨_, W, φ, hW, hφ⟩ := exists_twoSummands_of_saddles _ _
    ((isSaddleHom_crossingEdge i h false (-1)).stackRight _ (d true false (-1)).2 (Or.inl h00.2))
    ((isSaddleHom_crossingEdge i h true (-1)).stackLeft _ (d false true (-1 + 1)).2
      (Or.inr h11.2)) _ h00 h01 h11
    (by simp [shift_stackObj, shift_crossingObj])
    (by simp [shift_stackObj, shift_crossingObj])
  obtain ⟨E⟩ := nonempty_homotopyEquiv_square_lower hc (crossingEdge ℤ i h true (-1))
    (crossingEdge ℤ i h false (-1)) hT hT (boundedAbove_twoTermOf _ hT)
    (boundedAbove_twoTermOf _ hT) W hW φ hφ
  exact nonempty_homotopyEquiv_single_of_diagram (Iso.refl _) E h10
    ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩
    (by simp [shift_stackObj, shift_crossingObj, ShiftedDotted.shift_of])

/-- Minus one rotation is the inverse of the word of one: on two strands two inverse letters, on
three strands `(σ₂⁻¹ σ₁⁻¹) ^ 3`, on one strand no crossing. -/
theorem twistComplex_neg :
    twistComplex ℤ 2 (-1) = (inverseWordData ℤ [0, 0]).1 ∧
      twistComplex ℤ 3 (-1) = (inverseWordData ℤ [1, 0, 1, 0, 1, 0]).1 ∧
      twistComplex ℤ 1 (-1) =
        diagramComplex ℤ _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 1)) :=
  ⟨congrArg (fun w => (inverseWordData ℤ w).1) (by decide : (fullTwistWord 2 1).reverse = _),
    congrArg (fun w => (inverseWordData ℤ w).1) (by decide : (fullTwistWord 3 1).reverse = _),
    congrArg (fun w => (inverseWordData ℤ w).1) (by decide : (fullTwistWord 1 1).reverse = [])⟩

/-- The identity tangle of minus one rotation of two strands: both crossings resolved into vertical
strands give a summand in degree `-2`, the number of crossings. -/
theorem twistComplex_neg_two_lowest :
    Nonempty ((twistComplex ℤ 2 (-1)).X (-2)).ι := by
  rw [twistComplex_neg.1]
  obtain ⟨d, hd, -⟩ := diagramComplex_summands (R := ℤ) (ComplexShape.up ℤ)
    (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id 2))
  obtain ⟨d0, dd⟩ := d
  obtain rfl : d0 = 0 := hd
  have hu : Nonempty ((inverseCrossingComplex ℤ (n := 2) 0 (by decide)).X (-1)).ι := by
    rw [show (inverseCrossingComplex ℤ (n := 2) 0 (by decide)).X (-1) = _ from if_pos rfl]
    exact ⟨PUnit.unit⟩
  obtain ⟨u⟩ := hu
  let w : ((inverseWordData ℤ (n := 2) [0]).1.X (-1)).ι :=
    ⟨fun l => match l with
      | ⟨0, _⟩ => ⟨⟨-1, not_isZero_of_summand u⟩, u⟩
      | ⟨1, _⟩ => ⟨⟨0, not_isZero_of_summand dd⟩, dd⟩, (Fin.sum_univ_two _).trans (by rfl)⟩
  exact ⟨⟨fun l => match l with
      | ⟨0, _⟩ => ⟨⟨-1, not_isZero_of_summand u⟩, u⟩
      | ⟨1, _⟩ => ⟨⟨-1, not_isZero_of_summand w⟩, w⟩, (Fin.sum_univ_two _).trans (by rfl)⟩⟩

/-- Every crossing of an inverse word resolved into vertical strands gives a summand in minus the
number of letters. -/
theorem nonempty_inverseWord_lowest {n : ℕ} (w : List (Fin (n - 1))) :
    Nonempty ((inverseWordData ℤ w).1.X (-(w.length : ℤ))).ι := by
  induction w with
  | nil =>
    obtain ⟨⟨d0, dd⟩, hd, -⟩ := diagramComplex_summands (R := ℤ) (ComplexShape.up ℤ)
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
    obtain rfl : d0 = 0 := hd
    exact ⟨dd⟩
  | cons i w ih =>
    obtain ⟨y⟩ := ih
    have hu : Nonempty ((inverseCrossingComplex ℤ (n := n) (i : ℕ) (by omega)).X (-1)).ι := by
      rw [show (inverseCrossingComplex ℤ (n := n) (i : ℕ) (by omega)).X (-1) = _ from if_pos rfl]
      exact ⟨PUnit.unit⟩
    obtain ⟨u⟩ := hu
    exact ⟨⟨fun l => match l with
      | ⟨0, _⟩ => ⟨⟨-1, not_isZero_of_summand u⟩, u⟩
      | ⟨1, _⟩ => ⟨⟨-(w.length : ℤ), not_isZero_of_summand y⟩, y⟩,
      (Fin.sum_univ_two _).trans (by simp only [List.length_cons]; push_cast; ring)⟩⟩

/-- Minus `k` rotations of `n` strands have `k n (n - 1)` crossings: all of them resolved into
vertical strands give a summand in minus that degree. -/
theorem twistComplex_neg_lowest (n k : ℕ) :
    Nonempty ((twistComplex ℤ n (-(k : ℤ))).X (-((n * k * (n - 1) : ℕ) : ℤ))).ι := by
  rcases k with _ | k
  · have h := nonempty_inverseWord_lowest (n := n) []
    rw [List.length_nil, Nat.cast_zero, neg_zero] at h
    rw [mul_zero, zero_mul, Nat.cast_zero, neg_zero, twistComplex_zero]
    exact h
  · have h := nonempty_inverseWord_lowest (fullTwistWord n (k + 1)).reverse
    rw [List.length_reverse, length_fullTwistWord] at h
    exact h

/-! ### Positions and values on several crossings -/

section Values

open TemperleyLiebB (Diagram)

variable {n : ℕ}

/-- A summand of the crossing at the place `i` is the identity without shift in degree `0` or the
turnback at that place, shifted by `-1`, in degree `-1`; there are no circles. -/
theorem crossingComplex_position (i : ℕ) (h : i + 1 < n)
    (x : Σ p, ((crossingComplex ℤ i h).X p).ι) :
    (x.1 = 0 ∨ x.1 = -1) ∧
      (((crossingComplex ℤ i h).X x.1).X x.2).smoothing.toDiagram =
        (if x.1 = 0 then Diagram.id n else Diagram.cupCap i h) ∧
      (((crossingComplex ℤ i h).X x.1).X x.2).smoothing.loopCount = 0 ∧
      (((crossingComplex ℤ i h).X x.1).X x.2).shift = x.1 := by
  obtain ⟨p, j⟩ := x
  have key : ∀ {M : Mat_ (ShiftedDotted ℤ (n + n))} {Z}, M = (Mat_.embedding _).obj Z →
      ∀ j : M.ι, M.X j = Z := by
    rintro M Z rfl j
    rfl
  by_cases h0 : p = 0
  · subst h0
    have hj := key ((if_neg (by decide)).trans (if_pos rfl) :
      (crossingComplex ℤ i h).X 0 =
        (Mat_.embedding _).obj (crossingObj ℤ i h true true (-1 + 1))) j
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · rw [if_pos rfl]
      exact (congrArg (fun X => X.smoothing.toDiagram) hj).trans
        (toDiagram_crossingObj i h true true _)
    · exact (congrArg (fun X => X.smoothing.loopCount) hj).trans
        (loopCount_crossingObj i h true true _)
    · exact (congrArg ShiftedDotted.shift hj).trans (shift_crossingObj i h true true _)
  by_cases h1 : p = -1
  · subst h1
    have hj := key (if_pos rfl : (crossingComplex ℤ i h).X (-1) =
      (Mat_.embedding _).obj (crossingObj ℤ i h true false (-1))) j
    refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
    · rw [if_neg (show ¬ (-1 : ℤ) = 0 by decide)]
      exact (congrArg (fun X => X.smoothing.toDiagram) hj).trans
        (toDiagram_crossingObj i h true false _)
    · exact (congrArg (fun X => X.smoothing.loopCount) hj).trans
        (loopCount_crossingObj i h true false _)
    · exact (congrArg ShiftedDotted.shift hj).trans (shift_crossingObj i h true false _)
  exact ((isEmpty_of_isZero (HomologicalComplex.isZero_double_X _ _ p h1 h0)).false j).elim

/-- A summand of the empty word is the identity in degree `0`. -/
theorem braidWordComplex_nil_summand (x : Σ p, ((braidWordComplex ℤ ([] : List (Fin (n - 1)))).X p).ι) :
    x.1 = 0 ∧ ((braidWordComplex ℤ ([] : List (Fin (n - 1)))).X x.1).X x.2 =
      ShiftedDotted.of ℤ (Smoothing.ofDiagram (Diagram.id n)) 0 := by
  obtain ⟨u, hu, hX, huniq⟩ := diagramComplex_summands (R := ℤ) (ComplexShape.up ℤ)
    (Smoothing.ofDiagram (Diagram.id n))
  exact (huniq x).symm ▸ ⟨hu, hX⟩

/-- A summand of a word of one letter has the diagram and the shift of one of the crossing in the
same degree. -/
theorem braidWordComplex_singleton_summand (i : Fin (n - 1))
    (y : Σ p, ((braidWordComplex ℤ [i]).X p).ι) :
    (y.1 = 0 ∨ y.1 = -1) ∧
      (((braidWordComplex ℤ [i]).X y.1).X y.2).smoothing.toDiagram =
        (if y.1 = 0 then Diagram.id n else Diagram.cupCap (i : ℕ) (by omega)) ∧
      (((braidWordComplex ℤ [i]).X y.1).X y.2).smoothing.loopCount = 0 ∧
      (((braidWordComplex ℤ [i]).X y.1).X y.2).shift = y.1 := by
  obtain ⟨p, z, hz⟩ := y
  have hp : ((z 0).1 : ℤ) + (z 1).1 = p := (Fin.sum_univ_two _).symm.trans hz
  obtain ⟨hu, hud, hul, hus⟩ :=
    crossingComplex_position (i : ℕ) (by omega) ⟨((z 0).1 : ℤ), (z 0).2⟩
  obtain ⟨hv, hvX⟩ := braidWordComplex_nil_summand ⟨((z 1).1 : ℤ), (z 1).2⟩
  dsimp only at hu hud hul hus hv hvX ⊢
  have e : ((braidWordComplex ℤ [i]).X p).X ⟨z, hz⟩ = stackObj
      (((crossingComplex ℤ (i : ℕ) (by omega)).X (z 0).1).X (z 0).2)
      (((braidWordComplex ℤ []).X (z 1).1).X (z 1).2) :=
    congrArg (stackOp n n n ℤ).obj (funext fun l => match l with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl)
  have hp' : ((z 0).1 : ℤ) = p := by omega
  refine ⟨hp' ▸ hu, ?_, ?_, ?_⟩
  · rw [e, toDiagram_stackObj, hvX, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram,
      Diagram.id_comp, hud]
    simp only [hp']
  · rw [e, loopCount_stackObj, hvX, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram,
      Smoothing.toDiagram_ofDiagram, Diagram.loops_id_left, hul]
  · rw [e, shift_stackObj, hvX, hus, ShiftedDotted.shift_of, add_zero, hp']

/-- In a word of two letters a summand is a stack of summands of the two crossings, the first
letter on top, and its shift is its degree. -/
theorem braidWordComplex_pair_summand (i j : Fin (n - 1))
    (z : Σ p, ((braidWordComplex ℤ [i, j]).X p).ι) :
    ∃ p q : ℤ, (p = 0 ∨ p = -1) ∧ (q = 0 ∨ q = -1) ∧ p + q = z.1 ∧
      (((braidWordComplex ℤ [i, j]).X z.1).X z.2).smoothing.toDiagram =
        Diagram.comp (if q = 0 then Diagram.id n else Diagram.cupCap (j : ℕ) (by omega))
          (if p = 0 then Diagram.id n else Diagram.cupCap (i : ℕ) (by omega)) ∧
      (((braidWordComplex ℤ [i, j]).X z.1).X z.2).smoothing.loopCount =
        Diagram.loops (if q = 0 then Diagram.id n else Diagram.cupCap (j : ℕ) (by omega))
          (if p = 0 then Diagram.id n else Diagram.cupCap (i : ℕ) (by omega)) ∧
      (((braidWordComplex ℤ [i, j]).X z.1).X z.2).shift = z.1 := by
  obtain ⟨r, w, hw⟩ := z
  obtain ⟨hu, hud, hul, hus⟩ :=
    crossingComplex_position (i : ℕ) (by omega) ⟨((w 0).1 : ℤ), (w 0).2⟩
  obtain ⟨hv, hvd, hvl, hvs⟩ := braidWordComplex_singleton_summand j ⟨((w 1).1 : ℤ), (w 1).2⟩
  dsimp only at hu hud hul hus hv hvd hvl hvs ⊢
  have hr : ((w 0).1 : ℤ) + (w 1).1 = r := (Fin.sum_univ_two _).symm.trans hw
  have e : ((braidWordComplex ℤ [i, j]).X r).X ⟨w, hw⟩ = stackObj
      (((crossingComplex ℤ (i : ℕ) (by omega)).X (w 0).1).X (w 0).2)
      (((braidWordComplex ℤ [j]).X (w 1).1).X (w 1).2) :=
    congrArg (stackOp n n n ℤ).obj (funext fun l => match l with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl)
  refine ⟨(w 0).1, (w 1).1, hu, hv, hr, ?_, ?_, ?_⟩
  · rw [e, toDiagram_stackObj, hvd, hud]
  · rw [e, loopCount_stackObj, hvl, hul, hvd, hud, Nat.add_zero, Nat.zero_add]
  · rw [e, shift_stackObj, hus, hvs, hr]

/-- Two letters have a summand for each pair of resolutions. -/
theorem exists_braidWordComplex_pair_summand (i j : Fin (n - 1)) (p q : ℤ)
    (hp : p = 0 ∨ p = -1) (hq : q = 0 ∨ q = -1) :
    Nonempty ((braidWordComplex ℤ [i, j]).X (p + q)).ι := by
  have hlt : ∀ k : Fin (n - 1), (k : ℕ) + 1 < n := fun k => by omega
  have hc : ∀ (k : Fin (n - 1)) (s : ℤ), s = 0 ∨ s = -1 →
      ∃ _u : ((crossingComplex ℤ (k : ℕ) (hlt k)).X s).ι, True := by
    rintro k s (rfl | rfl)
    · rw [show (crossingComplex ℤ (k : ℕ) (hlt k)).X 0 = _ from
        (if_neg (by decide)).trans (if_pos rfl)]
      exact ⟨PUnit.unit, trivial⟩
    · rw [show (crossingComplex ℤ (k : ℕ) (hlt k)).X (-1) = _ from if_pos rfl]
      exact ⟨PUnit.unit, trivial⟩
  obtain ⟨u, -⟩ := hc i p hp
  obtain ⟨v, -⟩ := hc j q hq
  obtain ⟨d, hd, -⟩ := diagramComplex_summands (R := ℤ) (ComplexShape.up ℤ)
    (Smoothing.ofDiagram (Diagram.id n))
  obtain ⟨d0, dd⟩ := d
  obtain rfl : d0 = 0 := hd
  let w : ((braidWordComplex ℤ [j]).X q).ι :=
    ⟨fun l => match l with
      | ⟨0, _⟩ => ⟨⟨q, not_isZero_of_summand v⟩, v⟩
      | ⟨1, _⟩ => ⟨⟨0, not_isZero_of_summand dd⟩, dd⟩, (Fin.sum_univ_two _).trans (add_zero q)⟩
  exact ⟨⟨fun l => match l with
      | ⟨0, _⟩ => ⟨⟨p, not_isZero_of_summand u⟩, u⟩
      | ⟨1, _⟩ => ⟨⟨q, not_isZero_of_summand w⟩, w⟩, Fin.sum_univ_two _⟩⟩

/-- The first letter is on top: in degree `-2` a word of two letters has the diagram of the first
turnback on top of the second. -/
theorem braidWordComplex_first_on_top (i j : Fin (n - 1))
    (z : ((braidWordComplex ℤ [i, j]).X (-2)).ι) :
    (((braidWordComplex ℤ [i, j]).X (-2)).X z).smoothing.toDiagram =
      Diagram.comp (Diagram.cupCap (j : ℕ) (by omega)) (Diagram.cupCap (i : ℕ) (by omega)) := by
  obtain ⟨p, q, hp, hq, hpq, hd, -, -⟩ := braidWordComplex_pair_summand i j ⟨-2, z⟩
  dsimp only at hpq
  obtain rfl : p = -1 := by omega
  obtain rfl : q = -1 := by omega
  exact hd

/-- The full twist on two strands: `e` with a circle and shift `-2` in degree `-2`, `e` with shift
`-1` in degree `-1`, the identity in degree `0`. -/
theorem twistComplex_two_summands (z : Σ p, ((twistComplex ℤ 2 1).X p).ι) :
    (z.1 = 0 ∨ z.1 = -1 ∨ z.1 = -2) ∧
      (((twistComplex ℤ 2 1).X z.1).X z.2).shift = z.1 ∧
      (((twistComplex ℤ 2 1).X z.1).X z.2).smoothing.toDiagram =
        (if z.1 = 0 then Diagram.id 2 else Diagram.cupCap 0 (by decide)) ∧
      (((twistComplex ℤ 2 1).X z.1).X z.2).smoothing.loopCount = (if z.1 = -2 then 1 else 0) := by
  have h : fullTwistWord 2 1 = [0, 0] := by decide
  revert z
  rw [show twistComplex ℤ 2 1 = braidWordComplex ℤ (fullTwistWord 2 1) from rfl, h]
  intro z
  obtain ⟨p, q, hp, hq, hpq, hd, hl, hs⟩ := braidWordComplex_pair_summand (n := 2) 0 0 z
  refine ⟨by omega, hs, ?_, ?_⟩
  · rw [hd, ← hpq]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
  · rw [hl, ← hpq]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide

/-- All three degrees of the full twist on two strands occur. -/
theorem twistComplex_two_nonempty :
    Nonempty ((twistComplex ℤ 2 1).X (-2)).ι ∧ Nonempty ((twistComplex ℤ 2 1).X (-1)).ι ∧
      Nonempty ((twistComplex ℤ 2 1).X 0).ι := by
  have h : fullTwistWord 2 1 = [0, 0] := by decide
  rw [show twistComplex ℤ 2 1 = braidWordComplex ℤ (fullTwistWord 2 1) from rfl, h]
  exact ⟨exists_braidWordComplex_pair_summand (n := 2) 0 0 (-1) (-1) (Or.inr rfl) (Or.inr rfl),
    exists_braidWordComplex_pair_summand (n := 2) 0 0 (-1) 0 (Or.inr rfl) (Or.inl rfl),
    exists_braidWordComplex_pair_summand (n := 2) 0 0 0 0 (Or.inl rfl) (Or.inl rfl)⟩

/-- At the top of minus one rotation of two strands both crossings are turned back. -/
theorem twistComplex_neg_two_top (z : ((twistComplex ℤ 2 (-1)).X 0).ι) :
    (((twistComplex ℤ 2 (-1)).X 0).X z).smoothing.toDiagram =
      Diagram.cupCap (n := 2) 0 (by decide) := by
  revert z
  rw [twistComplex_neg.1]
  intro z
  have hc : ∀ x : Σ p, ((inverseCrossingComplex ℤ (n := 2) 0 (by decide)).X p).ι,
      x.1 ≤ 0 ∧ (x.1 = 0 →
        (((inverseCrossingComplex ℤ (n := 2) 0 (by decide)).X x.1).X x.2).smoothing.toDiagram =
          Diagram.cupCap 0 (by decide)) := by
    rintro ⟨p, j⟩
    have key : ∀ {M : Mat_ (ShiftedDotted ℤ (2 + 2))} {Z}, M = (Mat_.embedding _).obj Z →
        ∀ j : M.ι, M.X j = Z := by
      rintro M Z rfl j
      rfl
    dsimp only
    refine ⟨by_contra fun h => (isEmpty_of_isZero (HomologicalComplex.isZero_double_X _
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) p (by omega) (by omega))).false j, ?_⟩
    rintro (rfl : p = 0)
    have hj := key ((if_neg (by decide)).trans (if_pos rfl) :
      (inverseCrossingComplex ℤ (n := 2) 0 (by decide)).X 0 =
        (Mat_.embedding _).obj (crossingObj ℤ 0 (by decide) false true (-1 + 1))) j
    exact (congrArg (fun X => X.smoothing.toDiagram) hj).trans
      (toDiagram_crossingObj 0 (by decide) false true _)
  have hs : ∀ x : Σ p, ((inverseWordData ℤ (n := 2) [0]).1.X p).ι,
      x.1 ≤ 0 ∧ (x.1 = 0 →
        (((inverseWordData ℤ (n := 2) [0]).1.X x.1).X x.2).smoothing.toDiagram =
          Diagram.cupCap 0 (by decide)) := by
    rintro ⟨p, u, hu⟩
    obtain ⟨h1, h2⟩ := hc ⟨((u 0).1 : ℤ), (u 0).2⟩
    obtain ⟨h3, h4⟩ := braidWordComplex_nil_summand (n := 2) ⟨((u 1).1 : ℤ), (u 1).2⟩
    have hp : ((u 0).1 : ℤ) + (u 1).1 = p := (Fin.sum_univ_two _).symm.trans hu
    dsimp only at h1 h2 h3 h4 ⊢
    refine ⟨by omega, fun hp0 => ?_⟩
    have e : ((inverseWordData ℤ (n := 2) [0]).1.X p).X ⟨u, hu⟩ = stackObj
        (((inverseCrossingComplex ℤ (n := 2) 0 (by decide)).X (u 0).1).X (u 0).2)
        (((braidWordComplex ℤ (n := 2) []).X (u 1).1).X (u 1).2) :=
      congrArg (stackOp 2 2 2 ℤ).obj (funext fun l => match l with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl)
    rw [e, toDiagram_stackObj, h4, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram,
      h2 (by omega), Diagram.id_comp]
  obtain ⟨u, hu⟩ := z
  obtain ⟨h1, h2⟩ := hc ⟨((u 0).1 : ℤ), (u 0).2⟩
  obtain ⟨h3, h4⟩ := hs ⟨((u 1).1 : ℤ), (u 1).2⟩
  have hp : ((u 0).1 : ℤ) + (u 1).1 = 0 := (Fin.sum_univ_two _).symm.trans hu
  dsimp only at h1 h2 h3 h4
  have e : ((inverseWordData ℤ (n := 2) [0, 0]).1.X 0).X ⟨u, hu⟩ = stackObj
      (((inverseCrossingComplex ℤ (n := 2) 0 (by decide)).X (u 0).1).X (u 0).2)
      (((inverseWordData ℤ (n := 2) [0]).1.X (u 1).1).X (u 1).2) :=
    congrArg (stackOp 2 2 2 ℤ).obj (funext fun l => match l with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl)
  rw [e, toDiagram_stackObj, h2 (by omega), h4 (by omega)]
  decide

end Values

/-- The differential of a crossing is the saddle of the bracket put among vertical strands, with
coefficient one. -/
theorem crossingComplex_eq_saddle {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    crossingComplex ℤ i h = signedCrossing ℤ i h true (-1)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) :=
  crossingComplex_eq_signedCrossing (R := ℤ) i h

/-! ### Differentials of words -/

section Differentials

open TemperleyLiebB (Diagram)
open ShiftedDotted

variable {n : ℕ}

/-- The summands of a crossing are determined by their degree. -/
theorem crossingSummand_ext (i : ℕ) (h : i + 1 < n)
    {x y : ComplexSummand (crossingComplex ℤ i h)} (e : (x.1 : ℤ) = y.1) : x = y := by
  obtain ⟨⟨p, hp⟩, u⟩ := x
  obtain ⟨⟨q, hq⟩, v⟩ := y
  obtain rfl : p = q := e
  have key : ∀ {M : Mat_ (ShiftedDotted ℤ (n + n))} {Z}, M = (Mat_.embedding _).obj Z →
      ∀ j k : M.ι, j = k := by
    rintro M Z rfl j k
    rfl
  rcases (crossingComplex_position i h ⟨p, u⟩).1 with hp0 | hp0
  · obtain rfl : p = 0 := hp0
    exact congrArg (Sigma.mk _) (key ((if_neg (by decide)).trans (if_pos rfl) :
      (crossingComplex ℤ i h).X 0 =
        (Mat_.embedding _).obj (crossingObj ℤ i h true true (-1 + 1))) u v)
  · obtain rfl : p = -1 := hp0
    exact congrArg (Sigma.mk _) (key (if_pos rfl : (crossingComplex ℤ i h).X (-1) =
      (Mat_.embedding _).obj (crossingObj ℤ i h true false (-1))) u v)

/-- Saddles are kept by equalities of objects. -/
theorem isSaddleHom_eqToHom {k : ℕ} {A A' B B' : ShiftedDotted ℤ k} (a : A' = A) (b : B = B')
    (f : A ⟶ B) (hf : IsSaddleHom f) : IsSaddleHom (eqToHom a ≫ f ≫ eqToHom b) := by
  subst a b
  simpa using hf

/-- The differential of a crossing is its saddle. -/
theorem isSaddleHom_summandD (i : ℕ) (h : i + 1 < n)
    (x y : ComplexSummand (crossingComplex ℤ i h)) (hx : (x.1 : ℤ) = -1) (hy : (y.1 : ℤ) = 0) :
    IsSaddleHom (summandD (crossingComplex ℤ i h) x y) := by
  obtain ⟨⟨p, hp⟩, u⟩ := x
  obtain ⟨⟨q, hq⟩, v⟩ := y
  obtain rfl : p = -1 := hx
  obtain rfl : q = 0 := hy
  have key : ∀ {M N : Mat_ (ShiftedDotted ℤ (n + n))} {A B : ShiftedDotted ℤ (n + n)}
      (f : A ⟶ B), IsSaddleHom f → ∀ (a : M = (Mat_.embedding _).obj A)
      (b : (Mat_.embedding _).obj B = N) (u : M.ι) (v : N.ι),
      IsSaddleHom ((eqToHom a ≫ (Mat_.embedding _).map f ≫ eqToHom b) u v) := by
    rintro M N A B f hf rfl rfl u v
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hf
  have hs : IsSaddleHom (((crossingArcs i h).shiftedDotOp (isDrawable_crossingArcs i h)).map
      (holeSaddle ℤ)) := isSaddleHom_crossingEdge i h true (-1)
  have h0 := key _ hs
    (if_pos rfl : (crossingComplex ℤ i h).X (-1) = _)
    ((if_neg (by decide)).trans (if_pos rfl) : (crossingComplex ℤ i h).X 0 = _).symm u v
  have e : (crossingComplex ℤ i h).d (-1) 0 = eqToHom (if_pos rfl :
      (crossingComplex ℤ i h).X (-1) = _) ≫ crossingSaddle ℤ i h ≫
      eqToHom ((if_neg (by decide)).trans (if_pos rfl) :
        (crossingComplex ℤ i h).X 0 = _).symm := by
    show (HomologicalComplex.double (crossingSaddle ℤ i h)
      (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)).d (-1) 0 = _
    rw [HomologicalComplex.double_d _ _ (by decide)]
    rfl
  refine Eq.mp (congrArg IsSaddleHom ?_) h0
  exact (congrFun (congrFun e u) v).symm

/-- Both summands of a stack are their diagrams on top of each other. -/
theorem stackSummandIso_hom {a b c : ℕ}
    {X : CochainComplex (Mat_ (ShiftedDotted ℤ (b + c))) ℤ}
    {Y : CochainComplex (Mat_ (ShiftedDotted ℤ (a + b))) ℤ}
    (z : ∀ i, ComplexSummand (stackFamily X Y i)) :
    ∃ e : (stackOp a b c ℤ).obj (fun i => ((stackFamily X Y i).X (z i).1).X (z i).2) =
      stackObj ((X.X (upperSummand z).1).X (upperSummand z).2)
        ((Y.X (lowerSummand z).1).X (lowerSummand z).2),
      (stackSummandIso z).hom = eqToHom e ∧ (stackSummandIso z).inv = eqToHom e.symm := by
  have lem : ∀ {F G : ∀ i, ShiftedDotted ℤ (stackSizes a b c i)} (φ : F ⟶ G) (e : ∀ i, F i = G i),
      (∀ i, φ i = eqToHom (e i)) → (stackOp a b c ℤ).map φ =
        eqToHom (congrArg (stackOp a b c ℤ).obj (funext e)) := by
    intro F G φ e h
    obtain rfl : F = G := funext e
    obtain rfl : φ = 𝟙 F := funext fun i => h i
    exact (stackOp a b c ℤ).map_id F
  exact ⟨_, lem (summandSlotsIso z).hom (fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl) (fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl), lem (summandSlotsIso z).inv (fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl) fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl⟩

/-- In a word of one letter the differential is a saddle. -/
theorem isSaddleHom_summandD_singleton (i : Fin (n - 1))
    (x y : ComplexSummand (braidWordComplex ℤ [i])) (hx : (x.1 : ℤ) = -1) (hy : (y.1 : ℤ) = 0) :
    IsSaddleHom (summandD (braidWordComplex ℤ [i]) x y) := by
  have hD := fun z : ComplexSummand (braidWordComplex ℤ ([] : List (Fin (n - 1)))) =>
    braidWordComplex_nil_summand ⟨(z.1 : ℤ), z.2⟩
  obtain ⟨⟨p, hp⟩, u⟩ := x
  obtain ⟨⟨q, hq⟩, v⟩ := y
  obtain rfl : p = -1 := hx
  obtain rfl : q = 0 := hy
  obtain ⟨z, hz⟩ := u
  obtain ⟨w, hw⟩ := v
  obtain ⟨ez, ez₁, -⟩ := stackSummandIso_hom z
  obtain ⟨ew, ew₁, ew₂⟩ := stackSummandIso_hom w
  have hz0 : ((upperSummand z).1 : ℤ) = -1 :=
    (add_zero _).symm.trans ((congrArg ((upperSummand z).1.1 + ·)
      (hD (lowerSummand z)).1.symm).trans (upperSummand_add_lowerSummand ⟨z, hz⟩))
  have hw0 : ((upperSummand w).1 : ℤ) = 0 :=
    (add_zero _).symm.trans ((congrArg ((upperSummand w).1.1 + ·)
      (hD (lowerSummand w)).1.symm).trans (upperSummand_add_lowerSummand ⟨w, hw⟩))
  have hl : lowerSummand z = lowerSummand w := by
    obtain ⟨u, -, -, huniq⟩ := diagramComplex_summands (R := ℤ) (ComplexShape.up ℤ)
      (Smoothing.ofDiagram (Diagram.id n))
    have := (huniq ⟨(lowerSummand z).1.1, (lowerSummand z).2⟩).trans
      (huniq ⟨(lowerSummand w).1.1, (lowerSummand w).2⟩).symm
    obtain ⟨h1, h2⟩ := Sigma.mk.inj this
    exact Sigma.ext (Subtype.ext h1) h2
  have key : ∀ {y y' : ComplexSummand (braidWordComplex ℤ ([] : List (Fin (n - 1))))}
      {x x' : ComplexSummand (crossingComplex ℤ (i : ℕ) (by omega))}, y = y' →
      (x.1 : ℤ) = -1 → (x'.1 : ℤ) = 0 → IsSaddleHom (stackEntry x x' y y') := by
    rintro y _ x x' rfl hx hx'
    have hne : summandId (crossingComplex ℤ (i : ℕ) (by omega)) x x' = 0 :=
      dif_neg fun e => by
        have := congrArg (fun t : ComplexSummand _ => (t.1 : ℤ)) e
        omega
    rw [stackEntry, hne, stackMap_zero_left, smul_zero, add_zero,
      show summandId _ y y = 𝟙 _ from dif_pos rfl]
    have hY := hD y
    refine (isSaddleHom_summandD (i : ℕ) (by omega) x x' hx hx').stackLeft _ ?_ (Or.inl ?_)
    · rw [hY.2, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram]
    · obtain ⟨-, hd, hl, -⟩ :=
        crossingComplex_position (i : ℕ) (by omega) ⟨(x.1 : ℤ), x.2⟩
      rw [loopCount_stackObj, hl, hY.2, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram,
        Smoothing.toDiagram_ofDiagram, Diagram.loops_id_left]
  have hd := stackComplex_d_apply (hc := Or.inl rfl)
    (hX := boundedAbove_crossingComplex ℤ (i : ℕ) (by omega))
    (hY := boundedAbove_braidWordComplex ℤ ([] : List (Fin (n - 1)))) ⟨z, hz⟩ ⟨w, hw⟩
  have hd' := (Iso.eq_comp_inv _).2 hd
  have h0 := isSaddleHom_eqToHom ez ew.symm _ (key hl hz0 hw0)
  refine Eq.mp (congrArg IsSaddleHom ?_) h0
  refine (hd'.trans ?_).symm
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg₂ (· ≫ ·) ez₁ (congrArg (_ ≫ ·) ew₂)

/-- A saddle that merges the only circle into a strand is not zero. -/
theorem saddle_out_of_circle_ne_zero {k : ℕ} {Z X : ShiftedDotted ℤ (k + k)} (g : Z ⟶ X)
    (hg : IsSaddleHom g) (D : Diagram k k)
    (hX : X.smoothing.toDiagram = D ∧ X.smoothing.loopCount = 0)
    (hZ : Z.smoothing.toDiagram = D ∧ Z.smoothing.loopCount = 1) (hs : Z.shift + 1 = X.shift) :
    g ≠ 0 := by
  rintro rfl
  obtain ⟨W, hW⟩ := exists_twoSummands_snd _ hg D hX hZ hs
  have h := W.inr_snd
  rw [hW, Limits.comp_zero] at h
  exact id_shiftedDotted_ne_zero X h.symm

/-- In the square of a letter the saddle of either crossing is seen, whatever the other's
resolution: both entries out of the lowest degree merge a circle, so are nonzero. -/
theorem braidWordComplex_square_d_ne_zero (i : Fin (n - 1))
    (z : ((braidWordComplex ℤ [i, i]).X (-2)).ι) (w : ((braidWordComplex ℤ [i, i]).X (-1)).ι) :
    (braidWordComplex ℤ [i, i]).d (-2) (-1) z w ≠ 0 := by
  intro h0
  have hi : (i : ℕ) + 1 < n := by omega
  have hd := stackComplex_d_apply (hc := Or.inl rfl)
    (hX := boundedAbove_crossingComplex ℤ (i : ℕ) hi)
    (hY := boundedAbove_braidWordComplex ℤ [i]) z w
  have h1 := (cancel_epi (stackSummandIso z.1).hom).1 ((hd.symm.trans
    ((congrArg (· ≫ (stackSummandIso w.1).hom) h0).trans Limits.zero_comp)).trans
    Limits.comp_zero.symm)
  have ee := cupCap_comp_cupCap hi
  suffices H : ∀ (x x' : ComplexSummand (crossingComplex ℤ (i : ℕ) hi))
      (y y' : ComplexSummand (braidWordComplex ℤ [i])), (x.1 : ℤ) + y.1 = -2 →
      (x'.1 : ℤ) + y'.1 = -1 → stackEntry x x' y y' ≠ 0 from
    H _ _ _ _ (upperSummand_add_lowerSummand z) (upperSummand_add_lowerSummand w) h1
  intro x x' y y' hz hw
  obtain ⟨px, hxd, hxl, hxs⟩ := crossingComplex_position (i : ℕ) hi ⟨(x.1 : ℤ), x.2⟩
  obtain ⟨px', hxd', hxl', hxs'⟩ := crossingComplex_position (i : ℕ) hi ⟨(x'.1 : ℤ), x'.2⟩
  obtain ⟨py, hyd, hyl, hys⟩ := braidWordComplex_singleton_summand i ⟨(y.1 : ℤ), y.2⟩
  obtain ⟨py', hyd', hyl', hys'⟩ := braidWordComplex_singleton_summand i ⟨(y'.1 : ℤ), y'.2⟩
  dsimp only at px px' py py' hxd hxd' hyd hyd' hxs hxs' hys hys' hxl hxl' hyl hyl'
  have hx : (x.1 : ℤ) = -1 := by omega
  have hy : (y.1 : ℤ) = -1 := by omega
  rw [if_neg (by omega)] at hxd hyd
  have hZ : (stackObj (((crossingComplex ℤ (i : ℕ) hi).X x.1).X x.2)
      (((braidWordComplex ℤ [i]).X y.1).X y.2)).smoothing.toDiagram = Diagram.cupCap (i : ℕ) hi ∧
      (stackObj (((crossingComplex ℤ (i : ℕ) hi).X x.1).X x.2)
      (((braidWordComplex ℤ [i]).X y.1).X y.2)).smoothing.loopCount = 1 := by
    rw [toDiagram_stackObj, loopCount_stackObj, hxd, hyd, hxl, hyl, ee.1, ee.2]
    exact ⟨rfl, rfl⟩
  rcases px' with hx' | hx'
  · have hne : summandId (crossingComplex ℤ (i : ℕ) hi) x x' = 0 := dif_neg fun e => by
      have := congrArg (fun t : ComplexSummand _ => (t.1 : ℤ)) e
      omega
    rw [stackEntry, hne, stackMap_zero_left, smul_zero, add_zero]
    have hy2 : (y'.1 : ℤ) = -1 := by omega
    have hyy : y = y' := by
      obtain ⟨⟨p, hp⟩, u, hu⟩ := y
      obtain ⟨⟨q, hq⟩, v, hv⟩ := y'
      obtain rfl : p = q := hy.trans hy2.symm
      refine congrArg (Sigma.mk _) (Subtype.ext (summands_ext ?_ ?_))
      · refine crossingSummand_ext (i : ℕ) hi ?_
        have h1 := upperSummand_add_lowerSummand ⟨u, hu⟩
        have h2 := upperSummand_add_lowerSummand ⟨v, hv⟩
        have h3 := (braidWordComplex_nil_summand ⟨_, (lowerSummand u).2⟩).1
        have h4 := (braidWordComplex_nil_summand ⟨_, (lowerSummand v).2⟩).1
        exact add_right_cancel ((h1.trans h2.symm).trans (congrArg (_ + ·) (h4.trans h3.symm)))
      · obtain ⟨e, -, -, huniq⟩ := diagramComplex_summands (R := ℤ) (ComplexShape.up ℤ)
          (Smoothing.ofDiagram (Diagram.id n))
        obtain ⟨h1, h2⟩ := Sigma.mk.inj ((huniq ⟨(lowerSummand u).1.1, (lowerSummand u).2⟩).trans
          (huniq ⟨(lowerSummand v).1.1, (lowerSummand v).2⟩).symm)
        exact Sigma.ext (Subtype.ext h1) h2
    subst hyy
    rw [show summandId _ y y = 𝟙 _ from dif_pos rfl]
    rw [if_pos hx'] at hxd'
    have hX : (stackObj (((crossingComplex ℤ (i : ℕ) hi).X x'.1).X x'.2)
        (((braidWordComplex ℤ [i]).X y.1).X y.2)).smoothing.toDiagram = Diagram.cupCap (i : ℕ) hi ∧
        (stackObj (((crossingComplex ℤ (i : ℕ) hi).X x'.1).X x'.2)
        (((braidWordComplex ℤ [i]).X y.1).X y.2)).smoothing.loopCount = 0 := by
      rw [toDiagram_stackObj, loopCount_stackObj, hxd', hyd, hxl', hyl, Diagram.comp_id,
        Diagram.loops_id_right]
      exact ⟨rfl, rfl⟩
    refine saddle_out_of_circle_ne_zero _
      ((isSaddleHom_summandD (i : ℕ) hi x x' hx hx').stackLeft _ hyl (Or.inr hX.2)) _ hX hZ ?_
    rw [shift_stackObj, shift_stackObj, hxs, hys, hxs']
    omega
  · have hy' : (y'.1 : ℤ) = 0 := by omega
    have hne : summandId (braidWordComplex ℤ [i]) y y' = 0 := dif_neg fun e => by
      have := congrArg (fun t : ComplexSummand _ => (t.1 : ℤ)) e
      omega
    obtain rfl : x = x' := crossingSummand_ext (i : ℕ) hi (by omega)
    rw [stackEntry, hne, stackMap_zero_right, zero_add,
      show ((x.1 : ℤ).negOnePow : ℤ) = -1 by rw [hx]; rfl, neg_one_zsmul, neg_ne_zero,
      show summandId _ x x = 𝟙 _ from dif_pos rfl]
    rw [if_pos hy'] at hyd'
    have hX : (stackObj (((crossingComplex ℤ (i : ℕ) hi).X x.1).X x.2)
        (((braidWordComplex ℤ [i]).X y'.1).X y'.2)).smoothing.toDiagram = Diagram.cupCap (i : ℕ) hi ∧
        (stackObj (((crossingComplex ℤ (i : ℕ) hi).X x.1).X x.2)
        (((braidWordComplex ℤ [i]).X y'.1).X y'.2)).smoothing.loopCount = 0 := by
      rw [toDiagram_stackObj, loopCount_stackObj, hyd', hxd, hxl, hyl', Diagram.id_comp,
        Diagram.loops_id_left]
      exact ⟨rfl, rfl⟩
    refine saddle_out_of_circle_ne_zero _ (IsSaddle.stackRight _
      (isSaddleHom_summandD_singleton i y y' hy hy') hxl (Or.inr hX.2)) _ hX hZ ?_
    rw [shift_stackObj, shift_stackObj, hxs, hys, hys']
    omega

end Differentials

end TwistComplexSanity

end BarNatan
