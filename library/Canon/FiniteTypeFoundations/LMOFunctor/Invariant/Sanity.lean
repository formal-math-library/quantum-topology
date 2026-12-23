/-
Tests for the Kontsevich–LMO invariant and the unnormalised LMO invariant.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.Space.Sanity
import Canon.FiniteTypeFoundations.BottomTopTangle.Presents.Sanity
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery.Sanity
import Canon.FiniteTypeFoundations.LMOFunctor.Gaussian.Sanity
import Canon.FiniteTypeFoundations.LMOFunctor.Invariant
import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized.Sanity
import Canon.FiniteTypeFoundations.QTangleIntegral.Integral.Sanity
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Examples
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianFamily
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BottomArcValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.EmptyTangle
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeClass
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnitTerms
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnknotValue
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Jacobi.CloseStrands
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.StrandChord.RationalPart
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.OneStrand
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Hexagon
import Canon.Lemmas.FiniteTypeFoundations.QTangle.OpenSeriesGaussian
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CanonicalLift
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueUnique
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BoundaryPairs
import Canon.FiniteTypeFoundations.QTangleIntegral.Presents.Sanity
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.MoveValues
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.IdentityValue
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ReadsLinking
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.StrutReduction
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorAssembly
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueGroupLike
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Interchange
import Canon.Lemmas.FiniteTypeFoundations.QTangle.CurlWords
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Assembly
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Kinked
import Canon.FiniteTypeFoundations.BottomTopTangle.LinkingMatrix.Sanity

/-!
# Tests for the Kontsevich–LMO invariant

* The word of `•` is `(+-)` and brackets are kept; the length is doubled.
* The series of the framed unknot begins with the empty diagram and has in degree one half the
  framing times the isolated chord; with framing zero its closing is that of the round circle
  with one more `ν`; with framing `±1` it is that of the circle with one crossing with one more `ν`.
* `U±` begin with the empty diagram, so they are invertible; in degree one their dependence on
  `Φ` changes sign with the framing, and they differ from one another; with the degree two term
  `[t₀₁, t₁₂]/24` of an associator their theta term has the value `±3/8` in the weight system.
* A circle with framing `±1` costs `U±`; the empty tangle has the value `1` and no other; a link with singular matrix has no value.
* A circle with one crossing and framing `±1` has the value `1` and no other, as surgery on it
  gives back the cube.
* The representative of `χ⁻¹` chosen does not matter, and the words have two signs for every arc:
  those of `bulletWord`, so the bottom arc has no value with the word `(-+)`.
* Values of stacked diagrams of two presentations with a row of clasps between them compose
  through `T_g`.
* Values are group-like, their struts are half the linking matrix of the tangle, those of diagrams
  side by side are products, and so are those of tensor products of Lagrangian cobordisms.
* Without a link the Kontsevich–LMO invariant is `χ⁻¹` of the Kontsevich integral, so it is `1`
  on the empty tangle and on the unknotted bottom arc in the cube, whose diagrams have no other
  value: only the components of the link have a further `ν`.
* The circle with one crossing presents the ring with framing `±1`, every diagram of which has the
  value `1`: computed from this presentation with a link, the empty tangle in the cube has the
  value that it has without a link.
* The framed bottom arc has a value whose struts carry half its framing; a Lagrangian cobordism
  has a top-substantial value from each presentation whose linking of the top arcs vanishes.
* The cube with no handles has the value `1`, and so has the trivial cobordism from `F_0` to `F_1`,
  with one letter below; what is no homology cube has none; the unnormalised invariant depends on the cobordism up to equivalence.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace InvariantSanity

open StrandChord Jacobi QTangleIntegralSanity
open LMOExamples (noStrands circleLink emptySeries isSymmetrizedLift_emptySeries ofOpenSeries_emptySeries
  component_zero_gaussianIntegralAlong component_zero_openSeries)

/-- One letter becomes `(+-)` and brackets are kept. -/
theorem bulletWord_values :
    bulletWord (NonAssocWord.of ()) = NonAssocWord.of false * NonAssocWord.of true ∧
      bulletWord 1 = 1 ∧
      bulletWord (NonAssocWord.of () * (NonAssocWord.of () * NonAssocWord.of ())) =
        NonAssocWord.of false * NonAssocWord.of true *
          (NonAssocWord.of false * NonAssocWord.of true *
            (NonAssocWord.of false * NonAssocWord.of true)) :=
  ⟨rfl, rfl, rfl⟩

/-- The number of boundary points is twice the number of handles. -/
theorem length_bulletWord (w : NonAssocWord Unit) :
    (bulletWord w).length = 2 * w.length := by
  induction w using WithOne.recOneCoe with
  | one => rfl
  | coe t =>
    induction t with
    | ih1 a => rfl
    | ih2 x y hx hy =>
      rw [show ((x * y : FreeMagma Unit) : NonAssocWord Unit) = (x : NonAssocWord Unit) * y from rfl,
        map_mul]
      have hne : ∀ t : FreeMagma Unit, ∃ u : FreeMagma Bool, bulletWord t = (u : NonAssocWord Bool) := by
        intro t
        induction t with
        | ih1 a => exact ⟨_, rfl⟩
        | ih2 x y hx hy =>
          obtain ⟨u, hu⟩ := hx
          obtain ⟨v, hv⟩ := hy
          exact ⟨u * v, by
            rw [show ((x * y : FreeMagma Unit) : NonAssocWord Unit) = (x : NonAssocWord Unit) * y
              from rfl, map_mul, hu, hv]; rfl⟩
      obtain ⟨u, hu⟩ := hne x
      obtain ⟨v, hv⟩ := hne y
      rw [hu] at hx ⊢
      rw [hv] at hy ⊢
      change u.length + v.length = 2 * (x.length + y.length)
      change u.length = 2 * x.length at hx
      change v.length = 2 * y.length at hy
      omega

/-- The series of the framed unknot begins with the empty diagram. -/
theorem component_zero_framedUnknotSeries (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) (ε : ℤ) :
    (framedUnknotSeries Φ ε).1 0 = TangleSpace.of ℚ _ (chordTangle (1 : StrandChord.Diagram (Fin 1))) := by
  rw [framedUnknotSeries, completedChordsToJacobi_apply, GradedCompletion.component_zero_mul,
    GradedCompletion.component_zero_mul, QTangleDecomposition.component_zero_nu Φ h0, one_mul, one_mul,
    GradedCompletion.component_zero_exp]
  exact (congrArg _ (map_one (ChordAlgebra.of ℚ (Fin 1))).symm).trans (chordsToJacobi_of ℚ _ _)

/-- **In degree one there is half the framing times the isolated chord.** -/
theorem component_one_framedUnknotSeries (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0) (ε : ℤ) :
    (framedUnknotSeries Φ ε).1 1 =
      ((ε : ℚ) / 2) • TangleSpace.of ℚ _ (chordTangle (StrandChord.Diagram.chord (0 : Fin 1) 0)) := by
  have hm : ∀ x y : CompletedChordAlgebra ℚ (Fin 1),
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 1 (x * y) =
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 0 x *
            GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 1 y +
          GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 1 x *
            GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 0 y := fun x y => by
    rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
  rw [framedUnknotSeries, completedChordsToJacobi_apply, hm, hm, QTangleDecomposition.component_zero_nu Φ h0,
    QTangleDecomposition.component_one_nu Φ h0 h1, GradedCompletion.component_one_exp, map_smul,
    CompletedChordAlgebra.component_halfChord, if_pos rfl]
  simp only [one_mul, zero_mul, add_zero, map_smul, smul_smul]
  exact congrArg₂ (· • ·) (by simp [div_eq_mul_inv]) (chordsToJacobi_of ℚ _ _)

/-- The composite of the diagram without points is the empty diagram. -/
theorem integralNu_noStrands (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    noStrands.integralNu Φ Sum.isRight = completedChordsToJacobi ℚ noStrands.closed 1 := by
  unfold QTangleDecomposition.integralNu QTangleDecomposition.withNu
  rw [LMOExamples.compositeValue_eq_one noStrands Φ fun j => j.elim0, Finset.univ_eq_empty, Finset.toList_empty,
    List.map_nil, List.prod_nil, mul_one]

/-- **The empty tangle with no link has the value `1` and no other.** -/
theorem isSurgeryValue_noStrands (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (z : JacobiSeries ℚ (ArcIndex 0 0)) :
    IsSurgeryValue Φ (g := 0) (f := 0) (k := 0) noStrands 0 z ↔ z = 1 := by
  have hgauss : IsGaussianAlong ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℚ))
      (1 : JacobiSeries ℚ (ArcIndex 0 0 ⊕ Fin 0)) ∧
    gaussianIntegralAlong ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℚ))
      (1 : JacobiSeries ℚ (ArcIndex 0 0 ⊕ Fin 0)) = 1 :=
    ⟨isGaussianAlong_one_of_isEmpty _, gaussianIntegralAlong_one_of_isEmpty _⟩
  have hp : ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℝ)).posInertia = 0 ∧
      ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℝ)).negInertia = 0 := by
    simp [Matrix.posInertia, Matrix.negInertia]
  constructor
  · rintro ⟨-, G, hG, -, rfl⟩
    have e : G = emptySeries _ := by
      refine (SymmetrizedSanity.existsUnique_lift_intervals
        (noStrands.integralNu Φ Sum.isRight)).unique hG ?_
      rw [integralNu_noStrands]
      exact isSymmetrizedLift_emptySeries _
    rw [e, ofOpenSeries_emptySeries, hgauss.2, signatureFactor, hp.1, hp.2, pow_zero, pow_zero, one_mul, map_one,
      one_mul]
  · rintro rfl
    refine ⟨by simp, emptySeries _, ?_, ?_, ?_⟩
    · rw [integralNu_noStrands]
      exact isSymmetrizedLift_emptySeries _
    · rw [ofOpenSeries_emptySeries]
      exact hgauss.1
    · rw [ofOpenSeries_emptySeries, hgauss.2, signatureFactor, hp.1, hp.2, pow_zero, pow_zero, one_mul, map_one,
        one_mul]

/-- **A link with singular linking matrix gives no value**: one circle with framing zero. -/
theorem not_isSurgeryValue_singular (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (z : JacobiSeries ℚ (ArcIndex 0 0)) :
    ¬ IsSurgeryValue Φ (g := 0) (f := 0) (k := 1) circleLink 0 z := fun h =>
  h.1 (by simp)

/-- **The series `U±` begin with the empty diagram, so they are invertible.** -/
theorem component_zero_unknotFactor (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) (ε : ℤ) :
    GradedCompletion.component _ 0 (unknotFactor Φ ε) = 1 ∧ IsUnit (unknotFactor Φ ε) :=
  ⟨LMOExamples.component_zero_unknotIntegral Φ h0 ε,
    GradedCompletion.isUnit_of_component_zero_eq_one _
      (LMOExamples.component_zero_unknotIntegral Φ h0 ε)⟩

/-- **A circle with framing `1` costs `U₊`, one with framing `-1` costs `U₋`.** -/
theorem signatureFactor_unknot (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    signatureFactor Φ !![(1 : ℤ)] = Ring.inverse (unknotFactor Φ 1) ∧
      signatureFactor Φ !![(-1 : ℤ)] = Ring.inverse (unknotFactor Φ (-1)) := by
  have h : ∀ n : ℤ, ((!![n]).map ((↑) : ℤ → ℝ)).posInertia = (if 0 < n then 1 else 0) ∧
      ((!![n]).map ((↑) : ℤ → ℝ)).negInertia = (if n < 0 then 1 else 0) := fun n => by
    rw [show (!![n]).map ((↑) : ℤ → ℝ) = Matrix.diagonal fun _ : Fin 1 => (n : ℝ) by
      ext i j; fin_cases i; fin_cases j; simp, Matrix.posInertia_diagonal,
      Matrix.negInertia_diagonal]
    simp only [Int.cast_pos, Int.cast_lt_zero, Fintype.card_subtype]
    constructor <;> split_ifs with hn <;> simp [hn]
  simp [signatureFactor, h]

/-- **With framing zero the closed series is that of the round circle with one more `ν`.** -/
theorem closeStrands_framedUnknotSeries_zero (Φ : CompletedChordAlgebra ℚ (Fin 3)) (d : ℕ) :
    TangleSpace.closeStrands ℚ (skeletonKinds fun _ : Fin 1 => false)
        (skeletonKinds fun _ : Fin 1 => true) (fun _ => Or.inr ⟨rfl, rfl⟩)
        ((framedUnknotSeries Φ 0).1 d) =
      (QTangleExamples.circle.integralNu Φ fun _ => true).1 d := by
  have h : QTangleExamples.circle.integralNu Φ (fun _ => true) =
      completedChordsToJacobi ℚ QTangleExamples.circle.closed (nu Φ * nu Φ) := by
    unfold QTangleDecomposition.integralNu
    rw [withNu_one, compositeValue_eq_one QTangleExamples.circle Φ, mul_one,
      show QTangleExamples.circle.numMinima 0 = 1 by decide]
    · simp [pow_two]
    · rintro ⟨j, hj⟩
      have hj' : j < 2 := hj
      interval_cases j <;> rfl
  rw [h, framedUnknotSeries, completedChordsToJacobi_apply, completedChordsToJacobi_apply,
    Int.cast_zero, zero_smul, GradedCompletion.exp_zero, mul_one]
  generalize GradedCompletion.component _ d (nu Φ * nu Φ) = a
  induction a using ChordAlgebra.induction_smul_of with
  | zero => simp only [map_zero]; rfl
  | add a b ha hb => simp only [map_add, ha, hb]; rfl
  | smul_of c D =>
    simp only [map_smul, chordsToJacobi_of]
    rw [TangleSpace.closeStrands_of]
    rfl

/-- The matrix of a framed unknot is regular. -/
theorem det_one_by_one (ε : ℚ) : (Matrix.of fun _ _ : Fin 1 => ε).det = ε := by simp

/-- **Both factors `ν` count**: when `Φ` is the scalar `c`, so that `ν` is `c⁻¹`, the series `U±` are
those of `Φ = 1` times `c⁻²`. -/
theorem unknotFactor_algebraMap {c c' : ℚ} (hc : c * c' = 1) (ε : ℤ) :
    unknotFactor (algebraMap ℚ _ c) ε = (c' * c') • unknotFactor 1 ε := by
  have hν : nu (1 : CompletedChordAlgebra ℚ (Fin 3)) = 1 := by
    simpa using nu_algebraMap (R := ℚ) (c := 1) (c' := 1) (one_mul 1)
  have e : openSeries (framedUnknotSeries (algebraMap ℚ _ c) ε) =
      (c' * c') • openSeries (framedUnknotSeries 1 ε) := by
    refine GradedCompletion.ext fun d => ?_
    rw [map_smul]
    simp only [openSeries, component_ofOpenSeries, framedUnknotSeries,
      completedChordsToJacobi_apply, nu_algebraMap hc, hν, one_mul]
    simp only [Algebra.algebraMap_eq_smul_one, one_mul, smul_mul_assoc, smul_smul, map_smul]
  rw [unknotFactor, e, map_smul, gaussianIntegralAlong, gaussianRemainder, mul_smul_comm, map_smul,
    LinearMap.smul_apply, map_smul]
  rfl

/-- A presentation of a cobordism presents every equivalent one, with the same values. -/
theorem IsUnnormalizedLMOValue.of_equivalent {g f : ℕ} {M N : Cobordism g f}
    (h : M.Equivalent N) {Φ : CompletedChordAlgebra ℚ (Fin 3)} {w v : NonAssocWord Unit}
    {z : JacobiSeries ℚ (ArcIndex g f)} (hz : IsUnnormalizedLMOValue Φ w v M z) :
    IsUnnormalizedLMOValue Φ w v N z := by
  obtain ⟨T, ⟨j, hj, hr, hs, hb, hh, ht, hl⟩, rest⟩ := hz
  obtain ⟨F, hF, -⟩ := h
  have hsym : ∀ p, F.symm (N.param p) = M.param p := fun p => by
    rw [← hF p, Homeomorph.symm_apply_apply]
  refine ⟨T, ⟨j.comp (F.symm : C(N.carrier, M.carrier)), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩, rest⟩
  · exact hj.comp F.symm.isEmbedding
  · rw [ContinuousMap.coe_comp, Set.range_comp, ← hr]
    simp [EquivLike.range_eq_univ, Set.image_univ]
  · exact fun p => (congrArg j (hsym _)).trans (hs p)
  · exact fun q q' e => (congrArg j (hsym _)).trans (hb q q' e)
  · exact fun i t θ q e => (congrArg j (hsym _)).trans (hh i t θ q e)
  · have e : (j.comp (F.symm : C(N.carrier, M.carrier))).comp N.top = j.comp M.top :=
      ContinuousMap.ext fun q => congrArg j (hsym _)
    rw [e]; exact ht
  · intro i
    have e : ∀ q, j (F.symm (N.top q)) = j (M.top q) := fun q => congrArg j (hsym _)
    simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, e] using hl i

/-- **The framing enters the degree one term of `U±` with its sign**: from `Φ = 1` to
`Φ = 1 + [t₀₁, t₁₂]` it changes by the theta graph times minus the framing. -/
theorem crossEval_component_one_unknotFactor_sub (ε : ℤ) (hε : ε * ε = 1) :
    DiagramSpace.crossEval ℚ (fun _ => 0)
        (GradedCompletion.component _ 1 (unknotFactor LMOExamples.probe ε)) -
      DiagramSpace.crossEval ℚ (fun _ => 0)
        (GradedCompletion.component _ 1 (unknotFactor 1 ε)) = 6 * ε :=
  LMOExamples.crossEval_unknotIntegral_sub ε hε

/-- **The degree one term of `U±`**: for a group-like `Φ` whose term in degree two is `c` times
`[t₀₁, t₁₂]` it has the value `6 ε (c + 1/48)`, which counts both factors `ν` and the isolated
chords of the framing. -/
theorem crossEval_component_one_unknotFactor (Φ : CompletedChordAlgebra ℚ (Fin 3)) (c : ℚ)
    (hΦ : CompletedChordAlgebra.IsComulSquare ℚ Φ)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (h2 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2 Φ =
      c • (ChordAlgebra.of ℚ (Fin 3) (StrandChord.Diagram.chord 0 1) *
          ChordAlgebra.of ℚ (Fin 3) (StrandChord.Diagram.chord 1 2) -
        ChordAlgebra.of ℚ (Fin 3) (StrandChord.Diagram.chord 1 2) *
          ChordAlgebra.of ℚ (Fin 3) (StrandChord.Diagram.chord 0 1)))
    (ε : ℤ) (hε : ε * ε = 1) :
    DiagramSpace.crossEval ℚ (fun _ => 0)
      (GradedCompletion.component _ 1 (unknotFactor Φ ε)) = 6 * ε * (c + 1 / 48) := by
  obtain ⟨n1, n2⟩ := component_two_nu Φ c h0 h1 h2
  refine LMOExamples.crossEval_unknotIntegral Φ c (isComulSquare_nu h0 hΦ)
    (component_zero_nu Φ h0) n1 (n2.trans ?_) ε hε
  rw [show separatePair = LMOExamples.sidePair from StrandChord.Diagram.ext_chords (by decide),
    show crossedPair = LMOExamples.crossPair from StrandChord.Diagram.ext_chords (by decide),
    neg_smul, ← smul_neg, LMOExamples.crossMinusSide, neg_sub]

/-- **With the degree two term of an associator `U±` have the value `±3/8` in degree one**, and
such a group-like series exists. -/
theorem exists_crossEval_unknotFactor :
    ∃ Φ : CompletedChordAlgebra ℚ (Fin 3), CompletedChordAlgebra.IsComulSquare ℚ Φ ∧
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2 Φ =
        (1 / 24 : ℚ) • LMOExamples.commutatorTerm.1 ∧
      ∀ ε : ℤ, ε * ε = 1 → DiagramSpace.crossEval ℚ (fun _ => 0)
        (GradedCompletion.component _ 1 (unknotFactor Φ ε)) = 3 * ε / 8 := by
  set A := ChordAlgebra.of ℚ (Fin 3) (StrandChord.Diagram.chord 0 1)
  set B := ChordAlgebra.of ℚ (Fin 3) (StrandChord.Diagram.chord 1 2)
  set x : CompletedChordAlgebra ℚ (Fin 3) :=
    GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart ℚ (Fin 3)) 2
      ((1 / 24 : ℚ) • LMOExamples.commutatorTerm) with hx
  have hcomm : LMOExamples.commutatorTerm.1 = A * B - B * A := by
    simp only [LMOExamples.commutatorTerm, A, B, ← map_mul]
  have hc : CompletedChordAlgebra.IsComulSquare ℚ (GradedCompletion.exp x) := by
    refine CompletedChordAlgebra.isComulSquare_exp (by
      rw [hx, GradedCompletion.component_ofHomogeneous, if_neg (by decide)]) fun d => ?_
    rw [hx, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · rw [SetLike.val_smul, map_smul, hcomm, map_sub, ChordAlgebra.comul_mul,
        ChordAlgebra.comul_mul,
        ChordAlgebra.comul_of_chord, ChordAlgebra.comul_of_chord]
      simp only [A, B, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_sub, smul_add]
      abel
    · simp
  have h2 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2
      (GradedCompletion.exp x) = (1 / 24 : ℚ) • LMOExamples.commutatorTerm.1 := by
    have h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 x = 0 := by
      rw [hx, GradedCompletion.component_ofHomogeneous, if_neg (by decide)]
    rw [GradedCompletion.component_two_exp (by
      rw [hx, GradedCompletion.component_ofHomogeneous, if_neg (by decide)]), h1, hx,
      GradedCompletion.component_ofHomogeneous, if_pos rfl]
    simp
  refine ⟨GradedCompletion.exp x, hc, h2, fun ε hε => ?_⟩
  rw [crossEval_component_one_unknotFactor _ (1 / 24) hc (GradedCompletion.component_zero_exp _)
    (by rw [GradedCompletion.component_one_exp, hx, GradedCompletion.component_ofHomogeneous,
      if_neg (by decide)]) (by rw [h2, hcomm]) ε hε]
  ring

/-- **`U₊` is not `U₋`.** -/
theorem unknotFactor_one_ne :
    ∃ Φ : CompletedChordAlgebra ℚ (Fin 3),
      GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1 ∧
        unknotFactor Φ 1 ≠ unknotFactor Φ (-1) :=
  LMOExamples.unknotIntegral_one_ne

/-- **The empty tangle in the cube has the invariant `1`**: its diagram without points gives no
other value, and the round circle with framing zero, having a singular matrix, gives none. -/
theorem isKontsevichLMOValue_cube (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    IsKontsevichLMOValue Φ emptyTangle 1 1 (1 : JacobiSeries ℚ (ArcIndex 0 0)) ∧
      (∀ z, IsSurgeryValue Φ (g := 0) (f := 0) (k := 0) noStrands 0 z ↔ z = 1) ∧
      ∀ z, ¬ IsSurgeryValue Φ (g := 0) (f := 0) (k := 1) circleLink 0 z :=
  ⟨⟨LMOExamples.isHomologyCube_emptyTangle, 0, emptyFramedTangle, 0, noStrands,
    ⟨LMOExamples.isHomologyCube_emptyTangle, LMOExamples.isSurgeryPresentation_emptyTangle⟩, ⟨1, one_pos, fun _ _ i => i.elim0⟩,
    LMOExamples.presents_noStrands, rfl, rfl, (isSurgeryValue_noStrands Φ 1).2 rfl⟩,
    isSurgeryValue_noStrands Φ, not_isSurgeryValue_singular Φ⟩

/-- Without colours to integrate along, every series is Gaussian and is its own integral. -/
theorem gaussianIntegralAlong_of_isEmpty {C E : Type} [Fintype E] [DecidableEq E] [IsEmpty E]
    (L : Matrix E E ℚ) (G : JacobiSeries ℚ (C ⊕ E)) :
    IsGaussianAlong L G ∧ gaussianIntegralAlong L G =
      JacobiSeries.recolour ℚ (Sum.elim id isEmptyElim) G := by
  have hmem : ∀ x : JacobiSeries ℚ (C ⊕ E), x ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) := by
    intro x
    rw [Set.range_eq_empty]
    exact JacobiSeries.mem_substantial.mpr fun _ => DiagramSpace.mem_substantialPart_empty _
  refine ⟨⟨Matrix.IsSymm.ext fun i => isEmptyElim i, hmem _⟩, ?_⟩
  have hG : JacobiSeries.recolour ℚ (Sum.inl ∘ id)
      (JacobiSeries.recolour ℚ (Sum.elim id (isEmptyElim : E → C)) G) * 1 = G := by
    rw [mul_one, JacobiSeries.recolour_recolour_apply]
    convert JacobiSeries.recolour_id_apply G using 3
    funext x
    rcases x with c | e
    exacts [rfl, isEmptyElim e]
  rw [gaussianIntegralAlong, gaussianRemainder, expStruts_of_isEmpty, expStruts_of_isEmpty,
    map_one, map_one, one_mul]
  conv_lhs => rw [← hG, JacobiSeries.pairing_recolour_inl_mul id _ (hmem 1),
    JacobiSeries.pairing_one_one, mul_one]
  rw [JacobiSeries.recolour_recolour_apply]
  exact JacobiSeries.recolour_id_apply _

/-- **A diagram of arcs alone has one value**, the symmetrised series of its Kontsevich integral: no
further `ν` comes onto the arcs. -/
theorem isSurgeryValue_arcs_iff (Φ : CompletedChordAlgebra ℚ (Fin 3)) {g f : ℕ}
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin 0)} (hc : D.closed = fun _ => false)
    (z : JacobiSeries ℚ (ArcIndex g f)) :
    IsSurgeryValue Φ D 0 z ↔ z = JacobiSeries.recolour ℚ (Sum.elim id Fin.elim0)
      (openSeries (completedChordsToJacobi ℚ (fun _ : ArcIndex g f ⊕ Fin 0 => false)
        (D.withNu Φ D.numMinima))) := by
  have hn : (fun x => D.numMinima x + if Sum.isRight x then 1 else 0) = D.numMinima := by
    funext x
    rcases x with x | x
    exacts [by simp, x.elim0]
  have hval (G) (hG : IsSymmetrizedLift D.closed (D.integralNu Φ Sum.isRight) G) :
      JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ (0 : Matrix (Fin 0) (Fin 0) ℤ)) *
        gaussianIntegralAlong ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℚ))
          (ofOpenSeries (ArcIndex g f ⊕ Fin 0) G) =
      JacobiSeries.recolour ℚ (Sum.elim id Fin.elim0)
        (openSeries (completedChordsToJacobi ℚ (fun _ : ArcIndex g f ⊕ Fin 0 => false)
          (D.withNu Φ D.numMinima))) := by
    rw [QTangleDecomposition.integralNu, hn, hc] at hG
    rw [(gaussianIntegralAlong_of_isEmpty _ _).2, SymmetrizedSanity.openSeries_of_lift _ G hG,
      show signatureFactor Φ (0 : Matrix (Fin 0) (Fin 0) ℤ) = 1 by
        simp [signatureFactor, Matrix.posInertia, Matrix.negInertia],
      map_one, one_mul]
    congr 2
  refine ⟨fun ⟨_, G, hG, _, h⟩ => h.trans (hval G hG), fun h => ?_⟩
  obtain ⟨G, hG⟩ := (SymmetrizedSanity.existsUnique_lift_intervals (completedChordsToJacobi ℚ
    (fun _ : ArcIndex g f ⊕ Fin 0 => false) (D.withNu Φ D.numMinima))).exists
  have hG' : IsSymmetrizedLift D.closed (D.integralNu Φ Sum.isRight) G := by
    rw [QTangleDecomposition.integralNu, hn, hc]
    exact hG
  exact ⟨by simp, G, hG', (gaussianIntegralAlong_of_isEmpty _ _).1, h.trans (hval G hG').symm⟩

/-- **The diagram of the unknotted bottom arc has the value `1` and no other**, for every `Φ`: the
strand with a maximum has no `ν`. -/
theorem isSurgeryValue_bottomArc (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (z : JacobiSeries ℚ (ArcIndex 0 1)) :
    IsSurgeryValue Φ LMOExamples.bottomArcDiagram 0 z ↔ z = 1 := by
  rw [isSurgeryValue_arcs_iff Φ rfl, withNu_of_eq_zero LMOExamples.bottomArcDiagram Φ (by decide),
    LMOExamples.compositeValue_eq_one _ Φ (by
      rintro ⟨j, hj⟩
      obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      rfl),
    SymmetrizedSanity.openSeries_of_lift _ (emptySeries _) (isSymmetrizedLift_emptySeries _),
    ofOpenSeries_emptySeries, map_one]

/-- **Without a link the invariant is `χ⁻¹` of the Kontsevich integral**: a diagram of a tangle
with no circles gives the symmetrised series of its integral, in every degree. -/
theorem isKontsevichLMOValue_noLink (Φ : CompletedChordAlgebra ℚ (Fin 3)) {g f : ℕ}
    {T : BottomTopTangle g f} {S : FramedTangleB (g + f) 0}
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin 0)} (hS : IsSurgeryOn S T)
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 0))) S) :
    IsKontsevichLMOValue Φ T D.top D.bottom
      (JacobiSeries.recolour ℚ (Sum.elim id Fin.elim0)
        (openSeries (completedChordsToJacobi ℚ (fun _ : ArcIndex g f ⊕ Fin 0 => false)
          (D.withNu Φ D.numMinima)))) := by
  have hc : D.closed = fun _ : ArcIndex g f ⊕ Fin 0 => false := by
    rw [closed_of_presents hD]
    funext x
    rcases x with x | x
    exacts [rfl, x.elim0]
  exact ⟨SurgerySanity.isHomologyCube_of_noLink hS, 0, S, 0, D,
    ⟨SurgerySanity.isHomologyCube_of_noLink hS, hS⟩, ⟨1, one_pos, fun _ _ i => i.elim0⟩, hD, rfl,
    rfl, (isSurgeryValue_arcs_iff Φ hc _).2 rfl⟩

/-- **The series `χ⁻¹` chosen does not matter**: a diagram with a link has at most one value. -/
theorem isSurgeryValue_unique {Φ : CompletedChordAlgebra ℚ (Fin 3)} {g f k : ℕ}
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {Lk : Matrix (Fin k) (Fin k) ℤ}
    {z z' : JacobiSeries ℚ (ArcIndex g f)} (hc : D.closed = Sum.isRight)
    (h : IsSurgeryValue Φ D Lk z) (h' : IsSurgeryValue Φ D Lk z') : z = z' :=
  h.eq hc h'

/-- **The words are those of the tangle**: two signs above for every top arc, two below for every
bottom arc. -/
theorem length_words_of_isKontsevichLMOValue {Φ : CompletedChordAlgebra ℚ (Fin 3)} {g f : ℕ}
    {T : BottomTopTangle g f}
    {wt wb : NonAssocWord Bool} {z : JacobiSeries ℚ (ArcIndex g f)}
    (h : IsKontsevichLMOValue Φ T wt wb z) :
    (Kontsevich.Level.signList wt).length = 2 * g ∧
      (Kontsevich.Level.signList wb).length = 2 * f := by
  obtain ⟨-, k, S, Lk, D, hS, -, hD, rfl, rfl, -⟩ := h
  obtain ⟨h0, h1⟩ := hD.cutComponents_boundary hS.2
  replace h0 := congrArg List.length h0
  replace h1 := congrArg List.length h1
  rw [QTangleDecomposition.length_cutComponents] at h0 h1
  simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.length_ofFn, List.sum_replicate, smul_eq_mul, QTangle.dirs] at h0 h1
  rw [mul_comm 2 g, mul_comm 2 f]
  refine ⟨by simpa using h0, ?_⟩
  rw [← D.joins] at h1
  simpa using h1

/-- The sign at an end of an arc on the boundary words of a diagram of a surgery presentation:
`+` at the left end and `-` at the right one. -/
theorem sign_endPlace {g f k : ℕ} {B : BottomTopTangle g f} {S : FramedTangleB (g + f) k}
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} (hS : IsSurgeryOn S B)
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S)
    (y : ArcIndex g f) :
    (Kontsevich.Level.signList (if y.isTop then D.top else D.bottom)).getD (endPlace y false).2
        false = !y.isTop ∧
      (Kontsevich.Level.signList (if y.isTop then D.top else D.bottom)).getD (endPlace y true).2
        false = y.isTop := by
  have hcl : D.closed (Sum.inl y) = false := by
    obtain ⟨T, z, hT, -⟩ := hD.exists_endsMatch
    rw [hT.closed]
    rfl
  have hside : ∀ b, (endPlace y b).1 = y.isTop := fun b => by rcases y with j | j <;> rfl
  have hin := hS.hasStandardEnds.entryPlace_eq hD (x := Sum.inl y) rfl
  have hout := hS.hasStandardEnds.exitPlace_eq hD (x := Sum.inl y) rfl
  have hhead := D.head_eq_of_entryPlace hcl
  have hlast := D.last_eq_of_exitPlace hcl
  rw [hin, hside] at hhead
  rw [hout, hside] at hlast
  have h1 := congrArg Prod.fst hin
  have h2 := congrArg Prod.fst hout
  simp only [QTangleDecomposition.entryPlace, hhead, hside, QTangleDecomposition.isUp_boundary] at h1
  simp only [QTangleDecomposition.exitPlace, hlast, hside, QTangleDecomposition.isUp_boundary] at h2
  exact ⟨by simpa using congrArg (! ·) h1, h2⟩

/-- The signs of a word made by `• ↦ (+-)` alternate, beginning with `+`. -/
theorem getD_signList_bulletWord (w : NonAssocWord Unit) :
    (Kontsevich.Level.signList (bulletWord w)).length = 2 * w.length ∧
      ∀ m < 2 * w.length,
        (Kontsevich.Level.signList (bulletWord w)).getD m false = decide (m % 2 = 1) := by
  induction w using WithOne.recOneCoe with
  | one => exact ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | coe t =>
    induction t with
    | ih1 a =>
      refine ⟨rfl, fun m hm => ?_⟩
      change m < 2 at hm
      interval_cases m <;> rfl
    | ih2 x y hx hy =>
      rw [show ((x * y : FreeMagma Unit) : NonAssocWord Unit) = (x : NonAssocWord Unit) * y from rfl,
        map_mul,
        show NonAssocWord.length ((x : NonAssocWord Unit) * (y : NonAssocWord Unit)) =
          NonAssocWord.length (x : NonAssocWord Unit) + NonAssocWord.length (y : NonAssocWord Unit)
          from rfl,
        show Kontsevich.Level.signList (bulletWord x * bulletWord y) =
          Kontsevich.Level.signList (bulletWord x) ++ Kontsevich.Level.signList (bulletWord y) by
          rw [Kontsevich.Level.signList, map_mul]; rfl]
      refine ⟨by rw [List.length_append, hx.1, hy.1]; omega, fun m hm => ?_⟩
      rcases lt_or_ge m (Kontsevich.Level.signList (bulletWord x)).length with h | h
      · rw [List.getD_append _ _ _ _ h]
        exact hx.2 m (by omega)
      · rw [List.getD_append_right _ _ _ _ h, hy.2 _ (by omega)]
        exact decide_eq_decide.2 (by omega)

/-- **The substitution `• ↦ (+-)` is forced by the tangle**: in every diagram that gives a value the
ends of the arcs, which run from left to right above and from right to left below, carry the signs
of `bulletWord`. -/
theorem signList_of_isKontsevichLMOValue {Φ : CompletedChordAlgebra ℚ (Fin 3)} {g f : ℕ}
    {T : BottomTopTangle g f} {wt wb : NonAssocWord Bool} {z : JacobiSeries ℚ (ArcIndex g f)}
    (h : IsKontsevichLMOValue Φ T wt wb z) {w v : NonAssocWord Unit} (hw : w.length = g)
    (hv : v.length = f) :
    Kontsevich.Level.signList wt = Kontsevich.Level.signList (bulletWord w) ∧
      Kontsevich.Level.signList wb = Kontsevich.Level.signList (bulletWord v) := by
  have hlen := length_words_of_isKontsevichLMOValue h
  obtain ⟨-, k, S, Lk, D, hS, -, hD, rfl, rfl, -⟩ := h
  have hex : ∀ (n : ℕ) (m : ℕ) (hm : m < 2 * n),
      pairRank n ⟨m / 2, by omega⟩ (decide (m % 2 = 1)) = m := fun n m hm => by
    rw [pairRank_eq]
    rcases Nat.mod_two_eq_zero_or_one m with e | e <;> simp [e] <;> omega
  have ext : ∀ {l : List Bool} {u : NonAssocWord Unit}, l.length = 2 * u.length →
      (∀ m < 2 * u.length, l.getD m false = decide (m % 2 = 1)) →
      l = Kontsevich.Level.signList (bulletWord u) := fun {l u} hl hlm => by
    refine List.ext_getElem (hl.trans (getD_signList_bulletWord u).1.symm) fun m h1 h2 => ?_
    rw [← List.getD_eq_getElem _ false h1, ← List.getD_eq_getElem _ false h2, hlm m (hl ▸ h1),
      (getD_signList_bulletWord u).2 m (hl ▸ h1)]
  refine ⟨ext (hlen.1.trans (by rw [hw])) fun m hm => ?_,
    ext (hlen.2.trans (by rw [hv])) fun m hm => ?_⟩
  · obtain ⟨h1, h2⟩ := sign_endPlace hS.2 hD (Sum.inl ⟨m / 2, by omega⟩)
    have hm' := hex g m (by omega)
    rcases Nat.mod_two_eq_zero_or_one m with e | e <;>
      simp only [e, decide_true, decide_false, zero_ne_one] at hm' ⊢ <;>
      simp only [endPlace, ArcIndex.isTop, hm', if_true, Bool.not_true] at h1 h2 <;>
      assumption
  · obtain ⟨h1, h2⟩ := sign_endPlace hS.2 hD (Sum.inr ⟨m / 2, by omega⟩)
    have hm' := hex f m (by omega)
    rcases Nat.mod_two_eq_zero_or_one m with e | e <;>
      simp only [e, decide_true, decide_false, zero_ne_one] at hm' ⊢ <;>
      simp only [endPlace, ArcIndex.isTop, hm', Bool.false_eq_true, if_false, Bool.not_true,
        Bool.not_false] at h1 h2 <;>
      assumption

/-- **The words `(-+)` give no value on the bottom arc**: the wrong order of signs fails. -/
theorem not_isKontsevichLMOValue_reversed (Φ : CompletedChordAlgebra ℚ (Fin 3))
    {T : BottomTopTangle 0 1} (z : JacobiSeries ℚ (ArcIndex 0 1)) :
    ¬ IsKontsevichLMOValue Φ T 1 (.of true * .of false) z := fun h =>
  absurd (signList_of_isKontsevichLMOValue h (w := 1) (v := NonAssocWord.of ()) rfl rfl).2
    (by decide)

/-- **Every value is group-like**, for an associator that is group-like. -/
theorem isGroupLike_of_isKontsevichLMOValue {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {g f : ℕ} {T : BottomTopTangle g f}
    {wt wb : NonAssocWord Bool} {z : JacobiSeries ℚ (ArcIndex g f)}
    (h : IsKontsevichLMOValue Φ T wt wb z) : JacobiSeries.IsGroupLike z := by
  obtain ⟨-, k, S, Lk, D, -, -, hD, -, -, hu⟩ := h
  exact isGroupLike_of_isSurgeryValue hA hG (closed_of_presents hD) hu

/-- **Diagrams side by side multiply**: a diagram whose series is the product of those of two
diagrams moved to separate components has the product of their values. -/
theorem isSurgeryValue_tensor {Φ : CompletedChordAlgebra ℚ (Fin 3)} {g f k g' f' k' : ℕ}
    {A : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    {B : QTangleDecomposition (ArcIndex g' f' ⊕ Fin k')}
    {D : QTangleDecomposition (ArcIndex (g + g') (f + f') ⊕ Fin (k + k'))}
    {M : Matrix (Fin k) (Fin k) ℤ} {M' : Matrix (Fin k') (Fin k') ℤ}
    {z : JacobiSeries ℚ (ArcIndex g f)} {z' : JacobiSeries ℚ (ArcIndex g' f')}
    (hA : IsSurgeryValue Φ A M z) (hB : IsSurgeryValue Φ B M' z')
    (hcl : ∀ w, D.closed (sideComponents g f k g' f' k' w) = Sum.elim A.closed B.closed w)
    (hval : D.integralNu Φ Sum.isRight = completedChordsToJacobi ℚ D.closed
      (CompletedChordAlgebra.pull ℚ (fun x => ((sideComponents g f k g' f' k').symm x).getLeft?)
          (A.withNu Φ fun y => A.numMinima y + if y.isRight then 1 else 0) *
        CompletedChordAlgebra.pull ℚ (fun x => ((sideComponents g f k g' f' k').symm x).getRight?)
          (B.withNu Φ fun y => B.numMinima y + if y.isRight then 1 else 0))) :
    IsSurgeryValue Φ D ((Matrix.fromBlocks M 0 0 M').reindex finSumFinEquiv finSumFinEquiv)
      (JacobiSeries.recolour ℚ (Sum.map (Fin.castAdd g') (Fin.castAdd f')) z *
        JacobiSeries.recolour ℚ (Sum.map (Fin.natAdd g) (Fin.natAdd f)) z') :=
  hA.tensor hB hcl hval

/-- **The order of the signs is that of the cap**: a maximum run through from right to left, as a
bottom arc is, has the word of `•` below. -/
theorem bulletWord_capArc : QTangleExamples.capArc.bottom = bulletWord (NonAssocWord.of ()) :=
  rfl

/-- **The cube with no handles has the value `1`.** -/
theorem isUnnormalizedLMOValue_cube (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    IsUnnormalizedLMOValue Φ 1 1 cubeCobordism (1 : JacobiSeries ℚ (ArcIndex 0 0)) :=
  ⟨emptyTangle, BottomTopTanglePresentsSanity.emptyTangle_presents, (isKontsevichLMOValue_cube Φ).1⟩

/-- **The unknotted bottom arc in the cube has the invariant `1`**, with the word `(+-)` below. -/
theorem isKontsevichLMOValue_bottomArc (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    IsKontsevichLMOValue Φ (twistedBottomTangle 0) 1 (.of false * .of true)
      (1 : JacobiSeries ℚ (ArcIndex 0 1)) :=
  ⟨SurgerySanity.isHomologyCube_of_noLink (SurgerySanity.arc_isSurgeryPresentation 0).2, 0, _, 0,
    LMOExamples.bottomArcDiagram, SurgerySanity.arc_isSurgeryPresentation 0,
    ⟨1, one_pos, fun _ _ i => i.elim0⟩, LMOExamples.presents_bottomArc, rfl, rfl,
    (isSurgeryValue_bottomArc Φ 1).2 rfl⟩

/-- **The trivial cobordism from `F_0` to `F_1`, the unknotted bottom arc, has the value `1`**,
with the empty word above and one letter below. -/
theorem isUnnormalizedLMOValue_bottomArc (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    ∃ M : Cobordism 0 1, (twistedBottomTangle 0).Presents M ∧
      IsUnnormalizedLMOValue Φ 1 (NonAssocWord.of ()) M (1 : JacobiSeries ℚ (ArcIndex 0 1)) := by
  obtain ⟨M, hM⟩ := BottomTopTanglePresentsSanity.exists_presents_twisted 0
  exact ⟨M, hM, twistedBottomTangle 0, hM, isKontsevichLMOValue_bottomArc Φ⟩

/-- **Without handles only homology cubes have values.** -/
theorem isHomologyCube_of_isUnnormalizedLMOValue {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    {w v : NonAssocWord Unit} {M : Cobordism 0 0} {z : JacobiSeries ℚ (ArcIndex 0 0)}
    (h : IsUnnormalizedLMOValue Φ w v M z) : M.IsHomologyCube := by
  obtain ⟨T, hM, hT, -⟩ := h
  obtain ⟨e⟩ := BottomTopTanglePresentsSanity.presents_carrier hM
  exact (AlgebraicTopology.hasHomologyOfPoint_congr ℤ (e.trans ((Homeomorph.setCongr
    (show T.exterior = Set.univ by simp [BottomTopTangle.exterior])).trans
      (Homeomorph.Set.univ _)))).2 hT

/-- **A cobordism that is no homology cube has no value.** -/
theorem exists_not_isUnnormalizedLMOValue (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    ∃ M : Cobordism 0 0, ∀ w v z, ¬ IsUnnormalizedLMOValue Φ w v M z := by
  obtain ⟨B, hB⟩ := exists_not_isHomologyCube
  exact ⟨B, fun w v z h => hB (isHomologyCube_of_isUnnormalizedLMOValue h)⟩

section Kink

open Relations CompositeKernel
open StrandChord.CompletedChordAlgebra (pull glue rMatrix IsComulSquare)

/-- The circle with one crossing. -/
def kinkLink (b : Bool) : QTangleDecomposition (ArcIndex 0 0 ⊕ Fin 1) where
  levels := [⟨.cap (.of ()) 0 (hi := by decide), 1, .of true * .of false, rfl, rfl, by decide⟩,
    ⟨.crossing b (.of ()) 0 (hi := by decide), .of true * .of false, .of false * .of true, rfl, rfl,
      by revert b; decide⟩,
    ⟨.cup (.of ()) 0 (hi := by decide), .of false * .of true, 1, rfl, rfl, by decide⟩]
  top := 1
  bottom := 1
  joins := rfl
  closed := fun _ => true
  walk := fun _ => [(1, 1), (2, 0), (2, 1), (1, 0)]
  walk_nodup := by cases b <;> decide
  covers := by cases b <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by decide
  walk_arc := fun _ h => absurd h (by decide)
  walk_circle := by cases b <;> decide
  walk_start := by cases b <;> decide

/-- Its writhe: the crossing `b` joins strands of opposite directions. -/
def kinkSign (b : Bool) : ℤ := if b then -1 else 1

/-- Its composite is one crossing, read on the two strands through it. -/
theorem compositeValue_kinkLink (Φ : CompletedChordAlgebra ℚ (Fin 3)) (b : Bool) :
    (kinkLink b).compositeValue Φ =
      glue ℚ ![((Sum.inr 0 : ArcIndex 0 0 ⊕ Fin 1), 1), (Sum.inr 0, 0)] ![false, true]
        (if b then rMatrix ℚ (0 : Fin 2) 1 else (rMatrix ℚ (0 : Fin 2) 1)⁻¹).val := by
  obtain ⟨D, hD⟩ : ∃ D, D = kinkLink b := ⟨_, rfl⟩
  rw [← hD]
  obtain ⟨t, ht0⟩ : ∃ t, t = thread ([[], [(0 : Fin 2), 1], [1, 0], []] : List (List (Fin 2))) :=
    ⟨_, rfl⟩
  have ht : D.IsThreading t ![((Sum.inr 0 : ArcIndex 0 0 ⊕ Fin 1), 1), (Sum.inr 0, 0)]
      ![false, true] := by
    subst hD ht0
    cases b <;> exact ⟨by decide, by decide, by decide, by decide⟩
  rw [ht.compositeValue_eq (by decide) Φ]
  refine congrArg _ ?_
  subst hD ht0
  refine (show _ = pull ℚ _ 1 * (pull ℚ _ _ * (pull ℚ _ 1 * 1)) from rfl).trans ?_
  rw [map_one, map_one, one_mul, mul_one, mul_one]
  refine pull_value_crossing Φ (pos := b) (show 0 + 1 < 2 by decide) _ (a := 0) (b := 1) ?_ ?_
  all_goals cases b <;> decide

/-- The components: the one circle. -/
def onlyCircle : Fin 1 ⊕ Fin 0 ≃ ArcIndex 0 0 ⊕ Fin 1 :=
  (Equiv.sumEmpty (Fin 1) (Fin 0)).trans (Equiv.emptySum (ArcIndex 0 0) (Fin 1)).symm

/-- Its composite is the exponential of half the isolated chord, with the sign of the writhe. -/
theorem compositeValue_kinkLink_exp (Φ : CompletedChordAlgebra ℚ (Fin 3)) (b : Bool) :
    (kinkLink b).compositeValue Φ = pull ℚ (fun x => (onlyCircle.symm x).getLeft?)
      (GradedCompletion.exp ((kinkSign b : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0)) := by
  rw [compositeValue_kinkLink]
  have h := capGlue_rMatrix (R := ℚ) b
  have hcup : ∀ G : CompletedChordAlgebra ℚ (Fin 2),
      CompletedChordAlgebra.glue ℚ ![((0 : Fin 1), 1), (0, 0)] ![false, true] G =
        CompletedChordAlgebra.capGlue ℚ G := fun G => GradedCompletion.ext fun d => by
    rw [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_capGlue,
      ← ChordAlgebra.cupGlue_eq_capGlue]
    rfl
  have hexp : GradedCompletion.exp
      ((kinkSign b : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0) =
      (if b then (rMatrix ℚ (0 : Fin 1) 0)⁻¹ else rMatrix ℚ (0 : Fin 1) 0).val := by
    cases b <;> simp [kinkSign, CompletedChordAlgebra.rMatrix]
  rw [hexp, ← h, ← hcup, CompletedChordAlgebra.pull_glue_of_injective
      (e := fun _ : Fin 1 => (Sum.inr 0 : ArcIndex 0 0 ⊕ Fin 1)) (by decide) (by decide)]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- The circle with one crossing carries the series of the framed unknot. -/
theorem withNu_kinkLink (Φ : CompletedChordAlgebra ℚ (Fin 3)) (b : Bool) :
    (kinkLink b).withNu Φ (fun x => (kinkLink b).numMinima x + if Sum.isRight x then 1 else 0) =
      pull ℚ (fun x => (onlyCircle.symm x).getLeft?)
        (nu Φ * (nu Φ * GradedCompletion.exp
          ((kinkSign b : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0))) := by
  have hm : (kinkLink b).numMinima (Sum.inr 0) = 1 := by cases b <;> decide
  have hl : (Finset.univ : Finset (ArcIndex 0 0 ⊕ Fin 1)).toList = [Sum.inr 0] := by
    rw [show (Finset.univ : Finset (ArcIndex 0 0 ⊕ Fin 1)) = {Sum.inr 0} by decide,
      Finset.toList_singleton]
  rw [QTangleDecomposition.withNu, hl, List.map_singleton, List.prod_singleton, hm,
    compositeValue_kinkLink_exp, ← mul_assoc, map_mul]
  refine congrArg (· * _) ?_
  rw [QTangleDecomposition.onComponent, ← pow_two,
    show (fun y : ArcIndex 0 0 ⊕ Fin 1 => if y = Sum.inr 0 then some (0 : Fin 1) else none) =
      fun x => (onlyCircle.symm x).getLeft? from funext fun x => by
        rcases x with x | x
        · exact isEmptyElim x
        · obtain rfl : x = 0 := Subsingleton.elim _ _
          rfl]
  rfl

/-- **The series under the integral of `U±` is that of a framed unknot with one more `ν`**: the
diagram of the circle with one crossing, counted once more with `ν`, carries the chords of
`framedUnknotSeries` on its circle. -/
theorem framedUnknotSeries_kinkLink (Φ : CompletedChordAlgebra ℚ (Fin 3)) (b : Bool) :
    ∃ a : CompletedChordAlgebra ℚ (Fin 1),
      (kinkLink b).withNu Φ
          (fun x => (kinkLink b).numMinima x + if Sum.isRight x then 1 else 0) =
        pull ℚ (fun x => (onlyCircle.symm x).getLeft?) a ∧
      framedUnknotSeries Φ (kinkSign b) = completedChordsToJacobi ℚ (fun _ => false) a :=
  ⟨_, withNu_kinkLink Φ b, rfl⟩

/-- **A circle with one crossing and framing `±1` has the value `1`**: its integral is `U±`. -/
theorem isSurgeryValue_kinkLink {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hG : IsGroupLike Φ)
    (hone : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0) (b : Bool) (z : JacobiSeries ℚ (ArcIndex 0 0)) :
    IsSurgeryValue Φ (g := 0) (f := 0) (k := 1) (kinkLink b) !![kinkSign b] z ↔ z = 1 := by
  have h0 := hG.component_zero
  have hn := isComulSquare_nu h0 hG.comul_component
  set a := nu Φ * (nu Φ * GradedCompletion.exp
    ((kinkSign b : ℚ) • CompletedChordAlgebra.halfChord ℚ (0 : Fin 1) 0))
  have ha : IsComulSquare ℚ a := hn.mul (hn.mul (by
    unfold CompletedChordAlgebra.halfChord
    rw [smul_smul]
    exact CompletedChordAlgebra.isComulSquare_exp_smul_chord _ _ _))
  have hmap : (!![kinkSign b]).map ((↑) : ℤ → ℚ) =
      Matrix.of fun _ _ : Fin 1 => (kinkSign b : ℚ) := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hsig : signatureFactor Φ !![kinkSign b] = Ring.inverse (unknotFactor Φ (kinkSign b)) := by
    cases b
    exacts [(signatureFactor_unknot Φ).1, (signatureFactor_unknot Φ).2]
  have hH := isSymmetrizedLift_emptySeries (X := Fin 0) fun _ => false
  have hK := isSymmetrizedLift_renamed_sideSeries onlyCircle (closedX := (kinkLink b).closed)
    (closedY := fun _ => true) (closedZ := fun _ => false)
    (by rintro (x | x); exacts [rfl, x.elim0]) (isSymmetrizedLift_canonicalLift _ a) hH
  rw [map_one, mul_one, ← withNu_kinkLink Φ b] at hK
  set K := joinPlainSeries (isJoining_embedPieces onlyCircle)
    (sideSeries (canonicalLift a) (emptySeries (Fin 0)))
  have hK' : ofOpenSeries (ArcIndex 0 0 ⊕ Fin 1) K =
      JacobiSeries.recolour ℚ (Sum.map Empty.elim id)
        (JacobiSeries.recolour ℚ (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
          (openSeries (completedChordsToJacobi ℚ (fun _ : Fin 1 => false) a))) := by
    rw [ofOpenSeries_joinPlainSeries_embedPieces onlyCircle.injective, ofOpenSeries_sideSeries,
      ofOpenSeries_emptySeries, map_one, mul_one, JacobiSeries.recolour_recolour_apply,
      JacobiSeries.recolour_recolour_apply]
    exact congrArg (fun u => JacobiSeries.recolour ℚ u _) (funext fun x => by
      obtain rfl : x = 0 := Subsingleton.elim _ _
      rfl)
  have h1 : ∀ x y, TangleSpace.chordCount ℚ (skeletonKinds fun _ : Fin 1 => false) x y
      ((completedChordsToJacobi ℚ (fun _ : Fin 1 => false) a).1 1) =
        (if x = y then (1 / 2 : ℚ) else 1) * (Matrix.of fun _ _ : Fin 1 => (kinkSign b : ℚ)) x y := by
    intro x y
    obtain rfl : x = 0 := Subsingleton.elim _ _
    obtain rfl : y = 0 := Subsingleton.elim _ _
    rw [show a = _ from rfl]
    have := component_one_framedUnknotSeries Φ h0 hone (kinkSign b)
    rw [show (completedChordsToJacobi ℚ (fun _ : Fin 1 => false) a).1 1 =
      (framedUnknotSeries Φ (kinkSign b)).1 1 from rfl, this, map_smul, TangleSpace.chordCount_of,
      if_pos rfl, if_pos ⟨rfl, funext fun x => by
        change (sortByHeight _ x).length = _
        unfold sortByHeight
        rw [List.length_mergeSort, Finset.length_toList]
        revert x
        decide⟩]
    simp [div_eq_inv_mul]
  have hg : IsGaussianAlong (Matrix.of fun _ _ : Fin 1 => (kinkSign b : ℚ))
      (JacobiSeries.recolour ℚ (Sum.inr : Fin 1 → Empty ⊕ Fin 1)
        (openSeries (completedChordsToJacobi ℚ (fun _ : Fin 1 => false) a))) :=
    isGaussianAlong_canonicalLift ha (by ext i j; rfl) (fun _ => false) h1
  have hval : IsSurgeryValue Φ (g := 0) (f := 0) (k := 1) (kinkLink b) !![kinkSign b] 1 := by
    refine ⟨by rw [hmap]; cases b <;> simp [kinkSign], K, hK, ?_, ?_⟩
    · rw [hmap, hK']
      exact IsGaussianAlong.recolour _ (Equiv.refl _)
        (by rw [Equiv.coe_refl, Matrix.submatrix_id_id]; exact hg)
    · rw [hmap, hK', hsig]
      have := gaussianIntegralAlong_recolour (L := Matrix.of fun _ _ : Fin 1 => (kinkSign b : ℚ))
        (Empty.elim : Empty → ArcIndex 0 0) (Equiv.refl (Fin 1))
        (by rw [Equiv.coe_refl, Matrix.submatrix_id_id]; exact hg)
      rw [Equiv.coe_refl, Matrix.submatrix_id_id] at this
      erw [this, ← map_mul, Ring.inverse_mul_cancel _ (component_zero_unknotFactor Φ h0 _).2, map_one]
  refine ⟨fun h => IsSurgeryValue.eq ?_ h hval, fun h => h ▸ hval⟩
  funext x
  rcases x with x | x
  exacts [isEmptyElim x, rfl]

end Kink

section Presentations

open scoped Matrix
open TangleB (RibbonCat FramedHom)
open Autonomous.WordCat (Slab IsPath)

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} {g f : ℕ}

/-- **The circle with one crossing presents the ring with framing `±1`**: the crossing is a curl on
the round circle. -/
theorem presents_kinkLink (b : Bool) :
    (kinkLink b).Presents (presentationComponents 0 0 1)
      (FramedTangleB.twistedRing (kinkSign b)) := by
  obtain ⟨T, T₁, hb, hDr, hR, F, hF, h0, h1⟩ := PresentsSanity.presents_circle
  obtain ⟨lo, hi, M, hlo, hhi, hbot, htop, hnd, hM, hW, hsum⟩ :=
    exists_kinked_marks hDr (p := fun _ => some (1, 0))
      (fun _ _ e => Option.some.inj e ▸ List.mem_cons_self) fun _ => kinkSign b
  obtain ⟨T', hb', hv, hiso, hkeep⟩ := exists_verticalEnds hb hlo hhi hbot htop
  set n := curlShift (Equiv.emptySum (Fin 0) (Fin 1)).symm (fun _ => some (1, 0))
    fun _ => kinkSign b
  obtain ⟨G, hG⟩ := IsShifted.exists T' n
  obtain ⟨G₀, hG₀⟩ := IsShifted.exists T n
  set W := kinkedWord QTangleExamples.circle (fun _ => some (1, 0)) fun _ => kinkSign b with hWdef
  have hWG : G.toTangleB.IsWordIn 0 G.width 0 G.height M W := by
    rw [congrArg TangleB.width hG.toTangle, congrArg TangleB.height hG.toTangle, hG.toTangle]
    exact hkeep M _ hM hW
  obtain ⟨hfn, hsl⟩ := TangleB.boardNumber_of_isBlackboard hb'
  have hc : (FramedHom.stacking.wordClass _ hWG.isPath_botWord_topWord).IsClassOf G := by
    refine FramedHom.Stacking.isClassOf_wordClass FramedHom.stacking (hG.toTangle ▸ hv) hnd
      (fun m hm => ?_) hWG (fun i => i.elim0) (fun j => ?_) _
    · obtain ⟨ws', hmk, -⟩ := hW.exists_isMarkAt hm
        ⟨hlo.le.trans (hM m hm).1, (hM m hm).2.trans hhi.le⟩
      exact hmk.2.1
    · rw [hG.toTangle, hG.selfLinking, hsum, hsl]
  have hH : IsShifted (FramedTangleB.twistedRing 0) n
      (FramedTangleB.twistedRing (kinkSign b)) := by
    refine ⟨rfl, fun i => i.elim0, fun j => ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [FramedTangleB.selfLinking_twistedRing, FramedTangleB.selfLinking_twistedRing]
    simp [n, curlShift]
  have hi' : G.FreeEndIsotopic (FramedTangleB.twistedRing (kinkSign b)) :=
    (hiso _ G₀ G hG₀ hG).symm.trans (hG₀.freeEndIsotopic_of_chain hR hF h0 h1 hH)
  have hS : SameHom [] [] W (kinkLink b).slabWord := by
    have e := (SameHom.refl (v := []) (w := [true, false])
      (W := [⟨[], Autonomous.WordCat.Gen.cup (S := RibbonCat.sig) true, []⟩])
      ⟨rfl, rfl⟩).append (sameHom_kinkCap true (a := kinkSign b) (by cases b <;> decide))
    have e1 : [⟨[], Autonomous.WordCat.Gen.cup (S := RibbonCat.sig) true, []⟩] ++
        (TangleB.twistSlabs (kinkSign b) true [] [!true] ++
          [⟨[], Autonomous.WordCat.Gen.cap (S := RibbonCat.sig) (!true), []⟩]) = W := by
      rw [hWdef]
      simp [kinkedWord, cutWord, QTangleExamples.circle, List.range_succ, QTangle.dirs, levelSlab,
        Kontsevich.Level.signList, NonAssocWord.toFreeMonoid_of]
    have e2 : [⟨[], Autonomous.WordCat.Gen.cup (S := RibbonCat.sig) true, []⟩] ++
        kinkCap true (kinkSign b) = (kinkLink b).slabWord := by
      cases b <;> rfl
    rwa [e1, e2] at e
  have hcl : (FramedHom.stacking.wordClass W hS.left).IsClassOf
      (FramedTangleB.twistedRing (kinkSign b)) := by
    obtain ⟨hb0, ht0⟩ := isPath_unique (by
      rw [hWdef]; simp [kinkedWord, cutWord, QTangleExamples.circle, List.range_succ, levelSlab]) hS.left
        hWG.isPath_botWord_topWord
    have hcast : ∀ {v w : List Bool}, v = G.botWord → w = G.topWord →
        ∀ h : IsPath v W w, (FramedHom.stacking.wordClass _ h).IsClassOf G := by
      rintro v w rfl rfl h
      exact hc
    exact (hcast hb0 ht0 hS.left).of_freeEndIsotopic hi'
  obtain ⟨π, hπ⟩ := exists_renamed_presents_of_isClassOf (f := RibbonCat.ofWord W hS.left)
    (E := kinkLink b) (h := hS.right) (hS.eq hS.left hS.right).symm rfl rfl
    (by rw [FramedHom.Stacking.real_ofWord]; exact hcl)
  rwa [show π = presentationComponents 0 0 1 from Equiv.ext fun x => by
    rcases π x with i | i
    · exact i.elim0
    · rcases presentationComponents 0 0 1 x with j | j
      · exact j.elim0
      · rw [Subsingleton.elim i j]] at hπ

/-- **`Z([-1,1]³, γ) = Z(γ)` on a presentation with a link**: every diagram, with empty words, of
the ring with framing `±1`, surgery on which gives back the cube, has the value `1` and no
other: the integral over the ring is `U±`, which the signature takes off. -/
theorem isSurgeryValue_ring (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) (b : Bool)
    {D : QTangleDecomposition (ArcIndex 0 0 ⊕ Fin 1)}
    (hD : D.Presents (presentationComponents 0 0 1) (FramedTangleB.twistedRing (kinkSign b)))
    (ht : D.top = 1) (hb : D.bottom = 1) (z : JacobiSeries ℚ (ArcIndex 0 0)) :
    IsSurgeryValue Φ D !![kinkSign b] z ↔ z = 1 := by
  have hK := presents_kinkLink b
  have hc : D.closed = (kinkLink b).closed := funext fun x => by
    rw [hD.closed_eq, hK.closed_eq]
  have he := hK.completedChordsToJacobi_withNu_eq hA hG hD ht.symm hb.symm
    fun x => if Sum.isRight x then 1 else 0
  rw [← isSurgeryValue_kinkLink hG (component_one_of_isAssociator hA) b z]
  refine ⟨fun h => h.of_eq hc.symm ?_, fun h => h.of_eq hc he⟩
  rw [hc]
  exact he.symm

/-- **A surgery presentation with a link gives the value of the cube**: the ring with framing one
presents the empty tangle in the cube, and the invariant computed from it is `1`. -/
theorem exists_isKontsevichLMOValue_presentation (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) :
    ∃ D : QTangleDecomposition (ArcIndex 0 0 ⊕ Fin 1),
      D.Presents (presentationComponents 0 0 1) (FramedTangleB.twistedRing 1) ∧
      IsSurgeryPresentation (g := 0) (f := 0) (FramedTangleB.twistedRing 1) emptyTangle ∧
      IsKontsevichLMOValue Φ emptyTangle D.top D.bottom 1 ∧
      ∀ z, IsSurgeryValue Φ D !![1] z ↔ z = 1 :=
  ⟨kinkLink false, presents_kinkLink false, SurgerySanity.ring_one_isSurgeryPresentation,
    ⟨LMOExamples.isHomologyCube_emptyTangle, 1, _, _, _,
      SurgerySanity.ring_one_isSurgeryPresentation,
      (SurgerySanity.twistedRing_isCircleLinkingMatrix_iff 1 _).2 rfl, presents_kinkLink false,
      rfl, rfl, (isSurgeryValue_ring hA hG false (presents_kinkLink false) rfl rfl 1).2 rfl⟩,
    isSurgeryValue_ring hA hG false (presents_kinkLink false) rfl rfl⟩

/-- **A nontrivial value**: the bottom arc with framing `n` gives a cobordism from `F_0` to `F_1`
whose value has the struts `exp (n/2 (1⁻—1⁻))`. -/
theorem exists_isUnnormalizedLMOValue_twistedArc (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (n : ℤ) :
    ∃ (M : Cobordism 0 1) (z : JacobiSeries ℚ (ArcIndex 0 1)),
      (twistedBottomTangle n).Presents M ∧
      IsUnnormalizedLMOValue Φ 1 (NonAssocWord.of ()) M z ∧
      JacobiSeries.sPart ℚ _ z =
        JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • Matrix.of fun _ _ => (n : ℚ)) := by
  have hP := SurgerySanity.arc_isSurgeryPresentation n
  obtain ⟨D, hD, ht, hb⟩ := QTangleDecomposition.exists_presents_boundary hP.2 1 (NonAssocWord.of ())
    rfl rfl
  have hLk : IsCircleLinkingMatrix (twistedArcTangle n) (0 : Matrix (Fin 0) (Fin 0) ℤ) :=
    ⟨1, one_pos, fun _ _ i => i.elim0⟩
  obtain ⟨U, C, hU, h1, hW⟩ := readsLinking hA hG _ _ _ D hP.2 hLk hD
  have hcube := hP.1
  have hW' := hW _ hcube (by simp) (LinkingMatrixSanity.twistedBottomTangle_isLinkingMatrix n).2
  have h1' : ∀ a b, _ = (if a = b then (1 / 2 : ℚ) else 1) *
      Matrix.fromBlocks (U.map ((↑) : ℤ → ℚ)) (C.map (↑)) (C.map (↑))ᵀ
        ((0 : Matrix (Fin 0) (Fin 0) ℤ).map (↑)) a b := fun a b => (h1 a b).trans (by
      rcases a with a | a <;> rcases b with b | b <;>
        first | exact a.elim0 | exact b.elim0 | rfl)
  obtain ⟨u, hu⟩ := exists_isSurgeryValue hG (hU.map ((↑) : ℤ → ℚ))
    (Matrix.IsSymm.ext fun i => i.elim0) (C := C.map (↑)) (by simp) h1' (fun i => i.elim0)
  obtain ⟨M, hM⟩ := BottomTopTangle.exists_presents (twistedBottomTangle n)
  refine ⟨M, u.1, hM, ⟨_, hM, hcube, 0, _, 0, D, hP, hLk, hD, ht, hb, hu⟩, ?_⟩
  exact sPart_of_isSurgeryValue hG (closed_of_presents hD) (hU.map _)
    (Matrix.IsSymm.ext fun i => i.elim0) h1'
    (hW'.symm.trans (by ext a b; rfl)) hu

/-- A matrix of the circles read off the chords in degree one is symmetric. -/
theorem isSymm_of_reads (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {k : ℕ}
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {Lk : Matrix (Fin k) (Fin k) ℤ}
    (h : ∀ a b, TangleSpace.chordCount ℚ (skeletonKinds D.closed) (.inr a) (.inr b)
        ((D.integralNu Φ Sum.isRight).1 1) =
      (if (Sum.inr a : ArcIndex g f ⊕ Fin k) = Sum.inr b then (1 / 2 : ℚ) else 1) *
        ((Lk a b : ℤ) : ℚ)) : Lk.IsSymm := Matrix.IsSymm.ext fun i j => by
  have e := fun a b => (D.chordCount_integralNu hA hG Sum.isRight (.inr a) (.inr b)).symm.trans
    (h a b)
  have e1 := e i j
  have e2 := e j i
  rw [D.writhe_symm (.inr i) (.inr j), e2] at e1
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simpa [hij, Ne.symm hij] using e1

/-- **The struts of every value are half the linking numbers of the tangle**, whatever surgery
presentation and diagram it is computed from. -/
theorem sPart_of_isKontsevichLMOValue (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {T : BottomTopTangle g f} {wt wb : NonAssocWord Bool} {z : JacobiSeries ℚ (ArcIndex g f)}
    (h : IsKontsevichLMOValue Φ T wt wb z) {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (hL : T.IsLinkingMatrix L) :
    JacobiSeries.sPart ℚ _ z =
      JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map ((↑) : ℤ → ℚ)) := by
  obtain ⟨hcube, k, S, Lk, D, hS, hLk, hD, -, -, hu⟩ := h
  obtain ⟨U, C, hU, h1, hW⟩ := readsLinking hA hG _ _ _ D hS.2 hLk hD
  have hdet : Lk.det ≠ 0 := fun e => hu.1 (by
    rw [show Lk.map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Lk from rfl, ← RingHom.map_det,
      e, map_zero])
  have h1' : ∀ a b, _ = (if a = b then (1 / 2 : ℚ) else 1) *
      Matrix.fromBlocks (U.map ((↑) : ℤ → ℚ)) (C.map (↑)) (C.map (↑))ᵀ (Lk.map (↑)) a b :=
    fun a b => (h1 a b).trans (by rcases a with a | a <;> rcases b with b | b <;> rfl)
  exact sPart_of_isSurgeryValue hG (closed_of_presents hD) (hU.map _)
    (isSymm_of_reads hA hG fun a b => h1 (.inr a) (.inr b)) h1' (hW L hcube hdet hL).symm hu

/-- **Tensor products go to products**: values of two Lagrangian cobordisms computed from tangles
presenting them multiply to a value of their tensor product, with the words side by side. -/
theorem exists_isKontsevichLMOValue_tensor {h k : ℕ} {M : Cobordism g f} {N : Cobordism h k}
    (hM : M.IsLagrangian) (hN : N.IsLagrangian) {T : BottomTopTangle g f}
    {T' : BottomTopTangle h k} (hT : T.Presents M) (hT' : T'.Presents N)
    {w v w' v' : NonAssocWord Unit} {x : TsA ℚ g f} {y : TsA ℚ h k}
    (hx : IsKontsevichLMOValue Φ T (bulletWord w) (bulletWord v) x.1)
    (hy : IsKontsevichLMOValue Φ T' (bulletWord w') (bulletWord v') y.1) :
    ∃ (P : Cobordism (g + h) (f + k)) (R : BottomTopTangle (g + h) (f + k)),
      Quot.mk _ P = CobordismClass.tensor (Quot.mk _ M) (Quot.mk _ N) ∧ R.Presents P ∧
      IsKontsevichLMOValue Φ R (bulletWord w * bulletWord w') (bulletWord v * bulletWord v')
        (TsA.tensor x y).1 := by
  obtain ⟨P, hP, R, hR, hz⟩ :=
    IsUnnormalizedLMOValue.tensor hM hN ⟨T, hT, hx⟩ ⟨T', hT', hy⟩
  exact ⟨P, R, hP, hR, by rwa [← map_mul, ← map_mul]⟩

/-- **The invariant of the source**: for a Lagrangian cobordism with words of its two genera every
presentation with an invertible linking matrix gives a top-substantial value, with the struts of
half the linking matrix of the cobordism. -/
theorem exists_isUnnormalizedLMOValue_of_isLagrangian (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {k : ℕ} {M : Cobordism g f} (hM : M.IsLagrangian) {T : BottomTopTangle g f} (hTM : T.Presents M)
    {S : FramedTangleB (g + f) k}
    (hS : IsSurgeryPresentation S T) {Lk : Matrix (Fin k) (Fin k) ℤ}
    (hLk : IsCircleLinkingMatrix S Lk) (hdet : Lk.det ≠ 0) {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (hL : T.IsLinkingMatrix L) {w v : NonAssocWord Unit} (hw : w.length = g) (hv : v.length = f) :
    ∃ z : TsA ℚ g f, IsUnnormalizedLMOValue Φ w v M z.1 ∧
      JacobiSeries.sPart ℚ _ z.1 =
        JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map ((↑) : ℤ → ℚ)) := by
  obtain ⟨D, hD, ht, hb⟩ := QTangleDecomposition.exists_presents_boundary hS.2 w v hw hv
  obtain ⟨U, C, hU, h1, hW⟩ := readsLinking hA hG _ _ _ D hS.2 hLk hD
  have hcube := hS.1
  have hW' := hW L hcube hdet hL
  have hsymm : Lk.IsSymm := isSymm_of_reads hA hG fun a b => h1 (.inr a) (.inr b)
  have hdet' : (Lk.map ((↑) : ℤ → ℚ)).det ≠ 0 := by
    rw [show Lk.map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Lk from rfl, ← RingHom.map_det]
    simpa using hdet
  have h1' : ∀ a b, _ = (if a = b then (1 / 2 : ℚ) else 1) *
      Matrix.fromBlocks (U.map ((↑) : ℤ → ℚ)) (C.map (↑)) (C.map (↑))ᵀ (Lk.map (↑)) a b :=
    fun a b => (h1 a b).trans (by rcases a with a | a <;> rcases b with b | b <;> rfl)
  obtain ⟨u, hu⟩ := exists_isSurgeryValue hG (hU.map ((↑) : ℤ → ℚ)) hsymm (C := C.map (↑)) hdet' h1'
    fun i j => by
      rw [← hW', Matrix.map_apply, hM.linkingMatrix_inl_inl ⟨T, hcube, hTM, hL⟩ i j, Int.cast_zero]
  exact ⟨u, ⟨T, hTM, hcube, k, S, Lk, D, hS, hLk, hD, ht, hb, hu⟩,
    sPart_of_isSurgeryValue hG (closed_of_presents hD) (hU.map _) hsymm h1' hW'.symm hu⟩

open CompositeKernel in
/-- **The invariant composes through `T_g`**, as the source asks of `χ⁻¹ Z`: when a diagram of a
presentation of the upper Lagrangian cobordism, a row of clasps and one of the lower stack to a
diagram of a presentation of a tangle, a value of that tangle is the composition of the two
values with `T_g` between them. -/
theorem isKontsevichLMOValue_composite {h k l n m : ℕ} (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {M : Cobordism g f} {N : Cobordism h g} (hM : M.IsLagrangian) (hN : N.IsLagrangian)
    {TM : BottomTopTangle g f} {TN : BottomTopTangle h g} (hTM : TM.Presents M)
    (hTN : TN.Presents N) {SM : FramedTangleB (g + f) k} {SN : FramedTangleB (h + g) l}
    (hSM : IsSurgeryPresentation SM TM) (hSN : IsSurgeryPresentation SN TN)
    {LkM : Matrix (Fin k) (Fin k) ℤ} {LkN : Matrix (Fin l) (Fin l) ℤ}
    (hLkM : IsCircleLinkingMatrix SM LkM) (hLkN : IsCircleLinkingMatrix SN LkN)
    {DM : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    {DN : QTangleDecomposition (ArcIndex h g ⊕ Fin l)}
    (hDM : DM.Presents (presentationComponents g f k) SM)
    (hDN : DN.Presents (presentationComponents h g l) SN)
    {uM : TsA ℚ g f} {uN : TsA ℚ h g} (hvalM : IsSurgeryValue Φ DM LkM uM.1)
    (hvalN : IsSurgeryValue Φ DN LkN uN.1)
    {DT : QTangleDecomposition (ArcIndex g g)} {GT}
    (hGT : IsSymmetrizedLift DT.closed (DT.integralNu Φ fun _ => true) GT)
    (hT : JacobiSeries.recolour ℚ Sum.inr (ofOpenSeries (ArcIndex g g) GT) = claspRow Φ g)
    {TP : BottomTopTangle h f} {S : FramedTangleB (h + f) n} (hS : IsSurgeryPresentation S TP)
    {Lk : Matrix (Fin n) (Fin n) ℤ} (hLk : IsCircleLinkingMatrix S Lk)
    {D : QTangleDecomposition (ArcIndex h f ⊕ Fin n)}
    (hD : D.Presents (presentationComponents h f n) S) {D₂ : QTangleDecomposition (Fin m)}
    {cs : ArcIndex h f ⊕ Fin n → List ((ArcIndex h g ⊕ Fin l) ⊕ Fin m)}
    {cs₂ : Fin m → List (ArcIndex g g ⊕ (ArcIndex g f ⊕ Fin k))}
    (hs : D.IsStack DN D₂ cs) (hs₂ : D₂.IsStack DT DM cs₂)
    (e : Fin n ≃ (Fin 2 × Fin g) ⊕ (Fin k ⊕ Fin l))
    (hpieces : ∀ y, composePieces cs (keepLeftPieces (ArcIndex h g ⊕ Fin l) cs₂)
      (Sum.map id e.symm y) = pieces y)
    (t : TsA ℚ g g) (ht : t.1 = tGenus Φ g) :
    IsKontsevichLMOValue Φ TP D.top D.bottom (TsA.comp (TsA.comp uM t) uN).1 := by
  have hlink : ReadsLinking Φ := readsLinking hA hG
  have hdM := hvalM.1
  have hdN := hvalN.1
  have hsymm : ∀ {j : ℕ} {A : Matrix (Fin j) (Fin j) ℤ}, (A.map ((↑) : ℤ → ℚ)).IsSymm →
      A.IsSymm := fun hj => Matrix.IsSymm.ext fun i j => by simpa using hj.apply i j
  have hLM : LkM.IsSymm := by obtain ⟨-, G, -, hj, -⟩ := hvalM; exact hsymm hj.1
  have hLN : LkN.IsSymm := by obtain ⟨-, G, -, hj, -⟩ := hvalN; exact hsymm hj.1
  obtain ⟨U, C, hU, h1, htop⟩ :=
    exists_linkingBlocks hlink hM hSM.1 hTM hSM.2 hLkM hDM hdM
  obtain ⟨U', C', hU', h1', htop'⟩ :=
    exists_linkingBlocks hlink hN hSN.1 hTN hSN.2 hLkN hDN hdN
  have hZM := DM.isComulSquare_withNu hG.component_zero hG.comul_component
    fun y => DM.numMinima y + if Sum.isRight y then 1 else 0
  have hZN := DN.isComulSquare_withNu hG.component_zero hG.comul_component
    fun y => DN.numMinima y + if Sum.isRight y then 1 else 0
  have hUM : U.submatrix Sum.inl Sum.inl - (Cᵀ.submatrix id Sum.inl)ᵀ *
      (LkM.map ((↑) : ℤ → ℚ))⁻¹ * Cᵀ.submatrix id Sum.inl = 0 := by
    ext i j
    simpa [Matrix.mul_apply] using htop i j
  let iM : TsA ℚ g f :=
    ⟨_, gaussianIntegralAlong_mem_topSubstantial hZM hU hLM DM.closed h1 htop⟩
  let iN : TsA ℚ h g :=
    ⟨_, gaussianIntegralAlong_mem_topSubstantial hZN hU' hLN DN.closed h1' htop'⟩
  have huM : uM.1 = JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ LkM) * iM.1 :=
    IsSurgeryValue.eq (closed_of_presents hDM) hvalM ⟨hdM, _,
      isSymmetrizedLift_canonicalLift _ _, isGaussianAlong_link hZM hU hLM DM.closed h1, rfl⟩
  have huN : uN.1 = JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ LkN) * iN.1 :=
    IsSurgeryValue.eq (closed_of_presents hDN) hvalN ⟨hdN, _,
      isSymmetrizedLift_canonicalLift _ _, isGaussianAlong_link hZN hU' hLN DN.closed h1', rfl⟩
  obtain ⟨UP, CP, -, hP1, -⟩ := hlink TP S Lk D hS.2 hLk hD
  exact ⟨hS.1, n, S, Lk, D, hS, hLk, hD, rfl, rfl,
    isSurgeryValue_composite (TKernel.isGaussianAlong_claspSeries hA hG) hs hs₂ e hpieces
      (isSymmetrizedLift_canonicalLift _ _) hGT (isSymmetrizedLift_canonicalLift _ _) hT
      (isGaussianAlong_lowerColours hZM hU hLM DM.closed h1)
      (isGaussianAlong_upperColours hZN hU' hLN DN.closed h1') hdM hdN hUM hG.component_zero
      (fun a b => (hP1 (Sum.inr a) (Sum.inr b)).trans (by simp))
      (u := iM) (u' := uM) t (v := iN) (v' := uN) ht rfl rfl huM huN⟩

end Presentations

end InvariantSanity

end FiniteTypeFoundations

end
