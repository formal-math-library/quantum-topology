/-
Tests for the series that normalise the LMO invariant.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BCHLowDegree
import Canon.FiniteTypeFoundations.LMOFunctor.Invariant.Sanity
import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra.Sanity
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BCHStruts
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingStruts
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SmallPairings
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAId
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClaspGaussian
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TGenusKernel
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.FirstTerms
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.IdentityValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueGroupLike
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ReadsLinking
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedPresents
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Tangle
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial.Sanity
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PartsValues
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.ClaspRow
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery.Sanity
import Canon.FiniteTypeFoundations.BottomTopTangle.LinkingMatrix.Sanity
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence

/-!
# Tests for the normalisation of the LMO invariant

* The struts of `λ(x₊, y₊; r₊) ⊔ λ(x₋, y₋; r₋)` are the exponential of the four struts from `x±`
  and `y±` to `r±`.
* `T(x₊, x₋)` and `T_g` begin with the empty diagram; `T_0` is empty, `T_1` is `T(x₊, x₋)` and
  `T_{g+h}` is the union of `T_g` and `T_h`.
* For the constant series `2` the series `T` begins with `2`, which counts both further `ν` of the
  clasp and both inverted factors `U±`.
* For every series with invertible `U±` the series `T ⊔ U₊ ⊔ U₋` is the integral of the clasp
  with `ν` summed onto both of its arcs.
* For an associator the integrand of `T(x₊, x₋)` has the three struts of the source and the theta
  graphs of `U±` cancel in `T`.
* For an associator the struts of `T(x₊, x₋)` are those of the identity, the `s`-reduction of
  `T_g` is `Id_g` and `T_g` is top-substantial.
* The cube and the trivial cobordism from `F_0` to `F_1` have the value `1`, a class of no
  homology cube none.
* Only associators and words of the genera of the cobordism have values.
* The struts of every value are the exponential of half the linking matrix, so only Lagrangian
  cobordisms can have values, and cylinders have the struts of the identity.  In genus one the clasp of
  a top and a bottom arc has a value, with the strut coefficient `-1`; the unknotted bottom arc
  with framing `n` has values with the strut coefficient `n/2`.
* `T(x₊, x₋)`, `T_g` and all values are group-like; in every genus a value of a cylinder is the
  identity times the exponential of connected diagrams with vertices; `T_g` is the middle of the
  integral of a composite, the factors `U±` taking off the turns of its `g` clasps.
* The ring with framing one, surgery on which gives back the cube, gives a value of the cube, one for
  each diagram, beginning with the empty diagram.
* Every value of the normalised invariant begins with the empty diagram, so zero is none; the
  values depend on the cobordism up to equivalence alone and are fixed by those of `χ⁻¹ Z`.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace NormalizationSanity

open StrandChord Jacobi DiagramSpace LMOExamples
open scoped Matrix

/-- The colour `x₊`. -/
abbrev xPlus : ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) ⊕ Fin 2 := Sum.inl (Sum.inl (Sum.inl 0))

/-- The colour `x₋`. -/
abbrev xMinus : ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) ⊕ Fin 2 := Sum.inl (Sum.inl (Sum.inr 0))

/-- The four struts from `x±` and `y±` to `r±`. -/
def fourStruts : degreePart ℚ (((Fin 1 ⊕ Fin 1) ⊕ Fin 2) ⊕ Fin 2) 1 :=
  ⟨strut ℚ xPlus (Sum.inl (Sum.inr 0)) + strut ℚ (Sum.inr 0) (Sum.inl (Sum.inr 0)) +
      (strut ℚ xMinus (Sum.inl (Sum.inr 1)) + strut ℚ (Sum.inr 1) (Sum.inl (Sum.inr 1))),
    add_mem (add_mem (strut_mem_degreePart _ _) (strut_mem_degreePart _ _))
      (add_mem (strut_mem_degreePart _ _) (strut_mem_degreePart _ _))⟩

/-- The struts of one copy of `λ` with the colours renamed. -/
theorem sPart_recolour_bchOpen {C : Type} (u : Colour 3 → C) :
    JacobiSeries.sPart ℚ C (JacobiSeries.recolour ℚ u bchOpen) =
      GradedCompletion.exp (GradedCompletion.ofHomogeneous (degreePart ℚ C) 1
        ⟨strut ℚ (u 0) (u 2) + strut ℚ (u 1) (u 2),
          add_mem (strut_mem_degreePart _ _) (strut_mem_degreePart _ _)⟩) := by
  refine GradedCompletion.ext fun n => ?_
  rw [sPart_recolour, JacobiSeries.recolour, GradedCompletion.component_map, bchOpen,
    component_sPart_ofOpenSeries, GradedCompletion.component_exp_ofHomogeneous_one]
  change recolour ℚ u (strutPart (colourKinds 3) (GradedCompletion.component _ n bchSeries)) = _
  rw [strutPart_component_bchSeries, map_smul, map_pow, map_add, DiagramSpace.recolour_strut,
    DiagramSpace.recolour_strut]
  simp

/-- **The struts of `bchPair` are the exponential of the four struts.** -/
theorem sPart_bchPair :
    JacobiSeries.sPart ℚ _ bchPair =
      GradedCompletion.exp (GradedCompletion.ofHomogeneous (degreePart ℚ _) 1 fourStruts) := by
  rw [bchPair, sPart_mul, sPart_recolour_bchOpen, sPart_recolour_bchOpen,
    ← GradedCompletion.exp_add
      (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one])
      (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one])
      (Commute.all _ _), ← map_add]
  rfl

/-- The diagram of a chord to `r` is a strut. -/
theorem of_strandChord (c : Colour 3) :
    DiagramSpace.of ℚ (SmallDiagram.strandChord c (2 : Colour 3)).graph
      (SmallDiagram.strandChord c 2).site = strut ℚ c 2 :=
  (strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty Empty))).symm.trans
    ((strutPart_of lineKinds _).symm.trans (strutPart_strandChord c))

/-- Two chords to `r` are two struts. -/
theorem ofOpenSpace_twoChords (a b : Colour 3) :
    ofOpenSpace (Colour 3) (TangleSpace.of ℚ _ (BCHLowDegree.twoChords a b)) =
      strut ℚ a 2 * strut ℚ b 2 := by
  rw [ofOpenSpace_of, ← strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty (Empty ⊕ Empty))),
    strutValue_stack, strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty Empty)),
    strutValue_of_isEmpty _ (inferInstanceAs (IsEmpty Empty)), of_strandChord, of_strandChord]

/-- The fused pair of chords is a tripod, read from `r` through `y` to `x`. -/
theorem ofOpenSpace_fuse :
    ofOpenSpace (Colour 3) (TangleSpace.of ℚ _
      ((BCHLowDegree.twoChords 0 1).fuse (BCHLowDegree.firstEnd 0 1) (BCHLowDegree.secondEnd 0 1)
        Sum.inl_ne_inr)) =
      DiagramSpace.of ℚ Jacobi.Diagram.tripod ![(2 : Colour 3), 1, 0] := by
  set D := (BCHLowDegree.twoChords 0 1).fuse (BCHLowDegree.firstEnd 0 1) (BCHLowDegree.secondEnd 0 1)
    Sum.inl_ne_inr with hD
  rw [ofOpenSpace_of]
  let f : Fin 1 ≃ D.V :=
    { toFun := fun _ => none
      invFun := fun _ => 0
      left_inv := fun a => Subsingleton.elim _ _
      right_inv := fun a => by rcases a with _ | (a | a) <;> first | rfl | exact a.elim }
  let g : Fin 3 ≃ D.L :=
    { toFun := ![⟨BCHLowDegree.firstEnd 0 1, Sum.inl_ne_inr⟩,
        ⟨Sum.inr (0 : Fin 2), fun h => absurd (Sum.inr_injective h) (show (0 : Fin 2) ≠ 1 by decide)⟩,
        ⟨Sum.inl (0 : Fin 2), Sum.inl_ne_inr⟩]
      invFun := fun l => Sum.elim ![2, 0] (fun _ => 1) l.1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := by
        rintro ⟨l | l, hl⟩
        · obtain rfl | rfl : l = (0 : Fin 2) ∨ l = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨l, rfl⟩
          · rfl
          · rfl
        · obtain rfl | rfl : l = (0 : Fin 2) ∨ l = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨l, rfl⟩
          · rfl
          · exact absurd rfl hl }
  have hsite : ∀ i, D.site (g i) = ![(2 : Colour 3), 1, 0] i := fun i =>
    D.site_eq_of_mem (by fin_cases i <;> decide)
  refine Eq.trans ?_ (of_map Jacobi.Diagram.tripod f g _ D.site hsite)
  refine congrArg (fun G => DiagramSpace.of ℚ G D.site) (Jacobi.Diagram.ext fun a => ?_)
  rcases a with ⟨v, i⟩ | l
  · obtain rfl : v = none := by rcases v with _ | (v | v) <;> first | rfl | exact v.elim
    fin_cases i <;> rfl
  · obtain ⟨i, rfl⟩ := g.surjective l
    fin_cases i <;> rfl

/-- The vectors `e₀`, `e₁`, `e₂` at `x₊`, `y₊`, `r₊` and `0` at the other colours. -/
def plusVectors : ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) ⊕ Fin 2 → Fin 3 → ℚ :=
  Sum.elim (Sum.elim (Sum.elim (fun _ => ![1, 0, 0]) fun _ => 0) ![![0, 0, 1], 0]) ![![0, 1, 0], 0]

/-- The degree two term of one `λ` under the cross product. -/
theorem crossEval_component_two_bchOpen (v : Colour 3 → Fin 3 → ℚ) :
    crossEval ℚ v (GradedCompletion.component _ 2 bchOpen) =
      (2 : ℚ)⁻¹ * ((∑ a, v 0 a * v 2 a + ∑ a, v 1 a * v 2 a) ^ 2 +
        crossEval ℚ v (DiagramSpace.of ℚ Jacobi.Diagram.tripod ![(2 : Colour 3), 1, 0])) := by
  rw [bchOpen, component_ofOpenSeries]
  change crossEval ℚ v (ofOpenSpace _ (GradedCompletion.component (TangleSpace.degreePart ℚ (colourKinds 3)) 2 bchSeries)) = _
  have hm : ∀ a b : Colour 3, colouredStrut ℚ a 2 * colouredStrut ℚ b 2 =
      TangleSpace.of ℚ (colourKinds 3) (BCHLowDegree.twoChords a b) :=
    fun a b => TangleSpace.stack_of_of ℚ (colourKinds 3) (colourKinds_free 3) _ _
  rw [BCHLowDegree.component_two, mul_add, add_mul, add_mul, hm, hm, hm, hm]
  change crossEval ℚ v (ofOpenSpace (Colour 3) _) = _
  erw [map_smul (ofOpenSpace (Colour 3)), map_add (ofOpenSpace (Colour 3)),
    map_add (ofOpenSpace (Colour 3)), map_add (ofOpenSpace (Colour 3)),
    map_add (ofOpenSpace (Colour 3))]
  erw [ofOpenSpace_twoChords, ofOpenSpace_twoChords, ofOpenSpace_twoChords, ofOpenSpace_twoChords,
    ofOpenSpace_fuse]
  simp only [map_smul, map_add, smul_eq_mul, crossEval_mul, crossEval_strut]
  ring

/-- The vectors `e₀`, `e₁`, `e₂` at `x₋`, `y₋`, `r₋` and `0` at the other colours. -/
def minusVectors : ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) ⊕ Fin 2 → Fin 3 → ℚ :=
  Sum.elim (Sum.elim (Sum.elim (fun _ => 0) fun _ => ![1, 0, 0]) ![0, ![0, 0, 1]]) ![0, ![0, 1, 0]]

/-- **`[x–r]` comes before `[y–r]`** on both sides: the degree two term is `-1/2` when one of
`x±, y±, r±` goes to `e₀, e₁, e₂` and the other side to `0`. -/
theorem crossEval_component_two_bchPair_of {v : ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) ⊕ Fin 2 → Fin 3 → ℚ}
    (hv : v = plusVectors ∨ v = minusVectors) :
    crossEval ℚ v (GradedCompletion.component _ 2 bchPair) = -1 / 2 := by
  have h0 : GradedCompletion.component _ 0 bchOpen = 1 := by
    have h := BCHLowDegree.component_zero
    rw [bchOpen, component_ofOpenSeries]
    change ofOpenSpace _ (GradedCompletion.component (TangleSpace.degreePart ℚ (colourKinds 3)) 0 bchSeries) = 1
    rw [h, show (1 : TangleSpace ℚ (colourKinds 3)) =
      TangleSpace.of ℚ _ (TangleDiagram.empty _) from rfl]
    erw [ofOpenSpace_of]
    have : IsEmpty (TangleDiagram.empty (Colour 3)).V := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (TangleDiagram.empty (Colour 3)).L := inferInstanceAs (IsEmpty Empty)
    exact FiniteTypeFoundations.SmallPairings.of_eq_one _ _
  have h1 : ∀ v : Colour 3 → Fin 3 → ℚ,
      crossEval ℚ v (GradedCompletion.component _ 1 bchOpen) =
        ∑ a, v 0 a * v 2 a + ∑ a, v 1 a * v 2 a := fun v => by
    rw [bchOpen, component_ofOpenSeries]
    change crossEval ℚ v (ofOpenSpace _ (GradedCompletion.component (TangleSpace.degreePart ℚ (colourKinds 3)) 1 bchSeries)) = _
    rw [BCHLowDegree.component_one, colouredStrut, colouredStrut]
    erw [map_add]
    erw [ofOpenSpace_of, ofOpenSpace_of]
    rw [of_strandChord, of_strandChord, map_add, crossEval_strut, crossEval_strut]
  rw [bchPair, GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    map_add, crossEval_mul, JacobiSeries.recolour, GradedCompletion.component_map,
    crossEval_recolour, h0, crossEval_one]
  rw [crossEval_component_two_bchOpen, crossEval_component_two_bchOpen, h1, h1]
  erw [crossEval_tripod, crossEval_tripod]
  let e : Fin 3 × Fin 3 × Fin 3 ≃ (Fin 3 → Fin 3) :=
    { toFun := fun q => ![q.1, q.2.1, q.2.2]
      invFun := fun c => (c 0, c 1, c 2)
      left_inv := fun q => rfl
      right_inv := fun c => funext fun i => by fin_cases i <;> rfl }
  rw [← e.sum_comp, ← e.sum_comp]
  simp only [show ∀ q, e q = ![q.1, q.2.1, q.2.2] from fun _ => rfl]
  rcases hv with rfl | rfl <;>
    simp [plusVectors, minusVectors, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.prod_univ_three,
      epsilon, epsilonInt] <;>
    norm_num

/-- **`[x–r]` comes before `[y–r]`**: the degree two term is `-1/2` at `x₊, y₊, r₊ ↦ e₀, e₁, e₂`. -/
theorem crossEval_component_two_bchPair :
    crossEval ℚ plusVectors (GradedCompletion.component _ 2 bchPair) = -1 / 2 :=
  crossEval_component_two_bchPair_of (Or.inl rfl)

/-- **The same order on the minus side**: `-1/2` at `x₋, y₋, r₋ ↦ e₀, e₁, e₂`. -/
theorem crossEval_component_two_bchPair_minus :
    crossEval ℚ minusVectors (GradedCompletion.component _ 2 bchPair) = -1 / 2 :=
  crossEval_component_two_bchPair_of (Or.inr rfl)

/-- The colours of `bchPair` as those of its two series `λ`. -/
def pairColours : ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) ⊕ Fin 2 → Colour 3 ⊕ Colour 3 :=
  Sum.elim (Sum.elim (Sum.elim (fun _ => Sum.inl 0) fun _ => Sum.inr 0) ![Sum.inl 2, Sum.inr 2])
    ![Sum.inl 1, Sum.inr 1]

/-- **`bchPair` is the exponential of its four struts times a series without struts**, in all
degrees, as both exponentials of Baker–Campbell–Hausdorff series are. -/
theorem isGaussianAlong_bchPair :
    IsGaussianAlong (Matrix.fromBlocks bchMatrix 0 0 bchMatrix)
      (JacobiSeries.recolour ℚ (Sum.inr ∘ pairColours) bchPair :
        JacobiSeries ℚ (Empty ⊕ (Colour 3 ⊕ Colour 3))) := by
  refine (congrArg (IsGaussianAlong _) ?_).mp (IsGaussianAlong.mul (id : Empty → Empty)
    (id : Empty → Empty) TKernel.isGaussianAlong_bchOpen TKernel.isGaussianAlong_bchOpen)
  rw [bchPair]
  simp only [map_mul, JacobiSeries.recolour_recolour_apply]
  refine congrArg₂ (· * ·) (congrArg (fun u => JacobiSeries.recolour ℚ u bchOpen) ?_)
    (congrArg (fun u => JacobiSeries.recolour ℚ u bchOpen) ?_) <;>
    funext i <;> fin_cases i <;> rfl

/-- The unit series begins with the empty diagram. -/
theorem component_zero_bchOpen : GradedCompletion.component _ 0 bchOpen = 1 := by
  have h := BCHLowDegree.component_zero
  rw [bchOpen, component_ofOpenSeries]
  change ofOpenSpace _ (GradedCompletion.component (TangleSpace.degreePart ℚ (colourKinds 3)) 0 bchSeries) = 1
  rw [h, show (1 : TangleSpace ℚ (colourKinds 3)) =
    TangleSpace.of ℚ _ (TangleDiagram.empty _) from rfl]
  erw [ofOpenSpace_of]
  have : IsEmpty (TangleDiagram.empty (Colour 3)).V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty (Colour 3)).L := inferInstanceAs (IsEmpty Empty)
  exact FiniteTypeFoundations.SmallPairings.of_eq_one _ _

/-- The clasp begins with the empty diagram. -/
theorem component_zero_claspSeries (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component _ 0 (claspSeries Φ) = 1 := by
  rw [claspSeries, JacobiSeries.recolour, GradedCompletion.component_map]
  erw [component_zero_openSeries]
  · exact map_one _
  rw [QTangleDecomposition.integralNu, completedChordsToJacobi_apply, LMOExamples.component_zero_withNu _ Φ h0]
  rfl

/-- **`T(x₊, x₋)` begins with the empty diagram.** -/
theorem component_zero_tSeries (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component _ 0 (tSeries Φ) = 1 := by
  have hinv : ∀ ε : ℤ, GradedCompletion.component _ 0 (Ring.inverse (unknotFactor Φ ε)) = 1 := by
    intro ε
    have h := InvariantSanity.component_zero_unknotFactor Φ h0 ε
    have e := congrArg (GradedCompletion.component _ 0) (Ring.mul_inverse_cancel _ h.2)
    rwa [GradedCompletion.component_zero_mul, h.1, one_mul, GradedCompletion.component_zero_one] at e
  have hp : GradedCompletion.component _ 0 (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty
      (Fin 2) bchPair (claspSeries Φ)) = 1 := by
    rw [JacobiSeries.component_pairing]
    simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one]
    rw [component_zero_claspSeries Φ h0, bchPair, GradedCompletion.component_zero_mul,
      JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.recolour,
      GradedCompletion.component_map, component_zero_bchOpen,
      map_one (DiagramSpace.recolour ℚ _), map_one (DiagramSpace.recolour ℚ _), one_mul,
      SmallPairings.pairing_one_one, DiagramSpace.one_def, DiagramSpace.degreeProj_of,
      if_pos (by simp)]
  rw [tSeries, GradedCompletion.component_zero_mul, JacobiSeries.recolour,
    GradedCompletion.component_map, GradedCompletion.component_zero_mul, hinv, hinv, one_mul,
    map_one (DiagramSpace.recolour ℚ _), one_mul, component_zero_gaussianIntegralAlong]
  rw [JacobiSeries.recolour, GradedCompletion.component_map, hp,
    map_one (DiagramSpace.recolour ℚ _)]

/-- **`T_0` is the empty diagram.** -/
theorem tGenus_zero (Φ : CompletedChordAlgebra ℚ (Fin 3)) : tGenus Φ 0 = 1 :=
  Finset.prod_eq_one fun i _ => i.elim0

/-- **`T_1` is `T(1⁺, 1⁻)`.** -/
theorem tGenus_one (Φ : CompletedChordAlgebra ℚ (Fin 3)) : tGenus Φ 1 = tSeries Φ := by
  rw [tGenus, Fin.prod_univ_one,
    show (Sum.map (fun _ : Fin 1 => (0 : Fin 1)) fun _ : Fin 1 => (0 : Fin 1)) = _root_.id from
      funext fun x => by rcases x with x | x <;> simp [Subsingleton.elim x 0]]
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.recolour, GradedCompletion.component_map, JacobiCategoryDiagramAlgebraSanity.recolour_id]

/-- `T_g` begins with the empty diagram. -/
theorem component_zero_tGenus (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) (g : ℕ) :
    GradedCompletion.component _ 0 (tGenus Φ g) = 1 := by
  refine Finset.prod_induction _ (fun z => GradedCompletion.component _ 0 z = 1)
    (fun a b ha hb => by rw [GradedCompletion.component_zero_mul, ha, hb, one_mul])
    GradedCompletion.component_zero_one fun i _ => ?_
  rw [JacobiSeries.recolour, GradedCompletion.component_map, component_zero_tSeries Φ h0, map_one]

/-- **`T_{g+h}` is `T_g` beside `T_h`.** -/
theorem tGenus_add (Φ : CompletedChordAlgebra ℚ (Fin 3)) (g h : ℕ) :
    tGenus Φ (g + h) =
      JacobiSeries.recolour ℚ (Sum.map (Fin.castAdd h) (Fin.castAdd h)) (tGenus Φ g) *
        JacobiSeries.recolour ℚ (Sum.map (Fin.natAdd g) (Fin.natAdd g)) (tGenus Φ h) := by
  have hr : ∀ {A B D : Type} (u : A → B) (v : B → D) (z : JacobiSeries ℚ A),
      JacobiSeries.recolour ℚ v (JacobiSeries.recolour ℚ u z) =
        JacobiSeries.recolour ℚ (v ∘ u) z := fun u v z => GradedCompletion.ext fun d => by
    simp only [JacobiSeries.recolour, GradedCompletion.component_map, JacobiCategoryDiagramAlgebraSanity.recolour_recolour]
  rw [tGenus, Fin.prod_univ_add, tGenus, tGenus, map_prod, map_prod]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_) <;>
  · rw [hr]
    exact congrArg (fun u => JacobiSeries.recolour ℚ u (tSeries Φ))
      (funext fun x => by rcases x with x | x <;> rfl)

/-- **Every value of the Kontsevich–LMO invariant begins with the empty diagram.** -/
theorem component_zero_of_isSurgeryValue {g f k : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {Lk : Matrix (Fin k) (Fin k) ℤ}
    {z : JacobiSeries ℚ (ArcIndex g f)} (hz : IsSurgeryValue Φ D Lk z) :
    GradedCompletion.component _ 0 z = 1 := by
  obtain ⟨-, G, hG, -, rfl⟩ := hz
  have hG0 : G.1 0 ∈ Submodule.span ℚ {TangleSpace.of ℚ (fun _ => SiteKind.asterisk)
      (TangleDiagram.empty (ArcIndex g f ⊕ Fin k))} := by
    refine (Submodule.span_le.2 ?_) (G.2 0)
    rintro - ⟨E, hE, rfl⟩
    refine Submodule.subset_span (Set.mem_singleton_iff.2 ?_)
    obtain ⟨r, hr⟩ := DiagramSpace.even_card_vertices E.graph
    rw [TangleDiagram.degree] at hE
    have : IsEmpty E.V := Fintype.card_eq_zero_iff.1 (by omega)
    have : IsEmpty E.L := Fintype.card_eq_zero_iff.1 (by omega)
    refine TangleSpace.of_iso ⟨Equiv.equivOfIsEmpty Empty E.V, Equiv.equivOfIsEmpty Empty E.L,
      Jacobi.Diagram.ext fun a => ?_, fun x => ?_⟩
    · rcases a with ⟨v, -⟩ | l
      · exact isEmptyElim v
      · exact isEmptyElim l
    · have hx : E.legs x = [] := List.eq_nil_iff_forall_not_mem.2 fun l => isEmptyElim l
      rw [hx]
      exact List.Perm.refl _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hG0
  have h := hG 0
  rw [← hc, map_smul, symmetrizeClose_of _ _ fun _ => Nat.zero_le _, QTangleDecomposition.integralNu,
    completedChordsToJacobi_apply, LMOExamples.component_zero_withNu _ Φ h0] at h
  have he := isSymmetrizedLift_emptySeries D.closed 0
  rw [completedChordsToJacobi_apply, GradedCompletion.component_zero_one,
    show (emptySeries _).1 0 = TangleSpace.of ℚ _ (TangleDiagram.empty _) from rfl,
    symmetrizeClose_of _ _ fun _ => Nat.zero_le _] at he
  rw [← he] at h
  obtain rfl : c = 1 := by
    have := congrArg (TangleSpace.vertexFree ℚ _ 0) h
    simpa [TangleSpace.vertexFree_of, TangleDiagram.empty] using this
  have hinv : ∀ ε : ℤ, GradedCompletion.component _ 0 (Ring.inverse (unknotFactor Φ ε)) = 1 := by
    intro ε
    have h := InvariantSanity.component_zero_unknotFactor Φ h0 ε
    have e := congrArg (GradedCompletion.component _ 0) (Ring.mul_inverse_cancel _ h.2)
    rwa [GradedCompletion.component_zero_mul, h.1, one_mul, GradedCompletion.component_zero_one] at e
  have hpow : ∀ (ε : ℤ) (n : ℕ),
      GradedCompletion.component _ 0 (Ring.inverse (unknotFactor Φ ε) ^ n) = 1 := fun ε n => by
    induction n with
    | zero => rw [pow_zero]; exact GradedCompletion.component_zero_one
    | succ n ih => rw [pow_succ, GradedCompletion.component_zero_mul, ih, hinv, mul_one]
  rw [GradedCompletion.component_zero_mul, JacobiSeries.recolour, GradedCompletion.component_map,
    signatureFactor, GradedCompletion.component_zero_mul, hpow, hpow, one_mul, map_one (DiagramSpace.recolour ℚ _),
    one_mul, component_zero_gaussianIntegralAlong]
  rw [component_ofOpenSeries, ← hc, one_smul, ofOpenSpace_of]
  have : IsEmpty (TangleDiagram.empty (ArcIndex g f ⊕ Fin k)).V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty (ArcIndex g f ⊕ Fin k)).L := inferInstanceAs (IsEmpty Empty)
  exact FiniteTypeFoundations.SmallPairings.of_eq_one _ _

/-- The empty diagram glued to itself is the empty diagram. -/
theorem pairing_one_one {C C' S : Type} :
    DiagramSpace.pairing ℚ C C' S 1 1 = 1 := by
  classical
  rw [DiagramSpace.one_def, DiagramSpace.one_def, DiagramSpace.pairing_of_of]
  let _ : Unique (DiagramSpace.ColourBijection (L := Fin 0) (M := Fin 0)
      (Fin.elim0 : Fin 0 → C ⊕ S) (Fin.elim0 : Fin 0 → C' ⊕ S)) :=
    ⟨⟨⟨Equiv.equivOfIsEmpty _ _, fun a => a.1.elim0⟩⟩, fun φ =>
      Subtype.ext (Equiv.ext fun a => a.1.elim0)⟩
  rw [Fintype.sum_unique, FiniteTypeFoundations.SmallPairings.of_eq_one]
  have h0 : ∀ (D : Jacobi.Diagram (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0))
      (m : Fin 0 ⊕ Fin 0 → Fin 0 ⊕ Fin 0), D.glueLoops m = 0 := fun D m => by
    rw [Jacobi.Diagram.glueLoops, Finset.card_eq_zero, Finset.image_eq_empty]
    exact Finset.eq_empty_of_isEmpty _
  rw [h0, pow_zero, one_smul]

/-- **A value of the normalised invariant begins with the empty diagram.** -/
theorem component_zero_of_isLMOValue {g f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    {w v : NonAssocWord Unit} {c : CobordismClass g f} {z : TsA ℚ g f}
    (hz : IsLMOValue Φ w v c z) : GradedCompletion.component _ 0 z.1 = 1 := by
  obtain ⟨-, M, u, t, -, hu, ht, rfl⟩ := hz
  obtain ⟨T, -, -, k, S, Lk, D, -, -, -, -, -, hD⟩ := hu
  change GradedCompletion.component _ 0 (JacobiSeries.recolour ℚ Sum.swap
    (JacobiSeries.pairing ℚ (Fin f) (Fin g) (Fin g) (JacobiSeries.recolour ℚ Sum.swap u.1) t.1)) = 1
  simp only [JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.component_pairing,
    Nat.mul_zero, Nat.zero_add, Finset.sum_range_one]
  rw [component_zero_of_isSurgeryValue h0 hD, ht, component_zero_tGenus Φ h0,
    map_one (DiagramSpace.recolour ℚ _), pairing_one_one, DiagramSpace.one_def,
    DiagramSpace.degreeProj_of, if_pos (by simp), ← DiagramSpace.one_def,
    map_one (DiagramSpace.recolour ℚ _)]

/-- **Zero is no value of the normalised invariant.** -/
theorem not_isLMOValue_zero {g f : ℕ} (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (w v : NonAssocWord Unit) (c : CobordismClass g f) : ¬ IsLMOValue Φ w v c 0 := fun h => by
  have e := component_zero_of_isLMOValue h0 h
  rw [ZeroMemClass.coe_zero, map_zero] at e
  have := congrArg (crossEval ℚ fun _ _ => 0) e
  rw [map_zero, crossEval_one] at this
  exact zero_ne_one this

/-- **Equivalent cobordisms have the same values**: the class carries all that the value needs. -/
theorem isLMOValue_congr {g f : ℕ} {M N : Cobordism g f} (h : M.Equivalent N)
    (Φ : CompletedChordAlgebra ℚ (Fin 3)) (w v : NonAssocWord Unit) (z : TsA ℚ g f) :
    IsLMOValue Φ w v (Quot.mk _ M) z ↔ IsLMOValue Φ w v (Quot.mk _ N) z := by
  rw [show Quot.mk _ M = Quot.mk _ N from Quot.sound h]

/-- **The value is that of `χ⁻¹ Z` glued to `T_g` and to nothing else**: for an associator and a
Lagrangian q-cobordism one value of `χ⁻¹ Z` gives exactly one value through it. -/
theorem isLMOValue_of_unnormalized {g f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {w v : NonAssocWord Unit} (hw : w.length = g)
    (hv : v.length = f) {M : Cobordism g f} (hM : M.IsLagrangian) {u : TsA ℚ g f}
    (hu : IsUnnormalizedLMOValue Φ w v M u.1) (ht : tGenus Φ g ∈ topSubstantial ℚ g g) :
    IsLMOValue Φ w v (Quot.mk _ M) (TsA.comp u ⟨tGenus Φ g, ht⟩) :=
  ⟨⟨hA, hG, hw, hv, M, rfl, hM⟩, M, u, ⟨tGenus Φ g, ht⟩, rfl, hu, rfl, rfl⟩

/-- **With no top colours the normalisation changes nothing**: for an associator and Lagrangian
q-cobordisms the values are those of `χ⁻¹ Z`, and there are no others. -/
theorem isLMOValue_zero_iff {f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    {w v : NonAssocWord Unit} {c : CobordismClass 0 f} {z : TsA ℚ 0 f} :
    IsLMOValue Φ w v c z ↔
      (IsAssociator ℚ Φ ∧ IsGroupLike Φ ∧ w.length = 0 ∧ v.length = f ∧
        ∃ N : Cobordism 0 f, Quot.mk _ N = c ∧ N.IsLagrangian) ∧
      ∃ M, Quot.mk _ M = c ∧ IsUnnormalizedLMOValue Φ w v M z.1 := by
  have hid : ∀ t : TsA ℚ 0 0, t.1 = tGenus Φ 0 → t = TsA.id ℚ 0 := fun t ht => by
    refine Subtype.ext (ht.trans ((tGenus_zero Φ).trans ?_))
    simp only [TsA.id, Fin.sum_univ_zero]
    rw [show (⟨0, _⟩ : degreePart ℚ (Fin 0 ⊕ Fin 0) 1) = 0 from rfl, map_zero,
      GradedCompletion.exp_zero]
  constructor
  · rintro ⟨hdom, M, u, t, hc, hu, ht, rfl⟩
    exact ⟨hdom, M, hc, by rwa [hid t ht, TsA.comp_id]⟩
  · rintro ⟨hdom, M, hc, hu⟩
    have hmem : tGenus Φ 0 ∈ topSubstantial ℚ 0 0 := by
      rw [tGenus_zero]
      exact JacobiSeries.one_mem_substantial _
    refine ⟨hdom, M, z, ⟨_, hmem⟩, hc, hu, rfl, ?_⟩
    rw [hid ⟨_, hmem⟩ rfl, TsA.comp_id]

/-- **`T` times `U₊ ⊔ U₋` is the integral**: the linking matrix of the clasp has one positive and
one negative eigenvalue. -/
theorem tSeries_mul_unknotFactors (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) :
    tSeries Φ * JacobiSeries.recolour ℚ Empty.elim (unknotFactor Φ 1 * unknotFactor Φ (-1)) =
      gaussianIntegralAlong (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ)
        (JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
          (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty (Fin 2) bchPair
            (claspSeries Φ))) := by
  rw [tSeries, mul_right_comm, ← map_mul, mul_mul_mul_comm,
    Ring.inverse_mul_cancel _ (InvariantSanity.component_zero_unknotFactor Φ h0 1).2,
    Ring.inverse_mul_cancel _ (InvariantSanity.component_zero_unknotFactor Φ h0 (-1)).2, one_mul,
    map_one, one_mul]

open QTangleDecomposition in
/-- One more `ν` on both arcs of the clasp is `ν` summed onto each of them. -/
theorem withNu_succ_tangleT (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    tangleT.withNu Φ (fun x => tangleT.numMinima x + 1) =
      onComponent 0 (nu Φ) * onComponent 1 (nu Φ) * tangleT.withNu Φ tangleT.numMinima := by
  have hp : List.Perm (Finset.univ : Finset (Fin 2)).toList [0, 1] :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).mpr fun a => by
      fin_cases a <;> simp
  have hc : ∀ a b : CompletedChordAlgebra ℚ (Fin 1),
      Commute (onComponent (X := Fin 2) 0 a) (onComponent 1 b) := fun a b =>
    CompletedChordAlgebra.commute_pull_pull_of_disjoint ℚ _ _ (by decide) a b
  have hm : ∀ (x : Fin 2) (a b : CompletedChordAlgebra ℚ (Fin 1)),
      onComponent x (a * b) = onComponent x a * onComponent x b := fun x a b => map_mul _ _ _
  simp only [withNu, ← mul_assoc]
  refine congrArg (· * tangleT.compositeValue Φ) ?_
  have hl : (Finset.univ : Finset (Fin 2)).toList = [0, 1] ∨
      (Finset.univ : Finset (Fin 2)).toList = [1, 0] := by
    generalize (Finset.univ : Finset (Fin 2)).toList = l at hp
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hp.length_eq
    fin_cases x <;> fin_cases y <;> simp_all [List.perm_iff_count]
  rcases hl with h | h <;>
    simp only [h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_succ',
      hm]
  all_goals
    have h10 : ∀ a b, onComponent (X := Fin 2) 1 b * onComponent 0 a =
        onComponent 0 a * onComponent 1 b := fun a b => (hc a b).eq.symm
    have h10' : ∀ a b z, onComponent (X := Fin 2) 1 b * (onComponent 0 a * z) =
        onComponent 0 a * (onComponent 1 b * z) := fun a b z => by
      rw [← mul_assoc, h10, mul_assoc]
    simp only [mul_assoc, h10, h10']

/-- **The normalisation**: for every `Φ` with invertible `U±`, `T(x₊, x₋) ⊔ U₊ ⊔ U₋` is the
integral of the two series `λ` glued to `χ⁻¹` of the integral of the clasp with one `ν` summed
onto each of its two arcs, both being part of the link that is surgered in a composite. -/
theorem tSeries_mul_unknotFactors_nu (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (hp : IsUnit (unknotFactor Φ 1)) (hm : IsUnit (unknotFactor Φ (-1))) :
    tSeries Φ * JacobiSeries.recolour ℚ Empty.elim (unknotFactor Φ 1 * unknotFactor Φ (-1)) =
      gaussianIntegralAlong (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ)
        (JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
          (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty (Fin 2) bchPair
            (JacobiSeries.recolour ℚ Sum.inr (openSeries (completedChordsToJacobi ℚ
              (fun _ => false) (QTangleDecomposition.onComponent 0 (nu Φ) *
                QTangleDecomposition.onComponent 1 (nu Φ) * QTangleDecomposition.tangleT.withNu Φ
                  QTangleDecomposition.tangleT.numMinima)))))) := by
  rw [← withNu_succ_tangleT, tSeries, mul_right_comm, ← map_mul, mul_mul_mul_comm,
    Ring.inverse_mul_cancel _ hp, Ring.inverse_mul_cancel _ hm, one_mul, map_one, one_mul]
  rfl

/-- **The struts of `T(x₊, x₋)` are those of the identity**: `T` is the exponential of the strut
from `x₊` to `x₋` times a series without struts. -/
theorem isGaussianAlong_tSeries {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) :
    IsGaussianAlong (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)
      (JacobiSeries.recolour ℚ (Sum.inr ∘ Sum.elim (fun _ => 0) fun _ => 1) (tSeries Φ) :
        JacobiSeries ℚ (Empty ⊕ Fin 2)) := by
  have hQ := TKernel.isGaussianAlong_claspSeries hA hG
  let e : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 2 ⊕ Fin 2 :=
    { toFun := Sum.elim (Sum.elim Sum.inr fun _ => Sum.inl 1) fun _ => Sum.inl 0
      invFun := Sum.elim ![Sum.inr 0, Sum.inl (Sum.inr 0)] fun r => Sum.inl (Sum.inl r)
      left_inv := by decide
      right_inv := by decide }
  have hsub : (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℚ) 1 (1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ
      TKernel.claspMatrix).submatrix e e = TKernel.kernelMatrix TKernel.claspMatrix := by
    ext a b
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
      simp [e, TKernel.kernelMatrix, TKernel.minusStruts, TKernel.plusStruts, Matrix.one_apply,
        eq_comm]
  have h := isGaussianAlong_schur (IsGaussianAlong.recolour
    (id : Empty → Empty) e (by rw [hsub]; exact TKernel.isGaussianAlong_kernel hQ))
  have hinv : TKernel.claspMatrix⁻¹ = TKernel.claspMatrix := Matrix.inv_eq_right_inv (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TKernel.claspMatrix])
  have hm : (0 : Matrix (Fin 2) (Fin 2) ℚ) - 1 * TKernel.claspMatrix⁻¹ *
      (1 : Matrix (Fin 2) (Fin 2) ℚ)ᵀ = !![0, 1; 1, 0] := by
    rw [hinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, TKernel.claspMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hm] at h
  have hg := gaussianIntegralAlong_recolour
    (Sum.elim (Sum.elim Sum.inl fun _ => Sum.inr 1) fun _ => Sum.inr 0 :
      (Empty ⊕ Fin 1) ⊕ Fin 1 → Empty ⊕ Fin 2) (Equiv.refl (Fin 2))
    (show IsGaussianAlong (TKernel.claspMatrix.submatrix (Equiv.refl _) (Equiv.refl _))
      (JacobiSeries.recolour ℚ MiddleIntegral.integratedColours (TKernel.kernel Φ)) by
      rw [Equiv.coe_refl, Matrix.submatrix_id_id]
      exact TKernel.isGaussianAlong_kernel_integratedColours hQ)
  rw [Equiv.coe_refl, Matrix.submatrix_id_id, JacobiSeries.recolour_recolour_apply] at hg
  rw [JacobiSeries.recolour_recolour_apply] at h
  rw [TKernel.tSeries_eq_integral hQ rfl, JacobiSeries.recolour_recolour_apply]
  refine (congrArg (IsGaussianAlong _) ?_).mp h
  refine Eq.trans ?_ (hg.trans (congrArg (fun u => JacobiSeries.recolour ℚ u _) ?_))
  · refine congrArg (fun u => gaussianIntegralAlong _ (JacobiSeries.recolour ℚ u (TKernel.kernel Φ)))
      (funext fun x => ?_)
    rcases x with x | (x | x) | x <;> rfl
  · funext x
    rcases x with (x | x) | x
    · exact x.elim
    all_goals rfl

/-- The exponential of struts is its own `s`-reduction. -/
theorem sPart_expStruts {C : Type} [Fintype C] (M : Matrix C C ℚ) :
    JacobiSeries.sPart ℚ C (JacobiSeries.expStruts ℚ M) = JacobiSeries.expStruts ℚ M := by
  classical
  have hstrut : keep ℚ noVertices_stable (strutsOfMatrix ℚ M) = strutsOfMatrix ℚ M := by
    simp only [strutsOfMatrix, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    exact (keep_of _ _ _).trans (if_pos (inferInstanceAs (IsEmpty Empty)))
  refine GradedCompletion.ext fun d => ?_
  rw [JacobiSeries.sPart, GradedCompletion.component_mapL, JacobiSeries.expStruts,
    GradedCompletion.component_exp_ofHomogeneous_one, map_smul]
  congr 1
  induction d with
  | zero => rw [pow_zero, one_def, keep_of, if_pos (inferInstanceAs (IsEmpty (Fin 0)))]
  | succ d ih => rw [pow_succ, keep_mul, ih, hstrut]

/-- **The `s`-reduction of a Gaussian in all colours** that begins with the empty diagram is the
exponential of half its matrix. -/
theorem sPart_eq_expStruts {S : Type} [Fintype S] [DecidableEq S] {L : Matrix S S ℚ}
    {G : JacobiSeries ℚ (Empty ⊕ S)} (h0 : GradedCompletion.component _ 0 G = 1)
    (h : IsGaussianAlong L G) :
    JacobiSeries.sPart ℚ _ G =
      JacobiSeries.recolour ℚ Sum.inr (JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L)) := by
  classical
  have hP : JacobiSeries.sPart ℚ _ (gaussianRemainder L G) = 1 := by
    refine GradedCompletion.ext fun d => ?_
    rw [JacobiSeries.sPart, GradedCompletion.component_mapL]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [gaussianRemainder, GradedCompletion.component_zero_mul, h0, mul_one,
        JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.expStruts,
        GradedCompletion.component_zero_exp, map_one (DiagramSpace.recolour ℚ _),
        GradedCompletion.component_zero_one, one_def, keep_of,
        if_pos (inferInstanceAs (IsEmpty (Fin 0)))]
    rw [GradedCompletion.component_one, if_neg hd.ne']
    have hmem := JacobiSeries.mem_substantial.mp h.2 d
    set T : Set (Empty ⊕ S) := Set.range Sum.inr with hT
    have hfix : ∀ x ∈ substantialPart ℚ T, keep ℚ (isSubstantial_stable T) x = x := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, m, H, col, hH, rfl⟩ := hx
        rw [keep_of, if_pos hH]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb]
      | smul r a _ ha => rw [map_smul, ha]
    rw [← hfix _ hmem]
    refine degreePart_induction
      (P := fun z => keep ℚ noVertices_stable (keep ℚ (isSubstantial_stable T) z) = 0)
      (GradedCompletion.component_mem d _) (by simp) (fun n M _ _ H col hn => ?_)
      (fun a b ha hb => by simp only [map_add, ha, hb, add_zero])
      (fun r a ha => by simp only [map_smul, ha, smul_zero])
    rw [keep_of]
    split_ifs with hH
    · rw [keep_of, if_neg]
      intro hV
      have hM : IsEmpty M := ⟨fun l => by
        rcases hp : H.pair (Sum.inr l) with ⟨v, i⟩ | l'
        · exact hV.false v
        · have hall : ∀ c : Empty ⊕ S, c ∈ T := by
            rintro (c | c)
            exacts [c.elim, ⟨c, rfl⟩]
          exact hH l l' hp ⟨hall _, hall _⟩⟩
      obtain rfl : n = 0 := by
        rcases n with _ | n
        exacts [rfl, (hV.false (0 : Fin (n + 1))).elim]
      rw [Fintype.card_eq_zero] at hn
      omega
    · exact map_zero _
  rw [← expStruts_mul_gaussianRemainder L G, sPart_mul, sPart_recolour, sPart_expStruts, hP,
    mul_one]

/-- **The `s`-reduction of `T_g` is the identity `Id_g`**: one strut from `i⁺` to `i⁻` for every
handle, with coefficient `+1`. -/
theorem sPart_tGenus {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) (g : ℕ) :
    JacobiSeries.sPart ℚ _ (tGenus Φ g) = (TsA.id ℚ g).1 := by
  classical
  let u : Fin 1 ⊕ Fin 1 → Empty ⊕ Fin 2 := Sum.inr ∘ Sum.elim (fun _ => 0) fun _ => 1
  let v : Empty ⊕ Fin 2 → Fin 1 ⊕ Fin 1 := Sum.elim Empty.elim ![Sum.inl 0, Sum.inr 0]
  have hvu : v ∘ u = id := by
    funext x
    rcases x with x | x <;> simp [u, v, Subsingleton.elim x 0]
  have h1 : JacobiSeries.sPart ℚ _ (tSeries Φ) = GradedCompletion.exp
      (GradedCompletion.ofHomogeneous (degreePart ℚ (Fin 1 ⊕ Fin 1)) 1
        ⟨strut ℚ (Sum.inl 0) (Sum.inr 0), strut_mem_degreePart _ _⟩) := by
    have hT := sPart_eq_expStruts (by
      rw [JacobiSeries.recolour, GradedCompletion.component_map,
        component_zero_tSeries Φ hA.component_zero, map_one (DiagramSpace.recolour ℚ _)])
      (isGaussianAlong_tSeries hA hG)
    have hT' := congrArg (JacobiSeries.recolour ℚ v) hT
    rw [sPart_recolour, JacobiSeries.recolour_recolour_apply, hvu, JacobiSeries.recolour_id_apply,
      JacobiSeries.recolour_recolour_apply] at hT'
    rw [hT']
    refine GradedCompletion.ext fun d => ?_
    rw [JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.expStruts,
      GradedCompletion.component_exp_ofHomogeneous_one,
      GradedCompletion.component_exp_ofHomogeneous_one, map_smul, map_pow]
    congr 2
    have hS : strutsOfMatrix ℚ ((1 / 2 : ℚ) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)) =
        strut ℚ (0 : Fin 2) 1 := by
      simp only [strutsOfMatrix, Fin.sum_univ_two]
      simp [strut_swap (1 : Fin 2) 0]
      rw [← add_smul]
      norm_num
    simp only [hS, DiagramSpace.recolour_strut]
    rfl
  have hprod : ∀ (t : Finset (Fin g)),
      JacobiSeries.sPart ℚ _ (∏ i ∈ t,
        JacobiSeries.recolour ℚ (Sum.map (fun _ => i) fun _ => i) (tSeries Φ)) =
      GradedCompletion.exp (GradedCompletion.ofHomogeneous (degreePart ℚ (Fin g ⊕ Fin g)) 1
        (∑ i ∈ t, ⟨strut ℚ (Sum.inl i) (Sum.inr i), strut_mem_degreePart _ _⟩)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, map_zero, GradedCompletion.exp_zero]
      refine GradedCompletion.ext fun d => ?_
      rw [JacobiSeries.sPart, GradedCompletion.component_mapL, GradedCompletion.component_one]
      split_ifs
      · rw [one_def, keep_of, if_pos (inferInstanceAs (IsEmpty (Fin 0)))]
      · exact map_zero _
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, sPart_mul, ih, sPart_recolour, h1, map_add,
        GradedCompletion.exp_add
          (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one])
          (by rw [GradedCompletion.component_ofHomogeneous, if_neg Nat.zero_ne_one])
          (Commute.all _ _)]
      refine congrArg (· * _) (GradedCompletion.ext fun d => ?_)
      rw [JacobiSeries.recolour, GradedCompletion.component_map,
        GradedCompletion.component_exp_ofHomogeneous_one,
        GradedCompletion.component_exp_ofHomogeneous_one, map_smul, map_pow,
        DiagramSpace.recolour_strut]
      rfl
  rw [tGenus, hprod]
  refine congrArg GradedCompletion.exp (congrArg _ (Subtype.ext ?_))
  simp only [Submodule.coe_sum]

/-- The three struts `-(r₊—r₋) + (x₊—r₊) + (x₋—r₋)` of the integrand of `T(x₊, x₋)`. -/
def integrandStruts : degreePart ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) 1 :=
  ⟨-strut ℚ (Sum.inr 0) (Sum.inr 1) + strut ℚ (Sum.inl (Sum.inl 0)) (Sum.inr 0) +
      strut ℚ (Sum.inl (Sum.inr 0)) (Sum.inr 1),
    add_mem (add_mem (neg_mem (strut_mem_degreePart _ _)) (strut_mem_degreePart _ _))
      (strut_mem_degreePart _ _)⟩

/-- **The integrand of `T(x₊, x₋)`**: the two series `λ` glued to the clasp along `y±` have the
struts `[-(r₋—r₊) + (r₋—x₋) + (r₊—x₊)]`. -/
theorem sPart_integrand {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) :
    JacobiSeries.sPart ℚ _ (JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
      (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty (Fin 2) bchPair (claspSeries Φ))) =
      GradedCompletion.exp (GradedCompletion.ofHomogeneous (degreePart ℚ _) 1 integrandStruts) := by
  classical
  let f : (Fin 1 ⊕ Fin 1) ⊕ Fin 2 → Empty ⊕ ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) :=
    Sum.inr ∘ Sum.elim (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) (Sum.inl ∘ Sum.inl)
  let e : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 ≃ (Fin 1 ⊕ Fin 1) ⊕ Fin 2 :=
    { toFun := Sum.elim (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) (Sum.inl ∘ Sum.inl)
      invFun := Sum.elim (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)) (Sum.inl ∘ Sum.inl)
      left_inv := by rintro ((i | i) | i) <;> rfl
      right_inv := by rintro ((i | i) | i) <;> rfl }
  have hbch : JacobiSeries.recolour ℚ
      (Equiv.sumAssoc Empty ((Fin 2 ⊕ Fin 1) ⊕ Fin 1) (Fin 2)).symm TKernel.bchKernel =
        JacobiSeries.recolour ℚ (Sum.map f id) bchPair := by
    rw [TKernel.bchKernel, bchPair]
    simp only [map_mul, JacobiSeries.recolour_recolour_apply]
    refine congrArg₂ (· * ·) (congrArg (fun u => JacobiSeries.recolour ℚ u bchOpen) ?_)
      (congrArg (fun u => JacobiSeries.recolour ℚ u bchOpen) ?_) <;>
      funext i <;> fin_cases i <;> rfl
  have hmove := JacobiSeries.pairing_recolour_free (k := ℚ) (S := Fin 2) f (id : Empty → Empty)
    bchPair (claspSeries Φ)
  rw [Sum.map_id_id, JacobiSeries.recolour_id_apply] at hmove
  set P := JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty (Fin 2) bchPair (claspSeries Φ)
  have hback : JacobiSeries.recolour ℚ (Sum.elim Empty.elim e) (TKernel.glued Φ) =
      JacobiSeries.recolour ℚ (Sum.elim id Empty.elim) P := by
    rw [TKernel.glued, hbch, hmove]
    simp only [JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun u => JacobiSeries.recolour ℚ u P) (funext fun x => ?_)
    rcases x with ((x | x) | x) | x
    · rfl
    · rfl
    · rfl
    · exact x.elim
  have h0 : GradedCompletion.component _ 0 (TKernel.glued Φ) = 1 := by
    rw [TKernel.glued, hbch, hmove]
    simp only [JacobiSeries.recolour, GradedCompletion.component_map]
    rw [show GradedCompletion.component _ 0 P = 1 from ?_]
    · simp only [map_one]
    rw [JacobiSeries.component_pairing]
    simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one]
    rw [FirstTerms.component_zero_claspSeries Φ hG.component_zero, bchPair,
      GradedCompletion.component_zero_mul, JacobiSeries.recolour, GradedCompletion.component_map,
      JacobiSeries.recolour, GradedCompletion.component_map, FirstTerms.component_zero_bchOpen,
      map_one (DiagramSpace.recolour ℚ _), map_one (DiagramSpace.recolour ℚ _), one_mul,
      SmallPairings.pairing_one_one, DiagramSpace.one_def, DiagramSpace.degreeProj_of,
      if_pos (by simp)]
  rw [← hback, sPart_recolour, sPart_eq_expStruts h0
    (TKernel.isGaussianAlong_glued (TKernel.isGaussianAlong_claspSeries hA hG)),
    JacobiSeries.recolour_recolour_apply,
    show (Sum.elim Empty.elim e ∘ Sum.inr : _ → (Fin 1 ⊕ Fin 1) ⊕ Fin 2) = e from rfl,
    JacobiSeries.recolour_expStruts, JacobiSeries.expStruts]
  refine congrArg GradedCompletion.exp (congrArg _ (Subtype.ext ?_))
  simp only [strutsOfMatrix, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  simp [e, integrandStruts, TKernel.kernelMatrix, TKernel.claspMatrix, TKernel.minusStruts,
    TKernel.plusStruts, strut_swap (Sum.inr (1 : Fin 2)) (Sum.inr 0),
    strut_swap (Sum.inr (0 : Fin 2)) (Sum.inl (Sum.inl (0 : Fin 1))),
    strut_swap (Sum.inr (1 : Fin 2)) (Sum.inl (Sum.inr (0 : Fin 1)))]
  module

/-- **The theta graphs of `U₊` and `U₋` cancel**: in `T(x₊, x₋)` the term of degree one is, at
`0`, that of the integral alone, the values of `U±` being opposite there. -/
theorem crossEval_component_one_tSeries (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) (a : ℚ)
    (hU : ∀ ε : ℤ, ε * ε = 1 → crossEval ℚ (fun _ => 0)
      (GradedCompletion.component _ 1 (unknotFactor Φ ε)) = a * ε) :
    crossEval ℚ (fun _ => 0) (GradedCompletion.component _ 1 (tSeries Φ)) =
      crossEval ℚ (fun _ => 0) (GradedCompletion.component _ 1
        (gaussianIntegralAlong (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ)
          (JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
            (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty (Fin 2) bchPair
              (claspSeries Φ))))) := by
  have hi : ∀ ε : ℤ, ε * ε = 1 → crossEval ℚ (fun _ => 0)
      (GradedCompletion.component _ 1 (Ring.inverse (unknotFactor Φ ε))) = -(a * ε) := by
    intro ε hε
    have hz := (InvariantSanity.component_zero_unknotFactor Φ h0 ε).1
    have e := congrArg (fun x => crossEval ℚ (fun _ => 0) (GradedCompletion.component _ 1 x))
      (Ring.mul_inverse_cancel _ (InvariantSanity.component_zero_unknotFactor Φ h0 ε).2)
    simp only [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, map_add,
      crossEval_mul, hz, crossEval_one, one_mul, hU ε hε,
      FirstTerms.component_zero_inverse_unknotFactor Φ h0, mul_one,
      GradedCompletion.component_one, if_neg Nat.one_ne_zero, map_zero] at e
    linarith
  have hI : GradedCompletion.component _ 0
      (gaussianIntegralAlong (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ)
        (JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
          (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty (Fin 2) bchPair
            (claspSeries Φ)))) = 1 := by
    have e := FirstTerms.component_zero_tSeries Φ h0
    rwa [tSeries, GradedCompletion.component_zero_mul, JacobiSeries.recolour,
      GradedCompletion.component_map, GradedCompletion.component_zero_mul,
      FirstTerms.component_zero_inverse_unknotFactor Φ h0,
      FirstTerms.component_zero_inverse_unknotFactor Φ h0, one_mul,
      map_one (DiagramSpace.recolour ℚ _), one_mul] at e
  rw [tSeries]
  simp only [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, map_add,
    map_mul, crossEval_mul, JacobiSeries.recolour, GradedCompletion.component_map,
    crossEval_recolour, hI, crossEval_one, FirstTerms.component_zero_inverse_unknotFactor Φ h0,
    map_one, one_mul, mul_one]
  have e1 := hi 1 (by norm_num)
  have e2 := hi (-1) (by norm_num)
  push_cast at e1 e2
  erw [e1, e2]
  ring

/-- **`T_g` is top-substantial**, as its composition with the values needs. -/
theorem tGenus_mem_topSubstantial {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) (g : ℕ) : tGenus Φ g ∈ topSubstantial ℚ g g :=
  TKernel.tGenus_mem_topSubstantial (TKernel.isGaussianAlong_claspSeries hA hG) g

/-- **The cube with no handles has the value `1`**, the identity. -/
theorem isLMOValue_cube {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) : IsLMOValue Φ 1 1 (Quot.mk _ cubeCobordism) (TsA.id ℚ 0) := by
  refine isLMOValue_zero_iff.2 ⟨⟨hA, hG, rfl, rfl, _, rfl, isLagrangian_cubeCobordism⟩,
    cubeCobordism, rfl, ?_⟩
  have e : (TsA.id ℚ 0).1 = 1 := by
    simp only [TsA.id, Fin.sum_univ_zero]
    rw [show (⟨0, _⟩ : degreePart ℚ (Fin 0 ⊕ Fin 0) 1) = 0 from rfl, map_zero,
      GradedCompletion.exp_zero]
  rw [e]
  exact InvariantSanity.isUnnormalizedLMOValue_cube Φ

/-- A cobordism from `F_0` presented in a homology cube is Lagrangian, having no top arcs. -/
theorem isLagrangian_of_presents_zero {f : ℕ} {T : BottomTopTangle 0 f} {M : Cobordism 0 f}
    (hc : T.toCobordism.IsHomologyCube) (hM : T.Presents M) : M.IsLagrangian := by
  obtain ⟨L, hL, -⟩ := T.existsUnique_isLinkingMatrix hc
  exact Cobordism.IsLinkingMatrix.isLagrangian ⟨T, hc, hM, hL⟩ fun i => i.elim0

/-- **The trivial cobordism from `F_0` to `F_1` has the value `1`**: `Z̃(η) = ∅` of the source. -/
theorem isLMOValue_bottomArc {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) :
    ∃ (M : Cobordism 0 1) (z : TsA ℚ 0 1), (twistedBottomTangle 0).Presents M ∧ z.1 = 1 ∧
      IsLMOValue Φ 1 (NonAssocWord.of ()) (Quot.mk _ M) z := by
  obtain ⟨M, hM, hu⟩ := InvariantSanity.isUnnormalizedLMOValue_bottomArc Φ
  exact ⟨M, ⟨1, JacobiSeries.one_mem_substantial _⟩, hM, rfl,
    isLMOValue_zero_iff.2 ⟨⟨hA, hG, rfl, rfl, M, rfl,
      isLagrangian_of_presents_zero (SurgerySanity.arc_isSurgeryPresentation 0).1 hM⟩, M, rfl, hu⟩⟩

/-- **A class of no homology cube has no value.** -/
theorem exists_not_isLMOValue (Φ : CompletedChordAlgebra ℚ (Fin 3)) :
    ∃ c : CobordismClass 0 0, ∀ w v z, ¬ IsLMOValue Φ w v c z := by
  obtain ⟨B, hB⟩ := exists_not_isHomologyCube
  refine ⟨Quot.mk _ B, fun w v z h => hB ?_⟩
  obtain ⟨-, M, hM, hu⟩ := isLMOValue_zero_iff.1 h
  have hc : ∀ N N' : Cobordism 0 0, N.Equivalent N' → N.IsHomologyCube = N'.IsHomologyCube := by
    rintro N N' ⟨F, -⟩
    exact propext (AlgebraicTopology.hasHomologyOfPoint_congr ℤ F)
  exact (congrArg (Quot.lift Cobordism.IsHomologyCube hc) hM).mp
    (InvariantSanity.isHomologyCube_of_isUnnormalizedLMOValue hu)

/-- **Only an associator has values**: the constant series `2` has none. -/
theorem not_isLMOValue_two {g f : ℕ} (w v : NonAssocWord Unit) (c : CobordismClass g f)
    (z : TsA ℚ g f) : ¬ IsLMOValue (algebraMap ℚ _ 2) w v c z := fun h => by
  have e := h.1.2.1.component_zero
  rw [GradedCompletion.component_algebraMap, if_pos rfl] at e
  exact absurd (congrArg (ChordAlgebra.counit ℚ (Fin 3)) e) (by norm_num)

/-- **The words belong to the cobordism**: between `F_1` and `F_1` empty words give no value. -/
theorem not_isLMOValue_words (Φ : CompletedChordAlgebra ℚ (Fin 3)) (c : CobordismClass 1 1)
    (z : TsA ℚ 1 1) : ¬ IsLMOValue Φ 1 1 c z := fun h => by
  exact absurd h.1.2.2.1 (by decide)

/-- **Both arcs of the clasp carry one more `ν`**: for the constant series `2`, whose `ν` is
`1 / 2`, the clasp begins with `1 / 8`, there being one minimum. -/
theorem component_zero_claspSeries_two :
    GradedCompletion.component _ 0 (claspSeries (algebraMap ℚ _ 2)) = (8⁻¹ : ℚ) • 1 := by
  have hnu : nu (algebraMap ℚ (CompletedChordAlgebra ℚ (Fin 3)) 2) =
      algebraMap ℚ (CompletedChordAlgebra ℚ (Fin 1)) 2⁻¹ := nu_algebraMap (by norm_num)
  set Z := QTangleDecomposition.tangleT.integralNu
    (algebraMap ℚ (CompletedChordAlgebra ℚ (Fin 3)) 2) (fun _ => true) with hZdef
  have hZ : Z.1 0 = (8⁻¹ : ℚ) • chordsToJacobi ℚ (fun _ : Fin 2 => false) 1 := by
    rw [hZdef, QTangleDecomposition.integralNu, completedChordsToJacobi_apply, QTangleDecomposition.withNu]
    unfold QTangleDecomposition.onComponent
    simp only [hnu, ← map_pow, AlgHom.commutes]
    rw [GradedCompletion.component_zero_mul, component_zero_compositeValue_tangleT (by norm_num),
      mul_one, ← Function.comp_def (algebraMap ℚ (CompletedChordAlgebra ℚ (Fin 2))), ← List.map_map,
      ← map_list_prod, GradedCompletion.component_algebraMap, if_pos rfl,
      Algebra.algebraMap_eq_smul_one, map_smul, Finset.prod_map_toList, Fin.prod_univ_two,
      show QTangleDecomposition.tangleT.numMinima 0 = 1 by decide,
      show QTangleDecomposition.tangleT.numMinima 1 = 0 by decide]
    norm_num
    rfl
  let Z' := completedChordsToJacobi ℚ (fun _ : Fin 2 => false) (1 : CompletedChordAlgebra ℚ (Fin 2))
  have hZ' : Z'.1 0 = chordsToJacobi ℚ (fun _ : Fin 2 => false) 1 := by
    rw [completedChordsToJacobi_apply, GradedCompletion.component_zero_one]
  have h : GradedCompletion.component _ 0 (openSeries Z) =
      (8⁻¹ : ℚ) • GradedCompletion.component _ 0 (openSeries Z') := by
    simp only [openSeries, component_ofOpenSeries, hZ, hZ', map_smul]
  rw [claspSeries, ← hZdef, JacobiSeries.recolour, GradedCompletion.component_map, h,
    component_zero_openSeries Z' hZ', map_smul, map_one (DiagramSpace.recolour ℚ _)]

/-- **`T` carries one more `ν` on both arcs and the inverses of both unknot factors**: for the
constant series `2`, where the clasp begins with `1 / 8` and each of `U±` with `1 / 4`, it begins
with `4 · 4 / 8 = 2`. -/
theorem component_zero_tSeries_two :
    GradedCompletion.component _ 0 (tSeries (algebraMap ℚ _ 2)) = (2 : ℚ) • 1 := by
  set Φ : CompletedChordAlgebra ℚ (Fin 3) := algebraMap ℚ _ 2
  have hU : ∀ ε : ℤ, GradedCompletion.component _ 0 (Ring.inverse (unknotFactor Φ ε)) = (4 : ℚ) • 1 := by
    intro ε
    obtain ⟨h1, hu⟩ := InvariantSanity.component_zero_unknotFactor 1
      GradedCompletion.component_zero_one ε
    have e : unknotFactor Φ ε = ((2⁻¹ : ℚ) * 2⁻¹) • unknotFactor 1 ε :=
      InvariantSanity.unknotFactor_algebraMap (by norm_num) ε
    have hu' : IsUnit (unknotFactor Φ ε) := by
      rw [e, Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.2 (by norm_num)).map _).mul hu
    have e2 := congrArg (GradedCompletion.component _ 0) (Ring.mul_inverse_cancel _ hu')
    rw [GradedCompletion.component_zero_mul, e, map_smul, h1, smul_mul_assoc, one_mul,
      GradedCompletion.component_zero_one, ← e] at e2
    have e3 := congrArg (fun x => (4 : ℚ) • x) e2
    rw [smul_smul, show (4 : ℚ) * (2⁻¹ * 2⁻¹) = 1 by norm_num, one_smul] at e3
    exact e3
  have hp : GradedCompletion.component _ 0 (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty
      (Fin 2) bchPair (claspSeries Φ)) = (8⁻¹ : ℚ) • 1 := by
    rw [JacobiSeries.component_pairing]
    simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one]
    rw [component_zero_claspSeries_two, bchPair, GradedCompletion.component_zero_mul,
      JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.recolour,
      GradedCompletion.component_map, component_zero_bchOpen,
      map_one (DiagramSpace.recolour ℚ _), map_one (DiagramSpace.recolour ℚ _), one_mul, map_smul,
      map_smul, SmallPairings.pairing_one_one, DiagramSpace.one_def, DiagramSpace.degreeProj_of,
      if_pos (by simp)]
  have hI := component_zero_gaussianIntegralAlong (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ)
    ((8 : ℚ) • JacobiSeries.recolour ℚ (Sum.elim id Empty.elim)
      (JacobiSeries.pairing ℚ ((Fin 1 ⊕ Fin 1) ⊕ Fin 2) Empty (Fin 2) bchPair (claspSeries Φ)))
    (by rw [map_smul, JacobiSeries.recolour, GradedCompletion.component_map, hp, map_smul,
          map_one (DiagramSpace.recolour ℚ _), smul_smul]; norm_num)
  rw [gaussianIntegralAlong, gaussianRemainder, mul_smul_comm, map_smul, LinearMap.smul_apply,
    map_smul, map_smul] at hI
  have hI' := congrArg (fun x => (8⁻¹ : ℚ) • x) hI
  rw [smul_smul, show (8⁻¹ : ℚ) * 8 = 1 by norm_num, one_smul] at hI'
  rw [tSeries, GradedCompletion.component_zero_mul, JacobiSeries.recolour,
    GradedCompletion.component_map, GradedCompletion.component_zero_mul, hU, hU]
  erw [hI']
  simp only [map_smul, map_one (DiagramSpace.recolour ℚ _), mul_smul_comm,
    smul_smul, mul_one]
  norm_num

section Values

open CompositeKernel

variable {g f : ℕ}

/-- Gluing `T_g` changes no strut. -/
theorem sPart_comp_tGenus {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) (u : TsA ℚ g f) (t : TsA ℚ g g) (ht : t.1 = tGenus Φ g) :
    JacobiSeries.sPart ℚ _ (TsA.comp u t).1 = JacobiSeries.sPart ℚ _ u.1 := by
  have hts : JacobiSeries.sPart ℚ _ t.1 = JacobiSeries.sPart ℚ _ (TsA.id ℚ g).1 := by
    rw [ht, FiniteTypeFoundations.sPart_tGenus hA hG, ← expStruts_swapMatrix,
      FiniteTypeFoundations.sPart_expStruts]
  have hq : (t - TsA.id ℚ g).1 ∈ JacobiSeries.iFilter ℚ _ 1 := by
    rw [Submodule.coe_sub]
    exact sub_mem_iFilter_one hts
  have h0 : u.1 ∈ JacobiSeries.iFilter ℚ _ 0 := by simp [JacobiSeries.iFilter]
  have e : TsA.comp u t = u + TsA.comp u (t - TsA.id ℚ g) := by
    conv_lhs => rw [← add_sub_cancel (TsA.id ℚ g) t]
    rw [TsA.comp_add, TsA.comp_id]
  have h1 : (TsA.comp u (t - TsA.id ℚ g)).1 ∈ JacobiSeries.iFilter ℚ _ (0 + 1) :=
    TsA.iFilter_comp h0 hq
  rw [Nat.zero_add] at h1
  generalize TsA.comp u (t - TsA.id ℚ g) = r at e h1
  refine sPart_eq_of_sub_mem_iFilter_one ?_
  rw [e]
  simpa using h1

/-- The struts of a top-substantial `χ⁻¹ Z(M)` are the exponential of half the linking matrix of
the tangle in a homology cube that presents `M`. -/
theorem exists_sPart_of_unnormalized {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) {w v : NonAssocWord Unit} {M : Cobordism g f} {u : TsA ℚ g f}
    (hM : IsUnnormalizedLMOValue Φ w v M u.1) :
    ∃ L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ,
      L.IsSymm ∧ M.IsLinkingMatrix L ∧ JacobiSeries.sPart ℚ _ u.1 =
        JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map ((↑) : ℤ → ℚ)) := by
  obtain ⟨T, hTM, hcube, k, S, Lk, D, hS, hLk, hD, -, -, hu⟩ := hM
  obtain ⟨U, C, hU, h1, hW⟩ := readsLinking hA hG T S Lk D hS.2 hLk hD
  obtain ⟨L, hTL, -⟩ := T.existsUnique_isLinkingMatrix hcube
  have hsymm : Lk.IsSymm := by
    obtain ⟨-, G, -, hg, -⟩ := id hu
    exact Matrix.IsSymm.ext fun i j => by simpa using hg.1.apply i j
  have hdet : Lk.det ≠ 0 := fun h => hu.1 (by
    rw [show Lk.map ((↑) : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix Lk from rfl,
      ← RingHom.map_det, h, map_zero])
  have hLW := hW L hcube hdet hTL
  have hLs : L.IsSymm := by
    have : (L.map ((↑) : ℤ → ℚ)).IsSymm := by
      rw [hLW]
      exact (hU.map _).sub (Matrix.IsSymm.ext fun i j => by
        have h := congrFun (congrFun (Matrix.transpose_mul (C.map ((↑) : ℤ → ℚ) *
          (Lk.map ((↑) : ℤ → ℚ))⁻¹) (C.map ((↑) : ℤ → ℚ))ᵀ) i) j
        rw [Matrix.transpose_apply, Matrix.transpose_transpose, Matrix.transpose_mul,
          Matrix.transpose_nonsing_inv, (hsymm.map _).eq, ← Matrix.mul_assoc] at h
        exact h)
    exact Matrix.IsSymm.ext fun i j => Int.cast_injective (this.apply i j)
  refine ⟨L, hLs, ⟨T, hcube, hTM, hTL⟩, ?_⟩
  refine sPart_of_isSurgeryValue hG (closed_of_presents hD) (hU.map _) hsymm
    (C := C.map (↑)) (fun a b => (h1 a b).trans ?_) hLW.symm hu
  rcases a with a | a <;> rcases b with b | b <;> rfl

/-- **The `s`-reduction of a value is `[Lk / 2]`**: a class with a value is presented in a homology
cube, and the struts of the value are the exponential of half the linking matrix. -/
theorem exists_sPart_of_isLMOValue {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) {w v : NonAssocWord Unit} {c : CobordismClass g f} {z : TsA ℚ g f}
    (hz : IsLMOValue Φ w v c z) :
    ∃ (M : Cobordism g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ),
      Quot.mk _ M = c ∧ L.IsSymm ∧ M.IsLinkingMatrix L ∧ JacobiSeries.sPart ℚ _ z.1 =
        JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • L.map ((↑) : ℤ → ℚ)) := by
  obtain ⟨-, M, u, t, hM, hu, ht, rfl⟩ := hz
  obtain ⟨L, hLs, hL, hs⟩ := exists_sPart_of_unnormalized hA hG hu
  exact ⟨M, L, hM, hLs, hL, (sPart_comp_tGenus hA hG u t ht).trans hs⟩

/-- A combination of struts without a pair of top ends kills the vectors on top colours. -/
theorem matrix_inl_inl_eq_zero {z : TsA ℚ g f} {A : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (hA : A.IsSymm) (hz : JacobiSeries.sPart ℚ _ z.1 =
      JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • A.map ((↑) : ℤ → ℚ))) (i j : Fin g) :
    A (Sum.inl i) (Sum.inl j) = 0 := by
  classical
  set W : Matrix (ArcIndex g f) (ArcIndex g f) ℚ := (1 / 2 : ℚ) • A.map ((↑) : ℤ → ℚ) with hW
  let P := keep ℚ (isSubstantial_stable (C := ArcIndex g f) (Set.range Sum.inl))
  have hkeep : ∀ x ∈ substantialPart ℚ (Set.range (Sum.inl : Fin g → ArcIndex g f)),
      keep ℚ noVertices_stable x ∈ substantialPart ℚ (Set.range Sum.inl) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, m, G, col, hG', rfl⟩ := hy
      rw [keep_of]
      split_ifs
      exacts [of_mem_substantialPart hG', zero_mem _]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  have hmem : strutsOfMatrix ℚ W ∈ substantialPart ℚ (Set.range Sum.inl) := by
    have h1 := congrArg (GradedCompletion.component _ 1) hz
    rw [JacobiSeries.sPart, GradedCompletion.component_mapL, JacobiSeries.expStruts,
      GradedCompletion.component_exp_ofHomogeneous_one, Nat.factorial_one, pow_one, Nat.cast_one,
      inv_one, map_one, one_smul] at h1
    rw [show strutsOfMatrix ℚ W = _ from h1.symm]
    exact hkeep _ (JacobiSeries.mem_substantial.mp z.2 1)
  have hstrut : ∀ x y : ArcIndex g f, P (strut ℚ x y) =
      if x.isLeft ∧ y.isLeft then 0 else strut ℚ x y := fun x y => by
    refine (keep_of _ _ _).trans ?_
    have hiff : _ ↔ ¬ (x ∈ Set.range Sum.inl ∧ y ∈ Set.range Sum.inl) :=
      isSubstantial_strut_iff (Set.range (Sum.inl : Fin g → ArcIndex g f)) x y
    by_cases hb : x.isLeft ∧ y.isLeft
    · rw [if_pos hb]
      refine if_neg fun h => hiff.1 h ?_
      rcases x with x | x <;> rcases y with y | y <;> simp_all
    · rw [if_neg hb]
      refine if_pos (hiff.2 fun h => hb ?_)
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := h
      exact ⟨rfl, rfl⟩
  have hP : P (strutsOfMatrix ℚ W) = strutsOfMatrix ℚ W :=
    JacobiCategoryTopSubstantialSanity.keep_eq_self hmem
  have key : ∀ v : ArcIndex g f → Fin 3 → ℚ, (∀ b, v (.inr b) = 0) →
      ∑ a : Fin g, ∑ b : Fin g, W (.inl a) (.inl b) * ∑ c, v (.inl a) c * v (.inl b) c = 0 := by
    intro v hv
    have e := congrArg (crossEval ℚ v) hP
    simp only [strutsOfMatrix, map_sum, map_smul, hstrut, apply_ite (crossEval ℚ v), map_zero,
      crossEval_strut, smul_eq_mul] at e
    simpa [Fintype.sum_sum_type, hv] using e.symm
  have hdiag : ∀ a : Fin g, A (.inl a) (.inl a) = 0 := fun a => by
    have := key (fun x c => if x = .inl a ∧ c = 0 then 1 else 0) (fun b => by ext c; simp)
    simpa [Fin.sum_univ_three, hW] using this
  by_cases hij : i = j
  · exact hij ▸ hdiag i
  · have := key (fun x c => if c = 0 then (if x = .inl i then 1 else 0) +
      (if x = .inl j then 1 else 0) else 0) (fun b => by ext c; simp)
    simp [hW, mul_add, Finset.sum_add_distrib, hdiag,
      hA.apply (.inl i) (.inl j)] at this
    exact this

/-- **Only Lagrangian cobordisms can have values**: a top-substantial `χ⁻¹ Z` sees that the top
arcs do not link, so the condition on the class drops nothing. -/
theorem isLagrangian_of_unnormalized {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {w v : NonAssocWord Unit} {M : Cobordism g f}
    {u : TsA ℚ g f} (hu : IsUnnormalizedLMOValue Φ w v M u.1) : M.IsLagrangian := by
  obtain ⟨L, hLs, hL, hs⟩ := exists_sPart_of_unnormalized hA hG hu
  exact hL.isLagrangian (matrix_inl_inl_eq_zero hLs hs)

/-- **A class which agrees with the product in homology has the `s`-reduction of the identity.** -/
theorem sPart_of_isLMOValue_cylinder {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {w v : NonAssocWord Unit} {M : Cobordism g g}
    (hM : firstHomologyMap M.top = firstHomologyMap M.bottom) {z : TsA ℚ g g}
    (hz : IsLMOValue Φ w v (CobordismClass.mk M) z) :
    JacobiSeries.sPart ℚ _ z.1 = (TsA.id ℚ g).1 := by
  rw [sPart_eq_of_sub_mem_iFilter_one
    (sub_id_mem_iFilter_of_isLMOValue hA hG (readsLinking hA hG) hM hz),
    ← expStruts_swapMatrix, FiniteTypeFoundations.sPart_expStruts]

/-- The clasp `T₁` with its arcs named as in a bottom-top tangle of type `(1, 1)`. -/
def claspArcs : QTangleDecomposition (ArcIndex 1 1 ⊕ Fin 0) :=
  (QTangleDecomposition.tangleT.renamed
    ((Equiv.prodUnique (Fin 2) (Fin 1)).symm.trans (claspArc 1))).renamed
    (Equiv.sumEmpty (ArcIndex 1 1) (Fin 0)).symm

/-- **Real example in genus one**: the cobordism of the clasp of a top and a bottom arc has a
value, `χ⁻¹ Z` of the clasp glued to `T_1`, whose struts are `exp(-(1⁺—1⁻))`, the clasp linking
`-1` times. -/
theorem exists_isLMOValue_clasp {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) :
    ∃ (M : Cobordism 1 1) (z : TsA ℚ 1 1), (claspBottomTop 1).Presents M ∧ M.IsLagrangian ∧
      IsLMOValue Φ (NonAssocWord.of ()) (NonAssocWord.of ()) (Quot.mk _ M) z ∧
      JacobiSeries.sPart ℚ _ z.1 = JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • -swapMatrix 1) := by
  obtain ⟨S, hS, hc⟩ := exists_isClaspTangle 1
  have hP := isSurgeryPresentation_claspBottomTop hS
  obtain ⟨M, hM⟩ := BottomTopTangle.exists_presents (claspBottomTop 1)
  have hD : claspArcs.Presents (presentationComponents 1 1 0) S := by
    have h := (presents_tangleT hc).renamed
      (Equiv.sumEmpty (ArcIndex 1 1) (Fin 0)).symm
    refine (congrArg (fun e => claspArcs.Presents e S) (Equiv.ext fun x => ?_)).mp h
    rcases x with x | x
    exacts [rfl, x.elim0]
  have hLk : IsCircleLinkingMatrix S (0 : Matrix (Fin 0) (Fin 0) ℤ) :=
    ⟨1, one_pos, fun _ _ i => i.elim0⟩
  obtain ⟨U, C, hU, hW⟩ := hD.exists_linkingMatrix hP hLk
  have hUv : U.map ((↑) : ℤ → ℚ) = -swapMatrix 1 := by
    have e : ∀ a b, claspArcs.writhe (.inl a) (.inl b) = if a = b then 0 else -2 := by decide
    ext a b
    have h := hW (.inl a) (.inl b)
    rw [e a b, Matrix.fromBlocks_apply₁₁] at h
    rcases a with a | a <;> rcases b with b | b <;> obtain rfl : a = 0 := Subsingleton.elim _ _ <;>
      obtain rfl : b = 0 := Subsingleton.elim _ _ <;> simp [swapMatrix] at h ⊢ <;>
      exact_mod_cast (show _ = (_ : ℤ) by omega)
  have hW0 : U.map ((↑) : ℤ → ℚ) - C.map ((↑) : ℤ → ℚ) *
      ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℚ))⁻¹ * (C.map ((↑) : ℤ → ℚ))ᵀ =
      -swapMatrix 1 := by
    rw [hUv]
    ext a b
    simp
  have h1 : ∀ x y, TangleSpace.chordCount ℚ (skeletonKinds claspArcs.closed) x y
      ((claspArcs.integralNu Φ Sum.isRight).1 1) = (if x = y then (1 / 2 : ℚ) else 1) *
        Matrix.fromBlocks (U.map ((↑) : ℤ → ℚ)) (C.map (↑)) (C.map (↑))ᵀ
          ((0 : Matrix (Fin 0) (Fin 0) ℤ).map (↑)) x y := fun x y => by
    rw [claspArcs.chordCount_integralNu hA hG, hW]
    rcases x with x | x <;> rcases y with y | y <;> first | exact x.elim0 | exact y.elim0 | skip
    rw [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁, Matrix.map_apply]
    split_ifs <;> push_cast <;> ring
  obtain ⟨u, hu⟩ := exists_isSurgeryValue hG (hU.map _) (Matrix.IsSymm.ext fun i => i.elim0)
    (by simp) h1 (fun i j => by rw [hW0]; simp [swapMatrix])
  let t : TsA ℚ 1 1 := ⟨_, tGenus_mem_topSubstantial hA hG 1⟩
  have hn : IsUnnormalizedLMOValue Φ (NonAssocWord.of ()) (NonAssocWord.of ()) M u.1 :=
    ⟨claspBottomTop 1, hM, SurgerySanity.isHomologyCube_of_noLink hP, 0, S, 0, claspArcs,
      ⟨SurgerySanity.isHomologyCube_of_noLink hP, hP⟩, hLk, hD, rfl, rfl, hu⟩
  have hML := isLagrangian_of_unnormalized hA hG hn
  have hz : IsLMOValue Φ (NonAssocWord.of ()) (NonAssocWord.of ()) (Quot.mk _ M)
      (TsA.comp u t) := ⟨⟨hA, hG, rfl, rfl, M, rfl, hML⟩, M, u, t, rfl, hn, rfl, rfl⟩
  exact ⟨M, TsA.comp u t, hM, hML, hz,
    (sPart_comp_tGenus hA hG u t rfl).trans (sPart_of_isSurgeryValue hG (closed_of_presents hD)
      (hU.map _) (Matrix.IsSymm.ext fun i => i.elim0) h1 hW0 hu)⟩

/-- **Real example with a framing**: the cobordism from `F_0` to `F_1` of the unknotted bottom arc
with framing `n` has values, whose struts are `exp(n/2 (1⁻—1⁻))`. -/
theorem exists_isLMOValue_twistedArc {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) (n : ℤ) :
    ∃ (M : Cobordism 0 1) (z : TsA ℚ 0 1), (twistedBottomTangle n).Presents M ∧
      IsUnnormalizedLMOValue Φ 1 (NonAssocWord.of ()) M z.1 ∧
      IsLMOValue Φ 1 (NonAssocWord.of ()) (Quot.mk _ M) z ∧
      JacobiSeries.sPart ℚ _ z.1 =
        JacobiSeries.expStruts ℚ ((1 / 2 : ℚ) • Matrix.of fun _ _ => (n : ℚ)) := by
  have hP := (SurgerySanity.arc_isSurgeryPresentation n).2
  obtain ⟨D, hD, ht, hb⟩ := QTangleDecomposition.exists_presents_boundary hP 1 (NonAssocWord.of ())
    rfl rfl
  have hLk : IsCircleLinkingMatrix (twistedArcTangle n) (0 : Matrix (Fin 0) (Fin 0) ℤ) :=
    ⟨1, one_pos, fun _ _ i => i.elim0⟩
  obtain ⟨U, C, hU, h1, hW⟩ := readsLinking hA hG _ _ _ D hP hLk hD
  obtain ⟨u, hu⟩ := exists_isSurgeryValue hG (hU.map ((↑) : ℤ → ℚ))
    (Matrix.IsSymm.ext fun i => i.elim0) (C := C.map (↑)) (by simp)
    (fun a b => (h1 a b).trans (by
      rcases a with a | a <;> rcases b with b | b <;>
        first | exact a.elim0 | exact b.elim0 | rfl))
    (fun i => i.elim0)
  obtain ⟨M, hM⟩ := BottomTopTangle.exists_presents (twistedBottomTangle n)
  have hn : IsUnnormalizedLMOValue Φ 1 (NonAssocWord.of ()) M u.1 :=
    ⟨_, hM, (SurgerySanity.arc_isSurgeryPresentation n).1, 0, _, 0, D,
      SurgerySanity.arc_isSurgeryPresentation n, hLk, hD, ht, hb, hu⟩
  have hz : IsLMOValue Φ 1 (NonAssocWord.of ()) (Quot.mk _ M) u :=
    isLMOValue_zero_iff.2
      ⟨⟨hA, hG, rfl, rfl, M, rfl, isLagrangian_of_unnormalized hA hG hn⟩, M, rfl, hn⟩
  obtain ⟨N, L, hN, -, hL, hs⟩ := exists_sPart_of_isLMOValue hA hG hz
  obtain ⟨T, hT, hTN, hTL⟩ := hL
  have hTM := hTN.of_equivalent (Cobordism.equivalent_of_mk_eq hN)
  have h := hTL.eq_of_presents (LinkingMatrixSanity.twistedBottomTangle_isLinkingMatrix n).2
    hT hTM hM
  subst h
  exact ⟨M, u, hM, hn, hz, hs⟩

/-- **The value belongs to its class**: of two Lagrangian classes of bottom arcs with different
framings, one has a value that is none of the other's. -/
theorem exists_isLMOValue_not_other_class {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) :
    ∃ (c c' : LagrangianClass 0 1) (z : TsA ℚ 0 1),
      IsLMOValue Φ 1 (NonAssocWord.of ()) c.1 z ∧ ¬ IsLMOValue Φ 1 (NonAssocWord.of ()) c'.1 z := by
  obtain ⟨M, z, -, -, hz, hs⟩ := exists_isLMOValue_twistedArc hA hG 0
  obtain ⟨M', _, hM', -, hz', _⟩ := exists_isLMOValue_twistedArc hA hG 1
  refine ⟨⟨_, hz.1.2.2.2.2⟩, ⟨_, hz'.1.2.2.2.2⟩, z, hz, fun h => ?_⟩
  obtain ⟨N, L, hN, -, hL, hs'⟩ := exists_sPart_of_isLMOValue hA hG h
  obtain ⟨T, hT, hTN, hTL⟩ := hL
  have hTM := hTN.of_equivalent (Cobordism.equivalent_of_mk_eq hN)
  have e := hTL.eq_of_presents (LinkingMatrixSanity.twistedBottomTangle_isLinkingMatrix 1).2
    hT hTM hM'
  subst e
  have e := congrArg (fun x => crossEval ℚ (fun _ a => if a = 0 then 1 else 0)
    (GradedCompletion.component _ 1 x)) (hs.symm.trans hs')
  simp only [JacobiSeries.expStruts, GradedCompletion.component_exp_ofHomogeneous_one,
    Nat.factorial_one, pow_one, map_smul, strutsOfMatrix, map_sum, crossEval_strut] at e
  simp [Fintype.sum_sum_type] at e
  norm_num [Matrix.map] at e

/-- **A presentation with a link**: the ring with framing one in the cube, surgery on which gives
back the cube, has exactly one value on some diagram of it, which is a value of the cube and begins
with the empty diagram. -/
theorem exists_isKontsevichLMOValue_ring {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) :
    ∃ (D : QTangleDecomposition (ArcIndex 0 0 ⊕ Fin 1)) (z : TsA ℚ 0 0),
      D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1)))
        (FramedTangleB.twistedRing 1) ∧
      (∀ z', IsSurgeryValue Φ D !![1] z' ↔ z' = z.1) ∧
      IsKontsevichLMOValue Φ emptyTangle 1 1 z.1 ∧
      IsLMOValue Φ 1 1 (Quot.mk _ cubeCobordism) z ∧
      GradedCompletion.component _ 0 z.1 = 1 := by
  have hP := SurgerySanity.ring_one_isSurgeryPresentation.2
  obtain ⟨D, hD, ht, hb⟩ := QTangleDecomposition.exists_presents_boundary hP 1 1 rfl rfl
  have hLk : IsCircleLinkingMatrix (FramedTangleB.twistedRing 1) !![(1 : ℤ)] :=
    (SurgerySanity.twistedRing_isCircleLinkingMatrix_iff 1 _).2 rfl
  obtain ⟨U, C, hU, h1, -⟩ := readsLinking hA hG _ _ _ D hP hLk hD
  obtain ⟨u, hu⟩ := exists_isSurgeryValue (Lk := !![(1 : ℤ)]) hG (hU.map ((↑) : ℤ → ℚ))
    (Matrix.IsSymm.ext fun i j => by rw [Subsingleton.elim i j]) (C := C.map (↑)) (by simp)
    (fun a b => (h1 a b).trans (by
      rcases a with a | a <;> rcases b with b | b <;>
        first | exact isEmptyElim a | exact isEmptyElim b | rfl)) (fun i => i.elim0)
  have hK : IsKontsevichLMOValue Φ emptyTangle D.top D.bottom u.1 :=
    ⟨LMOExamples.isHomologyCube_emptyTangle, 1, _, _, D,
      SurgerySanity.ring_one_isSurgeryPresentation, hLk, hD, rfl, rfl, hu⟩
  rw [ht, hb] at hK
  exact ⟨D, u, hD, fun z' => ⟨fun h => IsSurgeryValue.eq (closed_of_presents hD) h hu,
      fun h => h ▸ hu⟩, hK, isLMOValue_zero_iff.2 ⟨⟨hA, hG, rfl, rfl, _, rfl,
        isLagrangian_cubeCobordism⟩, cubeCobordism, rfl, emptyTangle,
        BottomTopTanglePresentsSanity.emptyTangle_presents, hK⟩,
    FirstTerms.component_zero_of_isSurgeryValue hG.component_zero hu⟩

/-- **`T(x₊, x₋)` and `T_g` are group-like**, as the factors `U±` are. -/
theorem isGroupLike_series {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) (g : ℕ) :
    JacobiSeries.IsGroupLike (tSeries Φ) ∧ JacobiSeries.IsGroupLike (tGenus Φ g) :=
  ⟨isGroupLike_tSeries hA hG, isGroupLike_tGenus hA hG g⟩

/-- **Every value is group-like**, in every genus. -/
theorem isGroupLike_value {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hG : IsGroupLike Φ) {g f : ℕ} {w v : NonAssocWord Unit} {c : CobordismClass g f}
    {z : TsA ℚ g f} (hz : IsLMOValue Φ w v c z) : JacobiSeries.IsGroupLike z.1 :=
  isGroupLike_of_isLMOValue hA hG hz

/-- **The values of a cylinder in every genus** are the identity times the exponential of
connected diagrams with vertices: the normalisation leaves no disconnected remainder. -/
theorem yPart_of_isLMOValue_cylinder {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {g : ℕ} {M : Cobordism g g}
    (hM : firstHomologyMap M.top = firstHomologyMap M.bottom) {w v : NonAssocWord Unit}
    {z : TsA ℚ g g} (hz : IsLMOValue Φ w v (Quot.mk _ M) z) :
    z.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ z.1 ∧
      ∃ y, JacobiSeries.connectedPart ℚ _ y = y ∧
        y ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin g) 1 ∧
        JacobiSeries.yPart ℚ _ z.1 = GradedCompletion.exp y :=
  eq_id_mul_yPart_of_isLMOValue hA hG (readsLinking hA hG) hM hz

/-- **The role of the normalisation**: when an upper part is glued to a lower one through `g`
clasps, the integral along the two links and the clasps, times `U₊⁻¹ U₋⁻¹` for each of the clasps,
is the composition of the integrals of the parts through `T_g`. -/
theorem integral_composite_eq_comp_tGenus {g f h : ℕ} {K J : Type} [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {LK : Matrix K K ℚ} {BK : Matrix K (Fin g) ℚ} {UM : Matrix (Fin g) (Fin g) ℚ}
    {LJ : Matrix J J ℚ} {BJ : Matrix J (Fin g) ℚ} {UN : Matrix (Fin g) (Fin g) ℚ}
    {GM : JacobiSeries ℚ (Fin f ⊕ (K ⊕ Fin g))} {GN : JacobiSeries ℚ (Fin h ⊕ (J ⊕ Fin g))}
    (hM : IsGaussianAlong (Matrix.fromBlocks LK BK BKᵀ UM) GM)
    (hN : IsGaussianAlong (Matrix.fromBlocks LJ BJ BJᵀ UN) GN)
    (hK : LK.det ≠ 0) (hJ : LJ.det ≠ 0) (hUM : UM - BKᵀ * LK⁻¹ * BK = 0)
    (u : TsA ℚ g f) (t : TsA ℚ g g) (v : TsA ℚ h g) (ht : t.1 = tGenus Φ g)
    (hu : JacobiSeries.recolour ℚ Sum.swap u.1 =
      gaussianIntegralAlong LK (JacobiSeries.recolour ℚ CompositeIntegral.linkColours GM))
    (hv : v.1 =
      gaussianIntegralAlong LJ (JacobiSeries.recolour ℚ CompositeIntegral.linkColours GN)) :
    JacobiSeries.recolour ℚ Empty.elim
        ((Ring.inverse (unknotFactor Φ 1) * Ring.inverse (unknotFactor Φ (-1))) ^ g) *
      JacobiSeries.recolour ℚ (Sum.elim Empty.elim Sum.swap)
        (gaussianIntegralAlong (CompositeKernel.linkMatrix LK BK UM LJ BJ UN)
          (CompositeIntegral.integrand (TKernel.genusGlued Φ g) GM GN)) =
      (TsA.comp (TsA.comp u t) v).1 :=
  (CompositeKernel.gaussianIntegralAlong_integrand (TKernel.isGaussianAlong_claspSeries hA hG)
    hM hN hK hJ hUM u t v ht hu hv).2.2

end Values

end NormalizationSanity

end FiniteTypeFoundations

end
