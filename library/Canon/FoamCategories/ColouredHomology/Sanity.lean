import Canon.FoamCategories.ColouredHomology
import Canon.FoamCategories.MarkedWeb.Sanity
import Canon.Lemmas.FoamCategories.Comparison.FactorMorphic
import Canon.Lemmas.FurtherTheory.ColouredUnknot.Values
import Canon.Lemmas.FurtherTheory.FoamComparison.BraidMoves
import Canon.Lemmas.FurtherTheory.FoamComparison.QuantumParity
import Canon.Lemmas.FurtherTheory.FoamComparison.ReidemeisterOne
import Canon.Lemmas.FoamCategories.CrossingLine.Independence

/-!
# Tests of coloured Khovanov–Rozansky homology

Every mark of a diagram is the head of one piece and the tail of one piece, the signs, colours,
parities, degrees and differentials of crossings with the potential of their factorizations, the
homology of the unknot in all degrees, that of the unknot of any colour as the quotient by the
derivatives of the power sum, with all dimensions for colour `2` and `sl_4`, the invariance under
the three Reidemeister moves of forward strands, with the homology of unknots that cross
themselves, and the independence of the homology from the differentials chosen at the crossings.
-/

namespace FoamCat

namespace ColouredKRSanity

open Diagram.Layered ColouredKR MvPolynomial

/-- A factorization is free over the ring of the marks on the elements `xᵘ e_S`: each is
expanded as itself. -/
theorem expand_basisElement {B P : Type} {col : B → ℕ} {colP : P → ℕ} (W : MarkedWeb B col)
    (φ : B → P) (hφ : ∀ b, colP (φ b) = col b)
    (g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) :
    expand W φ hφ (basisElement ℚ W g) = Finsupp.single g 1 := by
  have h : W.innerCoeff ℚ (W.innerMonomial ℚ g.2) = Finsupp.single g.2 1 := by
    rw [MarkedWeb.innerCoeff, MarkedWeb.innerMonomial, rename_rename,
      show W.varSplit ∘ (fun v : W.InnerVar => (⟨Sum.inr v.1, v.2⟩ : W.Var)) = Sum.inl from rfl]
    have key : (sumAlgEquiv ℚ W.InnerVar W.BoundaryVar).toAlgHom.comp (rename Sum.inl) =
        mapAlgHom (Algebra.ofId ℚ (MvPolynomial W.BoundaryVar ℚ)) :=
      MvPolynomial.algHom_ext fun v => by simp
    have e : sumAlgEquiv ℚ W.InnerVar W.BoundaryVar (rename Sum.inl (monomial g.2 1)) =
        monomial g.2 1 := by
      refine (AlgHom.congr_fun key _).trans ?_
      simp [MvPolynomial.map_monomial]
    rw [e]
    rfl
  rw [expand, basisElement, Finsupp.sum_single_index (by simp [MarkedWeb.innerCoeff]), h]
  simp

/-- A forward strand of colour `1` for `sl_4`. -/
def strandA : Strand 4 :=
  ⟨1, by decide, by decide, true⟩

/-- A backward strand of colour `2` for `sl_4`. -/
def strandB : Strand 4 :=
  ⟨2, by decide, by decide, false⟩

/-- A Hopf link with the colours `1` and `2` and strands in both directions. -/
def hopf : LinkDiagram 4 :=
  ⟨[([], Piece.cup strandA, []),
    ([strandA], Piece.cup strandB, [strandA.reverse]),
    ([], Piece.cross strandA strandB false, [strandB.reverse, strandA.reverse]),
    ([], Piece.cross strandB strandA false, [strandB.reverse, strandA.reverse]),
    ([strandA], Piece.cap strandB.reverse, [strandA.reverse]),
    ([], Piece.cap strandA.reverse, [])],
   rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The marks of the Hopf link at which arcs end and crossings have their outgoing strands. -/
def hopfHeads : List (Point hopf) :=
  (ColouredKR.arcs hopf).map (fun A => A.1.1) ++
    (ColouredKR.crossings hopf).flatMap (fun C => [C.2.2.2.1 2, C.2.2.2.1 3])

/-- The marks of the Hopf link at which arcs start and crossings have their incoming strands. -/
def hopfTails : List (Point hopf) :=
  (ColouredKR.arcs hopf).map (fun A => A.1.2) ++
    (ColouredKR.crossings hopf).flatMap (fun C => [C.2.2.2.1 0, C.2.2.2.1 1])

/-- Every mark is the head of exactly one piece, so the potentials cancel. -/
theorem hopfHeads_nodup :
    hopfHeads.Nodup ∧ hopfHeads.length = Fintype.card (Point hopf) := by
  decide +kernel

/-- Every mark is the tail of exactly one piece. -/
theorem hopfTails_nodup :
    hopfTails.Nodup ∧ hopfTails.length = Fintype.card (Point hopf) := by
  decide +kernel

/-- The two crossings of the Hopf link are negative and the colours at the bottom left
alternate. -/
theorem crossings_hopf :
    (ColouredKR.crossings hopf).map (fun C => (C.1, C.2.1, C.2.2.1)) =
      [(1, 2, false), (2, 1, false)] := by
  decide +kernel

/-- The complex of the Hopf link has one tensor factor for each of its twelve arcs and one for
each of its two crossings. -/
theorem factors_hopf :
    (factors ℚ hopf fun _ _ _ _ _ => 0).length = 14 := by
  simp only [factors, List.length_append, List.length_map]
  decide +kernel

/-- A forward strand of colour `2` for `sl_4`. -/
def strandC : Strand 4 :=
  ⟨2, by decide, by decide, true⟩

/-- A Hopf link with the colours `1` and `2` and both strands upwards at the crossings. -/
def parallelHopf : LinkDiagram 4 :=
  ⟨[([], Piece.cup strandA, []),
    ([strandA], Piece.cup strandC, [strandA.reverse]),
    ([], Piece.cross strandA strandC false, [strandC.reverse, strandA.reverse]),
    ([], Piece.cross strandC strandA false, [strandC.reverse, strandA.reverse]),
    ([strandA], Piece.cap strandC.reverse, [strandA.reverse]),
    ([], Piece.cap strandA.reverse, [])],
   rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- With both strands upwards the same crossings are positive and start with the second strand at
the bottom left. -/
theorem crossings_parallelHopf :
    (ColouredKR.crossings parallelHopf).map (fun C => (C.1, C.2.1, C.2.2.1)) =
      [(2, 1, true), (1, 2, true)] := by
  decide +kernel

/-- The four marks of the crossings, as the layer boundary and the place in it, in the order bottom
left, bottom right, top left, top right of the crossing turned upwards: for two forward strands
the lower one starts at the bottom left, and for opposite directions the first one. -/
theorem corners_hopf :
    (ColouredKR.crossings parallelHopf).map
        (fun C => List.ofFn fun j => ((C.2.2.2.1 j).1.val, (C.2.2.2.1 j).2.val)) =
      [[(2, 1), (2, 0), (3, 1), (3, 0)], [(3, 1), (3, 0), (4, 1), (4, 0)]] ∧
    (ColouredKR.crossings hopf).map
        (fun C => List.ofFn fun j => ((C.2.2.2.1 j).1.val, (C.2.2.2.1 j).2.val)) =
      [[(2, 0), (3, 0), (2, 1), (3, 1)], [(4, 1), (3, 1), (4, 0), (3, 0)]] := by
  decide +kernel

/-- The marks of a crossing of two thin strands. -/
def thinCorners : Fin 4 → Fin 4 :=
  id

/-- The crossing factor of two thin strands for `sl_n`. -/
noncomputable def thinFactor (n : ℕ) (positive : Bool) :
    Factor ℚ (Σ p : Fin 4, Fin (cornerColour 1 1 p)) :=
  Factor.ofCrossing n 1 1 positive (fun _ _ => 0) thinCorners fun _ => rfl

/-- The first basis element of a state of the thin crossing. -/
noncomputable def thinGen (n : ℕ) (positive : Bool) (t : CrossingState 1 1) :
    (thinFactor n positive).Gen :=
  ⟨t, (∅, 0)⟩

/-- The degrees of Khovanov and Rozansky: at a right-handed crossing the wide edge sits in
degree `-1` shifted by `n`, counting the shift `-1` of the wide edge, and the oriented resolution
in degree `0` shifted by `n - 1`; at a left-handed one the signs change. -/
theorem degrees_thin (n : ℕ) :
    ((thinFactor n true).homDegree (thinGen n true ⟨1, by decide⟩) = -1 ∧
      (thinFactor n true).qDegree (thinGen n true ⟨1, by decide⟩) = n - 1) ∧
    ((thinFactor n true).homDegree (thinGen n true ⟨0, by decide⟩) = 0 ∧
      (thinFactor n true).qDegree (thinGen n true ⟨0, by decide⟩) = n - 1) ∧
    ((thinFactor n false).homDegree (thinGen n false ⟨0, by decide⟩) = 0 ∧
      (thinFactor n false).qDegree (thinGen n false ⟨0, by decide⟩) = 1 - n) ∧
    ((thinFactor n false).homDegree (thinGen n false ⟨1, by decide⟩) = 1 ∧
      (thinFactor n false).qDegree (thinGen n false ⟨1, by decide⟩) = -n - 1) := by
  have h1 : (crossingWeb 1 1 ⟨1, by decide⟩).shift = -1 := by decide
  have h0 : (crossingWeb 1 1 ⟨0, by decide⟩).shift = 0 := by decide
  simp only [thinFactor, thinGen, Factor.ofCrossing, Factor.homDegree, Factor.qDegree,
    basisDegree, MarkedWeb.genDegree, h1, h0, Finset.sum_empty, map_zero, commonColour,
    signOf, if_true, Bool.false_eq_true, if_false]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num <;> ring

/-- At a crossing of two strands of colour `2` the web with the rungs `t` has homological degree
`-t` if the crossing is positive and `t` otherwise, is even, and its lowest element has the
quantum degrees `2n - 4`, `2n - 6`, `2n - 6` and `4 - 2n`, `-2n`, `-2n - 2`: the shifts
`0`, `-3`, `-4` of the webs, `±(2 - t)` and the normalisation `±2 (n - 1)`. -/
theorem degrees_thick (n : ℕ) :
    let F := fun positive => Factor.ofCrossing (k := ℚ) n 2 2 positive (fun _ _ => 0)
      (colP := cornerColour 2 2) id (fun _ => rfl)
    ∀ t : CrossingState 2 2,
      ((F true).homDegree ⟨t, (∅, 0)⟩ = -(t.1 : ℤ) ∧ (F false).homDegree ⟨t, (∅, 0)⟩ = t.1 ∧
        (F true).parity ⟨t, (∅, 0)⟩ = 0) ∧
      (F true).qDegree ⟨t, (∅, 0)⟩ = ![2 * (n : ℤ) - 4, 2 * n - 6, 2 * n - 6] t.1 ∧
      (F false).qDegree ⟨t, (∅, 0)⟩ = ![4 - 2 * (n : ℤ), -2 * n, -2 * n - 2] t.1 := by
  have hs : ∀ t : CrossingState 2 2, (crossingWeb 2 2 t).shift = ![0, -3, -4] t.1 := by decide
  have hp : ((commonColour 2 2 : ℕ) : ZMod 2) = 0 := by decide
  intro F t
  refine ⟨?_, ?_⟩
  · simp [F, Factor.ofCrossing, Factor.homDegree, Factor.parity, signOf, hp]
    simp [commonColour]
  · simp [F, Factor.ofCrossing, Factor.qDegree, signOf, basisDegree, MarkedWeb.genDegree, hs,
      commonColour]
    obtain ⟨u, hu⟩ := t
    fin_cases u <;> simp <;> omega

/-- The differential of the complex of a positive crossing of two thin strands reads the family
only from the wide edge to the oriented resolution, which is last. -/
theorem delta_thin_positive (n : ℕ)
    (χ : ∀ t t' : CrossingState 1 1,
      (crossingWeb 1 1 t).Space ℚ →ₗ[ℚ] (crossingWeb 1 1 t').Space ℚ)
    (φ : Fin 4 → Fin 4) (hφ : ∀ i, cornerColour 1 1 (φ i) = cornerColour 1 1 i)
    (g : Finset (Fin (crossingWeb 1 1 ⟨0, by decide⟩).numRows) ×
      ((crossingWeb 1 1 ⟨0, by decide⟩).InnerVar →₀ ℕ))
    (g' : Finset (Fin (crossingWeb 1 1 ⟨1, by decide⟩).numRows) ×
      ((crossingWeb 1 1 ⟨1, by decide⟩).InnerVar →₀ ℕ)) :
    (Factor.ofCrossing n 1 1 true χ φ hφ).δ ⟨⟨0, by decide⟩, g⟩ = 0 ∧
      (Factor.ofCrossing n 1 1 true χ φ hφ).δ ⟨⟨1, by decide⟩, g'⟩ =
        (expand (crossingWeb 1 1 ⟨0, by decide⟩) φ hφ
          (χ ⟨1, by decide⟩ ⟨0, by decide⟩
            (basisElement ℚ (crossingWeb 1 1 ⟨1, by decide⟩) g'))).mapDomain
          (Sigma.mk (⟨0, by decide⟩ : CrossingState 1 1)) := by
  constructor <;> simp only [Factor.ofCrossing, Factor.δ]
  · refine Finset.sum_eq_zero fun t' _ => if_neg ?_
    simp [CrossingStep]
  · rw [Finset.sum_eq_single (⟨0, by decide⟩ : CrossingState 1 1)]
    · exact if_pos (by simp [CrossingStep])
    · intro t' _ ht
      refine if_neg fun h => ht ?_
      exact Subtype.ext (Fin.ext (by simpa [CrossingStep] using h))
    · simp

/-- A crossing of the colours `a`, `b` on its own four marks. -/
noncomputable def freeCrossing (n a b : ℕ) (positive : Bool) :
    Factor ℚ (Σ p : Fin 4, Fin (cornerColour a b p)) :=
  Factor.ofCrossing n a b positive (fun _ _ => 0) id fun _ => rfl

/-- Two thin strands make a crossing odd. -/
theorem parity_thin (n : ℕ) (positive : Bool) (t : CrossingState 1 1) :
    (freeCrossing n 1 1 positive).parity ⟨t, (∅, 0)⟩ = 1 := by
  simp [freeCrossing, Factor.ofCrossing, Factor.parity, commonColour]

/-- Two different colours get no normalisation: with the colours `2` and `1` in either order the
webs sit in the degrees `0` and `±1`, are even, and their lowest elements have the quantum degrees
`-2` in degree `0`, `-2` in degree `1` and `0` in degree `-1`. -/
theorem degrees_mixed (n : ℕ) :
    (∀ t : CrossingState 2 1,
      let g := fun positive => (freeCrossing n 2 1 positive)
      ((g true).parity ⟨t, (∅, 0)⟩ = 0 ∧ (g true).homDegree ⟨t, (∅, 0)⟩ = ![(1 : ℤ), 0] t.1 ∧
        (g false).homDegree ⟨t, (∅, 0)⟩ = ![(-1 : ℤ), 0] t.1) ∧
      (g true).qDegree ⟨t, (∅, 0)⟩ = -2 ∧ (g false).qDegree ⟨t, (∅, 0)⟩ = ![(0 : ℤ), -2] t.1) ∧
    ∀ t : CrossingState 1 2,
      let g := fun positive => (freeCrossing n 1 2 positive)
      ((g true).parity ⟨t, (∅, 0)⟩ = 0 ∧ (g true).homDegree ⟨t, (∅, 0)⟩ = ![(2 : ℤ), 1, 0] t.1) ∧
      (g true).qDegree ⟨t, (∅, 0)⟩ = -2 ∧
        (g false).qDegree ⟨t, (∅, 0)⟩ = ![(0 : ℤ), 0, -2] t.1 := by
  have hs : ∀ t : CrossingState 2 1, (crossingWeb 2 1 t).shift = ![-1, -2] t.1 := by decide
  have hs' : ∀ t : CrossingState 1 2, (crossingWeb 1 2 t).shift = ![0, -1, -2] t.1 := by decide
  refine ⟨fun t => ?_, fun t => ?_⟩ <;> obtain ⟨u, hu⟩ := t <;> fin_cases u <;>
    simp [freeCrossing, Factor.ofCrossing, Factor.parity, Factor.homDegree, Factor.qDegree,
      basisDegree, MarkedWeb.genDegree, hs, hs', commonColour, signOf] at hu ⊢
/-- The square of the differential of the factorizations of a thin crossing is the potential
`x₂^{n+1} + x₃^{n+1} - x₀^{n+1} - x₁^{n+1}` of its four marks. -/
theorem d_sq_thin (n : ℕ) (positive : Bool) (g : (freeCrossing n 1 1 positive).Gen) :
    let x : Fin 4 → MvPolynomial (Σ p : Fin 4, Fin (cornerColour 1 1 p)) ℚ :=
      fun i => X ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩
    Finsupp.linearCombination (MvPolynomial (Σ p : Fin 4, Fin (cornerColour 1 1 p)) ℚ)
        (freeCrossing n 1 1 positive).d ((freeCrossing n 1 1 positive).d g) =
      Finsupp.single g (x 2 ^ (n + 1) + x 3 ^ (n + 1) - (x 0 ^ (n + 1) + x 1 ^ (n + 1))) := by
  intro x
  let C : Corners (cornerColour 1 1) := ⟨1, 1, positive, id, fun _ => rfl⟩
  have h := (Corners.isMorphic_factor (K := ℚ) n C (χ := fun _ _ => 0)
    fun t t' _ => ⟨fun p x => by simp, fun ε w x hx => by simp, by simp⟩).sq g
  have hp : powerSumInElementary ℚ 1 n = X 0 ^ (n + 1) :=
    MatrixFactorizationSanity.powerSumInElementary_eq_of_aeval_esymm ℚ 1 n (X 0 ^ (n + 1)) (by
      simp [esymm, psum, Finset.powersetCard_one])
  have e : ∀ i, boundaryPower ℚ (cornerColour 1 1) n i = x i ^ (n + 1) := fun i => by
    fin_cases i <;>
      exact (congrArg _ hp).trans ((map_pow _ _ _).trans (congrArg (· ^ (n + 1)) (aeval_X _ _)))
  simp only [C, e, id] at h
  exact h

/-- At a negative crossing of two thin strands the differential of the complex reads the family
only from the oriented resolution to the wide edge, which is last. -/
theorem delta_thin_negative (n : ℕ)
    (χ : ∀ t t' : CrossingState 1 1,
      (crossingWeb 1 1 t).Space ℚ →ₗ[ℚ] (crossingWeb 1 1 t').Space ℚ)
    (g : Finset (Fin (crossingWeb 1 1 ⟨0, by decide⟩).numRows) ×
      ((crossingWeb 1 1 ⟨0, by decide⟩).InnerVar →₀ ℕ))
    (g' : Finset (Fin (crossingWeb 1 1 ⟨1, by decide⟩).numRows) ×
      ((crossingWeb 1 1 ⟨1, by decide⟩).InnerVar →₀ ℕ)) :
    (Factor.ofCrossing (colP := cornerColour 1 1) n 1 1 false χ id fun _ => rfl).δ
        ⟨⟨1, by decide⟩, g'⟩ = 0 ∧
      (Factor.ofCrossing (colP := cornerColour 1 1) n 1 1 false χ id fun _ => rfl).δ
        ⟨⟨0, by decide⟩, g⟩ =
        (expand (crossingWeb 1 1 ⟨1, by decide⟩) id (fun _ => rfl)
          (χ ⟨0, by decide⟩ ⟨1, by decide⟩
            (basisElement ℚ (crossingWeb 1 1 ⟨0, by decide⟩) g))).mapDomain
          (Sigma.mk (⟨1, by decide⟩ : CrossingState 1 1)) := by
  constructor <;> simp only [Factor.ofCrossing, Factor.δ]
  · refine Finset.sum_eq_zero fun t' _ => if_neg fun h => ?_
    have := t'.1.isLt
    simp [CrossingStep] at h
    omega
  · rw [Finset.sum_eq_single (⟨1, by decide⟩ : CrossingState 1 1)]
    · exact if_pos (by simp [CrossingStep])
    · intro t' _ ht
      refine if_neg fun h => ht ?_
      exact Subtype.ext (Fin.ext (by simp [CrossingStep] at h; simpa using h.symm))
    · simp

/-- The positive Hopf link of two thin strands for `sl_4`. -/
def thinHopf : LinkDiagram 4 :=
  ⟨[([], Piece.cup strandA, []),
    ([strandA], Piece.cup strandA, [strandA.reverse]),
    ([], Piece.cross strandA strandA false, [strandA.reverse, strandA.reverse]),
    ([], Piece.cross strandA strandA false, [strandA.reverse, strandA.reverse]),
    ([strandA], Piece.cap strandA.reverse, [strandA.reverse]),
    ([], Piece.cap strandA.reverse, [])],
   rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The homology vanishes in a homological degree that no basis element has. -/
theorem subsingleton_of_homDegree {σ : Type} (L : List (Factor ℚ σ)) (wt : σ → ℤ) {ε : ZMod 2}
    {i j : ℤ} (h : ∀ g : (∀ l : Fin L.length, (L[(l : ℕ)]).Gen),
      ∑ l : Fin L.length, (L[(l : ℕ)]).homDegree (g l) ≠ i) :
    Subsingleton (totalHomology (fun l : Fin L.length => L[(l : ℕ)]) wt ε i j) := by
  have hb : cocycles (fun l : Fin L.length => L[(l : ℕ)]) wt ε i j = ⊥ :=
    eq_bot_iff.2 fun x hx => Finsupp.ext fun g => (hx.1.1 g).1 fun hg => h g hg.2
  rw [totalHomology, hb, Submodule.map_bot]
  infer_instance

/-- If `s` times the homological degree of every state of every crossing is not negative, nor is
`s` times that of a basis element of the complex of the diagram. -/
theorem zero_le_homDegree {n : ℕ} (D : LinkDiagram n)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space ℚ →ₗ[ℚ] (crossingWeb a b t').Space ℚ) (s : ℤ)
    (hD : ∀ C ∈ (ColouredKR.crossings D).map (fun C => (C.1, C.2.1, C.2.2.1)), ∀ t : ℕ, t ≤ C.2.1 →
      C.2.1 ≤ C.1 + t →
        0 ≤ s * (signOf C.2.2 * ((C.2.1 : ℤ) - t - commonColour C.1 C.2.1)))
    (g : ∀ l : Fin (factors ℚ D χ).length, ((factors ℚ D χ)[(l : ℕ)]).Gen) :
    0 ≤ s * ∑ l : Fin (factors ℚ D χ).length, ((factors ℚ D χ)[(l : ℕ)]).homDegree (g l) := by
  have h : ∀ f ∈ factors ℚ D χ, ∀ x : f.Gen, 0 ≤ s * f.homDegree x := by
    intro f hf
    rcases List.mem_append.1 hf with h | h
    · obtain ⟨A, -, rfl⟩ := List.mem_map.1 h
      intro x
      show 0 ≤ s * (0 : ℤ)
      simp
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 h
      rintro ⟨⟨⟨t, ht⟩, ht'⟩, x⟩
      exact hD _ (List.mem_map_of_mem hC) t (Nat.lt_succ_iff.1 ht) ht'
  rw [Finset.mul_sum]
  exact Finset.sum_nonneg fun l _ => h _ (List.getElem_mem l.isLt) (g l)

/-- Unequal colours put a right-handed crossing in homological degrees `0` and up and a left-handed
one in `0` and down; two equal colours turn this round, as the normalisation asks.  So the coloured
homology of the Hopf link with the colours `1`, `2` vanishes in positive degrees if its crossings
are negative and in negative ones if they are positive, and that of two thin strands linked
positively vanishes in positive degrees. -/
theorem colouredKRHomology_hopf (ε : ZMod 2) (i j : ℤ) :
    (0 < i → Subsingleton (colouredKRHomology ℚ hopf ε i j)) ∧
      (i < 0 → Subsingleton (colouredKRHomology ℚ parallelHopf ε i j)) ∧
        (0 < i → Subsingleton (colouredKRHomology ℚ thinHopf ε i j)) := by
  have check : ∀ (l : List (ℕ × ℕ × Bool)) (s : ℤ),
      (l = [(1, 2, false), (2, 1, false)] ∧ s = -1) ∨ (l = [(2, 1, true), (1, 2, true)] ∧ s = 1) ∨
        (l = [(1, 1, true), (1, 1, true)] ∧ s = -1) →
      ∀ C ∈ l, ∀ t : ℕ, t ≤ C.2.1 → C.2.1 ≤ C.1 + t →
        0 ≤ s * (signOf C.2.2 * ((C.2.1 : ℤ) - t - commonColour C.1 C.2.1)) := by
    rintro l s (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) C hC t ht ht' <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC <;>
      rcases hC with rfl | rfl <;> simp [signOf, commonColour] at ht ht' ⊢ <;> omega
  have hc : (ColouredKR.crossings thinHopf).map (fun C => (C.1, C.2.1, C.2.2.1)) =
      [(1, 1, true), (1, 1, true)] := by decide +kernel
  have h1 := zero_le_homDegree hopf (crossingDifferential ℚ 4) (-1)
    (check _ _ (.inl ⟨crossings_hopf, rfl⟩))
  have h2 := zero_le_homDegree parallelHopf (crossingDifferential ℚ 4) 1
    (check _ _ (.inr (.inl ⟨crossings_parallelHopf, rfl⟩)))
  have h3 := zero_le_homDegree thinHopf (crossingDifferential ℚ 4) (-1)
    (check _ _ (.inr (.inr ⟨hc, rfl⟩)))
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
  · exact subsingleton_of_homDegree (factors ℚ hopf (crossingDifferential ℚ 4)) _ fun g hg => by
      have := h1 g
      omega
  · exact subsingleton_of_homDegree (factors ℚ parallelHopf (crossingDifferential ℚ 4)) _
      fun g hg => by
      have := h2 g
      omega
  · exact subsingleton_of_homDegree (factors ℚ thinHopf (crossingDifferential ℚ 4)) _
      fun g hg => by
      have := h3 g
      omega

section Unknot

open MarkedWeb MarkedWeb.Sanity

/-- The coefficients in the inner variables of a polynomial in the boundary variables. -/
theorem innerCoeff_boundaryInclusion {B : Type} {col : B → ℕ} (W : MarkedWeb B col)
    (q : MvPolynomial W.BoundaryVar ℚ) :
    W.innerCoeff ℚ (W.boundaryInclusion ℚ q) = Finsupp.single 0 q := by
  induction q using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [innerCoeff, boundaryInclusion, rename_rename,
      show W.varSplit ∘ (fun v => ⟨Sum.inl v.1, v.2⟩) = Sum.inr from rfl]
    rw [rename_monomial]
    have : sumAlgEquiv ℚ W.InnerVar W.BoundaryVar
        (monomial (u.mapDomain Sum.inr) a) = C (monomial u a) := by
      rw [← rename_monomial]
      have key : ((sumAlgEquiv ℚ W.InnerVar W.BoundaryVar).toAlgHom.comp (rename Sum.inr)) =
          IsScalarTower.toAlgHom ℚ (MvPolynomial W.BoundaryVar ℚ)
            (MvPolynomial W.InnerVar (MvPolynomial W.BoundaryVar ℚ)) :=
        MvPolynomial.algHom_ext fun v => by simp [IsScalarTower.toAlgHom]
      exact AlgHom.congr_fun key _
    rw [this]
    rfl
  | add p q hp hq => simp [innerCoeff, map_add, ← hp, ← hq]

variable {P : Type} {colP : P → ℕ} (N : ℕ) (φ : Fin 2 → P) (hφ : ∀ b, colP (φ b) = 1)

/-- The variable at an end of an arc of colour `1`. -/
noncomputable def endVar (b : Fin 2) : MvPolynomial (Σ p, Fin (colP p)) ℚ :=
  X ⟨φ b, Fin.cast (hφ b).symm 0⟩

/-- The only row of an arc of colour `1`. -/
def thinRow : Fin thinMark.numRows :=
  ⟨0, Nat.one_pos⟩

/-- The factor of an arc of colour `1`. -/
noncomputable abbrev thinArc : Factor ℚ (Σ p, Fin (colP p)) :=
  Factor.ofWeb ℚ N thinMark φ hφ

/-- The basis element of an arc on the set `S` of rows. -/
noncomputable def arcGen (S : Finset (Fin thinMark.numRows)) : (thinArc N φ hφ).Gen :=
  (S, 0)

/-- The two sets of rows of an arc of colour `1`. -/
theorem rows_cases (S : Finset (Fin thinMark.numRows)) : S = ∅ ∨ S = {thinRow} := by
  rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact .inl h
  · exact .inr (Finset.ext fun x => by simp [eq_of_row x a, eq_of_row thinRow a, ha])

/-- Every basis element of an arc is one of the two. -/
theorem arcGen_cases (g : (thinArc N φ hφ).Gen) :
    g = arcGen N φ hφ ∅ ∨ g = arcGen N φ hφ {thinRow} := by
  obtain ⟨S, μ⟩ := g
  have hμ : μ = 0 := Finsupp.ext fun v => v.1.elim
  subst hμ
  rcases rows_cases S with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- The degrees of the two basis elements of an arc: `(0, 0)` and `(1, 1 - N)`. -/
theorem qDegree_arcGen :
    (thinArc N φ hφ).parity (arcGen N φ hφ ∅) = 0 ∧
      (thinArc N φ hφ).parity (arcGen N φ hφ {thinRow}) = 1 ∧
      (thinArc N φ hφ).qDegree (arcGen N φ hφ ∅) = 0 ∧
      (thinArc N φ hφ).qDegree (arcGen N φ hφ {thinRow}) = 1 - N := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · show basisDegree thinMark N (∅, 0) = 0
    simp [basisDegree, genDegree, show thinMark.shift = 0 by decide]
  · show basisDegree thinMark N ({thinRow}, 0) = 1 - N
    simp [basisDegree, genDegree, show thinMark.shift = 0 by decide, thinRow, rowDegree_thinMark]

/-- The differential takes `e_∅` to `∑ aⁱ b^{N-i}` times the odd generator and that to `a - b`
times `e_∅`. -/
theorem d_arcGen :
    (thinArc N φ hφ).d (arcGen N φ hφ ∅) = Finsupp.single (arcGen N φ hφ {thinRow})
        (∑ i ∈ Finset.range (N + 1), endVar φ hφ 0 ^ i * endVar φ hφ 1 ^ (N - i)) ∧
      (thinArc N φ hφ).d (arcGen N φ hφ {thinRow}) = Finsupp.single (arcGen N φ hφ ∅)
        (endVar φ hφ 0 - endVar φ hφ 1) := by
  have hd : ∀ S, (thinArc N φ hφ).d (arcGen N φ hφ S) =
      expand thinMark φ hφ (thinMark.differential ℚ N (Finsupp.single S 1)) := fun S => by
    show expand thinMark φ hφ (thinMark.differential ℚ N
      (Finsupp.single S (thinMark.innerMonomial ℚ 0))) = _
    simp [innerMonomial]
  have he : ∀ (T : Finset (Fin thinMark.numRows)) (q : MvPolynomial thinMark.BoundaryVar ℚ),
      expand thinMark φ hφ (Finsupp.single T (thinMark.boundaryInclusion ℚ q)) =
        Finsupp.single ((T, 0) : (thinArc N φ hφ).Gen) (boundaryAt ℚ φ hφ q) := fun T q => by
    rw [expand, Finsupp.sum_single_index (by simp [innerCoeff]), innerCoeff_boundaryInclusion]
    simp
  have hu : ∀ f : Fin thinMark.numRows → thinMark.Space ℚ, ∑ r, f r = f thinRow := fun f =>
    Fintype.sum_eq_single thinRow fun r hr => absurd (eq_of_row r thinRow) hr
  have hX : ∀ b : Fin 2,
      thinVar ℚ b = thinMark.boundaryInclusion ℚ (X ⟨b, ⟨0, Nat.one_pos⟩⟩) := fun b => by
    rw [thinVar, boundaryInclusion, rename_X]
    rfl
  have hB : ∀ b : Fin 2,
      boundaryAt ℚ φ hφ (X ⟨b, ⟨0, Nat.one_pos⟩⟩) = endVar φ hφ b := fun b => by
    simp [boundaryAt, endVar]
  constructor
  · rw [hd, differential, Finsupp.linearCombination_single, one_smul, hu,
      if_neg (Finset.notMem_empty _), Finset.filter_empty, Finset.card_empty, pow_zero, one_mul,
      show symmDiff ∅ {thinRow} = ({thinRow} : Finset (Fin thinMark.numRows)) by
        ext; simp [Finset.mem_symmDiff],
      rowLeft_thinMark, hX, hX]
    simp only [← map_pow, ← map_mul, ← map_sum]
    rw [he]
    simp only [map_sum, map_mul, map_pow, hB]
    rfl
  · rw [hd, differential, Finsupp.linearCombination_single, one_smul, hu,
      if_pos (Finset.mem_singleton_self _),
      show symmDiff {thinRow} {thinRow} = (∅ : Finset (Fin thinMark.numRows)) by simp,
      show ({thinRow} : Finset (Fin thinMark.numRows)).filter (· < thinRow) = ∅ by
        ext x; simp [eq_of_row x thinRow],
      Finset.card_empty, pow_zero, one_mul, rowRight_thinMark, hX, hX, ← map_sub, he]
    simp only [map_sub, hB]
    rfl

/-- The entries of an arc vanish at the origin. -/
theorem constantCoeff_d_thinArc (hN : 0 < N) (g h : (thinArc N φ hφ).Gen) :
    constantCoeff ((thinArc N φ hφ).d g h) = 0 := by
  classical
  rcases arcGen_cases N φ hφ g with rfl | rfl
  · rw [(d_arcGen N φ hφ).1, Finsupp.single_apply]
    split_ifs
    · rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [endVar, hN.ne']
      · simp [endVar, hi.ne']
    · simp
  · rw [(d_arcGen N φ hφ).2, Finsupp.single_apply]
    split_ifs <;> simp [endVar]

/-- The two arcs of an unknot: from `φ 1` to `φ 0` and back. -/
noncomputable def circleFactor : Fin 2 → Factor ℚ (Σ p, Fin (colP p)) :=
  fun i => thinArc N (φ ∘ ![id, Fin.rev] i) (fun _ => hφ _)

/-- A basis element of the circle, given by the rows of its two arcs. -/
noncomputable def circleGen (S T : Finset (Fin thinMark.numRows)) :
    ∀ i, (circleFactor N φ hφ i).Gen :=
  fun i => (![S, T] i, 0)

/-- The class `e₁ + e₂` of the two odd generators is a cycle of the circle, as
`∑ aⁱ b^{N-i}` is symmetric in `a` and `b`. -/
theorem totalD_circle :
    totalD (circleFactor N φ hφ) (Finsupp.single (circleGen N φ hφ {thinRow} ∅) 1 +
      Finsupp.single (circleGen N φ hφ ∅ {thinRow}) 1) = 0 := by
  have h0 := d_arcGen N (φ ∘ id) (fun b => hφ _)
  have h1 := d_arcGen N (φ ∘ Fin.rev) (fun b => hφ _)
  have hp : ∀ S T, parityBefore (circleFactor N φ hφ) (circleGen N φ hφ S T) 0 = 0 ∧
      parityBefore (circleFactor N φ hφ) (circleGen N φ hφ S T) 1 =
        ((S.card : ZMod 2)).val := fun S T => by
    refine ⟨by simp [parityBefore], ?_⟩
    rw [parityBefore, show (Finset.univ.filter (· < (1 : Fin 2))) = {0} by decide,
      Finset.sum_singleton]
    rfl
  have hu : ∀ (S T : Finset (Fin thinMark.numRows)) (U : Finset (Fin thinMark.numRows)),
      Function.update (circleGen N φ hφ S T) 0 (arcGen N (φ ∘ id) (fun b => hφ _) U) =
          circleGen N φ hφ U T ∧
        Function.update (circleGen N φ hφ S T) 1 (arcGen N (φ ∘ Fin.rev) (fun b => hφ _) U) =
          circleGen N φ hφ S U := fun S T U => by
    constructor <;> funext i <;> fin_cases i <;> rfl
  have hD : ∀ S T, totalD (circleFactor N φ hφ) (Finsupp.single (circleGen N φ hφ S T) 1) =
      ((thinArc N (φ ∘ id) (fun b => hφ _)).d (arcGen N _ _ S)).mapDomain
          (Function.update (circleGen N φ hφ S T) 0) +
        (((S.card : ZMod 2).val : ℤ).negOnePow : ℤ) •
          ((thinArc N (φ ∘ Fin.rev) (fun b => hφ _)).d (arcGen N _ _ T)).mapDomain
            (Function.update (circleGen N φ hφ S T) 1) := fun S T => by
    rw [totalD, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two, (hp S T).1,
      (hp S T).2, Int.negOnePow_zero, Units.val_one, one_smul]
    rfl
  rw [map_add, hD, hD, h0.1, h0.2, h1.1, h1.2]
  erw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single]
  rw [(hu _ _ _).1, (hu _ _ _).2, (hu _ _ _).1, (hu _ _ _).2]
  have hU : ∑ i ∈ Finset.range (N + 1), endVar (φ ∘ Fin.rev) (fun b => hφ _) 0 ^ i *
        endVar (φ ∘ Fin.rev) (fun b => hφ _) 1 ^ (N - i) =
      ∑ i ∈ Finset.range (N + 1), endVar (φ ∘ id) (fun b => hφ _) 0 ^ i *
        endVar (φ ∘ id) (fun b => hφ _) 1 ^ (N - i) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range_succ_iff.mp hi
    rw [show N + 1 - 1 - i = N - i by omega, show N - (N - i) = i by omega, mul_comm]
    rfl
  rw [hU]
  have hv : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  simp only [Finset.card_singleton, Finset.card_empty, Nat.cast_one, Nat.cast_zero, hv,
    ZMod.val_zero, Int.negOnePow_one, Int.negOnePow_zero, Units.val_neg, Units.val_one, neg_smul,
    one_smul]
  rw [show endVar (φ ∘ Fin.rev) (fun b => hφ _) 0 - endVar (φ ∘ Fin.rev) (fun b => hφ _) 1 =
    -(endVar (φ ∘ id) (fun b => hφ _) 0 - endVar (φ ∘ id) (fun b => hφ _) 1) from
      (neg_sub _ _).symm, Finsupp.single_neg]
  abel

/-- The homology of the circle is not zero in parity `1`, homological degree `0` and quantum
degree `1 - N`. -/
theorem nontrivial_circle (hN : 0 < N) :
    Nontrivial (totalHomology (circleFactor N φ hφ) varDegree 1 0 (1 - (N : ℤ))) := by
  set F := circleFactor N φ hφ
  set x : Total F := Finsupp.single (circleGen N φ hφ {thinRow} ∅) 1 +
    Finsupp.single (circleGen N φ hφ ∅ {thinRow}) 1
  classical
  have hδ : ∀ i (g : (F i).Gen), (F i).δ g = 0 := fun _ _ => rfl
  have hd : totalDelta F = 0 := Finsupp.lhom_ext fun g p => by
    rw [totalDelta, Finsupp.linearCombination_single]
    simp [hδ]
  have hx : x ∈ cocycles F varDegree 1 0 (1 - (N : ℤ)) := by
    refine ⟨⟨?_, totalD_circle N φ hφ⟩, ?_⟩
    · have hmem : ∀ S T, ∑ l, (F l).parity (circleGen N φ hφ S T l) = 1 →
          ∑ l, (F l).qDegree (circleGen N φ hφ S T l) = 1 - (N : ℤ) →
          Finsupp.single (circleGen N φ hφ S T) 1 ∈ totalPiece F varDegree 1 0 (1 - (N : ℤ)) := by
        intro S T hp hq g
        rw [Finsupp.single_apply]
        split_ifs with h
        · subst h
          refine ⟨fun hne => absurd ⟨hp, Finset.sum_eq_zero fun _ _ => rfl⟩ hne, ?_⟩
          rw [hq, sub_self]
          exact isWeightedHomogeneous_one ℚ varDegree
        · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero ℚ varDegree _⟩
      obtain ⟨a, b, c, d⟩ := qDegree_arcGen N (φ ∘ id) (fun b => hφ _)
      obtain ⟨a', b', c', d'⟩ := qDegree_arcGen N (φ ∘ Fin.rev) (fun b => hφ _)
      refine Submodule.add_mem _ (hmem _ _ ?_ ?_) (hmem _ _ ?_ ?_) <;> rw [Fin.sum_univ_two]
      · exact (congrArg₂ (· + ·) b a').trans (add_zero 1)
      · exact (congrArg₂ (· + ·) d c').trans (add_zero _)
      · exact (congrArg₂ (· + ·) a b').trans (zero_add 1)
      · exact (congrArg₂ (· + ·) c d').trans (zero_add _)
    · exact ⟨0, by simp [hd]⟩
  have hn : x ∉ coboundaries F varDegree 1 0 (1 - (N : ℤ)) := by
    rw [coboundaries, hd]
    rintro hmem
    simp only [LinearMap.restrictScalars_zero, Submodule.map_zero, sup_bot_eq] at hmem
    obtain ⟨y, hy⟩ := hmem
    have := congrArg (fun z : Total F => constantCoeff (z (circleGen N φ hφ {thinRow} ∅))) hy
    have hne : circleGen N φ hφ ∅ {thinRow} ≠ circleGen N φ hφ {thinRow} ∅ := fun e => by
      have := congrArg Prod.fst (congrFun e 0)
      simp [circleGen] at this
    simp only [x, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne,
      add_zero, map_one, LinearMap.restrictScalars_apply] at this
    refine zero_ne_one (α := ℚ) (Eq.trans ?_ this)
    rw [totalD, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply, map_sum]
    refine (Finset.sum_eq_zero fun g _ => ?_).symm
    rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, map_mul, map_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [Finsupp.smul_apply, map_zsmul, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply,
      map_sum, Finset.sum_eq_zero, smul_zero]
    intro h _
    rw [Finsupp.single_apply]
    split_ifs
    · exact constantCoeff_d_thinArc N _ _ hN _ _
    · exact map_zero _
  refine nontrivial_of_ne ⟨(coboundaries F varDegree 1 0 (1 - (N : ℤ))).mkQ x,
    Submodule.mem_map_of_mem hx⟩ 0 fun e => hn ?_
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val e)

/-- The homology of the circle vanishes outside homological degree `0`, and in parity `1` below
the quantum degree `1 - N`. -/
theorem subsingleton_circle {ε : ZMod 2} {i j : ℤ}
    (h : i ≠ 0 ∨ ε = 1 ∧ j < 1 - (N : ℤ)) :
    Subsingleton (totalHomology (circleFactor N φ hφ) varDegree ε i j) := by
  have hb : cocycles (circleFactor N φ hφ) varDegree ε i j = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨hx, -⟩, -⟩
    refine Finsupp.ext fun g => ?_
    by_contra hne
    have hg : ∑ l, (circleFactor N φ hφ l).parity (g l) = ε ∧
        ∑ l, (circleFactor N φ hφ l).homDegree (g l) = i := by
      by_contra hc
      exact hne ((hx g).1 hc)
    rcases h with hi | ⟨hε, hj⟩
    · exact hi (hg.2.symm.trans (Finset.sum_eq_zero fun l _ => rfl))
    · have hj' : 0 ≤ j - ∑ l, (circleFactor N φ hφ l).qDegree (g l) := by
        obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.mp hne
        rw [← (hx g).2 hu, Finsupp.weight_apply]
        exact Finset.sum_nonneg fun v _ => nsmul_nonneg (by simp [varDegree]; positivity) _
      have hp := hg.1
      rw [Fin.sum_univ_two] at hj' hp
      obtain ⟨a, b, c, d⟩ := qDegree_arcGen N (φ ∘ id) (fun b => hφ _)
      obtain ⟨a', b', c', d'⟩ := qDegree_arcGen N (φ ∘ Fin.rev) (fun b => hφ _)
      rcases arcGen_cases N (φ ∘ id) (fun b => hφ _) (g 0) with e | e <;>
        rcases arcGen_cases N (φ ∘ Fin.rev) (fun b => hφ _) (g 1) with e' | e'
      · exact zero_ne_one (α := ZMod 2)
          (((congrArg₂ (· + ·) ((congrArg _ e).trans a) ((congrArg _ e').trans a')).trans
            (add_zero 0)).symm.trans (hp.trans hε))
      · have := (congrArg₂ (· + ·) ((congrArg _ e).trans c) ((congrArg _ e').trans d')).trans
          (zero_add _)
        exact absurd (this ▸ hj') (by omega)
      · have := (congrArg₂ (· + ·) ((congrArg _ e).trans d) ((congrArg _ e').trans c')).trans
          (add_zero _)
        exact absurd (this ▸ hj') (by omega)
      · exact zero_ne_one (α := ZMod 2)
          (((congrArg₂ (· + ·) ((congrArg _ e).trans b) ((congrArg _ e').trans b')).trans
            (by decide : (1 : ZMod 2) + 1 = 0)).symm.trans (hp.trans hε))
  rw [totalHomology, hb, Submodule.map_bot]
  infer_instance

/-- Both variables of the circle to one variable. -/
noncomputable def diagonal : MvPolynomial (Σ p, Fin (colP p)) ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval fun _ => Polynomial.X

/-- The sum `∑ aⁱ b^{N-i}`, the quotient of `a^{N+1} - b^{N+1}` by `a - b`. -/
noncomputable def arcQuotient : MvPolynomial (Σ p, Fin (colP p)) ℚ :=
  ∑ i ∈ Finset.range (N + 1), endVar φ hφ 0 ^ i * endVar φ hφ 1 ^ (N - i)

/-- On the diagonal the quotient is `(N + 1) x^N`. -/
theorem diagonal_arcQuotient :
    diagonal (arcQuotient N φ hφ) = Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ N := by
  have h : ∀ i ∈ Finset.range (N + 1),
      diagonal (endVar φ hφ 0 ^ i * endVar φ hφ 1 ^ (N - i)) = Polynomial.X ^ N := fun i hi => by
    simp only [map_mul, map_pow, diagonal, endVar, aeval_X, ← pow_add]
    rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)]
  rw [arcQuotient, map_sum, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  simp

/-- A polynomial in `a` and `b` that vanishes on the diagonal is a multiple of `a - b`. -/
theorem dvd_of_diagonal_eq_zero
    (hvar : ∀ v : Σ p, Fin (colP p), ∃ b : Fin 2, X v = endVar φ hφ b)
    {p : MvPolynomial (Σ p, Fin (colP p)) ℚ} (hp : diagonal p = 0) :
    endVar φ hφ 0 - endVar φ hφ 1 ∣ p := by
  set I := Ideal.span {endVar φ hφ 0 - endVar φ hφ 1}
  have key : Ideal.Quotient.mkₐ ℚ I =
      ((Ideal.Quotient.mkₐ ℚ I).comp (Polynomial.aeval (endVar φ hφ 0))).comp diagonal := by
    refine MvPolynomial.algHom_ext fun v => ?_
    obtain ⟨b, hb⟩ := hvar v
    simp only [AlgHom.comp_apply, diagonal, aeval_X, Polynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    rw [hb]
    fin_cases b
    · rfl
    · have h := Ideal.mem_span_singleton_self (endVar φ hφ 0 - endVar φ hφ 1)
      exact (Ideal.Quotient.eq.2 h).symm
  refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [← Ideal.Quotient.mkₐ_eq_mk ℚ, key, AlgHom.comp_apply, hp, map_zero]

/-- A homogeneous polynomial has one power of `x` on the diagonal. -/
theorem coeff_diagonal {p : MvPolynomial (Σ p, Fin (colP p)) ℚ} {e : ℤ}
    (h1 : ∀ v : Σ p, Fin (colP p), (v.2 : ℕ) = 0) (hp : IsWeightedHomogeneous varDegree p e)
    {l : ℕ} (hl : (2 : ℤ) * l ≠ e) : (diagonal p).coeff l = 0 := by
  rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [diagonal, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod,
    Finset.prod_pow_eq_pow_sum, Polynomial.coeff_C_mul_X_pow, if_neg]
  rintro rfl
  refine hl ?_
  rw [← hp (mem_support_iff.1 hu), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by simp [varDegree, h1 v, mul_comm]

/-- The even and the odd classes of the circle: its differential takes `y` to
`(y₀₀ π + y₁₁ (a - b)) (e₁ + e₂) + (y₁₀ - y₀₁) ((a - b) e₀₀ - π e₁₁)`. -/
theorem totalD_circle_apply (y : Total (circleFactor N φ hφ)) :
    totalD (circleFactor N φ hφ) y =
      (y (circleGen N φ hφ ∅ ∅) * arcQuotient N φ hφ +
          y (circleGen N φ hφ {thinRow} {thinRow}) * (endVar φ hφ 0 - endVar φ hφ 1)) •
        (Finsupp.single (circleGen N φ hφ {thinRow} ∅) 1 +
          Finsupp.single (circleGen N φ hφ ∅ {thinRow}) 1) +
      (y (circleGen N φ hφ {thinRow} ∅) - y (circleGen N φ hφ ∅ {thinRow})) •
        (Finsupp.single (circleGen N φ hφ ∅ ∅) (endVar φ hφ 0 - endVar φ hφ 1) -
          Finsupp.single (circleGen N φ hφ {thinRow} {thinRow}) (arcQuotient N φ hφ)) := by
  classical
  have h0 := d_arcGen N (φ ∘ id) (fun b => hφ _)
  have h1 := d_arcGen N (φ ∘ Fin.rev) (fun b => hφ _)
  have hU : ∑ i ∈ Finset.range (N + 1), endVar (φ ∘ Fin.rev) (fun b => hφ _) 0 ^ i *
        endVar (φ ∘ Fin.rev) (fun b => hφ _) 1 ^ (N - i) = arcQuotient N φ hφ := by
    rw [arcQuotient, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range_succ_iff.mp hi
    rw [show N + 1 - 1 - i = N - i by omega, show N - (N - i) = i by omega, mul_comm]
    rfl
  have hp : ∀ S T, parityBefore (circleFactor N φ hφ) (circleGen N φ hφ S T) 0 = 0 ∧
      parityBefore (circleFactor N φ hφ) (circleGen N φ hφ S T) 1 =
        ((S.card : ZMod 2)).val := fun S T => by
    refine ⟨by simp [parityBefore], ?_⟩
    rw [parityBefore, show (Finset.univ.filter (· < (1 : Fin 2))) = {0} by decide,
      Finset.sum_singleton]
    rfl
  have hu : ∀ (S T U : Finset (Fin thinMark.numRows)),
      Function.update (circleGen N φ hφ S T) 0 (arcGen N (φ ∘ id) (fun b => hφ _) U) =
          circleGen N φ hφ U T ∧
        Function.update (circleGen N φ hφ S T) 1 (arcGen N (φ ∘ Fin.rev) (fun b => hφ _) U) =
          circleGen N φ hφ S U := fun S T U => by
    constructor <;> funext i <;> fin_cases i <;> rfl
  have hD : ∀ S T, totalD (circleFactor N φ hφ) (Finsupp.single (circleGen N φ hφ S T) 1) =
      ((thinArc N (φ ∘ id) (fun b => hφ _)).d (arcGen N _ _ S)).mapDomain
          (Function.update (circleGen N φ hφ S T) 0) +
        (((S.card : ZMod 2).val : ℤ).negOnePow : ℤ) •
          ((thinArc N (φ ∘ Fin.rev) (fun b => hφ _)).d (arcGen N _ _ T)).mapDomain
            (Function.update (circleGen N φ hφ S T) 1) := fun S T => by
    rw [totalD, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two, (hp S T).1,
      (hp S T).2, Int.negOnePow_zero, Units.val_one, one_smul]
    rfl
  have hne : ∀ {S T S' T'}, circleGen N φ hφ S T = circleGen N φ hφ S' T' ↔ S = S' ∧ T = T' :=
    fun {S T S' T'} => ⟨fun e => ⟨congrArg Prod.fst (congrFun e 0), congrArg Prod.fst (congrFun e 1)⟩,
      fun e => by rw [e.1, e.2]⟩
  have hd : ∀ b, endVar (φ ∘ id) (fun b => hφ _) b = endVar φ hφ b := fun _ => rfl
  have hd' : endVar (φ ∘ Fin.rev) (fun b => hφ _) 0 - endVar (φ ∘ Fin.rev) (fun b => hφ _) 1 =
      -(endVar φ hφ 0 - endVar φ hφ 1) := (neg_sub _ _).symm
  have hv : ((1 : ZMod 2).val : ℤ) = 1 := rfl
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu' hv' =>
    rw [map_add, hu', hv']
    simp only [Finsupp.add_apply, add_mul, add_sub_add_comm, add_smul]
    abel
  | single g q =>
    obtain ⟨S, T, rfl⟩ : ∃ S T, g = circleGen N φ hφ S T := ⟨(g 0).1, (g 1).1, by
      funext i
      fin_cases i <;> refine Prod.ext rfl ?_ <;> exact Finsupp.ext fun v => v.1.elim⟩
    rw [show (Finsupp.single (circleGen N φ hφ S T) q : Total (circleFactor N φ hφ)) =
      q • Finsupp.single _ 1 by rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, hD]
    rcases rows_cases S with rfl | rfl <;> rcases rows_cases T with rfl | rfl <;>
      simp only [h0.1, h0.2, h1.1, h1.2, hU, hd', hd, Finset.card_singleton, Finset.card_empty,
        Nat.cast_one, Nat.cast_zero, hv, ZMod.val_zero, Int.negOnePow_one, Int.negOnePow_zero,
        Units.val_neg, Units.val_one, neg_smul, one_smul] <;>
      erw [Finsupp.mapDomain_single, Finsupp.mapDomain_single] <;>
      rw [(hu _ _ _).1, (hu _ _ _).2] <;>
      simp [hne, arcQuotient] <;>
      refine Finsupp.ext fun z => ?_ <;>
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul] <;>
      split_ifs <;> ring

/-- The complex of the circle has no differential besides that of the factorizations. -/
theorem totalDelta_circle : totalDelta (circleFactor N φ hφ) = 0 := Finsupp.lhom_ext fun g p => by
  have hδ : ∀ i (g : (circleFactor N φ hφ i).Gen), (circleFactor N φ hφ i).δ g = 0 := fun _ _ => rfl
  rw [totalDelta, Finsupp.linearCombination_single]
  simp [hδ]

/-- The basis elements of the circle, with their parities and degrees. -/
theorem circleGen_cases (g : ∀ i, (circleFactor N φ hφ i).Gen) :
    ∃ S T, g = circleGen N φ hφ S T ∧
      ∑ l, (circleFactor N φ hφ l).parity (g l) = (S.card : ZMod 2) + T.card ∧
      ∑ l, (circleFactor N φ hφ l).qDegree (g l) = (S.card + T.card : ℕ) * (1 - (N : ℤ)) := by
  obtain ⟨a, b, c, d⟩ := qDegree_arcGen N (φ ∘ id) (fun b => hφ _)
  obtain ⟨a', b', c', d'⟩ := qDegree_arcGen N (φ ∘ Fin.rev) (fun b => hφ _)
  rcases arcGen_cases N (φ ∘ id) (fun b => hφ _) (g 0) with e | e <;>
    rcases arcGen_cases N (φ ∘ Fin.rev) (fun b => hφ _) (g 1) with e' | e' <;>
    refine ⟨(g 0).1, (g 1).1, _root_.funext fun i => (by
      fin_cases i <;> exact Prod.ext rfl (Finsupp.ext fun v => v.1.elim)), ?_, ?_⟩ <;>
    rw [Fin.sum_univ_two, congrArg Prod.fst e, congrArg Prod.fst e']
  · exact (congrArg₂ (· + ·) ((congrArg _ e).trans a) ((congrArg _ e').trans a')).trans
      (by simp [arcGen])
  · exact (congrArg₂ (· + ·) ((congrArg _ e).trans c) ((congrArg _ e').trans c')).trans
      (by simp [arcGen])
  · exact (congrArg₂ (· + ·) ((congrArg _ e).trans a) ((congrArg _ e').trans b')).trans
      (by simp [arcGen])
  · exact (congrArg₂ (· + ·) ((congrArg _ e).trans c) ((congrArg _ e').trans d')).trans
      (by simp [arcGen])
  · exact (congrArg₂ (· + ·) ((congrArg _ e).trans b) ((congrArg _ e').trans a')).trans
      (by simp [arcGen])
  · exact (congrArg₂ (· + ·) ((congrArg _ e).trans d) ((congrArg _ e').trans c')).trans
      (by simp [arcGen])
  · exact (congrArg₂ (· + ·) ((congrArg _ e).trans b) ((congrArg _ e').trans b')).trans
      (by simp [arcGen])
  · exact (congrArg₂ (· + ·) ((congrArg _ e).trans d) ((congrArg _ e').trans d')).trans
      (by simp [arcGen]; ring)

/-- A coboundary of the circle is a boundary of the factorizations. -/
theorem coboundaries_circle (ε : ZMod 2) (i j : ℤ) :
    coboundaries (circleFactor N φ hφ) varDegree ε i j =
      LinearMap.range ((totalD (circleFactor N φ hφ)).restrictScalars ℚ) := by
  rw [coboundaries, totalDelta_circle]
  simp

/-- The coefficients of a class of parity `ε` vanish at the basis elements of the other parity. -/
theorem apply_circleGen_eq_zero {ε : ZMod 2} {i j : ℤ} {x : Total (circleFactor N φ hφ)}
    (hx : x ∈ totalPiece (circleFactor N φ hφ) varDegree ε i j)
    (S T : Finset (Fin thinMark.numRows)) (h : (S.card : ZMod 2) + T.card ≠ ε) :
    x (circleGen N φ hφ S T) = 0 := by
  obtain ⟨S', T', e, hp, -⟩ := circleGen_cases N φ hφ (circleGen N φ hφ S T)
  have e₁ : S = S' := congrArg Prod.fst (congrFun e 0)
  have e₂ : T = T' := congrArg Prod.fst (congrFun e 1)
  refine (hx _).1 fun hne => h ?_
  rw [e₁, e₂, ← hp]
  exact hne.1

/-- The coefficient of an odd class at `e₁` is homogeneous of degree `j - (1 - N)`. -/
theorem isWeightedHomogeneous_apply {i j : ℤ} {x : Total (circleFactor N φ hφ)}
    (hx : x ∈ totalPiece (circleFactor N φ hφ) varDegree 1 i j) :
    IsWeightedHomogeneous varDegree (x (circleGen N φ hφ {thinRow} ∅)) (j - (1 - (N : ℤ))) := by
  obtain ⟨S', T', e, -, hq⟩ := circleGen_cases N φ hφ (circleGen N φ hφ {thinRow} ∅)
  have e₁ : {thinRow} = S' := congrArg Prod.fst (congrFun e 0)
  have e₂ : ∅ = T' := congrArg Prod.fst (congrFun e 1)
  have h := (hx (circleGen N φ hφ {thinRow} ∅)).2
  rw [hq, ← e₁, ← e₂] at h
  simpa using h

variable {N φ hφ} (hvar : ∀ v : Σ p, Fin (colP p), ∃ b : Fin 2, X v = endVar φ hφ b)
  (hab : endVar φ hφ 0 - endVar φ hφ 1 ≠ 0)

include hvar hab

/-- A cycle of odd parity is `p (e₁ + e₂)`, and one of even parity is a boundary. -/
theorem cycle_circle {ε : ZMod 2} {i j : ℤ} {x : Total (circleFactor N φ hφ)}
    (hx : x ∈ totalPiece (circleFactor N φ hφ) varDegree ε i j)
    (hd : totalD (circleFactor N φ hφ) x = 0) :
    (ε = 1 → x = x (circleGen N φ hφ {thinRow} ∅) •
        (Finsupp.single (circleGen N φ hφ {thinRow} ∅) 1 +
          Finsupp.single (circleGen N φ hφ ∅ {thinRow}) 1)) ∧
      (ε = 0 → x ∈ LinearMap.range ((totalD (circleFactor N φ hφ)).restrictScalars ℚ)) := by
  classical
  have hne : ∀ {S T S' T'}, circleGen N φ hφ S T = circleGen N φ hφ S' T' ↔ S = S' ∧ T = T' :=
    fun {S T S' T'} => ⟨fun e => ⟨congrArg Prod.fst (congrFun e 0), congrArg Prod.fst (congrFun e 1)⟩,
      fun e => by rw [e.1, e.2]⟩
  rw [totalD_circle_apply] at hd
  have h00 := Finsupp.ext_iff.1 hd (circleGen N φ hφ ∅ ∅)
  have h10 := Finsupp.ext_iff.1 hd (circleGen N φ hφ {thinRow} ∅)
  simp [hne, hab] at h00 h10
  refine ⟨fun hε => ?_, fun hε => ?_⟩
  · subst hε
    refine Finsupp.ext fun g => ?_
    obtain ⟨S, T, rfl, -, -⟩ := circleGen_cases N φ hφ g
    rcases rows_cases S with rfl | rfl <;> rcases rows_cases T with rfl | rfl <;>
      simp [hne]
    · exact apply_circleGen_eq_zero N φ hφ hx _ _ (by simp)
    · exact (sub_eq_zero.1 h00).symm
    · exact apply_circleGen_eq_zero N φ hφ hx _ _ (by simp)
  · subst hε
    have h10' := apply_circleGen_eq_zero N φ hφ hx {thinRow} ∅ (by simp)
    have h01' := apply_circleGen_eq_zero N φ hφ hx ∅ {thinRow} (by simp)
    have hdiag := congrArg diagonal h10
    rw [map_add, map_mul, map_mul, map_sub, diagonal_arcQuotient,
      show diagonal (endVar φ hφ 0) = diagonal (endVar φ hφ 1) by simp [diagonal, endVar], sub_self,
      mul_zero, add_zero, map_zero, mul_eq_zero] at hdiag
    have hzero := hdiag.resolve_right (mul_ne_zero
      (Polynomial.C_ne_zero.2 (by positivity)) (pow_ne_zero _ Polynomial.X_ne_zero))
    obtain ⟨z, hz⟩ := dvd_of_diagonal_eq_zero φ hφ hvar hzero
    have h11 : x (circleGen N φ hφ {thinRow} {thinRow}) = -(z * arcQuotient N φ hφ) := by
      rw [hz] at h10
      refine mul_right_cancel₀ hab ?_
      linear_combination h10
    refine ⟨z • Finsupp.single (circleGen N φ hφ {thinRow} ∅) 1, ?_⟩
    rw [LinearMap.restrictScalars_apply, totalD_circle_apply]
    refine Finsupp.ext fun g => ?_
    obtain ⟨S, T, rfl, -, -⟩ := circleGen_cases N φ hφ g
    rcases rows_cases S with rfl | rfl <;> rcases rows_cases T with rfl | rfl <;>
      simp [hne, h10', h01', h11, hz] <;>
      ring

/-- The homology of the circle: one dimension in parity `1`, homological degree `0` and each of
the quantum degrees `1 - N + 2 l` with `l < N`, and nothing else. -/
theorem circle_homology (hN : 0 < N) (h1 : ∀ v : Σ p, Fin (colP p), (v.2 : ℕ) = 0)
    (ε : ZMod 2) (i j : ℤ) :
    (ε = 1 ∧ i = 0 ∧ (∃ l < N, j = 1 - (N : ℤ) + 2 * l) →
        Module.finrank ℚ (totalHomology (circleFactor N φ hφ) varDegree ε i j) = 1) ∧
      (¬(ε = 1 ∧ i = 0 ∧ ∃ l < N, j = 1 - (N : ℤ) + 2 * l) →
        Subsingleton (totalHomology (circleFactor N φ hφ) varDegree ε i j)) := by
  classical
  set F := circleFactor N φ hφ
  set s : Total F := Finsupp.single (circleGen N φ hφ {thinRow} ∅) 1 +
    Finsupp.single (circleGen N φ hφ ∅ {thinRow}) 1
  have hne : ∀ {S T S' T'}, circleGen N φ hφ S T = circleGen N φ hφ S' T' ↔ S = S' ∧ T = T' :=
    fun {S T S' T'} => ⟨fun e => ⟨congrArg Prod.fst (congrFun e 0), congrArg Prod.fst (congrFun e 1)⟩,
      fun e => by rw [e.1, e.2]⟩
  have hN1 : (N : ℚ) + 1 ≠ 0 := by positivity
  have mem : ∀ {ε i j} {x : Total F}, x ∈ cocycles F varDegree ε i j →
      x ∈ totalPiece F varDegree ε i j ∧ totalD F x = 0 := fun h => ⟨h.1.1, h.1.2⟩
  have reduce : ∀ p : MvPolynomial (Σ p, Fin (colP p)) ℚ,
      (∀ l < N, (diagonal p).coeff l = 0) → p • s ∈ LinearMap.range ((totalD F).restrictScalars ℚ) := by
    intro p hp
    obtain ⟨g, hg⟩ := Polynomial.X_pow_dvd_iff.2 hp
    let u : MvPolynomial (Σ p, Fin (colP p)) ℚ :=
      C ((N + 1 : ℚ)⁻¹) * Polynomial.aeval (endVar φ hφ 0) g
    have hu : diagonal (p - u * arcQuotient N φ hφ) = 0 := by
      have : diagonal.comp (Polynomial.aeval (endVar φ hφ 0)) = AlgHom.id ℚ (Polynomial ℚ) :=
        Polynomial.algHom_ext (by simp [diagonal, endVar])
      rw [map_sub, map_mul, map_mul, diagonal_arcQuotient, ← AlgHom.comp_apply, this, hg]
      simp only [diagonal, aeval_C, AlgHom.id_apply, Polynomial.algebraMap_eq]
      rw [mul_assoc, mul_left_comm g, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hN1,
        Polynomial.C_1, one_mul, mul_comm g, sub_self]
    obtain ⟨v, hv⟩ := dvd_of_diagonal_eq_zero φ hφ hvar hu
    refine ⟨u • Finsupp.single (circleGen N φ hφ ∅ ∅) 1 +
      v • Finsupp.single (circleGen N φ hφ {thinRow} {thinRow}) 1, ?_⟩
    rw [LinearMap.restrictScalars_apply, totalD_circle_apply]
    have e : u * arcQuotient N φ hφ + v * (endVar φ hφ 0 - endVar φ hφ 1) = p := by
      linear_combination -hv
    simp [hne, e, s]
  have sub : ∀ {x : Total F}, x ∈ LinearMap.range ((totalD F).restrictScalars ℚ) →
      ∀ l < N, (diagonal (x (circleGen N φ hφ {thinRow} ∅))).coeff l = 0 := by
    rintro x ⟨y, rfl⟩ l hl
    rw [LinearMap.restrictScalars_apply, totalD_circle_apply]
    simp [hne]
    rw [diagonal_arcQuotient, show diagonal (endVar φ hφ 0) = diagonal (endVar φ hφ 1) by
      simp [diagonal, endVar], sub_self, mul_zero, Polynomial.coeff_zero, add_zero, ← mul_assoc]
    exact (Polynomial.coeff_mul_X_pow' _ N l).trans (if_neg (by omega))
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨rfl, rfl, l, hl, rfl⟩
    set x₀ : Total F := (endVar φ hφ 0 ^ l) • s
    have hx₀ : x₀ ∈ cocycles F varDegree 1 0 (1 - (N : ℤ) + 2 * l) := by
      refine ⟨⟨fun g => ?_, ?_⟩, ⟨0, by simp [F, totalDelta_circle]⟩⟩
      · obtain ⟨S, T, rfl, hp, hq⟩ := circleGen_cases N φ hφ g
        have hw : IsWeightedHomogeneous varDegree (endVar φ hφ 0 ^ l) (2 * (l : ℤ)) := by
          have := (isWeightedHomogeneous_X ℚ (varDegree (c := colP))
            ⟨φ 0, Fin.cast (hφ 0).symm 0⟩).pow l
          simpa [varDegree, endVar, mul_comm] using this
        rw [hp, hq]
        rcases rows_cases S with rfl | rfl <;> rcases rows_cases T with rfl | rfl <;>
          simp [x₀, s, hne, isWeightedHomogeneous_zero] <;>
          exact ⟨fun hh => absurd (add_zero (0 : ℤ)) hh, hw⟩
      · show totalD F x₀ = 0
        rw [map_smul, totalD_circle, smul_zero]
    have hcoef : diagonal (x₀ (circleGen N φ hφ {thinRow} ∅)) = Polynomial.X ^ l := by
      simp [x₀, s, hne, diagonal, endVar]
    refine finrank_eq_one ⟨(coboundaries F varDegree 1 0 _).mkQ x₀, Submodule.mem_map_of_mem hx₀⟩
      (fun e => ?_) fun w => ?_
    · have := sub (coboundaries_circle N φ hφ 1 0 _ ▸
        (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val e)) l hl
      simp [hcoef] at this
    · obtain ⟨y, hy, e⟩ := w.2
      refine ⟨(diagonal (y (circleGen N φ hφ {thinRow} ∅))).coeff l, Subtype.ext ?_⟩
      rw [← e]
      set c := (diagonal (y (circleGen N φ hφ {thinRow} ∅))).coeff l
      refine (Submodule.Quotient.eq _).2 ?_
      show c • x₀ - y ∈ _
      rw [coboundaries_circle, (cycle_circle hvar hab (mem hy).1 (mem hy).2).1 rfl,
        show c • x₀ = (C c * endVar φ hφ 0 ^ l) • s by
          rw [mul_smul, ← algebraMap_eq, algebraMap_smul], ← sub_smul]
      refine reduce _ fun m hm => ?_
      rcases eq_or_ne m l with rfl | hml
      · simp [diagonal, endVar, c]
      · have := coeff_diagonal h1 (isWeightedHomogeneous_apply N φ hφ (mem hy).1) (l := m)
          (by omega)
        simp [diagonal, endVar, hml] at this ⊢
        exact this
  · by_cases hi : i = 0
    · have hle : cocycles F varDegree ε i j ≤ coboundaries F varDegree ε i j := by
        intro x hx
        rw [coboundaries_circle]
        rcases (show ∀ e : ZMod 2, e = 0 ∨ e = 1 by decide) ε with rfl | rfl
        · exact (cycle_circle hvar hab (mem hx).1 (mem hx).2).2 rfl
        · rw [(cycle_circle hvar hab (mem hx).1 (mem hx).2).1 rfl]
          refine reduce _ fun l hl => coeff_diagonal h1
            (isWeightedHomogeneous_apply N φ hφ (mem hx).1) fun e => h ⟨rfl, hi, l, hl, by omega⟩
      refine subsingleton_of_forall_eq 0 fun w => Subtype.ext ?_
      obtain ⟨y, hy, e⟩ := w.2
      rw [← e]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hle hy)
    · exact subsingleton_circle N φ hφ (.inl hi)

omit hvar hab

end Unknot

/-- A strand of colour `1` for `sl_n`. -/
def thin (n : ℕ) (h : 2 ≤ n) : Strand n :=
  ⟨1, Nat.one_pos, h, true⟩

/-- The unknot as a cup followed by a cap. -/
def unknot (n : ℕ) (h : 2 ≤ n) : LinkDiagram n :=
  ⟨[([], Piece.cup (thin n h), []), ([], Piece.cap (thin n h).reverse, [])], rfl, rfl, rfl⟩

/-- The two points of the unknot. -/
def unknotPoints (n : ℕ) (h : 2 ≤ n) : Fin 2 → Point (unknot n h) :=
  fun b => ⟨⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩, b⟩

/-- The two points of the unknot have colour `1`. -/
theorem pointColour_unknotPoints (n : ℕ) (h : 2 ≤ n) (b : Fin 2) :
    pointColour (unknot n h) (unknotPoints n h b) = 1 := by
  fin_cases b <;> rfl

/-- The two arcs of the unknot. -/
theorem arcs_unknot (n : ℕ) (h : 2 ≤ n) :
    ColouredKR.arcs (unknot n h) =
        [⟨(unknotPoints n h 0, unknotPoints n h 1), rfl⟩,
          ⟨(unknotPoints n h 1, unknotPoints n h 0), rfl⟩] ∧
      ColouredKR.crossings (unknot n h) = [] :=
  ⟨rfl, rfl⟩

/-- An arc of colour `1` has the factor of a mark of colour `1`. -/
theorem ofWeb_arcWeb {P : Type} {colP : P → ℕ} {N c : ℕ} (φ ψ : Fin 2 → P)
    (hφ : ∀ b, colP (φ b) = c) (hψ : ∀ b, colP (ψ b) = 1) (hc : c = 1) (e : φ = ψ) :
    Factor.ofWeb ℚ N (arcWeb c) φ hφ = thinArc N ψ hψ := by
  subst hc e
  rfl

/-- The complex of the unknot is that of the circle. -/
theorem colouredKRHomology_unknot_eq (n : ℕ) (h : 2 ≤ n) (ε : ZMod 2) (i j : ℤ) :
    colouredKRHomology ℚ (unknot n h) ε i j =
      ModuleCat.of ℚ (totalHomology
        (circleFactor n (unknotPoints n h) (pointColour_unknotPoints n h))
        MarkedWeb.varDegree ε i j) := by
  have e : ColouredKR.factors ℚ (unknot n h) (ColouredKR.crossingDifferential ℚ n) =
      [circleFactor n (unknotPoints n h) (pointColour_unknotPoints n h) 0,
        circleFactor n (unknotPoints n h) (pointColour_unknotPoints n h) 1] := by
    rw [ColouredKR.factors, (arcs_unknot n h).1, (arcs_unknot n h).2, List.map_nil,
      List.append_nil, List.map_cons, List.map_cons, List.map_nil, List.cons.injEq,
      List.cons.injEq]
    refine ⟨?_, ?_, rfl⟩ <;>
    · refine ofWeb_arcWeb _ _ _ _ (pointColour_unknotPoints n h _) ?_
      funext b
      fin_cases b <;> rfl
  have key : ∀ l, l = [circleFactor n (unknotPoints n h) (pointColour_unknotPoints n h) 0,
      circleFactor n (unknotPoints n h) (pointColour_unknotPoints n h) 1] →
      ModuleCat.of ℚ (totalHomology (fun f : Fin l.length => l[(f : ℕ)])
        MarkedWeb.varDegree ε i j) =
        ModuleCat.of ℚ (totalHomology
          (circleFactor n (unknotPoints n h) (pointColour_unknotPoints n h))
          MarkedWeb.varDegree ε i j) := by
    rintro l rfl
    refine congrArg (fun F : Fin 2 → Factor ℚ _ =>
      ModuleCat.of ℚ (totalHomology F MarkedWeb.varDegree ε i j)) ?_
    funext f
    fin_cases f <;> rfl
  exact key _ e

/-- The `sl_n` homology of the thin unknot in parity `1` and degrees `(0, 1 - n + 2 l)`, `l < n`,
is a line, so the whole of it has dimension `n`, and it is zero in all other degrees and in the
other parity, above `n - 1` in particular. -/
theorem colouredKRHomology_unknot (n : ℕ) (h : 2 ≤ n) :
    (∀ l < n,
      Module.finrank ℚ (colouredKRHomology ℚ (unknot n h) 1 0 (1 - (n : ℤ) + 2 * l)) = 1) ∧
      (∀ ε i j, (∀ l < n, ¬(ε = 1 ∧ i = 0 ∧ j = 1 - (n : ℤ) + 2 * l)) →
        Subsingleton (colouredKRHomology ℚ (unknot n h) ε i j)) ∧
      ∀ j, (n : ℤ) - 1 < j → Subsingleton (colouredKRHomology ℚ (unknot n h) 1 0 j) := by
  have hvar : ∀ v : Σ p, Fin (pointColour (unknot n h) p), ∃ b : Fin 2,
      X v = endVar (unknotPoints n h) (pointColour_unknotPoints n h) b := by
    rintro ⟨p, c⟩
    obtain ⟨b, rfl⟩ : ∃ b, p = unknotPoints n h b := by
      obtain ⟨i, k⟩ := p
      fin_cases i
      · exact k.elim0
      · exact ⟨k, rfl⟩
      · exact k.elim0
    refine ⟨b, congrArg X (Sigma.ext rfl (heq_of_eq (Fin.ext ?_)))⟩
    have := c.isLt
    simp [pointColour_unknotPoints] at this ⊢
    omega
  have h1 : ∀ v : Σ p, Fin (pointColour (unknot n h) p), (v.2 : ℕ) = 0 := fun v => by
    obtain ⟨b, hb⟩ := hvar v
    rw [X_injective hb]
    simp
  have hab : endVar (unknotPoints n h) (pointColour_unknotPoints n h) 0 -
      endVar (unknotPoints n h) (pointColour_unknotPoints n h) 1 ≠ 0 :=
    sub_ne_zero.2 fun e => by
      have := congrArg (fun p : Σ p, Fin (pointColour (unknot n h) p) => (p.1.2 : ℕ)) (X_injective e)
      simp [unknotPoints] at this
  have key := fun ε i j => circle_homology (N := n) hvar hab (by omega) h1 ε i j
  refine ⟨fun l hl => ?_, fun ε i j hno => ?_, fun j hj => ?_⟩ <;>
    rw [colouredKRHomology_unknot_eq]
  · exact (key _ _ _).1 ⟨rfl, rfl, l, hl, rfl⟩
  · exact (key _ _ _).2 fun ⟨hε, hi, l, hl, hj⟩ => hno l hl ⟨hε, hi, hj⟩
  · exact (key _ _ _).2 fun ⟨_, _, l, hl, e⟩ => by omega

section ColouredCircle

open FurtherTheory.ColouredUnknot

/-- The unknot of colour `c`, a cup followed by a cap. -/
def colourUnknot (n c : ℕ) (hc : 0 < c) (hn : c < n) : LinkDiagram n :=
  ⟨[([], Piece.cup (⟨c, hc, hn, true⟩ : Strand n), []),
    ([], Piece.cap (⟨c, hc, hn, true⟩ : Strand n).reverse, [])], rfl, rfl, rfl⟩

/-- The `sl_n` homology of the unknot of colour `c` lives in the parity `c` and the homological
degree `0`, where it is the ring of the alphabet modulo the derivatives of `p_{n+1}`, shifted
down by `c (n - c)`. -/
theorem colouredKRHomology_colourUnknot (n c : ℕ) (hc : 0 < c) (hn : c < n) :
    (∀ ε i j, (ε ≠ (c : ZMod 2) ∨ i ≠ 0) →
        Subsingleton (colouredKRHomology ℚ (colourUnknot n c hc hn) ε i j)) ∧
      ∀ j, Nonempty (colouredKRHomology ℚ (colourUnknot n c hc hn) (c : ZMod 2) 0 j ≃ₗ[ℚ]
        ↥(criticalPiece ℚ c n (j + (c : ℤ) * ((n : ℤ) - c)))) := by
  let p : Fin 2 → Point (colourUnknot n c hc hn) :=
    fun b => ⟨⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩, b⟩
  have hP : ∀ x, x = p 0 ∨ x = p 1 := by
    rintro ⟨i, l⟩
    fin_cases i
    · exact l.elim0
    · obtain rfl | rfl := (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) l
      · exact .inl rfl
      · exact .inr rfl
    · exact l.elim0
  have hcol : ∀ x, pointColour (colourUnknot n c hc hn) x = c := fun x => by
    rcases hP x with rfl | rfl <;> rfl
  have hne : p 0 ≠ p 1 := fun e =>
    absurd (congrArg (fun x : Point (colourUnknot n c hc hn) => (x.2 : ℕ)) e) (by simp [p])
  exact homology_circle (p 0) (p 1) hne hP hcol
    (fun f : Fin 2 => (factors ℚ (colourUnknot n c hc hn) (crossingDifferential ℚ n))[(f : ℕ)])
    rfl rfl (isTotalComplex_factors (colourUnknot n c hc hn) _ fun a b positive t t' h =>
      ((isCrossingDifferential_crossingDifferential ℚ n a b positive).1 t t' h).1)

/-- The lowest class of the unknot of colour `c` for `sl_n` is a line in the quantum degree
`-c (n - c)`, and there is nothing below it. -/
theorem colouredKRHomology_colourUnknot_bottom (n c : ℕ) (hc : 0 < c) (hn : c < n) :
    Module.finrank ℚ (colouredKRHomology ℚ (colourUnknot n c hc hn) (c : ZMod 2) 0
        (-((c : ℤ) * ((n : ℤ) - c)))) = 1 ∧
      ∀ j < -((c : ℤ) * ((n : ℤ) - c)),
        Subsingleton (colouredKRHomology ℚ (colourUnknot n c hc hn) (c : ZMod 2) 0 j) := by
  obtain ⟨-, h⟩ := colouredKRHomology_colourUnknot n c hc hn
  refine ⟨?_, fun j hj => ?_⟩
  · rw [(h _).some.finrank_eq, neg_add_cancel, finrank_criticalPiece_zero hn.le]
  · have := (h j).some.toEquiv
    rw [criticalPiece_eq_bot_of_neg (by omega)] at this
    exact this.subsingleton

/-- For `sl_4` the unknot of colour `2` has the six classes of the Grassmannian of planes in
four-space, in parity `0`, homological degree `0` and the quantum degrees `-4, -2, 0, 0, 2, 4`. -/
theorem colouredKRHomology_unknot_two_four :
    let H := colouredKRHomology ℚ (colourUnknot 4 2 (by decide) (by decide))
    (Module.finrank ℚ (H 0 0 (-4)) = 1 ∧ Module.finrank ℚ (H 0 0 (-2)) = 1 ∧
        Module.finrank ℚ (H 0 0 0) = 2 ∧ Module.finrank ℚ (H 0 0 2) = 1 ∧
        Module.finrank ℚ (H 0 0 4) = 1) ∧
      ∀ ε i j, ¬(ε = 0 ∧ i = 0 ∧ j ∈ ({-4, -2, 0, 2, 4} : Finset ℤ)) →
        Subsingleton (H ε i j) := by
  obtain ⟨hz, h⟩ := colouredKRHomology_colourUnknot 4 2 (by decide) (by decide)
  obtain ⟨d0, d2, d4, d6, d8, dz⟩ := finrank_criticalPiece_two_four (k := ℚ)
  have h' : ∀ j, Nonempty (colouredKRHomology ℚ (colourUnknot 4 2 (by decide) (by decide)) 0 0 j
      ≃ₗ[ℚ] ↥(criticalPiece ℚ 2 4 (j + 4))) := h
  refine ⟨⟨(h' _).some.finrank_eq.trans d0, (h' _).some.finrank_eq.trans d2,
    (h' _).some.finrank_eq.trans d4, (h' _).some.finrank_eq.trans d6,
    (h' _).some.finrank_eq.trans d8⟩, fun ε i j hne => ?_⟩
  by_cases he : ε = 0 ∧ i = 0
  · obtain ⟨rfl, rfl⟩ := he
    have := (h' j).some.toEquiv
    rw [dz (j + 4) (by simp at hne ⊢; omega)] at this
    exact this.subsingleton
  · refine hz ε i j ?_
    by_cases hε : ε = 0
    · exact .inr fun hi => he ⟨hε, hi⟩
    · exact .inl hε

end ColouredCircle

section Moves

open FurtherTheory.FoamComparison

variable {n : ℕ} (hn : 2 ≤ n) {D D' : LinkDiagram n} (hfor : ∀ l ∈ D.1, IsForwardLayer l)
  {A C : List (LinkLayer n)} {p q : List (Strand n)} {x y z : Strand n} (front : Bool)

include hn hfor

/-- **The first Reidemeister move.**  A curl on a forward strand, with a crossing of either sign,
does not change the homology in any degree, both parities taken together.  This determines the
shifts of a crossing of two strands of one colour. -/
theorem colouredKRHomology_curl (hx : x.forward = true) (hD : D.1 = A ++ C)
    (hD' : D'.1 = A ++ [(p ++ [x], Piece.cup x, q), (p, Piece.cross x x front, x.reverse :: q),
      (p ++ [x], Piece.cap x.reverse, q)] ++ C) (i j : ℤ) :
    Nonempty ((colouredKRHomology ℚ D' 0 i j × colouredKRHomology ℚ D' 1 i j) ≃ₗ[ℚ]
      colouredKRHomology ℚ D 0 i j × colouredKRHomology ℚ D 1 i j) :=
  nonempty_colouredKRHomology_curl hn hfor hx hD
    (show D'.1 = A ++ (curl x front).map (Layer.whisker p q) ++ C by
      simp [hD', curl, Layer.whisker]) i j

/-- **The second Reidemeister move.**  Two forward strands of any colours can cross and cross back
without a change of the homology. -/
theorem colouredKRHomology_inverse (hx : x.forward = true) (hy : y.forward = true)
    (hD : D.1 = A ++ C)
    (hD' : D'.1 = A ++ [(p, Piece.cross x y front, q), (p, Piece.cross y x (!front), q)] ++ C)
    (i j : ℤ) :
    Nonempty ((colouredKRHomology ℚ D' 0 i j × colouredKRHomology ℚ D' 1 i j) ≃ₗ[ℚ]
      colouredKRHomology ℚ D 0 i j × colouredKRHomology ℚ D 1 i j) :=
  nonempty_colouredKRHomology_inverse hn hfor hx hy hD hD' i j

/-- **The third Reidemeister move.**  A strand can pass the crossing of two others without a change
of the homology. -/
theorem colouredKRHomology_braid
    (hD : D.1 = A ++ [(p, Piece.cross x y front, z :: q), (p ++ [y], Piece.cross x z front, q),
      (p, Piece.cross y z front, x :: q)] ++ C)
    (hD' : D'.1 = A ++ [(p ++ [x], Piece.cross y z front, q), (p, Piece.cross x z front, y :: q),
      (p ++ [z], Piece.cross x y front, q)] ++ C) (i j : ℤ) :
    Nonempty ((colouredKRHomology ℚ D 0 i j × colouredKRHomology ℚ D 1 i j) ≃ₗ[ℚ]
      colouredKRHomology ℚ D' 0 i j × colouredKRHomology ℚ D' 1 i j) :=
  nonempty_colouredKRHomology_braid hn hfor hD hD' i j

end Moves

section Curl

open FurtherTheory.FoamComparison

/-- The unknot of colour `c` as a strand that crosses itself. -/
def curlUnknot (n c : ℕ) (hc : 0 < c) (hn : c < n) (front : Bool) : LinkDiagram n :=
  let x : Strand n := ⟨c, hc, hn, true⟩
  ⟨[([], Piece.cup x, []), ([x], Piece.cup x, [x.reverse]),
    ([], Piece.cross x x front, [x.reverse, x.reverse]), ([x], Piece.cap x.reverse, [x.reverse]),
    ([], Piece.cap x.reverse, [])], rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Its crossing is negative if the first strand is in front and positive otherwise. -/
theorem crossings_curlUnknot (n c : ℕ) (hc : 0 < c) (hn : c < n) (front : Bool) :
    (crossings (curlUnknot n c hc hn front)).map (fun C => (C.1, C.2.1, C.2.2.1)) =
      [(c, c, !front)] := by
  cases front <;> rfl

/-- A crossing of either sign does not change the homology of the unknot of any colour, both
parities taken together. -/
theorem colouredKRHomology_curlUnknot (n c : ℕ) (hc : 0 < c) (hn : c < n) (front : Bool)
    (i j : ℤ) :
    let H := colouredKRHomology ℚ (curlUnknot n c hc hn front)
    let H' := colouredKRHomology ℚ (colourUnknot n c hc hn)
    Nonempty ((H 0 i j × H 1 i j) ≃ₗ[ℚ] H' 0 i j × H' 1 i j) := by
  let x : Strand n := ⟨c, hc, hn, true⟩
  refine colouredKRHomology_curl (by omega) (fun l hl => ?_) (A := [([], Piece.cup x, [])])
    (C := [([], Piece.cap x.reverse, [])]) (p := []) (q := [x.reverse]) (x := x) front rfl rfl
    rfl i j
  simp only [colourUnknot, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> trivial

/-- For even `n` it changes neither parity, which determines the parity of a crossing. -/
theorem colouredKRHomology_curlUnknot_of_even {n : ℕ} (h2 : Even n) (c : ℕ) (hc : 0 < c)
    (hn : c < n) (front : Bool) (ε : ZMod 2) (i j : ℤ) :
    Nonempty (colouredKRHomology ℚ (curlUnknot n c hc hn front) ε i j ≃ₗ[ℚ]
      colouredKRHomology ℚ (colourUnknot n c hc hn) ε i j) := by
  refine nonempty_colouredKRHomology_equiv_of_even h2 (fun C hC => ?_)
    (fun C hC => absurd hC List.not_mem_nil)
    (colouredKRHomology_curlUnknot n c hc hn front i j).some ε
  have h := List.mem_map_of_mem (f := fun C => (C.1, C.2.1, C.2.2.1)) hC
  rw [crossings_curlUnknot, List.mem_singleton] at h
  exact (congrArg Prod.fst h).trans (congrArg (fun z => z.2.1) h).symm

/-- For `sl_2` the unknot with one crossing of either sign has the two classes of the unknot, in
parity `1`, homological degree `0` and the quantum degrees `-1` and `1`. -/
theorem colouredKRHomology_curlUnknot_two (front : Bool) :
    let H := colouredKRHomology ℚ (curlUnknot 2 1 one_pos one_lt_two front)
    (Module.finrank ℚ (H 1 0 (-1)) = 1 ∧ Module.finrank ℚ (H 1 0 1) = 1) ∧
      ∀ ε i j, ¬(ε = 1 ∧ i = 0 ∧ (j = -1 ∨ j = 1)) → Subsingleton (H ε i j) := by
  intro H
  have e : ∀ ε i j, Nonempty (H ε i j ≃ₗ[ℚ] colouredKRHomology ℚ (unknot 2 le_rfl) ε i j) :=
    colouredKRHomology_curlUnknot_of_even even_two 1 one_pos one_lt_two front
  obtain ⟨h₁, h₂, -⟩ := colouredKRHomology_unknot 2 le_rfl
  refine ⟨⟨(e _ _ _).some.finrank_eq.trans (h₁ 0 (by omega)),
    (e _ _ _).some.finrank_eq.trans (h₁ 1 (by omega))⟩, fun ε i j h => ?_⟩
  have := h₂ ε i j fun l hl ⟨hε, hi, hj⟩ => h ⟨hε, hi, by interval_cases l <;> simp_all⟩
  exact (e ε i j).some.toEquiv.subsingleton

end Curl

section Toy

/-- A small factor with generators `a = 0`, `b = 1`, `c = 2`: `a` odd, `b` even, `c` odd and one
homological degree higher. The differential of the factorizations takes `a` to `b`, that of the
complex `a` to `c`. -/
noncomputable def toy : Factor ℚ Empty :=
  ⟨Fin 3, fun g => ((![1, 0, 1] g, ![0, 0, 1] g, 0),
    if g = 0 then Finsupp.single 1 1 else 0, if g = 0 then Finsupp.single 2 1 else 0)⟩

/-- A family with the toy as its only factor. -/
noncomputable def oneToy : Fin 1 → Factor ℚ Empty :=
  fun _ => toy

/-- The class of the generator `u` of the toy. -/
noncomputable def oneToyGen (u : Fin 3) : ∀ i, (oneToy i).Gen :=
  fun _ => u

/-- Different generators give different classes. -/
theorem oneToyGen_inj {u v : Fin 3} : oneToyGen u = oneToyGen v ↔ u = v :=
  ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩

/-- The toy twice. -/
noncomputable def twoToys : Fin 2 → Factor ℚ Empty :=
  fun _ => toy

/-- The product of the generators `u` and `v` of two toys. -/
noncomputable def twoToysGen (u v : Fin 3) : ∀ i, (twoToys i).Gen :=
  fun i => if i = 0 then u else v

/-- The signs of the differential of a tensor product: passing an odd generator costs `-1`. -/
theorem totalD_twoToys :
    totalD twoToys (Finsupp.single (twoToysGen 0 0) 1) =
      Finsupp.single (twoToysGen 1 0) 1 - Finsupp.single (twoToysGen 0 1) 1 := by
  have hp : parityBefore twoToys (twoToysGen 0 0) 0 = 0 ∧
      parityBefore twoToys (twoToysGen 0 0) 1 = 1 := by
    refine ⟨by simp [parityBefore], ?_⟩
    rw [parityBefore, show (Finset.univ.filter (· < (1 : Fin 2))) = {0} by decide,
      Finset.sum_singleton]
    rfl
  have hu : ∀ w : Fin 3, Function.update (twoToysGen 0 0) 0 w = twoToysGen w 0 ∧
      Function.update (twoToysGen 0 0) 1 w = twoToysGen 0 w := fun w => by
    constructor <;> funext i <;> fin_cases i <;> rfl
  rw [totalD, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two, hp.1, hp.2]
  change ((0 : ℤ).negOnePow : ℤ) • (Finsupp.single (1 : Fin 3) 1).mapDomain
      (Function.update (twoToysGen 0 0) 0) + ((1 : ℤ).negOnePow : ℤ) •
        (Finsupp.single (1 : Fin 3) 1).mapDomain (Function.update (twoToysGen 0 0) 1) = _
  erw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rw [(hu 1).1, (hu 1).2]
  simp [sub_eq_add_neg]

/-- The signs of the differential of the complex: passing homological degree one costs `-1`. -/
theorem totalDelta_twoToys :
    totalDelta twoToys (Finsupp.single (twoToysGen 2 0) 1) =
      -Finsupp.single (twoToysGen 2 2) 1 := by
  have hp : homDegreeBefore twoToys (twoToysGen 2 0) 1 = 1 := by
    rw [homDegreeBefore, show (Finset.univ.filter (· < (1 : Fin 2))) = {0} by decide,
      Finset.sum_singleton]
    rfl
  have hu : Function.update (twoToysGen 2 0) 1 (2 : Fin 3) = twoToysGen 2 2 := by
    funext i; fin_cases i <;> rfl
  rw [totalDelta, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two, hp]
  change _ • (0 : Fin 3 →₀ MvPolynomial Empty ℚ).mapDomain (Function.update (twoToysGen 2 0) 0) +
      ((1 : ℤ).negOnePow : ℤ) • (Finsupp.single (2 : Fin 3) 1).mapDomain
        (Function.update (twoToysGen 2 0) 1) = _
  erw [Finsupp.mapDomain_zero, Finsupp.mapDomain_single]
  rw [hu]
  simp

/-- The homology of the factorizations is taken first: `c` survives in parity `1` and homological
degree `1`, though it is the image of `a`, which is no cycle. -/
theorem nontrivial_oneToy : Nontrivial (totalHomology oneToy (fun v : Empty => v.elim) 1 1 0) := by
  classical
  have hsum : ∀ g : ∀ i, (oneToy i).Gen, ∃ u : Fin 3, g = oneToyGen u := fun g =>
    ⟨g 0, funext fun i => by fin_cases i; rfl⟩
  have hd : ∀ g, totalD oneToy (Finsupp.single (oneToyGen g) 1) =
      if g = 0 then Finsupp.single (oneToyGen 1) 1 else 0 := fun g => by
    rw [totalD, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_one,
      show parityBefore oneToy (oneToyGen g) 0 = 0 by simp [parityBefore], Int.negOnePow_zero,
      Units.val_one, one_smul]
    change Finsupp.mapDomain _ (if g = 0 then Finsupp.single (1 : Fin 3) 1 else 0) = _
    split_ifs
    · erw [Finsupp.mapDomain_single]
      exact congrArg (Finsupp.single · _) (funext fun i => by fin_cases i; rfl)
    · exact Finsupp.mapDomain_zero
  have hδ : ∀ g, totalDelta oneToy (Finsupp.single (oneToyGen g) 1) =
      if g = 0 then Finsupp.single (oneToyGen 2) 1 else 0 := fun g => by
    rw [totalDelta, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_one,
      show homDegreeBefore oneToy (oneToyGen g) 0 = 0 by simp [homDegreeBefore],
      Int.negOnePow_zero, Units.val_one, one_smul]
    change Finsupp.mapDomain _ (if g = 0 then Finsupp.single (2 : Fin 3) 1 else 0) = _
    split_ifs
    · erw [Finsupp.mapDomain_single]
      exact congrArg (Finsupp.single · _) (funext fun i => by fin_cases i; rfl)
    · exact Finsupp.mapDomain_zero
  have hsingle : ∀ (u : Fin 3) (p : MvPolynomial Empty ℚ),
      (Finsupp.single (oneToyGen u) p : Total oneToy) = p • Finsupp.single (oneToyGen u) 1 :=
    fun u p => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hrange : ∀ y, totalD oneToy y (oneToyGen 2) = 0 := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single g p =>
      obtain ⟨u, rfl⟩ := hsum g
      rw [hsingle, map_smul, hd]
      fin_cases u <;> simp [oneToyGen_inj]
  let x : Total oneToy := Finsupp.single (oneToyGen 2) 1
  have hx : x ∈ cocycles oneToy (fun v : Empty => v.elim) 1 1 0 := by
    refine ⟨⟨fun g => ?_, ?_⟩, ⟨0, ?_⟩⟩
    · simp only [x, Finsupp.single_apply]
      split_ifs with h
      · subst h
        refine ⟨fun hne => absurd
          ⟨(Fin.sum_univ_one _).trans rfl, (Fin.sum_univ_one _).trans rfl⟩ hne, ?_⟩
        rw [show ∑ l, (oneToy l).qDegree (oneToyGen 2 l) = 0 from
          (Fin.sum_univ_one fun l => (oneToy l).qDegree (oneToyGen 2 l)).trans rfl, sub_zero]
        exact isWeightedHomogeneous_one ℚ _
      · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero ℚ _ _⟩
    · exact (hd 2).trans (if_neg (by decide))
    · exact (map_zero _).trans ((hδ 2).trans (if_neg (by decide))).symm
  refine nontrivial_of_ne ⟨(coboundaries oneToy (fun v : Empty => v.elim) 1 1 0).mkQ x,
    Submodule.mem_map_of_mem hx⟩ 0 fun e => ?_
  obtain ⟨u, ⟨y, rfl⟩, v, ⟨w, ⟨hw, hwd⟩, rfl⟩, hsum'⟩ :=
    Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val e))
  have key : ∀ w : Total oneToy, totalDelta oneToy w (oneToyGen 2) = w (oneToyGen 0) ∧
      totalD oneToy w (oneToyGen 1) = w (oneToyGen 0) := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu.1, hu.2, hv.1, hv.2]
    | single g p =>
      obtain ⟨u, rfl⟩ := hsum g
      rw [hsingle, map_smul, map_smul, hd, hδ]
      fin_cases u <;> simp [oneToyGen_inj]
  have h2 := congrArg (fun z : Total oneToy => z (oneToyGen 2)) hsum'
  simp only [Finsupp.add_apply, LinearMap.restrictScalars_apply, hrange, zero_add, (key w).1,
    x, Finsupp.single_eq_same] at h2
  rw [← (key w).2, show totalD oneToy w = 0 from hwd] at h2
  simp at h2

/-- In parity `0` and homological degree `0` nothing survives: `b` is a boundary. -/
theorem subsingleton_oneToy :
    Subsingleton (totalHomology oneToy (fun v : Empty => v.elim) 0 0 0) := by
  have hb : cocycles oneToy (fun v : Empty => v.elim) 0 0 0 ≤
      coboundaries oneToy (fun v : Empty => v.elim) 0 0 0 := by
    rintro x ⟨⟨hx, -⟩, -⟩
    refine Submodule.mem_sup_left ⟨x (oneToyGen 1) • Finsupp.single (oneToyGen 0) 1, ?_⟩
    rw [LinearMap.restrictScalars_apply, map_smul, totalD, Finsupp.linearCombination_single,
      one_smul, Fin.sum_univ_one, show parityBefore oneToy (oneToyGen 0) 0 = 0 by
        simp [parityBefore], Int.negOnePow_zero, Units.val_one, one_smul]
    change _ • Finsupp.mapDomain _ (Finsupp.single (1 : Fin 3) 1) = x
    erw [Finsupp.mapDomain_single]
    refine Finsupp.ext fun g => ?_
    have hg : g = oneToyGen (g 0) := funext fun i => by fin_cases i; rfl
    have hu : Function.update (oneToyGen 0) 0 (1 : Fin 3) = oneToyGen 1 :=
      funext fun i => by fin_cases i; rfl
    rw [hu, Finsupp.smul_apply, smul_eq_mul]
    classical
    rw [Finsupp.single_apply]
    split_ifs with h
    · rw [← h, mul_one]
    · rw [mul_zero]
      by_contra hne
      apply h
      have hp := (not_imp_comm.1 (hx g).1 (Ne.symm hne)).1
      obtain ⟨u, rfl⟩ : ∃ u : Fin 3, g = oneToyGen u := ⟨g 0, hg⟩
      refine congrArg oneToyGen ?_
      replace hp : (![1, 0, 1] : Fin 3 → ZMod 2) u = 0 := (Fin.sum_univ_one _).symm.trans hp
      clear hne hg hu
      fin_cases u <;> simp at hp ⊢
  refine ⟨fun u v => Subtype.ext ?_⟩
  have h : ∀ z : totalHomology oneToy (fun v : Empty => v.elim) 0 0 0, z.1 = 0 := fun z => by
    obtain ⟨y, hy, e⟩ := z.2
    exact e ▸ (Submodule.Quotient.mk_eq_zero _).2 (hb hy)
  exact (h u).trans (h v).symm

end Toy

/-- At a positive crossing of two thin strands for `sl_2` the differential that the homology reads
is a morphism of degree `1` that is not null-homotopic, so it is not zero. -/
theorem crossingDifferential_thin :
    IsCrossingDifferential ℚ 2 1 1 true (ColouredKR.crossingDifferential ℚ 2 1 1 true) ∧
      ColouredKR.crossingDifferential ℚ 2 1 1 true ⟨1, by decide⟩ ⟨0, by decide⟩ ≠ 0 := by
  have h := isCrossingDifferential_crossingDifferential ℚ 2 1 1 true
  refine ⟨h, fun e => (h.1 ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)).2 (by decide) (by decide) ?_⟩
  rw [e]
  exact MarkedWeb.Sanity.isNullHomotopic_zero _ ℚ _ _ _

/-- The choice of the differentials is harmless: every family that meets `IsCrossingDifferential`
gives the coloured homology of every diagram in every degree. -/
theorem colouredKRHomology_independent {k : Type} [Field k] [CharZero k] {n : ℕ}
    (D : LinkDiagram n)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (hχ : ∀ a b positive, IsCrossingDifferential k n a b positive (χ a b positive))
    (ε : ZMod 2) (i j : ℤ) :
    Nonempty (colouredKRHomology k D ε i j ≃ₗ[k]
      totalHomology (fun f : Fin (factors k D χ).length => (factors k D χ)[(f : ℕ)])
        MarkedWeb.varDegree ε i j) :=
  nonempty_totalHomology_equiv_of_differentials D
    (fun a b positive => isCrossingDifferential_crossingDifferential k n a b positive) hχ ε i j

end ColouredKRSanity

end FoamCat
