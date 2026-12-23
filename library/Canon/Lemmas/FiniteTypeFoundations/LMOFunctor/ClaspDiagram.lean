import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BesideValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CanonicalLift
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClaspPairing
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Exists
import Canon.Lemmas.Tangle.Parenthesized

/-!
# The row of clasps as a q-tangle diagram

For every word in the letter `•` the clasps side by side in the bracketing of the word form a
q-tangle diagram with that bracketing on both boundary lines, and the product of the series of
the clasps represents `χ⁻¹` of its value with one more `ν` on every arc.

## Main definitions and results

* `FiniteTypeFoundations.IsClaspRow`: clasps side by side along the bracketing of a word.
* `FiniteTypeFoundations.exists_claspDiagram`.
-/

noncomputable section

namespace FiniteTypeFoundations

open CompositeKernel Jacobi StrandChord

variable (Φ : CompletedChordAlgebra ℚ (Fin 3))

/-- The lift of the series of one clasp. -/
def claspLift :
    GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Fin 2 => SiteKind.asterisk)) :=
  canonicalLift (QTangleDecomposition.tangleT.withNu Φ
    fun x => QTangleDecomposition.tangleT.numMinima x + 1)

/-- The series of a row of `g` clasps on their arcs. -/
def arcsRow (g : ℕ) : JacobiSeries ℚ (ArcIndex g g) :=
  ∏ i : Fin g, JacobiSeries.recolour ℚ (fun s => claspArc g (s, i))
    (ofOpenSeries (Fin 2) (claspLift Φ))

/-- It is the row of clasps. -/
theorem recolour_arcsRow (g : ℕ) :
    JacobiSeries.recolour ℚ Sum.inr (arcsRow Φ g) = claspRow Φ g := by
  simp only [arcsRow, claspRow, claspSeries, map_prod, JacobiSeries.recolour_recolour_apply]
  exact Finset.prod_congr rfl fun i _ => rfl

/-- The arcs of two rows of clasps side by side. -/
def besideArcs (a b : ℕ) : ArcIndex a a ⊕ ArcIndex b b ≃ ArcIndex (a + b) (a + b) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- A row of a sum is the two rows side by side. -/
theorem arcsRow_add (a b : ℕ) :
    arcsRow Φ (a + b) = JacobiSeries.recolour ℚ (besideArcs a b ∘ Sum.inl) (arcsRow Φ a) *
      JacobiSeries.recolour ℚ (besideArcs a b ∘ Sum.inr) (arcsRow Φ b) := by
  simp only [arcsRow, map_prod, JacobiSeries.recolour_recolour_apply, Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;>
    exact congrArg (fun u => JacobiSeries.recolour ℚ u _)
      (funext fun s => by fin_cases s <;> rfl)

/-- A lift of the series of a diagram with one more `ν` on every arc, moved along a renaming. -/
theorem exists_lift_renamed {Y Z X : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype X] [DecidableEq X] (e : Y ⊕ Z ≃ X) {A : QTangleDecomposition Y}
    {D : QTangleDecomposition X} {b : CompletedChordAlgebra ℚ Z} {closedZ : Z → Bool}
    (hcl : ∀ w, D.closed (e w) = Sum.elim A.closed closedZ w)
    (hval : D.withNu Φ (fun x => D.numMinima x + 1) =
      CompletedChordAlgebra.pull ℚ (fun x => (e.symm x).getLeft?)
          (A.withNu Φ fun y => A.numMinima y + 1) *
        CompletedChordAlgebra.pull ℚ (fun x => (e.symm x).getRight?) b)
    {G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk))}
    (hG : IsSymmetrizedLift A.closed (A.integralNu Φ fun _ => true) G)
    {H : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Z => SiteKind.asterisk))}
    (hH : IsSymmetrizedLift closedZ (completedChordsToJacobi ℚ closedZ b) H) :
    ∃ K, IsSymmetrizedLift D.closed (D.integralNu Φ fun _ => true) K ∧
      ofOpenSeries X K = JacobiSeries.recolour ℚ (e ∘ Sum.inl) (ofOpenSeries Y G) *
        JacobiSeries.recolour ℚ (e ∘ Sum.inr) (ofOpenSeries Z H) := by
  refine ⟨joinPlainSeries (isJoining_embedPieces e) (sideSeries G H), ?_, ?_⟩
  · show IsSymmetrizedLift D.closed
      (completedChordsToJacobi ℚ D.closed (D.withNu Φ fun x => D.numMinima x + 1)) _
    rw [hval]
    exact isSymmetrizedLift_renamed_sideSeries e hcl hG hH
  · rw [ofOpenSeries_joinPlainSeries_embedPieces e.injective, ofOpenSeries_sideSeries, map_mul,
      JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply]

/-- The diagrams made of clasps side by side along the bracketing of a word in `•`. -/
inductive IsClaspRow :
    ∀ {g : ℕ}, QTangleDecomposition (ArcIndex g g) → NonAssocWord Unit → Prop
  | empty : IsClaspRow (g := 0)
      (LMOExamples.noStrands.renamed (Equiv.sumEmpty (ArcIndex 0 0) (Fin 0))) 1
  | single : IsClaspRow (g := 1)
      (QTangleDecomposition.tangleT.renamed
        ((Equiv.prodUnique (Fin 2) (Fin 1)).symm.trans (claspArc 1)))
      (NonAssocWord.of ())
  | beside {a b : ℕ} {A : QTangleDecomposition (ArcIndex a a)} {B : QTangleDecomposition (ArcIndex b b)}
      {D : QTangleDecomposition (ArcIndex a a ⊕ ArcIndex b b)} {v w : NonAssocWord Unit} :
      IsClaspRow A v → IsClaspRow B w → D.IsBeside A B →
      IsClaspRow (g := a + b) (D.renamed (besideArcs a b)) (v * w)

/-- What the diagram of a row of clasps has to do. -/
abbrev IsClaspDiagram {g : ℕ} (D : QTangleDecomposition (ArcIndex g g)) (w : NonAssocWord Bool) :
    Prop :=
  (∀ x, D.closed x = false) ∧ D.top = w ∧ D.bottom = w ∧
    ∃ G, IsSymmetrizedLift D.closed (D.integralNu Φ fun _ => true) G ∧
      ofOpenSeries (ArcIndex g g) G = arcsRow Φ g

/-- The empty row. -/
theorem exists_claspDiagram_zero :
    ∃ D, IsClaspRow (g := 0) D 1 ∧ IsClaspDiagram Φ (g := 0) D 1 := by
  let e : ArcIndex 0 0 ⊕ Fin 0 ≃ ArcIndex 0 0 := Equiv.sumEmpty _ _
  refine ⟨LMOExamples.noStrands.renamed e, IsClaspRow.empty, fun _ => rfl, rfl, rfl,
    LMOExamples.emptySeries _, ?_, ?_⟩
  · have h : (LMOExamples.noStrands.renamed e).withNu Φ
        (fun x => (LMOExamples.noStrands.renamed e).numMinima x + 1) = 1 := by
      rw [QTangleDecomposition.withNu,
        LMOExamples.compositeValue_eq_one _ _ fun j => absurd j.2 (Nat.not_lt_zero _), mul_one]
      exact List.prod_eq_one fun y hy => by
        obtain ⟨x, -, -⟩ := List.mem_map.mp hy
        exact isEmptyElim x
    show IsSymmetrizedLift _ (completedChordsToJacobi ℚ _
      ((LMOExamples.noStrands.renamed e).withNu Φ fun x =>
        (LMOExamples.noStrands.renamed e).numMinima x + 1)) _
    rw [h]
    exact LMOExamples.isSymmetrizedLift_emptySeries _
  · rw [LMOExamples.ofOpenSeries_emptySeries, arcsRow, Finset.univ_eq_empty, Finset.prod_empty]

/-- One clasp. -/
theorem exists_claspDiagram_one :
    ∃ D, IsClaspRow (g := 1) D (NonAssocWord.of ()) ∧
      IsClaspDiagram Φ (g := 1) D (bulletWord (NonAssocWord.of ())) := by
  let e₁ : Fin 2 ≃ ArcIndex 1 1 :=
    (Equiv.prodUnique (Fin 2) (Fin 1)).symm.trans (claspArc 1)
  let e : Fin 2 ⊕ Empty ≃ ArcIndex 1 1 := (Equiv.sumEmpty _ _).trans e₁
  refine ⟨QTangleDecomposition.tangleT.renamed e₁, IsClaspRow.single, fun _ => rfl, rfl, rfl, ?_⟩
  obtain ⟨K, hK, hK'⟩ := exists_lift_renamed Φ e (A := QTangleDecomposition.tangleT)
    (D := QTangleDecomposition.tangleT.renamed e₁) (b := 1) (closedZ := Empty.elim)
    (fun w => by rcases w with w | w; exacts [rfl, w.elim])
    (by
      rw [map_one, mul_one]
      refine (QTangleDecomposition.withNu_renamed Φ QTangleDecomposition.tangleT e₁
        fun y => QTangleDecomposition.tangleT.numMinima y + 1).trans ?_
      refine congrArg (fun p => CompletedChordAlgebra.pull ℚ p _) (funext fun x => ?_)
      rfl)
    (G := claspLift Φ) (isSymmetrizedLift_canonicalLift _ _)
    (H := LMOExamples.emptySeries Empty) (LMOExamples.isSymmetrizedLift_emptySeries _)
  refine ⟨K, hK, ?_⟩
  rw [hK', LMOExamples.ofOpenSeries_emptySeries, map_one, mul_one, arcsRow, Fin.prod_univ_one]
  rfl

/-- Two rows side by side. -/
theorem exists_claspDiagram_add {a b : ℕ} {A : QTangleDecomposition (ArcIndex a a)}
    {B : QTangleDecomposition (ArcIndex b b)} {v v' : NonAssocWord Unit}
    (hA : IsClaspRow A v ∧ IsClaspDiagram Φ A (bulletWord v))
    (hB : IsClaspRow B v' ∧ IsClaspDiagram Φ B (bulletWord v')) :
    ∃ D, IsClaspRow (g := a + b) D (v * v') ∧
      IsClaspDiagram Φ (g := a + b) D (bulletWord (v * v')) := by
  rw [map_mul]
  obtain ⟨hrA, hcA, htA, hbA, G, hG, hG'⟩ := hA
  obtain ⟨hrB, hcB, htB, hbB, H, hH, hH'⟩ := hB
  obtain ⟨D₀, h⟩ := QTangleDecomposition.exists_isBeside (A := A) (B := B)
  set e := besideArcs a b
  have hcl : ∀ w, (D₀.renamed e).closed (e w) = Sum.elim A.closed B.closed w := fun w => by
    show D₀.closed (e.symm (e w)) = _
    rw [e.symm_apply_apply, h.closed]
  refine ⟨D₀.renamed e, hrA.beside hrB h, fun x => ?_, (h.top.trans (by rw [htA, htB]) :),
    (h.bottom.trans (by rw [hbA, hbB]) :), ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective x
    rw [hcl]
    rcases w with w | w <;> simp [hcA, hcB]
  obtain ⟨K, hK, hK'⟩ := exists_lift_renamed Φ e (D := D₀.renamed e)
    (b := B.withNu Φ fun y => B.numMinima y + 1) hcl
    (by
      rw [h.withNu_renamed Φ e]
      simp only [QTangleDecomposition.numMinima_renamed, e.symm_apply_apply, h.numMinima_eq,
        Sum.elim_inl, Sum.elim_inr])
    hG (H := H) hH
  exact ⟨K, hK, by rw [hK', hG', hH', arcsRow_add]⟩

/-- **Rows of clasps as diagrams**: for a word in `•` of length `g` there is a diagram with this
bracketing on both lines on which the row of clasps represents `χ⁻¹` of the value. -/
theorem exists_claspDiagram (v : NonAssocWord Unit) {g : ℕ} (hv : v.length = g) :
    ∃ D : QTangleDecomposition (ArcIndex g g), IsClaspRow D v ∧ (∀ x, D.closed x = false) ∧
      D.top = bulletWord v ∧ D.bottom = bulletWord v ∧
      ∃ G, IsSymmetrizedLift D.closed (D.integralNu Φ fun _ => true) G ∧
        JacobiSeries.recolour ℚ Sum.inr (ofOpenSeries (ArcIndex g g) G) = claspRow Φ g := by
  suffices H : ∃ D, IsClaspRow (g := v.length) D v ∧
      IsClaspDiagram Φ (g := v.length) D (bulletWord v) by
    subst hv
    obtain ⟨D, hr, hc, ht, hb, G, hG, hG'⟩ := H
    exact ⟨D, hr, hc, ht, hb, G, hG, by rw [hG', recolour_arcsRow]⟩
  refine WithOne.cases_on v (exists_claspDiagram_zero Φ) fun u => ?_
  induction u with
  | ih1 i => exact exists_claspDiagram_one Φ
  | ih2 x y hx hy =>
    obtain ⟨A, hA⟩ := hx
    obtain ⟨B, hB⟩ := hy
    have hl : NonAssocWord.length ((x * y : FreeMagma Unit) : NonAssocWord Unit) =
        NonAssocWord.length (x : NonAssocWord Unit) +
          NonAssocWord.length (y : NonAssocWord Unit) :=
      NonAssocWord.length_mul (x : NonAssocWord Unit) (y : NonAssocWord Unit)
    rw [hl, WithOne.coe_mul]
    exact exists_claspDiagram_add Φ hA hB

end FiniteTypeFoundations

end
