import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsFoldCompare

/-!
# Folded discs along an edge are planar

Over the vertices sent to `0` in one direction, the diagonal folded configurations obey the rule of
thirds on the lines of the fold. So an algebra over little discs which restricts to an iterated
algebra reads through the rule of folded discs as that algebra restricted along the lines of the
fold and pushed to their points.

## Main results

* `Canon.FoldGrid.isDiagonal_pointPart`
* `Canon.DiscAlgebra.isEquivalentTo_restrictAlong_ofLower_edgeSet`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon

namespace FoldGrid

open LittleDiscs Planar

/-- Diagonal configurations of points on the lines of a fold obey the rule of thirds. -/
theorem rules_spot_of_lines {A B : ThirdsGrid} (g : A ⟶ B) {X : FoldGrid} (d : Fin 2) (K : ℕ)
    (p : Fin A.card → X.Point) (e : Fin A.card → ℕ)
    (he : ∀ i, e i = ![(p i).1.1.1.1, (p i).1.1.1.2] d)
    (hx : ∀ i, A.x i = ![(p i).1.1.1.1, (p i).1.1.1.2] d.rev)
    (hline : ∀ i, ((p i).1.2 = true ∧ A.y i = e i + 1 ∧ A.y i ≤ K) ∨
      ((p i).1.2 = false ∧ K < A.y i ∧ A.y i + e i + 1 = K + K ∧ e i + 1 < K))
    (hinner : ∀ i, (p i).1.1.1 ∈ X.inner ↔ e i + 1 < K)
    (h1 : ∀ i, A.third i ≤ 1 ↔ A.y i ≤ K) (h1' : ∀ i, 1 ≤ A.third i ↔ K ≤ A.y i)
    {δ : ℝ} (hδ : 0 ≤ δ) {N : ℕ} (hN : ∀ q : X.Cell, q.1.1 + q.1.2 ≤ 2 * N) :
    ThirdsGrid.Rules g (fun i ↦ mirrorFor d (X.spot δ N (p i))) (δ / 4) := by
  have hsumN : ∀ i, A.x i + e i = (p i).1.1.1.1 + (p i).1.1.1.2 := fun i ↦ by
    rw [hx, he]
    match d with
    | 0 => exact add_comm _ _
    | 1 => rfl
  have hsum : ∀ i, (A.x i : ℝ) + e i = ((p i).1.1.1.1 : ℝ) + (p i).1.1.1.2 := fun i ↦ by
    exact_mod_cast hsumN i
  have hspot : ∀ i, mirrorFor d (X.spot δ N (p i)) 0 = δ * ((A.x i : ℝ) - e i) := fun i ↦ by
    rw [mirrorFor_apply, hx, he]
    match d with
    | 0 =>
      rw [if_pos ⟨rfl, rfl⟩]
      show -(δ * (((p i).1.1.1.1 : ℝ) - (p i).1.1.1.2)) = _
      rw [show (Fin.rev 0 : Fin 2) = 1 from rfl]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    | 1 =>
      rw [if_neg (fun h ↦ absurd h.1 (by decide))]
      rfl
  refine ThirdsGrid.rules_of_diagonal _ e (δ := δ) (N := 2 * N + 1) (by linarith)
    (by linarith) (fun i ↦ ?_) ?_ ?_ ?_ ?_ _ hspot ?_ ?_ ?_
  · have := hN (p i).1.1
    have := hsumN i
    omega
  · intro i i' hi hi' hy
    have := (h1 i).1 hi
    have := (h1 i').1 hi'
    rcases hline i with ⟨-, a₁, a₂⟩ | ⟨-, a₁, a₂, -⟩ <;>
      rcases hline i' with ⟨-, b₁, b₂⟩ | ⟨-, b₁, b₂, -⟩ <;> omega
  · intro i i' hi hi' hy
    have := (h1' i).1 hi
    have := (h1' i').1 hi'
    rcases hline i with ⟨-, a₁, a₂⟩ | ⟨-, a₁, a₂, -⟩ <;>
      rcases hline i' with ⟨-, b₁, b₂⟩ | ⟨-, b₁, b₂, -⟩ <;> omega
  · intro i i' hi hi' hy
    have := mt (h1' i).2 (by omega)
    have := mt (h1' i').2 (by omega)
    rcases hline i with ⟨-, a₁, a₂⟩ | ⟨-, a₁, a₂, -⟩ <;>
      rcases hline i' with ⟨-, b₁, b₂⟩ | ⟨-, b₁, b₂, -⟩ <;> omega
  · intro i i' hi hi' hy
    have := mt (h1 i).2 (by omega)
    have := mt (h1 i').2 (by omega)
    rcases hline i with ⟨-, a₁, a₂⟩ | ⟨-, a₁, a₂, -⟩ <;>
      rcases hline i' with ⟨-, b₁, b₂⟩ | ⟨-, b₁, b₂, -⟩ <;> omega
  all_goals intro i hi
  all_goals rw [mirrorFor_apply, if_neg (fun h ↦ absurd h.2 (by decide))]
  · have hy := mt (h1' i).2 (by omega)
    rcases hline i with ⟨hs, a₁, a₂⟩ | ⟨hs, a₁, a₂, -⟩
    · simp only [spot, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [if_pos ((hinner i).2 (by omega)), hs, cond_true, hsum]
      push_cast
      ring
    · omega
  · have hy := (h1 i).1 (by omega)
    have hy' := (h1' i).1 (by omega)
    simp only [spot, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine if_neg fun h ↦ ?_
    have := (hinner i).1 h
    rcases hline i with ⟨hs, a₁, a₂⟩ | ⟨hs, a₁, a₂, -⟩ <;> omega
  · have hy := mt (h1 i).2 (by omega)
    rcases hline i with ⟨hs, a₁, a₂⟩ | ⟨hs, a₁, a₂, a₃⟩
    · omega
    · simp only [spot, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [if_pos ((hinner i).2 a₃), hs, cond_false]
      push_cast
      linarith [congrArg (δ * ·) (hsum i)]

/-- Points standing on lines, positive up to the middle and negative beyond it, are diagonal. -/
theorem isDiagonal_of_lines {J : Type} [SmallCategory J] {Φ : J ⥤ FoldGrid}
    {P : J ⥤ (MultiSimplex 2)ᵒᵖ} {d : Fin 2} {M : RowCut P d}
    (Q : CellsPart M.functor (Φ ⋙ count))
    (hx : ∀ c i, (M.functor.obj c).x (Q.cell c i) = ![((Φ.obj c).index.symm i).1.1.1.1,
      ((Φ.obj c).index.symm i).1.1.1.2] d.rev)
    (hline : ∀ c i,
      let p := (Φ.obj c).index.symm i
      let y := (M.functor.obj c).y (Q.cell c i)
      let e := ![p.1.1.1.1, p.1.1.1.2] d
      (p.1.2 = true ∧ y = e + 1 ∧ y ≤ M.middle c) ∨
        (p.1.2 = false ∧ M.middle c < y ∧ y + e + 1 = M.middle c + M.middle c ∧
          e + 1 < M.middle c))
    (hinner : ∀ c i, let p := (Φ.obj c).index.symm i
      p.1.1.1 ∈ (Φ.obj c).inner ↔ ![p.1.1.1.1, p.1.1.1.2] d + 1 < M.middle c) :
    Q.IsDiagonal := fun {c _} f _ hδ _ hN ↦
  rules_spot_of_lines (Q.functor.map f) d (M.middle c) (fun i ↦ (Φ.obj c).index.symm i)
    (fun i ↦ ![((Φ.obj c).index.symm i).1.1.1.1, ((Φ.obj c).index.symm i).1.1.1.2] d)
    (fun _ ↦ rfl) (hx c) (hline c) (hinner c) (fun _ ↦ third_rowsGrid_le_one _ _ _ _)
    (fun _ ↦ one_le_third_rowsGrid _ _ _ _) hδ hN

variable {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) {d : Fin 2} {a : k d ⟶ ⦋1⦌} {c : (Over k)ᵒᵖ}

theorem cellEdge_eq_coord (p : (lowerGrid (edgeSet d a) c.unop).Point) (i : Fin 2) :
    (finPiFinEquiv.symm (cellEdge p.1.1) i : ℕ) = ![p.1.1.1.1, p.1.1.1.2] i := by
  rw [← edgeCoord_cellEdge p.1.1]
  match i with
  | 0 => rfl
  | 1 => rfl

theorem x_lineCell (p : (lowerGrid (edgeSet d a) c.unop).Point) :
    ((fullThirds r d a).obj c).x (lineCell r p) = ![p.1.1.1.1, p.1.1.1.2] d.rev :=
  ((standsFor_lineCell (r := r) p).1.2 d.rev (fun h ↦ by
    match d with
    | 0 => exact absurd h (by decide)
    | 1 => exact absurd h (by decide))).symm.trans (cellEdge_eq_coord p d.rev)

theorem line_lineCell (p : (lowerGrid (edgeSet d a) c.unop).Point) :
    let K := foldSize (c.unop.hom d ≫ a)
    let y := ((fullThirds r d a).obj c).y (lineCell r p)
    let e := ![p.1.1.1.1, p.1.1.1.2] d
    (p.1.2 = true ∧ y = e + 1 ∧ y ≤ K) ∨
      (p.1.2 = false ∧ K < y ∧ y + e + 1 = K + K ∧ e + 1 < K) := by
  intro K y e
  have h : e = (finPiFinEquiv.symm (cellEdge p.1.1) d : ℕ) := (cellEdge_eq_coord p d).symm
  rw [h]
  exact (standsFor_lineCell (r := r) p).line_eq

theorem mem_inner_edgeSet_iff (p : (lowerGrid (edgeSet d a) c.unop).Point) :
    p.1.1.1 ∈ (lowerGrid (edgeSet d a) c.unop).inner ↔
      ![p.1.1.1.1, p.1.1.1.2] d + 1 < foldSize (c.unop.hom d ≫ a) := by
  rw [mem_inner_iff, high_mem_edgeSet_iff, cellEdge_eq_coord]

variable (d a)

/-- **Along an edge the diagonal folded configurations obey the rule of thirds.** -/
theorem isDiagonal_pointPart : (pointPart r d a).IsDiagonal := by
  refine isDiagonal_of_lines _ (fun c i ↦ ?_) (fun c i ↦ ?_) fun c i ↦ ?_
  · exact x_lineCell r (pointAt c i)
  · exact line_lineCell r (pointAt c i)
  · exact mem_inner_edgeSet_iff (pointAt c i)

end FoldGrid

namespace DiscAlgebra

open LittleDiscs FoldGrid Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra 2 S)
  {A : EnAlgebra ((S.gridDiagram 2).obj (SegalGamma.mk 1))}
  {k k₀ : MultiSimplex 2} (r : k ⟶ k₀) (d : Fin 2) (a : k d ⟶ ⦋1⦌)

/-- **Folded discs along an edge are planar**: the iterated algebra restricted along the lines of
the fold and pushed to their points is equivalent to the algebra over little discs read through
folded discs. -/
theorem isEquivalentTo_restrictAlong_ofLower_edgeSet
    (s : CategoryTheory.nerve FoldGrid ⟶ (FoldGrid.foldRule.part : SSet.{0}))
    (hs : s ≫ FoldGrid.foldRule.partBase = 𝟙 _)
    (F : NerveSection (nerveMap FoldGrid.count) S.diagram)
    (hF : ∀ {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve FoldGrid).obj m),
      F.app x ≍ D.toSection.app ((s ≫ FoldGrid.foldRule.partDiscs).app m x))
    (hA : D.RestrictsTo A) :
    (F.restrictAlong (ofLower (edgeSet d a)) rfl).IsEquivalentTo fun {m} x ↦
      (S.diagram.map (ThirdsGrid.cells.map ((pointPart r d a).forget.app
        (show ComposableArrows (Over k)ᵒᵖ m.unop.len from x).right))).app m
        ((S.diagram.map (SegalGamma.oneSmash _)).app m
          (A.1.app (m := m) ((nerveMap (lines r d a)).app m x))) :=
  D.isEquivalentTo_restrictAlong_of_cellsPart (isDiagonal_pointPart r d a) s hs F hF hA

end DiscAlgebra

end Canon
