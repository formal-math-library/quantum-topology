import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Member.Inflection

/-!
# The idle faces of the configuration of a pair

A member of a model of folds submerses onto both times wherever the fold misses the box.  Over the
bottom of the lower right boxes and over the top of the upper left boxes the standard cubic stays
inside, so the members of the configuration have no turns there.

## Main results

* `CobordismLow.Sites.IsFoldModel.surjects_zero`: no turns where the fold misses the box.
* `CobordismLow.Sites.PairData.surjects_pairMap_bottom`, `surjects_pairMap_top`: the idle faces.
* `CobordismLow.Sites.PairData.part_pairMap_eq_empty`: no points where the fold misses the box.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Local (pairIndex vertexMap)

noncomputable section

namespace CobordismLow.Sites

/-- A member of a model of folds has no turns when the fold misses the box. -/
theorem IsFoldModel.surjects_zero {P : Type} [TopologicalSpace P] [T2Space P] {k : Fin 2 → ℕ}
    {m : ℕ} {a : SimplexCategory} {D : MovingGrid P k} {μ : ℝ × P → ℝ} {ε : ℝ}
    {F : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ} {o : Option (Fin m)}
    (h : IsFoldModel D μ ε F o) {tag : (Fin 2 → ℝ) × P → ℝ × ℝ}
    (ha : ContinuousOn tag {q | foldTimes ε μ q ∈ D.span q.2})
    (g : C(Canon.TopologicalSimplex a.len, P))
    (hmiss : ∀ s X, ![X, μ (X, g s)] ∉ D.span (g s))
    {p : Point 2 a.len} (hp : p ∈ (h.labelled ha g).family.total) :
    SurjectsOntoTimesFrom (verticalTangent (h.labelled ha g).family.total p) 0 := by
  obtain ⟨q, hq, rfl⟩ : p ∈ (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦ inclPoint 3
      ((Patches.markPoint 0 q.1, foldTimes ε μ (q.1, g q.2)), q.2)) ''
        {q | o.isSome ∧ foldTimes ε μ (q.1, g q.2) ∈ D.span (g q.2)} := by
    rw [(h.isPatchOf ha g).image_eq]
    exact ⟨trivial, hp⟩
  by_contra hn
  have hfold : q.1 1 = 0 := (fold_not_surjects_iff (μ := fun z ↦ μ (z.1, g z.2)) h.ne_zero
    (h.isPatchOf ha g) ((h.smooth.pullback g.continuous).mono fun _ _ ↦ trivial)
    (fun _ _ ↦ ⟨by simp [foldTimes], by simp [foldTimes]⟩) hq).1 hn
  refine hmiss q.2 (q.1 0) ?_
  simpa [foldTimes, hfold] using hq.2

/-- Right of the first cut the standard cubic lies above the lower intervals. -/
theorem neg_two_lt_pairProfile {X : ℝ} (h : -5 / 8 ≤ X) : -2 < pairProfile 0 X := by
  rw [pairProfile]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X + 2) (sq_nonneg (X - 1))]

/-- Left of the cuts the standard cubic lies below the upper intervals. -/
theorem pairProfile_lt_two {X : ℝ} (h : X ≤ -1 / 64) : pairProfile 0 X < 2 := by
  rw [pairProfile]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - X) (sq_nonneg (X + 1))]

namespace PairData

variable {P : Type} [TopologicalSpace P] [T2Space P] {ε : ℝ} (A : PairData P ε) {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P) {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
  (x : (((Local.part Local.pairRegion).toDiagram ⋙ tensorRight S).obj d).obj l)

/-- **The bottom of the lower right boxes is idle.** -/
theorem surjects_pairMap_bottom
    (h₀ : ∀ j, (1 : Fin 4) ≤ vertexMap x.1.1 0 j) (h₁ : ∀ j, vertexMap x.1.1 1 j = (0 : Fin 3)) :
    ∀ p ∈ (((A.pairMap Rd).app d).app l x :
        StructuredFamily (fieldStructure labelType) _ _ _).family.total,
      SurjectsOntoTimesFrom (verticalTangent (((A.pairMap Rd).app d).app l x :
        StructuredFamily (fieldStructure labelType) _ _ _).family.total p) 0 := fun p hp ↦
  (A.isFoldModel_pair x.1.1 x.1.2).surjects_zero A.labelAt.continuous.continuousOn (Rd.read x.2)
    (fun s X ht ↦ by
      have hX : X ∈ Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) (vertexMap x.1.1 0 0))
          ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (vertexMap x.1.1 0 (Fin.last _))) := ht 0
      have hμ : pairProfile 0 X ∈ Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) (vertexMap x.1.1 1 0))
          ((![-2, 1 / 8, 3] : Fin 3 → ℝ) (vertexMap x.1.1 1 (Fin.last _))) := ht 1
      have ha := h₀ 0
      rw [h₁, h₁] at hμ
      generalize vertexMap (d := d) x.1.1 0 0 = a at hX ha
      change Fin 4 at a
      have : -5 / 8 ≤ X := by
        fin_cases a <;> simp at ha hX <;> linarith [hX.1]
      have := neg_two_lt_pairProfile this
      simp at hμ
      linarith [hμ.2]) hp

/-- **The top of the upper left boxes is idle.** -/
theorem surjects_pairMap_top
    (h₀ : ∀ j, vertexMap x.1.1 0 j ≤ (2 : Fin 4)) (h₁ : ∀ j, vertexMap x.1.1 1 j = (2 : Fin 3)) :
    ∀ p ∈ (((A.pairMap Rd).app d).app l x :
        StructuredFamily (fieldStructure labelType) _ _ _).family.total,
      SurjectsOntoTimesFrom (verticalTangent (((A.pairMap Rd).app d).app l x :
        StructuredFamily (fieldStructure labelType) _ _ _).family.total p) 0 := fun p hp ↦
  (A.isFoldModel_pair x.1.1 x.1.2).surjects_zero A.labelAt.continuous.continuousOn (Rd.read x.2)
    (fun s X ht ↦ by
      have hX : X ∈ Ioo ((![-4, -5 / 8, -1 / 32, 3] : Fin 4 → ℝ) (vertexMap x.1.1 0 0))
          ((![-3, -3 / 8, -1 / 64, 4] : Fin 4 → ℝ) (vertexMap x.1.1 0 (Fin.last _))) := ht 0
      have hμ : pairProfile 0 X ∈ Ioo ((![-3, 1 / 16, 2] : Fin 3 → ℝ) (vertexMap x.1.1 1 0))
          ((![-2, 1 / 8, 3] : Fin 3 → ℝ) (vertexMap x.1.1 1 (Fin.last _))) := ht 1
      have hb := h₀ (Fin.last _)
      rw [h₁, h₁] at hμ
      generalize vertexMap (d := d) x.1.1 0 (Fin.last _) = b at hX hb
      change Fin 4 at b
      have : X ≤ -1 / 64 := by
        fin_cases b <;> simp at hb hX <;> linarith [hX.2]
      have := pairProfile_lt_two this
      simp at hμ
      linarith [hμ.1]) hp

/-- A member of the configuration whose fold misses the box has no points. -/
theorem part_pairMap_eq_empty
    (hmiss : ∀ q : (Fin 2 → ℝ) × P,
      foldTimes ε (fun z ↦ pairProfile 0 z.1) q ∉ (faceGrid (pairGrid P) x.1.1).span q.2)
    (β : Fin (HigherCat.Bridge.toCanonGamma.obj d.1).card) :
    (((A.pairMap Rd).app d).app l x : StructuredFamily
      (fieldStructure labelType) _ _ _).family.part β = ∅ :=
  eq_empty_iff_forall_notMem.2 fun p hp ↦ by
    have h := A.isFoldModel_pair x.1.1 x.1.2
    have hp' : p ∈ (h.labelled A.labelAt.continuous.continuousOn (Rd.read x.2)
        (a := l.unop)).family.total := BordismFamily.mem_total_of_mem_part _ hp
    obtain ⟨q, hq, -⟩ : p ∈ (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l.unop.len ↦
        inclPoint 3 ((Patches.markPoint 0 q.1,
          foldTimes ε (fun z : ℝ × P ↦ pairProfile 0 z.1) (q.1, Rd.read x.2 q.2)), q.2)) ''
        {q | (colour x.1.1).isSome ∧ foldTimes ε (fun z : ℝ × P ↦ pairProfile 0 z.1)
          (q.1, Rd.read x.2 q.2) ∈ (faceGrid (pairGrid P) x.1.1).span (Rd.read x.2 q.2)} := by
      rw [(h.isPatchOf A.labelAt.continuous.continuousOn (Rd.read x.2)).image_eq]
      exact ⟨trivial, hp'⟩
    exact hmiss _ hq.2

end PairData

end CobordismLow.Sites
