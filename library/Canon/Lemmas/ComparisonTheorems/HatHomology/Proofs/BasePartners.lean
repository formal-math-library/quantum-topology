/-
Lemmas only: the admissible diagrams of a three-manifold are partners of each other.
-/
import Canon.FloerAnalysis.MovesConnectDiagrams.Proofs
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.MovedPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths

/-!
# The diagrams of a three-manifold

The basepoints of a diagram may serve as its marks.  They filter its hat complex by one level, and
moves carry them along.  So the moves between the admissible diagrams of a closed three-manifold
give partners.

## Main definitions

* `ComparisonTheorems.HatHomology.baseMarks`: the basepoints as marks.
* `ComparisonTheorems.HatHomology.GradedPart.ofDegree`: all generators of a diagram with degrees.

## Main results

* `ComparisonTheorems.HatHomology.arePartners_of_isDiagramOf`: the diagrams of a manifold.

This file contains lemmas and two auxiliary definitions.
-/

open Set Relation HeegaardFloer FloerAnalysis FloerAnalysis.PointedDiagram
open FarFloer.Signs (toBasedDiagram)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- The basepoints of a diagram as marks. -/
def baseMarks (D : PointedDiagram) : Finset D.Surface :=
  Finset.univ.map ⟨D.w, D.w_injective⟩

variable {D E : PointedDiagram}

/-- The basepoints filter the hat complex of an admissible diagram. -/
theorem isFiltered_baseMarks (h : D.IsAdmissible) : BP.IsFiltered ⟨D, baseMarks D⟩ :=
  ⟨h, fun P hP => (Finset.sum_map _ _ P).trans
    (Finset.sum_eq_zero fun i _ => hP.2.1 _ (mem_range_self i))⟩

/-- All generators of a diagram with degrees are a graded part. -/
def GradedPart.ofDegree {M : D.Generator → ℤ} (h : ∀ {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1} {μ : ℤ}
    {f : D.Surface → ℤ}, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
    FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      M x - M y = μ - 2 * ∑ i, f (D.w i)) : GradedPart (toBasedDiagram D) (baseMarks D) where
  gens := univ
  maslov := M
  alexander _ := 0
  mem_of_class _ _ := mem_univ _
  sub_eq _ hμ hf := ⟨h hμ hf, by
    rw [sub_self, eq_comm, sub_eq_zero]
    exact Finset.sum_map _ _ _⟩

/-- A move without further points carries the basepoints along. -/
theorem eq_empty_and_isMove {Z : Set E.Surface} (h : D.IsMove ∅ E Z) :
    Z = ∅ ∧ D.IsMove (baseMarks D : Set D.Surface) E (baseMarks E : Set E.Surface) := by
  have hw : ∀ D : PointedDiagram, (baseMarks D : Set D.Surface) = range D.w := fun D => by
    simp [baseMarks]
  rw [hw, hw]
  rcases h with ⟨e, he, hz⟩ | ⟨e, hw, hz, h⟩ | ⟨e, hw, hz, h⟩ |
    ⟨p, a, b, c, f, hp, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hw, hz⟩ |
    ⟨p, a, b, c, f, hp, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hw, hz⟩
  · exact ⟨hz.symm.trans (image_empty _), .inl ⟨e, he, he.2.2.2⟩⟩
  · obtain rfl := hz.symm.trans (image_empty _)
    rw [union_empty] at h
    exact ⟨rfl, .inr (.inl ⟨e, hw, hw, by rwa [union_self]⟩)⟩
  · obtain rfl := hz.symm.trans (image_empty _)
    rw [union_empty] at h
    exact ⟨rfl, .inr (.inr (.inl ⟨e, hw, hw, by rwa [union_self]⟩))⟩
  · obtain rfl := hz.symm.trans (image_empty _)
    exact ⟨rfl, .inr (.inr (.inr (.inl ⟨p, a, b, c, f, fun h => hp (.inl (h.elim id .inr)), h₁, h₂,
      h₃, h₄, h₅, h₆, h₇, h₈, hw, hw⟩)))⟩
  · exact ⟨image_eq_empty.1 hz, .inr (.inr (.inr (.inr ⟨p, a, b, c, f,
      fun h => hp (.inl (h.elim id .inr)), h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, hw, hw⟩)))⟩

/-- **The diagrams of a manifold**: admissible ones with one basepoint are partners. -/
theorem arePartners_of_isDiagramOf {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hk : D.k = 1) (hk' : E.k = 1) (hD : D.IsDiagramOf o)
    (hE : E.IsDiagramOf o) (hA : D.IsAdmissible) (hA' : E.IsAdmissible) :
    ArePartners ⟨D, baseMarks D⟩ ⟨E, baseMarks E⟩ := by
  obtain ⟨-, h⟩ := (moves_connect_pointed_diagrams_proved o).2.2 D E hk hk' hD hE hA hA'
  suffices key : ∀ Q : Σ E : PointedDiagram, Set E.Surface, ReflTransGen
      (fun P Q : Σ E : PointedDiagram, Set E.Surface => IsMove P.1 P.2 Q.1 Q.2 ∧ Q.1.IsAdmissible)
      ⟨D, ∅⟩ Q → Q.2 = ∅ ∧ Q.1.IsAdmissible ∧
        ArePartners ⟨D, baseMarks D⟩ ⟨Q.1, baseMarks Q.1⟩ from (key _ h).2.2
  intro Q hQ
  induction hQ with
  | refl =>
    have h := isPathIndependent (P := ⟨toBasedDiagram D, baseMarks D⟩) hA fun _ hp =>
      BP.notMem_circleSet_of_vanishesOnPeriodic (isFiltered_baseMarks hA).2 hp
    have h' : HasPartners ⟨toBasedDiagram D, baseMarks D⟩ ⟨toBasedDiagram D, baseMarks D⟩ :=
      fun A A' o' => (h A A' o').imp fun _ ho N => ⟨N, ho N⟩
    exact ⟨rfl, hA, h', h'⟩
  | @tail P Q _ hPQ ih =>
    obtain ⟨hm, hA⟩ := hPQ
    rw [ih.1] at hm
    obtain ⟨hQ, hm⟩ := eq_empty_and_isMove hm
    exact ⟨hQ, hA, ih.2.2.trans (arePartners_of_isMove (by simp [baseMarks])
      (isFiltered_baseMarks ih.2.1) (isFiltered_baseMarks hA) hm)⟩

end ComparisonTheorems.HatHomology

end
