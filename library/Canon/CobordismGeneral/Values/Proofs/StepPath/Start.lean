import Canon.CobordismGeneral.Generation.Proofs.Exports.ExchangeMember
import Canon.CobordismGeneral.Values.Proofs.StepPath.Path

/-!
# The box of the exchange as a planar member

On each face the first corner of the path is the family of a planar model of the sheared exchange
at `-1` over any parameters, with the label of its saddle.

## Main results

* `CobordismGeneral.Values.exchangeCorner_app_eq_family`: the value on a face.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon.Bordism HigherCat
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Local (insertParam pairIndex cornerVertices vertexMap)
open CobordismLow.Sites (intervalReading)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {j c : ℕ} (hk : c + 2 ≤ j + 3) (hc : c ≤ j + 1)

/-- **On a face the box of the exchange is a planar member of the exchange at minus one.** -/
theorem exchangeCorner_app_eq_family {d : Local.Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (y : (((Local.part (cubeCorner (j + 1))).toDiagram).obj d).obj l) {P' : Type}
    [TopologicalSpace P'] [T2Space P'] {D' : MovingGrid P' fun r ↦ (d.2.unop r).len}
    {τ : C(P', ℝ)} (h' : IsPlanarModel D' (exchangeProfile τ) (pathFraming hk P'))
    (g' : C(Canon.TopologicalSimplex l.unop.len, P')) (hτ : ∀ u, τ (g' u) = -1)
    (hlo : ∀ r i u, D'.lo r i (g' u) =
      (saddleGrid (gammaGrid Unit) (exchangeEdge Unit) (gammaEdge Unit) j).lo r
        (vertexMap (k := cubePairIndex (j + 1)) y.1 r i) ())
    (hhi : ∀ r i u, D'.hi r i (g' u) =
      (saddleGrid (gammaGrid Unit) (exchangeEdge Unit) (gammaEdge Unit) j).hi r
        (vertexMap (k := cubePairIndex (j + 1)) y.1 r i) ()) :
    ((((exchangeCorner hk hc).app d).app l y).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      (h'.isProfileModel (o := colour (k := cubePairIndex (j + 1)) y.1)
        (standardFrame (j + 2) P').continuous linearIndependent_standardFrame).family
        (Generation.saddleLabel (pathFraming hk P') (exchangeCovector P')).continuous.continuousOn
        g' (a := l.unop) := by
  let g := intervalReading.read
    ((SSet.const (X := (Local.part (cubeCorner (j + 1))).toDiagram.obj d) (pathVertex 0)).app l y)
  have hg : ∀ u, g u = 0 := fun u ↦ (congrArg (fun f : C(_, I) ↦ f u)
    (intervalReading.read_map (SimplexCategory.const l.unop ⦋0⦌ 0).op (pathVertex 0))).trans
      (read_pathVertex 0 _)
  change (isSaddleCorner_bend.isProfileModel (B := pathFraming hk I) y.1 y.2 hc).family
      (cornerLabel (exchangeCovector I) (pathFraming hk I) hc bendTime).continuous.continuousOn g
      (a := l.unop) = _
  refine IsProfileModel.family_congr _ _ _ _ _ _ rfl (funext fun r ↦ ?_) (fun u t ↦ ?_)
    fun u t _ ↦ ?_
  · refine IntervalFamily.ext (funext fun i ↦ funext fun t ↦ ?_)
      (funext fun i ↦ funext fun t ↦ ?_)
    · refine (congrArg _ (hg t)).trans (Eq.trans ?_ (hlo r i t).symm)
      exact (saddleGrid_congr (D := gammaGrid I) (D' := gammaGrid Unit) (X := exchangeEdge I)
        (X' := exchangeEdge Unit) (A := gammaEdge I) (A' := gammaEdge Unit)
        (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) r _).1
    · refine (congrArg _ (hg t)).trans (Eq.trans ?_ (hhi r i t).symm)
      exact (saddleGrid_congr (D := gammaGrid I) (D' := gammaGrid Unit) (X := exchangeEdge I)
        (X' := exchangeEdge Unit) (A := gammaEdge I) (A' := gammaEdge Unit)
        (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) r _).2
  · rw [hg]
    refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last =>
      simp [planeProfile, pathFraming, bentProfile, bendTime, exchangeProfile, hτ t,
        Sites.ExchangePlane.sheared, Sites.ExchangePlane.time, Sites.ExchangePlane.bent]
      ring
    | cast r => simp [pathFraming]
  · refine ⟨rfl, ?_⟩
    rw [hg]
    change Generation.saddleLabel (pathFraming hk P') (exchangeCovector P') (u, g' t) =
      Function.update _ _ ((0 : ℝ) • _)
    refine (Function.update_eq_self_iff.2 ?_).symm
    simp [Generation.saddleLabel]

end CobordismGeneral.Values
