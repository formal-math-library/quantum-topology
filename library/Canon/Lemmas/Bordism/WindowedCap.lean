import Canon.Lemmas.Bordism.AnnulusBoundaryChart
import Canon.Lemmas.Bordism.ClosedCylinder

/-!
# The annulus from a closed string to a window

* `WindowAnnulus.windowedCap`: the annulus with one boundary circle the closed string of the
  source and the other a window, as a representative of a morphism to the empty object.
-/

open Set Topology Manifold ChartedSpace
open scoped ContDiff

noncomputable section

namespace WindowAnnulus

/-- The object without entries. -/
def noStrings (S : Type) : OpenClosedObject S :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩

/-- A boundary chart of a set is one of an equal set, along tangents that agree on it. -/
theorem isBoundaryChart_congr {S : Type} {C : OpenClosedCobordism.{0} S} {B B' : Set (EuclideanSpace ℝ (Fin 2))}
    {τ τ' : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {Φ : B → C.carrier} {A : Set C.carrier} (hB : B' = B)
    (hτ : ∀ q ∈ B', τ' q = τ q) (h : C.IsBoundaryChart B τ Φ A) :
    C.IsBoundaryChart B' τ' (fun p => Φ ⟨p.1, hB ▸ p.2⟩) A := by
  subst hB
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, h3, h4, fun p => by rw [hτ p.1 p.2]; exact h5 p⟩

/-- An object without entries adds nothing to the black boundary. -/
theorem blackBoundary_circleObject_empty (S : Type) :
    (circleObject S).blackBoundary (noStrings S) =
      stdOneManifold 0 ![0] := by
  refine Subset.antisymm ?_ subset_union_left
  rintro q (hq | hq)
  · exact hq
  · obtain ⟨-, ⟨j, rfl⟩, -⟩ := hq
    exact j.elim0

/-- The annulus whose circle `{u = 1}` is the closed string of the source and whose circle
`{u = 0}` is a window. -/
def windowedCap {S : Type} (a : S) :
    OpenClosedObject.HomRep.{0} (circleObject S) (noStrings S) where
  cob := lowerCylinder a
  chart p := circleChart 1 ⟨p.1, blackBoundary_circleObject_empty S ▸ p.2⟩
  isBoundaryChart := by
    have h := isBoundaryChart_circleChart (S := S) (endFaces 1 0) (fun _ => a) (e := 1)
      endFaces_one_zero_face_zero (fun q => (-1 : ℝ) • stdTangent 0 ![0] q) (ε := -1)
      (fun _ => rfl) (by simp [ColouredUnitSquare.chartSign])
    rw [range_circleChart, ← endFaces_one_zero_face_zero] at h
    refine isBoundaryChart_congr (blackBoundary_circleObject_empty S) (fun q hq => ?_) h
    have hq' : q ∈ stdOneManifold 0 ![0] := blackBoundary_circleObject_empty S ▸ hq
    unfold OpenClosedObject.blackTangent
    rw [if_pos (show q ∈ stdOneManifold 0 (circleObject S).seq from hq'), neg_one_smul]
    rfl
  equips_source := fun (j : Fin 1) (hj : (![0] : Fin 1 → Fin 2) j = 1) => absurd hj (by simp)
  equips_target j := j.elim0

end WindowAnnulus
