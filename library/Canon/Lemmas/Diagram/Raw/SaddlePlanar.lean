/-
A raw code with a crossing at a saddle disc of a plane diagram is planar.
-/
import Canon.Lemmas.Diagram.Raw.SaddleMarking
import Canon.Lemmas.Diagram.Raw.SaddleSmoothing

/-!
# The raw code of a saddle disc is planar

A raw code `Q` placed on a plane diagram `D` off a round disc, with one crossing `c` at the disc
(`Diagram.RawPD.IsSaddleMarking`), is planar when `D` consists, in the disc, of an arc from the
dart `0` of `c` to the dart `3` and an arc from the dart `2` to the dart `1`, and a straight
segment joins these two arcs on their right (`Diagram.RawPD.IsSaddleMarking.isPlanar`).  This is
the form in which `Diagram.faceCount_eq_of_saddleMarking` is used for the code of a saddle.
-/

open Metric Set

namespace Diagram

namespace RawPD

variable {k : ℕ} {Q : RawPD} {c : Q.Crossing} {out : Q.Dart → Bool} {D : PlaneDiagram k}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {comp : Q.Dart → Fin k} {par : Q.Dart → ℝ}

/-- **An arc in the disc, from the place of a dart.**  Let the raw code `Q` be placed on the plane
diagram `D` off a disc, and let a curve of `D` run through the open disc from the place of the
dart `j` of `c` to the place of the dart `j'`.  Then the curve through the place of `j` reaches
the place of `j'`, in its own parameter. -/
theorem IsSaddleMarking.exists_arc (h : Q.IsSaddleMarking c out D x r comp par) {j j' : ZMod 4}
    {i : Fin k} {s l : ℝ} (hl : 0 < l) (h1 : D i s = D (comp (c, j)) (par (c, j)))
    (h2 : D i (s + l) = D (comp (c, j')) (par (c, j')))
    (hopen : ∀ θ ∈ Ioo 0 l, D i (s + θ) ∈ Metric.ball x r) :
    ∃ l' > 0, SameParam (comp (c, j')) (comp (c, j)) (par (c, j')) (par (c, j) + l') ∧
      ∀ θ ∈ Ioo 0 l', D (comp (c, j)) (par (c, j) + θ) ∈ Metric.ball x r := by
  -- a point of the boundary circle is the image of one point of the circles only
  have huniq : ∀ {i' : Fin k} {t : ℝ} (j₀ : ZMod 4), D i' t = D (comp (c, j₀)) (par (c, j₀)) →
      SameParam i' (comp (c, j₀)) t (par (c, j₀)) := by
    intro i' t j₀ heq
    by_contra hne
    exact h.free _ (D.mem_crossings heq hne)
      (by rw [heq]; exact sphere_subset_closedBall (h.mem_sphere j₀))
  obtain ⟨hc1, m1, hm1⟩ := huniq j h1
  obtain ⟨hc2, m2, hm2⟩ := huniq j' h2
  refine ⟨l, hl, ⟨hc2.symm.trans hc1, m1 - m2, by push_cast; linarith⟩, fun θ hθ => ?_⟩
  have e3 : SameParam (comp (c, j)) i (par (c, j) + θ) (s + θ) :=
    ⟨hc1.symm, -m1, by push_cast; linarith⟩
  rw [D.apply_eq_of_sameParam e3]
  exact hopen θ hθ

/-- **The raw code of a saddle disc is planar.**  Let the raw code `Q` be placed on the plane
diagram `D` off a disc, with the crossing `c` on the boundary circle.  If `D` consists, in the
disc, of an arc from the place of the dart `0` of `c` to the place of the dart `3` and an arc
from the place of the dart `2` to the place of the dart `1`, and a straight segment joins these
two arcs on their right, then `Q` is planar. -/
theorem IsSaddleMarking.isPlanar (hm : Q.IsSaddleMarking c out D x r comp par)
    (harcs : D.HasArcsIn x r ![D (comp (c, 0)) (par (c, 0)), D (comp (c, 2)) (par (c, 2))]
      ![D (comp (c, 3)) (par (c, 3)), D (comp (c, 1)) (par (c, 1))])
    (hb : D.HasRightBridgeIn x r (D (comp (c, 0)) (par (c, 0)))
      (D (comp (c, 2)) (par (c, 2)))) :
    Q.IsPlanar := by
  obtain ⟨-, i, s, l, hl, hpq, hopen, -⟩ := harcs
  have arc0 := hm.exists_arc (j := 0) (j' := 3) (hl 0) (hpq 0).1 (hpq 0).2 (hopen 0)
  have arc2 := hm.exists_arc (j := 2) (j' := 1) (hl 1) (hpq 1).1 (hpq 1).2 (hopen 1)
  have key := faceCount_eq_of_saddleMarking Q.edge Q.edge_edge Q.edge_ne c out D x r comp par
    hm.out_edge hm.out_opp hm.out_saddle hm.opp hm.point hm.hand hm.bij hm.free
    (fun j => sphere_subset_closedBall (hm.mem_sphere j))
    (fun d hd => by
      obtain ⟨δ, hδ, hsp, hfar⟩ := hm.run d hd
      exact ⟨δ, hδ, hsp, fun θ hθ => (hfar θ hθ).2⟩) arc0 arc2 hb
  show Q.numFaces = Q.numCrossings + 2 * Q.numPieces
  rw [← faceCount_edge, ← pieceCount_edge]
  exact key

end RawPD

end Diagram
