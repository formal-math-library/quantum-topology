/-
A plane diagram with two arcs in a disc is read off a code with a crossing at the disc.
-/
import Canon.Lemmas.Diagram.SaddleMarking
import Canon.Lemmas.Diagram.Raw.SaddlePlanar
import Canon.Lemmas.Diagram.Raw.SaddleStations

/-!
# The code of a plane diagram with a saddle disc

Let the plane diagram `D` consist, in a closed round disc, of two arcs without crossings that
face each other: a straight segment joins them on the right of both.  The crossings of `D`,
together with one more crossing `c` whose four darts are the four end points of the two arcs, are
the crossings of a code `Q` whose arcs are the pieces of the curves of `D` outside the disc
(`Diagram.PlaneDiagram.exists_isSaddleMarking`).  Inside the disc, `D` consists of the two arcs
of a smoothing of `c` (`Diagram.PD.IsSaddleMarking.hasSaddleArcs`).

The arcs of the code are read off the curves as a raw code
(`Diagram.PlaneDiagram.exists_rawSaddleMarking`); the raw code is planar because the two arcs in
the disc face each other (`Diagram.RawPD.IsSaddleMarking.isPlanar`).
-/

open Metric Set

namespace Diagram

variable {k : ℕ}

/-- A planar raw code placed at a saddle disc of a plane diagram is placed there as a code. -/
theorem RawPD.IsSaddleMarking.toPD {Q : RawPD} {c : Q.Crossing} {out : Q.Dart → Bool}
    {D : PlaneDiagram k} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {comp : Q.Dart → Fin k}
    {par : Q.Dart → ℝ} (hm : Q.IsSaddleMarking c out D x r comp par) (hQ : Q.IsPlanar) :
    (Q.toPD hQ).IsSaddleMarking c out D x r comp par :=
  ⟨hm.out_edge, hm.out_opp, hm.out_saddle, hm.opp, hm.point, hm.isOver, hm.hand, hm.bij, hm.free,
    hm.mem_sphere, hm.inj, hm.run, hm.loops⟩

/-- **The code of a diagram with a saddle disc.**  Let `a 0`, `a 1`, `a 2`, `a 3` be four
different points of the circle of radius `r` about `x`, and let the plane diagram `D` consist, in
the closed disc, of an arc from `a 0` to `a 3` and an arc from `a 2` to `a 1`, without crossings,
joined by a straight segment on the right of both.  Then there are a code `Q` with a crossing `c`
whose strand through the darts `1`, `3` passes under, and a placement of the darts of `Q` on `D`
off the disc, with the dart `j` at `c` placed at the point `a j`. -/
theorem PlaneDiagram.exists_isSaddleMarking (D : PlaneDiagram k)
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {a : ZMod 4 → EuclideanSpace ℝ (Fin 2)}
    (ha : ∀ j, a j ∈ sphere x r) (hinj : Function.Injective a)
    (h : D.HasArcsIn x r ![a 0, a 2] ![a 3, a 1]) (hb : D.HasRightBridgeIn x r (a 0) (a 2)) :
    ∃ (Q : PD) (c : Q.Crossing) (out : Q.Dart → Bool) (comp : Q.Dart → Fin k)
      (par : Q.Dart → ℝ), Q.oddOver c = false ∧ Q.IsSaddleMarking c out D x r comp par ∧
        ∀ j, D (comp (c, j)) (par (c, j)) = a j := by
  obtain ⟨Q, c, out, comp, par, hodd, hm, hpos⟩ := D.exists_rawSaddleMarking ha hinj h
  have hQ : Q.IsPlanar := by
    refine hm.isPlanar ?_ ?_
    · rw [hpos, hpos, hpos, hpos]
      exact h
    · rw [hpos, hpos]
      exact hb
  exact ⟨Q.toPD hQ, c, out, comp, par, hodd, hm.toPD hQ, hpos⟩

namespace PD

variable {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool} {D : PlaneDiagram k}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {comp : Q.Dart → Fin k} {par : Q.Dart → ℝ}

/-- **The arcs in the disc are the arcs of a smoothing.**  Let the code `Q` be placed on the
plane diagram `D` off a disc, and let `D` consist, in the closed disc, of two arcs without
crossings: one from the place of the dart `0` at `c` to the place of the dart that the smoothing
`b` of `c` joins to it, and one from the place of the dart `2` to the place of its partner.  Then
`D` consists, in the disc, of the two arcs of the smoothing `b`. -/
theorem IsSaddleMarking.hasSaddleArcs (h : Q.IsSaddleMarking c out D x r comp par) {b : Bool}
    (harcs : D.HasArcsIn x r
      ![D (comp (c, 0)) (par (c, 0)), D (comp (c, 2)) (par (c, 2))]
      ![D (comp (Q.smooth (fun _ => b) (c, 0))) (par (Q.smooth (fun _ => b) (c, 0))),
        D (comp (Q.smooth (fun _ => b) (c, 2))) (par (Q.smooth (fun _ => b) (c, 2)))]) :
    Q.HasSaddleArcs c b D x r comp par := by
  obtain ⟨-, i, s, l, hl, hpq, hopen, hcover⟩ := harcs
  -- a point of the closed disc is the image of one point of the circles only
  have huniq : ∀ {i j : Fin k} {s t : ℝ}, D i s = D j t → D j t ∈ closedBall x r →
      SameParam i j s t := by
    intro i j s t heq hmem
    by_contra hne
    exact h.free _ (D.mem_crossings heq hne) (by rw [heq]; exact hmem)
  have hmem : ∀ j, D (comp (Q.smooth (fun _ => b) (c, j))) (par (Q.smooth (fun _ => b) (c, j))) ∈
      closedBall x r := by
    intro j
    have hsm : ∃ j', Q.smooth (fun _ => b) (c, j) = (c, j') := by
      unfold PD.smooth
      split_ifs <;> exact ⟨_, rfl⟩
    obtain ⟨j', hj'⟩ := hsm
    rw [hj']
    exact sphere_subset_closedBall (h.mem_sphere j')
  have key : ∀ (κ : Fin 2) (j : ZMod 4), D (i κ) (s κ) = D (comp (c, j)) (par (c, j)) →
      D (i κ) (s κ + l κ) =
        D (comp (Q.smooth (fun _ => b) (c, j))) (par (Q.smooth (fun _ => b) (c, j))) →
      ∃ l' > 0, SameParam (comp (Q.smooth (fun _ => b) (c, j))) (comp (c, j))
          (par (Q.smooth (fun _ => b) (c, j))) (par (c, j) + l') ∧
        ∀ θ ∈ Ioo 0 l', D (comp (c, j)) (par (c, j) + θ) ∈ Metric.ball x r := by
    intro κ j h1 h2
    obtain ⟨hc1, m1, hm1⟩ := huniq h1 (sphere_subset_closedBall (h.mem_sphere j))
    obtain ⟨hc2, m2, hm2⟩ := huniq h2 (hmem j)
    refine ⟨l κ, hl κ, ⟨hc2.symm.trans hc1, m1 - m2, by push_cast; linarith⟩, fun θ hθ => ?_⟩
    have e3 : SameParam (comp (c, j)) (i κ) (par (c, j) + θ) (s κ + θ) :=
      ⟨hc1.symm, -m1, by push_cast; linarith⟩
    rw [D.apply_eq_of_sameParam e3]
    exact hopen κ θ hθ
  refine ⟨?_, fun i' t hit => ?_⟩
  · rintro j (rfl | rfl)
    · exact key 0 0 (hpq 0).1 (hpq 0).2
    · exact key 1 2 (hpq 1).1 (hpq 1).2
  · obtain ⟨κ, θ, -, hsp⟩ := hcover i' t hit
    fin_cases κ
    · exact Or.inl (hsp.1.trans
        (huniq (hpq 0).1 (sphere_subset_closedBall (h.mem_sphere 0))).1)
    · exact Or.inr (hsp.1.trans
        (huniq (hpq 1).1 (sphere_subset_closedBall (h.mem_sphere 2))).1)

end PD

end Diagram
