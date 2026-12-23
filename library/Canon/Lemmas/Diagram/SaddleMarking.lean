/-
Codes with one crossing placed at a saddle of a plane diagram.
-/
import Canon.Lemmas.Diagram.PlaneMovie
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.ResolveOriented
import Canon.Lemmas.Diagram.ResolveCircles
import Canon.Lemmas.Diagram.MarkingWindow

/-!
# Codes with a crossing at a saddle

A saddle changes a plane diagram inside a round disc, where the diagram consists of two arcs
without crossings; outside the disc nothing changes.  Both diagrams are read off one code `Q`
with one crossing `c` more than the diagrams have: the four darts at `c` sit at the four points
where the curves meet the boundary circle, the arcs of `Q` are the pieces of the curves outside
the disc, and the two smoothings of `c` are the two ways of joining the four points inside the
disc.

## Main definitions

* `Diagram.PD.IsSaddleMarking Q c out D x r comp par`: the darts of the code `Q` are placed on the
  part of the plane diagram `D` off the open disc of radius `r` about `x`, the darts at the
  crossing `c` on the boundary circle.
* `Diagram.PD.HasSaddleArcs Q c b D x r comp par`: inside the disc, `D` consists of the two arcs
  of the smoothing `b` of `c`.

## Main results

* `Diagram.PD.IsSaddleMarking.isMarking_resolve`: the smoothing `Q.resolve c b` is then a code of
  `D`.
-/

open Metric Set

namespace Diagram

namespace PD

variable {k : ℕ}

/-- The darts of the code `Q` are placed on the part of the plane diagram `D` off the open disc
of radius `r` about `x`; the function `out` tells at which darts the curves leave.

The darts at the crossings other than `c` are placed at the crossings of `D`, as in
`Diagram.PD.IsMarking`, and no crossing of `D` lies in the closed disc.  The four darts at `c`
are placed at four different points of the boundary circle; the curves leave the disc at the
darts `1` and `3` and enter it at the darts `0` and `2`.  From every dart `d` at which a curve
leaves a crossing or the disc, the curve runs to the place of the dart `Q.edge d` and meets
neither the closed disc nor a crossing on the way.  The loops of `Q` are as many as the curves
of `D` that meet neither a crossing nor the closed disc. -/
structure IsSaddleMarking (Q : PD) (c : Q.Crossing) (out : Q.Dart → Bool) (D : PlaneDiagram k)
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (comp : Q.Dart → Fin k) (par : Q.Dart → ℝ) : Prop where
  /-- An arc leaves exactly one of its two ends. -/
  out_edge : ∀ d, out (Q.edge d) = !out d
  /-- A strand leaves a crossing other than `c` opposite to where it arrives. -/
  out_opp : ∀ d, d.1 ≠ c → out (Q.opp d) = !out d
  /-- The curves leave the disc at the darts `1` and `3` of `c`. -/
  out_saddle : ∀ j, out (c, j) = decide (j = 1 ∨ j = 3)
  /-- The two darts of a strand through a crossing other than `c` sit at one parameter point. -/
  opp : ∀ d, d.1 ≠ c → comp (Q.opp d) = comp d ∧ par (Q.opp d) = par d
  /-- The darts `0` and `1` at a crossing other than `c` sit at the two parameter points of a
  crossing of `D`. -/
  point : ∀ c', c' ≠ c → D (comp (c', 0)) (par (c', 0)) = D (comp (c', 1)) (par (c', 1)) ∧
    ¬ SameParam (comp (c', 0)) (comp (c', 1)) (par (c', 0)) (par (c', 1))
  /-- The overcrossing strands are the chosen branches. -/
  isOver : ∀ c', c' ≠ c → (Q.oddOver c' = true ↔ D.IsOver (comp (c', 1)) (par (c', 1)))
  /-- The darts at a crossing other than `c` leave it in counterclockwise order. -/
  hand : ∀ c', c' ≠ c → (out (c', 0) = out (c', 1) ↔
    0 < planeDet (deriv (D (comp (c', 0))) (par (c', 0))) (deriv (D (comp (c', 1))) (par (c', 1))))
  /-- The crossings of `Q` other than `c` correspond to the crossings of `D`. -/
  bij : BijOn (fun c' => D (comp (c', 0)) (par (c', 0))) {c' | c' ≠ c} D.crossings
  /-- No crossing of `D` lies in the closed disc. -/
  free : ∀ z ∈ D.crossings, z ∉ closedBall x r
  /-- The darts at `c` sit on the boundary circle. -/
  mem_sphere : ∀ j, D (comp (c, j)) (par (c, j)) ∈ sphere x r
  /-- The darts at `c` sit at four different points. -/
  inj : Function.Injective fun j => D (comp (c, j)) (par (c, j))
  /-- From a dart at which it leaves, a curve runs to the place of the other end of the arc, off
  the closed disc and off the crossings. -/
  run : ∀ d, out d = true → ∃ δ > 0,
    SameParam (comp (Q.edge d)) (comp d) (par (Q.edge d)) (par d + δ) ∧
      ∀ θ ∈ Ioo 0 δ, D (comp d) (par d + θ) ∉ closedBall x r ∧
        D (comp d) (par d + θ) ∉ D.crossings
  /-- The loops of `Q` are the curves of `D` off the crossings and off the closed disc. -/
  loops : Q.loops =
    Nat.card {i : Fin k // (∀ t, D i t ∉ D.crossings) ∧ ∀ t, D i t ∉ closedBall x r}

/-- Inside the closed disc of radius `r` about `x` the plane diagram `D` consists of the two arcs
of the smoothing `b` of the crossing `c` of `Q`: from the place of each of the darts `0` and `2`
at `c` a curve of `D` runs through the open disc to the place of the dart that the smoothing
joins to it, and every curve that meets the closed disc is one of these two. -/
structure HasSaddleArcs (Q : PD) (c : Q.Crossing) (b : Bool) (D : PlaneDiagram k)
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (comp : Q.Dart → Fin k) (par : Q.Dart → ℝ) : Prop where
  /-- The two arcs in the disc. -/
  arc : ∀ j : ZMod 4, j = 0 ∨ j = 2 → ∃ l > 0,
    SameParam (comp (Q.smooth (fun _ => b) (c, j))) (comp (c, j))
        (par (Q.smooth (fun _ => b) (c, j))) (par (c, j) + l) ∧
      ∀ θ ∈ Ioo 0 l, D (comp (c, j)) (par (c, j) + θ) ∈ Metric.ball x r
  /-- Every curve that meets the closed disc contains one of the two arcs. -/
  cover : ∀ i t, D i t ∈ closedBall x r → i = comp (c, 0) ∨ i = comp (c, 2)

end PD

namespace PlaneDiagram

variable {k : ℕ} {D : PlaneDiagram k}

/-- The curve `i` of `D` runs from its parameter `s` to the parameter point `(j, t)` and meets no
crossing strictly in between. -/
def RunsTo (D : PlaneDiagram k) (i : Fin k) (s : ℝ) (j : Fin k) (t : ℝ) : Prop :=
  ∃ δ > 0, SameParam j i t (s + δ) ∧ ∀ θ ∈ Ioo 0 δ, D i (s + θ) ∉ D.crossings

/-- A run stays on one curve. -/
theorem RunsTo.comp_eq {i j : Fin k} {s t : ℝ} (h : D.RunsTo i s j t) : j = i := by
  obtain ⟨δ, -, hs, -⟩ := h
  exact hs.1

/-- Two runs, the first ending where the second starts, at a point that is not a crossing, make
one run. -/
theorem RunsTo.trans {i j l : Fin k} {s t u : ℝ} (h : D.RunsTo i s j t)
    (hj : D j t ∉ D.crossings) (h' : D.RunsTo j t l u) : D.RunsTo i s l u := by
  obtain ⟨δ, hδ, hs, hfree⟩ := h
  obtain ⟨δ', hδ', hs', hfree'⟩ := h'
  refine ⟨δ + δ', by linarith, ?_, fun θ hθ => ?_⟩
  · have h1 := hs.add_right δ'
    rw [← add_assoc]
    exact hs'.trans h1
  · rcases lt_trichotomy θ δ with hlt | rfl | hgt
    · exact hfree θ ⟨hθ.1, hlt⟩
    · rw [← D.apply_eq_of_sameParam hs]
      exact hj
    · have h1 := hs.add_right (θ - δ)
      have h2 : s + δ + (θ - δ) = s + θ := by ring
      rw [h2] at h1
      rw [← D.apply_eq_of_sameParam h1]
      exact hfree' (θ - δ) ⟨by linarith, by linarith [hθ.2]⟩

/-- A curve that runs from a point that is not a crossing back to this point, without meeting a
crossing, passes through no crossing at all. -/
theorem RunsTo.forall_notMem_crossings {i : Fin k} {s : ℝ} (h : D.RunsTo i s i s)
    (hs : D i s ∉ D.crossings) (t : ℝ) : D i t ∉ D.crossings := by
  obtain ⟨δ, hδ, ⟨-, m, hm⟩, hfree⟩ := h
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the run has gone at least once around the circle
  have hδ2 : 2 * Real.pi ≤ δ := by
    have h1 : δ = (-m : ℤ) * (2 * Real.pi) := by
      push_cast
      linarith
    have h2 : (0 : ℝ) < ((-m : ℤ) : ℝ) := by
      by_contra hneg
      have : ((-m : ℤ) : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hp.le
      linarith
    have h3 : (1 : ℤ) ≤ -m := by exact_mod_cast h2
    have h4 : (1 : ℝ) ≤ ((-m : ℤ) : ℝ) := by exact_mod_cast h3
    rw [h1]
    nlinarith
  have hmem := toIcoMod_mem_Ico hp s t
  have hsame : SameParam i i t (s + (toIcoMod hp s t - s)) := by
    refine ⟨rfl, toIcoDiv hp s t, ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul hp s t
    rw [zsmul_eq_mul] at this
    linarith
  rw [D.apply_eq_of_sameParam hsame]
  rcases hmem.1.eq_or_lt with heq | hlt
  · rw [← heq, sub_self, add_zero]
    exact hs
  · exact hfree _ ⟨by linarith, by linarith [hmem.2]⟩

end PlaneDiagram

namespace PD

variable {k : ℕ} {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool} {D : PlaneDiagram k}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {comp : Q.Dart → Fin k} {par : Q.Dart → ℝ}

/-- The places of the darts at the saddle crossing are not crossings of the diagram. -/
theorem IsSaddleMarking.notMem_crossings (h : Q.IsSaddleMarking c out D x r comp par) {d : Q.Dart}
    (hd : d.1 = c) : D (comp d) (par d) ∉ D.crossings := by
  obtain ⟨c', j⟩ := d
  obtain rfl : c' = c := hd
  exact fun hmem => h.free _ hmem (sphere_subset_closedBall (h.mem_sphere j))

/-- The places of the darts at the other crossings are crossings of the diagram. -/
theorem IsSaddleMarking.mem_crossings (h : Q.IsSaddleMarking c out D x r comp par) {d : Q.Dart}
    (hd : d.1 ≠ c) : D (comp d) (par d) ∈ D.crossings := by
  obtain ⟨c', i⟩ := d
  have hc' : c' ≠ c := hd
  have h0 : D (comp (c', 0)) (par (c', 0)) ∈ D.crossings := h.bij.mapsTo hc'
  have o0 := h.opp (c', 0) hc'
  have o1 := h.opp (c', 1) hc'
  have e2 : Q.opp (c', 0) = (c', 2) := rfl
  have e3 : Q.opp (c', 1) = (c', 3) := rfl
  rw [e2] at o0
  rw [e3] at o1
  fin_cases i
  · exact h0
  · show D (comp (c', 1)) (par (c', 1)) ∈ D.crossings
    rw [← (h.point c' hc').1]
    exact h0
  · show D (comp (c', 2)) (par (c', 2)) ∈ D.crossings
    rw [o0.1, o0.2]
    exact h0
  · show D (comp (c', 3)) (par (c', 3)) ∈ D.crossings
    rw [o1.1, o1.2, ← (h.point c' hc').1]
    exact h0

/-- From a dart at which it leaves, a curve runs to the place of the other end of the arc. -/
theorem IsSaddleMarking.runsTo_edge (h : Q.IsSaddleMarking c out D x r comp par) {d : Q.Dart}
    (hd : out d = true) : D.RunsTo (comp d) (par d) (comp (Q.edge d)) (par (Q.edge d)) := by
  obtain ⟨δ, hδ, hs, hfree⟩ := h.run d hd
  exact ⟨δ, hδ, hs, fun θ hθ => (hfree θ hθ).2⟩

/-- In the disc, a curve runs from the place of the dart `0` or `2` at the saddle crossing to the
place of the dart that the smoothing joins to it. -/
theorem IsSaddleMarking.runsTo_smooth (h : Q.IsSaddleMarking c out D x r comp par) {b : Bool}
    (ha : Q.HasSaddleArcs c b D x r comp par) {j : ZMod 4} (hj : j = 0 ∨ j = 2) :
    D.RunsTo (comp (c, j)) (par (c, j)) (comp (Q.smooth (fun _ => b) (c, j)))
      (par (Q.smooth (fun _ => b) (c, j))) := by
  obtain ⟨l, hl, hs, hin⟩ := ha.arc j hj
  exact ⟨l, hl, hs, fun θ hθ hmem => h.free _ hmem (ball_subset_closedBall (hin θ hθ))⟩

/-- The smoothings of the saddle crossing join a dart at which a curve enters the disc to a dart
at which a curve leaves it. -/
theorem IsSaddleMarking.out_smooth (h : Q.IsSaddleMarking c out D x r comp par) (b : Bool)
    {d : Q.Dart} (hd : d.1 = c) : out (Q.smooth (fun _ => b) d) = !out d := by
  obtain ⟨c', j⟩ := d
  obtain rfl : c' = c := hd
  have key : ∀ j : ZMod 4, decide (j + 1 = 1 ∨ j + 1 = 3) = !decide (j = 1 ∨ j = 3) := by decide
  have key' : ∀ j : ZMod 4, decide (j - 1 = 1 ∨ j - 1 = 3) = !decide (j = 1 ∨ j = 3) := by decide
  unfold smooth
  split_ifs
  · rw [h.out_saddle, h.out_saddle, key]
  · rw [h.out_saddle, h.out_saddle, key']

/-- A dart at the saddle crossing at which a curve enters the disc is the dart `0` or `2`. -/
theorem IsSaddleMarking.eq_zero_or_two (h : Q.IsSaddleMarking c out D x r comp par) {d : Q.Dart}
    (hd : d.1 = c) (ho : out d = false) : d = (c, 0) ∨ d = (c, 2) := by
  obtain ⟨c', j⟩ := d
  obtain rfl : c' = c := hd
  rw [h.out_saddle] at ho
  have key : ∀ j : ZMod 4, decide (j = 1 ∨ j = 3) = false → j = 0 ∨ j = 2 := by decide
  rcases key j ho with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The arcs of a smoothing of the saddle crossing lead from a dart at which a curve leaves to a
dart at which a curve arrives. -/
theorem IsSaddleMarking.out_resolveEdge (h : Q.IsSaddleMarking c out D x r comp par) (b : Bool)
    {d : Q.Dart} (hd : d.1 ≠ c) : out (Q.resolveEdge c b d) = !out d := by
  have hsm : ∀ y : Q.Dart, y.1 = c → out (Q.smooth (fun _ => b) y) = !out y :=
    fun y hy => h.out_smooth b hy
  by_cases h1 : (Q.edge d).1 = c
  · by_cases h2 : (Q.edge (Q.smooth (fun _ => b) (Q.edge d))).1 = c
    · rw [Q.resolveEdge_of_edge_of_edge c b d hd h1 h2, h.out_edge, hsm _ h2, h.out_edge,
        hsm _ h1, h.out_edge]
      simp
    · rw [Q.resolveEdge_of_edge c b d hd h1 h2, h.out_edge, hsm _ h1, h.out_edge]
      simp
  · rw [Q.resolveEdge_of_ne c b d hd h1, h.out_edge]

/-- **The directions of a smoothing of the saddle crossing.**  The directions `out` of a code
placed at a saddle are directions of both smoothings of the crossing `c`. -/
theorem IsSaddleMarking.exists_orientation (h : Q.IsSaddleMarking c out D x r comp par)
    (b : Bool) : ∃ o : (Q.resolve c b).Orientation, ∀ u, o.out u = out (Q.resolveDart c b u) :=
  ⟨{ out := fun u => out (Q.resolveDart c b u)
     out_edge := fun u => by
       rw [Q.resolveDart_edge c b u]
       exact h.out_resolveEdge b (Q.resolveDart_fst_ne c b u)
     out_opp := fun u => h.out_opp (Q.resolveDart c b u) (Q.resolveDart_fst_ne c b u)
     loopDir := fun _ => false }, fun _ => rfl⟩

end PD

end Diagram
