/-
The circles closed up by a smoothing of the saddle crossing.
-/
import Canon.Lemmas.Diagram.SaddleMarking

/-!
# The curves through a saddle disc

Let a code `Q` be placed on a plane diagram `D` off a disc, the crossing `c` on the boundary
circle, and let `D` consist, in the disc, of the two arcs of the smoothing `b` of `c`.  The curves
of `D` through the disc that meet no crossing are the circles closed up by the smoothing
(`Diagram.PD.IsSaddleMarking.resolveLoops_eq_natCard`), and the other curves through the disc
carry a dart joined to `c` (`Diagram.PD.IsSaddleMarking.exists_dart_of_mem_closedBall`).

Both statements follow a curve out of the disc: the arc of `Q` that leaves the disc at the end of
an arc of the smoothing either leads to a crossing of `D`, or returns to the disc at the start of
one of the two arcs of the smoothing (`Diagram.PD.IsSaddleMarking.edge_smooth_cases`).
-/

open Metric Set

namespace Diagram

/-- A run around a circle back to its starting point passes every point of the circle: if the
parameters `s` and `s + L` with `L > 0` are the same point, every parameter point is `s + θ` with
`0 ≤ θ < L`. -/
theorem SameParam.exists_add {n : ℕ} {i : Fin n} {s L : ℝ} (h : SameParam i i s (s + L))
    (hL : 0 < L) (t : ℝ) : ∃ θ, 0 ≤ θ ∧ θ < L ∧ SameParam i i t (s + θ) := by
  obtain ⟨-, m, hm⟩ := h
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- the run has gone at least once around the circle
  have hL2 : 2 * Real.pi ≤ L := by
    have h1 : L = (-m : ℤ) * (2 * Real.pi) := by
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
  refine ⟨toIcoMod hp s t - s, by linarith [hmem.1], by linarith [hmem.2], rfl,
    toIcoDiv hp s t, ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul hp s t
  rw [zsmul_eq_mul] at this
  linarith

namespace PD

variable {k : ℕ} {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool} {D : PlaneDiagram k}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {comp : Q.Dart → Fin k} {par : Q.Dart → ℝ}

/-- The two ends of an arc of the code lie on one curve. -/
theorem IsSaddleMarking.comp_edge (h : Q.IsSaddleMarking c out D x r comp par) (d : Q.Dart) :
    comp (Q.edge d) = comp d := by
  cases hd : out d
  · have hd' : out (Q.edge d) = true := by rw [h.out_edge, hd]; rfl
    have := (h.runsTo_edge hd').comp_eq
    rw [Q.edge_edge] at this
    exact this.symm
  · exact (h.runsTo_edge hd).comp_eq

/-- The two ends of an arc of the smoothing in the disc lie on one curve. -/
theorem IsSaddleMarking.comp_smooth (h : Q.IsSaddleMarking c out D x r comp par) {b : Bool}
    (ha : Q.HasSaddleArcs c b D x r comp par) {j : ZMod 4} (hj : j = 0 ∨ j = 2) :
    comp (Q.smooth (fun _ => b) (c, j)) = comp (c, j) :=
  (h.runsTo_smooth ha hj).comp_eq

/-- The curves enter the disc at the darts `0` and `2` of the saddle crossing. -/
theorem IsSaddleMarking.out_eq_false (h : Q.IsSaddleMarking c out D x r comp par) {j : ZMod 4}
    (hj : j = 0 ∨ j = 2) : out (c, j) = false := by
  rw [h.out_saddle]
  rcases hj with rfl | rfl <;> decide

/-- The curves leave the disc at the ends of the two arcs of a smoothing. -/
theorem IsSaddleMarking.out_smooth_eq_true (h : Q.IsSaddleMarking c out D x r comp par) (b : Bool)
    {j : ZMod 4} (hj : j = 0 ∨ j = 2) : out (Q.smooth (fun _ => b) (c, j)) = true := by
  rw [h.out_smooth b rfl, h.out_eq_false hj]
  rfl

/-- **Following a curve out of the saddle disc.**  Let `j` and `j'` be the darts `0` and `2` at
the saddle crossing, in some order.  The arc of `Q` that leaves the disc at the end of the arc of
the smoothing at `j` returns to `j`; or it leads to `j'`, and the arc of `Q` that leaves the disc
at the end of the arc of the smoothing at `j'` returns to `j`; or one of these two arcs of `Q`
ends at a dart away from `c`, which then lies on the curve through `j`. -/
theorem IsSaddleMarking.edge_smooth_cases (h : Q.IsSaddleMarking c out D x r comp par) {b : Bool}
    (ha : Q.HasSaddleArcs c b D x r comp par) {j j' : ZMod 4} (hj : j = 0 ∨ j = 2)
    (hj' : j' = 0 ∨ j' = 2) (hne : j ≠ j') :
    Q.edge (Q.smooth (fun _ => b) (c, j)) = (c, j) ∨
      (Q.edge (Q.smooth (fun _ => b) (c, j)) = (c, j') ∧
        Q.edge (Q.smooth (fun _ => b) (c, j')) = (c, j)) ∨
      ∃ u : Q.Dart, u.1 ≠ c ∧ (Q.edge u).1 = c ∧ comp u = comp (c, j) := by
  -- a dart at `c` where a curve enters the disc is `j` or `j'`
  have hcases : ∀ d : Q.Dart, d.1 = c → out d = false → d = (c, j) ∨ d = (c, j') := by
    intro d hd ho
    rcases h.eq_zero_or_two hd ho with rfl | rfl <;> rcases hj with rfl | rfl <;>
      rcases hj' with rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne
  have hout : ∀ i : ZMod 4, i = 0 ∨ i = 2 →
      out (Q.edge (Q.smooth (fun _ => b) (c, i))) = false := fun i hi => by
    rw [h.out_edge, h.out_smooth_eq_true b hi]
    rfl
  have hcomp : ∀ i : ZMod 4, i = 0 ∨ i = 2 →
      comp (Q.edge (Q.smooth (fun _ => b) (c, i))) = comp (c, i) := fun i hi =>
    (h.comp_edge _).trans (h.comp_smooth ha hi)
  have hfst : ∀ i : ZMod 4,
      (Q.edge (Q.edge (Q.smooth (fun _ => b) (c, i)))).1 = c := fun i => by
    rw [Q.edge_edge]
    exact Q.smooth_fst _ _
  by_cases h1 : (Q.edge (Q.smooth (fun _ => b) (c, j))).1 = c
  · rcases hcases _ h1 (hout j hj) with e1 | e1
    · exact Or.inl e1
    · by_cases h2 : (Q.edge (Q.smooth (fun _ => b) (c, j'))).1 = c
      · rcases hcases _ h2 (hout j' hj') with e2 | e2
        · exact Or.inr (Or.inl ⟨e1, e2⟩)
        · -- the two arcs of `Q` would end at the same dart
          have h3 := congrArg Q.edge (e1.trans e2.symm)
          rw [Q.edge_edge, Q.edge_edge] at h3
          exact absurd (congrArg Prod.snd ((Q.smooth_involutive _).injective h3)) hne
      · refine Or.inr (Or.inr ⟨_, h2, hfst j', ?_⟩)
        rw [hcomp j' hj', ← e1]
        exact hcomp j hj
  · exact Or.inr (Or.inr ⟨_, h1, hfst j, hcomp j hj⟩)

/-- **The curves through the disc without crossings.**  Let `j` and `j'` be the darts `0` and `2`
at the saddle crossing, in some order.  The curve through the arc of the smoothing at `j` meets no
crossing exactly when an arc of `Q` closes up this arc of the smoothing, or two arcs of `Q` close
up the two arcs of the smoothing into one circle. -/
theorem IsSaddleMarking.forall_notMem_crossings_iff (h : Q.IsSaddleMarking c out D x r comp par)
    {b : Bool} (ha : Q.HasSaddleArcs c b D x r comp par) {j j' : ZMod 4} (hj : j = 0 ∨ j = 2)
    (hj' : j' = 0 ∨ j' = 2) (hne : j ≠ j') :
    (∀ t, D (comp (c, j)) t ∉ D.crossings) ↔
      Q.edge (Q.smooth (fun _ => b) (c, j)) = (c, j) ∨
        (Q.edge (Q.smooth (fun _ => b) (c, j)) = (c, j') ∧
          Q.edge (Q.smooth (fun _ => b) (c, j')) = (c, j)) := by
  have h1 := h.runsTo_smooth ha hj
  have h2 := h.runsTo_edge (h.out_smooth_eq_true b hj)
  have hs : D (comp (Q.smooth (fun _ => b) (c, j))) (par (Q.smooth (fun _ => b) (c, j))) ∉
      D.crossings := h.notMem_crossings (Q.smooth_fst _ _)
  constructor
  · intro hfree
    rcases h.edge_smooth_cases ha hj hj' hne with e | e | ⟨u, hu, -, hcu⟩
    · exact Or.inl e
    · exact Or.inr e
    · have hu' := hfree (par u)
      rw [← hcu] at hu'
      exact absurd (h.mem_crossings hu) hu'
  · rintro (e | ⟨e, e'⟩)
    · -- the curve runs along the arc of the smoothing and back along the arc of `Q`
      rw [e] at h2
      exact (h1.trans hs h2).forall_notMem_crossings (h.notMem_crossings rfl)
    · -- the curve runs along both arcs of the smoothing and the two arcs of `Q`
      have h3 := h.runsTo_smooth ha hj'
      have h4 := h.runsTo_edge (h.out_smooth_eq_true b hj')
      rw [e] at h2
      rw [e'] at h4
      exact (((h1.trans hs h2).trans (h.notMem_crossings rfl) h3).trans
        (h.notMem_crossings (Q.smooth_fst _ _)) h4).forall_notMem_crossings
        (h.notMem_crossings rfl)

/-- If an arc of `Q` closes up the arc of the smoothing at the dart `j` of the saddle crossing,
the circle so formed meets the boundary circle of the disc only at the two ends of the arc. -/
theorem IsSaddleMarking.eq_of_mem_sphere_of_edge (h : Q.IsSaddleMarking c out D x r comp par)
    {b : Bool} (ha : Q.HasSaddleArcs c b D x r comp par) {j : ZMod 4} (hj : j = 0 ∨ j = 2)
    (he : Q.edge (Q.smooth (fun _ => b) (c, j)) = (c, j)) {t : ℝ}
    (ht : D (comp (c, j)) t ∈ sphere x r) :
    D (comp (c, j)) t = D (comp (c, j)) (par (c, j)) ∨
      D (comp (c, j)) t =
        D (comp (Q.smooth (fun _ => b) (c, j))) (par (Q.smooth (fun _ => b) (c, j))) := by
  obtain ⟨l, hl, hs, hin⟩ := ha.arc j hj
  obtain ⟨δ, hδ, hs', hfree⟩ := h.run _ (h.out_smooth_eq_true b hj)
  rw [he] at hs'
  -- the curve is closed up after the arc in the disc and the run outside
  have hclosed : SameParam (comp (c, j)) (comp (c, j)) (par (c, j)) (par (c, j) + (l + δ)) := by
    rw [← add_assoc]
    exact hs'.trans (hs.add_right δ)
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := hclosed.exists_add (by linarith) t
  rw [D.apply_eq_of_sameParam hθ] at ht ⊢
  rcases hθ0.eq_or_lt with rfl | hpos
  · left
    rw [add_zero]
  rcases lt_trichotomy θ l with hlt | rfl | hgt
  · exact absurd (Metric.mem_sphere.1 ht) (ne_of_lt (Metric.mem_ball.1 (hin θ ⟨hpos, hlt⟩)))
  · right
    exact (D.apply_eq_of_sameParam hs).symm
  · have h1 := hs.add_right (θ - l)
    have h2 : par (c, j) + l + (θ - l) = par (c, j) + θ := by ring
    rw [h2] at h1
    rw [← D.apply_eq_of_sameParam h1] at ht
    exact absurd (sphere_subset_closedBall ht) (hfree (θ - l) ⟨by linarith, by linarith⟩).1

/-- If an arc of `Q` closes up the arc of the smoothing at one of the darts `0` and `2` of the
saddle crossing, the other of these darts lies on another curve. -/
theorem IsSaddleMarking.comp_ne_of_edge (h : Q.IsSaddleMarking c out D x r comp par) {b : Bool}
    (ha : Q.HasSaddleArcs c b D x r comp par) {j j' : ZMod 4} (hj : j = 0 ∨ j = 2)
    (hj' : j' = 0 ∨ j' = 2) (hne : j ≠ j')
    (he : Q.edge (Q.smooth (fun _ => b) (c, j)) = (c, j)) : comp (c, j') ≠ comp (c, j) := by
  intro hc
  have hs := h.mem_sphere j'
  have e0 : D (comp (c, j')) (par (c, j')) = D (comp (c, j)) (par (c, j')) := by rw [hc]
  rw [hc] at hs
  rcases h.eq_of_mem_sphere_of_edge ha hj he hs with e | e
  · exact hne (h.inj (e0.trans e)).symm
  · have hS : Q.smooth (fun _ => b) (c, j) = (c, (Q.smooth (fun _ => b) (c, j)).2) :=
      Prod.ext (Q.smooth_fst _ _) rfl
    rw [hS] at e
    have hj2 : j' = (Q.smooth (fun _ => b) (c, j)).2 := h.inj (e0.trans e)
    have h3 : out (c, j') = true := by
      rw [hj2, ← hS]
      exact h.out_smooth_eq_true b hj
    rw [h.out_eq_false hj'] at h3
    exact Bool.false_ne_true h3

/-- **The circles closed up by a smoothing of the saddle crossing.**  The curves of `D` that meet
the closed disc and no crossing are as many as the circles without crossings that appear when the
crossing `c` is smoothed. -/
theorem IsSaddleMarking.resolveLoops_eq_natCard (h : Q.IsSaddleMarking c out D x r comp par)
    {b : Bool} (ha : Q.HasSaddleArcs c b D x r comp par) :
    Q.resolveLoops c b =
      Nat.card {i : Fin k // (∀ t, D i t ∉ D.crossings) ∧ ∃ t, D i t ∈ closedBall x r} := by
  obtain ⟨-, n2, -, n4, -, -⟩ := Q.smooth_zero_two_ne (fun _ => b) c
  have h0 : (0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 2 := Or.inl rfl
  have h2 : (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 2 := Or.inr rfl
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have hinv : ∀ {p q : Q.Dart}, Q.edge p = q ↔ Q.edge q = p :=
    ⟨fun e => by rw [← e, Q.edge_edge], fun e => by rw [← e, Q.edge_edge]⟩
  -- the circles closed up, counted by the arcs of `Q` that leave the disc
  have hcross : ((Q.edge (c, 0) = (c, 2) ∧
        Q.edge (Q.smooth (fun _ => b) (c, 0)) = Q.smooth (fun _ => b) (c, 2)) ∨
      (Q.edge (c, 0) = Q.smooth (fun _ => b) (c, 2) ∧
        Q.edge (Q.smooth (fun _ => b) (c, 0)) = (c, 2))) ↔
      (Q.edge (Q.smooth (fun _ => b) (c, 0)) = (c, 2) ∧
        Q.edge (Q.smooth (fun _ => b) (c, 2)) = (c, 0)) := by
    constructor
    · rintro (⟨e, -⟩ | ⟨e, e'⟩)
      · have ho := h.out_edge (c, 0)
        rw [e, h.out_eq_false h0, h.out_eq_false h2] at ho
        exact absurd ho (by decide)
      · exact ⟨e', hinv.1 e⟩
    · rintro ⟨e, e'⟩
      exact Or.inr ⟨hinv.1 e', e⟩
  rw [Q.resolveLoops_eq c b (c, 0) (c, 2) rfl rfl n2.symm n4.symm,
    if_congr (hinv (p := (c, 0))) rfl rfl, if_congr (hinv (p := (c, 2))) rfl rfl,
    if_congr hcross rfl rfl]
  -- the curves through the disc are the curves through the darts `0` and `2`
  rw [show Nat.card {i : Fin k // (∀ t, D i t ∉ D.crossings) ∧ ∃ t, D i t ∈ closedBall x r} =
    Set.ncard {i : Fin k | (∀ t, D i t ∉ D.crossings) ∧ ∃ t, D i t ∈ closedBall x r} from
      Nat.card_coe_set_eq _]
  have hmem : ∀ i, i ∈ {i : Fin k | (∀ t, D i t ∉ D.crossings) ∧
      ∃ t, D i t ∈ closedBall x r} → i = comp (c, 0) ∨ i = comp (c, 2) := fun i hi => by
    obtain ⟨t, ht⟩ := hi.2
    exact ha.cover i t ht
  have hmeet : ∀ j : ZMod 4, ∃ t, D (comp (c, j)) t ∈ closedBall x r := fun j =>
    ⟨par (c, j), sphere_subset_closedBall (h.mem_sphere j)⟩
  have hA0 := h.forall_notMem_crossings_iff ha h0 h2 h02
  have hA2 := h.forall_notMem_crossings_iff ha h2 h0 h02.symm
  by_cases p : Q.edge (Q.smooth (fun _ => b) (c, 0)) = (c, 0)
  · have hw : ¬ (Q.edge (Q.smooth (fun _ => b) (c, 0)) = (c, 2) ∧
        Q.edge (Q.smooth (fun _ => b) (c, 2)) = (c, 0)) := fun hw => n2 (p.symm.trans hw.1)
    by_cases q : Q.edge (Q.smooth (fun _ => b) (c, 2)) = (c, 2)
    · -- each arc of the smoothing is closed up: two circles
      have hset : {i : Fin k | (∀ t, D i t ∉ D.crossings) ∧ ∃ t, D i t ∈ closedBall x r} =
          {comp (c, 0), comp (c, 2)} := by
        ext i
        refine ⟨hmem i, ?_⟩
        rintro (rfl | rfl)
        · exact ⟨hA0.2 (Or.inl p), hmeet 0⟩
        · exact ⟨hA2.2 (Or.inl q), hmeet 2⟩
      rw [if_pos p, if_pos q, if_neg hw, hset,
        Set.ncard_pair (h.comp_ne_of_edge ha h0 h2 h02 p).symm]
    · -- only the arc at the dart `0` is closed up
      have hq : ¬ ∀ t, D (comp (c, 2)) t ∉ D.crossings := fun hfree =>
        (hA2.1 hfree).elim q fun hw' => hw ⟨hw'.2, hw'.1⟩
      have hset : {i : Fin k | (∀ t, D i t ∉ D.crossings) ∧ ∃ t, D i t ∈ closedBall x r} =
          {comp (c, 0)} := by
        ext i
        constructor
        · intro hi
          rcases hmem i hi with rfl | rfl
          · rfl
          · exact absurd hi.1 hq
        · rintro rfl
          exact ⟨hA0.2 (Or.inl p), hmeet 0⟩
      rw [if_pos p, if_neg q, if_neg hw, hset, Set.ncard_singleton]
  · by_cases q : Q.edge (Q.smooth (fun _ => b) (c, 2)) = (c, 2)
    · -- only the arc at the dart `2` is closed up
      have hw : ¬ (Q.edge (Q.smooth (fun _ => b) (c, 0)) = (c, 2) ∧
          Q.edge (Q.smooth (fun _ => b) (c, 2)) = (c, 0)) := fun hw => n2 (hw.2.symm.trans q)
      have hp : ¬ ∀ t, D (comp (c, 0)) t ∉ D.crossings := fun hfree => (hA0.1 hfree).elim p hw
      have hset : {i : Fin k | (∀ t, D i t ∉ D.crossings) ∧ ∃ t, D i t ∈ closedBall x r} =
          {comp (c, 2)} := by
        ext i
        constructor
        · intro hi
          rcases hmem i hi with rfl | rfl
          · exact absurd hi.1 hp
          · rfl
        · rintro rfl
          exact ⟨hA2.2 (Or.inl q), hmeet 2⟩
      rw [if_neg p, if_pos q, if_neg hw, hset, Set.ncard_singleton]
    · by_cases w : Q.edge (Q.smooth (fun _ => b) (c, 0)) = (c, 2) ∧
          Q.edge (Q.smooth (fun _ => b) (c, 2)) = (c, 0)
      · -- the two arcs of the smoothing lie on one circle
        have hc : comp (c, 2) = comp (c, 0) := by
          rw [← w.1, h.comp_edge, h.comp_smooth ha h0]
        have hset : {i : Fin k | (∀ t, D i t ∉ D.crossings) ∧ ∃ t, D i t ∈ closedBall x r} =
            {comp (c, 0)} := by
          ext i
          constructor
          · intro hi
            rcases hmem i hi with rfl | rfl
            · rfl
            · exact hc
          · rintro rfl
            exact ⟨hA0.2 (Or.inr w), hmeet 0⟩
        rw [if_neg p, if_neg q, if_pos w, hset, Set.ncard_singleton]
      · -- no circle is closed up
        have hset : {i : Fin k | (∀ t, D i t ∉ D.crossings) ∧ ∃ t, D i t ∈ closedBall x r} =
            ∅ := by
          ext i
          refine ⟨fun hi => ?_, fun hi => absurd hi (notMem_empty i)⟩
          rcases hmem i hi with rfl | rfl
          · exact ((hA0.1 hi.1).elim p w).elim
          · exact ((hA2.1 hi.1).elim q fun hw' => w ⟨hw'.2, hw'.1⟩).elim
        rw [if_neg p, if_neg q, if_neg w, hset, Set.ncard_empty]

/-- A curve of `D` that meets the closed disc and passes through a crossing carries a dart of the
smoothing that an arc of `Q` joins to the crossing `c`. -/
theorem IsSaddleMarking.exists_dart_of_mem_closedBall (h : Q.IsSaddleMarking c out D x r comp par)
    {b : Bool} (ha : Q.HasSaddleArcs c b D x r comp par) {i : Fin k}
    (hi : ∃ t, D i t ∈ closedBall x r) (hc : ∃ t, D i t ∈ D.crossings) :
    ∃ u : (Q.resolve c b).Dart, (Q.edge (Q.resolveDart c b u)).1 = c ∧
      comp (Q.resolveDart c b u) = i := by
  obtain ⟨t, ht⟩ := hi
  obtain ⟨t', ht'⟩ := hc
  have key : ∀ j j' : ZMod 4, j = 0 ∨ j = 2 → j' = 0 ∨ j' = 2 → j ≠ j' → i = comp (c, j) →
      ∃ u : (Q.resolve c b).Dart, (Q.edge (Q.resolveDart c b u)).1 = c ∧
        comp (Q.resolveDart c b u) = i := by
    intro j j' hj hj' hne hij
    rcases h.edge_smooth_cases ha hj hj' hne with e | e | ⟨u, hu, hu', hcu⟩
    · rw [hij] at ht'
      exact absurd ht' ((h.forall_notMem_crossings_iff ha hj hj' hne).2 (Or.inl e) t')
    · rw [hij] at ht'
      exact absurd ht' ((h.forall_notMem_crossings_iff ha hj hj' hne).2 (Or.inr e) t')
    · obtain ⟨v, rfl⟩ := Q.exists_resolveDart_eq c b hu
      exact ⟨v, hu', hcu.trans hij.symm⟩
  rcases ha.cover i t ht with hij | hij
  · exact key 0 2 (Or.inl rfl) (Or.inr rfl) (by decide) hij
  · exact key 2 0 (Or.inr rfl) (Or.inl rfl) (by decide) hij

end PD

end Diagram
