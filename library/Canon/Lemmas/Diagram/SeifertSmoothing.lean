/-
A Seifert smoothing of a plane diagram has as many curves as the code of the diagram has Seifert
circles.
-/
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.ClosedBraid.Circles
import Canon.Lemmas.Diagram.ClosedBraid.Code
import Canon.Lemmas.Diagram.ClosedBraid.Smoothing
import Canon.Lemmas.Diagram.PlaneArcCrossings
import Canon.Lemmas.Topology.ConnectedParts

/-!
# Seifert circles in the plane and on the code

A plane diagram is smoothed inside round discs about its crossings.  In a disc the two branches of
the diagram cross once, so the sum of their crossing signs, which depends only on the four ends, is
not zero; the two arcs of the smoothing do not meet, so each of them turns from one branch to the
other.  Hence the curves are made up of the arcs of the code, joined as on its Seifert circles.

## Main definitions

* `Diagram.PD.SmoothingArcs`: the arcs of a marked diagram and of its smoothing in the discs.

## Main results

* `Diagram.PlaneDiagram.IsSeifertSmoothing.apply_right_eq`: a smoothed arc turns.
* `Diagram.PD.IsMarking.numSeifertCircles_eq_of_isSeifertSmoothing`: the number of curves.
* `Diagram.PD.Presents.exists_isSeifertSmoothing_iff`: a plane diagram can be smoothed to `m` curves
  exactly if its code has `m` Seifert circles.
-/

open Set Metric

namespace Diagram

namespace PlaneDiagram

variable {k m : ℕ} {D : PlaneDiagram k} {r : EuclideanSpace ℝ (Fin 2) → ℝ} {S : PlaneDiagram m}
  {p : EuclideanSpace ℝ (Fin 2)}

/-- Two parameters in one interval shorter than a full turn that give one point of a circle are
equal. -/
private theorem eq_of_sameParam_Icc {i : Fin k} {s t a b : ℝ} (h : SameParam i i s t)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hab : b < a + 2 * Real.pi) : s = t := by
  obtain ⟨-, z, hz⟩ := h
  have h1 : |(z : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hz, abs_of_pos Real.two_pi_pos, one_mul, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h2 : |z| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  rw [Int.abs_lt_one_iff.1 h2] at hz
  simp only [Int.cast_zero, zero_mul] at hz
  linarith

/-- Two arcs of a diagram in a disc have no parameter in common. -/
theorem IsTwoArcs.not_sameParam {X : PlaneDiagram k} {c : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
    {f : Bool → Fin k} {a b : Bool → ℝ} (h : X.IsTwoArcs c ρ f a b) {e e' : Bool} (hne : e ≠ e')
    {s t : ℝ} (hs : s ∈ Icc (a e) (b e)) (ht : t ∈ Icc (a e') (b e')) :
    ¬ SameParam (f e) (f e') s t := by
  rintro ⟨hf, z, hz⟩
  exact hne (h.2.1 e e' (f e) s ⟨rfl, 0, by simpa using hs⟩ ⟨hf, -z, by
    rwa [show s + ((-z : ℤ) : ℝ) * (2 * Real.pi) = t by push_cast; linarith]⟩)

namespace IsSeifertSmoothing

/-- A disc of the smoothing contains no crossing but its centre. -/
theorem apply_eq_center (hS : D.IsSeifertSmoothing r S) (hp : p ∈ D.crossings) {i j : Fin k}
    {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t) (hmem : D i s ∈ closedBall p (r p)) :
    D i s = p :=
  hS.eq_of_mem_closedBall (D.mem_crossings h hne) hp
    (mem_closedBall_self (hS.2.1 _ (D.mem_crossings h hne)).le) hmem

/-- The two arcs of the diagram in a disc have no double points. -/
theorem injOn_arc (hS : D.IsSeifertSmoothing r S) (hp : p ∈ D.crossings) {f : Bool → Fin k}
    {a b : Bool → ℝ} (hDA : D.IsTwoArcs p (r p) f a b)
    (hcr : ∀ e, ∃ s ∈ Ioo (a e) (b e), D (f e) s = p) (e : Bool) :
    InjOn (D (f e)) (Icc (a e) (b e)) := by
  intro s hs t ht hst
  by_cases h : SameParam (f e) (f e) s t
  · exact eq_of_sameParam_Icc h hs ht (hDA.1 e).2
  obtain ⟨c, hc, hcp⟩ := hcr (!e)
  have hsp := hS.apply_eq_center hp hst h (hDA.mem_closedBall e hs)
  have hdis : ∀ {u}, u ∈ Icc (a e) (b e) → ¬ SameParam (f e) (f !e) u c := fun {u} hu hs' => by
    obtain ⟨hf, z, hz⟩ := hs'
    exact Bool.not_ne_self e (hDA.2.1 (!e) e (f e) u ⟨hf, -z, by
      rw [show u + ((-z : ℤ) : ℝ) * (2 * Real.pi) = c by push_cast; linarith]
      exact Ioo_subset_Icc_self hc⟩ ⟨rfl, 0, by simpa using hu⟩)
  rcases D.sameParam_or_sameParam (hsp.trans hcp.symm) hst.symm (hdis hs) with h' | h'
  · exact absurd h'.symm h
  · exact absurd h' (hdis ht)

/-- The smoothed diagram passes each point once, so an arc of it has no double points. -/
theorem injOn_smoothed (hS : D.IsSeifertSmoothing r S) {g : Bool → Fin m} {α β : Bool → ℝ}
    (hSA : S.IsTwoArcs p (r p) g α β) (e : Bool) : InjOn (S (g e)) (Icc (α e) (β e)) :=
  fun _ hs _ ht hst => eq_of_sameParam_Icc (hS.sameParam_of_apply_eq hst) hs ht (hSA.1 e).2

/-- **A smoothed arc turns.**  If it begins where one branch of the crossing enters the disc, it
ends where the other branch leaves it: the branches cross once, and two arcs with the same ends
would cross as well. -/
theorem apply_right_eq (hS : D.IsSeifertSmoothing r S) (hp : p ∈ D.crossings) {f : Bool → Fin k}
    {a b : Bool → ℝ} (hDA : D.IsTwoArcs p (r p) f a b)
    (hcr : ∀ e, ∃ s ∈ Ioo (a e) (b e), D (f e) s = p) {g : Bool → Fin m} {α β : Bool → ℝ}
    (hSA : S.IsTwoArcs p (r p) g α β) {e d : Bool} (hd : S (g e) (α e) = D (f d) (a d)) :
    S (g e) (β e) = D (f !d) (b !d) := by
  obtain ⟨-, d', hd'⟩ := hS.exists_ends hp hSA hDA e
  by_contra hne
  obtain rfl : d' = d := by
    by_contra h
    rw [Bool.eq_not.2 h] at hd'
    exact hne hd'
  -- the other arc joins the other two ends
  obtain ⟨⟨d₁, h₁⟩, d₂, h₂⟩ := hS.exists_ends hp hSA hDA (!e)
  have hα : ∀ e', α e' ∈ Icc (α e') (β e') := fun e' => left_mem_Icc.2 (hSA.1 e').1.le
  have hβ : ∀ e', β e' ∈ Icc (α e') (β e') := fun e' => right_mem_Icc.2 (hSA.1 e').1.le
  have hee := (Bool.not_ne_self e).symm
  have hd₁ : d₁ = !d' := Bool.eq_not.2 fun h =>
    hSA.not_sameParam hee (hα e) (hα !e) (hS.sameParam_of_apply_eq (by rw [hd, h₁, h]))
  have hd₂ : d₂ = !d' := Bool.eq_not.2 fun h =>
    hSA.not_sameParam hee (hβ e) (hβ !e) (hS.sameParam_of_apply_eq (by rw [hd', h₂, h]))
  subst hd₁ hd₂
  have hsph : ∀ {l : ℕ} {X : PlaneDiagram l} {f : Bool → Fin l} {a b : Bool → ℝ},
      X.IsTwoArcs p (r p) f a b → ∀ e, X (f e) (a e) ∈ sphere p (r p) ∧
        X (f e) (b e) ∈ sphere p (r p) := fun h e =>
    ⟨le_antisymm (h.left_mem e).1 (not_lt.1 (h.left_mem e).2),
      le_antisymm (h.right_mem e).1 (not_lt.1 (h.right_mem e).2)⟩
  obtain ⟨c, hc, hcp⟩ := hcr d'
  obtain ⟨c', hc', hcp'⟩ := hcr (!d')
  have hdd := (Bool.not_ne_self d').symm
  have hD := D.two_pi_mul_I_mul_sum_sign_planeDet (S := {(c, c')}) (hDA.1 d').1.le (hDA.1 !d').1.le
    (fun u hu => hDA.mem_closedBall d' hu) (fun u hu => hDA.mem_closedBall (!d') hu)
    (hsph hDA d').1 (hsph hDA d').2 (hsph hDA !d').1 (hsph hDA !d').2 (hS.injOn_arc hp hDA hcr !d')
    (by
      ext ⟨u, v⟩
      simp only [mem_ofPred_eq, Finset.coe_singleton, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hv, huv⟩
        have hup := hS.apply_eq_center hp huv (hDA.not_sameParam hdd hu hv)
          (hDA.mem_closedBall d' hu)
        exact ⟨hS.injOn_arc hp hDA hcr d' hu (Ioo_subset_Icc_self hc) (hup.trans hcp.symm),
          hS.injOn_arc hp hDA hcr (!d') hv (Ioo_subset_Icc_self hc')
            (huv.symm.trans (hup.trans hcp'.symm))⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨Ioo_subset_Icc_self hc, Ioo_subset_Icc_self hc', hcp.trans hcp'.symm⟩)
    (by simpa using ⟨hc, hc'⟩)
  have hS' := S.two_pi_mul_I_mul_sum_sign_planeDet (S := ∅) (hSA.1 e).1.le (hSA.1 !e).1.le
    (fun u hu => hSA.mem_closedBall e hu) (fun u hu => hSA.mem_closedBall (!e) hu)
    (hsph hSA e).1 (hsph hSA e).2 (hsph hSA !e).1 (hsph hSA !e).2 (hS.injOn_smoothed hSA !e)
    (by
      rw [Finset.coe_empty, eq_empty_iff_forall_notMem]
      rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
      exact hSA.not_sameParam hee hu hv (hS.sameParam_of_apply_eq huv))
    (by simp)
  rw [hd, hd', h₁, h₂, ← hD, Finset.sum_empty, Finset.sum_singleton, mul_zero, eq_comm,
    mul_eq_zero] at hS'
  rcases hS' with h | h
  · simp [Real.pi_ne_zero] at h
  · rw [Complex.ofReal_eq_zero, Real.sign_eq_zero_iff] at h
    exact D.planeDet_deriv_ne_zero (hcp'.trans hcp.symm)
      (hDA.not_sameParam hdd.symm (Ioo_subset_Icc_self hc') (Ioo_subset_Icc_self hc)) h

end IsSeifertSmoothing

end PlaneDiagram

namespace PD

variable {k m : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {r : EuclideanSpace ℝ (Fin 2) → ℝ} {S : PlaneDiagram m}

/-- The arcs of a marked diagram and of its smoothing in the discs about the crossings, and the
place of each dart on its arc. -/
structure SmoothingArcs (P : PD) (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ)
    (r : EuclideanSpace ℝ (Fin 2) → ℝ) (S : PlaneDiagram m) where
  /-- the crossing of the diagram -/
  pt : P.Crossing → EuclideanSpace ℝ (Fin 2)
  /-- the darts sit at the crossings -/
  apply_eq : ∀ d, D (comp d) (par d) = pt d.1
  /-- the components of the two branches of the diagram in a disc -/
  f : P.Crossing → Bool → Fin k
  /-- where the branches enter the disc -/
  a : P.Crossing → Bool → ℝ
  /-- where the branches leave the disc -/
  b : P.Crossing → Bool → ℝ
  /-- the disc contains these two branches -/
  isTwoArcs : ∀ c, D.IsTwoArcs (pt c) (r (pt c)) (f c) (a c) (b c)
  /-- both branches pass through the crossing -/
  exists_center : ∀ c e, ∃ s ∈ Ioo (a c e) (b c e), D (f c e) s = pt c
  /-- the components of the two arcs of the smoothing in a disc -/
  g : P.Crossing → Bool → Fin m
  /-- where the arcs of the smoothing enter the disc -/
  α : P.Crossing → Bool → ℝ
  /-- where the arcs of the smoothing leave the disc -/
  β : P.Crossing → Bool → ℝ
  /-- the disc contains these two arcs -/
  isTwoArcs' : ∀ c, S.IsTwoArcs (pt c) (r (pt c)) (g c) (α c) (β c)
  /-- the branch of a dart -/
  branch : P.Dart → Bool
  /-- the number of turns from the parameter of a dart to the branch -/
  turns : P.Dart → ℤ
  /-- a dart sits on the component of its branch -/
  comp_eq : ∀ d, comp d = f d.1 (branch d)
  /-- a dart sits on its branch -/
  mem : ∀ d, par d + turns d * (2 * Real.pi) ∈ Ioo (a d.1 (branch d)) (b d.1 (branch d))

/-- A smoothing of a marked diagram has such arcs. -/
theorem IsMarking.nonempty_smoothingArcs (h : P.IsMarking o D comp par)
    (hS : D.IsSeifertSmoothing r S) : Nonempty (SmoothingArcs P D comp par r S) := by
  have hpt : ∀ c, D (comp (c, 0)) (par (c, 0)) ∈ D.crossings := fun c => h.mem_crossings _
  choose f a b hDA hcr using fun c => hS.exists_diagram_arcs (hpt c)
  have hex : ∀ c, ∃ g α β, S.IsTwoArcs (D (comp (c, 0)) (par (c, 0)))
      (r (D (comp (c, 0)) (par (c, 0)))) g α β := fun c => by
    obtain ⟨i, j, a, b, a', b', h⟩ := hS.2.2.2.2.1 _ (hpt c)
    exact ⟨_, _, _, h.exists_isTwoArcs⟩
  choose g α β hSA using hex
  choose e he z hz using fun d : P.Dart => (((hDA d.1).2.2.2 (comp d) (par d)).1 (by
    rw [h.apply_dart_eq d]
    exact mem_ball_self (hS.2.1 _ (hpt d.1))))
  exact ⟨⟨_, h.apply_dart_eq, f, a, b, hDA, hcr, g, α, β, hSA, e, z, he, hz⟩⟩

namespace SmoothingArcs

variable (W : SmoothingArcs P D comp par r S) (h : P.IsMarking o D comp par)
  (hS : D.IsSeifertSmoothing r S)

include h in
/-- The marked points are crossings. -/
theorem pt_mem (c : P.Crossing) : W.pt c ∈ D.crossings :=
  W.apply_eq (c, 0) ▸ h.mem_crossings _

include h in
/-- Different crossings of the code are different points. -/
theorem pt_inj {c c' : P.Crossing} (hc : W.pt c = W.pt c') : c = c' :=
  (h.fst_eq_iff (d := (c, 0)) (e := (c', 0))).2
    ((W.apply_eq (c, 0)).trans (hc.trans (W.apply_eq (c', 0)).symm))

include h hS in
/-- The discs about different crossings are disjoint. -/
theorem eq_of_mem {c c' : P.Crossing} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall (W.pt c) (r (W.pt c))) (hx' : x ∈ closedBall (W.pt c') (r (W.pt c'))) :
    c = c' :=
  W.pt_inj h (hS.eq_of_mem_closedBall (W.pt_mem h c) (W.pt_mem h c') hx hx')

/-- The lifts of an arc of the diagram are disjoint, and so are those of the two arcs in a disc. -/
theorem eq_of_mem_arcs {i : Fin k} {t : ℝ} {c : P.Crossing} {e e' : Bool} {z z' : ℤ}
    (hi : i = W.f c e) (hi' : i = W.f c e')
    (hz : t + z * (2 * Real.pi) ∈ Icc (W.a c e) (W.b c e))
    (hz' : t + z' * (2 * Real.pi) ∈ Icc (W.a c e') (W.b c e')) : e = e' ∧ z = z' := by
  obtain rfl := (W.isTwoArcs c).2.1 e e' i t ⟨hi, z, hz⟩ ⟨hi', z', hz'⟩
  refine ⟨rfl, ?_⟩
  have h1 := ((W.isTwoArcs c).1 e).2
  have h2 : |((z - z' : ℤ) : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos, one_mul, abs_lt]
    push_cast
    constructor <;> linarith [hz.1, hz.2, hz'.1, hz'.2]
  have h3 : |z - z'| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
  have := Int.abs_lt_one_iff.1 h3
  omega

/-- How long before a dart the diagram enters its disc. -/
noncomputable def before (d : P.Dart) : ℝ :=
  par d + W.turns d * (2 * Real.pi) - W.a d.1 (W.branch d)

/-- How long after a dart the diagram leaves its disc. -/
noncomputable def after (d : P.Dart) : ℝ :=
  W.b d.1 (W.branch d) - (par d + W.turns d * (2 * Real.pi))

/-- The diagram enters the disc of a dart before the dart. -/
theorem before_pos (d : P.Dart) : 0 < W.before d :=
  sub_pos.2 (W.mem d).1

/-- The diagram leaves the disc of a dart after the dart. -/
theorem after_pos (d : P.Dart) : 0 < W.after d :=
  sub_pos.2 (W.mem d).2

/-- Near a dart the diagram is in its disc. -/
theorem apply_mem_ball (d : P.Dart) {x : ℝ} (hx : x ∈ Ioo (-W.before d) (W.after d)) :
    D (comp d) (par d + x) ∈ Metric.ball (W.pt d.1) (r (W.pt d.1)) := by
  simp only [before, after, mem_Ioo] at hx
  exact ((W.isTwoArcs d.1).2.2.2 _ _).2 ⟨W.branch d, W.comp_eq d, W.turns d,
    by linarith [hx.1], by linarith [hx.2]⟩

include h hS in
/-- A lifted arc of the diagram over a dart is that of the dart. -/
theorem eq_of_mem_arc {d : P.Dart} {c : P.Crossing} {e : Bool} {z : ℤ} (hi : comp d = W.f c e)
    (hz : par d + z * (2 * Real.pi) ∈ Ioo (W.a c e) (W.b c e)) :
    c = d.1 ∧ e = W.branch d ∧ z = W.turns d := by
  obtain rfl : c = d.1 := W.eq_of_mem h hS
    (ball_subset_closedBall (((W.isTwoArcs c).2.2.2 _ _).2 ⟨e, hi, z, hz⟩)) (by
      rw [W.apply_eq d]
      exact mem_closedBall_self (hS.2.1 _ (W.pt_mem h _)).le)
  exact ⟨rfl, W.eq_of_mem_arcs hi (W.comp_eq d) (Ioo_subset_Icc_self hz)
    (Ioo_subset_Icc_self (W.mem d))⟩

section Edge

variable {d : P.Dart} {l : ℝ} (hl : 0 < l)
  (hs : SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + l))
  (hfree : ∀ x ∈ Ioo 0 l, D (comp d) (par d + x) ∉ D.crossings)

include h hS hl hs in
/-- The diagram leaves the disc at which an arc begins before it enters the disc where it ends. -/
theorem after_le : W.after d ≤ l - W.before (P.edge d) := by
  by_contra! hlt
  obtain ⟨hcomp, n, hn⟩ := hs
  have hb := W.before_pos (P.edge d)
  have ha := W.after_pos d
  obtain ⟨x, hx, hx'⟩ := exists_between (show max 0 (l - W.before (P.edge d)) < min (W.after d) l
    from max_lt (lt_min ha hl) (lt_min hlt (by linarith)))
  rw [max_lt_iff] at hx
  rw [lt_min_iff] at hx'
  have h1 := W.apply_mem_ball d (x := x) ⟨by linarith [W.before_pos d], hx'.1⟩
  have h2 := W.apply_mem_ball (P.edge d) (x := x - l)
    ⟨by linarith [hx.2], by linarith [W.after_pos (P.edge d)]⟩
  rw [D.apply_eq_of_sameParam (show SameParam (comp (P.edge d)) (comp d) (par (P.edge d) + (x - l))
    (par d + x) from ⟨hcomp, n, by linarith⟩)] at h2
  have hc := W.eq_of_mem h hS (ball_subset_closedBall h1) (ball_subset_closedBall h2)
  have hm := W.mem (P.edge d)
  have hce := W.comp_eq (P.edge d)
  simp only [before, after] at hx hx'
  rw [← hc] at hm hce hx
  obtain ⟨he, hz⟩ := W.eq_of_mem_arcs (t := par d + x) (z := W.turns d)
    (z' := W.turns (P.edge d) + n) (W.comp_eq d) (hcomp.symm.trans hce)
    ⟨by linarith [(W.mem d).1], by linarith⟩
    ⟨by push_cast; linarith, by push_cast; linarith [hm.2]⟩
  have hn' : (W.turns d : ℝ) = W.turns (P.edge d) + n := by exact_mod_cast hz
  have hp : ∀ d' : P.Dart, comp d' = W.f d.1 (W.branch d) → d'.1 = d.1 →
      D (W.f d.1 (W.branch d)) (par d' + W.turns d' * (2 * Real.pi)) = W.pt d.1 :=
    fun d' h1 h2 => by
      rw [← h1, ← h2, ← W.apply_eq d']
      exact (D.periodic _).int_mul _ _
  have := hS.injOn_arc (W.pt_mem h d.1) (W.isTwoArcs d.1) (W.exists_center d.1) (W.branch d)
    (Ioo_subset_Icc_self (W.mem d)) (Ioo_subset_Icc_self (he ▸ hm))
    ((hp d (W.comp_eq d) rfl).trans (hp (P.edge d) (hcomp.trans (W.comp_eq d)) hc.symm).symm)
  rw [hn'] at this
  linarith

omit hl in
include h hS hs hfree in
/-- The part of an arc of the code outside the discs. -/
theorem mem_exterior_iff {x : ℝ} (hx : x ∈ Ioo 0 l) :
    D (comp d) (par d + x) ∈ D.smoothingExterior r ↔
      x ∈ Icc (W.after d) (l - W.before (P.edge d)) := by
  obtain ⟨hcomp, n, hn⟩ := hs
  constructor
  · intro hext
    constructor <;> by_contra! hlt
    · exact hext _ (W.pt_mem h d.1)
        (W.apply_mem_ball d ⟨by linarith [W.before_pos d, hx.1], hlt⟩)
    · refine hext _ (W.pt_mem h (P.edge d).1) ?_
      rw [← D.apply_eq_of_sameParam (show SameParam (comp (P.edge d)) (comp d)
        (par (P.edge d) + (x - l)) (par d + x) from ⟨hcomp, n, by linarith⟩)]
      exact W.apply_mem_ball _ ⟨by linarith, by linarith [hx.2, W.after_pos (P.edge d)]⟩
  · intro hx' p hp hmem
    obtain ⟨c, -, rfl⟩ := h.bijOn.surjOn hp
    dsimp only at hmem
    rw [W.apply_eq] at hmem
    obtain ⟨e, hi, z, hz⟩ := ((W.isTwoArcs c).2.2.2 _ _).1 hmem
    obtain ⟨s, hs, hsp⟩ := W.exists_center c e
    have hcr : D (comp d) (par d + (s - z * (2 * Real.pi) - par d)) ∈ D.crossings := by
      rw [add_sub_cancel, hi, (D.periodic _).sub_int_mul_eq, hsp]
      exact W.pt_mem h c
    rcases le_or_gt (s - z * (2 * Real.pi) - par d) 0 with h0 | h0
    · obtain ⟨rfl, rfl, rfl⟩ := W.eq_of_mem_arc h hS hi (z := z)
        ⟨by linarith [hs.1], by linarith [hz.2, hx.1]⟩
      have := hx'.1
      simp only [after] at this
      linarith [hz.2]
    · have h1 : l ≤ s - z * (2 * Real.pi) - par d := by
        by_contra! hlt
        exact hfree _ ⟨h0, hlt⟩ hcr
      obtain ⟨rfl, rfl, hn'⟩ := W.eq_of_mem_arc h hS (hcomp.trans hi) (z := z - n)
        ⟨by push_cast; linarith [hz.1, hx.2], by push_cast; linarith [hs.2]⟩
      have := hx'.2
      simp only [before, ← hn'] at this
      push_cast at this
      linarith [hz.1]

end Edge

/-- Where the branch of a dart leaves the disc. -/
theorem apply_add_after (d : P.Dart) : D (comp d) (par d + W.after d) =
    D (W.f d.1 (W.branch d)) (W.b d.1 (W.branch d)) := by
  refine D.apply_eq_of_sameParam ⟨W.comp_eq d, -W.turns d, ?_⟩
  rw [after]
  push_cast
  ring

/-- Where the branch of a dart enters the disc. -/
theorem apply_sub_before (d : P.Dart) : D (comp d) (par d - W.before d) =
    D (W.f d.1 (W.branch d)) (W.a d.1 (W.branch d)) := by
  refine D.apply_eq_of_sameParam ⟨W.comp_eq d, -W.turns d, ?_⟩
  rw [before]
  push_cast
  ring

include h hS in
/-- Two darts at one crossing on one branch sit at one parameter. -/
theorem sameParam_of_branch_eq {d d' : P.Dart} (hd : d.1 = d'.1) (hb : W.branch d = W.branch d') :
    SameParam (comp d) (comp d') (par d) (par d') := by
  have hc : comp d = comp d' := by rw [W.comp_eq, W.comp_eq, hd, hb]
  have hp : ∀ d : P.Dart, D (W.f d.1 (W.branch d)) (par d + W.turns d * (2 * Real.pi)) =
      W.pt d.1 := fun d => by
    rw [← W.comp_eq, ← W.apply_eq d]
    exact (D.periodic _).int_mul _ _
  have h1 := hp d
  have h2 := W.mem d
  rw [hd, hb] at h1 h2
  have := hS.injOn_arc (W.pt_mem h d'.1) (W.isTwoArcs d'.1) (W.exists_center d'.1) (W.branch d')
    (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self (W.mem d')) (h1.trans (hp d').symm)
  exact ⟨hc, W.turns d' - W.turns d, by push_cast; linarith⟩

include h hS in
/-- An arc of the smoothing ends where the branch of a dart leaves the disc; it begins where the
other branch enters. -/
theorem exists_arc (d : P.Dart) : ∃ e, S (W.g d.1 e) (W.β d.1 e) = D (comp d) (par d + W.after d) ∧
    ∀ d' : P.Dart, d'.1 = d.1 → W.branch d' ≠ W.branch d →
      S (W.g d.1 e) (W.α d.1 e) = D (comp d') (par d' - W.before d') := by
  have hp := W.pt_mem h d.1
  have hDA := W.isTwoArcs d.1
  have hSA := W.isTwoArcs' d.1
  obtain ⟨e, he⟩ : ∃ e, S (W.g d.1 e) (W.β d.1 e) =
      D (W.f d.1 (W.branch d)) (W.b d.1 (W.branch d)) := by
    obtain ⟨-, d₁, h₁⟩ := hS.exists_ends hp hSA hDA true
    obtain ⟨-, d₂, h₂⟩ := hS.exists_ends hp hSA hDA false
    by_cases h3 : d₁ = W.branch d
    · exact ⟨true, h3 ▸ h₁⟩
    · refine ⟨false, ?_⟩
      suffices h4 : d₂ = W.branch d from h4 ▸ h₂
      by_contra h4
      have h5 : d₁ = d₂ := by rw [Bool.eq_not.2 h3, Bool.eq_not.2 h4]
      exact hSA.not_sameParam (by decide : true ≠ false) (right_mem_Icc.2 (hSA.1 _).1.le)
        (right_mem_Icc.2 (hSA.1 _).1.le) (hS.sameParam_of_apply_eq (by rw [h₁, h₂, h5]))
  obtain ⟨⟨d₃, h₃⟩, -⟩ := hS.exists_ends hp hSA hDA e
  have h₄ := hS.apply_right_eq hp hDA (W.exists_center d.1) hSA h₃
  have h₅ : W.branch d = !d₃ := by
    by_contra hne
    refine hDA.not_sameParam hne (right_mem_Icc.2 (hDA.1 _).1.le) (right_mem_Icc.2 (hDA.1 _).1.le)
      (hS.sameParam_of_eq (he.symm.trans h₄) (hS.mem_exterior hp (hDA.right_mem _).1
        (hDA.right_mem _).2))
  refine ⟨e, he.trans (W.apply_add_after d).symm, fun d' hd' hb => ?_⟩
  have h6 : W.branch d' = d₃ := by
    rw [h₅] at hb
    simpa using Bool.eq_not.2 hb
  rw [h₃, W.apply_sub_before, hd', h6]

end SmoothingArcs

/-- **The curves of a Seifert smoothing are the Seifert circles of the code**: whatever the discs in
which the crossings are smoothed, there are as many curves as the code of the diagram has Seifert
circles. -/
theorem IsMarking.numSeifertCircles_eq_of_isSeifertSmoothing (h : P.IsMarking o D comp par)
    (hS : D.IsSeifertSmoothing r S) : P.numSeifertCircles o = m := by
  classical
  obtain ⟨W⟩ := h.nonempty_smoothingArcs hS
  have hex : ∀ d, ∃ l : ℝ, o.out d = true → 0 < l ∧
      SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + l) ∧
        ∀ x ∈ Ioo 0 l, D (comp d) (par d + x) ∉ D.crossings := fun d => by
    by_cases hd : o.out d = true
    · obtain ⟨l, hl⟩ := h.2.2.2.2.2.1 d hd
      exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun hd' => absurd hd' hd⟩
  choose l hl using hex
  choose e he hes using W.exists_arc h hS
  set s := P.seifertResolution o with hs
  set σ := P.seifertPerm o with hσ
  -- the arcs of the smoothing and the free arcs of the diagram
  set T : P.Dart → Set (EuclideanSpace ℝ (Fin 2)) := fun d =>
    S (W.g d.1 (e d)) '' Icc (W.α d.1 (e d)) (W.β d.1 (e d)) with hT
  set F : P.Dart → Set (EuclideanSpace ℝ (Fin 2)) := fun d =>
    (fun x => D (comp d) (par d + x)) '' Icc (W.after d) (l d - W.before (P.edge d)) with hF
  have hαβ : ∀ c e, W.α c e < W.β c e := fun c e => ((W.isTwoArcs' c).1 e).1
  have hle : ∀ {d}, o.out d = true → W.after d ≤ l d - W.before (P.edge d) := fun {d} hd =>
    W.after_le h hS (hl d hd).1 (hl d hd).2.1
  have hFmem : ∀ {d x}, o.out d = true → x ∈ F d → ∃ u ∈ Ioo 0 (l d),
      D (comp d) (par d + u) = x ∧ x ∈ D.smoothingExterior r := by
    rintro d _ hd ⟨u, hu, rfl⟩
    have hu' : u ∈ Ioo 0 (l d) :=
      ⟨by linarith [W.after_pos d, hu.1], by linarith [W.before_pos (P.edge d), hu.2]⟩
    exact ⟨u, hu', rfl,
      (W.mem_exterior_iff h hS (hl d hd).2.1 (hl d hd).2.2 hu').2 hu⟩
  have hend : ∀ {d}, o.out d = true → D (comp d) (par d + W.after d) ∈ F d := fun {d} hd =>
    ⟨_, left_mem_Icc.2 (hle hd), rfl⟩
  have hstart : ∀ {d}, o.out d = true →
      S (W.g (σ d).1 (e (σ d))) (W.α (σ d).1 (e (σ d))) ∈ F d := by
    intro d hd
    have h1 : (P.edge d).1 = (σ d).1 := (P.smooth_fst s (P.edge d)).symm
    refine ⟨_, right_mem_Icc.2 (hle hd), ?_⟩
    rw [hes (σ d) (P.edge d) h1 fun hb => ?_]
    · obtain ⟨hc, n, hn⟩ := (hl d hd).2.1
      exact D.apply_eq_of_sameParam ⟨hc.symm, -n, by push_cast; linarith⟩
    · have h2 := h.eq_or_eq_opp (W.sameParam_of_branch_eq h hS h1 hb)
      rcases h2 with h2 | h2
      · exact P.smooth_ne s (P.edge d) h2
      · have h3 : P.smooth s (P.edge d) = P.opp (P.edge d) := h2
        generalize P.edge d = x at h3
        obtain ⟨c, a⟩ := x
        change P.smooth s (c, a) = (c, a + 2) at h3
        have h4 : (a + 1 = a + 2 → False) ∧ (a - 1 = a + 2 → False) :=
          (by decide : ∀ a : ZMod 4, (a + 1 = a + 2 → False) ∧ (a - 1 = a + 2 → False)) a
        unfold smooth at h3
        split_ifs at h3
        exacts [h4.1 (congrArg Prod.snd h3), h4.2 (congrArg Prod.snd h3)]
  have hcont : ∀ {n : ℕ} (X : PlaneDiagram n) (i : Fin n), Continuous (X i) := fun X i =>
    (X.contDiff i).continuous
  -- arcs that meet belong to one circle
  have hFF : ∀ {d d' x}, o.out d = true → o.out d' = true → x ∈ F d → x ∈ F d' → d = d' := by
    intro d d' x hd hd' hx hx'
    obtain ⟨u, hu, hux, -⟩ := hFmem hd hx
    obtain ⟨u', hu', hux', -⟩ := hFmem hd' hx'
    exact (h.eq_of_mem_arcs hd hd' (hl d hd).2.2 (hl d' hd').2.2 hu hu' (hux.trans hux'.symm)).1
  have hTF : ∀ {d d' x}, o.out d = true → o.out d' = true → x ∈ T d → x ∈ F d' →
      P.dartCircle s d = P.dartCircle s d' := by
    rintro d d' _ hd hd' ⟨t, ht, rfl⟩ hx'
    obtain ⟨u, hu, hux, hext⟩ := hFmem hd' hx'
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · obtain ⟨d₁, rfl⟩ := σ.surjective d
      have hd₁ : o.out d₁ = true := by rw [← P.out_seifertPerm o]; exact hd
      rw [← hFF hd₁ hd' (hstart hd₁) hx']
      exact P.dartCircle_seifertPerm o d₁
    · rw [hFF hd hd' (he d ▸ hend hd) hx']
    · exact absurd ((W.isTwoArcs' d.1).mem_ball _ ht') (hext _ (W.pt_mem h d.1))
  have hTT : ∀ {d d' x}, o.out d = true → o.out d' = true → x ∈ T d → x ∈ T d' → d = d' := by
    rintro d d' _ hd hd' ⟨t, ht, rfl⟩ ⟨t', ht', htt⟩
    have hc : d.1 = d'.1 := W.eq_of_mem h hS ((W.isTwoArcs' d.1).mem_closedBall _ ht)
      (htt ▸ (W.isTwoArcs' d'.1).mem_closedBall _ ht')
    have hee : e d = e d' := by
      by_contra hne
      rw [hc] at ht htt
      exact (W.isTwoArcs' d'.1).not_sameParam hne ht ht' (hS.sameParam_of_apply_eq htt.symm)
    refine hFF hd hd' (hend hd) ?_
    rw [← he d, hc, hee, he d']
    exact hend hd'
  set K : P.Dart → Set (EuclideanSpace ℝ (Fin 2)) := fun d => T d ∪ F d with hK
  have hKK : ∀ {d d'}, o.out d = true → o.out d' = true → (K d ∩ K d').Nonempty →
      P.dartCircle s d = P.dartCircle s d' := by
    rintro d d' hd hd' ⟨x, hx | hx, hx' | hx'⟩
    · rw [hTT hd hd' hx hx']
    · exact hTF hd hd' hx hx'
    · exact (hTF hd' hd hx' hx).symm
    · rw [hFF hd hd' hx hx']
  have hKclosed : ∀ d, IsClosed (K d) := fun d =>
    (isCompact_Icc.image (hcont S _)).isClosed.union
      (isCompact_Icc.image ((hcont D _).comp (continuous_const.add continuous_id))).isClosed
  have hKconn : ∀ {d}, o.out d = true → IsConnected (K d) := fun {d} hd =>
    IsConnected.union ⟨_, ⟨_, right_mem_Icc.2 (hαβ _ _).le, he d⟩, hend hd⟩
      ((isConnected_Icc (hαβ _ _).le).image _ (hcont S _).continuousOn)
      ((isConnected_Icc (hle hd)).image _
        ((hcont D _).comp (continuous_const.add continuous_id)).continuousOn)
  have hKσ : ∀ {d}, o.out d = true → (K d ∩ K (σ d)).Nonempty := fun {d} hd =>
    ⟨_, Or.inr (hstart hd), Or.inl ⟨_, left_mem_Icc.2 (hαβ _ _).le, rfl⟩⟩
  -- the circles of the code as sets
  have hchain : ∀ {d d'}, o.out d = true → o.out d' = true →
      P.dartCircle s d = P.dartCircle s d' →
        ∃ n : ℕ, σ^[n] d = d' := fun {d d'} hd hd' hdd => by
    obtain ⟨n, hn⟩ := (P.sameCycle_of_dartCircle_eq o (hd.trans hd'.symm) hdd).exists_nat_pow_eq
    exact ⟨n, by rw [Equiv.Perm.iterate_eq_pow]; exact hn⟩
  have hout : ∀ (n : ℕ) {d}, o.out d = true → o.out (σ^[n] d) = true ∧
      P.dartCircle s (σ^[n] d) = P.dartCircle s d := fun n {d} hd => by
    induction n with
    | zero => exact ⟨hd, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', hσ, P.out_seifertPerm, P.dartCircle_seifertPerm]
      exact ih
  set G : {d // P.IsFirstOnCircle s d} ⊕ {i : Fin k // ∀ t, D i t ∉ D.crossings} →
      Set (EuclideanSpace ℝ (Fin 2)) := Sum.elim
    (fun d₀ => ⋃ d ∈ {d | o.out d = true ∧ P.dartCircle s d = P.dartCircle s d₀.1}, K d)
    (fun i => range (D i.1)) with hG
  have hrange : ∀ {n : ℕ} (X : PlaneDiagram n) (i : Fin n), IsClosed (range (X i)) := fun X i =>
    ((X.periodic i).compact_of_continuous Real.two_pi_pos.ne' (hcont X i)).isClosed
  have hfreeball : ∀ {i : Fin k}, (∀ t, D i t ∉ D.crossings) → ∀ t c,
      D i t ∉ closedBall (W.pt c) (r (W.pt c)) := fun {i} hi t c hm => by
    obtain ⟨b, rfl, -⟩ := ((W.isTwoArcs c).2.2.1 _ _).1 hm
    obtain ⟨u, -, hu⟩ := W.exists_center c b
    exact hi u (hu ▸ W.pt_mem h c)
  have hcount : Nat.card (Fin m) = Nat.card ({d // P.IsFirstOnCircle s d} ⊕
      {i : Fin k // ∀ t, D i t ∉ D.crossings}) := by
    refine natCard_eq_of_iUnion_eq_of_isConnected (F := fun i => range (S i)) (G := G)
      (fun i => ⟨hrange S i, isConnected_range (hcont S i)⟩) ?_ ?_ ?_ ?_
    · rintro (d | i)
      · obtain ⟨d', hd', hdd⟩ := P.exists_out_dartCircle_eq o d.1
        refine ⟨(toFinite _).isClosed_biUnion fun d _ => hKclosed d, ?_,
          IsPreconnected.biUnion_of_reflTransGen (fun d hd => (hKconn hd.1).isPreconnected)
            fun a ha b hb => ?_⟩
        · obtain ⟨x, hx⟩ := (hKconn hd').nonempty
          exact ⟨x, mem_iUnion₂.2 ⟨d', ⟨hd', hdd⟩, hx⟩⟩
        · obtain ⟨n, rfl⟩ := hchain ha.1 hb.1 (ha.2.trans hb.2.symm)
          clear hb
          induction n with
          | zero => exact .refl
          | succ n ih =>
            refine ih.tail ?_
            rw [Function.iterate_succ_apply']
            obtain ⟨h1, h2⟩ := hout n ha.1
            exact ⟨hKσ h1, h1, h2.trans ha.2⟩
      · exact ⟨hrange D i.1, isConnected_range (hcont D i.1)⟩
    · rintro i j ⟨_, ⟨t, rfl⟩, ⟨u, hu⟩⟩
      exact (hS.sameParam_of_apply_eq hu.symm).1
    · have key : ∀ (d : {d // P.IsFirstOnCircle s d}) (i : {i : Fin k // ∀ t, D i t ∉ D.crossings}),
          ¬ (G (.inl d) ∩ G (.inr i)).Nonempty := by
        rintro d i ⟨x, hx, ⟨t, rfl⟩⟩
        obtain ⟨d', ⟨hd', -⟩, hx | hx⟩ := mem_iUnion₂.1 hx
        · obtain ⟨u, hu, hut⟩ := hx
          exact hfreeball i.2 t d'.1 (hut ▸ (W.isTwoArcs' d'.1).mem_closedBall _ hu)
        · obtain ⟨u, -, hut, -⟩ := hFmem hd' hx
          have : SameParam (comp d') i.1 (par d' + u) t := by_contra fun hn =>
            i.2 t (hut ▸ D.mem_crossings hut hn)
          exact i.2 (par d') (this.1 ▸ h.mem_crossings d')
      rintro (d | i) (d' | i') hne
      · obtain ⟨x, hx, hx'⟩ := hne
        obtain ⟨a, ⟨ha, hac⟩, hxa⟩ := mem_iUnion₂.1 hx
        obtain ⟨b, ⟨hb, hbc⟩, hxb⟩ := mem_iUnion₂.1 hx'
        have hc : P.dartCircle s d.1 = P.dartCircle s d'.1 := by
          rw [← hac, ← hbc, hKK ha hb ⟨x, hxa, hxb⟩]
        have hr : P.circleRoot s d.1 = P.circleRoot s d'.1 := congrArg Subtype.val (Sum.inl.inj hc)
        rw [(P.circleRoot_eq_self_iff s _).2 d.2, (P.circleRoot_eq_self_iff s _).2 d'.2] at hr
        exact congrArg Sum.inl (Subtype.ext hr)
      · exact absurd hne (key d i')
      · exact absurd (inter_comm _ _ ▸ hne) (key d' i)
      · obtain ⟨_, ⟨t, rfl⟩, ⟨u, hu⟩⟩ := hne
        have : SameParam i'.1 i.1 u t := by_contra fun hn => i'.2 u (D.mem_crossings hu hn)
        exact congrArg Sum.inr (Subtype.ext this.1.symm)
    · apply Subset.antisymm
      · rw [iUnion_subset_iff]
        rintro i _ ⟨t, rfl⟩
        by_cases hx : S i t ∈ D.smoothingExterior r
        · obtain ⟨j, u, -, -, hju, -⟩ := hS.2.2.2.2.2.1 i t hx
          by_cases hj : ∀ t, D j t ∉ D.crossings
          · exact mem_iUnion.2 ⟨.inr ⟨j, hj⟩, u, hju⟩
          push Not at hj
          have hnc : D j u ∉ D.crossings := fun hc =>
            hx _ hc (hju ▸ mem_ball_self (hS.2.1 _ hc))
          obtain ⟨d, a, b, hau, hub, hd, hda, -, hab⟩ := h.exists_free_Ioo hnc hj
          have hu : u - a < l d := by
            by_contra hge
            refine hab (a + l d) ⟨by linarith [(hl d hd).1], by linarith [not_lt.1 hge]⟩ ?_
            rw [← D.apply_eq_of_sameParam (hda.add_right (l d)),
              ← D.apply_eq_of_sameParam (hl d hd).2.1]
            exact h.mem_crossings _
          have hdu : D (comp d) (par d + (u - a)) = S i t := by
            rw [D.apply_eq_of_sameParam (hda.add_right (u - a)), add_sub_cancel, hju]
          refine mem_iUnion.2 ⟨.inl ⟨P.circleRoot s d, P.isFirstOnCircle_circleRoot s d⟩,
            mem_iUnion₂.2 ⟨d, ⟨hd, ?_⟩, Or.inr ⟨u - a, ?_, hdu⟩⟩⟩
          · exact (P.dartCircle_eq_iff_circleSetoid s _ _).2 (P.circleSetoid_circleRoot s d)
          · exact (W.mem_exterior_iff h hS (hl d hd).2.1 (hl d hd).2.2 ⟨sub_pos.2 hau, hu⟩).1
              (hdu ▸ hx)
        · simp only [PlaneDiagram.smoothingExterior, mem_ofPred_eq, not_forall, not_not] at hx
          obtain ⟨p, hp, hx⟩ := hx
          obtain ⟨c, -, rfl⟩ := h.bijOn.surjOn hp
          dsimp only at hx
          rw [W.apply_eq] at hx
          obtain ⟨b, rfl, z, hz⟩ := ((W.isTwoArcs' c).2.2.2 _ _).1 hx
          -- the dart at which the arc ends
          obtain ⟨-, b', hb'⟩ := hS.exists_ends (W.pt_mem h c) (W.isTwoArcs' c) (W.isTwoArcs c) b
          obtain ⟨u, hu, hup⟩ := W.exists_center c b'
          obtain ⟨d, ⟨⟨hdc, n, hn⟩, hd⟩, -⟩ :=
            h.existsUnique_dart (i := W.f c b') (s := u) (hup ▸ W.pt_mem h c) true
          obtain ⟨rfl, rfl, -⟩ := W.eq_of_mem_arc h hS hdc (z := -n) (by
            rwa [show par d + ((-n : ℤ) : ℝ) * (2 * Real.pi) = u by push_cast; linarith])
          have hbd : b = e d := by
            by_contra hne
            exact (W.isTwoArcs' d.1).not_sameParam hne (right_mem_Icc.2 (hαβ _ _).le)
              (right_mem_Icc.2 (hαβ _ _).le)
              (hS.sameParam_of_apply_eq (by rw [hb', he d, W.apply_add_after]))
          subst hbd
          refine mem_iUnion.2 ⟨.inl ⟨P.circleRoot s d, P.isFirstOnCircle_circleRoot s d⟩,
            mem_iUnion₂.2 ⟨d, ⟨hd, ?_⟩, Or.inl ⟨_, Ioo_subset_Icc_self hz, ?_⟩⟩⟩
          · exact (P.dartCircle_eq_iff_circleSetoid s _ _).2 (P.circleSetoid_circleRoot s d)
          · exact (S.periodic _).int_mul z t
      · have hext : ∀ {j u}, D j u ∈ D.smoothingExterior r → D j u ∈ ⋃ i, range (S i) :=
          fun {j u} hx => by
            obtain ⟨i, t, ht⟩ := hS.2.2.2.2.2.2 j u hx
            exact mem_iUnion.2 ⟨i, t, ht⟩
        rw [iUnion_subset_iff]
        rintro (d | i) x hx
        · obtain ⟨d', ⟨hd', -⟩, ⟨t, -, rfl⟩ | hx⟩ := mem_iUnion₂.1 hx
          · exact mem_iUnion.2 ⟨_, t, rfl⟩
          · obtain ⟨u, -, rfl, hx⟩ := hFmem hd' hx
            exact hext hx
        · obtain ⟨t, rfl⟩ := hx
          refine hext fun p hp hm => ?_
          obtain ⟨c, -, rfl⟩ := h.bijOn.surjOn hp
          dsimp only at hm
          rw [W.apply_eq] at hm
          exact hfreeball i.2 t c (ball_subset_closedBall hm)
  change P.numCircles s = m
  rw [← P.card_circle, ← Nat.card_eq_fintype_card,
    show Nat.card (P.Circle s) = Nat.card ({d // P.IsFirstOnCircle s d} ⊕ Fin P.loops) from rfl,
    Nat.card_sum, Nat.card_fin, h.loops_eq, ← Nat.card_sum, ← hcount, Nat.card_fin]

/-- **The Seifert circles of a plane diagram and of its code.**  A plane diagram can be smoothed to
`m` disjoint curves, in whatever discs about its crossings, exactly if `m` is the number of Seifert
circles of its code. -/
theorem Presents.exists_isSeifertSmoothing_iff (hP : P.Presents o D) {m : ℕ} :
    (∃ (r : EuclideanSpace ℝ (Fin 2) → ℝ) (S : PlaneDiagram m), D.IsSeifertSmoothing r S) ↔
      m = P.numSeifertCircles o := by
  obtain ⟨comp, par, h⟩ := hP
  constructor
  · rintro ⟨r, S, hS⟩
    exact (h.numSeifertCircles_eq_of_isSeifertSmoothing hS).symm
  · rintro rfl
    obtain ⟨r, m, S, hS, -⟩ := D.exists_isSeifertSmoothing (fun _ => 1) fun _ _ => one_pos
    rw [h.numSeifertCircles_eq_of_isSeifertSmoothing hS]
    exact ⟨r, S, hS⟩

end PD

end Diagram
