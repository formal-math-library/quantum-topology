/-
The frame of a marked diagram, and two diagrams of one code as layouts of one frame.
-/
import Canon.Lemmas.Diagram.Layout.Course
import Canon.Lemmas.Diagram.Layout.Motion
import Canon.Lemmas.Diagram.Layout.Forest

/-!
# Layouts of marked diagrams

A course of an oriented code gives a frame: an arc for every dart at which a strand leaves and
one for every circle without darts.  A plane diagram that carries the crossings of the code, read
after a numbering of its components and changes of parameter, is a layout of this frame as soon
as its other double points join free arcs and are stacked by the ranks.

## Main results

* `Diagram.PD.IsCourse.frame`: the frame of a course.
* `Diagram.PD.IsCourse.exists_layout`: a diagram with the crossings of the code is a layout.
* `Diagram.PD.exists_layouts_of_isDiagramOf`: two diagrams of one oriented code are layouts of one
  frame whose forest spans, over links equivalent to the given ones.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Diagram

namespace Layout.Frame

variable {k : ℕ} {F : Frame k}

/-- A point inside a free arc is at some positive distance from the prohibited parameters. -/
theorem InArc.eventually_not_prohibited {a : F.Arc} {x : CirclePoint k} (ha : F.InArc a x)
    (ht : a ∉ F.tree) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ¬ F.Prohibited η x := by
  obtain ⟨hc, n, h1, h2⟩ := ha
  have hmargin : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e, η < F.stop e - F.start e :=
    eventually_all.2 fun e =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 (F.start_lt_stop e)))
  filter_upwards [hmargin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 h1)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 h2))] with η hη hη1 hη2
  have key : ∀ e, F.OnStretch e (F.start e) (F.stop e) x → F.InArc e x := fun e he =>
    (onStretch_cases he).resolve_right fun ⟨v, hv⟩ =>
      ((isNode_endPoint e v).congr hv).not_inArc a ⟨hc, n, h1, h2⟩
  rintro (⟨e, he⟩ | ⟨e, he, hs⟩)
  · have hs : F.OnStretch e (F.start e) (F.stop e) x := by
      rcases he with ⟨hce, m, hm⟩ | ⟨hce, m, hm⟩
      · exact ⟨hce, m, hm.1, hm.2.trans (by linarith [hη e])⟩
      · exact ⟨hce, m, (by linarith [hη e] : F.start e ≤ F.stop e - η).trans hm.1, hm.2⟩
    obtain rfl : e = a := (key e hs).unique ⟨hc, n, h1, h2⟩
    rcases he with ⟨-, m, hm⟩ | ⟨-, m, hm⟩
    all_goals
      rcases lt_trichotomy m n with hmn | rfl | hmn
      · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
        nlinarith [F.stop_le e, hm.1, hm.2, hη e, Real.two_pi_pos, mem_Iio.1 hη1, mem_Iio.1 hη2]
      · linarith [hm.1, hm.2, mem_Iio.1 hη1, mem_Iio.1 hη2]
      · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn
        nlinarith [F.stop_le e, hm.1, hm.2, hη e, Real.two_pi_pos, mem_Iio.1 hη1, mem_Iio.1 hη2]
  · exact ht ((key e hs).unique ⟨hc, n, h1, h2⟩ ▸ he)

/-- Every small positive number is a margin. -/
theorem eventually_isMargin (F : Frame k) : ∀ᶠ η in 𝓝[>] (0 : ℝ), F.IsMargin η := by
  have h : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ e, η < (F.stop e - F.start e) / 2 :=
    eventually_all.2 fun e =>
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (sub_pos.2 (F.start_lt_stop e))))
  filter_upwards [h, self_mem_nhdsWithin] with η hη h0 using
    ⟨h0, fun e => by linarith [hη e]⟩

end Layout.Frame

namespace PD

variable {k : ℕ}

/-- The dart `0` or `1` on the strand passing over. -/
def overDart (P : PD) (c : P.Crossing) : P.Dart := (c, if P.oddOver c then 1 else 0)

/-- The dart `0` or `1` on the strand passing under. -/
def underDart (P : PD) (c : P.Crossing) : P.Dart := (c, if P.oddOver c then 0 else 1)

/-- Every dart is on the strand of the over dart or of the under dart of its crossing. -/
theorem eq_overDart_or_underDart (P : PD) (d : P.Dart) :
    ((P.overDart d.1 = d ∨ P.overDart d.1 = P.opp d) ∧ P.isOver d = true) ∨
      (P.underDart d.1 = d ∨ P.underDart d.1 = P.opp d) ∧ P.isOver d = false := by
  obtain ⟨c, i⟩ := d
  have e : P.opp (c, i) = (c, i + 2) := rfl
  rw [P.isOver_eq c i, e]
  have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := zmod_four_cases i
  rcases h4 with rfl | rfl | rfl | rfl <;> cases hc : P.oddOver c <;>
    simp [overDart, underDart, hc] <;> decide

namespace IsCourse

variable {P : PD} {o : P.Orientation} {comp : P.Dart → Fin k} {par : P.Dart → ℝ}

/-- The frame of a course: arcs from the leaving darts, one arc on every circle without darts,
and no forest. -/
def frame (h : IsCourse o comp par) : Layout.Frame k where
  Arc := {d : P.Dart // o.out d = true} ⊕ {i : Fin k // ∀ d, comp d ≠ i}
  arcFintype := Fintype.ofFinite _
  comp := Sum.elim (fun d => comp d.1) Subtype.val
  start := Sum.elim (fun d => par d.1) fun _ => 0
  stop := Sum.elim (fun d => par d.1 + (h.step d.1 d.2).choose) fun _ => 2 * Real.pi
  start_lt_stop := by
    rintro (d | i)
    · simpa using (h.step d.1 d.2).choose_spec.1
    · simpa using Real.pi_pos
  stop_le := by
    rintro (d | i)
    · simpa using IsCourse.le_two_pi (h.step d.1 d.2).choose_spec.2.2
    · simp
  cover := by
    classical
    rintro ⟨i, t⟩
    by_cases hi : ∀ d, comp d ≠ i
    · refine ⟨Sum.inr ⟨i, hi⟩, ⟨-toIcoDiv Real.two_pi_pos 0 t, rfl, ?_⟩, ?_⟩
      · have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 t
        have h2 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
        simp only [zsmul_eq_mul, Sum.elim_inr] at h2 ⊢
        push_cast
        constructor <;> linarith [h1.1, h1.2]
      · rintro (d | j) ⟨n, hc, -⟩
        · exact absurd hc.symm (hi d.1)
        · exact congrArg Sum.inr (Subtype.ext hc.symm)
    push Not at hi
    obtain ⟨d₀, rfl⟩ := hi
    obtain ⟨d₁, hd₁, hd₁'⟩ := exists_out o d₀
    obtain ⟨d, hd, hmin⟩ := (Finset.univ.filter fun d : P.Dart =>
        comp d = comp d₀ ∧ o.out d = true).exists_min_image
      (fun d => toIcoMod Real.two_pi_pos 0 (t - par d))
      ⟨d₁, by simp [(h.place_eq hd₁').1, hd₁]⟩
    obtain ⟨hdc, hdo⟩ : comp d = comp d₀ ∧ o.out d = true := by simpa using hd
    obtain ⟨hδ, hsδ, -⟩ := (h.step d hdo).choose_spec
    set r := toIcoMod Real.two_pi_pos 0 (t - par d) with hr
    have hrmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (t - par d)
    have hq := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (t - par d)
    rw [zsmul_eq_mul, ← hr] at hq
    rw [← hr] at hrmem
    have hlt : r < (h.step d hdo).choose := by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨hec, q, hq'⟩ := hsδ
      set e := P.opp (P.edge d)
      have hmod : toIcoMod Real.two_pi_pos 0 (t - par e) = r - (h.step d hdo).choose := by
        rw [toIcoMod_eq_iff]
        refine ⟨⟨by linarith, by linarith [hrmem.2]⟩,
          toIcoDiv Real.two_pi_pos 0 (t - par d) - q, ?_⟩
        simp only [e, (h.opp _).2, zsmul_eq_mul]
        push_cast
        linarith
      have he : comp e = comp d₀ ∧ o.out e = true :=
        ⟨by simp only [e, (h.opp _).1, hec, hdc], by simp [e, o.out_opp, o.out_edge, hdo]⟩
      have := hmin e (by simp [he])
      rw [hmod] at this
      linarith
    refine
      ⟨Sum.inl ⟨d, hdo⟩, ⟨-toIcoDiv Real.two_pi_pos 0 (t - par d), hdc.symm, ?_⟩, ?_⟩
    · simp only [Sum.elim_inl]
      push_cast
      constructor <;> linarith [hrmem.1]
    rintro (⟨e, heo⟩ | j) ⟨n, hc, h1, h2⟩
    swap
    · exact absurd hc (j.2 d₀)
    simp only [Sum.elim_inl] at hc h1 h2
    obtain ⟨-, -, hfree⟩ := (h.step d hdo).choose_spec
    obtain ⟨-, -, hfree'⟩ := (h.step e heo).choose_spec
    rcases lt_trichotomy (t + n * (2 * Real.pi) - par e) r with hlt' | heq | hgt
    · refine absurd ?_ (hfree (r - (t + n * (2 * Real.pi) - par e))
        ⟨by linarith, by linarith⟩ e)
      exact ⟨hc.symm.trans hdc.symm, toIcoDiv Real.two_pi_pos 0 (t - par d) + n,
        by push_cast; linarith⟩
    · exact congrArg Sum.inl (Subtype.ext (h.inj e d ⟨hc.symm.trans hdc.symm,
        toIcoDiv Real.two_pi_pos 0 (t - par d) + n, by push_cast; linarith⟩
        (heo.trans hdo.symm)))
    · refine absurd ?_ (hfree' (t + n * (2 * Real.pi) - par e - r)
        ⟨by linarith, by linarith [hrmem.1]⟩ d)
      exact ⟨hdc.trans hc, -(toIcoDiv Real.two_pi_pos 0 (t - par d) + n),
        by push_cast; linarith⟩
  Crossing := P.Crossing
  over c := (comp (P.overDart c), par (P.overDart c))
  under c := (comp (P.underDart c), par (P.underDart c))
  over_ne_under c hs := by
    rcases h.eq_or_eq_opp hs with he | he <;> revert he <;>
      cases hc : P.oddOver c <;> simp [overDart, underDart, hc, PD.opp] <;> decide
  over_eq_start c := by
    obtain ⟨e, he, hee⟩ := exists_out o (P.overDart c)
    exact ⟨Sum.inl ⟨e, he⟩, (h.place_eq hee).1.symm, 0, by simp [(h.place_eq hee).2]⟩
  under_eq_start c := by
    obtain ⟨e, he, hee⟩ := exists_out o (P.underDart c)
    exact ⟨Sum.inl ⟨e, he⟩, (h.place_eq hee).1.symm, 0, by simp [(h.place_eq hee).2]⟩
  branch_inj c c' := by
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    · rcases h.eq_or_eq_opp hs with he | he <;> exact congrArg Prod.fst he
    · rcases h.eq_or_eq_opp hs with he | he <;> exact congrArg Prod.fst he
    · rcases h.eq_or_eq_opp hs with he | he <;> obtain rfl : c = c' := congrArg Prod.fst he <;>
        revert he <;> cases hc : P.oddOver c <;> simp [overDart, underDart, hc, PD.opp] <;> decide
  positive c := (o.out (c, 0) == o.out (c, 1)) != P.oddOver c
  tree := ∅

/-- The places of two darts of one crossing are one node. -/
theorem sameNode_frame (h : IsCourse o comp par) (T : Finset h.frame.Arc) {d e : P.Dart}
    (he : d.1 = e.1) :
    ({ h.frame with tree := T } : Layout.Frame k).SameNode (comp d, par d) (comp e, par e) := by
  have hp : ∀ {a b : P.Dart}, (a = b ∨ a = P.opp b) →
      SamePoint (comp b, par b) (comp a, par a) := fun hab =>
    ⟨(h.place_eq hab).1.symm, 0, by simp [(h.place_eq hab).2]⟩
  rcases P.eq_overDart_or_underDart d with ⟨hd, -⟩ | ⟨hd, -⟩ <;>
    rcases P.eq_overDart_or_underDart e with ⟨he', -⟩ | ⟨he', -⟩ <;> rw [← he] at he'
  · exact Or.inl ((hp hd).trans (hp he').symm)
  · exact Or.inr ⟨d.1, Or.inl ⟨hp hd, hp he'⟩⟩
  · exact Or.inr ⟨d.1, Or.inr ⟨hp hd, hp he'⟩⟩
  · exact Or.inl ((hp hd).trans (hp he').symm)

/-- A point that follows the place of a leaving dart with no dart between is inside its arc. -/
theorem inArc_frame (h : IsCourse o comp par) {d : P.Dart} (hd : o.out d = true) {i : Fin k}
    {a s : ℝ} (ha : SameParam (comp d) i (par d) a) (has : a < s)
    (hfree : ∀ u ∈ Ioc a s, ∀ e, ¬ SameParam (comp e) i (par e) u) :
    h.frame.InArc (Sum.inl ⟨d, hd⟩) (i, s) := by
  obtain ⟨hδ, hsδ, -⟩ := (h.step d hd).choose_spec
  have hlt : s - a < (h.step d hd).choose := by
    by_contra hle
    rw [not_lt] at hle
    exact hfree (a + (h.step d hd).choose) ⟨by linarith, by linarith⟩ _
      (hsδ.trans (ha.add_right _))
  obtain ⟨hc, n, hn⟩ := ha
  refine ⟨hc.symm, n, ?_, ?_⟩ <;> simp only [frame, Sum.elim_inl] <;> linarith

/-- A diagram with the crossings of the code, whose other double points avoid the prohibited
parameters, is a projection of the frame. -/
theorem isProjection (h : IsCourse o comp par) (T : Finset h.frame.Arc) {D : PlaneDiagram k}
    {σ : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i))
    {comp' : P.Dart → Fin k} {par' : P.Dart → ℝ}
    (hplace : ∀ d, SameParam (σ (comp d)) (comp' d) (φ (comp d) (par d)) (par' d))
    (hmeet : ∀ c, D (comp' (c, 0)) (par' (c, 0)) = D (comp' (c, 1)) (par' (c, 1)) ∧
      ¬ SameParam (comp' (c, 0)) (comp' (c, 1)) (par' (c, 0)) (par' (c, 1)))
    (hsign : ∀ c, o.out (c, 0) = o.out (c, 1) ↔ 0 < planeDet
      (deriv (D (comp' (c, 0))) (par' (c, 0))) (deriv (D (comp' (c, 1))) (par' (c, 1))))
    {η : ℝ} (hη : ({ h.frame with tree := T } : Layout.Frame k).IsMargin η)
    (hother : ∀ x y : CirclePoint k,
      D (σ x.1) (φ x.1 x.2) = D (σ y.1) (φ y.1 y.2) → ¬ SamePoint x y →
        ¬ h.frame.IsPair x y → ¬ ({ h.frame with tree := T } : Layout.Frame k).Prohibited η x) :
    Layout.IsProjection { h.frame with tree := T } η fun i t => D (σ i) (φ i t) := by
  have hderiv : ∀ i t, deriv (fun t => D (σ i) (φ i t)) t =
      deriv (φ i) t • deriv (D (σ i)) (φ i t) := fun i t =>
    ((((D.contDiff (σ i)).differentiable (by simp) _).hasDerivAt).scomp t
      ((hφ i).1.differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨hη, fun i => (D.contDiff _).comp (hφ i).1, fun i t => ?_, fun c => ?_, fun c => ?_,
    fun x _ => ?_, fun x y hx e => ?_⟩
  · show D (σ i) (φ i (t + 2 * Real.pi)) = _
    rw [(hφ i).2.1]
    exact D.periodic _ _
  · show D (σ (comp (P.overDart c))) (φ (comp (P.overDart c)) (par (P.overDart c))) =
      D (σ (comp (P.underDart c))) (φ (comp (P.underDart c)) (par (P.underDart c)))
    rw [D.apply_eq_of_sameParam (hplace _), D.apply_eq_of_sameParam (hplace _)]
    cases hc : P.oddOver c <;>
      simp only [overDart, underDart, hc, if_true, if_false, Bool.false_eq_true]
    · exact (hmeet c).1
    · exact (hmeet c).1.symm
  · show planeDet (deriv (fun t => D (σ (comp (P.overDart c))) (φ (comp (P.overDart c)) t))
        (par (P.overDart c)))
      (deriv (fun t => D (σ (comp (P.underDart c))) (φ (comp (P.underDart c)) t))
        (par (P.underDart c))) ≠ 0 ∧
      (((o.out (c, 0) == o.out (c, 1)) != P.oddOver c) = true ↔
        0 < planeDet (deriv (fun t => D (σ (comp (P.overDart c))) (φ (comp (P.overDart c)) t))
          (par (P.overDart c)))
        (deriv (fun t => D (σ (comp (P.underDart c))) (φ (comp (P.underDart c)) t))
          (par (P.underDart c))))
    rw [hderiv, hderiv, D.deriv_eq_of_sameParam (hplace _),
      D.deriv_eq_of_sameParam (hplace _)]
    set u := deriv (φ (comp (P.overDart c))) (par (P.overDart c))
    set v := deriv (φ (comp (P.underDart c))) (par (P.underDart c))
    have hu : 0 < u := (hφ _).2.2 _
    have hv : 0 < v := (hφ _).2.2 _
    have huv : 0 < u * v := mul_pos hu hv
    have hlin : ∀ a b : EuclideanSpace ℝ (Fin 2),
        planeDet (u • a) (v • b) = u * v * planeDet a b := fun a b => by
      simp [planeDet]
      ring
    rw [hlin, mul_ne_zero_iff, mul_pos_iff_of_pos_left huv]
    have hne := D.planeDet_deriv_ne_zero (hmeet c).1 (hmeet c).2
    have hs := hsign c
    cases hc : P.oddOver c <;>
      simp only [overDart, underDart, hc, if_true, if_false, Bool.false_eq_true]
    · refine ⟨⟨huv.ne', hne⟩, ?_⟩
      simp [← hs]
    · rw [planeDet_swap]
      refine ⟨⟨huv.ne', neg_ne_zero.2 hne⟩, ?_⟩
      rw [neg_pos]
      constructor
      · intro h1
        refine lt_of_le_of_ne (not_lt.1 fun h2 => ?_) hne
        simp [hs.2 h2] at h1
      · intro h1
        simpa using fun h2 => (hs.1 h2).not_gt h1
  · rw [hderiv]
    exact smul_ne_zero ((hφ _).2.2 _).ne' (D.deriv_ne_zero _ _)
  · by_contra hne
    push Not at hne
    exact hother x y e hne.1 hne.2 hx

/-- **A diagram with the crossings of the code is a layout of the frame**, and lifts to a link
isotopic, with the numbers of the components, to the renumbered link of which it is the
projection. -/
theorem exists_layout (h : IsCourse o comp par) (T : Finset h.frame.Arc) {D : PlaneDiagram k}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : D.IsProjectionOf L) {σ : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i)) {comp' : P.Dart → Fin k} {par' : P.Dart → ℝ}
    (hplace : ∀ d, SameParam (σ (comp d)) (comp' d) (φ (comp d) (par d)) (par' d))
    (hmeet : ∀ c, D (comp' (c, 0)) (par' (c, 0)) = D (comp' (c, 1)) (par' (c, 1)) ∧
      ¬ SameParam (comp' (c, 0)) (comp' (c, 1)) (par' (c, 0)) (par' (c, 1)))
    (hover : ∀ c, P.oddOver c = true ↔ D.IsOver (comp' (c, 1)) (par' (c, 1)))
    (hsign : ∀ c, o.out (c, 0) = o.out (c, 1) ↔ 0 < planeDet
      (deriv (D (comp' (c, 0))) (par' (c, 0))) (deriv (D (comp' (c, 1))) (par' (c, 1))))
    {η : ℝ} (hη : ({ h.frame with tree := T } : Layout.Frame k).IsMargin η)
    {rank : h.frame.Arc → ℕ}
    (hother : ∀ x y : CirclePoint k,
      D (σ x.1) (φ x.1 x.2) = D (σ y.1) (φ y.1 y.2) → ¬ SamePoint x y →
        ¬ h.frame.IsPair x y →
          ¬ ({ h.frame with tree := T } : Layout.Frame k).Prohibited η x ∧
          ∃ a b, a ≠ b ∧ h.frame.InArc a x ∧ h.frame.InArc b y ∧ rank a ≠ rank b ∧
            (rank a < rank b ↔ D.IsOver (σ y.1) (φ y.1 y.2))) :
    ∃ (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin k → ℝ → ℝ),
      Layout.IsLayout { h.frame with tree := T } η rank p z ∧
        ∃ hs : IsSpatial p z, hs.link.IsotopicB (L.reindex σ) := by
  classical
  set F : Layout.Frame k := { h.frame with tree := T }
  let p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t => D (σ i) (φ i t)
  let z : Fin k → ℝ → ℝ := fun i t => L (σ i) (φ i t) 2
  have hsame : ∀ {i j : Fin k} {s t : ℝ},
      SameParam (σ i) (σ j) (φ i s) (φ j t) → SameParam i j s t := by
    intro i j s t hst
    obtain rfl := σ.injective hst.1
    exact (sameParam_reparam_iff hφ).1 ⟨rfl, hst.2⟩
  have hz : ∀ i, ContDiff ℝ ∞ (z i) := fun i =>
    contDiff_euclidean.1 ((L.contMDiff (σ i)).contDiff.comp (hφ i).1) 2
  have hzper : ∀ i, Function.Periodic (z i) (2 * Real.pi) := fun i t => by
    show L (σ i) (φ i (t + 2 * Real.pi)) 2 = _
    rw [(hφ i).2.1, L.periodic (σ i) (φ i t)]
  have hderiv : ∀ i t, deriv (p i) t = deriv (φ i) t • deriv (D (σ i)) (φ i t) := fun i t =>
    ((((D.contDiff (σ i)).differentiable (by simp) _).hasDerivAt).scomp t
      ((hφ i).1.differentiable (by simp) t).hasDerivAt).deriv
  -- the branches of a crossing
  have hbranch : ∀ c,
      D (σ (comp (P.overDart c))) (φ (comp (P.overDart c)) (par (P.overDart c))) =
        D (σ (comp (P.underDart c))) (φ (comp (P.underDart c)) (par (P.underDart c))) ∧
      ¬ SameParam (σ (comp (P.overDart c))) (σ (comp (P.underDart c)))
        (φ (comp (P.overDart c)) (par (P.overDart c)))
        (φ (comp (P.underDart c)) (par (P.underDart c))) ∧
      D.IsOver (σ (comp (P.overDart c))) (φ (comp (P.overDart c)) (par (P.overDart c))) := by
    intro c
    obtain ⟨hm, hn⟩ := hmeet c
    rw [D.apply_eq_of_sameParam (hplace _), D.apply_eq_of_sameParam (hplace _),
      D.over_iff_of_sameParam (hplace _)]
    refine ⟨?_, fun hs => ?_, ?_⟩
    · cases hc : P.oddOver c <;>
        simp only [overDart, underDart, hc, if_true, if_false, Bool.false_eq_true]
      · exact hm
      · exact hm.symm
    · cases hc : P.oddOver c <;>
        simp only [overDart, underDart, hc, if_true, if_false, Bool.false_eq_true] at hs
      · exact hn ((hplace _).symm.trans (hs.trans (hplace _)))
      · exact hn ((hplace _).symm.trans (hs.symm.trans (hplace _)))
    · cases hc : P.oddOver c <;>
        simp only [overDart, hc, if_true, if_false, Bool.false_eq_true]
      · rw [D.isOver_xor hm hn, ← hover c, hc]
        simp
      · exact (hover c).1 hc
  have hheight : ∀ x y : CirclePoint k, p x.1 x.2 = p y.1 y.2 → ¬ SamePoint x y →
      (D.IsOver (σ x.1) (φ x.1 x.2) ↔ z y.1 y.2 < z x.1 x.2) := fun x y e hne =>
    hD.2 _ _ _ _ e fun hs => hne (hsame hs)
  have hlayout : Layout.IsLayout F η rank p z :=
    { toIsProjection := h.isProjection T hφ hplace hmeet hsign hη
        fun x y e hne hp => (hother x y e hne hp).1
      contDiff_height := hz
      periodic_height := hzper
      over_higher := fun c => by
        obtain ⟨h1, h2, h3⟩ := hbranch c
        exact (hD.2 _ _ _ _ h1 h2).1 h3
      immersed_all := fun i t => by
        rw [hderiv]
        exact smul_ne_zero ((hφ _).2.2 _).ne' (D.deriv_ne_zero _ _)
      embedded := fun e x y hx hy hxy => by
        by_contra hne
        by_cases hp : h.frame.IsPair x y
        · exact (Layout.Frame.IsPair.isNode hp).not_inArc e hx
        obtain ⟨-, a, b, hab, ha, hb, -⟩ := hother x y hxy hne hp
        exact hab ((ha.unique hx).trans (hy.unique hb))
      stacked := fun e e' x y _ _ hx hy hxy hee => by
        have hne : ¬ SamePoint x y := fun hs => hee ((hx.congr hs.symm).unique hy)
        have hp : ¬ h.frame.IsPair x y := fun hp =>
          (Layout.Frame.IsPair.isNode hp).not_inArc e hx
        obtain ⟨-, a, b, -, ha, hb, hne', hord⟩ := hother x y hxy hne hp
        obtain rfl : a = e := ha.unique hx
        obtain rfl : b = e' := hb.unique hy
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact Or.inl ⟨hlt, (hheight y x hxy.symm fun hs => hne hs.symm).1 (hord.1 hlt)⟩
        · refine Or.inr ⟨hgt, (hheight x y hxy hne).1 ?_⟩
          exact (D.isOver_xor hxy fun hs => hne (hsame hs)).2 fun ho =>
            (lt_asymm hgt) (hord.2 ho) }
  refine ⟨p, z, hlayout, hlayout.isSpatial, ?_⟩
  have hlink : hlayout.isSpatial.link = (L.reindex σ).reparam φ (fun i => (hφ i).1)
      (fun i => (hφ i).2.2) (fun i => (hφ i).2.1) := by
    ext i t j
    rw [IsSpatial.link_apply, Knot.Link.reparam_apply, Knot.Link.reindex_apply]
    simp only [p, z, hD.1]
    fin_cases j <;> simp [spacePoint, vertProj]
  rw [hlink]
  exact (Knot.Link.isotopic_reparam _ φ _ _ _).symm

/-- Points over one crossing of the code are one node. -/
theorem sameNode_of_crossing (h : IsCourse o comp par) {σ : Equiv.Perm (Fin k)}
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i)) {comp' : P.Dart → Fin k}
    {par' : P.Dart → ℝ}
    (hplace : ∀ d, SameParam (σ (comp d)) (comp' d) (φ (comp d) (par d)) (par' d))
    {x y : CirclePoint k} {d e : P.Dart} (hde : d.1 = e.1)
    (hx : SameParam (σ x.1) (comp' d) (φ x.1 x.2) (par' d))
    (hy : SameParam (σ y.1) (comp' e) (φ y.1 y.2) (par' e)) : h.frame.SameNode x y := by
  have hpull : ∀ {u : CirclePoint k} {d : P.Dart},
      SameParam (σ u.1) (comp' d) (φ u.1 u.2) (par' d) → SamePoint u (comp d, par d) := by
    intro u d hu
    obtain ⟨hc, q, hq⟩ := hu.trans (hplace d).symm
    exact (sameParam_reparam_iff hφ).1 ⟨σ.injective hc, q, hq⟩
  exact (Layout.Frame.SameNode.trans (Or.inl (hpull hx)) (h.sameNode_frame ∅ hde)).trans
    (Or.inl (hpull hy).symm)

/-- A double point of a marked diagram of the code, pulled back, is a crossing of the frame. -/
theorem isPair_of_doublePoint (h : IsCourse o comp par) {D : PlaneDiagram k}
    {comp' : P.Dart → Fin k} {par' : P.Dart → ℝ} (hm : P.IsMarking o D comp' par')
    {σ : Equiv.Perm (Fin k)} {φ : Fin k → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i))
    (hplace : ∀ d, SameParam (σ (comp d)) (comp' d) (φ (comp d) (par d)) (par' d))
    {x y : CirclePoint k} (e : D (σ x.1) (φ x.1 x.2) = D (σ y.1) (φ y.1 y.2))
    (hne : ¬ SamePoint x y) : h.frame.IsPair x y := by
  have hne' : ¬ SameParam (σ x.1) (σ y.1) (φ x.1 x.2) (φ y.1 y.2) := fun hs =>
    hne ((sameParam_reparam_iff hφ).1 ⟨σ.injective hs.1, hs.2⟩)
  have hxcr : D (σ x.1) (φ x.1 x.2) ∈ D.crossings := ⟨_, _, _, _, rfl, e.symm, hne'⟩
  obtain ⟨dx, ⟨hdx, -⟩, -⟩ := hm.existsUnique_dart hxcr true
  obtain ⟨dy, ⟨hdy, -⟩, -⟩ := hm.existsUnique_dart (e ▸ hxcr) true
  refine (h.sameNode_of_crossing hφ hplace ?_ hdx.symm hdy.symm).resolve_left hne
  rw [hm.fst_eq_iff, D.apply_eq_of_sameParam hdx, D.apply_eq_of_sameParam hdy, e]

end IsCourse

/-- **Two diagrams of one oriented code are layouts of one frame**, with a spanning forest, over
links equivalent to the given ones. -/
theorem exists_layouts_of_isDiagramOf {P : PD} {o : P.Orientation}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : P.IsDiagramOf o L) (hL' : P.IsDiagramOf o L') :
    ∃ (F : Layout.Frame k) (η : ℝ) (rank : F.Arc → ℕ)
      (p : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin k → ℝ → ℝ)
      (q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (w : Fin k → ℝ → ℝ),
      F.IsForest ∧ F.IsSpanning ∧ Layout.IsLayout F η rank p z ∧
        Layout.IsLayout F η rank q w ∧
        (∃ hp : IsSpatial p z, hp.link.Equivalent L) ∧
          ∃ hq : IsSpatial q w, hq.link.Equivalent L' := by
  obtain ⟨D, ⟨comp, par, hm⟩, L₁, hL₁, hD⟩ := hL
  obtain ⟨D', ⟨comp', par', hm'⟩, L₂, hL₂, hD'⟩ := hL'
  obtain ⟨σ, φ, hφ, hplace⟩ := hm.isCourse.exists_reparam hm'.isCourse
  obtain ⟨T, -, hT, hT'⟩ := hm.isCourse.frame.exists_forest_avoiding ∅ (fun e he => he.elim)
  obtain ⟨η, hη⟩ := ({ hm.isCourse.frame with tree := T } :
    Layout.Frame k).eventually_isMargin.exists
  obtain ⟨p, z, hp, hs, hpe⟩ := hm.isCourse.exists_layout T hD (σ := 1) (φ := fun _ => id)
    (fun _ => isCircleReparam_id) (fun d => ⟨rfl, 0, by simp⟩) hm.2.1 hm.2.2.1 hm.2.2.2.1 hη
    (rank := fun _ => 0) fun x y e hne hpair => absurd
      (hm.isCourse.isPair_of_doublePoint hm (σ := 1) (φ := fun _ => id)
        (fun _ => isCircleReparam_id) (fun d => ⟨rfl, 0, by simp⟩) e hne) hpair
  obtain ⟨q, w, hq, hs', hqe⟩ := hm.isCourse.exists_layout T hD' hφ hplace hm'.2.1 hm'.2.2.1
    hm'.2.2.2.1 hη (rank := fun _ => 0) fun x y e hne hpair => absurd
      (hm.isCourse.isPair_of_doublePoint hm' hφ hplace e hne) hpair
  exact ⟨_, η, fun _ => 0, p, z, q, w, hT, hT', hp, hq,
    ⟨hs, hpe.equivalent.trans hL₁.equivalent.symm⟩, hs',
    (hqe.equivalent.trans (Knot.Link.equivalent_reindex L₂ σ).symm).trans hL₂.equivalent.symm⟩

end PD

end Diagram
