/-
The plane picture of a second Reidemeister move between frames.
-/
import Canon.Bridge.Proofs.Knot.Movie.IsotopyPlane
import Canon.Bridge.Proofs.Knot.Movie.RestOutside
import Canon.Lemmas.BarNatan.FrameRecord
import Canon.Lemmas.Diagram.BigonSigns
import Canon.Lemmas.Diagram.PlaneArcCrossings
import Canon.Lemmas.Diagram.Raw.Drawing.BigonChange
import Canon.Lemmas.Jordan.Eilenberg

/-!
# The picture of a second move

A Reidemeister step that lowers the number of crossings by two is a bigon removed in a closed
round disc.  The two diagrams, read in the complex plane, are then related by
`Diagram.RawPD.ComplexDrawing.BigonChange`, the curves being matched as the trace matches the
components, and the step relates exactly the darts that sit outside the disc at equal parameters.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_bigonChange_of_isReidemeisterStep`.
-/

open Set Function Filter Diagram ComplexCurve
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}

/-- Darts at one parameter point that are directed alike are equal. -/
private theorem eq_of_sameParam_of_out_eq {d e : P.Dart}
    (h : SameParam (A.comp d) (A.comp e) (A.par d) (A.par e)) (ho : o.out d = o.out e) : d = e := by
  by_cases hd : o.out d = true
  · exact A.eq_of_sameParam d e hd (ho ▸ hd) h
  · have key : P.opp d = P.opp e := A.eq_of_sameParam _ _
      (by rw [o.out_opp]; simpa using hd) (by rw [o.out_opp, ← ho]; simpa using hd)
      (by rwa [A.comp_opp, A.comp_opp, A.par_opp, A.par_opp])
    exact Prod.ext (congrArg Prod.fst key :) (add_right_cancel (congrArg Prod.snd key :))

/-- An arc is at least as long as a stretch of simple points from its dart. -/
private theorem le_len_of_simple {d : P.Dart} {δ : ℝ}
    (h : ∀ θ ∈ Ioo 0 δ, A.IsSimple (A.comp d) (A.par d + o.sgn d * θ)) : δ ≤ A.len d := by
  by_contra hlt
  have h1 := A.sameParam_arc d (A.len d)
  rw [sub_self, mul_zero, add_zero] at h1
  exact A.not_isSimple_par _ ((h _ ⟨A.len_pos d, not_le.1 hlt⟩).of_sameParam h1.symm)

/-- The arc of a dart ends at the first dart behind a stretch of simple points. -/
private theorem edge_eq_of_simple {d e : P.Dart} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ θ ∈ Ioo 0 δ, A.IsSimple (A.comp d) (A.par d + o.sgn d * θ))
    (he : SameParam (A.comp e) (A.comp d) (A.par e) (A.par d + o.sgn d * δ))
    (ho : o.out e = !o.out d) : A.len d = δ ∧ P.edge d = e := by
  rcases (le_len_of_simple h).lt_or_eq with hlt | heq
  · exact absurd ((A.isSimple_arc d ⟨hδ, hlt⟩).of_sameParam he) (A.not_isSimple_par e)
  · refine ⟨heq.symm, eq_of_sameParam_of_out_eq (A := A) ?_ (by rw [o.out_edge, ho])⟩
    have h1 := A.sameParam_arc d (A.len d)
    rw [sub_self, mul_zero, add_zero] at h1
    exact h1.symm.trans (heq ▸ he.symm)

/-- An arc that reaches a point off a set over simple points has an inner point off the set. -/
private theorem exists_arcPoint_notMem_of_simple {d : P.Dart} {δ : ℝ} {K : Set ℂ} (hδ : 0 < δ)
    (h : ∀ θ ∈ Ioc 0 δ, A.IsSimple (A.comp d) (A.par d + o.sgn d * θ))
    (hK : A.arcPoint d δ ∉ K) : ∃ θ ∈ Ioo 0 (A.len d), A.arcPoint d θ ∉ K := by
  refine ⟨δ, ⟨hδ, lt_of_le_of_ne (le_len_of_simple fun θ hθ => h θ ⟨hθ.1, hθ.2.le⟩)
    fun he => ?_⟩, hK⟩
  have h1 := A.sameParam_arc d δ
  rw [← he, sub_self, mul_zero, add_zero] at h1
  exact A.not_isSimple_par _ ((h δ ⟨hδ, le_rfl⟩).of_sameParam h1.symm)

/-- An arc that starts off a closed set has an inner point off the set. -/
private theorem exists_arcPoint_notMem_of_point {d : P.Dart} {K : Set ℂ} (hK : IsClosed K)
    (h : A.point d ∉ K) : ∃ θ ∈ Ioo 0 (A.len d), A.arcPoint d θ ∉ K := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hK.isOpen_compl.preimage (A.continuous_arcPoint d)) 0
    (show A.arcPoint d 0 ∈ Kᶜ by rw [arcPoint_zero]; exact h)
  have hl := A.len_pos d
  refine ⟨min (ε / 2) (A.len d / 2), ⟨lt_min (half_pos hε) (half_pos hl),
    (min_le_right _ _).trans_lt (half_lt_self hl)⟩, hb ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos (lt_min (half_pos hε) (half_pos hl))]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- Two darts of different strands of a crossing are next to one another, in the order that the
sign of their directions tells. -/
private theorem eq_rot_or_eq_rot {d e : P.Dart} (h1 : e.1 = d.1) (hne : e ≠ d)
    (hno : e ≠ P.opp d) :
    e = P.rot d ∧ 0 < cross (A.dir d) (A.dir e) ∨
      d = P.rot e ∧ cross (A.dir d) (A.dir e) < 0 := by
  have key : ∀ a b : ZMod 4, b ≠ a → b ≠ a + 2 → b = a + 1 ∨ a = b + 1 := by decide
  rcases key d.2 e.2 (fun h2 => hne (Prod.ext h1 h2)) (fun h2 => hno (Prod.ext h1 h2)) with h2 | h2
  · obtain rfl : e = P.rot d := Prod.ext h1 h2
    exact Or.inl ⟨rfl, A.cross_dir_pos d⟩
  · obtain rfl : d = P.rot e := Prod.ext h1.symm h2
    exact Or.inr ⟨rfl, by rw [cross_swap]; exact neg_lt_zero.2 (A.cross_dir_pos e)⟩

end Diagram.RawPD.ComplexDrawing

namespace BarNatan.OrientedTangleDiagram

/-- The complex picture of a round disc. -/
private theorem planeToComplex_mem_closedBall {x c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    planeToComplex x ∈ Metric.closedBall (planeToComplex c) r ↔ x ∈ Metric.closedBall c r := by
  simp [dist_eq_norm, ← map_sub, norm_planeToComplex]

/-- A shift along one curve keeps two parameters the same. -/
private theorem sameParam_add {n : ℕ} {i j : Fin n} {s t : ℝ} (h : SameParam i j s t) (δ : ℝ) :
    SameParam i j (s + δ) (t + δ) := by
  obtain ⟨h1, m, hm⟩ := h
  exact ⟨h1, m, by linarith⟩

/-- The parameters of one curve on an arc form a closed set. -/
private theorem isClosed_setOf_onArc {n : ℕ} (i : Fin n) (a b : ℝ) (l : Fin n) :
    IsClosed {u | PlaneDiagram.OnArc i a b l u} := by
  by_cases hl : l = i
  · simpa [PlaneDiagram.OnArc, hl] using PlaneDiagram.isClosed_setOf_exists_add_mem_Icc a b
  · simp [PlaneDiagram.OnArc, hl]

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}

private theorem comp_eq (d : X.toCode.1.toRaw.Dart) : F.complexDrawing.comp d = F.comp d :=
  congrFun F.complexDrawing_comp d

private theorem par_eq (d : X.toCode.1.toRaw.Dart) : F.complexDrawing.par d = F.par d :=
  congrFun F.complexDrawing_par d

private theorem point_eq (d : X.toCode.1.toRaw.Dart) :
    F.complexDrawing.point d = planeToComplex (F.dartPoint d) := by
  rw [RawPD.ComplexDrawing.point, F.complexDrawing_curve, comp_eq, par_eq]
  rfl

private theorem velocity_eq (i : Fin F.n) (t : ℝ) :
    F.complexDrawing.velocity i t = planeToComplex (deriv (F.diagram i) t) :=
  (F.complexDrawing.hasDerivAt i t).unique
    ((planeToComplex.hasFDerivAt.comp_hasDerivAt t
      ((F.diagram.contDiff i).differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall (F.complexDrawing_curve i)))

private theorem dir_eq {d : X.toCode.1.toRaw.Dart} {i : Fin F.n} {t : ℝ}
    (hd : SameParam (F.comp d) i (F.par d) t) :
    F.complexDrawing.dir d =
      (X.toCode.2.toRaw.sgn d : ℂ) * planeToComplex (deriv (F.diagram i) t) := by
  rw [RawPD.ComplexDrawing.dir, velocity_eq, comp_eq, par_eq,
    F.diagram.deriv_eq_of_sameParam hd]

private theorem isSimple_of_notMem {i : Fin F.n} {t : ℝ}
    (h : F.diagram i t ∉ F.diagram.crossings) : F.complexDrawing.IsSimple i t := fun j s hjs => by
  rw [F.complexDrawing_curve, F.complexDrawing_curve] at hjs
  by_contra hne
  exact h (F.diagram.mem_crossings (planeToComplex_injective hjs).symm fun hs => hne hs.symm)

/-- Along an arc from a dart the curve is that of the branch at its parameter. -/
private theorem sameParam_of_dart {d : X.toCode.1.toRaw.Dart} {i : Fin F.n} {w : ℝ}
    (hd : SameParam (F.comp d) i (F.par d) w) (θ : ℝ) :
    SameParam (F.complexDrawing.comp d) i
      (F.complexDrawing.par d + X.toCode.2.toRaw.sgn d * θ) (w + X.toCode.2.toRaw.sgn d * θ) := by
  rw [comp_eq, par_eq]
  exact sameParam_add hd _

private theorem arcPoint_eq {d : X.toCode.1.toRaw.Dart} {i : Fin F.n} {w : ℝ}
    (hd : SameParam (F.comp d) i (F.par d) w) (θ : ℝ) :
    F.complexDrawing.arcPoint d θ =
      planeToComplex (F.diagram i (w + X.toCode.2.toRaw.sgn d * θ)) := by
  rw [RawPD.ComplexDrawing.arcPoint,
    F.complexDrawing.curve_eq_of_sameParam (sameParam_of_dart hd θ), F.complexDrawing_curve]

private theorem sameParam_opp {d : X.toCode.1.toRaw.Dart} {i : Fin F.n} {w : ℝ}
    (hd : SameParam (F.comp d) i (F.par d) w) :
    SameParam (F.comp (X.toCode.1.toRaw.opp d)) i (F.par (X.toCode.1.toRaw.opp d)) w := by
  rw [← comp_eq, ← par_eq, F.complexDrawing.comp_opp, F.complexDrawing.par_opp, comp_eq, par_eq]
  exact hd

/-- Every branch through a crossing has a dart in each of its two directions. -/
private theorem exists_dart {X : Σ P : PD, P.Orientation} (F : Knot.Frame X) {i j : Fin F.n}
    {θ τ : ℝ} (h : F.diagram i θ = F.diagram j τ) (hne : ¬ SameParam i j θ τ) (b : Bool) :
    ∃ d : X.1.Dart, SameParam (F.comp d) i (F.par d) θ ∧ X.2.out d = b := by
  obtain ⟨c, -, hc⟩ := F.isMarking.bijOn.surjOn (F.diagram.mem_crossings h hne)
  obtain ⟨d, hd⟩ : ∃ d, SameParam (F.comp d) i (F.par d) θ :=
    (F.sameParam_or_of_diagram_eq (c, 0) hc).elim (fun hd => ⟨_, hd⟩) fun hd => ⟨_, hd⟩
  by_cases hb : X.2.out d = b
  · exact ⟨d, hd, hb⟩
  · refine ⟨X.1.opp d, by rwa [F.isMarking.comp_opp, F.isMarking.par_opp], ?_⟩
    rw [X.2.out_opp]
    revert hb
    cases X.2.out d <;> cases b <;> simp

/-- A dart of a crossing in the disc whose branch runs from it to an end of its arc without a
further crossing has an inner point of its arc outside the disc. -/
private theorem exists_arcPoint_notMem_of_exit {i : Fin F.n} {α β w : ℝ}
    (hlen : β < α + 2 * π) {T : Set ℝ} (hT : IsClosed T) {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hK : ∀ u, F.diagram i u ∈ Metric.closedBall c r →
      (∃ k : ℤ, u + k * (2 * π) ∈ Icc α β) ∨ u ∈ T)
    (hα : α ∉ T) (hβ : β ∉ T) (hw : w ∈ Ioo α β) {d : X.toCode.1.toRaw.Dart}
    (hd : SameParam (F.comp d) i (F.par d) w)
    (hfree : ∀ v ∈ Icc α β, (if X.toCode.2.toRaw.out d = true then w < v else v < w) →
      F.diagram i v ∉ F.diagram.crossings) :
    ∃ θ ∈ Ioo 0 (F.complexDrawing.len d),
      F.complexDrawing.arcPoint d θ ∉ Metric.closedBall (planeToComplex c) r := by
  have hG : IsClosed ({v | F.diagram i v ∈ F.diagram.crossings} ∪ T) :=
    (F.diagram.finite_crossings.isClosed.preimage (F.diagram.contDiff i).continuous).union hT
  have hαβ : α ≤ β := (hw.1.trans hw.2).le
  by_cases ho : X.toCode.2.toRaw.out d = true
  · simp only [ho, if_true] at hfree
    obtain ⟨u, hu, hfu, hoff⟩ := PlaneDiagram.exists_gt_forall_notMem hlen hG (β := β)
      (fun hm => hm.elim (hfree β (right_mem_Icc.2 hαβ) hw.2) hβ)
    refine RawPD.ComplexDrawing.exists_arcPoint_notMem_of_simple (δ := u - w)
      (by linarith [hw.2]) (fun θ hθ => ?_) ?_
    · refine (isSimple_of_notMem ?_).of_sameParam (sameParam_of_dart hd θ)
      rw [X.toCode.2.toRaw.sgn_of_out ho, one_mul]
      rcases le_or_gt (w + θ) β with hv | hv
      · exact hfree _ ⟨by linarith [hw.1, hθ.1], hv⟩ (by linarith [hθ.1])
      · exact fun hm => hfu _ ⟨hv, by linarith [hθ.2]⟩ (Or.inl hm)
    · rw [arcPoint_eq hd, planeToComplex_mem_closedBall, X.toCode.2.toRaw.sgn_of_out ho, one_mul,
        add_sub_cancel]
      exact fun hm => (hK u hm).elim hoff fun h => hfu u ⟨hu, le_rfl⟩ (Or.inr h)
  · simp only [Bool.not_eq_true] at ho
    simp only [ho, Bool.false_eq_true, if_false] at hfree
    obtain ⟨u, hu, hfu, hoff⟩ := PlaneDiagram.exists_lt_forall_notMem hlen hG (α := α)
      (fun hm => hm.elim (hfree α (left_mem_Icc.2 hαβ) hw.1) hα)
    have hs : X.toCode.2.toRaw.sgn d = -1 := X.toCode.2.toRaw.sgn_of_not_out (by simp [ho])
    refine RawPD.ComplexDrawing.exists_arcPoint_notMem_of_simple (δ := w - u)
      (by linarith [hw.1]) (fun θ hθ => ?_) ?_
    · refine (isSimple_of_notMem ?_).of_sameParam (sameParam_of_dart hd θ)
      rw [hs, neg_one_mul, ← sub_eq_add_neg]
      rcases le_or_gt α (w - θ) with hv | hv
      · exact hfree _ ⟨hv, by linarith [hw.2, hθ.1]⟩ (by linarith [hθ.1])
      · exact fun hm => hfu _ ⟨by linarith [hθ.2], hv⟩ (Or.inl hm)
    · rw [arcPoint_eq hd, planeToComplex_mem_closedBall, hs,
        show w + (-1) * (w - u) = u by ring]
      exact fun hm => (hK u hm).elim hoff fun h => hfu u ⟨le_rfl, hu⟩ (Or.inr h)

section Bigon

variable {D : PlaneDiagram F.n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin F.n}
  {a b a' b' : ℝ} {p q : ℝ × ℝ} (h : D.AddsBigon F.diagram c r i j a b a' b' p q)
include h

/-- Only the two arcs of the move lie over the disc. -/
private theorem onArc_of_mem_closedBall {l : Fin F.n} {u : ℝ}
    (hu : F.diagram l u ∈ Metric.closedBall c r) :
    PlaneDiagram.OnArc i a b l u ∨ PlaneDiagram.OnArc j a' b' l u := (h.1.2.2.1 l u).1 hu

/-- No point of the circles is on both arcs of the move. -/
private theorem not_onArc_of_onArc {l : Fin F.n} {u : ℝ} (hi : PlaneDiagram.OnArc i a b l u) :
    ¬ PlaneDiagram.OnArc j a' b' l u := fun hj => by
  obtain ⟨v, hv, hsv⟩ := hi.exists_sameParam
  obtain ⟨v', hv', hsv'⟩ := hj.exists_sameParam
  exact h.not_sameParam hv hv' (hsv.symm.trans hsv')

/-- The two sides of the bigon, from their ends at the first crossing: `x` on the upper arc and
`y` on the lower. -/
private theorem exists_sides : ∃ x y : X.toCode.1.toRaw.Dart,
    SameParam (F.comp x) i (F.par x) p.1 ∧ X.toCode.2.toRaw.out x = true ∧
    SameParam (F.comp y) j (F.par y) p.2 ∧ X.toCode.2.toRaw.out y = decide (p.2 < q.2) ∧
    SameParam (F.comp (X.toCode.1.toRaw.edge x)) i (F.par (X.toCode.1.toRaw.edge x)) q.1 ∧
    SameParam (F.comp (X.toCode.1.toRaw.edge y)) j (F.par (X.toCode.1.toRaw.edge y)) q.2 ∧
    (∀ d ∈ ({x, y} : Set X.toCode.1.toRaw.Dart), F.complexDrawing.edgeSet d ⊆
      Metric.closedBall (planeToComplex c) r) := by
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  have hlt := h.fst_lt
  have dart : ∀ {l m : Fin F.n} {u v : ℝ}, F.diagram l u = F.diagram m v →
      ¬ SameParam l m u v → ∀ b, ∃ d : X.toCode.1.toRaw.Dart,
        SameParam (F.comp d) l (F.par d) u ∧ X.toCode.2.toRaw.out d = b :=
    fun h₁ h₂ b => exists_dart F h₁ h₂ b
  obtain ⟨x, hx, hxo⟩ := dart hp.2.2 (h.not_sameParam hp.1 hp.2.1) true
  obtain ⟨x', hx', hxo'⟩ := dart hq.2.2 (h.not_sameParam hq.1 hq.2.1) false
  obtain ⟨y, hy, hyo⟩ := dart hp.2.2.symm
    (fun e => h.not_sameParam hp.1 hp.2.1 e.symm) (decide (p.2 < q.2))
  obtain ⟨y', hy', hyo'⟩ := dart hq.2.2.symm
    (fun e => h.not_sameParam hq.1 hq.2.1 e.symm) (!decide (p.2 < q.2))
  have hsx : X.toCode.2.toRaw.sgn x = 1 := X.toCode.2.toRaw.sgn_of_out hxo
  -- the stretch of the upper arc
  have ex := RawPD.ComplexDrawing.edge_eq_of_simple (A := F.complexDrawing) (d := x) (e := x')
    (sub_pos.2 hlt) (fun θ hθ => (isSimple_of_notMem (h.notMem_crossings_fst
      ⟨by linarith [hp.1.1, hθ.1], by linarith [hq.1.2, hθ.2]⟩
      (by linarith [hθ.1] : p.1 < p.1 + θ).ne' (by linarith [hθ.2] : p.1 + θ < q.1).ne)
        ).of_sameParam (by simpa [hsx] using sameParam_of_dart hx θ))
    (by
      have h1 := sameParam_of_dart hx (q.1 - p.1)
      rw [hsx, one_mul, add_sub_cancel] at h1
      rw [comp_eq, par_eq, hsx, one_mul]
      exact hx'.trans h1.symm)
    (by rw [hxo', hxo, Bool.not_true])
  -- the stretch of the lower arc
  obtain ⟨δ, hδ, hend, hmid⟩ : ∃ δ > 0, p.2 + X.toCode.2.toRaw.sgn y * δ = q.2 ∧
      ∀ θ ∈ Icc 0 δ, p.2 + X.toCode.2.toRaw.sgn y * θ ∈ Icc a' b' ∧
        (0 < θ → θ < δ → p.2 + X.toCode.2.toRaw.sgn y * θ ≠ p.2 ∧
          p.2 + X.toCode.2.toRaw.sgn y * θ ≠ q.2) := by
    rcases lt_or_gt_of_ne h.snd_ne with h2 | h2
    · have hs : X.toCode.2.toRaw.sgn y = 1 :=
        X.toCode.2.toRaw.sgn_of_out (hyo.trans (decide_eq_true h2))
      refine ⟨q.2 - p.2, sub_pos.2 h2, by rw [hs]; ring, fun θ hθ => ?_⟩
      rw [hs, one_mul]
      exact ⟨⟨by linarith [hp.2.1.1, hθ.1], by linarith [hq.2.1.2, hθ.2]⟩,
        fun h0 h1 => ⟨(by linarith : p.2 < p.2 + θ).ne', (by linarith : p.2 + θ < q.2).ne⟩⟩
    · have hs : X.toCode.2.toRaw.sgn y = -1 := X.toCode.2.toRaw.sgn_of_not_out (by
        rw [hyo]; simpa using h2.le)
      refine ⟨p.2 - q.2, sub_pos.2 h2, by rw [hs]; ring, fun θ hθ => ?_⟩
      rw [hs, neg_one_mul, ← sub_eq_add_neg]
      exact ⟨⟨by linarith [hq.2.1.1, hθ.2], by linarith [hp.2.1.2, hθ.1]⟩,
        fun h0 h1 => ⟨(by linarith : p.2 - θ < p.2).ne, (by linarith : q.2 < p.2 - θ).ne'⟩⟩
  have ey := RawPD.ComplexDrawing.edge_eq_of_simple (A := F.complexDrawing) (d := y) (e := y') hδ
    (fun θ hθ => by
      obtain ⟨hm, hne⟩ := hmid θ ⟨hθ.1.le, hθ.2.le⟩
      exact (isSimple_of_notMem (h.notMem_crossings_snd hm (hne hθ.1 hθ.2).1 (hne hθ.1 hθ.2).2)
        ).of_sameParam (sameParam_of_dart hy θ))
    (by
      have h1 := sameParam_of_dart hy δ
      rw [hend] at h1
      rw [comp_eq y', par_eq y']
      exact hy'.trans h1.symm)
    (by rw [hyo', hyo])
  refine ⟨x, y, hx, hxo, hy, hyo, ex.2.symm ▸ hx', ey.2.symm ▸ hy', ?_⟩
  rintro d (rfl | rfl) _ ⟨θ, hθ, rfl⟩
  · rw [ex.1] at hθ
    rw [arcPoint_eq hx, planeToComplex_mem_closedBall, hsx, one_mul]
    exact (h.1.2.2.1 i _).2 (Or.inl (PlaneDiagram.onArc_of_mem
      ⟨by linarith [hp.1.1, hθ.1], by linarith [hq.1.2, hθ.2]⟩))
  · rw [ey.1] at hθ
    rw [arcPoint_eq hy, planeToComplex_mem_closedBall]
    exact (h.1.2.2.1 j _).2 (Or.inr (PlaneDiagram.onArc_of_mem (hmid θ hθ).1))

/-- The darts at a crossing of the bigon lead out of the disc except the two sides. -/
private theorem exists_arcPoint_notMem_outward {x y : X.toCode.1.toRaw.Dart}
    (hx : SameParam (F.comp x) i (F.par x) p.1) (hxo : X.toCode.2.toRaw.out x = true)
    (hy : SameParam (F.comp y) j (F.par y) p.2)
    (hyo : X.toCode.2.toRaw.out y = decide (p.2 < q.2))
    (hx' : SameParam (F.comp (X.toCode.1.toRaw.edge x)) i (F.par (X.toCode.1.toRaw.edge x)) q.1)
    (hy' : SameParam (F.comp (X.toCode.1.toRaw.edge y)) j (F.par (X.toCode.1.toRaw.edge y)) q.2)
    {d : X.toCode.1.toRaw.Dart}
    (hd : d = X.toCode.1.toRaw.opp x ∨ d = X.toCode.1.toRaw.opp y ∨
      d = X.toCode.1.toRaw.opp (X.toCode.1.toRaw.edge x) ∨
        d = X.toCode.1.toRaw.opp (X.toCode.1.toRaw.edge y)) :
    ∃ θ ∈ Ioo 0 (F.complexDrawing.len d),
      F.complexDrawing.arcPoint d θ ∉ Metric.closedBall (planeToComplex c) r := by
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  have hlt := h.fst_lt
  have hpI := h.mem_Ioo hp
  have hqI := h.mem_Ioo hq
  -- the two arcs
  have upper : ∀ {d w}, w ∈ Ioo a b → SameParam (F.comp d) i (F.par d) w →
      (∀ v, (if X.toCode.2.toRaw.out d = true then w < v else v < w) → v ≠ p.1 ∧ v ≠ q.1) →
      ∃ θ ∈ Ioo 0 (F.complexDrawing.len d),
        F.complexDrawing.arcPoint d θ ∉ Metric.closedBall (planeToComplex c) r :=
    fun {d w} hw hd hne =>
    exists_arcPoint_notMem_of_exit h.lt_add_two_pi (isClosed_setOf_onArc j a' b' i)
      (fun u hu => (onArc_of_mem_closedBall h hu).imp (fun e => e.2) id)
      (not_onArc_of_onArc h (PlaneDiagram.onArc_of_mem (left_mem_Icc.2 (hw.1.trans hw.2).le)))
      (not_onArc_of_onArc h (PlaneDiagram.onArc_of_mem (right_mem_Icc.2 (hw.1.trans hw.2).le)))
      hw hd fun v hv hs => h.notMem_crossings_fst hv (hne v hs).1 (hne v hs).2
  have lower : ∀ {d w}, w ∈ Ioo a' b' → SameParam (F.comp d) j (F.par d) w →
      (∀ v, (if X.toCode.2.toRaw.out d = true then w < v else v < w) → v ≠ p.2 ∧ v ≠ q.2) →
      ∃ θ ∈ Ioo 0 (F.complexDrawing.len d),
        F.complexDrawing.arcPoint d θ ∉ Metric.closedBall (planeToComplex c) r :=
    fun {d w} hw hd hne =>
    exists_arcPoint_notMem_of_exit h.lt_add_two_pi' (isClosed_setOf_onArc i a b j)
      (fun u hu => (onArc_of_mem_closedBall h hu).symm.imp (fun e => e.2) id)
      (fun e => not_onArc_of_onArc h e
        (PlaneDiagram.onArc_of_mem (left_mem_Icc.2 (hw.1.trans hw.2).le)))
      (fun e => not_onArc_of_onArc h e
        (PlaneDiagram.onArc_of_mem (right_mem_Icc.2 (hw.1.trans hw.2).le)))
      hw hd fun v hv hs => h.notMem_crossings_snd hv (hne v hs).1 (hne v hs).2
  rcases hd with rfl | rfl | rfl | rfl
  · refine upper hpI.1 (sameParam_opp hx) fun v hv => ?_
    rw [X.toCode.2.toRaw.out_opp, hxo] at hv
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at hv
    exact ⟨hv.ne, (hv.trans hlt).ne⟩
  · refine lower hpI.2 (sameParam_opp hy) fun v hv => ?_
    rw [X.toCode.2.toRaw.out_opp, hyo] at hv
    rcases lt_or_gt_of_ne h.snd_ne with h2 | h2
    · simp only [h2, decide_true, Bool.not_true, Bool.false_eq_true, if_false] at hv
      exact ⟨hv.ne, (hv.trans h2).ne⟩
    · simp only [h2.not_gt, decide_false, Bool.not_false, if_true] at hv
      exact ⟨hv.ne', (h2.trans hv).ne'⟩
  · refine upper hqI.1 (sameParam_opp hx') fun v hv => ?_
    rw [X.toCode.2.toRaw.out_opp, X.toCode.2.toRaw.out_edge, hxo] at hv
    simp only [Bool.not_true, Bool.not_false, if_true] at hv
    exact ⟨(hlt.trans hv).ne', hv.ne'⟩
  · refine lower hqI.2 (sameParam_opp hy') fun v hv => ?_
    rw [X.toCode.2.toRaw.out_opp, X.toCode.2.toRaw.out_edge, hyo, Bool.not_not] at hv
    rcases lt_or_gt_of_ne h.snd_ne with h2 | h2
    · simp only [h2, decide_true, if_true] at hv
      exact ⟨(h2.trans hv).ne', hv.ne'⟩
    · simp only [h2.not_gt, decide_false, Bool.false_eq_true, if_false] at hv
      exact ⟨(hv.trans h2).ne, hv.ne⟩

/-- **The corner of the bigon**, with what the picture of the move asks of it. -/
private theorem exists_corner : ∃ x : X.toCode.1.toRaw.Dart,
    (X.toCode.1.toRaw.edge x).1 ≠ x.1 ∧
    X.toCode.1.toRaw.rot (X.toCode.1.toRaw.edge (X.toCode.1.toRaw.rot x)) =
      X.toCode.1.toRaw.edge x ∧
    F.complexDrawing.point x ∈ Metric.closedBall (planeToComplex c) r ∧
    F.complexDrawing.point (X.toCode.1.toRaw.edge x) ∈ Metric.closedBall (planeToComplex c) r ∧
    (∀ d, F.complexDrawing.point d ∈ Metric.closedBall (planeToComplex c) r →
      d.1 = x.1 ∨ d.1 = (X.toCode.1.toRaw.edge x).1) ∧
    F.complexDrawing.edgeSet x ⊆ Metric.closedBall (planeToComplex c) r ∧
    F.complexDrawing.edgeSet (X.toCode.1.toRaw.rot x) ⊆ Metric.closedBall (planeToComplex c) r ∧
    (∀ d, d ≠ x → d ≠ X.toCode.1.toRaw.rot x → d ≠ X.toCode.1.toRaw.edge x →
      d ≠ X.toCode.1.toRaw.edge (X.toCode.1.toRaw.rot x) →
      ∃ θ ∈ Ioo 0 (F.complexDrawing.len d),
        F.complexDrawing.arcPoint d θ ∉ Metric.closedBall (planeToComplex c) r) ∧
    X.toCode.1.isOver x = true ∧ X.toCode.1.isOver (X.toCode.1.edge x) = true := by
  obtain ⟨x, y, hx, hxo, hy, hyo, hx', hy', hsides⟩ := exists_sides h
  set A := F.complexDrawing
  set x' := X.toCode.1.toRaw.edge x with hx'def
  set y' := X.toCode.1.toRaw.edge y with hy'def
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  have hpt : ∀ {d l w}, SameParam (F.comp d) l (F.par d) w →
      A.point d = planeToComplex (F.diagram l w) := fun {d l w} hd => by
    rw [show A.point d = planeToComplex (F.dartPoint d) from point_eq d, Knot.Frame.dartPoint,
      F.diagram.apply_eq_of_sameParam hd]
  have hxy : y.1 = x.1 := RawPD.ComplexDrawing.fst_eq_of_point_eq (A := A)
    (by rw [hpt hy, hpt hx, hp.2.2])
  have hxy' : y'.1 = x'.1 := RawPD.ComplexDrawing.fst_eq_of_point_eq (A := A)
    (by rw [hpt hy', hpt hx', hq.2.2])
  have hdiff : ∀ {d e : X.toCode.1.toRaw.Dart} {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a' b' →
      SameParam (F.comp d) i (F.par d) u → SameParam (F.comp e) j (F.par e) v →
      e ≠ d ∧ e ≠ X.toCode.1.toRaw.opp d := by
    intro d e u v hu hv hd he
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · exact h.not_sameParam hu hv (hd.symm.trans he)
    · exact h.not_sameParam hu hv ((sameParam_opp hd).symm.trans he)
  have hP := hdiff hp.1 hp.2.1 hx hy
  have hQ := hdiff hq.1 hq.2.1 hx' hy'
  -- the two turns
  have hturn : y = X.toCode.1.toRaw.rot x ∧ x' = X.toCode.1.toRaw.rot y' ∨
      x = X.toCode.1.toRaw.rot y ∧ y' = X.toCode.1.toRaw.rot x' := by
    have hsx : X.toCode.2.toRaw.sgn x = 1 := X.toCode.2.toRaw.sgn_of_out hxo
    have cP : cross (A.dir x) (A.dir y) = X.toCode.2.toRaw.sgn y *
        planeDet (deriv (F.diagram i) p.1) (deriv (F.diagram j) p.2) := by
      rw [dir_eq hx, dir_eq hy, hsx, Complex.ofReal_one, one_mul, cross_swap, cross_real_mul_left,
        cross_planeToComplex, planeDet_swap, mul_neg, neg_neg]
    have cQ : cross (A.dir x') (A.dir y') = X.toCode.2.toRaw.sgn y *
        planeDet (deriv (F.diagram i) q.1) (deriv (F.diagram j) q.2) := by
      rw [dir_eq hx', dir_eq hy', hx'def, hy'def, RawPD.Orientation.sgn_edge,
        RawPD.Orientation.sgn_edge, hsx, cross_real_mul_left, cross_swap, cross_real_mul_left,
        cross_planeToComplex, planeDet_swap]
      ring
    have hd0 := F.diagram.planeDet_deriv_ne_zero hp.2.2 (h.not_sameParam hp.1 hp.2.1)
    have hiff := h.planeDet_pos_iff_neg
    rcases A.eq_rot_or_eq_rot hxy hP.1 hP.2 with ⟨e1, c1⟩ | ⟨e1, c1⟩ <;>
      rcases A.eq_rot_or_eq_rot hxy' hQ.1 hQ.2 with ⟨e2, c2⟩ | ⟨e2, c2⟩
    · exfalso
      rw [cP] at c1
      rw [cQ] at c2
      rcases X.toCode.2.toRaw.sgn_eq_or y with hs | hs <;> rw [hs] at c1 c2
      · linarith [hiff.1 (by linarith)]
      · linarith [hiff.2 (by linarith)]
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
    · exfalso
      rw [cP] at c1
      rw [cQ] at c2
      rcases X.toCode.2.toRaw.sgn_eq_or y with hs | hs <;> rw [hs] at c1 c2
      · linarith [hiff.2 (by linarith)]
      · linarith [hiff.1 (by linarith)]
  have hne : x'.1 ≠ x.1 := fun e => h.apply_ne <| planeToComplex_injective <| by
    rw [← hpt hx, ← hpt hx']
    rw [show x = (x.1, x.2) from rfl, show x' = (x'.1, x'.2) from rfl, A.point_eq x.1,
      A.point_eq x'.1, e]
  have hmem : A.point x ∈ Metric.closedBall (planeToComplex c) r ∧
      A.point x' ∈ Metric.closedBall (planeToComplex c) r := by
    rw [hpt hx, hpt hx', planeToComplex_mem_closedBall, planeToComplex_mem_closedBall]
    exact ⟨Metric.ball_subset_closedBall (h.apply_mem_ball hp),
      Metric.ball_subset_closedBall (h.apply_mem_ball hq)⟩
  have hfst : ∀ d, A.point d ∈ Metric.closedBall (planeToComplex c) r →
      d.1 = x.1 ∨ d.1 = x'.1 := by
    intro d hd
    have hpd : A.point d = planeToComplex (F.dartPoint d) := point_eq d
    rw [hpd, planeToComplex_mem_closedBall] at hd
    have hc : F.dartPoint d ∈ F.diagram.crossings := F.diagram.mem_crossings
      (coordPairL_injective ((F.crossingPoint_toDrawing d).symm.trans
        (F.crossingPoint_toDrawing (X.toCode.1.rot d)))) (F.not_sameParam_par_rot d)
    rw [h.crossings_eq] at hc
    rcases hc with e | e | e
    · exact Or.inl (RawPD.ComplexDrawing.fst_eq_of_point_eq (A := A)
        (by rw [hpt hx, hpd, e]))
    · exact Or.inr (RawPD.ComplexDrawing.fst_eq_of_point_eq (A := A)
        (by rw [hpt hx', hpd, e]))
    · exact absurd e (h.notMem_crossings_of_mem_closedBall hd)
  have hrest : ∀ d, d ≠ x → d ≠ y → d ≠ x' → d ≠ y' →
      ∃ θ ∈ Ioo 0 (A.len d), A.arcPoint d θ ∉ Metric.closedBall (planeToComplex c) r := by
    intro d d1 d2 d3 d4
    by_cases hd : A.point d ∈ Metric.closedBall (planeToComplex c) r
    swap
    · exact A.exists_arcPoint_notMem_of_point Metric.isClosed_closedBall hd
    have four : ∀ {z w : X.toCode.1.toRaw.Dart}, d.1 = z.1 → w.1 = z.1 →
        (w = X.toCode.1.toRaw.rot z ∨ z = X.toCode.1.toRaw.rot w) → d ≠ z → d ≠ w →
        d = X.toCode.1.toRaw.opp z ∨ d = X.toCode.1.toRaw.opp w := by
      intro z w hdz hwz hadj dz dw
      have key : ∀ a b c : ZMod 4, (b = a + 1 ∨ a = b + 1) →
          c = a ∨ c = a + 2 ∨ c = b ∨ c = b + 2 := by decide
      rcases key z.2 w.2 d.2 (hadj.imp (congrArg Prod.snd) (congrArg Prod.snd)) with e | e | e | e
      · exact absurd (Prod.ext hdz e) dz
      · exact Or.inl (Prod.ext hdz e)
      · exact absurd (Prod.ext (hdz.trans hwz.symm) e) dw
      · exact Or.inr (Prod.ext (hdz.trans hwz.symm) e)
    refine exists_arcPoint_notMem_outward h hx hxo hy hyo hx' hy' ?_
    rcases hfst d hd with e | e
    · exact (four e hxy (hturn.imp And.left And.left) d1 d2).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr (four e hxy' (hturn.symm.imp And.right And.right) d3 d4))
  have hover : X.toCode.1.isOver x = true ∧ X.toCode.1.isOver x' = true := by
    constructor
    · rw [F.isMarking.isOver_iff x, F.diagram.over_iff_of_sameParam hx]
      exact h.2.2.2.2.2.2.2.2.1
    · rw [F.isMarking.isOver_iff x', F.diagram.over_iff_of_sameParam hx']
      exact h.2.2.2.2.2.2.2.2.2
  have hside : ∀ d, F.complexDrawing.edgeSet d ⊆ Metric.closedBall (planeToComplex c) r →
      F.complexDrawing.edgeSet (X.toCode.1.toRaw.edge d) ⊆
        Metric.closedBall (planeToComplex c) r := by
    rintro d hd _ ⟨θ, hθ, rfl⟩
    rw [A.len_edge] at hθ
    refine hd ⟨A.len d - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    have h1 := A.arcPoint_edge d (A.len d - θ)
    rw [sub_sub_cancel] at h1
    exact h1.symm
  have hee : X.toCode.1.toRaw.edge x' = x := X.toCode.1.toRaw.edge_edge x
  have hee' : X.toCode.1.toRaw.edge y' = y := X.toCode.1.toRaw.edge_edge y
  rcases hturn with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · refine ⟨x, hne, by rw [← e1]; exact e2.symm, hmem.1, hmem.2, hfst,
      hsides x (Or.inl rfl), e1 ▸ hsides y (Or.inr rfl), fun d d1 d2 d3 d4 => ?_, hover.1, hover.2⟩
    rw [← e1] at d2 d4
    exact hrest d d1 d2 d3 d4
  · refine ⟨x', by rw [hee]; exact hne.symm, by rw [hee, ← e2, hee']; exact e1.symm,
      hmem.2, by rw [hee]; exact hmem.1, fun d hd => by rw [hee]; exact (hfst d hd).symm,
      hside x (hsides x (Or.inl rfl)), e2 ▸ hside y (hsides y (Or.inr rfl)),
      fun d d1 d2 d3 d4 => ?_, hover.2, ?_⟩
    · rw [← e2] at d2 d4
      rw [hee] at d3
      rw [hee'] at d4
      exact hrest d d3 d4 d1 d2
    · show X.toCode.1.isOver (X.toCode.1.toRaw.edge x') = true
      rw [hee]
      exact hover.1

/-- Every component leaves the disc. -/
private theorem exists_notMem (l : Fin F.n) : ∃ u, F.diagram l u ∉ Metric.closedBall c r := by
  by_contra! hall
  have hcov := fun u => onArc_of_mem_closedBall h (hall u)
  by_cases hi : ∃ u, PlaneDiagram.OnArc i a b l u
  · by_cases hj : ∃ u, PlaneDiagram.OnArc j a' b' l u
    · obtain ⟨u, hu⟩ := hi
      obtain ⟨v, hv⟩ := hj
      obtain ⟨w, -, hw, hw'⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _
        (isClosed_setOf_onArc i a b l) (isClosed_setOf_onArc j a' b' l) (fun u _ => hcov u)
        ⟨u, trivial, hu⟩ ⟨v, trivial, hv⟩
      exact not_onArc_of_onArc h hw hw'
    · obtain ⟨u, -, -, hoff⟩ := PlaneDiagram.exists_gt_forall_notMem h.lt_add_two_pi
        isClosed_empty (Set.notMem_empty b)
      exact hoff ((hcov u).resolve_right fun e => hj ⟨u, e⟩).2
  · obtain ⟨u, -, -, hoff⟩ := PlaneDiagram.exists_gt_forall_notMem h.lt_add_two_pi'
      isClosed_empty (Set.notMem_empty b')
    exact hoff ((hcov u).resolve_left fun e => hi ⟨u, e⟩).2

/-- A component without darts avoids the disc. -/
private theorem notMem_of_forall_ne (l : Fin F.n)
    (hl : ∀ d : X.toCode.1.toRaw.Dart, F.complexDrawing.comp d ≠ l) (u : ℝ) :
    F.diagram l u ∉ Metric.closedBall c r := fun hu => by
  have hp := h.fst_mem_arcMeet
  rcases onArc_of_mem_closedBall h hu with e | e
  · obtain ⟨x, hx, -⟩ := exists_dart F hp.2.2 (h.not_sameParam hp.1 hp.2.1) true
    exact hl x ((comp_eq x).trans (hx.1.trans e.1.symm))
  · obtain ⟨y, hy, -⟩ := exists_dart F hp.2.2.symm
      (fun e => h.not_sameParam hp.1 hp.2.1 e.symm) true
    exact hl y ((comp_eq y).trans (hy.1.trans e.1.symm))

/-- The diagram meets the disc in the two arcs, which cross. -/
private theorem isPreconnected_support_inter :
    IsPreconnected (F.complexDrawing.support ∩ Metric.closedBall (planeToComplex c) r) := by
  have hp := h.fst_mem_arcMeet
  have e : F.complexDrawing.support ∩ Metric.closedBall (planeToComplex c) r =
      F.complexDrawing.curve i '' Icc a b ∪ F.complexDrawing.curve j '' Icc a' b' := by
    ext z
    constructor
    · rintro ⟨⟨l, u, rfl⟩, hz⟩
      rw [F.complexDrawing_curve, planeToComplex_mem_closedBall] at hz
      rcases onArc_of_mem_closedBall h hz with e | e <;>
        obtain ⟨v, hv, hs⟩ := e.exists_sameParam
      · exact Or.inl ⟨v, hv, (F.complexDrawing.curve_eq_of_sameParam hs).symm⟩
      · exact Or.inr ⟨v, hv, (F.complexDrawing.curve_eq_of_sameParam hs).symm⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;>
        refine ⟨F.complexDrawing.curve_mem_support _ _, ?_⟩ <;>
        rw [F.complexDrawing_curve, planeToComplex_mem_closedBall]
      · exact (h.1.2.2.1 i v).2 (Or.inl (PlaneDiagram.onArc_of_mem hv))
      · exact (h.1.2.2.1 j v).2 (Or.inr (PlaneDiagram.onArc_of_mem hv))
  rw [e]
  refine IsPreconnected.union _ (mem_image_of_mem _ hp.1) ⟨p.2, hp.2.1, ?_⟩
    (isPreconnected_Icc.image _ (F.complexDrawing.continuous_curve i).continuousOn)
    (isPreconnected_Icc.image _ (F.complexDrawing.continuous_curve j).continuousOn)
  rw [F.complexDrawing_curve, F.complexDrawing_curve, hp.2.2]

/-- Off the disc the two diagrams agree. -/
private theorem apply_eq_of_notMem {l : Fin F.n} {u : ℝ}
    (hu : F.diagram l u ∉ Metric.closedBall c r ∨ D l u ∉ Metric.closedBall c r) :
    F.diagram l u = D l u :=
  (h.1.1 l u fun hO => hu.elim (fun e => e (Metric.ball_subset_closedBall ((h.1.2.2.2 l u).2 hO)))
    fun e => e (Metric.ball_subset_closedBall ((h.1.2.1.2 l u).2 hO))).1

end Bigon

variable {E : Knot.LinkCobordism F.link G.link}
  {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n}

/-- At a crossing off the set the parameters and the heights match. -/
private theorem sameParam_iff_isOver_eq (htr : Knot.IsTrace F G E Φ e)
    {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i θ,
      (F.link i θ ∉ Knot.vertCylinder K → Φ t i θ = F.link i θ) ∧
        (F.link i θ ∈ Knot.vertCylinder K → Φ t i θ ∈ Knot.vertCylinder K))
    {d : X.toCode.1.Dart} {d' : Y.toCode.1.Dart} (hd : F.dartPoint d ∉ K)
    (hP : G.dartPoint d' = F.dartPoint d) :
    SameParam (G.comp d') (e (F.comp d)) (G.par d') (F.par d) ↔
      Y.toCode.1.isOver d' = X.toCode.1.isOver d := by
  have hlink : ∀ z, F.dartPoint z = F.dartPoint d →
      G.link (e (F.comp z)) (F.par z) = F.link (F.comp z) (F.par z) := fun z hz => by
    rw [← htr.2.2.1]
    refine (hfix 1 (right_mem_Icc.2 zero_le_one) _ _).1 fun hm => hd ?_
    rw [← hz, Knot.Frame.dartPoint, F.isProjectionOf.1]
    exact hm
  have hrot : F.dartPoint (X.toCode.1.rot d) = F.dartPoint d := coordPairL_injective
    ((F.crossingPoint_toDrawing (X.toCode.1.rot d)).symm.trans (F.crossingPoint_toDrawing d))
  have hpt : ∀ z, F.dartPoint z = F.dartPoint d →
      G.diagram (G.comp d') (G.par d') = G.diagram (e (F.comp z)) (F.par z) := fun z hz =>
    hP.trans (hz.symm.trans (by
      rw [G.isProjectionOf.1, hlink z hz, ← F.isProjectionOf.1]
      rfl))
  have hne : ¬ SameParam (e (F.comp d)) (e (F.comp (X.toCode.1.rot d))) (F.par d)
      (F.par (X.toCode.1.rot d)) := fun hs =>
    F.not_sameParam_par_rot d ⟨e.injective hs.1, hs.2⟩
  have hl : ∀ {u v : Fin G.n} {s t : ℝ}, SameParam u v s t → G.link u s = G.link v t := by
    rintro u v s t ⟨rfl, m, hm⟩
    exact G.link.apply_eq_of_angle_eq u (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2
      ⟨m, by linear_combination hm⟩)
  rcases G.sameParam_or_of_diagram_eq d' (hpt d rfl) with h1 | h1 <;>
    rcases G.sameParam_or_of_diagram_eq d' (hpt _ hrot) with h2 | h2
  · exact absurd (h1.symm.trans h2) hne
  · refine iff_of_true h1 ?_
    have key := G.height_par_lt_iff d'
    rw [hl h1, hl h2, hlink d rfl, hlink _ hrot, F.height_par_lt_iff] at key
    exact (Bool.eq_iff_iff.2 key).symm
  · refine iff_of_false (fun h0 => hne (h0.symm.trans h2)) fun ho => ?_
    have key := G.height_lt_par_rot_iff d'
    rw [hl h1, hl h2, hlink d rfl, hlink _ hrot, F.height_par_lt_iff, ho] at key
    cases hx : X.toCode.1.isOver d <;> simp [hx] at key
  · exact absurd (h1.symm.trans h2) hne

/-- The renumbered last diagram has the same crossings. -/
private theorem crossings_eq_of_apply_eq {D : PlaneDiagram F.n}
    (hDG : ∀ i t, D i t = G.diagram (e i) t) : D.crossings = G.diagram.crossings := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨i, j, s, t, hi, hj, hne⟩
    exact ⟨e i, e j, s, t, by rw [← hDG]; exact hi, by rw [← hDG]; exact hj,
      fun hs => hne ⟨e.injective hs.1, hs.2⟩⟩
  · rintro ⟨i, j, s, t, hi, hj, hne⟩
    exact ⟨e.symm i, e.symm j, s, t, by rw [hDG, e.apply_symm_apply]; exact hi,
      by rw [hDG, e.apply_symm_apply]; exact hj, fun hs => hne ⟨e.symm.injective hs.1, hs.2⟩⟩

variable {s : Knot.MovieStep X.toCode Y.toCode}

/-- **The plane picture of a second move**: a step that lowers the number of crossings by two
removes a bigon in a round disc, and relates the darts outside the disc at equal parameters. -/
theorem exists_bigonChange_of_isReidemeisterStep (hs : Knot.IsReidemeisterStep F G E s)
    (hn : Y.numCrossings + 2 = X.numCrossings) :
    ∃ W : F.complexDrawing.BigonChange G.complexDrawing,
      (X.toCode.1.isOver W.corner = true ∧
        X.toCode.1.isOver (X.toCode.1.edge W.corner) = true) ∧
      (∀ d d', s.dart d d' ↔ F.complexDrawing.point d ∉ W.K ∧
        Diagram.SameParam (G.comp d') (W.component (F.comp d)) (G.par d') (F.par d) ∧
        Y.toCode.2.out d' = X.toCode.2.out d) ∧
      (∀ d d', s.dart d d' → Y.toCode.1.isOver d' = X.toCode.1.isOver d) ∧
      (∀ d, F.complexDrawing.point d ∉ W.K → ∃ d', s.dart d d') ∧
      (∀ d', ∃ d, s.dart d d') ∧
      (∀ j j', s.loop j j' ↔ (G.loop j' : Fin G.n) = W.component (F.loop j)) ∧
      (∀ j d', s.loopDart j d' ↔ G.comp d' = W.component (F.loop j)) ∧
      ∀ d j', s.dartLoop d j' ↔ (G.loop j' : Fin G.n) = W.component (F.comp d) := by
  obtain ⟨Φ, e, D, c, r, t₀, htr, hD, -, -, -, hfix, hmove, hdart, hloop, hloopDart, hdartLoop⟩ :=
    hs
  have hDG : ∀ i t, D i t = G.diagram (e i) t := fun i t => by
    rw [hD.1, G.isProjectionOf.1, htr.2.2.1]
  have hcr := crossings_eq_of_apply_eq hDG
  have hX : X.numCrossings = F.diagram.crossingNumber := F.isMarking.numCrossings_eq
  have hY : Y.numCrossings = D.crossingNumber := by
    rw [PlaneDiagram.crossingNumber, hcr]
    exact G.isMarking.numCrossings_eq
  obtain ⟨i, j, a, b, a', b', p, q, h⟩ :
      ∃ i j a b a' b' p q, D.AddsBigon F.diagram c r i j a b a' b' p q := by
    rcases hmove with ⟨i, a, b, u, v, hk | hk⟩ | ⟨i, j, a, b, a', b', p, q, hb | hb⟩ |
      ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hk⟩
    · have := hk.crossingNumber_eq; omega
    · have := hk.crossingNumber_eq; omega
    · have := hb.crossingNumber_eq; omega
    · exact ⟨i, j, a, b, a', b', p, q, hb⟩
    · have := hk.crossingNumber_eq; omega
  obtain ⟨x, hne, hface, hx, hx', hfst, hsx, hsy, hrest, hover⟩ := exists_corner h
  let W : F.complexDrawing.BigonChange G.complexDrawing :=
    { K := Metric.closedBall (planeToComplex c) r
      isCompact := isCompact_closedBall _ _
      isPreconnected_compl := Jordan.isPreconnected_compl_closedBall _ _
      component := e
      agree := fun l t hl => by
        simp only [Knot.Frame.complexDrawing_curve, planeToComplex_mem_closedBall, ← hDG] at hl ⊢
        exact congrArg _ (apply_eq_of_notMem h hl).symm
      isSimple := fun l t hl l' t' heq => by
        simp only [Knot.Frame.complexDrawing_curve, planeToComplex_mem_closedBall] at hl heq
        by_contra hne
        refine h.notMem_crossings_of_mem_closedBall hl (hcr ▸ ?_)
        exact G.diagram.mem_crossings (planeToComplex_injective heq).symm fun e' => hne e'.symm
      exists_notMem := fun l => by
        obtain ⟨u, hu⟩ := exists_notMem h l
        exact ⟨u, by rwa [F.complexDrawing_curve, planeToComplex_mem_closedBall]⟩
      notMem_of_forall_ne := fun l hl u => by
        rw [F.complexDrawing_curve, planeToComplex_mem_closedBall]
        exact notMem_of_forall_ne h l hl u
      isPreconnected_inter := isPreconnected_support_inter h
      corner := x
      crossing_ne := hne
      face := hface
      point_corner := hx
      point_edge_corner := hx'
      fst_eq_of_point_mem := hfst
      edgeSet_corner := hsx
      edgeSet_rot_corner := hsy
      exists_arcPoint_notMem := hrest }
  have hK : IsClosed (Metric.closedBall c r) := Metric.isClosed_closedBall
  have hGcr : ∀ d' : Y.toCode.1.Dart, G.dartPoint d' ∉ Metric.closedBall c r := fun d' hm => by
    refine h.notMem_crossings_of_mem_closedBall hm (hcr ▸ ?_)
    exact G.diagram.mem_crossings (coordPairL_injective ((G.crossingPoint_toDrawing d').symm.trans
      (G.crossingPoint_toDrawing (Y.toCode.1.rot d')))) (G.not_sameParam_par_rot d')
  -- the parameters say where a dart goes
  have key : ∀ d d', s.dart d d' ↔ F.dartPoint d ∉ Metric.closedBall c r ∧
      SameParam (G.comp d') (e (F.comp d)) (G.par d') (F.par d) ∧
      Y.toCode.2.out d' = X.toCode.2.out d := by
    intro d d'
    refine ⟨fun hsd => ?_, fun ⟨hd, hsp, ho⟩ => ?_⟩
    · have hc := (hdart d d').1 hsd
      have hP := htr.dartPoint_eq_of_carriesDart hfix hK hc (Or.inr (hGcr d'))
      have hd : F.dartPoint d ∉ Metric.closedBall c r := hP ▸ hGcr d'
      exact ⟨hd, (sameParam_iff_isOver_eq htr hfix hd hP).2 (htr.isOver_eq_of_carriesDart hc),
        hc.2.2.1⟩
    · have hP : G.dartPoint d' = F.dartPoint d := by
        rw [Knot.Frame.dartPoint, G.diagram.apply_eq_of_sameParam hsp, ← hDG]
        exact (apply_eq_of_notMem h (Or.inl hd)).symm
      exact (hdart d d').2 ((htr.carriesDart_iff_of_notMem hfix hd hK d').2
        ⟨hP, ho, (sameParam_iff_isOver_eq htr hfix hd hP).1 hsp⟩)
  have hpt : ∀ d : X.toCode.1.Dart,
      F.complexDrawing.point d ∈ W.K ↔ F.dartPoint d ∈ Metric.closedBall c r := fun d => by
    show F.complexDrawing.point d ∈ Metric.closedBall (planeToComplex c) r ↔ _
    rw [show F.complexDrawing.point d = planeToComplex (F.dartPoint d) from point_eq d,
      planeToComplex_mem_closedBall]
  refine ⟨W, hover, fun d d' => (key d d').trans (and_congr (hpt d).not.symm Iff.rfl),
    fun d d' hd => htr.isOver_eq_of_carriesDart ((hdart d d').1 hd), fun d hd => ?_, fun d' => ?_,
    hloop, hloopDart, hdartLoop⟩
  · replace hd := fun hm => hd ((hpt d).2 hm)
    obtain ⟨d', hd', -⟩ := htr.existsUnique_dart_of_notMem hfix hd
    exact ⟨d', (hdart d d').2 ((htr.carriesDart_iff_of_notMem hfix hd hK d').2 hd')⟩
  · -- the crossing of a dart after the move is a crossing before it
    set u := e.symm (G.comp d') with hu
    set v := e.symm (G.comp (Y.toCode.1.rot d')) with hv
    have h1 : D u (G.par d') = G.dartPoint d' := by rw [hDG, hu, e.apply_symm_apply]; rfl
    have h2 : D v (G.par (Y.toCode.1.rot d')) = G.dartPoint d' := by
      rw [hDG, hv, e.apply_symm_apply]
      exact coordPairL_injective ((G.crossingPoint_toDrawing (Y.toCode.1.rot d')).symm.trans
        (G.crossingPoint_toDrawing d'))
    have hout := hGcr d'
    have hu' := apply_eq_of_notMem h (Or.inr (h1.symm ▸ hout))
    have hv' := apply_eq_of_notMem h (Or.inr (h2.symm ▸ hout))
    obtain ⟨d, hd, ho⟩ := exists_dart F ((hu'.trans h1).trans (hv'.trans h2).symm)
      (fun hs => G.not_sameParam_par_rot d' ⟨e.symm.injective hs.1, hs.2⟩) (Y.toCode.2.out d')
    refine ⟨d, (key d d').2 ⟨?_, ?_, ho.symm⟩⟩
    · rw [Knot.Frame.dartPoint, F.diagram.apply_eq_of_sameParam hd, hu', h1]
      exact hout
    · exact ⟨by rw [hd.1, hu, e.apply_symm_apply], hd.symm.2⟩

end BarNatan.OrientedTangleDiagram

end
