/-
Arcs between markers on the curves of a drawing.
-/
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.BarNatan.ThroughClass
import Canon.Lemmas.Diagram.Raw.Drawing.RightValue
import Canon.Lemmas.Diagram.Raw.Drawing.Window

/-!
# Markers on a drawing

Points are marked on the curves of a drawing, each with a direction: the darts and some points,
the seams, where nothing crosses.  From every marker an arc of the curve leads to another one,
and from every seam marker a stretch without crossings leads backwards to its partner.  The curves
made of these arcs and seams are then those of the drawing: one that starts at a dart ends at the
other dart of its arc, one without darts is a component without crossings, and along each the
regions on its two sides are constant.

## Main definitions and results

* `BarNatan.Markers`;
* `BarNatan.Markers.through_dart`, `BarNatan.Markers.mem_arc_of_rel_dart`;
* `BarNatan.Markers.rel_of_simple`, `BarNatan.Markers.exists_dart_or_isSimple`;
* `BarNatan.Markers.sides`, `BarNatan.Markers.sides_eq_of_rel`,
  `BarNatan.Markers.right_dart`, `BarNatan.Markers.left_dart`.
-/

open Set Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing

noncomputable section

namespace BarNatan

/-- Turning round changes the sign of a direction. -/
theorem dirSgn_not (c : Bool) : dirSgn (!c) = -dirSgn c := by cases c <;> simp [dirSgn]

theorem dirSgn_ne_zero (c : Bool) : dirSgn c ≠ 0 := by cases c <;> simp [dirSgn]

theorem dirSgn_out {P : RawPD} (o : P.Orientation) (d : P.Dart) : dirSgn (o.out d) = o.sgn d := rfl

variable {P : RawPD} {o : P.Orientation} {k : ℕ}

/-- A marker at a parameter of a curve of a drawing, the arcs `a` between markers and the seams
`b`, which fix exactly the darts. -/
structure Markers (A : P.ComplexDrawing o k) {Z : Type*} (a b : Z → Z) where
  /-- The curve of a marker. -/
  comp : Z → Fin k
  /-- The parameter of a marker. -/
  par : Z → ℝ
  /-- The direction of the arc of a marker. -/
  out : Z → Bool
  /-- The length of the arc of a marker. -/
  len : Z → ℝ
  /-- The length of the stretch from a seam to its partner. -/
  back : Z → ℝ
  /-- The marker at a dart. -/
  dart : P.Dart → Z
  involutive_arc : Function.Involutive a
  involutive_seam : Function.Involutive b
  len_pos : ∀ z, 0 < len z
  len_arc : ∀ z, len (a z) = len z
  out_arc : ∀ z, out (a z) = !out z
  sameParam_arc : ∀ z,
    SameParam (comp (a z)) (comp z) (par (a z)) (par z + dirSgn (out z) * len z)
  isSimple_arc : ∀ z, ∀ θ ∈ Ioo 0 (len z), A.IsSimple (comp z) (par z + dirSgn (out z) * θ)
  back_pos : ∀ z, b z ≠ z → 0 < back z
  out_seam : ∀ z, b z ≠ z → out (b z) = !out z
  sameParam_seam : ∀ z, b z ≠ z →
    SameParam (comp (b z)) (comp z) (par (b z)) (par z - dirSgn (out z) * back z)
  isSimple_seam : ∀ z, b z ≠ z → ∀ θ ∈ Icc 0 (back z),
    A.IsSimple (comp z) (par z - dirSgn (out z) * θ)
  seam_dart : ∀ d, b (dart d) = dart d
  exists_dart : ∀ z, b z = z → ∃ d, dart d = z
  comp_dart : ∀ d, comp (dart d) = A.comp d
  par_dart : ∀ d, par (dart d) = A.par d
  out_dart : ∀ d, out (dart d) = o.out d
  eq_of_mem_arc : ∀ z w, b w ≠ w → ∀ θ ∈ Icc 0 (len z),
    SameParam (comp w) (comp z) (par w) (par z + dirSgn (out z) * θ) → w = z ∨ w = a z
  eq_of_mem_seam : ∀ z w, b z ≠ z → b w ≠ w → ∀ θ ∈ Icc 0 (back z),
    SameParam (comp w) (comp z) (par w) (par z - dirSgn (out z) * θ) → w = z ∨ w = b z

namespace Markers

variable {A : P.ComplexDrawing o k} {Z : Type*} [Finite Z] {a b : Z → Z} (M : Markers A a b)

/-- The curve through a marker. -/
def Rel : Z → Z → Prop := (curveSetoid M.involutive_arc M.involutive_seam).r

omit [Finite Z] in
theorem rel_arc (z : Z) : M.Rel z (a z) :=
  Or.inr ⟨1, by rw [zpow_one, throughPerm_apply, M.involutive_seam z]⟩

omit [Finite Z] in
theorem rel_seam (z : Z) : M.Rel z (b z) := Or.inr (Equiv.Perm.SameCycle.refl _ _)

omit [Finite Z] in
/-- A function that the arcs and seams keep is constant along the curves. -/
theorem apply_eq_of_rel {β : Type*} {f : Z → β} (hfa : ∀ z, f (a z) = f z)
    (hfb : ∀ z, f (b z) = f z) {z w : Z} (h : M.Rel z w) : f z = f w :=
  apply_eq_of_curveSetoid M.involutive_arc M.involutive_seam _ hfa hfb h

omit [Finite Z] in
theorem comp_eq_of_rel {z w : Z} (h : M.Rel z w) : M.comp z = M.comp w := by
  refine apply_eq_of_curveSetoid M.involutive_arc M.involutive_seam M.comp
    (fun z => (M.sameParam_arc z).1) (fun z => ?_) h
  by_cases hz : b z = z
  · rw [hz]
  · exact (M.sameParam_seam z hz).1

omit [Finite Z] in
/-- Two darts at one parameter point with the same direction are equal. -/
theorem dart_eq_of_sameParam (A : P.ComplexDrawing o k) {d d' : P.Dart}
    (h : SameParam (A.comp d) (A.comp d') (A.par d) (A.par d')) (ho : o.out d = o.out d') :
    d = d' := by
  by_cases hd : o.out d = true
  · exact A.eq_of_sameParam d d' hd (ho ▸ hd) h
  · have h1 : o.out (P.opp d) = true := by rw [o.out_opp]; simpa using hd
    have h2 : o.out (P.opp d') = true := by rw [o.out_opp, ← ho]; simpa using hd
    have h3 := A.eq_of_sameParam _ _ h1 h2 (by
      simp only [A.comp_opp, A.par_opp]
      exact h)
    exact Prod.ext (congrArg (fun e => e.1) h3 :) (add_right_cancel (congrArg (fun e => e.2) h3) :)

omit [Finite Z] in
/-- A point of the arc of a dart is simple exactly strictly inside. -/
theorem not_isSimple_end (A : P.ComplexDrawing o k) (d : P.Dart) :
    ¬ A.IsSimple (A.comp d) (A.par d + o.sgn d * A.len d) := fun h => by
  have h1 := A.sameParam_arc d (A.len d)
  rw [sub_self, mul_zero, add_zero] at h1
  exact A.not_isSimple_par _ (h.of_sameParam h1.symm)

omit [Finite Z] in
/-- **A curve through a dart stays on its arc**: a marker on it is at a length from `0` to the
length of the arc along it from the dart, and looks inwards at the two ends. -/
theorem mem_arc_of_rel_dart {d : P.Dart} {y : Z} (h : M.Rel (M.dart d) y) :
    ∃ Θ ∈ Icc 0 (A.len d),
      SameParam (M.comp y) (A.comp d) (M.par y) (A.par d + o.sgn d * Θ) ∧
        (M.out y = o.out d ∧ Θ < A.len d ∨ M.out y = (!o.out d) ∧ 0 < Θ) := by
  let Q : Z → Prop := fun y => ∃ Θ ∈ Icc 0 (A.len d),
    SameParam (M.comp y) (A.comp d) (M.par y) (A.par d + o.sgn d * Θ) ∧
      (M.out y = o.out d ∧ Θ < A.len d ∨ M.out y = (!o.out d) ∧ 0 < Θ)
  have h0 : ¬ A.IsSimple (A.comp d) (A.par d + o.sgn d * 0) := by
    rw [mul_zero, add_zero]; exact A.not_isSimple_par d
  have h1 := not_isSimple_end A d
  -- the parameter of a stretch from `y`, seen from the dart
  have hrew : ∀ {y : Z} {Θ : ℝ}, SameParam (M.comp y) (A.comp d) (M.par y) (A.par d + o.sgn d * Θ) →
      ∀ θ, SameParam (M.comp y) (A.comp d) (M.par y + o.sgn d * θ)
        (A.par d + o.sgn d * (Θ + θ)) := by
    rintro y Θ ⟨hc, m, hm⟩ θ
    exact ⟨hc, m, by rw [← hm]; ring⟩
  have harc : ∀ y, Q y → Q (a y) := by
    rintro y ⟨Θ, hΘ, hy, ⟨ho, hlt⟩ | ⟨ho, hlt⟩⟩
    · have hle : Θ + M.len y ≤ A.len d := by
        by_contra hc
        refine h1 (((M.isSimple_arc y (A.len d - Θ) ⟨by linarith, by linarith⟩).of_sameParam ?_))
        rw [ho, dirSgn_out]
        simpa using (hrew hy (A.len d - Θ)).symm
      refine ⟨Θ + M.len y, ⟨by linarith [hΘ.1, M.len_pos y], hle⟩, ?_,
        .inr ⟨by rw [M.out_arc, ho], by linarith [hΘ.1, M.len_pos y]⟩⟩
      refine (M.sameParam_arc y).trans ?_
      rw [ho, dirSgn_out]
      exact hrew hy _
    · have hle : M.len y ≤ Θ := by
        by_contra hc
        refine h0 (((M.isSimple_arc y Θ ⟨hlt, by linarith⟩).of_sameParam ?_))
        rw [ho, dirSgn_not, dirSgn_out, neg_mul, ← mul_neg]
        simpa using (hrew hy (-Θ)).symm
      refine ⟨Θ - M.len y, ⟨by linarith, by linarith [hΘ.2, M.len_pos y]⟩, ?_,
        .inl ⟨by rw [M.out_arc, ho, Bool.not_not], by linarith [hΘ.2, M.len_pos y]⟩⟩
      refine (M.sameParam_arc y).trans ?_
      rw [ho, dirSgn_not, dirSgn_out, neg_mul, ← mul_neg]
      exact hrew hy _
  have hseam : ∀ y, Q y → Q (b y) := by
    intro y hQ
    by_cases hb : b y = y
    · rwa [hb]
    obtain ⟨Θ, hΘ, hy, ⟨ho, hlt⟩ | ⟨ho, hlt⟩⟩ := hQ
    · have hlo : M.back y < Θ := by
        by_contra hc
        refine h0 (((M.isSimple_seam y hb Θ ⟨hΘ.1, by linarith⟩).of_sameParam ?_))
        rw [ho, dirSgn_out, sub_eq_add_neg, ← mul_neg]
        simpa using (hrew hy (-Θ)).symm
      refine ⟨Θ - M.back y, ⟨by linarith, by linarith [hΘ.2, M.back_pos y hb]⟩, ?_,
        .inr ⟨by rw [M.out_seam y hb, ho], by linarith⟩⟩
      refine (M.sameParam_seam y hb).trans ?_
      rw [ho, dirSgn_out, sub_eq_add_neg, ← mul_neg]
      exact hrew hy _
    · have hhi : Θ + M.back y < A.len d := by
        by_contra hc
        refine h1 (((M.isSimple_seam y hb (A.len d - Θ)
          ⟨by linarith [hΘ.2], by linarith⟩).of_sameParam
          ?_))
        rw [ho, dirSgn_not, dirSgn_out, sub_eq_add_neg, neg_mul, neg_neg]
        simpa using (hrew hy (A.len d - Θ)).symm
      refine ⟨Θ + M.back y, ⟨by linarith [M.back_pos y hb], hhi.le⟩, ?_,
        .inl ⟨by rw [M.out_seam y hb, ho, Bool.not_not], hhi⟩⟩
      refine (M.sameParam_seam y hb).trans ?_
      rw [ho, dirSgn_not, dirSgn_out, sub_eq_add_neg, neg_mul, neg_neg]
      exact hrew hy _
  have hstart : Q (M.dart d) := ⟨0, ⟨le_rfl, (A.len_pos d).le⟩, by
    rw [M.comp_dart, M.par_dart, mul_zero, add_zero]; exact SameParam.refl _ _,
    .inl ⟨M.out_dart d, A.len_pos d⟩⟩
  have hiff : ∀ f : Z → Z, Function.Involutive f → (∀ z, Q z → Q (f z)) → ∀ z, Q (f z) = Q z :=
    fun f hf hQ z => propext ⟨fun h => hf z ▸ hQ _ h, hQ z⟩
  exact (apply_eq_of_curveSetoid M.involutive_arc M.involutive_seam Q
    (hiff a M.involutive_arc harc) (hiff b M.involutive_seam hseam) h).mp hstart

omit [Finite Z] in
/-- A seam on the curve of a dart is strictly inside its arc. -/
theorem mem_Ioo_of_rel_dart {d : P.Dart} {y : Z} (h : M.Rel (M.dart d) y) (hy : b y ≠ y) :
    ∃ Θ ∈ Ioo 0 (A.len d),
      SameParam (M.comp y) (A.comp d) (M.par y) (A.par d + o.sgn d * Θ) := by
  obtain ⟨Θ, hΘ, hs, -⟩ := M.mem_arc_of_rel_dart h
  have hsim : A.IsSimple (M.comp y) (M.par y) := by
    simpa using M.isSimple_seam y hy 0 ⟨le_rfl, (M.back_pos y hy).le⟩
  refine ⟨Θ, ⟨hΘ.1.lt_of_ne fun h0 => ?_, hΘ.2.lt_of_ne fun h1 => ?_⟩, hs⟩
  · refine A.not_isSimple_par d (hsim.of_sameParam ?_)
    rw [← h0, mul_zero, add_zero] at hs
    exact hs.symm
  · refine not_isSimple_end A d (hsim.of_sameParam ?_)
    rw [h1] at hs
    exact hs.symm

omit [Finite Z] in
/-- The curve that starts at a dart ends at the other dart of its arc. -/
theorem through_dart [Fintype Z] [DecidableEq Z] (d : P.Dart) :
    through a b (M.dart d) = M.dart (P.edge d) := by
  have hz := M.seam_dart d
  obtain ⟨d', hd'⟩ := M.exists_dart _ (b_through M.involutive_arc M.involutive_seam hz)
  have hne : through a b (M.dart d) ≠ M.dart d :=
    through_ne M.involutive_arc M.involutive_seam (fun y h => by
      have := M.out_arc y
      rw [h] at this
      exact Bool.not_ne_self _ this.symm) hz
  obtain ⟨Θ, hΘ, hs, hout⟩ := M.mem_arc_of_rel_dart
    (show M.Rel (M.dart d) (M.dart d') from hd' ▸ curveSetoid_through _ _ hz)
  rw [M.comp_dart, M.par_dart] at hs
  rw [M.out_dart] at hout
  rw [← hd'] at hne ⊢
  have hcase : Θ = 0 ∨ Θ = A.len d := by
    by_contra hc
    push Not at hc
    exact A.not_isSimple_par d' ((A.isSimple_arc d
      ⟨hΘ.1.lt_of_ne (Ne.symm hc.1), hΘ.2.lt_of_ne hc.2⟩).of_sameParam hs)
  rcases hcase with rfl | rfl
  · rw [mul_zero, add_zero] at hs
    exact absurd (congrArg M.dart (dart_eq_of_sameParam A hs
      ((hout.resolve_right fun h => lt_irrefl _ h.2).1))) hne
  · have he := A.sameParam_arc d (A.len d)
    rw [sub_self, mul_zero, add_zero] at he
    refine congrArg M.dart (dart_eq_of_sameParam A (hs.trans he) ?_)
    rw [(hout.resolve_left fun h => lt_irrefl _ h.2).1, o.out_edge]

/-- Walking along a curve from a marker either covers a parameter by an arc or seam of the curve,
or meets a dart of the curve before. -/
theorem exists_cover_or_dart (z : Z) {Θ : ℝ} (hΘ : 0 ≤ Θ) :
    (∃ z', M.Rel z z' ∧ ((∃ θ ∈ Icc 0 (M.len z'),
        SameParam (M.comp z) (M.comp z') (M.par z + dirSgn (M.out z) * Θ)
          (M.par z' + dirSgn (M.out z') * θ)) ∨
      b z' ≠ z' ∧ ∃ θ ∈ Icc 0 (M.back z'),
        SameParam (M.comp z) (M.comp z') (M.par z + dirSgn (M.out z) * Θ)
          (M.par z' - dirSgn (M.out z') * θ))) ∨
    ∃ d, M.Rel z (M.dart d) ∧ ∃ Θ' ∈ Ioo 0 Θ,
      SameParam (A.comp d) (M.comp z) (A.par d) (M.par z + dirSgn (M.out z) * Θ') := by
  have hne : Nonempty Z := ⟨z⟩
  obtain ⟨z₀, hmin⟩ := Finite.exists_min M.len
  obtain ⟨n, hn⟩ := exists_nat_gt (Θ / M.len z₀)
  have hn' : Θ ≤ n * M.len z₀ := ((div_lt_iff₀ (M.len_pos z₀)).1 hn).le
  clear hn
  induction n generalizing z Θ with
  | zero =>
    refine .inl ⟨z, (curveSetoid M.involutive_arc M.involutive_seam).refl' z,
      .inl ⟨0, ⟨le_rfl, (M.len_pos z).le⟩, ?_⟩⟩
    rw [show Θ = 0 by push_cast at hn'; linarith]
    exact SameParam.refl _ _
  | succ n ih =>
    by_cases h1 : Θ ≤ M.len z
    · exact .inl ⟨z, (curveSetoid M.involutive_arc M.involutive_seam).refl' z,
        .inl ⟨Θ, ⟨hΘ, h1⟩, SameParam.refl _ _⟩⟩
    obtain ⟨hc, m, hm⟩ := M.sameParam_arc z
    have hend : ∀ θ, SameParam (M.comp z) (M.comp (a z))
        (M.par z + dirSgn (M.out z) * (M.len z + θ))
        (M.par (a z) + dirSgn (M.out z) * θ) := fun θ =>
      ⟨hc.symm, -m, by push_cast; linarith⟩
    by_cases hb : b (a z) = a z
    · obtain ⟨d, hd⟩ := M.exists_dart _ hb
      refine .inr ⟨d, hd ▸ M.rel_arc z, M.len z, ⟨M.len_pos z, not_le.1 h1⟩, ?_⟩
      rw [← M.comp_dart, ← M.par_dart, hd]
      exact M.sameParam_arc z
    by_cases h2 : Θ ≤ M.len z + M.back (a z)
    · refine .inl ⟨a z, M.rel_arc z, .inr ⟨hb, Θ - M.len z, ⟨by linarith [not_le.1 h1],
        by linarith⟩, ?_⟩⟩
      rw [M.out_arc, dirSgn_not, sub_eq_add_neg, neg_mul, neg_neg]
      simpa using hend (Θ - M.len z)
    have hout : M.out (b (a z)) = M.out z := by rw [M.out_seam _ hb, M.out_arc, Bool.not_not]
    have hshift : ∀ θ, SameParam (M.comp z) (M.comp (b (a z)))
        (M.par z + dirSgn (M.out z) * (M.len z + M.back (a z) + θ))
        (M.par (b (a z)) + dirSgn (M.out (b (a z))) * θ) := fun θ => by
      obtain ⟨hc', m', hm'⟩ := M.sameParam_seam _ hb
      rw [M.out_arc, dirSgn_not] at hm'
      refine (add_assoc (M.len z) _ θ).symm ▸ (hend (M.back (a z) + θ)).trans
        ⟨hc'.symm, -m', ?_⟩
      rw [hout]
      push_cast
      linarith
    have hrel : M.Rel z (b (a z)) :=
      (curveSetoid M.involutive_arc M.involutive_seam).iseqv.trans (M.rel_arc z) (M.rel_seam _)
    have hpos := M.back_pos _ hb
    obtain ⟨z', hr, hz'⟩ | ⟨d, hr, Θ', hΘ', hd⟩ := ih (b (a z))
      (Θ := Θ - M.len z - M.back (a z)) (by linarith) (by
        have := hmin z
        push_cast at hn'
        linarith)
    · have hT := hshift (Θ - M.len z - M.back (a z))
      rw [show M.len z + M.back (a z) + (Θ - M.len z - M.back (a z)) = Θ by ring] at hT
      refine .inl ⟨z', (curveSetoid M.involutive_arc M.involutive_seam).iseqv.trans hrel hr,
        hz'.imp (fun ⟨θ, hθ, hs⟩ => ⟨θ, hθ, hT.trans hs⟩)
          fun ⟨hne, θ, hθ, hs⟩ => ⟨hne, θ, hθ, hT.trans hs⟩⟩
    · refine .inr ⟨d, (curveSetoid M.involutive_arc M.involutive_seam).iseqv.trans hrel hr,
        M.len z + M.back (a z) + Θ', ⟨by linarith [hΘ'.1, M.len_pos z], by linarith [hΘ'.2]⟩, ?_⟩
      exact hd.trans (hshift Θ').symm

/-- **A seam reached without a crossing is on the same curve.** -/
theorem rel_of_simple {z w : Z} (hw : b w ≠ w) {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hs : SameParam (M.comp w) (M.comp z) (M.par w) (M.par z + dirSgn (M.out z) * Θ))
    (hsimple : ∀ θ ∈ Ioo 0 Θ, A.IsSimple (M.comp z) (M.par z + dirSgn (M.out z) * θ)) :
    M.Rel z w := by
  obtain ⟨z', hr, ⟨θ, hθ, he⟩ | ⟨hb, θ, hθ, he⟩⟩ | ⟨d, -, Θ', hΘ', hd⟩ :=
    M.exists_cover_or_dart z hΘ
  · rcases M.eq_of_mem_arc z' w hw θ hθ (hs.trans he) with rfl | rfl
    exacts [hr, (curveSetoid M.involutive_arc M.involutive_seam).iseqv.trans hr (M.rel_arc _)]
  · rcases M.eq_of_mem_seam z' w hb hw θ hθ (hs.trans he) with rfl | rfl
    exacts [hr, (curveSetoid M.involutive_arc M.involutive_seam).iseqv.trans hr (M.rel_seam _)]
  · exact absurd ((hsimple Θ' hΘ').of_sameParam hd) (A.not_isSimple_par d)

/-- **A curve without darts is a component without crossings.** -/
theorem exists_dart_or_isSimple (z : Z) :
    (∃ d, M.Rel z (M.dart d)) ∨ ∀ t, A.IsSimple (M.comp z) t := by
  refine or_iff_not_imp_left.2 fun hno t => ?_
  push Not at hno
  set s := dirSgn (M.out z)
  obtain ⟨n, hn⟩ := exists_int_gt (-(s * (t - M.par z)) / (2 * Real.pi))
  set Θ := s * (t - M.par z) + n * (2 * Real.pi) with hΘ
  have hΘ0 : 0 ≤ Θ := by
    have := (div_lt_iff₀ Real.two_pi_pos).1 hn
    linarith
  have htarget : SameParam (M.comp z) (M.comp z) t (M.par z + s * Θ) := by
    rcases Bool.eq_false_or_eq_true (M.out z) with h | h
    · refine ⟨rfl, -n, ?_⟩
      simp only [hΘ, s, h, dirSgn, if_true]
      push_cast
      ring
    · refine ⟨rfl, n, ?_⟩
      simp only [hΘ, s, h, dirSgn, Bool.false_eq_true, if_false]
      ring
  have hend : ∀ w, M.Rel z w → A.IsSimple (M.comp w) (M.par w) := fun w hw => by
    have hb : b w ≠ w := fun h => by
      obtain ⟨d, rfl⟩ := M.exists_dart w h
      exact hno d hw
    simpa using M.isSimple_seam w hb 0 ⟨le_rfl, (M.back_pos w hb).le⟩
  obtain ⟨z', hr, ⟨θ, hθ, he⟩ | ⟨hb, θ, hθ, he⟩⟩ | ⟨d, hr, -⟩ :=
    M.exists_cover_or_dart z hΘ0
  · refine IsSimple.of_sameParam ?_ (htarget.trans he)
    rcases hθ.1.eq_or_lt with rfl | h0
    · simpa using hend z' hr
    rcases hθ.2.eq_or_lt with rfl | h1
    · exact (hend (a z') ((curveSetoid M.involutive_arc M.involutive_seam).iseqv.trans hr
        (M.rel_arc _))).of_sameParam (M.sameParam_arc z').symm
    · exact M.isSimple_arc z' θ ⟨h0, h1⟩
  · exact (M.isSimple_seam z' hb θ hθ).of_sameParam (htarget.trans he)
  · exact absurd hr (hno d)

section Sides

variable {ι : Type} {L : ℕ} (N : A.PartData ι L)

/-- The region on the right of the arc of a marker. -/
def right (z : Z) : ι ⊕ Fin L → (P.Dart → ℤ) → ℤ :=
  N.rightValue (M.comp z) (M.par z + dirSgn (M.out z) * (M.len z / 2)) (dirSgn (M.out z))

/-- The regions on the right and on the left of the arc of a marker, seen along the curve. -/
def sides (z : Z) : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) × (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) :=
  if M.out z = true then (M.right N z, M.right N (a z)) else (M.right N (a z), M.right N z)

omit [Finite Z] in
/-- The left of an arc is the right of it run through backwards. -/
theorem right_arc (z : Z) : M.right N (a z) =
    N.rightValue (M.comp z) (M.par z + dirSgn (M.out z) * (M.len z / 2))
      (-dirSgn (M.out z)) := by
  rw [right, M.out_arc, dirSgn_not]
  refine N.rightValue_eq_of_sameParam ?_ _
  obtain ⟨hc, m, hm⟩ := M.sameParam_arc z
  refine ⟨hc, m, ?_⟩
  rw [M.len_arc]
  linarith

omit [Finite Z] in
/-- On the stretch back from a seam the region on the right is that of the arc, seen in the same
direction. -/
theorem right_eq_back {z : Z} (hz : b z ≠ z) {θ : ℝ} (hθ : θ ∈ Icc 0 (M.back z)) :
    N.rightValue (M.comp z) (M.par z - dirSgn (M.out z) * θ) (dirSgn (M.out z)) = M.right N z ∧
      N.rightValue (M.comp z) (M.par z - dirSgn (M.out z) * θ) (-dirSgn (M.out z)) =
        M.right N (a z) := by
  have hl := M.len_pos z
  have hlb := M.len_pos (b z)
  have hback := M.back_pos z hz
  obtain ⟨hc, m, hm⟩ := M.sameParam_seam z hz
  have hall : ∀ u ∈ Ioo (-(M.back z + M.len (b z))) (M.len z),
      A.IsSimple (M.comp z) (M.par z + dirSgn (M.out z) * u) := by
    intro u hu
    rcases lt_or_ge u (-M.back z) with h1 | h1
    · refine (M.isSimple_arc (b z) (-u - M.back z)
        ⟨by linarith, by linarith [hu.1]⟩).of_sameParam ?_
      rw [M.out_seam z hz, dirSgn_not]
      exact ⟨hc.symm, -m, by push_cast; linarith⟩
    rcases le_or_gt u 0 with h2 | h2
    · have := M.isSimple_seam z hz (-u) ⟨by linarith, by linarith⟩
      rwa [sub_eq_add_neg, ← mul_neg, neg_neg] at this
    · exact M.isSimple_arc z u ⟨h2, hu.2⟩
  have hs1 : dirSgn (M.out z) = 1 ∨ dirSgn (M.out z) = -1 := by
    cases M.out z <;> simp [dirSgn]
  have key : ∀ σ : ℝ, σ ≠ 0 → N.rightValue (M.comp z) (M.par z - dirSgn (M.out z) * θ) σ =
      N.rightValue (M.comp z) (M.par z + dirSgn (M.out z) * (M.len z / 2)) σ := by
    intro σ hσ
    rcases hs1 with h | h <;> rw [h] at hall ⊢
    · refine N.rightValue_eq_of_simple (a := M.par z - (M.back z + M.len (b z)))
        (b := M.par z + M.len z) (fun u hu => ?_) ⟨by linarith, by linarith⟩
        ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ (mul_self_pos.2 hσ)
      simpa using hall (u - M.par z) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · refine N.rightValue_eq_of_simple (a := M.par z - M.len z)
        (b := M.par z + (M.back z + M.len (b z))) (fun u hu => ?_) ⟨by linarith, by linarith⟩
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (mul_self_pos.2 hσ)
      simpa using hall (M.par z - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact ⟨key _ (dirSgn_ne_zero _),
    (key _ (neg_ne_zero.2 (dirSgn_ne_zero _))).trans (M.right_arc N z).symm⟩

omit [Finite Z] in
/-- Across a seam the regions continue. -/
theorem right_arc_seam {z : Z} (hz : b z ≠ z) : M.right N (a (b z)) = M.right N z := by
  have hz' : b (b z) ≠ b z := by rw [M.involutive_seam]; exact Ne.symm hz
  rw [← (M.right_eq_back N hz' ⟨le_rfl, (M.back_pos _ hz').le⟩).2,
    ← (M.right_eq_back N hz ⟨(M.back_pos z hz).le, le_rfl⟩).1, M.out_seam z hz, dirSgn_not,
    neg_neg, mul_zero, sub_zero]
  exact N.rightValue_eq_of_sameParam (M.sameParam_seam z hz) _

omit [Finite Z] in
/-- **The two sides are constant along a curve.** -/
theorem sides_eq_of_rel {z w : Z} (h : M.Rel z w) : M.sides N z = M.sides N w := by
  refine apply_eq_of_curveSetoid M.involutive_arc M.involutive_seam (M.sides N) (fun z => ?_)
    (fun z => ?_) h
  · unfold sides
    rw [M.out_arc, M.involutive_arc]
    cases M.out z <;> rfl
  · by_cases hz : b z = z
    · rw [hz]
    have h1 := M.right_arc_seam N hz
    have h2 : M.right N (a z) = M.right N (b z) := by
      have := M.right_arc_seam N (z := b z) (by rw [M.involutive_seam]; exact Ne.symm hz)
      rwa [M.involutive_seam] at this
    unfold sides
    rw [M.out_seam z hz, h1, h2]
    cases M.out z <;> rfl

variable [DecidableEq ι] [Finite ι]

omit [Finite Z] in
/-- On the right of the arc of a dart is the region on its side. -/
theorem right_dart (d : P.Dart) : M.right N (M.dart d) = N.sideValue d := by
  have hl : M.len (M.dart d) ≤ A.len d := by
    by_contra hc
    refine not_isSimple_end A d ?_
    have := M.isSimple_arc (M.dart d) (A.len d) ⟨A.len_pos d, not_le.1 hc⟩
    rwa [M.comp_dart, M.par_dart, M.out_dart, dirSgn_out] at this
  rw [right, M.comp_dart, M.par_dart, M.out_dart, dirSgn_out]
  exact N.rightValue_dart d ⟨by linarith [M.len_pos (M.dart d)],
    by linarith [M.len_pos (M.dart d)]⟩

omit [Finite Z] in
/-- The region on the right of an arc is one of the drawing. -/
theorem right_mem (z : Z) : M.right N z ∈ N.values :=
  N.rightValue_mem (M.isSimple_arc z _ ⟨by linarith [M.len_pos z], by linarith [M.len_pos z]⟩)
    (dirSgn_ne_zero _)

/-- On the left of the arc of a dart is the region on the side of the other dart. -/
theorem left_dart (d : P.Dart) : M.right N (a (M.dart d)) = N.sideValue (P.edge d) := by
  classical
  have := Fintype.ofFinite Z
  have h : M.Rel (M.dart d) (M.dart (P.edge d)) :=
    M.through_dart d ▸ curveSetoid_through _ _ (M.seam_dart d)
  have h1 := M.sides_eq_of_rel N h
  unfold sides at h1
  rw [M.out_dart, M.out_dart, o.out_edge, M.right_dart N d, M.right_dart N (P.edge d)] at h1
  cases hd : o.out d <;> simp only [hd, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    if_false, if_true, Prod.mk.injEq] at h1
  exacts [h1.1, h1.2]

end Sides

end Markers

end BarNatan

end
