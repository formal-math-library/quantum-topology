/-
The arcs of a drawing after a bigon has been removed from it.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.BigonChange
import Canon.Lemmas.Diagram.Raw.Drawing.RegionAgree

/-!
# The arcs after a bigon is removed

Let the second drawing be the first with a bigon removed in a compact set.  A parameter point that
is simple in the first drawing, or lies at one of the two crossings of the bigon, is simple in the
second.  So the stretches of the first drawing that follow one another along arcs and straight
through these two crossings lie in one arc of the second drawing, and two darts outside the set
that such a chain of stretches joins become the two ends of one arc.

## Main definitions and results

* `Diagram.RawPD.ComplexDrawing.eqvGen_of_comp_eq`: the darts on one curve are joined by arcs and
  straight passages.
* `Diagram.RawPD.ComplexDrawing.BigonChange.Corr`: a dart outside the set and the dart that it is
  in the second drawing.
* `Diagram.RawPD.ComplexDrawing.BigonChange.StretchOn`: the stretch of a dart lies in an arc of
  the second drawing.
* `Diagram.RawPD.ComplexDrawing.BigonChange.edge_eq_of_link`: darts outside that a chain joins
  become the ends of one arc.
-/

open Set

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}

section Arcs

variable (B : P'.ComplexDrawing o' k')

/-- The parameter point lies strictly inside the arc that starts at the dart. -/
def ArcOver (j : Fin k') (t : ℝ) (d : P'.Dart) : Prop :=
  o'.out d = true ∧ ∃ u ∈ Ioo 0 (B.step d), SameParam (B.comp d) j (B.par d + u) t

variable {B}

theorem ArcOver.unique {j : Fin k'} {t : ℝ} {d d' : P'.Dart} (h : B.ArcOver j t d)
    (h' : B.ArcOver j t d') : d = d' := by
  obtain ⟨hd, u, hu, hs⟩ := h
  obtain ⟨hd', u', hu', hs'⟩ := h'
  refine (B.eq_of_curve_eq_of_mem hd' hd (t₀ := B.par d' + u') (s := B.par d + u)
    ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ ⟨by linarith [hu.1], by linarith [hu.2]⟩ ?_).1
  exact (B.curve_eq_of_sameParam hs).trans (B.curve_eq_of_sameParam hs').symm

/-- An arc that meets an interval of simple parameter points covers all of it. -/
theorem ArcOver.spread {j : Fin k'} {a b t t' : ℝ} (hs : ∀ u ∈ Ioo a b, B.IsSimple j u)
    (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) {d : P'.Dart} (h : B.ArcOver j t d) :
    B.ArcOver j t' d := by
  obtain ⟨hd, u, hu, hc, m, hm⟩ := h
  have h₁ : B.par d - m * (2 * Real.pi) ≤ a := by
    by_contra hlt
    refine B.not_isSimple_par d ((hs (B.par d - m * (2 * Real.pi))
      ⟨not_le.1 hlt, by linarith [hu.1, ht.2]⟩).of_sameParam ⟨hc, m, ?_⟩)
    ring
  have h₂ : b ≤ B.par d + B.step d - m * (2 * Real.pi) := by
    by_contra hlt
    obtain ⟨hc', l, hl⟩ := B.sameParam_edge d hd
    refine B.not_isSimple_par (P'.edge d) ((hs (B.par d + B.step d - m * (2 * Real.pi))
      ⟨by linarith [hu.2, ht.1], not_le.1 hlt⟩).of_sameParam ⟨hc'.trans hc, l + m, ?_⟩)
    push_cast
    linarith
  exact ⟨hd, t' + m * (2 * Real.pi) - B.par d,
    ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, hc, m, by ring⟩

end Arcs

variable {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'}

/-- Two darts at one parameter point that point the same way are one dart. -/
theorem eq_of_sameParam_out {d e : P.Dart}
    (h : SameParam (A.comp d) (A.comp e) (A.par d) (A.par e)) (ho : o.out d = o.out e) :
    d = e := by
  by_cases hd : o.out d = true
  · exact A.eq_of_sameParam d e hd (ho ▸ hd) h
  · have h' : P.opp d = P.opp e := by
      refine A.eq_of_sameParam _ _ ?_ ?_
          (by rw [A.comp_opp, A.comp_opp, A.par_opp, A.par_opp]; exact h)
      · rw [o.out_opp]; simp [hd]
      · rw [o.out_opp, ← ho]; simp [hd]
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h'
    exact Prod.ext h₁ (add_right_cancel h₂)

theorem comp_edge (d : P.Dart) : A.comp (P.edge d) = A.comp d := (A.sameParam_arc d 0).1.symm

/-- Arcs and straight passages stay on one curve. -/
theorem comp_eq_of_eqvGen {d e : P.Dart}
    (h : Relation.EqvGen (fun a b => b = P.edge a ∨ b = P.opp a) d e) :
    A.comp d = A.comp e := by
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    exacts [(comp_edge a).symm, (A.comp_opp a).symm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The darts on one curve are joined by arcs and straight passages. -/
theorem eqvGen_of_comp_eq {d e : P.Dart} (h : A.comp d = A.comp e) :
    Relation.EqvGen (fun a b => b = P.edge a ∨ b = P.opp a) d e := by
  suffices key : ∀ d e : P.Dart, o.out d = true → o.out e = true → A.comp d = A.comp e →
      Relation.EqvGen (fun a b => b = P.edge a ∨ b = P.opp a) d e by
    have hout : ∀ x : P.Dart, ∃ x', o.out x' = true ∧
        Relation.EqvGen (fun a b => b = P.edge a ∨ b = P.opp a) x x' := fun x => by
      by_cases hx : o.out x = true
      · exact ⟨x, hx, .refl _⟩
      · exact ⟨P.opp x, by rw [o.out_opp]; simp [hx], .rel _ _ (.inr rfl)⟩
    obtain ⟨d', hd', hdd'⟩ := hout d
    obtain ⟨e', he', hee'⟩ := hout e
    refine .trans _ _ _ hdd' (.trans _ _ _ (key d' e' hd' he' ?_) (.symm _ _ hee'))
    exact (comp_eq_of_eqvGen hdd').symm.trans (h.trans (comp_eq_of_eqvGen hee'))
  intro d e hd he h
  let next : P.Dart → P.Dart := fun a => P.opp (P.edge a)
  let D : ℕ → P.Dart := fun n => next^[n] d
  let S : ℕ → ℝ := fun n => A.par d + ∑ m ∈ Finset.range n, A.step (D m)
  have hsucc : ∀ n, D (n + 1) = P.opp (P.edge (D n)) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hD : ∀ n, o.out (D n) = true := fun n => by
    induction n with
    | zero => exact hd
    | succ n ih => rw [hsucc]; exact opp_out_edge ih
  have hrel : ∀ n, Relation.EqvGen (fun a b => b = P.edge a ∨ b = P.opp a) d (D n) := fun n => by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [hsucc]
      exact .trans _ _ _ ih (.trans _ _ _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl)))
  have hS : ∀ n, SameParam (A.comp (D n)) (A.comp d) (A.par (D n)) (S n) := fun n => by
    induction n with
    | zero => exact ⟨rfl, 0, by simp [D, S]⟩
    | succ n ih =>
      obtain ⟨hc, m, hm⟩ := A.sameParam_edge (D n) (hD n)
      obtain ⟨l, hl⟩ := ih.2
      rw [hsucc, A.comp_opp, A.par_opp]
      refine ⟨hc.trans ih.1, m + l, ?_⟩
      simp only [S, Finset.sum_range_succ]
      push_cast
      simp only [S] at hl
      linarith
  obtain ⟨e₀, he₀, hmin⟩ := (Finset.univ.filter fun a : P.Dart => o.out a = true).exists_min_image
    A.step ⟨d, by simp [hd]⟩
  have hpos : 0 < A.step e₀ := A.step_pos _ (Finset.mem_filter.1 he₀).2
  have hgrow : ∀ n : ℕ, A.par d + n * A.step e₀ ≤ S n := fun n => by
    have : (n : ℝ) * A.step e₀ ≤ ∑ m ∈ Finset.range n, A.step (D m) := by
      simpa using Finset.card_nsmul_le_sum (Finset.range n) (fun m => A.step (D m)) (A.step e₀)
        fun m _ => hmin _ (by simp [hD m])
    simp only [S]
    linarith
  obtain ⟨q, hq⟩ := exists_int_gt ((A.par d - A.par e) / (2 * Real.pi))
  set u := A.par e + q * (2 * Real.pi)
  have hu : A.par d ≤ u := by
    have := (div_lt_iff₀ Real.two_pi_pos).1 hq
    simp only [u]; linarith
  obtain ⟨n, hn, hn'⟩ : ∃ n, S n ≤ u ∧ u < S (n + 1) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ n, S n ≤ u := fun n => by
      induction n with
      | zero => simpa [S] using hu
      | succ n ih => exact hno n ih
    obtain ⟨n, hn⟩ := exists_nat_gt ((u - A.par d) / A.step e₀)
    have := (div_lt_iff₀ hpos).1 hn
    linarith [hgrow n, hlt n]
  obtain ⟨hc, l, hl⟩ := hS n
  rcases hn.eq_or_lt with heq | hlt
  · have hne : D n = e := A.eq_of_sameParam _ _ (hD n) he
      ⟨hc.trans h, l + q, by push_cast; linarith⟩
    exact hne ▸ hrel n
  · exfalso
    have hstep : S (n + 1) = S n + A.step (D n) := by
      simp [S, Finset.sum_range_succ, add_assoc]
    refine A.not_isSimple_par e ((A.isSimple_of_mem (hD n) (θ := u - S n)
      ⟨by linarith, by linarith⟩).of_sameParam ⟨(hc.trans h).symm, -l - q, ?_⟩)
    push_cast
    linarith

namespace BigonChange

variable (W : BigonChange A B)

/-- The dart outside the set is that dart of the second drawing. -/
def Corr (d : P.Dart) (d' : P'.Dart) : Prop :=
  A.point d ∉ W.K ∧ SameParam (B.comp d') (W.component (A.comp d)) (B.par d') (A.par d) ∧
    o'.out d' = o.out d

/-- The stretch of the dart lies inside the arc of the second drawing that starts at that dart. -/
def StretchOn (w : P.Dart) (d' : P'.Dart) : Prop :=
  ∀ θ ∈ Ioo 0 (A.len w),
    B.ArcOver (W.component (A.comp w)) (A.par w + o.sgn w * θ) d'

/-- One step along an arc or straight through a crossing of the bigon. -/
def Step (a b : P.Dart) : Prop := b = P.edge a ∨ A.point a ∈ W.K ∧ b = P.opp a

/-- Simple points and the points in the set are simple in the second drawing. -/
theorem isSimple_component {i : Fin k} {t : ℝ} (h : A.IsSimple i t ∨ A.curve i t ∈ W.K) :
    B.IsSimple (W.component i) t := by
  by_cases hin : B.curve (W.component i) t ∈ W.K
  · exact W.isSimple _ _ hin
  have heq := W.agree i t (.inr hin)
  have hout : A.curve i t ∉ W.K := heq ▸ hin
  have hA := h.resolve_right hout
  intro j u hj
  obtain ⟨j, rfl⟩ := W.component.surjective j
  have hj' := W.agree j u (.inr (hj ▸ hin))
  obtain ⟨hc, hm⟩ := hA j u (hj'.symm.trans (hj.trans heq))
  exact ⟨congrArg W.component hc, hm⟩

variable {W}

theorem Corr.eq_left {d e : P.Dart} {d' : P'.Dart} (h : W.Corr d d') (h' : W.Corr e d') :
    d = e := by
  obtain ⟨-, ⟨hc, m, hm⟩, ho⟩ := h
  obtain ⟨-, ⟨hc', m', hm'⟩, ho'⟩ := h'
  exact eq_of_sameParam_out ⟨W.component.injective (hc.symm.trans hc'), m' - m,
    by push_cast; linarith⟩ (ho.symm.trans ho')

theorem Corr.eq_right {d : P.Dart} {d' e' : P'.Dart} (h : W.Corr d d') (h' : W.Corr d e') :
    d' = e' := by
  obtain ⟨-, ⟨hc, m, hm⟩, ho⟩ := h
  obtain ⟨-, ⟨hc', m', hm'⟩, ho'⟩ := h'
  exact eq_of_sameParam_out ⟨hc.trans hc'.symm, m - m', by push_cast; linarith⟩
    (ho.trans ho'.symm)

theorem Corr.sgn {d : P.Dart} {d' : P'.Dart} (h : W.Corr d d') : o'.sgn d' = o.sgn d := by
  simp only [Orientation.sgn, h.2.2]

theorem Corr.velocity {d : P.Dart} {d' : P'.Dart} (h : W.Corr d d') :
    B.velocity (B.comp d') (B.par d') = A.velocity (A.comp d) (A.par d) := by
  rw [B.velocity_eq_of_sameParam h.2.1]
  exact velocity_eq_of_agree W.isCompact.isClosed (fun u hu => W.agree _ u (.inl hu)) h.1

/-- The next darts at the two crossings correspond. -/
theorem Corr.rot {d : P.Dart} {d' : P'.Dart} (h : W.Corr d d') :
    W.Corr (P.rot d) (P'.rot d') := by
  have hd := h.1
  have hpt : A.point (P.rot d) ∉ W.K := by rwa [A.point_rot]
  have hB : B.point d' = A.point d := (B.curve_eq_of_sameParam h.2.1).trans (W.agree _ _ (.inl hd))
  have hcur : B.curve (W.component (A.comp (P.rot d))) (A.par (P.rot d)) =
      B.curve (B.comp d') (B.par d') :=
    ((W.agree _ _ (.inl hpt)).trans (A.point_rot d)).trans hB.symm
  have hsame : SameParam (B.comp (P'.rot d')) (W.component (A.comp (P.rot d)))
      (B.par (P'.rot d')) (A.par (P.rot d)) := by
    rcases B.sameParam_of_curve_eq d' _ _ hcur with ⟨hc, m, hm⟩ | ⟨hc, m, hm⟩
    · obtain ⟨-, ⟨hc', m', hm'⟩, -⟩ := h
      refine absurd ⟨W.component.injective (hc.trans hc').symm, -m - m', ?_⟩
        (A.not_sameParam_rot d)
      push_cast
      linarith
    · exact ⟨hc.symm, -m, by push_cast; linarith⟩
  refine ⟨hpt, hsame, ?_⟩
  have hv : B.velocity (B.comp (P'.rot d')) (B.par (P'.rot d')) =
      A.velocity (A.comp (P.rot d)) (A.par (P.rot d)) := by
    rw [B.velocity_eq_of_sameParam hsame]
    exact velocity_eq_of_agree W.isCompact.isClosed (fun u hu => W.agree _ u (.inl hu)) hpt
  have h₁ := A.cross_pos d
  have h₂ := B.cross_pos d'
  rw [h.velocity, hv, h.sgn, ComplexCurve.cross_real_mul_left,
    ComplexCurve.cross_real_mul_right] at h₂
  rw [ComplexCurve.cross_real_mul_left, ComplexCurve.cross_real_mul_right] at h₁
  by_contra hne
  have hs : o'.sgn (P'.rot d') = -o.sgn (P.rot d) := by
    unfold Orientation.sgn
    revert hne
    cases o'.out (P'.rot d') <;> cases o.out (P.rot d) <;> simp
  rw [hs] at h₂
  nlinarith

theorem stretchOn_of_arcOver {w : P.Dart} {d' : P'.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len w))
    (h : B.ArcOver (W.component (A.comp w)) (A.par w + o.sgn w * θ) d') :
    W.StretchOn w d' := by
  intro θ' hθ'
  rcases o.sgn_eq_or w with hs | hs
  · rw [hs] at h ⊢
    refine h.spread (a := A.par w) (b := A.par w + A.len w) (fun u hu => ?_)
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
    refine W.isSimple_component (.inl ?_)
    have := A.isSimple_arc w (θ := u - A.par w) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [hs, one_mul, add_sub_cancel] at this
  · rw [hs] at h ⊢
    refine h.spread (a := A.par w - A.len w) (b := A.par w) (fun u hu => ?_)
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩
    refine W.isSimple_component (.inl ?_)
    have := A.isSimple_arc w (θ := A.par w - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rwa [hs, neg_one_mul, neg_sub, add_sub_cancel] at this

/-- The stretch of a dart outside lies in the arc at the dart that it is. -/
theorem Corr.stretchOn {d : P.Dart} {d' : P'.Dart} (h : W.Corr d d') :
    ∃ f, (f = d' ∨ f = P'.edge d') ∧ W.StretchOn d f := by
  obtain ⟨θ, hθ, hθA, hθB⟩ : ∃ θ, 0 < θ ∧ θ < A.len d ∧ θ < B.len d' := by
    refine ⟨min (A.len d) (B.len d') / 2, ?_⟩
    have := min_le_left (A.len d) (B.len d')
    have := min_le_right (A.len d) (B.len d')
    have := lt_min (A.len_pos d) (B.len_pos d')
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨-, ⟨hc, m, hm⟩, -⟩ := id h
  by_cases hd : o'.out d' = true
  · refine ⟨d', .inl rfl, stretchOn_of_arcOver ⟨hθ, hθA⟩ ⟨hd, θ, ?_, hc, m, ?_⟩⟩
    · rw [len, if_pos hd] at hθB
      exact ⟨hθ, hθB⟩
    · rw [← h.sgn, o'.sgn_of_out hd]
      linarith
  · have he := out_edge_of_not_out (o := o') hd
    obtain ⟨hc', l, hl⟩ := B.sameParam_arc d' θ
    rw [o'.sgn_of_out he, one_mul] at hl
    refine ⟨P'.edge d', .inr rfl, stretchOn_of_arcOver ⟨hθ, hθA⟩
      ⟨he, B.len d' - θ, ?_, hc'.symm.trans hc, m - l, ?_⟩⟩
    · have := B.len_edge d'
      rw [len, if_pos he] at this
      constructor <;> linarith
    · rw [← h.sgn]
      push_cast
      linarith

theorem StretchOn.edge {w : P.Dart} {f : P'.Dart} (h : W.StretchOn w f) :
    W.StretchOn (P.edge w) f := by
  intro θ hθ
  rw [A.len_edge] at hθ
  obtain ⟨ho, u, hu, hc, m, hm⟩ := h (A.len w - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  obtain ⟨-, l, hl⟩ := A.sameParam_arc w (A.len w - θ)
  rw [sub_sub_cancel] at hl
  refine ⟨ho, u, hu, by rw [comp_edge]; exact hc, m + l, ?_⟩
  push_cast
  linarith

/-- Straight through a crossing of the bigon the arc is the same. -/
theorem StretchOn.opp {w : P.Dart} {f : P'.Dart} (h : W.StretchOn w f)
    (hw : A.point w ∈ W.K) : W.StretchOn (P.opp w) f := by
  intro θ hθ
  have hl := A.len_pos w
  have h₀ := h (A.len w / 2) ⟨by linarith, by linarith⟩
  rw [A.comp_opp, A.par_opp, o.sgn_opp]
  rcases o.sgn_eq_or w with hs | hs
  · rw [hs] at h₀ ⊢
    refine h₀.spread (a := A.par w - A.len (P.opp w)) (b := A.par w + A.len w) (fun u hu => ?_)
      ⟨by linarith [hθ.1, hθ.2], by linarith⟩ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    refine W.isSimple_component ?_
    rcases lt_trichotomy u (A.par w) with hlt | rfl | hgt
    · have := A.isSimple_arc (P.opp w) (θ := A.par w - u) ⟨by linarith, by linarith [hu.1]⟩
      rw [A.comp_opp, A.par_opp, o.sgn_opp, hs, neg_one_mul, neg_sub, add_sub_cancel] at this
      exact .inl this
    · exact .inr hw
    · have := A.isSimple_arc w (θ := u - A.par w) ⟨by linarith, by linarith [hu.2]⟩
      rw [hs, one_mul, add_sub_cancel] at this
      exact .inl this
  · rw [hs] at h₀ ⊢
    refine h₀.spread (a := A.par w - A.len w) (b := A.par w + A.len (P.opp w)) (fun u hu => ?_)
      ⟨by linarith, by linarith [hθ.1, hθ.2]⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    refine W.isSimple_component ?_
    rcases lt_trichotomy u (A.par w) with hlt | rfl | hgt
    · have := A.isSimple_arc w (θ := A.par w - u) ⟨by linarith, by linarith [hu.1]⟩
      rw [hs, neg_one_mul, neg_sub, add_sub_cancel] at this
      exact .inl this
    · exact .inr hw
    · have := A.isSimple_arc (P.opp w) (θ := u - A.par w) ⟨by linarith, by linarith [hu.2]⟩
      rw [A.comp_opp, A.par_opp, o.sgn_opp, hs, neg_neg, one_mul, add_sub_cancel] at this
      exact .inl this

theorem stretchOn_iff_of_link {a b : P.Dart} (h : Relation.EqvGen W.Step a b) (f : P'.Dart) :
    W.StretchOn a f ↔ W.StretchOn b f := by
  induction h with
  | rel a b h =>
    rcases h with rfl | ⟨ha, rfl⟩
    · exact ⟨fun h => h.edge, fun h => by simpa only [P.edge_edge] using h.edge⟩
    · refine ⟨fun h => h.opp ha, fun h => ?_⟩
      have hopp : P.opp (P.opp a) = a :=
        Prod.ext rfl ((by decide : ∀ i : ZMod 4, i + 2 + 2 = i) a.2)
      have := h.opp (by simpa only [point, A.comp_opp, A.par_opp] using ha)
      rwa [hopp] at this
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Darts outside that a chain joins become the ends of one arc.** -/
theorem edge_eq_of_link {a b : P.Dart} {a' b' : P'.Dart} (ha : W.Corr a a') (hb : W.Corr b b')
    (h : Relation.EqvGen W.Step a b) (hne : a ≠ b) : P'.edge a' = b' := by
  obtain ⟨f, hf, hfa⟩ := ha.stretchOn
  obtain ⟨g, hg, hgb⟩ := hb.stretchOn
  have hl := A.len_pos b
  obtain rfl : g = f := (hgb (A.len b / 2) ⟨by linarith, by linarith⟩).unique
    ((stretchOn_iff_of_link h f).1 hfa (A.len b / 2) ⟨by linarith, by linarith⟩)
  have hne' : a' ≠ b' := fun e => hne (ha.eq_left (e ▸ hb))
  rcases hf with rfl | rfl <;> rcases hg with e | e
  · exact absurd e hne'
  · rw [e, P'.edge_edge]
  · exact e
  · exact absurd (by rw [← P'.edge_edge a', e, P'.edge_edge]) hne'

end BigonChange

end Diagram.RawPD.ComplexDrawing

end
