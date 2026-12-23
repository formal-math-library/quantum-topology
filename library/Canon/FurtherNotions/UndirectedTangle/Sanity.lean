/-
Tests for framed tangles without directions.
-/
import Canon.Lemmas.Supplements.Tangle.TransversalFamily
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Framed
import Canon.Lemmas.Tangle.BandAssembly
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.FramingClass
import Canon.Lemmas.Tangle.Ribbon.ClassInvariants
import Canon.Lemmas.Tangle.WordExamples
import Canon.FurtherNotions.UndirectedTangle
import Canon.Tangle.Category.Sanity

/-!
# Tests for framed tangles without directions

* Directions do not matter (`mk_crossing_eq`), but the two crossings are different tangles
  (`mk_crossing_ne`), and ribbons with different numbers of full turns are different
  (`mk_twist_eq_iff`).
* Isotopies with fixed end points give the same tangles (`mk_eq_mk_iff`), and isotopic tangles have
  the same numbers of components (`components_eq`).
* There are tangles with `m` ends at the bottom and `n` at the top exactly when `m + n` is even
  (`nonempty_iff`).
* Two tangles have exactly one composite (`existsUnique_isComp`), and composition is associative
  with vertical strands as units (`isComp_iff_isComp`, `isComp_strands`).
* A maximum on top of a minimum is a circle (`isComp_halfCup_halfCap`), and two opposite crossings
  on top of each other are isotopic to vertical strands (`isComp_crossing`).
* The tangles are those of diagrams in rows up to the framed Turaev moves (`exists_equiv`).
* A strand that is tangent to the faces at its ends is no member (`exists_not_meetsFaces`), but
  every framed tangle is isotopic to a member (`exists_fixedEndIsotopic_meetsFaces`), and isotopies
  through members give the same tangles (`mk_eq_mk_iff_exists_family`).
* The ribbons of a member end in intervals parallel to the `x`-axis (`exists_ribbon`).
-/

namespace FurtherNotions.UndirectedTangleSanity

open Autonomous.WordCat (Slab Gen)
open TangleB (FramedHom)
open UndirectedTangle

variable {k l m n : ℕ}

/-! ### What a tangle forgets and what it keeps -/

/-- A crossing as the tangle of a class. -/
theorem mk_crossing (pos s t s' t' : Bool) (h) :
    (mk (FramedTangleB.crossing pos s t) h : UndirectedTangle 2 2) =
      ofClass (FramedHom.crossing pos s' t') rfl rfl := by
  obtain ⟨s, rfl⟩ := Bool.not_bijective.surjective s
  obtain ⟨t, rfl⟩ := Bool.not_bijective.surjective t
  exact (ofClass_eq_mk (f := FramedHom.crossing pos s t) (FramedHom.isClassOf_mk _ _) rfl rfl
    h).symm.trans (ofClass_eq_iff.2 (FramedHom.hasSameFraming_crossing pos s t s' t'))

/-- **Directions do not matter**: a crossing is the same tangle for all directions of its
strands. -/
theorem mk_crossing_eq (pos s t s' t' : Bool) (h h') :
    (mk (FramedTangleB.crossing pos s t) h : UndirectedTangle 2 2) =
      mk (FramedTangleB.crossing pos s' t') h' :=
  (mk_crossing pos s t true true h).trans (mk_crossing pos s' t' true true h').symm

/-- **The two crossings are not isotopic**, whatever the directions of their strands are. -/
theorem mk_crossing_ne (s t s' t' : Bool) (h h') :
    (mk (FramedTangleB.crossing true s t) h : UndirectedTangle 2 2) ≠
      mk (FramedTangleB.crossing false s' t') h' := by
  rw [mk_crossing true s t true true, mk_crossing false s' t' true true, Ne, ofClass_eq_iff]
  intro e
  obtain ⟨r, hr⟩ := e.exists_isClassOf_reverse_circles (FramedHom.isClassOf_mk _ _)
  rw [Subsingleton.elim r fun _ => false, FramedTangleB.reverse_false] at hr
  exact FramedHom.crossing_true_ne_false true true ((FramedHom.isClassOf_mk _ _).eq hr)

/-- **The framing is kept**: vertical ribbons with `k` and with `l` full turns are different tangles
for `k ≠ l`. -/
theorem mk_twist_eq_iff (k l : ℤ) (h h') :
    (mk (FramedTangleB.twist k) h : UndirectedTangle 1 1) = mk (FramedTangleB.twist l) h' ↔
      k = l := by
  refine ⟨fun e => ?_, fun e => by subst e; rfl⟩
  rw [← ofClass_eq_mk (FramedHom.isClassOf_mk _ (FramedHom.twist_hasEnds k)) rfl rfl h,
    ← ofClass_eq_mk (FramedHom.isClassOf_mk _ (FramedHom.twist_hasEnds l)) rfl rfl h',
    ofClass_eq_iff] at e
  obtain ⟨r, hr⟩ := e.exists_isClassOf_reverse_circles
    (FramedHom.isClassOf_mk _ (FramedHom.twist_hasEnds k))
  rw [Subsingleton.elim r fun _ => false, FramedTangleB.reverse_false] at hr
  exact (FramedHom.mk_twist_eq_mk_twist_iff k l).1
    ((FramedHom.isClassOf_mk _ (FramedHom.twist_hasEnds k)).eq hr)

/-- **Fixed ends give the same tangles**: two framed tangles in one box with the same end points are
the same tangle exactly when the first one, with some components reversed, is isotopic to the second
one with fixed end points. -/
theorem mk_eq_mk_iff {a c : ℕ} {T T' : FramedTangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (he : Set.range T.toTangleB.endPoint = Set.range T'.toTangleB.endPoint) (h h') :
    (mk T h : UndirectedTangle m n) = mk T' h' ↔ ∃ s r, (T.reverse s r).FixedEndIsotopic T' := by
  constructor
  · intro e
    rw [← ofClass_eq_mk (FramedHom.isClassOf_mk T ⟨rfl, rfl⟩) h.1 h.2.1 h,
      ← ofClass_eq_mk (FramedHom.isClassOf_mk T' ⟨rfl, rfl⟩) h'.1 h'.2.1 h', ofClass_eq_iff] at e
    obtain ⟨s, r, hr⟩ := e.exists_isClassOf_reverse (FramedHom.isClassOf_mk T ⟨rfl, rfl⟩)
    exact ⟨s, r, (hr.freeEndIsotopic
      (FramedHom.isClassOf_mk T' ⟨rfl, rfl⟩)).fixedEndIsotopic_of_endPoints_eq hw hh
        ((TangleB.range_endPoint_congr (T := T.toTangleB.reverse s r) (T' := T.toTangleB) rfl
          (TangleB.carrier_reverse _ s r)).trans he)⟩
  · rintro ⟨s, r, hr⟩
    have hi := hr.isotopic.freeEndIsotopic
    exact (Quot.sound ⟨a, c, T, T.reverse s r, rfl, rfl,
      .inr ⟨rfl, rfl, (T.framing_reverse s r).symm⟩⟩ :
        mk T h = mk (T.reverse s r) ⟨hi.botWord_eq ▸ h'.1, hi.topWord_eq ▸ h'.2.1,
          Supplements.transversalEnds_reverse h.2.2 s r⟩).trans
      (Quot.sound ⟨a, c, _, _, rfl, rfl, .inl hi⟩)

/-- **Components**: isotopic tangles have the same numbers of arcs and of closed components. -/
theorem components_eq {a c a' c' : ℕ} {T : FramedTangleB a c} {T' : FramedTangleB a' c'} {h h'}
    (e : (mk T h : UndirectedTangle m n) = mk T' h') : a = a' ∧ c = c' := by
  have key := congrArg (Quot.lift (fun S => (S.1.1, S.1.2.1)) (by
    rintro _ _ ⟨a, c, T, T', h, h', -⟩
    rw [h, h'])) e
  exact Prod.ext_iff.1 key

/-! ### Ends -/

/-- The number of ends of a class is even. -/
theorem even_length_add_length {v w : List Bool} (f : FramedHom v w) :
    Even (v.length + w.length) := by
  obtain ⟨W, h, -⟩ := FramedHom.stacking.exists_wordClass_eq f
  clear f
  induction W generalizing v with
  | nil => exact h ▸ ⟨_, rfl⟩
  | cons x W ih =>
    obtain ⟨rfl, h⟩ := h
    have := ih h
    obtain ⟨l, g | s | s, r⟩ := x <;> simp [Slab.src, Slab.tgt, Gen.dom, Gen.cod] at this ⊢ <;>
      grind

/-- If `m + n` is even, then some tangle has `m` ends at the bottom and `n` at the top. -/
theorem nonempty_of_even : ∀ {m n : ℕ}, Even (m + n) → Nonempty (UndirectedTangle m n)
  | m + 2, n, h => by
    obtain ⟨x⟩ := nonempty_of_even (m := m) (n := n) (by grind)
    exact ⟨tensor x (ofClass (FramedHom.cap true) rfl rfl : UndirectedTangle 2 0)⟩
  | m, n + 2, h => by
    obtain ⟨x⟩ := nonempty_of_even (m := m) (n := n) (by grind)
    exact ⟨tensor x (ofClass (FramedHom.cup true) rfl rfl : UndirectedTangle 0 2)⟩
  | 0, 0, _ => ⟨strands 0⟩
  | 1, 1, _ => ⟨strands 1⟩
  | 0, 1, h => by simp at h
  | 1, 0, h => by simp at h

/-- **Ends come in pairs**: there are tangles with `m` ends at the bottom and `n` at the top exactly
when `m + n` is even. -/
theorem nonempty_iff : Nonempty (UndirectedTangle m n) ↔ Even (m + n) := by
  refine ⟨fun ⟨x⟩ => ?_, nonempty_of_even⟩
  obtain ⟨v, w, f, rfl, rfl, -⟩ := exists_ofClass x
  exact even_length_add_length f

/-! ### Composites -/

/-- **Composites**: two tangles have exactly one composite. -/
theorem existsUnique_isComp (f : UndirectedTangle k m) (g : UndirectedTangle m n) :
    ∃! h, IsComp f g h :=
  UndirectedTangle.existsUnique_isComp f g

/-- **Composition is associative.** -/
theorem isComp_iff_isComp {f : UndirectedTangle k l} {g : UndirectedTangle l m}
    {h : UndirectedTangle m n} {x : UndirectedTangle k m} {y : UndirectedTangle l n}
    {z : UndirectedTangle k n} (hx : IsComp f g x) (hy : IsComp g h y) :
    IsComp x h z ↔ IsComp f y z := by
  rw [isComp_iff, isComp_iff, isComp_iff.1 hx, isComp_iff.1 hy, comp_assoc]

/-- **Vertical strands are units.** -/
theorem isComp_strands (f g : UndirectedTangle m n) (h h') :
    (IsComp (mk (FramedTangleB.strands (.replicate m true)) h) f g ↔ g = f) ∧
      (IsComp f (mk (FramedTangleB.strands (.replicate n true)) h') g ↔ g = f) :=
  ⟨isComp_iff.trans (by rw [show mk _ h = strands m from rfl, strands_comp]),
    isComp_iff.trans (by rw [show mk _ h' = strands n from rfl, comp_strands])⟩

/-- **Isotopy**: two opposite crossings on top of each other are isotopic to vertical strands. -/
theorem isComp_crossing (pos s t s' t' : Bool) (h h' h'') :
    IsComp (mk (FramedTangleB.crossing pos s t) h : UndirectedTangle 2 2)
      (mk (FramedTangleB.crossing (!pos) s' t') h')
      (mk (FramedTangleB.strands [true, true]) h'' : UndirectedTangle 2 2) := by
  rw [mk_crossing pos s t true true, mk_crossing (!pos) s' t' true true,
    ← ofClass_eq_mk ⟨FramedTangleB.strands_hasEnds _, FramedHom.strands_eq_mk _⟩ rfl rfl,
    ← FramedHom.crossing_inv_of_isComp (fun f g h => (FramedHom.isComp_iff f g h).1) pos true true]
  exact isComp_ofClass_iff.2 rfl

/-- **Closing up**: a maximum on top of a minimum is a circle. -/
theorem isComp_halfCup_halfCap (h h' h'') :
    IsComp (mk FramedTangleB.halfCup h : UndirectedTangle 0 2)
      (mk FramedTangleB.halfCap h' : UndirectedTangle 2 0) (mk FramedTangleB.ring h'') :=
  ⟨_, _, _, _, _, _, _, _, _, h, h', h'', rfl, rfl, rfl,
    (TangleB.CategorySanity.isProduct_iff_of_isBlackboard FramedTangleB.halfCap_isBlackboard
      FramedTangleB.halfCup_isBlackboard FramedTangleB.ring_isBlackboard).2
      FramedTangleB.isProduct_toTangle_halfCap_halfCup⟩

/-! ### Diagrams -/

/-- **Agreement with diagrams**: the framed tangles without directions are the diagrams in rows up
to the framed Turaev moves, with composites for composites. -/
theorem exists_equiv : ∃ e : ∀ m n, Published3.UnorientedFramedTangle m n ≃ UndirectedTangle m n,
    ∀ {k m n} (x : Published3.UnorientedFramedTangle k m)
      (y : Published3.UnorientedFramedTangle m n), IsComp (e k m x) (e m n y) (e k n (x.comp y)) :=
  ⟨framedEquiv, fun x y => isComp_iff.2 (framedEquiv_comp x y)⟩

end FurtherNotions.UndirectedTangleSanity

/-! ### Transversality -/

namespace Supplements.UndirectedTangleSanity

open FurtherNotions (UndirectedTangle)
open scoped ContDiff

/-- The velocity of the curve `(1 + t, 0, t² (3 - 2 t))`: it is horizontal for `t = 0` and for
`t = 1`. -/
theorem deriv_flatCurve (t : ℝ) :
    deriv (fun t : ℝ => ((1 + t, 0, t ^ 2 * (3 - 2 * t)) : ℝ × ℝ × ℝ)) t =
      (1, 0, 6 * t * (1 - t)) := by
  refine (((hasDerivAt_id t).const_add 1).prodMk ((hasDerivAt_const t 0).prodMk
    ((((hasDerivAt_id' t).pow 2).mul
      (((hasDerivAt_id' t).const_mul 2).const_sub 3)).congr_deriv ?_))).deriv
  simp
  ring

/-- A strand from the bottom to the top that leaves the bottom face horizontally and reaches the top
face horizontally, with the framing towards the reader. -/
noncomputable def flatStrand : FramedTangleB 1 0 where
  width := 3
  height := 1
  width_pos := by norm_num
  height_pos := one_pos
  arc _ t := (1 + t, 0, t ^ 2 * (3 - 2 * t))
  circle j := j.elim0
  arc_contDiff _ := by fun_prop
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero _ t _ h := one_ne_zero (congrArg Prod.fst ((deriv_flatCurve t).symm.trans h))
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t _ t' _ h := ⟨Subsingleton.elim i i', add_left_cancel (congrArg Prod.fst h)⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox _ t ht := by
    obtain ⟨h₀, h₁⟩ := ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · linarith
    · linarith
    · norm_num
    · norm_num
    · exact mul_pos (by positivity) (by linarith)
    · nlinarith [mul_pos (pow_pos (sub_pos.2 h₁) 2) (show 0 < 1 + 2 * t by linarith)]
  circle_mem_openBox j := j.elim0
  arc_zero_mem _ := by norm_num [TangleB.endLines]
  arc_one_mem _ := by norm_num [TangleB.endLines]
  arcFrame _ _ := (0, -1, 0)
  circleFrame j := j.elim0
  arcFrame_not_tangent _ t _ r h := by
    rw [deriv_flatCurve] at h
    simp at h
  arcFrame_zero _ := rfl
  arcFrame_one _ := rfl
  arcFrame_contDiff _ := contDiff_const
  circleFrame_not_tangent j := j.elim0
  circleFrame_periodic j := j.elim0
  circleFrame_contDiff j := j.elim0

/-- **Tangent ends are excluded**: some ribbon with one end on each face is no member, as it is
tangent to the faces there. -/
theorem exists_not_meetsFaces : ∃ T : FramedTangleB 1 0,
    T.botWord.length = 1 ∧ T.topWord.length = 1 ∧ ¬ MeetsFaces 1 1 T := by
  have hl : ∀ top, (flatStrand.faceWord top).length = 1 := fun top => by
    classical
    rw [TangleB.length_faceWord, Finset.card_eq_one]
    refine ⟨(0, top), Finset.ext fun ⟨i, b⟩ => ?_⟩
    have hb : flatStrand.IsTopEnd (i, b) ↔ b = true := by
      cases b <;> norm_num [TangleB.IsTopEnd, TangleB.endPoint, flatStrand]
    rw [Finset.mem_filter, hb, Finset.mem_singleton, Subsingleton.elim i 0]
    cases b <;> cases top <;> simp
  refine ⟨flatStrand, hl false, hl true, fun h => (h.2.2 0).1 ?_⟩
  exact (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (deriv_flatCurve 0)).trans (by simp)

/-- **Nothing is lost**: every framed tangle is isotopic, with fixed end points, to one that is
transversal to the faces. -/
theorem exists_fixedEndIsotopic_meetsFaces {a c : ℕ} (T : FramedTangleB a c) :
    ∃ T' : FramedTangleB a c, T.FixedEndIsotopic T' ∧
      MeetsFaces T.botWord.length T.topWord.length T' := by
  obtain ⟨T', i, h⟩ := T.exists_fixedEndIsotopic_transversal
  exact ⟨T', i, congrArg _ i.toTangleB.botWord_eq.symm, congrArg _ i.toTangleB.topWord_eq.symm, h⟩

/-- **Isotopies through members suffice**: two members in one box with the same end points are the
same tangle exactly when the first one, with some components reversed, is joined to the second one
by a smooth family of members with fixed end points. -/
theorem mk_eq_mk_iff_exists_family {m n a c : ℕ} {T T' : FramedTangleB a c}
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (he : Set.range T.toTangleB.endPoint = Set.range T'.toTangleB.endPoint) (h h') :
    (UndirectedTangle.mk T h : UndirectedTangle m n) = UndirectedTangle.mk T' h' ↔
      ∃ s r, ∃ F : ℝ → FramedTangleB a c, FramedTangleB.IsSmoothFamily F ∧
        TangleB.HasFixedEnds (fun t => (F t).toTangleB) ∧ (T.reverse s r).IsReparam (F 0) ∧
          (F 1).IsReparam T' ∧ ∀ t, MeetsFaces m n (F t) := by
  rw [FurtherNotions.UndirectedTangleSanity.mk_eq_mk_iff hw hh he]
  refine exists_congr fun s => exists_congr fun r => ⟨fun i => ?_, ?_⟩
  · obtain ⟨F, hF, hE, h₀, h₁, ht⟩ :=
      exists_transversal_framed_family i (transversalEnds_reverse h.2.2 s r) h'.2.2
    have hw := fun t => TangleB.HasFixedEnds.botWord_topWord_eq hF.1 hE t
    have e := h₁.toTangleB
    exact ⟨F, hF, hE, h₀, h₁, fun t =>
      ⟨by rw [(hw t).1, ← (hw 1).1, e.botWord_eq, h'.1],
        by rw [(hw t).2, ← (hw 1).2, e.topWord_eq, h'.2.1], ht t⟩⟩
  · rintro ⟨F, hF, hE, h₀, h₁, -⟩
    exact ⟨F, hF, hE, h₀, h₁⟩

/-- **The ribbons end in intervals of the `x`-axis.** Every arc of a member is the core of a ribbon
out of whose surface the framing vectors point and whose ends lie along the `x`-axis: the ribbon has
the direction `w t` at the point of parameter `t` of the arc. -/
theorem exists_ribbon {m n a c : ℕ} {T : FramedTangleB a c} (h : MeetsFaces m n T) (i : Fin a) :
    ∃ w : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ w ∧ (w 0).2 = 0 ∧ (w 1).2 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![w t, deriv (T.arc i) t, T.arcFrame i t] := by
  let v := deriv (T.arc i)
  let r : ℝ → ℝ := fun t => (1 - t) * ((v 0).1 / (v 0).2.2) + t * ((v 1).1 / (v 1).2.2)
  let s : ℝ → ℝ := fun t => (1 - t) * ((v 0).1 / (v 0).2.2 * (v 0).2.1) +
    t * ((v 1).1 / (v 1).2.2 * (v 1).2.1)
  have hv : ContDiff ℝ ∞ v := (contDiff_infty_iff_deriv.1 (T.arc_contDiff i)).2
  refine ⟨fun t => TangleB.cross (v t) (T.arcFrame i t) + r t • v t + s t • T.arcFrame i t,
    ?_, ?_, ?_, fun t ht => ?_⟩
  · have := TangleB.Curve.contDiff_cross_comp hv (T.arcFrame_contDiff i)
    have := T.arcFrame_contDiff i
    fun_prop
  · exact Prod.ext (by simp [r, s, T.arcFrame_zero, TangleB.cross, v])
      (by simp [r, s, T.arcFrame_zero, TangleB.cross, v, div_mul_cancel₀ _ (h.2.2 i).1])
  · exact Prod.ext (by simp [r, s, T.arcFrame_one, TangleB.cross, v])
      (by simp [r, s, T.arcFrame_one, TangleB.cross, v, div_mul_cancel₀ _ (h.2.2 i).2])
  · have hl : LinearIndependent ℝ ![v t, T.arcFrame i t] :=
      (LinearIndependent.pair_iff' (T.arc_deriv_ne_zero i t ht)).2 fun a ha =>
        T.arcFrame_not_tangent i t ht a ha.symm
    refine linearIndependent_finCons.2 ⟨hl, fun hw => ?_⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (by simpa using hw)
    have := congrArg (TangleB.dotL (TangleB.cross (v t) (T.arcFrame i t))) hab
    simp only [map_add, map_smul, TangleB.dotL_cross_left, TangleB.dotL_cross_right, v, smul_zero,
      add_zero] at this
    exact (TangleB.dotL_cross_self_pos hl).ne this

end Supplements.UndirectedTangleSanity
