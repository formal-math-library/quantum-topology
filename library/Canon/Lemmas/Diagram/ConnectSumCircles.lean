/-
The circles of the states of a connected sum of two planar diagram codes.
-/
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Lemmas.Diagram.MergeSplit

/-!
# State circles of a connected sum

Let `D₁` and `D₂` be planar codes, `a` a dart of `D₁` and `b` a dart of `D₂`.  A state `s` of the
connected sum `D₁.connectSum a D₂ b` restricts to a state of each summand, and the circles of `s`
are the circles of the two restrictions, except that the circle of `D₁` through `a` and the
circle of `D₂` through `b` are joined into one circle of the sum.

The arcs of the sum are the arcs of the two codes side by side (`Diagram.PD.sumEdgePerm`) with
the four ends of the arcs through `a` and through `b` paired the other way
(`Diagram.PD.repair_sumEdgePerm`).  Checkerboard colourings of the two codes that agree at `a`
and `b` colour the sum, so `InvolutionPair.circleRel_merge_or_split` applies; the circles of the
two codes side by side never join a dart of `D₁` to a dart of `D₂`, which leaves the merge.

* `InvolutionPair.circleRel_comm`, `InvolutionPair.circleRel_map_iff`,
  `InvolutionPair.exists_circleRel_of_circleRel_map`: the circles of a pair of involutions do not
  depend on the order of the pair, and are carried to circles by a map that intertwines two
  pairs of involutions.
* `Diagram.PD.connectSum_circleRel_iff`: the circles of a state of the sum are those of the two
  codes side by side, with the circles through `a` and through `b` merged.
* `Diagram.PD.connectSum_dartCircle_sumInl_eq_sumInl_iff`,
  `Diagram.PD.connectSum_dartCircle_sumInr_eq_sumInr_iff`: two darts of one summand lie on one
  circle of the sum exactly when they lie on one circle of the summand;
* `Diagram.PD.connectSum_dartCircle_sumInl_eq_sumInr_iff`: a dart of `D₁` and a dart of `D₂` lie
  on one circle of the sum exactly when the first lies on the circle through `a` and the second
  on the circle through `b`.
-/

namespace InvolutionPair

open Equiv

variable {X A : Type*} {e a : Perm X} {e₁ a₁ : Perm A} {f : A → X}

/-- The circles of a pair of involutions do not depend on the order of the two involutions. -/
theorem circleRel_comm (he : ∀ d, e (e d) = d) (ha : ∀ d, a (a d) = d) (x y : X) :
    CircleRel e a x y ↔ CircleRel a e x y := by
  rw [circleRel_iff_eqvGen he ha, circleRel_iff_eqvGen ha he]
  constructor <;> exact fun h => Relation.EqvGen.mono (fun _ _ h => Or.symm h) _ _ h

/-- Let `f` carry a pair of involutions `e₁`, `a₁` to a pair of involutions `e`, `a`.  A circle
of `(e, a)` through a point of the image of `f` lies in the image of `f`, and is the image of a
circle of `(e₁, a₁)`. -/
theorem exists_circleRel_of_circleRel_map (he : ∀ d, e (e d) = d) (ha : ∀ d, a (a d) = d)
    (he₁ : ∀ d, e₁ (e₁ d) = d) (ha₁ : ∀ d, a₁ (a₁ d) = d) (hfe : ∀ x, e (f x) = f (e₁ x))
    (hfa : ∀ x, a (f x) = f (a₁ x)) {x : A} {z : X} (h : CircleRel e a (f x) z) :
    ∃ y, z = f y ∧ CircleRel e₁ a₁ x y := by
  rw [circleRel_iff_eqvGen he ha] at h
  have key : ∀ p q : X, Relation.EqvGen (fun x y => y = e x ∨ y = a x) p q →
      (∀ x, p = f x → ∃ y, q = f y ∧ CircleRel e₁ a₁ x y) ∧
        ∀ y, q = f y → ∃ x, p = f x ∧ CircleRel e₁ a₁ x y := by
    intro p q hpq
    induction hpq with
    | rel p q hpq =>
      refine ⟨?_, ?_⟩
      · rintro x rfl
        rcases hpq with rfl | rfl
        · exact ⟨e₁ x, hfe x, circleRel_apply_left he₁ x⟩
        · exact ⟨a₁ x, hfa x, circleRel_apply_right he₁ ha₁ x⟩
      · rintro y rfl
        rcases hpq with hpq | hpq
        · refine ⟨e₁ y, ?_, circleRel_symm he₁ ha₁ (circleRel_apply_left he₁ y)⟩
          rw [← hfe, hpq, he]
        · refine ⟨a₁ y, ?_, circleRel_symm he₁ ha₁ (circleRel_apply_right he₁ ha₁ y)⟩
          rw [← hfa, hpq, ha]
    | refl p =>
      exact ⟨fun x hx => ⟨x, hx, circleRel_refl e₁ a₁ x⟩,
        fun y hy => ⟨y, hy, circleRel_refl e₁ a₁ y⟩⟩
    | symm p q _ ih =>
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · obtain ⟨y, hy, hyx⟩ := ih.2 x hx
        exact ⟨y, hy, circleRel_symm he₁ ha₁ hyx⟩
      · obtain ⟨x, hx, hyx⟩ := ih.1 y hy
        exact ⟨x, hx, circleRel_symm he₁ ha₁ hyx⟩
    | trans p q r _ _ ih ih' =>
      refine ⟨fun x hx => ?_, fun z hz => ?_⟩
      · obtain ⟨y, hy, hxy⟩ := ih.1 x hx
        obtain ⟨z, hz, hyz⟩ := ih'.1 y hy
        exact ⟨z, hz, circleRel_trans he₁ ha₁ hxy hyz⟩
      · obtain ⟨y, hy, hyz⟩ := ih'.2 z hz
        obtain ⟨x, hx, hxy⟩ := ih.2 y hy
        exact ⟨x, hx, circleRel_trans he₁ ha₁ hxy hyz⟩
  exact (key _ _ h).1 x rfl

/-- Let an injective map `f` carry a pair of involutions `e₁`, `a₁` to a pair of involutions `e`,
`a`.  Two points lie on one circle of `(e₁, a₁)` exactly when their images lie on one circle of
`(e, a)`. -/
theorem circleRel_map_iff (he : ∀ d, e (e d) = d) (ha : ∀ d, a (a d) = d)
    (he₁ : ∀ d, e₁ (e₁ d) = d) (ha₁ : ∀ d, a₁ (a₁ d) = d) (hf : Function.Injective f)
    (hfe : ∀ x, e (f x) = f (e₁ x)) (hfa : ∀ x, a (f x) = f (a₁ x)) (x y : A) :
    CircleRel e a (f x) (f y) ↔ CircleRel e₁ a₁ x y := by
  constructor
  · intro h
    obtain ⟨y', hy', hxy'⟩ := exists_circleRel_of_circleRel_map he ha he₁ ha₁ hfe hfa h
    rw [hf hy']
    exact hxy'
  · intro h
    rw [circleRel_iff_eqvGen he₁ ha₁] at h
    induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · rw [← hfe]
        exact circleRel_apply_left he (f x)
      · rw [← hfa]
        exact circleRel_apply_right he ha (f x)
    | refl x => exact circleRel_refl e a (f x)
    | symm x y _ ih => exact circleRel_symm he ha ih
    | trans x y z _ _ ih ih' => exact circleRel_trans he ha ih ih'

end InvolutionPair

namespace Diagram

namespace PD

/-- Following an arc from its second end returns to its first end. -/
theorem edgePerm_edgePerm (D : PD) (d : D.Dart) : D.edgePerm (D.edgePerm d) = d :=
  D.edge_edge d

/-- The smoothing of a state pairs the darts. -/
theorem smoothPerm_smoothPerm (D : PD) (s : D.State) (d : D.Dart) :
    D.smoothPerm s (D.smoothPerm s d) = d :=
  D.smooth_involutive s d

variable {D₁ D₂ : PD} {a : D₁.Dart} {b : D₂.Dart}

/-- The smoothing of a state of a connected sum joins the darts of the first summand as the
restriction of the state to the first summand does. -/
theorem connectSum_smooth_sumInl (s : (D₁.connectSum a D₂ b).State) (d : D₁.Dart) :
    (D₁.connectSum a D₂ b).smooth s (sumInl a b d) =
      sumInl a b (D₁.smooth (fun c => s (Fin.castAdd D₂.numCrossings c)) d) := by
  obtain ⟨c, i⟩ := d
  have h : (D₁.connectSum a D₂ b).isOver (sumInl a b (c, i)) = D₁.isOver (c, i) :=
    connectSum_isOver_sumInl (c, i)
  by_cases hc : D₁.isOver (c, i) = s (Fin.castAdd D₂.numCrossings c)
  · have e1 : D₁.smooth (fun c => s (Fin.castAdd D₂.numCrossings c)) (c, i) = (c, i + 1) :=
      if_pos hc
    have e2 : (D₁.connectSum a D₂ b).smooth s (sumInl a b (c, i)) = sumInl a b (c, i + 1) :=
      if_pos (h.trans hc)
    rw [e1, e2]
  · have e1 : D₁.smooth (fun c => s (Fin.castAdd D₂.numCrossings c)) (c, i) = (c, i - 1) :=
      if_neg hc
    have e2 : (D₁.connectSum a D₂ b).smooth s (sumInl a b (c, i)) = sumInl a b (c, i - 1) :=
      if_neg fun h' => hc (h.symm.trans h')
    rw [e1, e2]

/-- The smoothing of a state of a connected sum joins the darts of the second summand as the
restriction of the state to the second summand does. -/
theorem connectSum_smooth_sumInr (s : (D₁.connectSum a D₂ b).State) (d : D₂.Dart) :
    (D₁.connectSum a D₂ b).smooth s (sumInr a b d) =
      sumInr a b (D₂.smooth (fun c => s (Fin.natAdd D₁.numCrossings c)) d) := by
  obtain ⟨c, i⟩ := d
  have h : (D₁.connectSum a D₂ b).isOver (sumInr a b (c, i)) = D₂.isOver (c, i) :=
    connectSum_isOver_sumInr (c, i)
  by_cases hc : D₂.isOver (c, i) = s (Fin.natAdd D₁.numCrossings c)
  · have e1 : D₂.smooth (fun c => s (Fin.natAdd D₁.numCrossings c)) (c, i) = (c, i + 1) :=
      if_pos hc
    have e2 : (D₁.connectSum a D₂ b).smooth s (sumInr a b (c, i)) = sumInr a b (c, i + 1) :=
      if_pos (h.trans hc)
    rw [e1, e2]
  · have e1 : D₂.smooth (fun c => s (Fin.natAdd D₁.numCrossings c)) (c, i) = (c, i - 1) :=
      if_neg hc
    have e2 : (D₁.connectSum a D₂ b).smooth s (sumInr a b (c, i)) = sumInr a b (c, i - 1) :=
      if_neg fun h' => hc (h.symm.trans h')
    rw [e1, e2]

variable (a b) in
/-- The arcs of the two codes side by side, as a permutation of the darts of the connected sum:
every dart is exchanged with the other end of its arc in its own summand. -/
def sumEdgePerm : Equiv.Perm (D₁.connectSum a D₂ b).Dart :=
  (sumDart D₁ D₂).permCongr (Equiv.sumCongr D₁.edgePerm D₂.edgePerm)

/-- The arcs of the two codes side by side, at the darts of the first summand. -/
theorem sumEdgePerm_sumInl (d : D₁.Dart) :
    sumEdgePerm a b (sumInl a b d) = sumInl a b (D₁.edge d) := by
  show sumDart D₁ D₂ (Equiv.sumCongr D₁.edgePerm D₂.edgePerm
    ((sumDart D₁ D₂).symm (sumDart D₁ D₂ (Sum.inl d)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The arcs of the two codes side by side, at the darts of the second summand. -/
theorem sumEdgePerm_sumInr (d : D₂.Dart) :
    sumEdgePerm a b (sumInr a b d) = sumInr a b (D₂.edge d) := by
  show sumDart D₁ D₂ (Equiv.sumCongr D₁.edgePerm D₂.edgePerm
    ((sumDart D₁ D₂).symm (sumDart D₁ D₂ (Sum.inr d)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Following an arc of the two codes side by side from its second end returns to its first
end. -/
theorem sumEdgePerm_sumEdgePerm (x : (D₁.connectSum a D₂ b).Dart) :
    sumEdgePerm a b (sumEdgePerm a b x) = x := by
  rcases exists_sumInl_or_sumInr x with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rw [sumEdgePerm_sumInl, sumEdgePerm_sumInl, D₁.edge_edge]
  · rw [sumEdgePerm_sumInr, sumEdgePerm_sumInr, D₂.edge_edge]

/-- The arcs of the connected sum are the arcs of the two codes side by side with the four ends
of the arcs through `a` and through `b` paired the other way. -/
theorem repair_sumEdgePerm :
    InvolutionPair.repair (sumEdgePerm a b) (sumInl a b a) (sumInr a b b) =
      (D₁.connectSum a D₂ b).edgePerm := by
  ext1 x
  show Equiv.swap (sumInl a b a) (sumInr a b b)
    (Equiv.swap (sumEdgePerm a b (sumInl a b a)) (sumEdgePerm a b (sumInr a b b))
      (sumEdgePerm a b x)) = (D₁.connectSum a D₂ b).edge x
  rw [sumEdgePerm_sumInl, sumEdgePerm_sumInr]
  have hlr : ∀ (d : D₁.Dart) (d' : D₂.Dart), sumInl a b d ≠ sumInr a b d' := sumInl_ne_sumInr
  rcases exists_sumInl_or_sumInr x with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rw [sumEdgePerm_sumInl]
    by_cases h1 : d = a
    · rw [h1, Equiv.swap_apply_left, connectSum_edge_sumInl_self,
        Equiv.swap_apply_of_ne_of_ne (hlr _ _).symm (sumInr_injective.ne (D₂.edge_ne b))]
    · by_cases h2 : d = D₁.edge a
      · rw [h2, D₁.edge_edge, connectSum_edge_sumInl_edge,
          Equiv.swap_apply_of_ne_of_ne (sumInl_injective.ne (D₁.edge_ne a).symm) (hlr _ _),
          Equiv.swap_apply_left]
      · have h3 : D₁.edge d ≠ D₁.edge a := fun h => h1 (by
          rw [← D₁.edge_edge d, h, D₁.edge_edge])
        have h4 : D₁.edge d ≠ a := fun h => h2 (by rw [← h, D₁.edge_edge])
        rw [connectSum_edge_sumInl_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (sumInl_injective.ne h3) (hlr _ _),
          Equiv.swap_apply_of_ne_of_ne (sumInl_injective.ne h4) (hlr _ _)]
  · rw [sumEdgePerm_sumInr]
    by_cases h1 : d = b
    · rw [h1, Equiv.swap_apply_right, connectSum_edge_sumInr_self,
        Equiv.swap_apply_of_ne_of_ne (sumInl_injective.ne (D₁.edge_ne a)) (hlr _ _)]
    · by_cases h2 : d = D₂.edge b
      · rw [h2, D₂.edge_edge, connectSum_edge_sumInr_edge,
          Equiv.swap_apply_of_ne_of_ne (hlr _ _).symm (sumInr_injective.ne (D₂.edge_ne b).symm),
          Equiv.swap_apply_right]
      · have h3 : D₂.edge d ≠ D₂.edge b := fun h => h1 (by
          rw [← D₂.edge_edge d, h, D₂.edge_edge])
        have h4 : D₂.edge d ≠ b := fun h => h2 (by rw [← h, D₂.edge_edge])
        rw [connectSum_edge_sumInr_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (hlr _ _).symm (sumInr_injective.ne h3),
          Equiv.swap_apply_of_ne_of_ne (hlr _ _).symm (sumInr_injective.ne h4)]

/-- Two darts of the first summand lie on one circle of the two codes side by side exactly when
they lie on one circle of the first summand. -/
theorem circleRel_sumEdgePerm_sumInl_sumInl (s : (D₁.connectSum a D₂ b).State) (d d' : D₁.Dart) :
    InvolutionPair.CircleRel (sumEdgePerm a b) ((D₁.connectSum a D₂ b).smoothPerm s)
        (sumInl a b d) (sumInl a b d') ↔
      InvolutionPair.CircleRel D₁.edgePerm
        (D₁.smoothPerm fun c => s (Fin.castAdd D₂.numCrossings c)) d d' :=
  InvolutionPair.circleRel_map_iff sumEdgePerm_sumEdgePerm
    ((D₁.connectSum a D₂ b).smoothPerm_smoothPerm s) D₁.edgePerm_edgePerm
    (D₁.smoothPerm_smoothPerm fun c => s (Fin.castAdd D₂.numCrossings c)) sumInl_injective
    sumEdgePerm_sumInl (connectSum_smooth_sumInl s) d d'

/-- Two darts of the second summand lie on one circle of the two codes side by side exactly when
they lie on one circle of the second summand. -/
theorem circleRel_sumEdgePerm_sumInr_sumInr (s : (D₁.connectSum a D₂ b).State) (d d' : D₂.Dart) :
    InvolutionPair.CircleRel (sumEdgePerm a b) ((D₁.connectSum a D₂ b).smoothPerm s)
        (sumInr a b d) (sumInr a b d') ↔
      InvolutionPair.CircleRel D₂.edgePerm
        (D₂.smoothPerm fun c => s (Fin.natAdd D₁.numCrossings c)) d d' :=
  InvolutionPair.circleRel_map_iff sumEdgePerm_sumEdgePerm
    ((D₁.connectSum a D₂ b).smoothPerm_smoothPerm s) D₂.edgePerm_edgePerm
    (D₂.smoothPerm_smoothPerm fun c => s (Fin.natAdd D₁.numCrossings c)) sumInr_injective
    sumEdgePerm_sumInr (connectSum_smooth_sumInr s) d d'

/-- A dart of the first summand and a dart of the second do not lie on one circle of the two
codes side by side. -/
theorem not_circleRel_sumEdgePerm_sumInl_sumInr (s : (D₁.connectSum a D₂ b).State)
    (d : D₁.Dart) (d' : D₂.Dart) :
    ¬ InvolutionPair.CircleRel (sumEdgePerm a b) ((D₁.connectSum a D₂ b).smoothPerm s)
      (sumInl a b d) (sumInr a b d') := by
  intro h
  obtain ⟨y, hy, -⟩ := InvolutionPair.exists_circleRel_of_circleRel_map sumEdgePerm_sumEdgePerm
    ((D₁.connectSum a D₂ b).smoothPerm_smoothPerm s) D₁.edgePerm_edgePerm
    (D₁.smoothPerm_smoothPerm fun c => s (Fin.castAdd D₂.numCrossings c)) sumEdgePerm_sumInl
    (connectSum_smooth_sumInl s) h
  exact sumInl_ne_sumInr y d' hy.symm

/-- A dart of the second summand and a dart of the first do not lie on one circle of the two
codes side by side. -/
theorem not_circleRel_sumEdgePerm_sumInr_sumInl (s : (D₁.connectSum a D₂ b).State)
    (d : D₂.Dart) (d' : D₁.Dart) :
    ¬ InvolutionPair.CircleRel (sumEdgePerm a b) ((D₁.connectSum a D₂ b).smoothPerm s)
      (sumInr a b d) (sumInl a b d') :=
  fun h => not_circleRel_sumEdgePerm_sumInl_sumInr s d' d
    (InvolutionPair.circleRel_symm sumEdgePerm_sumEdgePerm
      ((D₁.connectSum a D₂ b).smoothPerm_smoothPerm s) h)

/-- **The circles of a connected sum.**  Let `D₁` and `D₂` be planar codes.  Two darts lie on one
circle of a state of the connected sum exactly when they lie on one circle of the two codes side
by side, or each of them lies there on the circle through `a` or on the circle through `b`: the
circles of the sum are those of the two codes, with the circle through `a` and the circle through
`b` merged into one. -/
theorem connectSum_circleRel_iff (h₁ : D₁.IsPlanar) (h₂ : D₂.IsPlanar)
    (s : (D₁.connectSum a D₂ b).State) (x y : (D₁.connectSum a D₂ b).Dart) :
    InvolutionPair.CircleRel (D₁.connectSum a D₂ b).edgePerm
        ((D₁.connectSum a D₂ b).smoothPerm s) x y ↔
      InvolutionPair.CircleRel (sumEdgePerm a b) ((D₁.connectSum a D₂ b).smoothPerm s) x y ∨
        ((InvolutionPair.CircleRel (sumEdgePerm a b) ((D₁.connectSum a D₂ b).smoothPerm s)
              x (sumInl a b a) ∨
            InvolutionPair.CircleRel (sumEdgePerm a b) ((D₁.connectSum a D₂ b).smoothPerm s)
              x (sumInr a b b)) ∧
          (InvolutionPair.CircleRel (sumEdgePerm a b) ((D₁.connectSum a D₂ b).smoothPerm s)
              y (sumInl a b a) ∨
            InvolutionPair.CircleRel (sumEdgePerm a b) ((D₁.connectSum a D₂ b).smoothPerm s)
              y (sumInr a b b))) := by
  -- checkerboard colourings of the two codes that agree at `a` and `b`
  obtain ⟨χ₁, h11, h12⟩ := h₁.exists_checkerboard
  obtain ⟨χ₂, h21, h22, hab⟩ : ∃ χ₂ : D₂.Dart → Bool,
      (∀ d, χ₂ (D₂.rot (D₂.edge d)) = χ₂ d) ∧ (∀ d, χ₂ (D₂.edge d) = !χ₂ d) ∧ χ₁ a = χ₂ b := by
    obtain ⟨χ₂, h21, h22⟩ := h₂.exists_checkerboard
    by_cases h : χ₁ a = χ₂ b
    · exact ⟨χ₂, h21, h22, h⟩
    · refine ⟨fun d => !χ₂ d, fun d => congrArg (fun t => !t) (h21 d),
        fun d => congrArg (fun t => !t) (h22 d), ?_⟩
      show χ₁ a = !χ₂ b
      revert h
      cases χ₁ a <;> cases χ₂ b <;> simp
  let χ : (D₁.connectSum a D₂ b).Dart → Bool := fun x =>
    Sum.elim χ₁ χ₂ ((sumDart D₁ D₂).symm x)
  have hχl : ∀ d, χ (sumInl a b d) = χ₁ d := fun d => by
    show Sum.elim χ₁ χ₂ ((sumDart D₁ D₂).symm (sumDart D₁ D₂ (Sum.inl d))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hχr : ∀ d, χ (sumInr a b d) = χ₂ d := fun d => by
    show Sum.elim χ₁ χ₂ ((sumDart D₁ D₂).symm (sumDart D₁ D₂ (Sum.inr d))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hS := (D₁.connectSum a D₂ b).smoothPerm_smoothPerm s
  have hE := (D₁.connectSum a D₂ b).edgePerm_edgePerm
  have hE0 : ∀ d, sumEdgePerm a b (sumEdgePerm a b d) = d := sumEdgePerm_sumEdgePerm
  have hχS : ∀ d, χ ((D₁.connectSum a D₂ b).smoothPerm s d) = !χ d := by
    intro x
    rcases exists_sumInl_or_sumInr x with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [smoothPerm_apply, connectSum_smooth_sumInl, hχl, hχl, D₁.checkerboard_smooth h11 h12]
    · rw [smoothPerm_apply, connectSum_smooth_sumInr, hχr, hχr, D₂.checkerboard_smooth h21 h22]
  have hχE : ∀ d, χ (sumEdgePerm a b d) = !χ d := by
    intro x
    rcases exists_sumInl_or_sumInr x with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [sumEdgePerm_sumInl, hχl, hχl, h12]
    · rw [sumEdgePerm_sumInr, hχr, hχr, h22]
  have hχ : χ (sumInl a b a) = χ (sumInr a b b) := by rw [hχl, hχr, hab]
  -- merge or split; the circles through `a` and `b` are different before the re-pairing
  have key := InvolutionPair.circleRel_merge_or_split (e := (D₁.connectSum a D₂ b).smoothPerm s)
    (a := sumEdgePerm a b) (χ := χ) hS hE0 hχS hχE (sumInl_ne_sumInr a b) hχ
  rw [repair_sumEdgePerm] at key
  have hc : ∀ x y, InvolutionPair.CircleRel ((D₁.connectSum a D₂ b).smoothPerm s)
      (sumEdgePerm a b) x y ↔ InvolutionPair.CircleRel (sumEdgePerm a b)
        ((D₁.connectSum a D₂ b).smoothPerm s) x y :=
    InvolutionPair.circleRel_comm hS hE0
  rcases key with ⟨-, -, k3⟩ | ⟨k1, -, -⟩
  · rw [InvolutionPair.circleRel_comm hE hS, k3, hc, hc, hc, hc, hc]
  · exact absurd ((hc _ _).1 k1) (not_circleRel_sumEdgePerm_sumInl_sumInr s a b)

/-- Two darts of the first summand lie on one circle of a state of the connected sum exactly
when they lie on one circle of the restriction of the state to the first summand. -/
theorem connectSum_dartCircle_sumInl_eq_sumInl_iff (h₁ : D₁.IsPlanar) (h₂ : D₂.IsPlanar)
    (s : (D₁.connectSum a D₂ b).State) (d d' : D₁.Dart) :
    (D₁.connectSum a D₂ b).dartCircle s (sumInl a b d) =
        (D₁.connectSum a D₂ b).dartCircle s (sumInl a b d') ↔
      D₁.dartCircle (fun c => s (Fin.castAdd D₂.numCrossings c)) d =
        D₁.dartCircle (fun c => s (Fin.castAdd D₂.numCrossings c)) d' := by
  rw [dartCircle_eq_iff, dartCircle_eq_iff, connectSum_circleRel_iff h₁ h₂,
    circleRel_sumEdgePerm_sumInl_sumInl, circleRel_sumEdgePerm_sumInl_sumInl,
    circleRel_sumEdgePerm_sumInl_sumInl]
  constructor
  · rintro (h | ⟨h | h, h' | h'⟩)
    · exact h
    · exact InvolutionPair.circleRel_trans D₁.edgePerm_edgePerm (D₁.smoothPerm_smoothPerm _) h
        (InvolutionPair.circleRel_symm D₁.edgePerm_edgePerm (D₁.smoothPerm_smoothPerm _) h')
    · exact absurd h' (not_circleRel_sumEdgePerm_sumInl_sumInr s d' b)
    · exact absurd h (not_circleRel_sumEdgePerm_sumInl_sumInr s d b)
    · exact absurd h (not_circleRel_sumEdgePerm_sumInl_sumInr s d b)
  · exact Or.inl

/-- Two darts of the second summand lie on one circle of a state of the connected sum exactly
when they lie on one circle of the restriction of the state to the second summand. -/
theorem connectSum_dartCircle_sumInr_eq_sumInr_iff (h₁ : D₁.IsPlanar) (h₂ : D₂.IsPlanar)
    (s : (D₁.connectSum a D₂ b).State) (d d' : D₂.Dart) :
    (D₁.connectSum a D₂ b).dartCircle s (sumInr a b d) =
        (D₁.connectSum a D₂ b).dartCircle s (sumInr a b d') ↔
      D₂.dartCircle (fun c => s (Fin.natAdd D₁.numCrossings c)) d =
        D₂.dartCircle (fun c => s (Fin.natAdd D₁.numCrossings c)) d' := by
  rw [dartCircle_eq_iff, dartCircle_eq_iff, connectSum_circleRel_iff h₁ h₂,
    circleRel_sumEdgePerm_sumInr_sumInr, circleRel_sumEdgePerm_sumInr_sumInr,
    circleRel_sumEdgePerm_sumInr_sumInr]
  constructor
  · rintro (h | ⟨h | h, h' | h'⟩)
    · exact h
    · exact absurd h (not_circleRel_sumEdgePerm_sumInr_sumInl s d a)
    · exact absurd h (not_circleRel_sumEdgePerm_sumInr_sumInl s d a)
    · exact absurd h' (not_circleRel_sumEdgePerm_sumInr_sumInl s d' a)
    · exact InvolutionPair.circleRel_trans D₂.edgePerm_edgePerm (D₂.smoothPerm_smoothPerm _) h
        (InvolutionPair.circleRel_symm D₂.edgePerm_edgePerm (D₂.smoothPerm_smoothPerm _) h')
  · exact Or.inl

/-- A dart of the first summand and a dart of the second lie on one circle of a state of the
connected sum exactly when the first lies on the circle through `a` and the second on the circle
through `b` of the restrictions of the state. -/
theorem connectSum_dartCircle_sumInl_eq_sumInr_iff (h₁ : D₁.IsPlanar) (h₂ : D₂.IsPlanar)
    (s : (D₁.connectSum a D₂ b).State) (d : D₁.Dart) (d' : D₂.Dart) :
    (D₁.connectSum a D₂ b).dartCircle s (sumInl a b d) =
        (D₁.connectSum a D₂ b).dartCircle s (sumInr a b d') ↔
      D₁.dartCircle (fun c => s (Fin.castAdd D₂.numCrossings c)) d =
          D₁.dartCircle (fun c => s (Fin.castAdd D₂.numCrossings c)) a ∧
        D₂.dartCircle (fun c => s (Fin.natAdd D₁.numCrossings c)) d' =
          D₂.dartCircle (fun c => s (Fin.natAdd D₁.numCrossings c)) b := by
  rw [dartCircle_eq_iff, dartCircle_eq_iff, dartCircle_eq_iff, connectSum_circleRel_iff h₁ h₂,
    circleRel_sumEdgePerm_sumInl_sumInl, circleRel_sumEdgePerm_sumInr_sumInr]
  constructor
  · rintro (h | ⟨h | h, h' | h'⟩)
    · exact absurd h (not_circleRel_sumEdgePerm_sumInl_sumInr s d d')
    · exact absurd h' (not_circleRel_sumEdgePerm_sumInr_sumInl s d' a)
    · exact ⟨h, h'⟩
    · exact absurd h (not_circleRel_sumEdgePerm_sumInl_sumInr s d b)
    · exact absurd h (not_circleRel_sumEdgePerm_sumInl_sumInr s d b)
  · exact fun h => Or.inr ⟨Or.inl h.1, Or.inr h.2⟩

end PD

end Diagram
