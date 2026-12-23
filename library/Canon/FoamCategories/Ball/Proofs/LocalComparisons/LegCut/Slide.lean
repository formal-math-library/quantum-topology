/-
Sliding the points of a diagram between two positions of its corners.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Basic
import Canon.Lemmas.FloerLinks.SameLink.CrossParam

/-!
# Slides between any two positions

Between two positions of the corners of one diagram the points go along their segments, each
segment piecewise linearly so that crossings go to crossings.  The maps there and back are inverse
on the points of the diagram and fix every segment that stays and is in no crossing.

## Main definitions

* `FloerLinks.InnerMoves.knotParam`: where on a segment its crossing lies.
* `FloerLinks.InnerMoves.kink`: the reparametrisation of the unit interval.

## Main results

* `FloerLinks.InnerMoves.exists_slides`: the two maps.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

open Classical in
/-- The parameter of the crossing on a segment, and the middle of a segment without one. -/
def knotParam (D : DrawnDiagram) (e : Fin D.numEdges) : ℝ :=
  if h : ∃ x, Sum.elim D.overEdge D.underEdge x = e then
    Sum.elim (overParam D) (underParam D) h.choose
  else 1 / 2

variable {D : DrawnDiagram}

/-- It is inside. -/
theorem knotParam_mem (e : Fin D.numEdges) : knotParam D e ∈ Ioo (0 : ℝ) 1 := by
  unfold knotParam
  split_ifs with h
  · generalize h.choose = x
    rcases x with c | c
    exacts [overParam_mem c, underParam_mem c]
  · norm_num

/-- It is the parameter of the crossing. -/
theorem knotParam_crossing (c : Fin D.numCrossings) :
    knotParam D (D.overEdge c) = overParam D c ∧
      knotParam D (D.underEdge c) = underParam D c := by
  have key : ∀ x, knotParam D (Sum.elim D.overEdge D.underEdge x) =
      Sum.elim (overParam D) (underParam D) x := fun x => by
    unfold knotParam
    have h : ∃ y, Sum.elim D.overEdge D.underEdge y = Sum.elim D.overEdge D.underEdge x :=
      ⟨x, rfl⟩
    rw [dif_pos h, D.crossing_injective h.choose_spec]
  exact ⟨key (.inl c), key (.inr c)⟩

/-- Segments without a crossing have theirs in the middle. -/
theorem knotParam_of_isPlain {e : Fin D.numEdges} (he : D.IsPlain e) :
    knotParam D e = 1 / 2 := by
  unfold knotParam
  rw [dif_neg]
  rintro ⟨c | c, rfl⟩
  exacts [(he c).1 rfl, (he c).2 rfl]

/-- The map of the unit interval, linear before and after the knot, that takes `k` to `k'`. -/
def kink (k k' a : ℝ) : ℝ :=
  if a ≤ k then k' * (a / k) else 1 - (1 - k') * ((1 - a) / (1 - k))

variable {k k' a : ℝ}

/-- It maps the interval to itself. -/
theorem kink_mem (hk : k ∈ Ioo (0 : ℝ) 1) (hk' : k' ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    kink k k' a ∈ Icc (0 : ℝ) 1 := by
  unfold kink
  split_ifs with h
  · have h₁ : a / k ≤ 1 := (div_le_one hk.1).2 h
    have h₀ : 0 ≤ a / k := div_nonneg ha.1 hk.1.le
    constructor <;> nlinarith [hk'.1, hk'.2]
  · have h₁ : (1 - a) / (1 - k) ≤ 1 := (div_le_one (by linarith [hk.2])).2 (by linarith)
    have h₀ : 0 ≤ (1 - a) / (1 - k) := div_nonneg (by linarith [ha.2]) (by linarith [hk.2])
    constructor <;> nlinarith [hk'.1, hk'.2]

/-- Its values at the ends and at the knot. -/
theorem kink_values (hk : k ∈ Ioo (0 : ℝ) 1) :
    kink k k' 0 = 0 ∧ kink k k' 1 = 1 ∧ kink k k' k = k' := by
  unfold kink
  rw [if_pos hk.1.le, if_neg (not_le.2 hk.2), if_pos le_rfl]
  simp [hk.1.ne']

/-- Exchanging the knots gives the inverse. -/
theorem kink_kink (hk : k ∈ Ioo (0 : ℝ) 1) (hk' : k' ∈ Ioo (0 : ℝ) 1) (a : ℝ) :
    kink k' k (kink k k' a) = a := by
  have h1 : 1 - k ≠ 0 := by linarith [hk.2]
  have h1' : 1 - k' ≠ 0 := by linarith [hk'.2]
  unfold kink
  by_cases h : a ≤ k
  · have : a / k ≤ 1 := (div_le_one hk.1).2 h
    rw [if_pos h, if_pos (by nlinarith [hk'.1])]
    field_simp [hk.1.ne', hk'.1.ne']
  · have : (1 - a) / (1 - k) < 1 := (div_lt_one (by linarith [hk.2])).2 (by linarith)
    rw [if_neg h, if_neg (by nlinarith [hk'.2]), sub_sub_cancel]
    field_simp
    ring

/-- Equal knots give the identity. -/
theorem kink_self (hk : k ∈ Ioo (0 : ℝ) 1) (a : ℝ) : kink k k a = a := by
  unfold kink
  split_ifs
  · rw [mul_div_cancel₀ a hk.1.ne']
  · rw [mul_div_cancel₀ _ (by linarith [hk.2]), sub_sub_cancel]

/-- It is continuous. -/
theorem continuous_kink (hk : k ∈ Ioo (0 : ℝ) 1) : Continuous (kink k k') := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx => ?_
  rw [show x = k from hx, div_self hk.1.ne', div_self (by linarith [hk.2] : (1 : ℝ) - k ≠ 0)]
  ring

variable {E : DrawnDiagram} {T T' : Fin E.numEdges → ℝ × ℝ}

/-- Points with one place in the first position have one place in the second. -/
theorem kink_eq_of_lineMap_eq (hT : IsPosition E T) (hT' : IsPosition E T') {e f : Fin E.numEdges}
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (he : lineMap (T e) (T (E.succEdge e)) a = lineMap (T f) (T (E.succEdge f)) b) :
    lineMap (T' e) (T' (E.succEdge e))
        (kink (knotParam (reposition E T hT) e) (knotParam (reposition E T' hT') e) a) =
      lineMap (T' f) (T' (E.succEdge f))
        (kink (knotParam (reposition E T hT) f) (knotParam (reposition E T' hT') f) b) := by
  rcases eq_or_ne e f with rfl | hne
  · rw [lineMap_injective ℝ (fun h => succEdge_ne E e (hT.injective h).symm) he]
  have hv : ∀ g : Fin E.numEdges,
      kink (knotParam (reposition E T hT) g) (knotParam (reposition E T' hT') g) 0 = 0 ∧
      kink (knotParam (reposition E T hT) g) (knotParam (reposition E T' hT') g) 1 = 1 ∧
      kink (knotParam (reposition E T hT) g) (knotParam (reposition E T' hT') g)
        (knotParam (reposition E T hT) g) = knotParam (reposition E T' hT') g :=
    fun g => kink_values (knotParam_mem (D := reposition E T hT) g)
  rcases point_eq_cases (D := reposition E T hT) hne ha hb he with
      ⟨ha' | ha', hb' | hb'⟩ | ⟨c, ⟨rfl, rfl, h₁, h₂⟩ | ⟨rfl, rfl, h₁, h₂⟩⟩
  iterate 4
    subst ha' hb'
    simp only [hv, lineMap_apply_zero, lineMap_apply_one] at he ⊢
    exact congrArg T' (hT.injective he)
  all_goals
    obtain ⟨ho, hu⟩ := knotParam_crossing (D := reposition E T hT) c
    obtain ⟨ho', hu'⟩ := knotParam_crossing (D := reposition E T' hT') c
    subst h₁ h₂
    have eo := (congrArg (kink (knotParam (reposition E T hT) (E.overEdge c))
      (knotParam (reposition E T' hT') (E.overEdge c))) ho.symm).trans
        ((hv (E.overEdge c)).2.2.trans ho')
    have eu := (congrArg (kink (knotParam (reposition E T hT) (E.underEdge c))
      (knotParam (reposition E T' hT') (E.underEdge c))) hu.symm).trans
        ((hv (E.underEdge c)).2.2.trans hu')
  · exact (congrArg (point (reposition E T' hT') (E.overEdge c)) eo).trans
      ((point_overParam (D := reposition E T' hT') c).trans
        (congrArg (point (reposition E T' hT') (E.underEdge c)) eu).symm)
  · exact ((congrArg (point (reposition E T' hT') (E.overEdge c)) eo).trans
      ((point_overParam (D := reposition E T' hT') c).trans
        (congrArg (point (reposition E T' hT') (E.underEdge c)) eu).symm)).symm

/-- **Slides.**  Some map of the points takes every segment onto itself moved and free points to
free points; where a segment is plain it is affine. -/
theorem exists_slide_kinked (hT : IsPosition E T) (hT' : IsPosition E T') :
    ∃ s : ℝ × ℝ → ℝ × ℝ, SlidesTo (reposition E T hT) (reposition E T' hT') s ∧
      (∀ e, MapsTo s (movedSegment E T e) (movedSegment E T' e)) ∧
      ∀ e, ∀ a ∈ Icc (0 : ℝ) 1, s (lineMap (T e) (T (E.succEdge e)) a) =
        lineMap (T' e) (T' (E.succEdge e))
          (kink (knotParam (reposition E T hT) e) (knotParam (reposition E T' hT') e) a) := by
  classical
  set P : Fin E.numEdges → ℝ → ℝ × ℝ := fun e => lineMap (T e) (T (E.succEdge e))
  set Q : Fin E.numEdges → ℝ → ℝ × ℝ := fun e a => lineMap (T' e) (T' (E.succEdge e))
    (kink (knotParam (reposition E T hT) e) (knotParam (reposition E T' hT') e) a)
  set s : ℝ × ℝ → ℝ × ℝ := fun x => if hx : ∃ q : Fin E.numEdges × ℝ,
    q.2 ∈ Icc (0 : ℝ) 1 ∧ P q.1 q.2 = x then Q hx.choose.1 hx.choose.2 else x with hs
  have hval : ∀ e, ∀ a ∈ Icc (0 : ℝ) 1, s (P e a) = Q e a := fun e a ha => by
    have hx : ∃ q : Fin E.numEdges × ℝ, q.2 ∈ Icc (0 : ℝ) 1 ∧ P q.1 q.2 = P e a :=
      ⟨(e, a), ha, rfl⟩
    rw [hs]
    simp only [dif_pos hx]
    exact kink_eq_of_lineMap_eq hT hT' hx.choose_spec.1 ha hx.choose_spec.2
  have himg : ∀ e, MapsTo s (movedSegment E T e) (movedSegment E T' e) := fun e x hx => by
    rw [movedSegment, segment_eq_image_lineMap] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨_, kink_mem (knotParam_mem (D := reposition E T hT) e)
      (knotParam_mem (D := reposition E T' hT') e) ha, (hval e a ha).symm⟩
  refine ⟨s, ⟨?_, fun x hx => ?_⟩, himg, hval⟩
  · refine (locallyFinite_of_finite _).continuousOn_iUnion (fun e => ?_) fun e => ?_
    · change IsClosed (segment ℝ (T e) (T (E.succEdge e)))
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image lineMap_continuous).isClosed
    -- a left inverse of the parametrisation of the segment
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ × ℝ →L[ℝ] ℝ, ℓ (T (E.succEdge e) - T e) = 1 := by
      set w := T (E.succEdge e) - T e with hw
      have hw0 : w ≠ 0 := sub_ne_zero.2 fun h => succEdge_ne E e (hT.injective h)
      by_cases h1 : w.1 = 0
      · refine ⟨w.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ, inv_mul_cancel₀ fun h2 => hw0 ?_⟩
        exact Prod.ext h1 h2
      · exact ⟨w.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ, inv_mul_cancel₀ h1⟩
    refine ContinuousOn.congr (f := fun x => Q e (ℓ (x - T e))) ?_ fun x hx => ?_
    · exact (lineMap_continuous.comp ((continuous_kink
        (knotParam_mem (D := reposition E T hT) e)).comp
        (ℓ.continuous.comp (continuous_id.sub continuous_const)))).continuousOn
    · change x ∈ segment ℝ (T e) (T (E.succEdge e)) at hx
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rw [hval e a ha]
      congr 1
      rw [lineMap_apply_module', add_sub_cancel_right, map_smul, hℓ, smul_eq_mul, mul_one]
  · obtain ⟨hx, hfree⟩ := hx
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    change x ∈ segment ℝ (T e) (T (E.succEdge e)) at he
    rw [segment_eq_image_lineMap] at he
    obtain ⟨a, ha, rfl⟩ := he
    refine ⟨mem_iUnion.2 ⟨e, himg e (lineMap_mem_segment ℝ _ _ ha)⟩, fun c hc => hfree c ?_⟩
    rw [hval e a ha] at hc
    have hmem := kink_mem (knotParam_mem (D := reposition E T hT) e)
      (knotParam_mem (D := reposition E T' hT') e) ha
    have back : ∀ f, Q e a ∈ movedSegment E T' f → P e a ∈ movedSegment E T f := fun f hf => by
      rw [movedSegment, segment_eq_image_lineMap] at hf ⊢
      obtain ⟨b, hb, hb'⟩ := hf
      have := kink_eq_of_lineMap_eq hT' hT hb hmem hb'
      rw [kink_kink (knotParam_mem (D := reposition E T hT) e)
        (knotParam_mem (D := reposition E T' hT') e)] at this
      exact ⟨_, kink_mem (knotParam_mem (D := reposition E T' hT') f)
        (knotParam_mem (D := reposition E T hT) f) hb, this⟩
    exact ⟨back _ hc.1, back _ hc.2⟩

/-- **Slides there and back.**  They are inverse on the points, and fix the plain segments that
stay. -/
theorem exists_slides (hT : IsPosition E T) (hT' : IsPosition E T') :
    ∃ s s' : ℝ × ℝ → ℝ × ℝ, SlidesTo (reposition E T hT) (reposition E T' hT') s ∧
      SlidesTo (reposition E T' hT') (reposition E T hT) s' ∧
      (∀ e, MapsTo s (movedSegment E T e) (movedSegment E T' e)) ∧
      (∀ e, MapsTo s' (movedSegment E T' e) (movedSegment E T e)) ∧
      (∀ x ∈ diagramSupport (reposition E T' hT'), s (s' x) = x) ∧
      ∀ e, E.IsPlain e → T e = T' e → T (E.succEdge e) = T' (E.succEdge e) →
        ∀ x ∈ movedSegment E T e, s x = x ∧ s' x = x := by
  obtain ⟨s, hs, hm, hv⟩ := exists_slide_kinked hT hT'
  obtain ⟨s', hs', hm', hv'⟩ := exists_slide_kinked hT' hT
  refine ⟨s, s', hs, hs', hm, hm', fun x hx => ?_, fun e he h₀ h₁ x hx => ?_⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 hx
    change x ∈ segment ℝ (T' e) (T' (E.succEdge e)) at he
    rw [segment_eq_image_lineMap] at he
    obtain ⟨a, ha, rfl⟩ := he
    rw [hv' e a ha, hv e _ (kink_mem (knotParam_mem (D := reposition E T' hT') e)
      (knotParam_mem (D := reposition E T hT) e) ha),
      kink_kink (knotParam_mem (D := reposition E T' hT') e)
        (knotParam_mem (D := reposition E T hT) e)]
  · rw [movedSegment, segment_eq_image_lineMap] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hk : knotParam (reposition E T hT) e = knotParam (reposition E T' hT') e :=
      (knotParam_of_isPlain (D := reposition E T hT) he).trans
        (knotParam_of_isPlain (D := reposition E T' hT') he).symm
    have hfix := kink_self (knotParam_mem (D := reposition E T' hT') e) a
    refine ⟨?_, ?_⟩
    · rw [hv e a ha, hk, hfix, ← h₀, ← h₁]
    · rw [h₀, h₁, hv' e a ha, hk, hfix, h₀, h₁]

end FloerLinks.InnerMoves

end
