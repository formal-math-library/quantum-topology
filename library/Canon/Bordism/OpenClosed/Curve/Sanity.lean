/-
Tests for compact oriented one-manifolds.
-/
import Canon.Bordism.OpenClosed.Curve
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.OpenClosedBordism.TensorLaws
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Tests for compact oriented one-manifolds

The circle and the interval, the failure of the real line, and the standard one-manifolds of
sequences: their end points, their order, their orientations and their behaviour under
concatenation.
-/

noncomputable section

namespace CompactOrientedCurve.Sanity

open scoped Manifold ContDiff
open Set

theorem circle_boundary : (𝓡∂ 1).boundary circle.carrier = ∅ :=
  show (𝓡∂ 1).boundary (Manifold.OverHalfSpace 1 Circle) = ∅ from
    ModelWithCorners.Boundaryless.boundary_eq_empty

theorem nonempty_circle : Nonempty circle.carrier :=
  ⟨Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩

theorem interval_boundary : ((𝓡∂ 1).boundary interval.carrier).ncard = 2 := by
  show ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)).ncard = 2
  rw [boundary_Icc, Set.ncard_pair]
  exact fun h => zero_ne_one (congrArg Subtype.val h : (0 : ℝ) = 1)

theorem circle_ne_interval : circle ≠ interval := fun h => by
  have h2 := interval_boundary
  rw [← h, circle_boundary] at h2
  simp at h2

theorem not_homeomorph_real (X : CompactOrientedCurve) : IsEmpty (X.carrier ≃ₜ ℝ) :=
  ⟨fun e => not_compactSpace_iff.2 inferInstance e.compactSpace⟩

theorem not_homeomorph_halfLine (X : CompactOrientedCurve) :
    IsEmpty (X.carrier ≃ₜ Ici (0 : ℝ)) := by
  refine ⟨fun e => ?_⟩
  have hc : IsCompact (Ici (0 : ℝ)) := isCompact_iff_compactSpace.2 e.compactSpace
  obtain ⟨b, hb⟩ := hc.bddAbove
  have := hb (show max b 0 + 1 ∈ Ici (0 : ℝ) by simp; linarith [le_max_right b 0])
  linarith [le_max_left b 0]

theorem isEmpty_ofSeq_nil : IsEmpty (ofSeq []).carrier :=
  inferInstanceAs (IsEmpty empty.carrier)

theorem nonempty_ofSeq_cons (a : Fin 2) (l : List (Fin 2)) :
    Nonempty (ofSeq (a :: l)).carrier := by
  refine Nonempty.map Sum.inl (α := (ofFin a).carrier) ?_
  fin_cases a
  · exact nonempty_circle
  · exact ⟨(⟨0, by simp⟩ : Icc (0 : ℝ) 1)⟩

theorem ofSeq_zero_one_carrier :
    (ofSeq [0, 1]).carrier = (circle.carrier ⊕ (interval.carrier ⊕ empty.carrier)) :=
  rfl

theorem boundary_ofFin : ∀ a : Fin 2, ((𝓡∂ 1).boundary (ofFin a).carrier).Finite ∧
    ((𝓡∂ 1).boundary (ofFin a).carrier).ncard = [a].count 1 * 2 := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · show ((𝓡∂ 1).boundary circle.carrier).Finite ∧ _
    exact ⟨by rw [circle_boundary]; exact Set.finite_empty,
      by show ((𝓡∂ 1).boundary circle.carrier).ncard = _; rw [circle_boundary]; simp⟩
  · show ((𝓡∂ 1).boundary interval.carrier).Finite ∧ _
    exact ⟨Set.finite_of_ncard_ne_zero (by rw [interval_boundary]; exact two_ne_zero),
      by show ((𝓡∂ 1).boundary interval.carrier).ncard = _; rw [interval_boundary]; simp⟩

theorem boundary_ofSeq_nil : (𝓡∂ 1).boundary (ofSeq []).carrier = ∅ :=
  Set.eq_empty_of_forall_notMem fun x _ => isEmpty_ofSeq_nil.elim x

theorem finite_boundary_ofSeq (l : List (Fin 2)) :
    ((𝓡∂ 1).boundary (ofSeq l).carrier).Finite := by
  induction l with
  | nil => rw [boundary_ofSeq_nil]; exact Set.finite_empty
  | cons a l ih =>
    show ((𝓡∂ 1).boundary ((ofFin a).carrier ⊕ (ofSeq l).carrier)).Finite
    rw [ModelWithCorners.boundary_disjointUnion]
    exact ((boundary_ofFin a).1.image _).union (ih.image _)

theorem ncard_boundary_ofSeq (l : List (Fin 2)) :
    ((𝓡∂ 1).boundary (ofSeq l).carrier).ncard = 2 * l.count 1 := by
  induction l with
  | nil => rw [boundary_ofSeq_nil]; simp
  | cons a l ih =>
    show ((𝓡∂ 1).boundary ((ofFin a).carrier ⊕ (ofSeq l).carrier)).ncard = _
    rw [ModelWithCorners.boundary_disjointUnion,
      Set.ncard_union_eq ?_ ((boundary_ofFin a).1.image _) ((finite_boundary_ofSeq l).image _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, ih, (boundary_ofFin a).2]
    · rw [show (a :: l).count 1 = [a].count 1 + l.count 1 by
        rw [← List.count_append]; rfl]
      ring
    · exact Set.disjoint_left.2 fun x ⟨y, _, hy⟩ ⟨z, _, hz⟩ => Sum.inl_ne_inr (hy.trans hz.symm)

theorem ofSeq_interval_orientation :
    (Manifold.Orientation.icc 0 1).Preserves (ofSeq [1]).orientation
      (Sum.inl : Icc (0 : ℝ) 1 → (ofSeq [1]).carrier) :=
  Manifold.Orientation.preserves_inl (Manifold.Orientation.icc 0 1) empty.orientation

theorem ofSeq_circle_orientation :
    (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation).Preserves
      (ofSeq [0]).orientation
      (Sum.inl : Manifold.OverHalfSpace 1 Circle → (ofSeq [0]).carrier) :=
  Manifold.Orientation.preserves_inl
    (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation) empty.orientation

/-- In a disjoint union both summands keep their orientations. -/
theorem sum_orientation (X Y : CompactOrientedCurve) :
    X.orientation.Preserves (X.sum Y).orientation (Sum.inl : X.carrier → (X.sum Y).carrier) ∧
      Y.orientation.Preserves (X.sum Y).orientation (Sum.inr : Y.carrier → (X.sum Y).carrier) :=
  ⟨Manifold.Orientation.preserves_inl X.orientation Y.orientation,
    Manifold.Orientation.preserves_inr X.orientation Y.orientation⟩

/-- The parameter of the interval increases in the positive direction: read as a real number,
the one-manifold of one interval keeps orientation at every point short of the right end. -/
theorem ofSeq_interval_increasing (z : Icc (0 : ℝ) 1) (hz : (z : ℝ) < 1) :
    (ofSeq [1]).orientation.PreservesAt Manifold.lineOrientation
      (Sum.elim intervalVal (fun _ => 0) : (ofSeq [1]).carrier → ℝ) (Sum.inl z) :=
  (Manifold.Orientation.preservesAt_comp_inl_iff (Manifold.Orientation.icc 0 1) empty.orientation
    Manifold.lineOrientation _ z).1 (Manifold.Orientation.preservesAt_subtypeVal_icc hz)

/-- The circle runs counterclockwise: `t ↦ exp (i t)` keeps orientation from the real line to the
one-manifold of one circle, and has the value `exp (i t)` in the plane. -/
theorem ofSeq_circle_counterclockwise :
    Manifold.lineOrientation.Preserves (ofSeq [0]).orientation
        (fun t : ℝ => (Sum.inl (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp t)) :
          (ofSeq [0]).carrier)) ∧
      ∀ t : ℝ, circleVal (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp t)) =
        Complex.exp (t * Complex.I) := by
  refine ⟨?_, fun t => ?_⟩
  · refine (Manifold.Orientation.preserves_inl_comp_iff circle.orientation empty.orientation
      Manifold.lineOrientation _).2 ?_
    show Manifold.lineOrientation.Preserves
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation)
      (fun t : ℝ => Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp t))
    exact (Manifold.ModelChange.preserves_equiv_comp_iff _ _
      (contMDiff_circleExp.mdifferentiable one_ne_zero)).2 Surface.preserves_circleExp
  · simp [circleVal, Circle.coe_exp]

/-- A later letter also carries the standard orientation. -/
theorem ofSeq_later_orientation :
    (Manifold.Orientation.icc 0 1).Preserves (ofSeq [0, 1]).orientation
      (fun x : Icc (0 : ℝ) 1 => (Sum.inr (Sum.inl x) : (ofSeq [0, 1]).carrier)) := by
  change (Manifold.Orientation.icc 0 1).Preserves
    (circle.sum (interval.sum empty)).orientation _
  exact (Manifold.Orientation.preserves_inr_comp_iff circle.orientation _ _ _).2
    (sum_orientation interval empty).1

/-- The one-manifold of a concatenation is the disjoint union of those of the two parts, in this
order. -/
theorem ofSeq_append (b : List (Fin 2)) : ∀ a : List (Fin 2),
    ∃ F : ((ofSeq a).sum (ofSeq b)).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ (ofSeq (a ++ b)).carrier,
      ((ofSeq a).sum (ofSeq b)).orientation.Preserves (ofSeq (a ++ b)).orientation F
  | [] => ⟨emptySum (ofSeq b), preserves_emptySum _⟩
  | x :: a => by
    obtain ⟨F, hF⟩ := ofSeq_append b a
    have h := Manifold.Orientation.Preserves.comp
      (OpenClosedBordism.preserves_sumCongr
        (Manifold.Orientation.preserves_diffeomorph_refl (ofFin x).orientation) hF)
      (preserves_sumAssoc (ofFin x) (ofSeq a) (ofSeq b))
      ((sumCongr (Diffeomorph.refl _ (ofFin x).carrier ∞) F).mdifferentiable (by simp))
      ((sumAssoc (ofFin x) (ofSeq a) (ofSeq b)).mdifferentiable (by simp))
    exact ⟨(sumAssoc (ofFin x) (ofSeq a) (ofSeq b)).trans
      (sumCongr (Diffeomorph.refl _ (ofFin x).carrier ∞) F), h⟩

end CompactOrientedCurve.Sanity

end
