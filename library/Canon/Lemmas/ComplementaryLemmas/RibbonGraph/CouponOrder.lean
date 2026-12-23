/-
The order of coupons along a ribbon is kept when a ribbon diagram is deformed.
-/
import Canon.Lemmas.RibbonGraph.CouponOrder
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# The order of two coupons on a ribbon under deformations

In a smooth family of ribbon diagrams every free end stays at its place, and the other end of its
ribbon stays on the same coupon. So the colours of the coupons joined along ribbons to a point of
the boundary do not change, and the stacks of two different coupons in the two orders cannot be
deformed into each other.

## Main results

* `ComplementaryLemmas.isJoined_iff_exists_leg`: the coupons joined to a point of the boundary are those at
  the other ends of ribbons that end there.
* `ComplementaryLemmas.isJoined_iff_of_isDeformableTo`: deformations keep their colours.
* `ComplementaryLemmas.not_isDeformableTo_of_isStack_elementary`: the two stacks of two different coupons
  on a ribbon.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff Topology

universe v u

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D D' : Diagram A B} {p : ℝ × ℝ × ℝ} {φ : Arrow C} {top : Bool}

/-- A connected set of points of ribbons that meets one ribbon lies on it. -/
theorem subset_strand_of_isPreconnected {S : Set (ℝ × ℝ × ℝ)} (hS : S ⊆ Prod.fst '' D.figure.1)
    (hc : _root_.IsPreconnected S) {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : D.strand r s ∈ S) : S ⊆ D.strand r '' Icc 0 1 := by
  have hcl (r) : IsClosed (D.strand r '' Icc 0 1) :=
    (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hc _ _ (hcl r)
    (isClosed_iUnion_of_finite fun r' : {r' // r' ≠ r} => hcl r') (fun p hp => ?_) ?_).resolve_right
    fun hS => ?_
  · obtain ⟨_, ⟨r', s, hs, a, -, b, -, c, rfl⟩, rfl⟩ := hS hp
    rcases eq_or_ne r' r with rfl | h'
    · exact .inl ⟨s, hs, rfl⟩
    · exact .inr (mem_iUnion.2 ⟨⟨r', h'⟩, s, hs, rfl⟩)
  · refine eq_empty_of_forall_notMem fun p ⟨_, ⟨s, hs, e⟩, h⟩ => ?_
    obtain ⟨⟨r', h'⟩, s', hs', e'⟩ := mem_iUnion.1 h
    exact h' (D.strand_injective _ _ _ _ hs hs' (e.trans e'.symm)).1.symm
  · obtain ⟨⟨r', h'⟩, s', hs', e⟩ := mem_iUnion.1 (hS h)
    exact h' (D.strand_injective _ _ _ _ hs' hs e).1

/-- The coupons joined to a point of a face of the cube are those at the other ends of the ribbons
that end there. -/
theorem isJoined_iff_exists_leg (hp : p.2.2 = level top) : D.figure.IsJoined p φ ↔
    ∃ (r : Fin D.graph.ribbons) (e : Bool) (c : Fin D.graph.coupons) (top' : Bool),
      D.graph.IsFree (r, e) ∧ D.strand r (level e) = p ∧ (r, !e) ∈ D.graph.legs c top' ∧
        Arrow.mk (D.colouring.coupon c) = φ := by
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl, S, hS, hc, hpS, y, hy, q, rfl⟩
    obtain ⟨_, ⟨r, s, hs, a, -, b, -, x, rfl⟩, rfl⟩ := hS hpS
    obtain ⟨s', hs', e'⟩ := subset_strand_of_isPreconnected hS hc hs hpS hy
    obtain ⟨e', top', hleg, -, -⟩ := D.strand_plaque r c s' q hs' q.2 e'
    have hfree : ∃ e, D.graph.IsFree (r, e) ∧ s = level e := by
      by_contra h
      push Not at h
      have := (D.strand_mem_openCube r s hs h).2
      rw [show (D.strand r s).2.2 = level top from hp] at this
      cases top <;> simp [level] at this
    obtain ⟨e, he, rfl⟩ := hfree
    obtain rfl : e' = !e := by
      cases e <;> cases e' <;> first | rfl | exact absurd hleg (he.2 c top')
    exact ⟨r, e, c, top', he, rfl, hleg, rfl⟩
  · rintro ⟨r, e, c, top', -, rfl, hleg, rfl⟩
    obtain ⟨xs, -, hxs, hl⟩ := D.legs_attached c top'
    obtain ⟨i, hi, e'⟩ := List.getElem_of_mem hleg
    have hi' : i < xs.length := hl.length_eq ▸ hi
    replace hl := hl.get hi hi'
    rw [List.get_eq_getElem, e'] at hl
    have hx := hxs _ (List.getElem_mem hi')
    have h0 (e : Bool) : (level e : ℝ) ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    refine ⟨_, ⟨c, rfl⟩, rfl, D.strand r '' Icc 0 1, ?_,
      isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.continuousOn, ⟨_, h0 e, rfl⟩,
      _, ⟨_, h0 !e, rfl⟩, ⟨(_, level top'), ⟨hx.1.le, hx.2.le⟩, h0 top'⟩, hl.1.symm⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- In a smooth family of diagrams a free end stays at its place. -/
theorem strand_eq_of_isFree (F : Family A B (Icc (0 : ℝ) 1)) {r : Fin F.graph.ribbons} {e : Bool}
    (h : F.graph.IsFree (r, e)) : F.strand r (0, level e) = F.strand r (1, level e) := by
  have hfin : (⋃ top, (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => (a.1.1, a.1.2, (level top : ℝ))) ''
      (if top then B else A).pts).Finite :=
    finite_iUnion fun top => (if top then B else A).finite.image _
  refine isPreconnected_Icc.constant_of_mapsTo hfin.isDiscrete
    (f := fun t => F.strand r (t, level e))
    ((F.strand_contDiffOn r).continuousOn.comp (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩)
    (fun t ht => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  obtain ⟨top, a, ha, -, -, hv, -⟩ := (F.diagram t ht).free_end (r, e) h
  exact mem_iUnion.2 ⟨top, a, ha, hv.symm⟩

/-- **Deformations keep the coupons joined to a point of the boundary.** -/
theorem isJoined_iff_of_isDeformableTo (h : D.IsDeformableTo D') (hp : p.2.2 = level top) :
    D.figure.IsJoined p φ ↔ D'.figure.IsJoined p φ := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · rw [h]
    · obtain ⟨F, h₀, h₁⟩ := isDeformationStep_iff_exists_family.1 h
      rw [F.eq_diagram (left_mem_Icc.2 zero_le_one) h₀,
        F.eq_diagram (right_mem_Icc.2 zero_le_one) h₁, isJoined_iff_exists_leg hp,
        isJoined_iff_exists_leg hp]
      refine exists_congr fun r => exists_congr fun e => exists_congr fun c => exists_congr fun _ =>
        and_congr_right fun hf => ?_
      exact iff_of_eq (congrArg (fun q => q = p ∧ _) (strand_eq_of_isFree F hf))
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The order of two coupons on a ribbon is kept.** For two different endomorphisms `f` and `g` of
an object, a stack of the diagram of `f` below that of `g` cannot be deformed into a stack of the
diagram of `g` below that of `f`. -/
theorem not_isDeformableTo_of_isStack_elementary {X : C} {f g : X ⟶ X} (hfg : f ≠ g)
    {H H' : Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)}
    (h : (elementary f).IsStack (elementary g) H) (h' : (elementary g).IsStack (elementary f) H') :
    ¬ H.IsDeformableTo H' := fun hH =>
  not_isJoined_of_isStack_elementary hfg h'
    ((isJoined_iff_of_isDeformableTo (top := false) hH rfl).1 (isJoined_of_isStack_elementary h))

end ComplementaryLemmas
