/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Normal.StraightSimple
import Canon.Lemmas.QuantumTrace.Lead.ArcHeights
import Canon.Lemmas.Skein.BoundaryEdgeOrder

/-!
# A straight position with other states is a diagram of Müller's basis

The straight position of a positively ordered simple diagram stands vertically over a simple
diagram, in the positive order, whatever the states of its ends are.  So it is a diagram of
Müller's basis as soon as the states are `+` on the arcs which are no corner arcs and are uniform
on the corner arcs at each puncture.

## Main statements

* `Skein.MullerSmoothing.IsStraightDiagram.isPositivelyOrdered_ofParam`: the positive order.
* `Skein.MullerSmoothing.IsStraightDiagram.isMullerDiagram_ofParam`: the diagram of Müller's basis.
-/

open Set Function Surface Surface.IdealRealization
open scoped Topology ContDiff Manifold

universe u t

noncomputable section

namespace Skein

/-- Two points of one boundary edge of which one comes before the other lie on the boundary, in
one component of it. -/
theorem BoundaryPrecedes.mem_boundary_and_connectedComponentIn_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {v w : S}
    (h : BoundaryPrecedes o v w) :
    v ∈ I.boundary S ∧ w ∈ I.boundary S ∧
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w := by
  obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, hxv, hyw⟩ := h
  have hv : v ∈ I.boundary S := hxv ▸ (hψ.2.2.2 _).2 hx
  refine ⟨hv, hyw ▸ (hψ.2.2.2 _).2 hy, connectedComponentIn_eq ?_⟩
  refine (isPreconnected_range (hψ.1.continuous.comp
    HalfPlaneBoundary.continuous_bpt)).subset_connectedComponentIn
    ⟨x.1 1, by rw [Function.comp_apply, ← HalfPlaneBoundary.eq_bpt hx, hxv]⟩ ?_
    ⟨y.1 1, by rw [Function.comp_apply, ← HalfPlaneBoundary.eq_bpt hy, hyw]⟩
  rintro _ ⟨s, rfl⟩
  exact (hψ.2.2.2 _).2 (HalfPlaneBoundary.bpt_val_zero s)

namespace MullerSmoothing

variable {F : Type u} {E : Type t} [Finite F] {side₀ : F → Fin 3 → E}
  [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)} {P : ClosurePattern side₀} {n m : ℕ}
  {c : Fin n → ℝ → IdealRealization side₀} {γ₀ γ : Fin m → ℝ → IdealRealization side₀}
  {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ} {σ : Fin m → Bool → ℤˣ}
  {e : Fin m × Bool ≃ P.End}

/-- The projection of the straight position is the union of its curves and arcs. -/
theorem IsStraightDiagram.fst_image_ofParam (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (σ' : Fin m → Bool → ℤˣ) :
    Prod.fst '' (StatedTangle.ofParam h.isTangleParam σ').1.1 =
      (⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨_, hp | hp, rfl⟩
    · obtain ⟨i, x, s, -, rfl⟩ := hp
      exact Or.inl (mem_iUnion.2 ⟨i, x, rfl⟩)
    · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨k, x.1, hx.1, rfl⟩)
  · rintro (hz | hz)
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hz
      exact ⟨_, Or.inl ⟨i, x, 0, by norm_num, rfl⟩, rfl⟩
    · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hz
      exact ⟨_, Or.inr (mem_iUnion.2 ⟨k, (x, 0), ⟨hx, by norm_num⟩, rfl⟩), rfl⟩

/-- The straight position stands vertically: its fibres are intervals. -/
theorem IsStraightDiagram.ordConnected_ofParam (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (σ' : Fin m → Bool → ℤˣ) (z : IdealRealization side₀) :
    {y : ℝ | (z, y) ∈ (StatedTangle.ofParam h.isTangleParam σ').1.1}.OrdConnected := by
  refine ⟨fun u hu v hv y hy => ?_⟩
  have hρ := h.pos
  -- a value between two values in `[a - ρ, a + ρ]` is one of them
  have key : ∀ a s s' : ℝ, s ∈ Icc (-1 : ℝ) 1 → s' ∈ Icc (-1 : ℝ) 1 → u = a + ρ * s →
      v = a + ρ * s' → ∃ s'' ∈ Icc (-1 : ℝ) 1, a + ρ * s'' = y := fun a s s' hs hs' e e' =>
    ⟨(y - a) / ρ, ⟨by rw [le_div_iff₀ hρ]; nlinarith [hy.1, hs.1], by
      rw [div_le_iff₀ hρ]; nlinarith [hy.2, hs'.2]⟩, by field_simp; ring⟩
  rcases hu with ⟨j, x, s, hs, hxu⟩ | hu <;> rcases hv with ⟨j', x', s', hs', hxv⟩ | hv
  · simp only [verticalBand, Prod.mk.injEq] at hxu hxv
    obtain ⟨rfl, K, hK⟩ := h.isFanInput.isCurveSystem.eq_imp _ _ _ _ (hxu.1.trans hxv.1.symm)
    have hζ : ζ j x' = ζ j x := by
      rw [hK]
      simpa using (h.periodic j).int_mul K x
    obtain ⟨s'', hs'', hy''⟩ := key (ζ j x) s s' (abs_le.1 hs) (abs_le.1 hs') hxu.2.symm
      (hζ ▸ hxv.2.symm)
    exact Or.inl ⟨j, x, s'', abs_le.2 hs'', Prod.ext hxu.1 hy''⟩
  · obtain ⟨j', ⟨x', s'⟩, hs', hxv⟩ := mem_iUnion.1 hv
    simp only [verticalBand, Prod.mk.injEq] at hxu hxv
    exact absurd (hxv.1.trans hxu.1.symm) (h.isFanInput.ne_curve j' j x x' hs'.1)
  · obtain ⟨j, ⟨x, s⟩, hs, hxu⟩ := mem_iUnion.1 hu
    simp only [verticalBand, Prod.mk.injEq] at hxu hxv
    exact absurd (hxu.1.trans hxv.1.symm) (h.isFanInput.ne_curve j j' x' x hs.1)
  · obtain ⟨j, ⟨x, s⟩, hs, hxu⟩ := mem_iUnion.1 hu
    obtain ⟨j', ⟨x', s'⟩, hs', hxv⟩ := mem_iUnion.1 hv
    simp only [verticalBand, Prod.mk.injEq] at hxu hxv
    obtain ⟨rfl, rfl⟩ := h.isFanInput.eq_imp _ _ _ hs.1 _ hs'.1 (hxu.1.trans hxv.1.symm)
    obtain ⟨s'', hs'', hy''⟩ := key (η j x) s s' hs.2 hs'.2 hxu.2.symm hxv.2.symm
    exact Or.inr (mem_iUnion.2 ⟨j, (x, s''), ⟨hs.1, hs''⟩, Prod.ext hxu.1 hy''⟩)

/-- The straight position is positively ordered, whatever its states are. -/
theorem IsStraightDiagram.isPositivelyOrdered_ofParam
    (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e) (σ' : Fin m → Bool → ℤˣ) :
    (StatedTangle.ofParam h.isTangleParam σ').IsPositivelyOrdered
      (orientation (side := side₀)) := by
  intro p hp p' hp' hpr
  obtain ⟨hb, hb', hcomp⟩ := hpr.mem_boundary_and_connectedComponentIn_eq
  have hends : ∀ y ∈ (StatedTangle.ofParam h.isTangleParam σ').1.1,
      y.1 ∈ (𝓡∂ 2).boundary (IdealRealization side₀) →
      ∃ q : Fin m × Bool, y.1 = γ q.1 (endParam q.2) ∧ |y.2 - η q.1 (endParam q.2)| ≤ ρ := by
    rintro y (⟨i, x, s, hs, rfl⟩ | hy) hyb
    · exact absurd hyb (ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left
        (h.isFanInput.isCurveSystem.isInteriorPoint i x))
    · obtain ⟨i, ⟨x, s⟩, hs, rfl⟩ := mem_iUnion.1 hy
      have hbound : |η i x + ρ * s - η i x| ≤ ρ := by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos h.pos]
        exact mul_le_of_le_one_right h.pos.le (abs_le.2 hs.2)
      rcases (h.isFanInput.mem_boundary_iff i x hs.1).1 hyb with rfl | rfl
      · exact ⟨(i, false), rfl, hbound⟩
      · exact ⟨(i, true), rfl, hbound⟩
  obtain ⟨q, hq, hd⟩ := hends p hp hb
  obtain ⟨q', hq', hd'⟩ := hends p' hp' hb'
  rw [hq, hq'] at hpr hcomp
  have hlt := h.lt_of_precedes q q' hpr
  have hne : q ≠ q' := fun he => lt_irrefl _ (he ▸ hlt)
  have harcs : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
      (fun i : Fin 0 => i.elim0) fun k => verticalBand (γ k) (η k) ρ := by
    have h0 := h.isTangleParam.reindex (e := (Fin.elim0 : Fin 0 → Fin n)) (fun i => i.elim0)
      (e' := id) injective_id
    rwa [show (fun l : Fin 0 => verticalBand (c l.elim0) (ζ l.elim0) ρ) =
      fun i : Fin 0 => i.elim0 from funext fun i => i.elim0] at h0
  have hgap := harcs.two_mul_lt_abs_sub_of_verticalBand h.pos hne hcomp
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hgap
  linarith [(abs_le.1 hd).2, (abs_le.1 hd').1]

/-- **The straight position with other states is a diagram of Müller's basis** when the states
are `+` on the arcs which are no corner arcs and uniform on the corner arcs at each puncture. -/
theorem IsStraightDiagram.isMullerDiagram_ofParam
    (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1)) {σ' : Fin m → Bool → ℤˣ}
    (hplain : ∀ k, (¬ ∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (γ k '' Icc 0 1)) → ∀ d, σ' k d = 1)
    (huni : ∀ ψ, IsCornerChart (𝓡∂ 2) ψ → ∀ k k', IsCornerCurveAt (𝓡∂ 2) ψ (γ k '' Icc 0 1) →
      IsCornerCurveAt (𝓡∂ 2) ψ (γ k' '' Icc 0 1) → ∀ d d', σ' k d = σ' k' d') :
    (StatedTangle.ofParam h.isTangleParam σ').IsMullerDiagram
      (orientation (side := side₀)) := by
  classical
  have hpr := h.fst_image_ofParam σ'
  -- a labelled end is the end of an arc, which is the component of the projection through it
  have hend : ∀ x l, ∀ p ∈ (StatedTangle.ofParam h.isTangleParam σ').1.2 l,
      p.1 ∈ connectedComponentIn
        (Prod.fst '' (StatedTangle.ofParam h.isTangleParam σ').1.1) x →
      ∃ k d, σ' k d = l ∧ connectedComponentIn
        (Prod.fst '' (StatedTangle.ofParam h.isTangleParam σ').1.1) x = γ k '' Icc 0 1 := by
    intro x l p hp hpx
    rw [hpr] at hpx ⊢
    obtain ⟨k, s, -, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩ := hp
    · exact ⟨k, false, hl, (connectedComponentIn_eq hpx).trans
        (h.isFanInput.connectedComponentIn_eq.2 k _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)⟩
    · exact ⟨k, true, hl, (connectedComponentIn_eq hpx).trans
        (h.isFanInput.connectedComponentIn_eq.2 k _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)⟩
  refine ⟨hpr ▸ h.isSimpleDiagram hD, h.ordConnected_ofParam σ',
    h.isPositivelyOrdered_ofParam σ', fun x hx l p hp hpx => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨k, d, rfl, hC⟩ := hend x l p hp hpx
    exact hplain k (hC ▸ hx) d
  · by_cases hex : ∃ k, IsCornerCurveAt (𝓡∂ 2) ψ (γ k '' Icc 0 1)
    · obtain ⟨k₀, hk₀⟩ := hex
      refine ⟨σ' k₀ false, fun x hx l p hp hpx => ?_⟩
      obtain ⟨k, d, rfl, hC⟩ := hend x l p hp hpx
      exact huni ψ hψ k k₀ (hC ▸ hx) hk₀ d false
    · refine ⟨1, fun x hx l p hp hpx => ?_⟩
      obtain ⟨k, d, rfl, hC⟩ := hend x l p hp hpx
      exact absurd ⟨k, hC ▸ hx⟩ hex

end MullerSmoothing

end Skein
