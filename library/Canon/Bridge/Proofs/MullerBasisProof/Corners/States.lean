/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.AroundCusp
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Totals
import Canon.Bridge.Proofs.MullerBasisProof.Normal.Diagram

/-!
# The states of a diagram of Müller's basis

The strands at the ends of the arcs around the cusp of a boundary side are read off the totals
of a diagram: on the side which leaves the cusp those nearest to the cusp, on the side which
arrives those of smallest numbers.  In a diagram of Müller's basis the states are then given by
the totals and by the set of cusps whose arcs have the states `-`.

## Main definitions

* `Surface.ClosurePattern.IsCornerStrand`: the strands of the arcs around a cusp.

## Main statements

* `Surface.ClosurePattern.HasTotals.isCornerStrand_iff`: they are those of arcs around the cusp.
* `Skein.MullerSmoothing.IsStraightDiagram.exists_state_iff`: the states of a diagram of
  Müller's basis.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization IdealTriangulation

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [hs₀ : Fact (SideLeTwo side₀)]
  [Finite F]

/-- The strand `z` is at an end of one of the arcs around the cusp which the side `b` leaves,
for the totals `tot`: its rank from the cusp, read on the side which leaves it or on the side
which arrives at it, is less than half the excesses at all corners of the fan. -/
def IsCornerStrand (P : ClosurePattern side₀) (tot : E → ℕ) (b : BoundarySide side₀)
    (z : P.End) : Prop :=
  ∃ r : ℕ,
    (∀ c ∈ cuspCorners hs₀.out b, 2 * (r : ℤ) < cornerExcess side₀ (fun l => (tot l : ℤ)) c) ∧
    ((z.1 = b ∧ r + z.2 + 1 = P.num b) ∨
      ∃ (c₀ : (F ⊕ F) × Fin 3) (n : ℕ) (a : ℕ → F) (k : ℕ → Fin 3),
        IsBoundaryFan hs₀.out c₀ n a k ∧ (a 0, k 0) = b.1 ∧
          z.1.1 = (a (n - 1), k (n - 1) + 2) ∧ (z.2 : ℕ) = r)

variable {P : ClosurePattern side₀} {hsurj : ∀ e, ∃ f k, side₀ f k = e} {n m : ℕ}
  {e : Fin m × Bool ≃ P.End} {c : Fin n → ℝ → IdealRealization side₀}
  {γ : Fin m → ℝ → IdealRealization side₀} {tot : E → ℕ}

/-- An arc is around a cusp, read from one of its ends, when the rank of this end is less than
the corner numbers, and then the other end has this number on the last side. -/
theorem HasTotals.isAroundCusp_iff (h : HasTotals hsurj c γ e tot) (b : BoundarySide side₀)
    (q : Fin m × Bool) :
    IsAroundCusp b (arcEnd γ q) ↔ (e q).1 = b ∧ ∀ d ∈ cuspCorners hs₀.out b,
      2 * ((P.num b : ℤ) - (e q).2 - 1) < cornerExcess side₀ (fun l => (tot l : ℤ)) d := by
  have hnum : ∀ z : P.End, P.num z.1 - (z.2 : ℕ) - 1 + z.2 + 1 = P.num z.1 := fun z => by
    have := z.2.2
    omega
  constructor
  · intro H
    have hq : arcEnd γ q 0 ∈ sideSet (e q).1 := h.isFanInput.mem_sideSet q
    have hb : (e q).1 = b := eq_of_mem_sideSet hq H.mem_sideSet
    obtain ⟨c₀, n', a, k, g, h₁, h₂, hfan, hab, hg, e₁, e₂, hh⟩ := H
    refine ⟨hb, (hfan.forall_cuspCorners_iff hab).2 fun i hi => ?_⟩
    have := (h.exists_fanPath_iff q hfan (by rw [hb, hab]) (hnum (e q))).2 g h₁ h₂ hg e₁ e₂ hh i hi
    have h1 := (e q).2.2
    rw [← hb]
    omega
  · rintro ⟨hb, hd⟩
    obtain ⟨c₀, n', a, k, hfan, hab⟩ := exists_isBoundaryFan_first hs₀.out b
    rw [hfan.forall_cuspCorners_iff hab] at hd
    obtain ⟨⟨g, h₁, h₂, hg, e₁, e₂, hh⟩, -⟩ :=
      (h.exists_fanPath_iff q hfan (by rw [hb, hab]) (hnum (e q))).1 fun i hi => by
        have := hd i hi
        have h1 := (e q).2.2
        rw [← hb] at this
        omega
    exact ⟨c₀, n', a, k, g, h₁, h₂, hfan, hab, hg, e₁, e₂, hh⟩

/-- **The strands of the arcs around a cusp.** -/
theorem HasTotals.isCornerStrand_iff (h : HasTotals hsurj c γ e tot) (b : BoundarySide side₀)
    (q : Fin m × Bool) :
    P.IsCornerStrand tot b (e q) ↔
      IsAroundCusp b (arcEnd γ q) ∨ IsAroundCusp b (arcEnd γ (q.1, !q.2)) := by
  obtain ⟨c₀, n', a, k, hfan, hab⟩ := exists_isBoundaryFan_first hs₀.out b
  constructor
  · rintro ⟨r, hr, ⟨hb, hsum⟩ | ⟨c₁, n₁, a₁, k₁, hfan₁, hab₁, hlast, hnumr⟩⟩
    · refine Or.inl ((h.isAroundCusp_iff b q).2 ⟨hb, fun d hd => ?_⟩)
      have := hr d hd
      omega
    · -- the end of the same arc on the side which leaves the cusp
      have hrlt : r < P.num b := by
        have h0 := hr (a₁ 0, k₁ 0) ((hfan₁.mem_cuspCorners_iff hab₁).2 ⟨0, hfan₁.pos, rfl⟩)
        obtain ⟨x, hx⟩ := h.exists_cornerExcess_eq (a₁ 0, k₁ 0 + 1)
        change 2 * (r : ℤ) < (tot (side₀ (a₁ 0) (k₁ 0)) : ℤ) + tot (side₀ (a₁ 0) (k₁ 0 + 2)) -
          tot (side₀ (a₁ 0) (k₁ 0 + 1)) at h0
        change (tot (side₀ (a₁ 0) (k₁ 0 + 1)) : ℤ) + tot (side₀ (a₁ 0) (k₁ 0 + 1 + 2)) -
          tot (side₀ (a₁ 0) (k₁ 0 + 1 + 1)) = 2 * x at hx
        rw [add_assoc (k₁ 0) 1 2, add_assoc (k₁ 0) 1 1, show (1 + 2 : Fin 3) = 0 from rfl,
          show (1 + 1 : Fin 3) = 2 from rfl, add_zero] at hx
        rw [h.num_eq b, ← hab₁]
        dsimp only
        omega
      set q' := e.symm ⟨b, ⟨P.num b - 1 - r, by omega⟩⟩ with hq'
      have he' : e q' = ⟨b, ⟨P.num b - 1 - r, by omega⟩⟩ := e.apply_symm_apply _
      have har : IsAroundCusp b (arcEnd γ q') :=
        (h.isAroundCusp_iff b q').2 ⟨by rw [he'], fun d hd => by
          have := hr d hd
          rw [he']
          simp only
          omega⟩
      obtain ⟨-, hside, hn⟩ := (h.exists_fanPath_iff q' hfan₁ (by rw [he', hab₁]) (r := r)
        (by rw [he']; simp only; omega)).1 fun i hi =>
          hr _ ((hfan₁.mem_cuspCorners_iff hab₁).2 ⟨i, hi, rfl⟩)
      have heq : e (q'.1, !q'.2) = e q :=
        end_ext (Subtype.ext (hside.trans hlast.symm)) (hn.trans hnumr.symm)
      refine Or.inr ?_
      rw [← e.injective heq]
      simpa using har
  · rintro (H | H)
    · obtain ⟨hb, hd⟩ := (h.isAroundCusp_iff b q).1 H
      have := (e q).2.2
      refine ⟨P.num b - (e q).2 - 1, fun d hd' => ?_, Or.inl ⟨hb, ?_⟩⟩ <;> rw [← hb] at *
      · have := hd d hd'
        omega
      · omega
    · obtain ⟨hb, hd⟩ := (h.isAroundCusp_iff b (q.1, !q.2)).1 H
      set r := P.num (e (q.1, !q.2)).1 - (e (q.1, !q.2)).2 - 1 with hr
      have hlt := (e (q.1, !q.2)).2.2
      have hd' : ∀ d ∈ cuspCorners hs₀.out b,
          2 * (r : ℤ) < cornerExcess side₀ (fun l => (tot l : ℤ)) d := fun d hd' => by
        have := hd d hd'
        rw [← hb] at this
        omega
      obtain ⟨-, hside, hn⟩ := (h.exists_fanPath_iff (q.1, !q.2) hfan (by rw [hb, hab]) (r := r)
        (by omega)).1 fun i hi => hd' _ ((hfan.mem_cuspCorners_iff hab).2 ⟨i, hi, rfl⟩)
      rw [Bool.not_not] at hside hn
      exact ⟨r, hd', Or.inr ⟨c₀, n', a, k, hfan, hab, hside, hn⟩⟩

/-- A strand of the arcs around a cusp is an end of an arc around it, read from either end. -/
theorem HasTotals.isCornerStrand_iff_exists (h : HasTotals hsurj c γ e tot)
    (b : BoundarySide side₀) (k : Fin m) (d : Bool) :
    P.IsCornerStrand tot b (e (k, d)) ↔ ∃ d', IsAroundCusp b (arcEnd γ (k, d')) := by
  rw [h.isCornerStrand_iff b (k, d)]
  constructor
  · rintro (H | H) <;> exact ⟨_, H⟩
  · rintro ⟨d', H⟩
    cases d <;> cases d' <;> simp_all

end Surface.ClosurePattern

namespace Skein.MullerSmoothing

open Surface Surface.IdealRealization Surface.ClosurePattern

variable {F : Type u} {E : Type t} [Finite F] [Nonempty F] {side₀ : F → Fin 3 → E}
  [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)} {P : ClosurePattern side₀} {n m : ℕ}
  {c : Fin n → ℝ → IdealRealization side₀} {γ₀ γ : Fin m → ℝ → IdealRealization side₀}
  {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ} {σ : Fin m → Bool → ℤˣ}
  {e : Fin m × Bool ≃ P.End} {tot : E → ℕ}

omit [Nonempty F] in
/-- The state of an end of the straight position is that of an end of the tangle over the same
point of the diagram. -/
theorem IsStraightDiagram.exists_mem_ends
    (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e) (q : Fin m × Bool) :
    ∃ p ∈ T.1.2 (σ q.1 q.2), p.1 = γ₀ q.1 (endParam q.2) := by
  have hIb : endParam q.2 ∈ Icc (0 : ℝ) 1 := by cases q.2 <;> simp [endParam]
  have hbd : γ₀ q.1 (endParam q.2) ∈ (𝓡∂ 2).boundary (IdealRealization side₀) :=
    (h.mem_boundary_iff _ _ hIb).2 (by cases q.2 <;> simp [endParam])
  obtain ⟨⟨z, t⟩, hp, hz⟩ := h.iUnion_eq.subset (Or.inr (mem_iUnion.2 ⟨q.1, _, hIb, rfl⟩))
  obtain rfl : z = γ₀ q.1 (endParam q.2) := hz
  obtain ⟨l, hl⟩ : ∃ l, (γ₀ q.1 (endParam q.2), t) ∈ T.1.2 l :=
    T.exists_mem_ends hp hbd
  rw [h.state_eq l _ hl q (h.endPoint q).symm]
  exact ⟨_, hl, rfl⟩

/-- **The states of a diagram of Müller's basis.**  There is a set `M` of boundary sides, each
with an arc around its cusp, such that the ends with the state `-` are the ends of the arcs
around these cusps. -/
theorem IsStraightDiagram.exists_state_iff
    (h : IsStraightDiagram hsurj T P c γ₀ γ ζ η ρ σ e)
    (hT : T.IsMullerDiagram (orientation (side := side₀))) (ht : HasTotals hsurj c γ e tot) :
    ∃ M : Set (BoundarySide side₀),
      (∀ b ∈ M, ∃ z : P.End, P.IsCornerStrand tot b z) ∧
      ∀ q : Fin m × Bool, σ q.1 q.2 = -1 ↔ ∃ b ∈ M, P.IsCornerStrand tot b (e q) := by
  have hIb : ∀ d : Bool, endParam d ∈ Icc (0 : ℝ) 1 := fun d => by cases d <;> simp [endParam]
  -- an end around a cusp lies on a corner curve of a chart at it
  have hcorner : ∀ (b : BoundarySide side₀) (q : Fin m × Bool),
      P.IsCornerStrand tot b (e q) →
      ∀ {ψ : EuclideanHalfSpace 2 → IdealRealization side₀} {r : ℝ},
        IsCuspCorner b.1.1 b.1.2 r ψ → 0 < r → r ≤ 1 / 16 →
        IsCornerCurveAt (𝓡∂ 2) ψ (connectedComponentIn (Prod.fst '' T.1.1)
          (γ₀ q.1 (endParam q.2))) := by
    intro b q hq ψ r hψ hr hr'
    rw [h.component_arc q.1 _ (hIb q.2)]
    rcases (ht.isCornerStrand_iff b q).1 hq with H | H
    · exact ((isAroundCusp_arcEnd_iff b q (h.homotopicRelEnds q.1)).2 H).isCornerCurveAt hψ hr hr'
        (h.continuousOn q.1) (h.injOn q.1) (h.mem_boundary_iff q.1)
    · exact ((isAroundCusp_arcEnd_iff b (q.1, !q.2) (h.homotopicRelEnds q.1)).2 H).isCornerCurveAt
        hψ hr hr' (h.continuousOn q.1) (h.injOn q.1) (h.mem_boundary_iff q.1)
  refine ⟨{b | ∃ q, σ q.1 q.2 = -1 ∧ P.IsCornerStrand tot b (e q)},
    fun b ⟨q, _, hq⟩ => ⟨_, hq⟩, fun q => ⟨fun hσ => ?_, ?_⟩⟩
  · -- an end with the state `-` is on a corner curve
    obtain ⟨p, hp, hpq⟩ := h.exists_mem_ends q
    have hcc : p.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) (γ₀ q.1 (endParam q.2)) := by
      rw [hpq]
      exact mem_connectedComponentIn
        (h.iUnion_eq.subset (Or.inr (mem_iUnion.2 ⟨q.1, _, hIb q.2, rfl⟩)))
    by_contra hne
    refine (show (-1 : ℤˣ) ≠ 1 by decide)
      (hσ.symm.trans (hT.2.2.2.1 (γ₀ q.1 (endParam q.2)) ?_ (σ q.1 q.2) p hp hcc))
    rintro ⟨ψ, hψ⟩
    rw [h.component_arc q.1 _ (hIb q.2)] at hψ
    obtain ⟨b, d, hb, -⟩ := exists_isAroundCusp_of_isCornerCurveAt hsurj hψ (h.continuousOn q.1)
      (h.injOn q.1) (h.mem_boundary_iff q.1)
    rw [isAroundCusp_arcEnd_iff b (q.1, d) (h.homotopicRelEnds q.1)] at hb
    have hbs : P.IsCornerStrand tot b (e q) := by
      refine (ht.isCornerStrand_iff b q).2 ?_
      obtain ⟨j, d'⟩ := q
      cases d <;> cases d' <;> simp_all
    exact hne ⟨b, ⟨q, hσ, hbs⟩, hbs⟩
  · rintro ⟨b, ⟨q', hσ', hq'⟩, hq⟩
    obtain ⟨r, hr, hr', ψ, hψ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧ ∃ ψ,
        IsCuspCorner b.1.1 b.1.2 r ψ :=
      ⟨1 / 16, by norm_num, le_rfl, exists_isCuspCorner b.2 (by norm_num) le_rfl⟩
    obtain ⟨ε, hε⟩ := hT.2.2.2.2 ψ (hψ.isCornerChart b.2 hr hr')
    have hst : ∀ q : Fin m × Bool, P.IsCornerStrand tot b (e q) → σ q.1 q.2 = ε := fun q hq => by
      obtain ⟨p, hp, hpq⟩ := h.exists_mem_ends q
      refine hε _ (hcorner b q hq hψ hr hr') _ p hp ?_
      rw [hpq]
      exact mem_connectedComponentIn
        (h.iUnion_eq.subset (Or.inr (mem_iUnion.2 ⟨q.1, _, hIb q.2, rfl⟩)))
    rw [hst q hq, ← hst q' hq', hσ']

end Skein.MullerSmoothing
