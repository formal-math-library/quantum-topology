/-
The figures of networks drawn in the coordinates of a two-point disc.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Drawn
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Rays

/-!
# Figures of planar networks

A network in the slice whose ribbons are curves of the unit disc in the coordinates, framed
vertically, has as figure the lift of the coloured directed points of its curves.

## Main definitions

* `DefectTQFT.FRS.TwoPointDisc.sliceLift`: the lift.

## Main results

* `DefectTQFT.FRS.TwoPointDisc.strandFigure_drawn`: the figure of such a network.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR DefectTQFT.TwoPointDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointDisc

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ')

/-- The differential of the inverse of the coordinates. -/
abbrev ptDeriv (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) T.pt p

/-- The directed coloured points of the open disc, as framed points of the slice. -/
def sliceLift (P : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) :
    Set (Σ x : T.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  {z | ∃ p w Y, (p, w, Y) ∈ P ∧ p.1 ^ 2 + p.2 ^ 2 < 1 ∧ ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = ⟨(T.pt p, 0), ((T.ptDeriv p w, 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
      ((T.ptDeriv p (c • w), b) : EuclideanSpace ℝ (Fin 2) × ℝ), Y⟩}

omit [RightRigidCategory C] in
theorem sliceLift_union (P Q : Set ((ℝ × ℝ) × (ℝ × ℝ) × C)) :
    T.sliceLift (P ∪ Q) = T.sliceLift P ∪ T.sliceLift Q := by
  ext z
  simp only [sliceLift, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨p, w, Y, h | h, rest⟩
    exacts [Or.inl ⟨p, w, Y, h, rest⟩, Or.inr ⟨p, w, Y, h, rest⟩]
  · rintro (⟨p, w, Y, h, rest⟩ | ⟨p, w, Y, h, rest⟩)
    exacts [⟨p, w, Y, Or.inl h, rest⟩, ⟨p, w, Y, Or.inr h, rest⟩]

omit [RightRigidCategory C] in
/-- A point of the disc is inside when the height over it is positive. -/
theorem height_pos_iff (D : Double T.sheet) {p : ℝ × ℝ} (hp : p ∈ unitDisc) :
    (0 : ℝ) ^ 2 < D.height (T.pt p) ↔ p.1 ^ 2 + p.2 ^ 2 < 1 := by
  have h0 := D.isBoundaryDefining.eq_zero_iff (T.pt p)
  rw [T.mem_boundary_iff, T.coord_pt hp] at h0
  rw [zero_pow two_ne_zero]
  exact ⟨fun h => lt_of_le_of_ne hp fun e => h.ne' (h0.2 e),
    fun h => (D.isBoundaryDefining.nonneg _).lt_of_ne fun e => h.ne (h0.1 e.symm)⟩

/-- **The figure of a drawn network.** -/
theorem strandFigure_drawn (D : Double T.sheet) (Nw : Network T.sheet)
    (crv : Fin Nw.graph.ribbons → ℝ → ℝ × ℝ) (hg : ∀ r, ContDiff ℝ ∞ (crv r))
    (hm : ∀ r, MapsTo (crv r) (Icc 0 1) unitDisc) (hs : ∀ r s, Nw.strand r s = (T.pt (crv r s), 0))
    (hf : ∀ r s, Nw.framing r s = (0, 1)) :
    Nw.strandFigure D.height = T.sliceLift (⋃ r, tagged (crv r) (Nw.colouring.ribbon r)) := by
  have hvel : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (crv r s).1 ^ 2 + (crv r s).2 ^ 2 < 1 →
      curveVelocity (Nw.strand r) s =
        ((T.ptDeriv (crv r s) (deriv (crv r) s), 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
    intro r s hs' hlt
    rw [show Nw.strand r = fun t => (T.pt (crv r t), (0 : ℝ)) from funext (hs r),
      curveVelocity_slice hs'
        ((T.contMDiffOn_curve (hg r) (hm r) s hs').mdifferentiableWithinAt (by simp))]
    refine Prod.ext (T.eq_of_rate_eq (x := T.pt (crv r s)) ?_) rfl
    exact (T.rate_curve (hg r) (hm r) hs').trans (T.rate_mfderiv_pt hlt _).symm
  have hext : ∀ {x y : T.sheet.carrier × ℝ} (v w : EuclideanSpace ℝ (Fin 2) × ℝ) (Y : C), x = y →
      (⟨x, v, w, Y⟩ : Σ x : T.sheet.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) = ⟨y, v, w, Y⟩ := fun _ _ _ h => by
    subst h
    rfl
  ext z
  constructor
  · rintro ⟨r, s, hs', hlt, a, ha, b, hb, c, rfl⟩
    have hin : (crv r s).1 ^ 2 + (crv r s).2 ^ 2 < 1 := by
      rw [hs r s] at hlt
      exact (T.height_pos_iff D (hm r hs')).1 hlt
    refine ⟨crv r s, a • deriv (crv r) s, Nw.colouring.ribbon r,
      mem_iUnion.2 ⟨r, s, hs', a, ha, rfl⟩, hin, b, hb, c / a, ?_⟩
    rw [hvel r s hs' hin, hf r s, smul_smul, div_mul_cancel₀ _ ha.ne', map_smul, map_smul]
    refine (hext _ _ _ (hs r s)).trans ?_
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, smul_eq_mul, _root_.mul_one,
      mul_zero, add_zero]
  · rintro ⟨p, w, Y, hP, hin, b, hb, c, rfl⟩
    obtain ⟨r, s, hs', a, ha, hz⟩ := mem_iUnion.1 hP
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hz
    refine ⟨r, s, hs', ?_, a, ha, b, hb, c * a, ?_⟩
    · rw [hs r s]
      exact (T.height_pos_iff D (hm r hs')).2 hin
    rw [hvel r s hs' hin, hf r s, smul_smul, map_smul, map_smul]
    refine Eq.trans ?_ (hext _ _ _ (hs r s)).symm
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, smul_eq_mul, _root_.mul_one,
      mul_zero, add_zero]

end DefectTQFT.FRS.TwoPointDisc

end
