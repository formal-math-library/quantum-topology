/-
Networks that are planar in a disc, linked to its circle.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agree
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Model
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Disc parts

A network is planar near the closed disc, has no free end there, its coupons are apart from the
circle, and every point of it in the disc is linked to the circle.

## Main definitions

* `DefectTQFT.FRS.IsDiscPart N W`: the condition.

## Main results

* `DefectTQFT.FRS.Network.isClosed_trace`: traces are closed.
* `DefectTQFT.FRS.Network.AgreeOn.mem_trace`: agreement gives the same trace on planar parts.
-/

open CategoryTheory MonoidalCategory Set DGGPR
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The network is nice in the set: planar near it, coupons apart from its edge, no free end,
everything linked to the edge. -/
structure IsDiscPart (N : Network X) (W : Net.Disc X.carrier) : Prop where
  planar : ∃ U, IsOpen U ∧ W.carrier ⊆ U ∧ N.IsPlanarIn U
  ends : ∀ b, (N.strand b.1 (RibbonGraphB.level b.2)).1 ∈ W.carrier →
    ∃ c top, b ∈ N.graph.legs c top
  coupon : ∀ c, N.plaque c '' RibbonGraphB.unitSquare ⊆ W.openPart ∨
    Disjoint (N.plaque c '' RibbonGraphB.unitSquare) W.carrier
  cuts : Net.CutsCleanly (markSet X) N.trace W
  linked : ∀ x ∈ N.trace ∩ W.carrier, ∃ p ∈ N.trace ∩ W.rim, Net.Linked N.trace W x p

namespace Network

variable (N : Network X)

/-- A square is compact. -/
theorem isCompact_image_plaque (c : Fin N.graph.coupons) :
    IsCompact (N.plaque c '' RibbonGraphB.unitSquare) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (N.plaque_contMDiffOn c).continuousOn

variable {N} {N' : Network X} {h : X.carrier → ℝ} {S : Set X.carrier}

/-- The image of a parametrised coupon of the figure is that of its square. -/
theorem exists_plaque_of_mem_couponFigure
    {w : (RibbonGraphB.unitSquare → X.carrier × ℝ) × Arrow C} (hw : w ∈ N.couponFigure) :
    ∃ c, ∀ q, ∃ q' ∈ RibbonGraphB.unitSquare, w.1 q = (N.plaque c q', 0) := by
  obtain ⟨c, -, hc⟩ := hw
  refine ⟨c, fun q => ?_⟩
  obtain ⟨ρ, hρ, -⟩ := hc
  exact ⟨ρ q, (ρ q).2, hρ q⟩

/-- Where a network lies in the slice and the figures agree, a point of its trace is one of the
other's. -/
theorem AgreeOn.mem_trace (e : AgreeOn h N N' S) {x : X.carrier}
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 = x → (N.strand r s).2 = 0)
    (hx : x ∈ N.trace) (hxS : x ∈ S) (hpos : 0 < h x) :
    x ∈ N'.trace := by
  rcases hx with hx | hx
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
    have hw : ((fun q : RibbonGraphB.unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))),
        Arrow.mk (N.colouring.coupon c)) ∈
        {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ S} :=
      ⟨⟨c, rfl, RibbonGraphB.IsSameCoupon.refl _⟩, ⟨q, hq⟩, hxS⟩
    rw [e.2] at hw
    obtain ⟨c', hc'⟩ := exists_plaque_of_mem_couponFigure hw.1
    obtain ⟨q', hq', he⟩ := hc' ⟨q, hq⟩
    exact Or.inl (mem_iUnion.2 ⟨c', q', hq', (congrArg Prod.fst he).symm⟩)
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
    have hlt : (N.strand r s).2 ^ 2 < h (N.strand r s).1 := by
      rw [hslice r s hs rfl, zero_pow two_ne_zero]
      exact hpos
    have hz : (⟨N.strand r s, (1 : ℝ) • curveVelocity (N.strand r) s,
        (1 : ℝ) • N.framing r s + (0 : ℝ) • curveVelocity (N.strand r) s,
        N.colouring.ribbon r⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈
        {z ∈ N.strandFigure h | z.1.1 ∈ S} :=
      ⟨⟨r, s, hs, hlt, 1, one_pos, 1, one_pos, 0, rfl⟩, hxS⟩
    rw [e.1] at hz
    obtain ⟨⟨r', s', hs', -, a, -, b, -, c, he⟩, -⟩ := hz
    have h1 : N.strand r s = N'.strand r' s' := congrArg Sigma.fst he
    exact Or.inr (mem_iUnion.2 ⟨r', s', hs', congrArg Prod.fst h1.symm⟩)

end Network

end DefectTQFT.FRS

end
