/-
The figures of drawn layouts.
-/
import Canon.DefectTQFT.Proofs.FRS.Existence.Redrawing
import Canon.DefectTQFT.Proofs.FRS.Transport.Cobordism

/-!
# The figures of drawn layouts

The figure of a ribbon is the set of its points inside the region, each with all positive
multiples of the velocity and all framings of the same side.  The figures of the network of a
layout with drawn pieces are those of the ribbons of the pieces and of the pushed segments, and
its coupons are the squares of the pieces.  An identification of parts of two sheets carries the
figure of a ribbon over the part to that of its image.

## Main definitions

* `DefectTQFT.FRS.ribbonPoints h f ν col`: the figure of one ribbon.

## Main results

* `DefectTQFT.FRS.SheetPatch.image_movePoint_ribbonPoints`: it is carried by patches.
* `DefectTQFT.FRS.Layout.strandFigure_drawnNetwork`,
  `DefectTQFT.FRS.Layout.couponFigure_drawnNetwork`: the figures of a drawn layout.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}

/-- The figure of the ribbon along `f` framed by `ν`, of colour `col`, inside `t² < h`. -/
def ribbonPoints (h : X.carrier → ℝ) (f : ℝ → X.carrier × ℝ)
    (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (col : C) :
    Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  {z | ∃ s ∈ Icc (0 : ℝ) 1, (f s).2 ^ 2 < h (f s).1 ∧
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = ⟨f s, a • curveVelocity f s, b • ν s + c • curveVelocity f s, col⟩}

omit [RightRigidCategory C] in
/-- The figure of a ribbon depends only on its values at the times of `[0, 1]`. -/
theorem ribbonPoints_congr {h : X.carrier → ℝ} {f f' : ℝ → X.carrier × ℝ}
    (he : EqOn f f' (Icc 0 1)) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (col : C) :
    ribbonPoints h f ν col = ribbonPoints h f' ν col := by
  have key : ∀ {f f' : ℝ → X.carrier × ℝ}, EqOn f f' (Icc 0 1) →
      ribbonPoints h f ν col ⊆ ribbonPoints h f' ν col := by
    rintro f f' he _ ⟨s, hs, hin, a, ha, b, hb, c, rfl⟩
    have hv : curveVelocity f s = curveVelocity f' s := by
      unfold curveVelocity
      rw [mfderivWithin_congr (fun u hu => he hu) (he hs)]
      rfl
    refine ⟨s, hs, he hs ▸ hin, a, ha, b, hb, c, ?_⟩
    exact Network.figurePoint_ext (he hs) (congrArg (a • ·) hv)
      (congrArg (fun v => b • ν s + c • v) hv)
  exact (key he).antisymm (key he.symm)

omit [RightRigidCategory C] in
/-- **The figure of a ribbon over a part goes to that of its image.** -/
theorem SheetPatch.image_movePoint_ribbonPoints (P : SheetPatch X Y) {h : X.carrier → ℝ}
    {h' : Y.carrier → ℝ} (hh : ∀ x ∈ P.toPart.source, h' (P.toPart x) = h x)
    {f : ℝ → X.carrier × ℝ} (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ P.toPart.source)
    (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (col : C) :
    movePoint (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) '' ribbonPoints h f ν col =
      ribbonPoints h' (fun u => (P.toPart (f u).1, (f u).2))
        (fun u => (P.deriv (f u).1 (ν u).1, (ν u).2)) col := by
  have hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b c : ℝ,
      movePoint (fun y : X.carrier × ℝ => (P.toPart y.1, y.2))
        ⟨f s, a • curveVelocity f s, b • ν s + c • curveVelocity f s, col⟩ =
      ⟨(P.toPart (f s).1, (f s).2),
        a • curveVelocity (fun u => (P.toPart (f u).1, (f u).2)) s,
        b • (P.deriv (f s).1 (ν s).1, (ν s).2) +
          c • curveVelocity (fun u => (P.toPart (f u).1, (f u).2)) s, col⟩ := fun s hs a b c => by
    obtain ⟨h1, h2⟩ := map_combination ((P.deriv (f s).1).prodMap (ContinuousLinearMap.id ℝ ℝ))
      a b c (curveVelocity f s) (ν s)
    rw [P.curveVelocity_comp hf hs (hm s hs)]
    refine Network.figurePoint_ext rfl ?_ ?_ <;>
      rw [(P.hasMFDerivAt_prod (hm s hs)).mfderiv]
    exacts [h1, h2]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨s, hs, hin, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨s, hs, ?_, a, ha, b, hb, c, hmove s hs a b c⟩
    show (f s).2 ^ 2 < h' (P.toPart (f s).1)
    rwa [hh _ (hm s hs)]
  · rintro ⟨s, hs, hin, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨s, hs, ?_, a, ha, b, hb, c, rfl⟩, hmove s hs a b c⟩
    rw [← hh _ (hm s hs)]
    exact hin

namespace Layout

variable {c : BoundaryCollar X.carrier} (L : Layout c) {D : Double X}
  {Φ : X.Bulk → ℝ × ℝ → X.carrier} {O : X.Bulk → Set (ℝ × ℝ)}
  {f : ∀ i, (L.piece i).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
  (h : ∀ i, (L.piece i).part.IsDrawn D Φ O (f i) (ν i))

/-- The ribbons of a drawn layout keep their colours. -/
theorem drawnNetwork_colour (x : L.gluing.Ribbon) :
    (L.drawnNetwork hΦd h).colouring.ribbon (L.ribbon x) = L.gluing.colour x :=
  L.gluing.network_colour x

/-- **The figure of a drawn layout**: the ribbons of its pieces and its pushed segments. -/
theorem strandFigure_drawnNetwork (h' : X.carrier → ℝ) :
    (L.drawnNetwork hΦd h).strandFigure h' =
      (⋃ i, ⋃ ρ, ribbonPoints h' (f i ρ) (ν i ρ) ((L.piece i).part.colour ρ)) ∪
        ⋃ σ, ribbonPoints h' (fun s => (c.push (L.curve σ s), (0 : ℝ))) (fun _ => (0, 1))
          (L.gluing.segColour σ) := by
  have key : ∀ (x : L.gluing.Ribbon) (z),
      (∃ s ∈ Icc (0 : ℝ) 1, ((L.drawnNetwork hΦd h).strand (L.ribbon x) s).2 ^ 2 <
          h' ((L.drawnNetwork hΦd h).strand (L.ribbon x) s).1 ∧
        ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ d : ℝ, z =
          ⟨(L.drawnNetwork hΦd h).strand (L.ribbon x) s,
            a • curveVelocity ((L.drawnNetwork hΦd h).strand (L.ribbon x)) s,
            b • (L.drawnNetwork hΦd h).framing (L.ribbon x) s +
              d • curveVelocity ((L.drawnNetwork hΦd h).strand (L.ribbon x)) s,
            (L.drawnNetwork hΦd h).colouring.ribbon (L.ribbon x)⟩) ↔
      Sum.elim (fun y => z ∈ ribbonPoints h' (f y.1 y.2) (ν y.1 y.2)
          ((L.piece y.1).part.colour y.2))
        (fun σ => z ∈ ribbonPoints h' (fun s => (c.push (L.curve σ s), (0 : ℝ)))
          (fun _ => (0, 1)) (L.gluing.segColour σ)) x := by
    intro x z
    rw [L.drawnNetwork_colour hΦd h]
    rcases x with ⟨i, ρ⟩ | σ
    · rw [L.drawnNetwork_strand_inl hΦd h, L.drawnNetwork_framing_inl hΦd h]
      rfl
    · rw [L.drawnNetwork_strand_inr hΦd h, L.drawnNetwork_framing_inr hΦd h]
      rfl
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    obtain ⟨x, rfl⟩ := L.gluing.ribbonEquiv.surjective r
    have := (key x z).1 hr
    rcases x with ⟨i, ρ⟩ | σ
    exacts [Or.inl (mem_iUnion₂.2 ⟨i, ρ, this⟩), Or.inr (mem_iUnion.2 ⟨σ, this⟩)]
  · rintro (hz | hz)
    · obtain ⟨i, ρ, hz⟩ := mem_iUnion₂.1 hz
      exact ⟨_, (key (.inl ⟨i, ρ⟩) z).2 hz⟩
    · obtain ⟨σ, hz⟩ := mem_iUnion.1 hz
      exact ⟨_, (key (.inr σ) z).2 hz⟩

/-- **The coupons of a drawn layout**: the squares of its pieces. -/
theorem couponFigure_drawnNetwork :
    (L.drawnNetwork hΦd h).couponFigure = {w | ∃ i d, w.2 = (L.piece i).part.morph d ∧
      IsSameCoupon (fun q : unitSquare => ((L.piece i).part.plaque d q, (0 : ℝ))) w.1} := by
  have key : ∀ i d, Arrow.mk ((L.drawnNetwork hΦd h).colouring.coupon (L.coupon i d)) =
      (L.piece i).part.morph d ∧
      (L.drawnNetwork hΦd h).plaque (L.coupon i d) = (L.piece i).part.plaque d :=
    fun i d => ⟨L.gluing.network_coupon i d, L.plaque_coupon i d⟩
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨d', hw, hs⟩
    obtain ⟨i, d, rfl⟩ := L.exists_coupon d'
    exact ⟨i, d, hw.trans (key i d).1, (key i d).2 ▸ hs⟩
  · rintro ⟨i, d, hw, hs⟩
    exact ⟨L.coupon i d, hw.trans (key i d).1.symm, (key i d).2.symm ▸ hs⟩

end Layout

end DefectTQFT.FRS

end
