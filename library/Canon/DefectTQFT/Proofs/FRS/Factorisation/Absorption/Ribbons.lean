/-
Straight ribbons of a filling and of a gluing cobordism in their gluing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Absorption.Map
import Canon.DGGPR.Proofs.LawsHold.GraphCollar
import Canon.DGGPR.Proofs.LawsHold.SupportClosed

/-!
# Ribbons in the gluing of a gluing cobordism

In the gluing of a filling with a gluing cobordism the straight ribbons of the filling near its
outgoing end and those of the gluing cobordism are straight along the extended cylinder, and the
absorbing map carries the former onto all of them.

## Main results

* `DGGPR.CobordismGraph.support_subset_of_isClosed`: the points of a graph are read off its
  figure.
* `DefectTQFT.FRS.IsGluingParam.map_left_coreFigure`, `map_right_coreFigure`,
  `map_absorbMap_coreFigure`: the images of straight ribbons.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Topology Function
open Manifold
open scoped Manifold ContDiff

noncomputable section

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace DGGPR.CobordismGraph

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- The coupons of a graph are continuous squares. -/
theorem continuous_of_mem_figure_snd (G : CobordismGraph (S := S) (S' := S') W)
    {w : (unitSquare → W.carrier) × Arrow C} (hw : w ∈ G.figure.2) : Continuous w.1 := by
  obtain ⟨h, w₀, ⟨c, rfl⟩, -, ρ, hρ, -⟩ := (G.mem_figure_snd_iff w).1 hw
  rw [show w.1 = _ from funext hρ]
  exact ((G.contMDiffOn_chart h).continuousOn.comp_continuous
    ((G.diagram.plaque_contDiff c).continuous.comp continuous_subtype_val) fun a =>
      G.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, a.1, a.2, rfl⟩),
        G.diagram.plaque_mem_openCube c a.1 a.2⟩).comp ρ.continuous

/-- A closed set with the coloured points and the coupons of a graph contains all its points. -/
theorem support_subset_of_isClosed (G : CobordismGraph (S := S) (S' := S') W) {K : Set W.carrier}
    (hK : IsClosed K) (h₁ : ∀ z ∈ G.figure.1, z.1 ∈ K)
    (h₂ : ∀ w ∈ G.figure.2, range w.1 ⊆ K) : G.support ⊆ K := by
  have hend : ∀ {F : ClosedOrientedManifold 2}
      {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} {top : Bool}
      {P : Set (MarkedPoint C F)} {ε : ℝ}, Continuous c → 0 < ε → G.IsStraightBelow c top P ε →
      ∀ p ∈ P, c (halfLineMk 0, p.pt) ∈ K := by
    intro F c top P ε hc hε hs p hp
    refine hK.mem_of_tendsto (b := 𝓝[>] (0 : ℝ)) (((hc.comp (continuous_halfLineMk.prodMk
      continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu
    obtain ⟨z, hz⟩ : ∃ z, z ∈ coreFigure (collarLine c top) p (-outward top * u) :=
      ⟨_, 1, one_pos, 1, one_pos, 0, rfl⟩
    have hm : z ∈ ribbonsOver (collarLine c top) P {v | -outward top * v ∈ Ioo 0 ε} :=
      mem_ribbonsOver_iff.2 ⟨p, hp, _, by rwa [mem_ofPred_eq, outward_mul_self], hz⟩
    have := h₁ z ((hs.2.1.ge hm).1)
    rwa [fst_of_mem_coreFigure hz, collarLine, outward_mul_self] at this
  rintro x ((hx | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · rw [G.iUnion_chart_image_support_eq] at hx
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact h₁ z hz
    · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.1 hx
      exact h₂ w hw hx
  · obtain ⟨ε, hε, hs⟩ := G.exists_isStraightBelow_inCollar
    exact hend W.isLocalDiffeomorph_inCollar.contMDiff.continuous hε hs p hp
  · obtain ⟨ε, hε, hs⟩ := G.exists_isStraightBelow_outCollar
    exact hend W.isLocalDiffeomorph_outCollar.contMDiff.continuous hε hs p hp

end DGGPR.CobordismGraph

namespace DefectTQFT.FRS

variable {R S T : DecoratedSurface C} {P : ArcPairs S}
  {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T} {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {δ : ℝ} {M : DecoratedCobordism R S} {X : BordismB R.surface T.surface}
  {j₁ : M.toBordismB.carrier → X.carrier} {j₂ : N.toBordismB.carrier → X.carrier}

namespace IsGluingParam

variable (h : IsGluingParam P glue N q δ)
  (hg : BordismB.IsGluing M.toBordismB N.toBordismB X j₁ j₂) {p : MarkedPoint C S.surface}
  (hp : ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < r →
    q (t, y) = N.toBordismB.inCollar (halfLineMk (t : ℝ), y))
include h hg hp

theorem mdifferentiableAt_extendedCylinder {v : ℝ} (hv : v < 1) :
    MDifferentiableAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (extendedCylinder M q j₁ j₂) (v, p.pt) :=
  (h.isLocalDiffeomorphAt_extendedCylinder hg hv fun _ => hp).mdifferentiableAt (by simp)

/-- The ribbons in the collar of the filling are straight along the extended cylinder. -/
theorem map_left_coreFigure {v : ℝ} (hv : v < 0) :
    (BordismFigure.map j₁
      (coreFigure (collarLine M.toBordismB.outCollar true) p v, ∅)).1 =
      coreFigure (extendedCylinder M q j₁ j₂) p v :=
  image_coreFigure (f := id) (hg.contMDiff_left.mdifferentiableAt (by simp))
    (mdifferentiableAt_collarLine M.toBordismB.isLocalDiffeomorph_outCollar
      (by simpa [outward] using hv) p.pt)
    (h.mdifferentiableAt_extendedCylinder hg hp (hv.trans one_pos)) (hasDerivAt_id v) one_pos (by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show ((v, p.pt) : ℝ × S.surface.carrier).1 < 0 from hv)] with z hz
      rw [id_eq, extendedCylinder_of_nonpos (le_of_lt hz)]
      simp [collarLine, outward])

/-- The ribbons of the gluing cobordism are straight along the extended cylinder. -/
theorem map_right_coreFigure {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    (BordismFigure.map j₂ (coreFigure (cylinderLift q) p v, ∅)).1 =
      coreFigure (extendedCylinder M q j₁ j₂) p v :=
  image_coreFigure (f := id) (hg.contMDiff_right.mdifferentiableAt (by simp))
    (h.mdifferentiableAt_lift hv p.pt) (h.mdifferentiableAt_extendedCylinder hg hp hv.2)
    (hasDerivAt_id v) one_pos (by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show 0 < ((v, p.pt) : ℝ × S.surface.carrier).1 from hv.1)] with z hz
      rw [id_eq, h.extendedCylinder_of_nonneg hg (le_of_lt hz)]
      rfl)

/-- **The absorbing map carries the ribbons in the collar onto straight ribbons along the extended
cylinder.** -/
theorem map_absorbMap_coreFigure {d : ℝ} (hd : 0 < d) {v : ℝ} (hv : v < 0) :
    (BordismFigure.map (absorbMap M q j₁ j₂ d)
      (coreFigure (collarLine M.toBordismB.outCollar true) p v, ∅)).1 =
      coreFigure (extendedCylinder M q j₁ j₂) p (1 - absorbDepth d (-v)) := by
  obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_absorbDepth hd (-v)
  refine image_coreFigure (f := fun v => 1 - absorbDepth d (-v)) ?_
    (mdifferentiableAt_collarLine M.toBordismB.isLocalDiffeomorph_outCollar
      (by simpa [outward] using hv) p.pt)
    (h.mdifferentiableAt_extendedCylinder hg hp (by linarith [le_absorbDepth d (-v)]))
    (by simpa using (hcv.comp v (hasDerivAt_neg v)).const_sub 1) hc ?_
  · simpa [collarLine, outward] using (h.isLocalDiffeomorphAt_absorbMap_collar hd hg
      (neg_pos.2 hv) (y := p.pt) fun _ => hp).mdifferentiableAt (by simp)
  · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show ((v, p.pt) : ℝ × S.surface.carrier).1 < 0 from hv)] with z hz
    simpa [collarLine, outward] using
      absorbMap_collar (M := M) (q := q) (j₁ := j₁) (j₂ := j₂) (d := d)
        (neg_nonneg.2 (le_of_lt hz)) z.2

end IsGluingParam

end DefectTQFT.FRS

end
