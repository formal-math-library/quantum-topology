/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndProduct
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Equivalence
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.PasteFigure
import Canon.DGGPR.Proofs.Universal.SurfaceIso
import Canon.Lemmas.CGP.CylinderGraph

/-!
# Systems in a bordism with relabelled ends

A system is regular, matches its marked points and has the same dual graph when both ends of the
bordism are read through diffeomorphisms that carry marked points to marked points.

## Main results

* `CGP.collarFlow_comp_prodMap`: segments in a collar read through a diffeomorphism.
* `DefectTQFT.TetraSystem.IsRegular.relabel`, `DefectTQFT.TetraSystem.DualData.MarksMatch.relabel`.
* `DefectTQFT.TetraSystem.DualData.figure_relabel`.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open BordismB RibbonGraphB DGGPR Manifold

noncomputable section

universe v u

namespace CGP

/-- A segment in a collar read through a diffeomorphism is a segment in the collar. -/
theorem collarFlow_comp_prodMap {F F' : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    {c : EuclideanHalfSpace 1 × F'.carrier → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (f : F.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F'.carrier) (x : F.carrier) (w : TangentSpace (𝓡 2) x)
    (u : ℝ) :
    collarFlow (c ∘ Prod.map id f) x w u = collarFlow c (f x) (mfderiv (𝓡 2) (𝓡 2) f x w) u := by
  have hf : MDifferentiableAt (𝓡 2) (𝓡 2) f x := f.mdifferentiable (by simp) x
  have hid : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
      (halfLineMk u) := mdifferentiableAt_id
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) (c ∘ Prod.map id f) (halfLineMk u, x) (0, w) =
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c (halfLineMk u, f x)
      (0, mfderiv (𝓡 2) (𝓡 2) f x w)
  rw [mfderiv_comp _ ((hc _).mdifferentiableAt (by simp))
    (MDifferentiableAt.prodMap hid hf)]
  rw [mfderiv_prodMap hid hf, mfderiv_id]
  rfl

end CGP

namespace DefectTQFT.TetraSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R R' S S' : DecoratedSurface C}
  {V : BordismB R.surface R'.surface}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.surface.carrier}
  {f' : R'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
  {hf : S.surface.orientation.Preserves R.surface.orientation f}
  {hf' : R'.surface.orientation.Preserves S'.surface.orientation f'}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

omit [Category.{v} C] [MonoidalCategory C] in
/-- A regular system stays regular when the ends are read through diffeomorphisms. -/
theorem IsRegular.relabel (hT : T.IsRegular) :
    IsRegular (W := (V.relabelIn f hf).relabelOut f' hf') T where
  chart_regular := hT.chart_regular
  sew_regular := hT.sew_regular
  collar_regular a ha := by
    obtain ⟨δ, hδ, ⟨g, hg, he⟩ | ⟨g, hg, he⟩⟩ := hT.collar_regular a ha
    · refine ⟨δ, hδ, Or.inl ⟨f.symm ∘ g, IsLocalDiffeomorphAt.comp (K := 𝓡 2) (P := S.surface.carrier) hg (f.symm.isLocalDiffeomorph _), ?_⟩⟩
      intro a b s ha hb hs hs'
      refine (he a b s ha hb hs hs').trans ?_
      show V.inCollar _ = V.inCollar (halfLineMk s, f (f.symm (g (a, b))))
      rw [f.apply_symm_apply]
    · refine ⟨δ, hδ, Or.inr ⟨f' ∘ g, IsLocalDiffeomorphAt.comp (K := 𝓡 2) (P := S'.surface.carrier) hg (f'.isLocalDiffeomorph _), ?_⟩⟩
      intro a b s ha hb hs hs'
      refine (he a b s ha hb hs hs').trans ?_
      show V.outCollar _ = V.outCollar (halfLineMk s, f'.symm (f' (g (a, b))))
      rw [f'.symm_apply_apply]

/-- Marked points stay matched when the ends are read through diffeomorphisms carrying them to
marked points. -/
theorem DualData.MarksMatch.relabel {d : T.DualData C} (hd : d.MarksMatch)
    (hm : MarkedPoint.map f '' S.marks = R.marks)
    (hm' : MarkedPoint.map f' '' R'.marks = S'.marks) :
    DualData.MarksMatch (W := (V.relabelIn f hf).relabelOut f' hf') d where
  free a ha := by
    rcases hd.free a ha with ⟨p, hp, hc, hs, hl⟩ | ⟨p, hp, hc, hs, hl⟩
    · rw [← hm] at hp
      obtain ⟨p, hp, rfl⟩ := hp
      exact Or.inl ⟨p, hp, hc, hs,
        hl.trans (CGP.collarFlow_comp_prodMap V.isLocalDiffeomorph_inCollar f p.pt p.vec 0).symm⟩
    · refine Or.inr ⟨MarkedPoint.map f' p, hm' ▸ mem_image_of_mem _ hp, hc, hs, hl.trans ?_⟩
      show _ = CGP.collarFlow (V.outCollar ∘ Prod.map id f'.symm) (f' p.pt)
        (mfderiv (𝓡 2) (𝓡 2) f' p.pt p.vec) 0
      rw [CGP.collarFlow_comp_prodMap V.isLocalDiffeomorph_outCollar,
        CGP.mfderiv_symm_apply_mfderiv f' p.pt p.vec]
      congr 1
      exact (f'.symm_apply_apply p.pt).symm
  bottom p hp := by
    obtain ⟨a, ha, e⟩ := hd.bottom (MarkedPoint.map f p) (hm ▸ mem_image_of_mem _ hp)
    exact ⟨a, ha, e⟩
  top p hp := by
    rw [← hm'] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨a, ha, e⟩ := hd.top p hp
    refine ⟨a, ha, e.trans (congrArg V.outEnd (f'.symm_apply_apply p.pt).symm)⟩

variable [RightRigidCategory C]

/-- The dual graph does not see the ends. -/
theorem DualData.figure_relabel {d : T.DualData C} (hT : T.IsRegular) (hd : d.MarksMatch)
    (hm : MarkedPoint.map f '' S.marks = R.marks)
    (hm' : MarkedPoint.map f' '' R'.marks = S'.marks) :
    (DualData.ribbons (W := (V.relabelIn f hf).relabelOut f' hf') d hT.relabel
      (hd.relabel hm hm')).figure = (d.ribbons hT hd).figure :=
  Prod.ext
    (Set.ext fun z => (DualData.figure_ribbons_fst (W := (V.relabelIn f hf).relabelOut f' hf') d
      hT.relabel (hd.relabel hm hm') z).trans (d.figure_ribbons_fst hT hd z).symm)
    (Set.ext fun z => (DualData.figure_ribbons_snd (W := (V.relabelIn f hf).relabelOut f' hf') d
      hT.relabel (hd.relabel hm hm') z).trans (d.figure_ribbons_snd hT hd z).symm)

end DefectTQFT.TetraSystem

end
