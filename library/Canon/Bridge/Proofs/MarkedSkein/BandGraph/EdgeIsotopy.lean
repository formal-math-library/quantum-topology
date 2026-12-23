/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.ArcTrace.QuadLift
import Canon.MarkedSurface.CurveDiagram
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLink
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningRelations

/-!
# Arcs isotopic to an edge

A crossingless arc whose image in a model is ambient isotopic to the image of an edge of a
triangulation gives a link on this edge, whether the edge is inner or on the boundary.

## Main results

* `Canon.IdealTriangulation.isEdgeLink_flatLink_of_ambientIsotopic`
-/

noncomputable section

open Set

namespace Canon.IdealTriangulation

open Canon.MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Finset S} {X : MarkedSurface} {h : X.carrier ≃ₜ S}

/-- A crossingless arc that an isotopy of the model carries to an edge is a link on this edge. -/
theorem isEdgeLink_flatLink_of_ambientIsotopic (hM : h '' (X.marked : Set X.carrier) = ↑M)
    {U : IdealTriangulation X} {k : Fin U.numEdges} {D : CurveDiagram X} (hn : D.numCurves = 1)
    (harc : ∀ j, D.isArc j = true) (hD : D.IsCrossingless)
    (hiso : _root_.MarkedSurface.AmbientIsotopic (↑M) (h '' D.image) (h '' (U.edge k).image)) :
    U.IsEdgeLink k hD.flatLink := by
  obtain ⟨F, hFc, hF0, hfix, hF1⟩ := hiso
  let i₀ : Fin D.numCurves := ⟨0, hn ▸ Nat.one_pos⟩
  have huniq : ∀ i : Fin D.numCurves, i = i₀ := fun i => Fin.ext (by
    show (i : ℕ) = 0
    omega)
  set c := D.curve i₀ with hcdef
  have hdom : ∀ i, paramDomain (D.isArc i) = Icc 0 1 := fun i => by rw [harc i]; rfl
  have hinn : ∀ i, innerDomain (D.isArc i) = Ioo 0 1 := fun i => by rw [harc i]; rfl
  have himg : D.image = c '' Icc 0 1 := by
    rw [CurveDiagram.image]
    refine Subset.antisymm (iUnion_subset fun i => ?_) fun x hx => mem_iUnion.2 ⟨i₀, ?_⟩
    · rw [huniq i, CurveDiagram.component, hdom]
    · rwa [CurveDiagram.component, hdom]
  have hc : ContinuousOn c (Icc 0 1) := hdom i₀ ▸ (D.isTransverse.2.1 i₀).continuousOn
  have hend : ∀ b : Bool, c (endParam b) ∈ X.marked := fun b =>
    (D.isTransverse.2.2.2.1 i₀ (harc i₀) b).1
  have hnm : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∉ X.marked := fun t ht =>
    (D.isTransverse.2.2.2.2.1 i₀ t (by rwa [hinn])).2
  have hci : InjOn c (Ioo 0 1) := fun t ht t' ht' q => by
    obtain ⟨-, m, hm⟩ := hD i₀ i₀ t (by rwa [hinn]) t' (by rwa [hinn]) q
    have a₁ : (-1 : ℝ) < m := by linarith [ht.2, ht'.1]
    have a₂ : (m : ℝ) < 1 := by linarith [ht.1, ht'.2]
    have b₁ : (-1 : ℤ) < m := by exact_mod_cast a₁
    have b₂ : m < 1 := by exact_mod_cast a₂
    rw [hm, show m = 0 by omega, Int.cast_zero, add_zero]
  let H : ℝ × ℝ → X.carrier := fun q =>
    h.symm (F (projIcc 0 1 zero_le_one q.1) (h (c q.2)))
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := h.symm.continuous.comp_continuousOn
    (hFc.comp_continuousOn (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).continuousOn.prodMk
      (h.continuous.comp_continuousOn (hc.comp continuousOn_snd fun q hq => hq.2))))
  have hH0 : ∀ t, H (0, t) = c t := fun t => by
    simp only [H, projIcc_left]
    rw [show F ⟨0, left_mem_Icc.2 zero_le_one⟩ = Homeomorph.refl S from hF0]
    simp
  have hHend : ∀ r b, H (r, endParam b) = c (endParam b) := fun r b => by
    simp only [H]
    rw [hfix _ _ ((apply_mem_iff_of_image_marked hM _).2 (hend b)), h.symm_apply_apply]
  have hHm : ∀ r, ∀ t ∈ Ioo (0 : ℝ) 1, H (r, t) ∉ X.marked := fun r t ht hm => by
    refine hnm t ht ((apply_mem_iff_of_image_marked hM _).1 ?_)
    have hm' := (apply_mem_iff_of_image_marked hM _).2 hm
    simp only [H, h.apply_symm_apply] at hm'
    exact (F _).injective (hfix _ _ hm') ▸ hm'
  set ψ₁ : ℝ → X.carrier := fun t => H (1, t)
  have hhom : IsArcHomotopic c ψ₁ := ⟨H, hHc, fun t _ => hH0 t, fun t _ => rfl,
    fun r _ => ⟨hHend r false, hHend r true⟩, fun r _ t ht => hHm r t ht⟩
  have hψc : ContinuousOn ψ₁ (Icc 0 1) :=
    hHc.comp (by fun_prop) fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩
  have hψi : InjOn ψ₁ (Ioo 0 1) := fun t ht t' ht' q =>
    hci ht ht' (h.injective ((F _).injective (h.symm.injective q)))
  have hψimg : ψ₁ '' Icc (0 : ℝ) 1 = (U.edge k).image := by
    apply h.injective.image_injective
    rw [← hF1, himg, image_image, image_image, image_image]
    refine image_congr fun t _ => ?_
    simp only [ψ₁, H, projIcc_right, h.apply_symm_apply]
    rfl
  have hopen : ∀ (σ : ℝ → X.carrier), (∀ t ∈ Ioo (0 : ℝ) 1, σ t ∉ X.marked) →
      σ 0 ∈ X.marked → σ 1 ∈ X.marked →
      σ '' Ioo (0 : ℝ) 1 = σ '' Icc (0 : ℝ) 1 \ (X.marked : Set X.carrier) := fun σ h₁ h₂ h₃ => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨mem_image_of_mem _ (Ioo_subset_Icc_self ht), h₁ t ht⟩
    · rintro _ ⟨⟨t, ht, rfl⟩, hm⟩
      exact ⟨t, ⟨ht.1.lt_of_ne fun q => hm (q ▸ h₂), ht.2.lt_of_ne fun q => hm (q ▸ h₃)⟩, rfl⟩
  have hψinner : ψ₁ '' Ioo (0 : ℝ) 1 = (U.edge k).inner := by
    rw [hopen ψ₁ (fun t ht => hHm 1 t ht)
        (show H (1, endParam false) ∈ X.marked by rw [hHend]; exact hend false)
        (show H (1, endParam true) ∈ X.marked by rw [hHend]; exact hend true),
      hψimg, IdealArc.inner, IdealArc.image,
      hopen _ (U.edge k).notMem_marked (U.edge k).zero_mem (U.edge k).one_mem]
  obtain ⟨r, hr⟩ := (U.edge k).exists_isArcHomotopic hψc hψi hψinner
  exact U.isEdgeLink_of_isArcHomotopic hn hD (fun i => ⟨harc i, fun _ => rfl⟩) fun i => ⟨r, by
      rw [show hD.flatLink.curve i = c from congrArg D.curve (huniq i)]
      exact hhom.trans hr⟩

end Canon.IdealTriangulation
