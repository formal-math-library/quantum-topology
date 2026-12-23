/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.CollarRetraction

/-!
# The projection of a collared triangulation

A triangulation enlarged by the prism over its boundary projects simplicially onto the
triangulation, by a map that is homotopic to the enlarged triangulation relative to the boundary.

## Main results

* `DefectTQFT.exists_collarProjection`: the projection.
-/

open scoped Manifold ContDiff
open Set Function Manifold AbstractSimplicialComplex TriangulationB

noncomputable section

namespace DefectTQFT

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

open Classical in
/-- **The projection of a collared triangulation.** -/
theorem exists_collarProjection {c : EuclideanHalfSpace 1 × Y → W} {j : PrismSpace m Y → W}
    {σ : W → W}
    {G : C(unitInterval × W, W)} (hG0 : ∀ w, G (0, w) = w) (hG1 : ∀ w, G (1, σ w) = w)
    (hGj : ∀ (t : Icc (0 : ℝ) 1) (y : Y),
      G (1, j (toPrismSpace m Y (t, y))) = c (halfLineMk 0, y))
    (hGb : ∀ s, ∀ w ∈ (𝓡∂ (m + 1)).boundary W, G (s, w) = w)
    {S : TriangulationB Y} {T U : TriangulationB W} {ι : Fin S.numVertices → Fin T.numVertices}
    {π : Equiv.Perm (Fin T.numVertices)}
    {g₀ : Fin (S.numVertices + S.numVertices) → Fin U.numVertices}
    {g₁ : Fin T.numVertices → Fin U.numVertices}
    (hA : IsAmalgam (T₀ := prismCylinder (m := m) S) (T₁ := T.reindex π) U j σ
      (Fin.natAdd S.numVertices) (fun u => π (ι u)) g₀ g₁)
    (hι : Injective ι) (hmem : ∀ s ∈ S.faces, s.image ι ∈ T.faces)
    (happly : ∀ (y : S.complex.stdRealization) (z : T.complex.stdRealization),
      (∀ v, (z : Fin T.numVertices → ℝ) (ι v) = (y : Fin S.numVertices → ℝ) v) →
        T.toHomeomorph z = c (halfLineMk 0, S.toHomeomorph y)) :
    ∃ (ρ : Fin U.numVertices → Fin T.numVertices)
      (r : C(U.complex.stdRealization, T.complex.stdRealization)),
      (∀ u, ρ (g₀ (Fin.castAdd S.numVertices u)) = ι u) ∧ (∀ b, ρ (g₁ b) = π.symm b) ∧
      (∀ s ∈ U.faces, s.image ρ ∈ T.faces ∧ ∀ y : U.complex.stdRealization,
        (y : Fin U.numVertices → ℝ) ∈ closedFace s →
          (r y : Fin T.numVertices → ℝ) ∈ closedFace (s.image ρ)) ∧
      ContinuousMap.HomotopicRel (U.toHomeomorph : C(U.complex.stdRealization, W))
        ((T.toHomeomorph : C(T.complex.stdRealization, W)).comp r)
        (U.toHomeomorph ⁻¹' (𝓡∂ (m + 1)).boundary W) := by
  have hcov : ∀ v, (¬∃ b, g₁ b = v) → ∃ a, g₀ a = v := fun v h => (hA.cover v).resolve_right h
  let ρ : Fin U.numVertices → Fin T.numVertices := fun v =>
    if h : ∃ b, g₁ b = v then π.symm h.choose else ι (prismProj _ (hcov v h).choose)
  have hρ₁ : ∀ b, ρ (g₁ b) = π.symm b := fun b => by
    have h : ∃ b', g₁ b' = g₁ b := ⟨b, rfl⟩
    simp only [ρ, dif_pos h, hA.strictMono₁.injective h.choose_spec]
  have hρ₀ : ∀ a, ρ (g₀ a) = ι (prismProj _ a) := fun a => by
    by_cases h : ∃ b, g₁ b = g₀ a
    · obtain ⟨b, hb⟩ := id h
      obtain ⟨u, rfl, rfl⟩ := hA.inter a b hb.symm
      rw [hA.comm, hρ₁, prismProj_natAdd]
      exact π.symm_apply_apply (ι u)
    · simp only [ρ, dif_neg h, hA.strictMono₀.injective (hcov _ h).choose_spec]
  let r : C(U.complex.stdRealization, T.complex.stdRealization) :=
    (T.toHomeomorph.symm : C(W, T.complex.stdRealization)).comp
      (G.comp ⟨fun y => ((1 : unitInterval), U.toHomeomorph y),
        continuous_const.prodMk U.toHomeomorph.continuous⟩)
  have hTr : ∀ y, T.toHomeomorph (r y) = G (1, U.toHomeomorph y) := fun y =>
    T.toHomeomorph.apply_symm_apply _
  refine ⟨ρ, r, fun u => (hρ₀ _).trans (congrArg ι (prismProj_castAdd _ u)), hρ₁, fun s hs => ?_,
    ⟨⟨⟨⟨fun p => G (p.1, U.toHomeomorph p.2), G.continuous.comp
      (continuous_fst.prodMk (U.toHomeomorph.continuous.comp continuous_snd))⟩,
      fun y => hG0 _, fun y => (hTr y).symm⟩, fun t y hy => hGb t _ hy⟩⟩⟩
  rcases hA.exists_mem s hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · have himg : (t.image g₀).image ρ = (t.image (prismProj _)).image ι := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun a _ => hρ₀ a
    refine ⟨himg ▸ hmem _ ht.1, fun y hy => himg ▸ ?_⟩
    obtain ⟨hp, he⟩ := comp_mem_closedFace_image hA.strictMono₀.injective hy
    let p : (prismCylinder (m := m) S).complex.stdRealization :=
      ⟨(y : Fin U.numVertices → ℝ) ∘ g₀, mem_iUnion₂.2 ⟨t, ht, hp⟩⟩
    let w := (S.prismMap p).1
    have hw : (w : Fin S.numVertices → ℝ) ∈ closedFace (t.image (prismProj _)) :=
      prismBase_mem_closedFace hp
    let z : T.complex.stdRealization := ⟨extend ι (w : Fin S.numVertices → ℝ) 0,
      mem_iUnion₂.2 ⟨_, hmem _ ht.1, extend_mem_closedFace hι hw⟩⟩
    have hz : r y = z := T.toHomeomorph.injective <| by
      rw [hTr, hA.apply₀ p y fun v => rfl,
        show (prismCylinder (m := m) S).toHomeomorph p =
          toPrismSpace m Y ((S.prismMap p).2, S.toHomeomorph w) from rfl, hGj,
        happly w z fun v => hι.extend_apply _ _ v]
    rw [hz]
    exact extend_mem_closedFace hι hw
  · have himg : (t.image g₁).image ρ = t.map π.symm.toEmbedding := by
      ext v
      constructor
      · intro hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hu
        exact Finset.mem_map.2 ⟨b, hb, (hρ₁ b).symm⟩
      · intro hv
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hv
        exact Finset.mem_image.2 ⟨g₁ b, Finset.mem_image.2 ⟨b, hb, rfl⟩, hρ₁ b⟩
    refine ⟨himg ▸ ht, fun y hy => himg ▸ ?_⟩
    obtain ⟨hp, -⟩ := comp_mem_closedFace_image hA.strictMono₁.injective hy
    let p : (T.reindex π).complex.stdRealization :=
      ⟨(y : Fin U.numVertices → ℝ) ∘ g₁, mem_iUnion₂.2 ⟨t, ht, hp⟩⟩
    let q := TriangulationB.reindexHomeomorph T.faces π p
    have hq : r y = q := T.toHomeomorph.injective <| by
      rw [hTr, hA.apply₁ p y fun v => rfl, hG1]
      rfl
    rw [hq]
    refine ⟨⟨fun v => hp.1.1 _, (Equiv.sum_comp π _).trans hp.1.2⟩, fun v hv => hp.2 _ fun h => ?_⟩
    exact hv (Finset.mem_map.2 ⟨π v, h, π.symm_apply_apply v⟩)

end DefectTQFT
