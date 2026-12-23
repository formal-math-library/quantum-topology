import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Minimal.Level
import Canon.Other.Proofs.Lemmas.Manifold.BorromeanTubes

/-!
# Squeezed tubes

Both tubes of a gluing may be squeezed by one radial map, which keeps the angles and so the
gluing. A collared sphere that meets a thin tube in meridian discs over two or more points is then a
sphere level of the squeezed tube, and it is minimal if no sphere of its kind has fewer points.

## Main definitions

* `Canon.SpherePair.Gluing.squeeze`
* `Canon.SpherePair.SphereLevel.ofThin`

## Main results

* `Canon.SpherePair.SphereLevel.isMinimal_ofThin`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SpherePair

open BorromeanTubes (squeeze norm_squeeze_lt injective_squeeze
  isLocalDiffeomorph_squeeze)

/-- Squeezing the plane keeps the angles. -/
theorem arg_squeeze {δ : ℝ} (hδ : 0 < δ) (w : ℂ) : (squeeze δ w).arg = w.arg := by
  rw [squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul, Complex.real_smul,
    Complex.arg_real_mul]
  positivity

/-- The squeezed solid torus as an open piece of the whole one. -/
theorem isLocalDiffeomorph_prod_squeeze {δ : ℝ} (hδ : 0 < δ) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun q : Circle × ℂ => (q.1, squeeze δ q.2) := fun q =>
  ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph q.1).prodMap
    (isLocalDiffeomorph_squeeze hδ.ne' q.2)

/-- Squeezing the solid torus is injective. -/
theorem injective_prod_squeeze {δ : ℝ} (hδ : 0 < δ) :
    Injective fun q : Circle × ℂ => (q.1, squeeze δ q.2) := fun _ _ e =>
  Prod.ext (congrArg Prod.fst e :) (injective_squeeze hδ.ne' (congrArg Prod.snd e :))

namespace Gluing

variable (S : Gluing) {δ : ℝ} (hδ : 0 < δ)

/-- A tube squeezed has the core of the tube. -/
theorem coreCircle_comp_squeeze {M : Type*} (f : Circle × ℂ → M) (δ : ℝ) :
    coreCircle (f ∘ fun q : Circle × ℂ => (q.1, BorromeanTubes.squeeze δ q.2)) = coreCircle f := by
  simp only [coreCircle, comp_apply, BorromeanTubes.squeeze_zero]

/-- The gluing with both tubes squeezed by one radial map. -/
def squeeze : Gluing where
  source := S.source
  target := S.target
  framing := S.framing
  framing_ne_zero := S.framing_ne_zero
  tube := S.tube ∘ fun q : Circle × ℂ => (q.1, BorromeanTubes.squeeze δ q.2)
  dualTube := S.dualTube ∘ fun q : Circle × ℂ => (q.1, BorromeanTubes.squeeze δ q.2)
  tube_isOpenEmbedding := S.tube_isOpenEmbedding.comp
    (.of_continuous_injective_isOpenMap (isLocalDiffeomorph_prod_squeeze hδ).contMDiff.continuous
      (injective_prod_squeeze hδ) (isLocalDiffeomorph_prod_squeeze hδ).isOpenMap)
  tube_isLocalDiffeomorph := fun q =>
    (isLocalDiffeomorph_prod_squeeze hδ q).comp _ _ (S.tube_isLocalDiffeomorph _)
  dualTube_isOpenEmbedding := S.dualTube_isOpenEmbedding.comp
    (.of_continuous_injective_isOpenMap (isLocalDiffeomorph_prod_squeeze hδ).contMDiff.continuous
      (injective_prod_squeeze hδ) (isLocalDiffeomorph_prod_squeeze hδ).isOpenMap)
  dualTube_isLocalDiffeomorph := fun q =>
    (isLocalDiffeomorph_prod_squeeze hδ q).comp _ _ (S.dualTube_isLocalDiffeomorph _)
  map := S.map
  isLocalDiffeomorphAt_map := fun p hp =>
    S.isLocalDiffeomorphAt_map p (by rwa [coreCircle_comp_squeeze] at hp)
  injOn_map := by rw [coreCircle_comp_squeeze]; exact S.injOn_map
  image_map := by rw [coreCircle_comp_squeeze, coreCircle_comp_squeeze]; exact S.image_map
  map_tube := fun z w hw => by
    have hw' : BorromeanTubes.squeeze δ w ≠ 0 := fun h =>
      hw (injective_squeeze hδ.ne' (h.trans (BorromeanTubes.squeeze_zero δ).symm))
    show S.map (S.tube (z, BorromeanTubes.squeeze δ w)) = _
    rw [S.map_tube z _ hw', arg_squeeze hδ]
    rfl

end Gluing

namespace SphereLevel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {f : Circle × ℂ → M} {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M}

/-- A collared sphere meeting a thin tube in the meridian discs over two or more points, as a
level of the tube squeezed into the thin one. -/
def ofThin (hc : IsOpenEmbedding c)
    (hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) {Z : Finset Circle} (hZ : 1 < Z.card)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ z w, ‖w‖ < δ → (f (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z)) :
    SphereLevel (f ∘ fun q : Circle × ℂ => (q.1, squeeze δ q.2)) where
  collar := c
  collar_isOpenEmbedding := hc
  collar_isLocalDiffeomorph := hd
  points := Z
  one_lt_card_points := hZ
  tube_mem_middle_iff := fun z w _ => h z _ (norm_squeeze_lt hδ w)

/-- A level of a squeezed tube meets all of the squeezed tube in discs. -/
theorem side_ofThin_eq_zero_iff (hc : IsOpenEmbedding c)
    (hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) {Z : Finset Circle} (hZ : 1 < Z.card)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ z w, ‖w‖ < δ → (f (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z)) (z : Circle) (w : ℂ) :
    (ofThin hc hd hZ hδ h).side (f (z, squeeze δ w)) = 0 ↔ z ∈ Z :=
  ((ofThin hc hd hZ hδ h).side_eq_zero_iff _).trans (h z _ (norm_squeeze_lt hδ w))

/-- A level of a squeezed tube that does not separate is minimal if no sphere of its kind meets
thin tubes of the original one over fewer points. -/
theorem isMinimal_ofThin (hc : IsOpenEmbedding c)
    (hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c) {Z : Finset Circle} (hZ : 1 < Z.card)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ z w, ‖w‖ < δ → (f (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z))
    (hn : IsPreconnected (range fun y => c (y, 0))ᶜ)
    (hmin : ∀ c' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c' →
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c' →
      IsPreconnected (range fun y => c' (y, 0))ᶜ → ∀ (Z' : Finset Circle) (ε : ℝ), 0 < ε →
        (∀ z w, ‖w‖ < ε → (f (z, w) ∈ range (fun y => c' (y, 0)) ↔ z ∈ Z')) →
        Z.card ≤ Z'.card) :
    (ofThin hc hd hZ hδ h).IsMinimal := by
  refine ⟨hn, fun c' hc' hd' hn' Z' ε hε h' => ?_⟩
  have hnhds : squeeze δ '' ball 0 ε ∈ 𝓝 (0 : ℂ) := by
    have := (isLocalDiffeomorph_squeeze hδ.ne').isOpenMap.image_mem_nhds
      (ball_mem_nhds (0 : ℂ) hε)
    rwa [BorromeanTubes.squeeze_zero] at this
  obtain ⟨ε', hε', hsub⟩ := Metric.mem_nhds_iff.1 hnhds
  refine hmin c' hc' hd' hn' Z' ε' hε' fun z v hv => ?_
  obtain ⟨w, hw, rfl⟩ := hsub (mem_ball_zero_iff.2 hv)
  exact h' z w (mem_ball_zero_iff.1 hw)

end SphereLevel

end Canon.SpherePair

end
