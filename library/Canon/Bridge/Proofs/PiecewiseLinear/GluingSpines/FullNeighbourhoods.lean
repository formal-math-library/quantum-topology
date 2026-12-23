/-
Derived neighbourhoods of full subcomplexes and their complements under bijections.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Uniqueness
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Setting

/-!
# Derived neighbourhoods under bijections

A piecewise affine bijection of two polyhedra which carries a full subcomplex of one triangulation
onto a full subcomplex of the other may be changed, off the subcomplex, to carry the derived
neighbourhood of the first to that of the second, and so the closed complement as well.

## Main results

* `HandleCalculus.exists_bijOn_derivedNhd_subdivision`: the neighbourhoods in a subdivision.
* `HandleCalculus.exists_bijOn_derivedNhd_image`: the bijection.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]

/-- A bijection fixing a full set matches its derived neighbourhoods, and the closed complements,
in a complex and in a subdivision. -/
theorem exists_bijOn_derivedNhd_subdivision {T T₁ : SimplicialComplex ℝ E} {c c₁ : Finset E → E}
    {X : Set E} (hT : T.faces.Finite) (hT₁ : T₁.faces.Finite) (hc : IsCentreMap T c)
    (hc₁ : IsCentreMap T₁ c₁) (hsub : IsSubdivision T₁ T) (hX : fullSet T X = X) :
    ∃ h : E → E, IsPiecewiseAffineBijOn h T.space T.space ∧ EqOn h id X ∧
      h '' derivedNhd T c X = derivedNhd T₁ c₁ X ∧
      h '' derivedNhd T c Xᶜ = derivedNhd T₁ c₁ Xᶜ := by
  obtain ⟨d, d₁, hd, hd₁, hdc, hdc₁, heq, heq'⟩ := exists_derivedNhd_subdivision hT₁ hc hc₁ hsub hX
  obtain ⟨h, hh, hN, -, hfix⟩ := exists_bijOn_centres hT hc hd
  obtain ⟨k, hk, hNk, -, hfixk⟩ := exists_bijOn_centres hT₁ hd₁ hc₁
  rw [hsub.space_eq] at hk
  have h₀ := eqOn_id_of_centres (T := T) ⟨rfl, fun s hs ↦ ⟨s, hs, subset_convexHull ℝ _⟩⟩ hX hfix
    fun r hr hrX ↦ (hdc r hr hrX).symm
  refine ⟨k ∘ h, hk.comp hh, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [Function.comp_apply, h₀ hx, id_eq, eqOn_id_of_centres hsub hX hfixk hdc₁ hx, id_eq]
  · rw [image_comp, hN, heq, hNk]
  · rw [image_comp, hN, heq', hNk]

/-- **Derived neighbourhoods are unique.**  A bijection matching two full subcomplexes gives one
that agrees with it on the first and matches their neighbourhoods and the closed complements. -/
theorem exists_bijOn_derivedNhd_image {T : SimplicialComplex ℝ E} {T' : SimplicialComplex ℝ F}
    {c : Finset E → E} {c' : Finset F → F} {X : Set E} {X' : Set F} {g : E → F}
    (hT : T.faces.Finite) (hT' : T'.faces.Finite) (hc : IsCentreMap T c) (hc' : IsCentreMap T' c')
    (hX : fullSet T X = X) (hX' : fullSet T' X' = X')
    (hg : IsPiecewiseAffineBijOn g T.space T'.space) (hgX : g '' X = X') :
    ∃ h : E → F, IsPiecewiseAffineBijOn h T.space T'.space ∧ EqOn h g X ∧
      h '' derivedNhd T c X = derivedNhd T' c' X' ∧
      h '' derivedNhd T c Xᶜ = derivedNhd T' c' X'ᶜ := by
  obtain ⟨L, L', hL, hL', hsub, hsub', hfaces, haff⟩ := exists_common_subdivisions hT hT' hg
  have hinj : InjOn g L.space := hsub.space_eq ▸ hg.bijOn.injOn
  have hvert : L.vertices ⊆ L.space := fun v hv ↦
    L.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
  have hXT : X ⊆ L.space := fun x hx ↦ by
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hX.superset hx)
    exact hsub.space_eq.superset (T.convexHull_subset_space ht.1 hxt)
  -- corresponding centres
  have hres : restrict L univ = L ∧ restrict L' univ = L' := by
    constructor <;> ext s <;> simp [GluingSpines.restrict]
  obtain ⟨e, he⟩ := GluingSpines.exists_isCentreMap L
  obtain ⟨e', he', hee⟩ := exists_centres_compatible (T := L) (T' := L') (X := univ) (X' := univ)
    (by rw [hres.1, hres.2]; exact ⟨hinj.mono hvert, hfaces⟩) (by rwa [hres.1]) (by rwa [hres.1]) he
  rw [hres.1] at hee
  obtain ⟨k, hk, hkN, hkg⟩ := exists_bijOn_derivedNhd_vertices hL he he' (hinj.mono hvert) hfaces
  have hkg' : EqOn k g L.space := fun x hx ↦ by
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨a, ha⟩ := haff t ht
    refine (hkg a t ht (fun r hr hrt ↦ ?_) hxt).trans (ha hxt).symm
    rw [hee r hr, ha (convexHull_mono (Finset.coe_subset.2 hrt)
      (openFace_subset_convexHull r (he r hr)))]
  have hV : ∀ v, {v} ∈ L.faces → (v ∈ X ↔ g v ∈ X') := fun v hv ↦
    hgX ▸ (hinj.mem_image_iff hXT (hvert hv)).symm
  -- changes of centres on both sides
  obtain ⟨h, hh, hhX, hN, hN'⟩ := exists_bijOn_derivedNhd_subdivision hT hL hc he hsub hX
  obtain ⟨p, hp, hpX, hM, hM'⟩ := exists_bijOn_derivedNhd_subdivision hT' hL' hc' he' hsub' hX'
  obtain ⟨q, hq, hqp, -⟩ := exists_symm_space hT' hp
  have hback : ∀ V, q '' (p '' derivedNhd T' c' V) = derivedNhd T' c' V := fun V ↦
    (hqp.mono (derivedNhd_subset_space hc')).image_image
  rw [hsub.space_eq, hsub'.space_eq] at hk
  refine ⟨q ∘ k ∘ h, hq.comp (hk.comp hh), fun x hx ↦ ?_, ?_, ?_⟩
  · have hgx : g x ∈ X' := hgX ▸ mem_image_of_mem g hx
    have hgT : g x ∈ T'.space := hg.bijOn.mapsTo (hsub.space_eq ▸ hXT hx)
    rw [Function.comp_apply, Function.comp_apply, hhX hx, id_eq, hkg' (hXT hx)]
    simpa [hpX hgx] using hqp hgT
  · rw [image_comp, image_comp, hN, hkN X X' hV, ← hM, hback]
  · rw [image_comp, image_comp, hN', hkN Xᶜ X'ᶜ fun v hv ↦ not_congr (hV v hv), ← hM', hback]

end HandleCalculus
