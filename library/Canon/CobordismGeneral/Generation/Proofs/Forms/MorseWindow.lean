import Canon.CobordismGeneral.Generation.Proofs.Forms.CoordinatesNear
import Canon.CobordismGeneral.Generation.Proofs.Forms.Extension
import Canon.CobordismGeneral.Generation.Proofs.Forms.Morse
import Canon.CobordismGeneral.Sites.Proofs.Patches.Near

/-!
# Morse forms around a window

A patch of a window at a parameter extends to the parameters nearby.  There the times of the rows
and the other coordinates are again coordinates near a compact set, and in them the last time
agrees near that set with a function on all coordinates whose second derivatives keep the signs of
the form.  So the Morse form is a property of parts.

## Main results

* `CobordismGeneral.Generation.IsMorseForm.window`.
* `CobordismGeneral.Generation.isPartProperty_morseFormPart`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf exists_isPatchOf_of_immersion)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n k m m' : ℕ} {D : FieldType (n + 1)} {k₀ k' : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure D) m k₀ a} {x : Canon.TopologicalSimplex a.len}
  {c : Tower.Scale 0} {j : ℕ}
  {ρ : StructuredFamily (fieldStructure D) m' k' (SimplexCategory.mk 0)}

/-- **The window property.** A compact set of points of a window in a part with a Morse form has
an open neighbourhood with that form in the family. -/
theorem IsMorseForm.window (hw : Tower.IsWindowAt σ x c j ρ) {W : Set (Point (n + 1) 0)}
    (h : IsMorseForm k ρ.family.total W) {K : Set (Point (n + 1) a.len)} (hK : IsCompact K)
    (hKW : ∀ z ∈ K, z.2 = x ∧ ((z.1, (stdSimplex.vertex 0 : Canon.TopologicalSimplex 0)) :
      Point (n + 1) 0) ∈ W ∩ ρ.family.total) :
    ∃ W', IsOpen W' ∧ K ⊆ W' ∧ IsMorseForm k σ.family.total W' := by
  obtain ⟨N₀, dom, φ, F₀, hφ, hF₀, hB₀, ht⟩ := h
  set pt : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  obtain ⟨N, U, ψ, C, hU, hC, hCU, hψ, -, -, htimes, hKC, hpatch⟩ :=
    hφ.exists_near hw pt hK hKW
  have hψx : ∀ e, (e, x) ∈ U → (e, pt) ∈ dom ∧ (ψ (e, x)).2 = (φ (e, pt)).2 := fun e he ↦
    ⟨(htimes e he).1, (congrArg Prod.snd (htimes e he).2 :)⟩
  -- the rows and the other coordinates
  let L : Coord (n + 1) × Coord (n + 1) →L[ℝ] Coord (n + 1) := ContinuousLinearMap.pi fun i ↦
    if h : i.1 < k ∧ k ≤ n then
      (ContinuousLinearMap.proj (rowDir ⟨i, h.1⟩)).comp (ContinuousLinearMap.snd ℝ _ _)
    else (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let g : Coord (n + 1) × Canon.TopologicalSimplex a.len → Coord (n + 1) := fun q ↦
    L (q.1, (ψ q).2)
  have hg : IsSmoothAlongFibres g U :=
    ((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).prodMk
      (hψ.comp_left (ContinuousLinearMap.snd ℝ _ _))).comp_left L
  have hgx : ∀ e, (e, x) ∈ U → g (e, x) = e := fun e he ↦ funext fun i ↦ by
    by_cases hi : i.1 < k ∧ k ≤ n
    · have := (ht _ (hψx e he).1).2 hi.2 ⟨i, hi.1⟩
      simp only [g, L, ContinuousLinearMap.pi_apply, dif_pos hi, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, (hψx e he).2]
      exact this
    · simp [g, L, dif_neg hi]
  -- they are coordinates near the compact set
  obtain ⟨ξ, T, S, hT, hS, hSU, hCT, hξ, hξbij, hgξ, hξx⟩ :=
    exists_coordinates_near hU hg hgx hC hCU
  -- the last time in these coordinates
  have hψξ : IsSmoothAlongFibres (fun q ↦ ψ (ξ q, q.2)) T :=
    hψ.comp hξ hT hU fun q hq ↦ hSU (hξbij.mapsTo hq)
  have hpt : ContDiff ℝ ∞ fun e ↦ F₀ (e, pt) :=
    contDiff_iff_contDiffAt.2 fun e ↦ hF₀.1 (e, pt) trivial
  obtain ⟨F, B, hF, hFB, hB, hBsub, hCB, hFeq, -⟩ := exists_extension_of_forms isOpen_morseForms
    convex_morseForms hpt (fun e ↦ hB₀ (e, pt)) hT
    (G := fun q ↦ (ψ (ξ q, q.2)).2 (Fin.last n))
    (hψξ.comp_left ((ContinuousLinearMap.proj (Fin.last n)).comp (ContinuousLinearMap.snd ℝ _ _)))
    (x := x) (fun u hu ↦ by
      obtain ⟨hdom, he⟩ := hψx u (by
        have := hSU (hξbij.mapsTo hu)
        simpa [hξx u hu] using this)
      change (ψ (ξ (u, x), x)).2 (Fin.last n) = _
      rw [hξx u hu, he]
      exact (ht _ hdom).1) hC hCT
  set Φ : Coord (n + 1) × Canon.TopologicalSimplex a.len →
      Coord (n + 1) × Canon.TopologicalSimplex a.len := fun q ↦ (g q, q.2)
  obtain ⟨W', hW', hWp⟩ := hpatch (S ∩ Φ ⁻¹' B) (fun q hq ↦ hSU hq.1)
    (((hg.continuousOn.mono hSU).prodMk continuousOn_snd).isOpen_inter_preimage hS hB)
  have hbij : BijOn (fun q ↦ (ξ q, q.2)) B (S ∩ Φ ⁻¹' B) := by
    refine ⟨fun q hq ↦ ⟨hξbij.mapsTo (hBsub hq), ?_⟩, hξbij.injOn.mono hBsub, fun q hq ↦ ?_⟩
    · change (g (ξ q, q.2), q.2) ∈ B
      rwa [hgξ q (hBsub hq)]
    · obtain ⟨t, ht', rfl⟩ := hξbij.surjOn hq.1
      have hq' : (g (ξ t, t.2), t.2) ∈ B := hq.2
      rw [hgξ t ht'] at hq'
      exact ⟨t, hq', rfl⟩
  have himm : ∀ q ∈ B, Injective (fibreDeriv ξ q) := fun q hq u v huv ↦ by
    have hd₁ := HasFDerivAt.comp (g := fun e ↦ g (e, q.2)) q.1
      (hg.hasFDerivAt (q := (ξ q, q.2)) (hSU (hξbij.mapsTo (hBsub hq))))
      (hξ.hasFDerivAt (hBsub hq))
    have hev : (fun e ↦ g (ξ (e, q.2), q.2)) =ᶠ[𝓝 q.1] id :=
      eventually_of_mem ((hT.preimage (Continuous.prodMk_left q.2)).mem_nhds (hBsub hq))
        fun e he ↦ hgξ (e, q.2) he
    have hd := hd₁.unique ((hasFDerivAt_id q.1).congr_of_eventuallyEq hev)
    exact (DFunLike.congr_fun hd u).symm.trans
      ((congrArg (fibreDeriv g (ξ q, q.2)) huv).trans (DFunLike.congr_fun hd v))
  refine ⟨W', hW', fun z hz ↦ ?_, N, B, fun q ↦ ψ (ξ q, q.2), F,
    hWp.comp hB (hξ.mono hBsub) hbij himm, hF, hFB, fun q hq ↦ ⟨(hFeq hq).symm, fun h i ↦ ?_⟩⟩
  · obtain ⟨e, he, rfl⟩ := hKC z hz
    have hmem : (e, x) ∈ S ∩ Φ ⁻¹' B := by
      have := hbij.mapsTo (hCB e he)
      simpa [hξx e (hCT e he)] using this
    exact (hWp.image_eq.subset (mem_image_of_mem _ hmem)).1
  · have hg' := congrFun (hgξ q (hBsub hq)) (i.castLE (h.trans n.le_succ))
    simp only [g, L, ContinuousLinearMap.pi_apply] at hg'
    rw [dif_pos (show (i.castLE (h.trans n.le_succ)).1 < k ∧ k ≤ n from ⟨i.2, h⟩)] at hg'
    exact hg'

/-- Having a Morse form is a property of parts. -/
theorem isPartProperty_morseFormPart : Tower.IsPartProperty (morseFormPart n k) where
  piece hτ _ h := IsMorseForm.piece h hτ
  window hw _ _ h _ hK hKW := IsMorseForm.window hw h hK hKW

end CobordismGeneral.Generation
