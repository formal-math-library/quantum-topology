/-
Surfaces in the symplectisation become transverse by a small homotopy.
-/
import Canon.Lemmas.EmbeddedContact.Index.Basic
import Canon.Lemmas.EmbeddedContact.Index.Volume
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.TopologicalFour.Immersion.PerturbTransverse

/-!
# Transverse approximation of surfaces in the symplectisation

Two smooth maps of surfaces to `ℝ × M` become transverse on a compact set of pairs of points after
a homotopy of the second one which is as small as we like and has compact support.

## Main results

* `EmbeddedContact.exists_transverseOn`: the homotopy.
-/

open Filter Function Manifold3 Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of the differential of a map that factors through a map of surfaces. -/
theorem exists_mfderiv_eq {A : Type*} [TopologicalSpace A] [ChartedSpace ℂ A] {φ : A → ℝ × M}
    {h : D → ℝ × M} {r : A → D} {a : A} (hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r a)
    (hh : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) h (r a)) (he : φ =ᶠ[𝓝 a] h ∘ r)
    (u : ℂ) : ∃ v : ℂ, (show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) h (r a)) v =
        (show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ a) u :=
  ⟨(show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) r a) u, by
    rw [he.mfderiv_eq, mfderiv_comp a hh hr]
    rfl⟩

/-- Two smooth maps of surfaces are transverse on a compact set of pairs of points after a small
homotopy of the second one, supported near the second points of these pairs. -/
theorem exists_transverseOn [T2Space M] [T2Space D] [T2Space D'] [IsManifold 𝓘(ℂ) ω D]
    [IsManifold 𝓘(ℂ) ω D'] (hα : IsContactForm o α) {g : D → ℝ × M} {f : D' → ℝ × M}
    {U : Set D} {U' : Set D'} (hU : IsOpen U) (hU' : IsOpen U')
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f U') {C : Set (D × D')}
    (hC : IsCompact C) (hCU : C ⊆ U ×ˢ U') {K : Set D'} (hCK : ∀ r ∈ C, r.2 ∈ interior K)
    {W : Set ((ℝ × M) × ℝ × M)} (hW : W ∈ 𝓝ˢ (diagonal (ℝ × M))) :
    ∃ H : ℝ → D' → ℝ × M, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : ℝ × D' => H q.1 q.2) (univ ×ˢ U') ∧ (∀ w, H 0 w = f w) ∧
      (∀ t, ∀ w ∉ K, H t w = f w) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ U', (f w, H t w) ∈ W) ∧
      TransverseOn α g (H 1) C := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D' := HeegaardFloer.SmoothEmbedding.isManifold_real D'
  rcases U'.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨fun _ => f, fun q hq => absurd hq.2 (notMem_empty _), fun _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ hw => absurd hw (notMem_empty _), fun r hr => absurd (hCU hr).2 (notMem_empty _)⟩
  let O : Opens D := ⟨U, hU⟩
  let O' : Opens D' := ⟨U', hU'⟩
  let F : O ⊕ O' → ℝ × M := Sum.elim (fun z => g z) (fun w => f w)
  have hF : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F :=
    ContMDiff.sumElim (fun z => contMDiffAt_subtype_iff.2 (hg.contMDiffAt (hU.mem_nhds z.2)))
      fun w => contMDiffAt_subtype_iff.2 (hf.contMDiffAt (hU'.mem_nhds w.2))
  have h1 : Prod.fst '' C ⊆ U := image_subset_iff.2 fun r hr => (hCU hr).1
  have h2 : Prod.snd '' C ⊆ U' := image_subset_iff.2 fun r hr => (hCU hr).2
  have hdiag := subset_interior_iff_mem_nhdsSet.2 hW
  obtain ⟨H, hH, -, -, hgood⟩ := TopologicalFour.exists_supportedHomotopy_isGoodPair
    (IA := 𝓘(ℝ, ℂ)) (IM := 𝓘(ℝ, ℝ).prod (𝓡 3)) (by simp) hF
    (O := {q | (F q.1, q.2) ∈ interior W})
    (isOpen_interior.preimage ((hF.continuous.comp continuous_fst).prodMk continuous_snd))
    (fun x => hdiag (mem_diagonal _))
    (S := Sum.inr '' (Subtype.val ⁻¹' interior K))
    (isOpenMap_inr _ (isOpen_interior.preimage continuous_subtype_val))
    (K := Sum.inr '' (Subtype.val ⁻¹' (Prod.snd '' C)))
    (K' := Sum.inl '' (Subtype.val ⁻¹' (Prod.fst '' C)))
    (((IsInducing.subtypeVal.isCompact_preimage_iff (by simpa [O'] using h2)).2
      (hC.image continuous_snd)).image continuous_inr)
    (((IsInducing.subtypeVal.isCompact_preimage_iff (by simpa [O] using h1)).2
      (hC.image continuous_fst)).image continuous_inl)
    (image_mono (preimage_mono (image_subset_iff.2 hCK)))
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (L := ∅) isCompact_empty (by simp)
    (by rintro _ ⟨⟨w, -, rfl⟩, z, -, h⟩; cases h) TopologicalFour.isPushStable_true trivial
  classical
  let s : D' → O' := fun w => if h : w ∈ U' then ⟨w, h⟩ else ⟨w₀, hw₀⟩
  have hs : ∀ w ∈ U', (s w : D') = w := fun w hw => by simp [s, hw]
  have hsm : ∀ w ∈ U', ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s w := fun w hw =>
    (ContMDiffAt.subtypeVal_comp_iff O' s w).1
      (contMDiffAt_id.congr_of_eventuallyEq (Filter.mem_of_superset (hU'.mem_nhds hw) hs))
  let G : ℝ → D' → ℝ × M := fun t w => if w ∈ U' then H (t, Sum.inr (s w)) else f w
  have hGU : ∀ t, ∀ w ∈ U', G t w = H (t, Sum.inr (s w)) := fun t w hw => if_pos hw
  have hFs : ∀ w ∈ U', F (Sum.inr (s w)) = f w := fun w hw => congrArg f (hs w hw)
  have hGs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × D' => G q.1 q.2) (univ ×ˢ U') := fun q hq => by
    have h : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : ℝ × D' => H (q.1, Sum.inr (s q.2))) q :=
      hH.contMDiff.contMDiffAt.comp q (contMDiffAt_fst.prodMk
        (ContMDiff.inr.contMDiffAt.comp q ((hsm _ hq.2).comp q contMDiffAt_snd)))
    exact (h.congr_of_eventuallyEq (Filter.mem_of_superset
      ((isOpen_univ.prod hU').mem_nhds hq) fun p hp => hGU _ _ hp.2)).contMDiffWithinAt
  refine ⟨G, hGs, fun w => ?_, fun t w hw => ?_, fun t _ w hw => ?_, fun r hr hgr => ?_⟩
  · by_cases hw : w ∈ U'
    · rw [hGU _ _ hw, hH.eq_start 0 le_rfl, hFs w hw]
    · exact if_neg hw
  · by_cases hw' : w ∈ U'
    · rw [hGU _ _ hw', hH.eq_off t _ ?_, hFs w hw']
      rintro ⟨z, hz, h⟩
      rw [Sum.inr.inj h] at hz
      exact hw (hs w hw' ▸ interior_subset hz)
    · exact if_neg hw'
  · rw [hGU _ _ hw, ← hFs w hw]
    exact interior_subset (hH.graph_mem t _)
  · obtain ⟨hr1, hr2⟩ := hCU hr
    have hG1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (G 1) r.2 :=
      (hGs.contMDiffAt ((isOpen_univ.prod hU').mem_nhds ⟨mem_univ 1, hr2⟩)).comp r.2
        (contMDiffAt_const.prodMk contMDiffAt_id)
    have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g r.1 :=
      (hg.contMDiffAt (hU.mem_nhds hr1)).mdifferentiableAt (by simp)
    have hGd := hG1.mdifferentiableAt (by simp)
    have hl : ∀ z : O, H (1, Sum.inl z) = g z := fun z => hH.eq_off 1 _ (by simp)
    have hr' : ∀ w : O', H (1, Sum.inr w) = G 1 w := fun w => by
      rw [hGU _ _ w.2]
      exact congrArg (fun x : O' => H (1, Sum.inr x)) (Subtype.ext (hs w w.2).symm)
    rcases hgood (Sum.inr ⟨r.2, hr2⟩) ⟨_, ⟨r, hr, rfl⟩, rfl⟩ (Sum.inl ⟨r.1, hr1⟩)
      ⟨_, ⟨r, hr, rfl⟩, rfl⟩ with h | h | h
    · cases h
    · exact absurd ((hr' ⟨r.2, hr2⟩).trans (hgr.symm.trans (hl ⟨r.1, hr1⟩).symm)) h
    · refine (intersectionSign_ne_zero_iff hα hgd hGd).2 fun y => ?_
      obtain ⟨⟨u, v⟩, huv⟩ := h y
      obtain ⟨v', hv'⟩ := exists_mfderiv_eq (φ := fun z => H (1, z)) (h := g)
        (r := Sum.elim (fun z : O => (z : D)) fun _ => r.1) (a := Sum.inl ⟨r.1, hr1⟩)
        ((contMDiff_subtype_val.sumElim contMDiff_const).mdifferentiable (n := ∞) (by simp) _) hgd
        (Filter.mem_of_superset (isOpen_range_inl.mem_nhds ⟨_, rfl⟩)
          (by rintro _ ⟨z, rfl⟩; exact hl z)) v
      obtain ⟨u', hu'⟩ := exists_mfderiv_eq (φ := fun z => H (1, z)) (h := G 1)
        (r := Sum.elim (fun _ => r.2) fun w : O' => (w : D')) (a := Sum.inr ⟨r.2, hr2⟩)
        ((contMDiff_const.sumElim contMDiff_subtype_val).mdifferentiable (n := ∞) (by simp) _) hGd
        (Filter.mem_of_superset (isOpen_range_inr.mem_nhds ⟨_, rfl⟩)
          (by rintro _ ⟨w, rfl⟩; exact hr' w)) u
      exact ⟨(v', u'), (add_comm _ _).trans ((congrArg₂ (· + ·) hu' hv').trans huv)⟩

end EmbeddedContact
