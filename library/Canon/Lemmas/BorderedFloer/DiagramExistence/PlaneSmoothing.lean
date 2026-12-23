/-
An embedded open set of the plane made regular by an isotopy of the surface.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceSmoothing
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Regular embedded pieces of the plane

An open set of the plane embedded topologically in a smooth surface becomes regular on a compact
set, and stays so on a closed set on which it is regular, after an isotopy of the surface
supported in a compact part of the piece.

## Main results

* `BorderedFloer.exists_isotopy_localDiffeomorphAt`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace BorderedFloer

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E2 X] [IsManifold (𝓡 2) ∞ X]

/-- An open piece of the plane embedded in a surface is made regular on a compact set, keeping it
regular on a closed one, by an isotopy of the surface with compact support in the piece. -/
theorem exists_isotopy_localDiffeomorphAt {U : Set ℂ} (hU : IsOpen U) {f : ℂ → X}
    (hf : IsOpenEmbedding (U.domRestrict f)) {K C : Set ℂ} (hK : IsClosed K)
    (hKreg : ∀ z ∈ U ∩ K, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ f z) (hC : IsCompact C)
    (hCU : C ⊆ U) :
    ∃ (H : I → X ≃ₜ X) (Q : Set ℂ), Continuous (fun p : I × X => H p.1 p.2) ∧
      (∀ x, H 0 x = x) ∧ IsCompact Q ∧ Q ⊆ U ∧ (∀ s, ∀ x ∉ f '' Q, H s x = x) ∧
      ∀ z ∈ U ∩ K ∪ C, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (H 1 ∘ f) z := by
  let L : E2 ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let V : TopologicalSpace.Opens E2 := ⟨L ⁻¹' U, hU.preimage L.continuous⟩
  have : LocallyCompactSpace V := V.2.locallyCompactSpace
  let g : V → X := fun x => f (L x)
  have hg : IsOpenEmbedding g :=
    hf.comp ((L.toHomeomorph.subtype (p := fun x => L x ∈ U) (q := fun z => z ∈ U)
      fun _ => Iff.rfl).isOpenEmbedding)
  let W : TopologicalSpace.Opens X := ⟨range g, hg.isOpen_range⟩
  let b : V ≃ₜ W := hg.toIsEmbedding.toHomeomorph
  -- the piece seen from the plane of the surfaces
  let j : V → ℂ := fun x => L x
  have hj : ∀ x : V, IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ j x := fun x =>
    (Manifold.isLocalDiffeomorph_subtype_val V x).comp (K := 𝓘(ℝ, ℂ)) (P := ℂ)
      (L.toDiffeomorph.isLocalDiffeomorph (x : E2))
  have hcod : ∀ (u : V → W) x, ContinuousAt u x →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun y => (u y : X)) x →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ u x := by
    intro u x hu hux
    obtain ⟨Φ, hxΦ, hΦ⟩ :
        IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (Subtype.val : W → X) (u x) :=
      Manifold.isLocalDiffeomorph_subtype_val W (u x)
    have hs : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ Φ.symm (u x : X) :=
      ⟨Φ.symm, by rw [show (u x : X) = Φ (u x) from hΦ hxΦ]; exact Φ.map_source' hxΦ,
        fun _ _ => rfl⟩
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (K := 𝓡 2) (P := W) hux hs) ?_
    filter_upwards [hu.preimage_mem_nhds (Φ.open_source.mem_nhds hxΦ)] with y hy
    show Φ.symm (u y : X) = u y
    rw [show (u y : X) = Φ (u y) from hΦ hy]
    exact Φ.left_inv' hy
  obtain ⟨T, Q, hQ, hT, hTb, hT0, hTQ, hTd⟩ :=
    exists_compact_motion_localDiffeomorphAt (J := 𝓡 2) b (K := j ⁻¹' K) (C := j ⁻¹' C)
      (hK.preimage (L.continuous.comp continuous_subtype_val))
      (fun x hx => hcod b x b.continuous.continuousAt
        ((hj x).comp (K := 𝓡 2) (P := X) (hKreg _ ⟨x.2, hx⟩)))
      (by
        refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
        convert hC.image L.symm.continuous using 1
        ext x
        exact ⟨fun ⟨y, hy, he⟩ => ⟨L y, hy, by rw [← he]; exact L.symm_apply_apply _⟩,
          fun ⟨z, hz, he⟩ => ⟨⟨x, show L x ∈ U by rw [← he, L.apply_symm_apply]; exact hCU hz⟩,
            show L x ∈ C by rw [← he, L.apply_symm_apply]; exact hz, rfl⟩⟩)
      (fun x _ => by
        obtain ⟨c, hc⟩ := Port.exists_complexChart x
        obtain ⟨N, hN, -, hNc⟩ := local_compact_nhds (c.open_source.mem_nhds hc)
        let e := c.toOpenPartialHomeomorph.restrOpen (interior N) isOpen_interior
        exact ⟨{ toPartialEquiv := e.toPartialEquiv
                 open_source := e.open_source
                 open_target := e.open_target
                 contMDiffOn_toFun := c.contMDiffOn_toFun.mono fun _ h => h.1
                 contMDiffOn_invFun := c.contMDiffOn_invFun.mono fun _ h => h.1 },
          ⟨hc, mem_interior_iff_mem_nhds.2 hN⟩,
          hNc.of_isClosed_subset isClosed_closure (closure_minimal
            (fun _ h => interior_subset h.2) hNc.isClosed)⟩)
      fun x _ => Port.exists_complexChart (b x)
  obtain ⟨H, hH, hHg, hHout⟩ := exists_motion_extend hg hT hTb hQ hTQ
  refine ⟨H, j '' Q, hH, fun x => ?_, hQ.image (L.continuous.comp continuous_subtype_val),
    image_subset_iff.2 fun x _ => x.2, fun s x hx => hHout s x ?_, fun z hz => ?_⟩
  · by_cases hx : x ∈ g '' Q
    · obtain ⟨y, -, rfl⟩ := hx
      rw [hHg, hT0]
    · exact hHout 0 x hx
  · rwa [show g '' Q = f '' (j '' Q) from (image_image f j Q).symm]
  · have hzU : z ∈ U := hz.elim (fun h => h.1) fun h => hCU h
    let x : V := ⟨L.symm z, show L (L.symm z) ∈ U by rwa [L.apply_symm_apply]⟩
    have hx : j x = z := L.apply_symm_apply z
    rw [← hx]
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (hj x) ?_
    have h := (hTd x (hz.imp (fun h => show j x ∈ K by rw [hx]; exact h.2)
      fun h => show j x ∈ C by rwa [hx])).comp (K := 𝓡 2) (P := X)
        (Manifold.isLocalDiffeomorph_subtype_val W _)
    exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h
      (Eventually.of_forall fun y => (hHg 1 y).symm)

end BorderedFloer
