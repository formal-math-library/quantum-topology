/-
The radical of the standard handlebodies tested on links off their closure.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Separation
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push

/-!
# Links off the closed handlebodies suffice for the radical

A skein of the standard handlebodies pairs to zero with every link outside the open handlebodies
as soon as it does with every link off their closure.

## Main results

* `Export.mem_pairingRadical_of_disjoint_closure`
-/

open scoped Manifold ContDiff Topology
open Set Function Canon Canon.BHMVPlanar

noncomputable section

namespace Export

variable {genera : List ℕ} {R : Type*} [CommRing R] {A : Rˣ}

/-- A skein pairs alike with a link and its image under a family of maps of space that keeps a
compact part inside the handlebodies, if the compact part is large enough. -/
theorem exists_isCompact_forall_unionMap_eq
    (y : SkeinModule (standardHandlebodyOrientation genera) R A) :
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)), IsCompact C ∧ C ⊆ standardHandlebodyUnion genera ∧
      ∀ (e : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (he : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => e p.1 p.2)
        (hinj : ∀ s, Injective (e s)) (himm : ∀ s p, Injective (mfderiv (𝓡 3) (𝓡 3) (e s) p)),
        e 0 = id → (∀ s, ∀ p ∈ C, e s p ∈ standardHandlebodyUnion genera) →
        ∀ (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
          (hK : Disjoint K.image (range
            (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3))))
          (hK' : Disjoint (K.map (he.comp (contMDiff_const.prodMk contMDiff_id)) (hinj 1)
            (himm 1)).image (range
              (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)))),
          SkeinModule.unionMap R A (contMDiff_subtype_val (I := 𝓡 3)
              (U := standardHandlebodyUnion genera)) Subtype.val_injective
              (isOrientationPreserving_standardHandlebodyOrientation genera) K hK y =
            SkeinModule.unionMap R A (contMDiff_subtype_val (I := 𝓡 3)
              (U := standardHandlebodyUnion genera)) Subtype.val_injective
              (isOrientationPreserving_standardHandlebodyOrientation genera)
              (K.map (he.comp (contMDiff_const.prodMk contMDiff_id)) (hinj 1) (himm 1)) hK' y := by
  induction y using SkeinModule.induction_on with
  | h0 => exact ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ _ _ _ _ _ _ => by
      simp only [map_zero]⟩
  | hadd a b ha hb =>
    obtain ⟨C, hC, hCU, hCa⟩ := ha
    obtain ⟨C', hC', hC'U, hCb⟩ := hb
    refine ⟨C ∪ C', hC.union hC', union_subset hCU hC'U, fun e he hinj himm h0 hU K hK hK' => ?_⟩
    rw [map_add, map_add, hCa e he hinj himm h0 (fun s p hp => hU s p (.inl hp)) K hK hK',
      hCb e he hinj himm h0 (fun s p hp => hU s p (.inr hp)) K hK hK']
  | hmk r L =>
    refine ⟨(inSpace L).image, FramedLink.isCompact_image _, image_inSpace_subset L,
      fun e he hinj himm h0 hU K hK hK' => ?_⟩
    have hes : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (e s) := fun s =>
      he.comp (contMDiff_const.prodMk contMDiff_id)
    have hid : ∀ p, Injective (mfderiv (𝓡 3) (𝓡 3)
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) p) := fun p => by
      rw [mfderiv_id]; exact injective_id
    have hr : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}, Disjoint S (range
      (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)))
        → Disjoint (inSpace L).image S := fun h => by
      rw [Subtype.range_coe_subtype] at h
      exact (h.mono_right (image_inSpace_subset L)).symm
    have hK₁ : (K.map (hes 1) (hinj 1) (himm 1)).image = e 1 '' K.image := FramedLink.image_map ..
    simp only [map_smul, SkeinModule.unionMap_mk]
    refine congrArg (r • ·) (SkeinModule.mk_eq_mk_of_isIsotopic ?_)
    -- the two ends of the movement
    have hd₁ : Disjoint ((inSpace L).map (hes 1) (hinj 1) (himm 1)).image
        (K.map (hes 1) (hinj 1) (himm 1)).image := by
      rw [FramedLink.image_map, hK₁]
      exact disjoint_image_of_injective (hinj 1) (hr hK)
    have moved := (inSpace L).isIsotopic_union_families K (g := e) (g' := e) he he hinj hinj
      himm himm (fun s => disjoint_image_of_injective (hinj s) (hr hK))
      (f₀ := id) (f₁ := e 1) (f₀' := id) (f₁' := e 1) h0 rfl h0 rfl
      (hf₀ := contMDiff_id) (hi₀ := injective_id) (hd₀ := hid)
      (hf₁ := hes 1) (hi₁ := hinj 1) (hd₁ := himm 1)
      (hf₀' := contMDiff_id) (hi₀' := injective_id) (hd₀' := hid)
      (hf₁' := hes 1) (hi₁' := hinj 1) (hd₁' := himm 1)
      (by simpa only [FramedLink.map_id_eq] using hr hK) hd₁
    -- the moved link slides back in the handlebodies
    have back := (inSpace L).isIsotopic_union_families (K.map (hes 1) (hinj 1) (himm 1))
      (g := e) (g' := fun _ => id) he contMDiff_snd hinj (fun _ => injective_id) himm
      (fun _ => hid) (fun s => by
        rw [image_id, disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ hmem
        rw [Subtype.range_coe_subtype] at hK'
        exact disjoint_left.1 hK' hmem (hU s p hp))
      (f₀ := id) (f₁ := e 1) (f₀' := id) (f₁' := id) h0 rfl rfl rfl
      (hf₀ := contMDiff_id) (hi₀ := injective_id) (hd₀ := hid)
      (hf₁ := hes 1) (hi₁ := hinj 1) (hd₁ := himm 1)
      (hf₀' := contMDiff_id) (hi₀' := injective_id) (hd₀' := hid)
      (hf₁' := contMDiff_id) (hi₁' := injective_id) (hd₁' := hid)
      (by simpa only [FramedLink.map_id_eq] using hr hK')
      (by simpa only [FramedLink.map_id_eq] using hd₁)
    simp only [FramedLink.map_id_eq] at moved back
    exact moved.trans _ _ _ (.symm _ _ back)

/-- **Links off the closure suffice.**  A skein of the standard handlebodies which pairs to zero
with every link of space off the closed handlebodies is in the radical. -/
theorem mem_pairingRadical_of_disjoint_closure
    {y : SkeinModule (standardHandlebodyOrientation genera) R A}
    (h : ∀ (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hK : Disjoint K.image (range
        (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)))),
      Disjoint K.image (closure (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3)))) →
        SkeinModule.unionMap R A (contMDiff_subtype_val (I := 𝓡 3)
          (U := standardHandlebodyUnion genera)) Subtype.val_injective
          (isOrientationPreserving_standardHandlebodyOrientation genera) K hK y = 0) :
    y ∈ pairingRadical R A (contMDiff_subtype_val (I := 𝓡 3)
      (U := standardHandlebodyUnion genera)) Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation genera) := by
  obtain ⟨C, hC, hCU, hy⟩ := exists_isCompact_forall_unionMap_eq y
  obtain ⟨e, D, he, hinj, himm, h0, ho, heC, hD, heD⟩ := exists_handlebodyPush genera hC hCU
  refine mem_pairingRadical.2 fun K hK => ?_
  have hes : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (e s) := fun s =>
    he.comp (contMDiff_const.prodMk contMDiff_id)
  set K₁ := K.map (hes 1) (hinj 1) (himm 1) with hK₁def
  have hopen : IsOpenMap (e 1) := (IsLocalDiffeomorph.isLocalHomeomorph (fun p =>
    Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ (hes 1).contMDiffOn (mem_univ p)
      (ho p).bijective)).isOpenMap
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    (standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))) with hU
  set N : Set (EuclideanSpace ℝ (Fin 3)) := (Subtype.val '' D)ᶜ with hN
  have hNopen : IsOpen N := (hD.image continuous_subtype_val).isClosed.isOpen_compl
  have hNU : e 1 '' N ⊆ Uᶜ := by
    rintro _ ⟨p, hp, rfl⟩ hpU
    exact hp (heD p hpU)
  have hcl : Disjoint K₁.image (closure U) := by
    have h₁ : e 1 '' N ⊆ (closure U)ᶜ := fun x hx hxc => by
      obtain ⟨z, hz, hzU⟩ := mem_closure_iff.1 hxc _ (hopen N hNopen) hx
      exact hNU hz hzU
    rw [hK₁def, FramedLink.image_map, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    refine h₁ ⟨p, fun hpD => ?_, rfl⟩
    obtain ⟨d, -, rfl⟩ := hpD
    exact disjoint_left.1 hK hp ⟨d, rfl⟩
  have hK₁ : Disjoint K₁.image (range
    (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3))) := by
    rw [Subtype.range_coe_subtype]
    exact hcl.mono_right subset_closure
  rw [hy e he hinj himm h0 heC K hK hK₁]
  exact h K₁ hK₁ hcl

end Export

end
