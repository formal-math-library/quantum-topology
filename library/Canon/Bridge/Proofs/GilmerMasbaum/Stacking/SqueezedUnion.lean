/-
The union of two squeezed flat links as an upright link at two heights.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.UprightMove
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionAlgebra

/-!
# Squeezed flat links

The union of one flat link squeezed into the upper half of the handlebody and another squeezed
into the lower half has the class of an upright link with the two at heights `9/16` and `7/16`.

## Main results

* `Canon.BHMVPlanar.IsUpright.exists_squeezed_union`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein.LineKink (Space)

variable {g : ℕ}

/-- A change of height scales the vertical vector. -/
lemma tangentMap_heightAffine_upright (c d : ℝ) (q : Space) :
    tangentMap (𝓡 3) (𝓡 3) (heightAffine c d) (upright q) =
      (⟨heightAffine c d q, !₂[0, 0, 2 * d]⟩ : TangentBundle (𝓡 3) Space) := by
  have hd : HasFDerivAt (heightAffine c d) (fderiv ℝ (heightAffine c d) q) q :=
    (((contMDiff_heightAffine c d).contDiff).differentiable (by simp) q).hasFDerivAt
  have hi : ∀ (i : Fin 3) (D : Space →L[ℝ] ℝ),
      HasFDerivAt (fun z => heightAffine c d z i) D q →
        fderiv ℝ (heightAffine c d) q !₂[0, 0, 2] i = D !₂[0, 0, 2] := fun i D hD =>
    congrArg (fun T : Space →L[ℝ] ℝ => T !₂[0, 0, 2])
      (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp q hd).unique hD)
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) (heightAffine c d) q (!₂[0, 0, 2] : Space) = _
  rw [mfderiv_eq_fderiv]
  show (_ : Space) = (!₂[0, 0, 2 * d] : Space)
  ext i
  fin_cases i
  · exact (hi 0 _ (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt).trans rfl
  · exact (hi 1 _ (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt).trans rfl
  · refine (hi 2 _ (((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.const_mul
      d).const_add c)).trans ?_
    simp [mul_comm]

/-- A link squeezed by a change of height has the squeezed framed points. -/
lemma inSpace_map_support {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {S : Set Space}
    (hL : IsUpright L S) {c d : ℝ}
    {f : standardHandlebodyUnion [g] → standardHandlebodyUnion [g]}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (hval : Subtype.val ∘ f = heightAffine c d ∘ Subtype.val) :
    (inSpace (L.map hf hinj himm)).support =
      (fun q : Space => (⟨q, !₂[0, 0, 2 * d]⟩ : TangentBundle (𝓡 3) Space)) ''
        (heightAffine c d '' S) := by
  have hv : MDifferentiable (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [g] → Space) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  have e : tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [g] → Space) ∘
      tangentMap (𝓡 3) (𝓡 3) f = tangentMap (𝓡 3) (𝓡 3) (heightAffine c d) ∘
        tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [g] → Space) := by
    rw [← tangentMap_comp hv (hf.mdifferentiable (by simp)), hval,
      tangentMap_comp ((contMDiff_heightAffine c d).mdifferentiable (by simp)) hv]
  rw [inSpace, FramedLink.support_map, FramedLink.support_map, ← image_comp, e, image_comp,
    ← FramedLink.support_map L contMDiff_subtype_val Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv]
  rw [show (L.map _ _ _).support = upright '' S from hL, image_image, image_image]
  exact image_congr fun q _ => tangentMap_heightAffine_upright c d q

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- **Squeezed union.** The union of two squeezed flat links has the class of an upright link with
the first at height `9/16` and the second at height `7/16`. -/
theorem IsUpright.exists_squeezed_union
    {L₁ L₂ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {S₁ S₂ : Set (ℝ × ℝ)}
    (h₁ : IsUpright L₁ (lifted (fun _ => 1 / 2) S₁))
    (h₂ : IsUpright L₂ (lifted (fun _ => 1 / 2) S₂)) :
    ∃ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      IsUpright L (lifted (fun _ => 9 / 16) S₁ ∪ lifted (fun _ => 7 / 16) S₂) ∧
        SkeinModule.union₂ R A (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
          (isOrientationPreserving_upperSqueeze g) (contMDiff_lowerSqueeze g)
          (lowerSqueeze_injective g) (isOrientationPreserving_lowerSqueeze g)
          (disjoint_range_upperSqueeze_lowerSqueeze g)
          (SkeinModule.mk (standardHandlebodyOrientation [g]) R A L₁)
          (SkeinModule.mk (standardHandlebodyOrientation [g]) R A L₂) =
        SkeinModule.mk (standardHandlebodyOrientation [g]) R A L := by
  rw [SkeinModule.union₂_mk]
  set K := FramedLink.union (L₁.map (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
    (isOrientationPreserving_upperSqueeze g).injective_mfderiv)
    (L₂.map (contMDiff_lowerSqueeze g) (lowerSqueeze_injective g)
      (isOrientationPreserving_lowerSqueeze g).injective_mfderiv) _
  set S := heightAffine (1 / 2) (1 / 2) '' lifted (fun _ => 1 / 2) S₁ ∪
    heightAffine 0 (1 / 2) '' lifted (fun _ => 1 / 2) S₂ with hS
  have hK : (inSpace K).support =
      (fun q : Space => (⟨q, !₂[0, 0, 1]⟩ : TangentBundle (𝓡 3) Space)) '' S := by
    have e₁ := inSpace_map_support h₁ (c := 1 / 2) (d := 1 / 2) (contMDiff_upperSqueeze g)
      (upperSqueeze_injective g) (isOrientationPreserving_upperSqueeze g).injective_mfderiv rfl
    have e₂ := inSpace_map_support h₂ (c := 0) (d := 1 / 2) (contMDiff_lowerSqueeze g)
      (lowerSqueeze_injective g) (isOrientationPreserving_lowerSqueeze g).injective_mfderiv rfl
    rw [inSpace, FramedLink.support_map] at e₁ e₂
    rw [inSpace, FramedLink.support_map, FramedLink.support_union, image_union, e₁, e₂,
      ← image_union, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  set F : ℝ → Space → Space := fun s => heightAffine (3 / 8 * s) (1 - 3 / 4 * s) with hF
  obtain ⟨L, hiso, hL⟩ := exists_moved_of_vertical one_pos hK (F := F) (contDiff_euclidean.2
    fun i => by fin_cases i <;> simp [F, heightAffine] <;> fun_prop)
    (fun q _ => by ext i; fin_cases i <;> simp [F, heightAffine])
    (fun s hs p _ q _ e => (heightAffine_leftInverse
      (by linarith [hs.2] : (1 - 3 / 4 * s : ℝ) ≠ 0)).injective e)
    (fun s hs q hq => by
      have hq' : q ∈ (inSpace K).image := by
        rw [FramedLink.image, hK, image_image, image_id']
        exact hq
      obtain ⟨h01, hz⟩ := mem_union_singleton.1 (image_inSpace_subset K hq')
      refine mem_union_singleton.2 ⟨by simpa [F] using h01, ?_⟩
      simp [F]
      constructor <;> nlinarith [hs.1, hs.2, hz.1, hz.2])
    fun s _ q _ v h0 h1 => by
      have hd : HasFDerivAt (F s) (fderiv ℝ (F s) q) q :=
        (((contMDiff_heightAffine _ _).contDiff).differentiable (by simp) q).hasFDerivAt
      have key : ∀ i : Fin 3, (∀ p : Space, F s p i = p i) → fderiv ℝ (F s) q v i = v i :=
        fun i h => DFunLike.congr_fun
          (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q hd).unique
            ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_of_eventuallyEq
              (Filter.Eventually.of_forall h))) v
      exact ⟨(key 0 fun p => rfl).symm.trans h0, (key 1 fun p => rfl).symm.trans h1⟩
  refine ⟨L, hL.trans (congrArg _ ?_), SkeinModule.mk_eq_mk_of_isIsotopic hiso⟩
  rw [hS, image_union, image_image, image_image, lifted, lifted, lifted, lifted, image_image,
    image_image]
  congr 1 <;> refine image_congr fun p _ => ?_ <;> ext i <;> fin_cases i <;>
    simp [F, heightAffine] <;> norm_num

end Canon.BHMVPlanar

end
