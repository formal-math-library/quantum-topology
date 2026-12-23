/-
The surgery maps of the two pictures at a node, in their layers and with both holes unused,
towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.CapSlide
import Canon.Lemmas.Clasper.RootedSlab.NodeLayers

/-!
# Unused holes in the layers of a node

The pictures at the slots `1` and `2` of a node act in separate layers, turned to their slots and
shifted along the vertical lines.  A tangle that meets a layer over the cylinder and the band of
its slot in lines of the picture only is moved by the surgery map of that layer as an isotopy
does; so the two maps together carry it to an isotopic tangle.

## Main results

* `Clasper.RootedSlab.IsRootPicture.exists_isotopy_layer`: one layer.
* `Clasper.RootedSlab.isIsotopic_of_layers`: the two layers.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Clasper.RootedSlab

/-- Turning to a slot and shifting the heights is smooth with positive Jacobian. -/
theorem smoothPosAt_slotShift (k : Fin 3) (c : ℝ) (z : ℝ × ℂ) :
    SmoothPosAt (slotLayer k c) z := by
  have ht : SmoothPosAt (fun p : ℝ × ℂ => p + (c, 0)) (slotRot k z) := by
    refine ⟨(contDiff_id.add contDiff_const).contDiffAt, ?_⟩
    rw [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
        LinearMap.det_id]
    exact one_pos
  have he : (fun p : ℝ × ℂ => p + (c, 0)) ∘ slotRot k =
      slotLayer k c := by
    funext p
    simp [slotRot, slotLayer]
  exact he ▸ ht.comp (smoothPosAt_slotRot k z)

variable {ι : Type*} {a : ℕ} {τ : ι → ℝ × ℂ → ℝ × ℂ} {r : ι} {Z : Set ℂ} {f : ℝ × ℂ → ℝ × ℂ}

/-- **One layer.**  The surgery map of a picture turned to slot `k` and shifted by `c` moves a
compact configuration that meets the layer in lines of the picture only as an isotopy supported
at the heights of the layer does. -/
theorem IsRootPicture.exists_isotopy_layer (h : IsRootPicture a τ r Z f) (Θ : ProductChart)
    (k : Fin 3) (c : ℝ) {L : Set (ℝ × ℂ)} (hL : IsCompact L)
    (hfree : ∀ x ∈ L, |x.1 - c| ≤ 95 / 100 →
      slotCoord k x.2 ∈ closedBall 1 (21 / 10) ∪ band → slotCoord k x.2 ∈ Z) :
    ∃ φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      φ.support ⊆ Ioo (c - 95 / 100) (c + 95 / 100) ×ˢ univ ∧
      ∀ x ∈ L, φ.toFun 1 x = extend (slotLayer k c)
        (slotLayer k c ∘ f) id x := by
  set j : ℝ × ℂ → ℝ × ℂ := slotLayer k c with hj
  set i : ℝ × ℂ → ℝ × ℂ := fun x => (x.1 - c, slotCoord k x.2) with hi
  have hji : ∀ x, j (i x) = x := fun x =>
    Prod.ext (sub_add_cancel _ _) (slotDir_mul_slotCoord k x.2)
  have hjinj : Injective j := slotLayer_injective k c
  have hic : Continuous i :=
    (continuous_fst.sub continuous_const).prodMk (continuous_const.mul continuous_snd)
  obtain ⟨m, p, hr⟩ := h.finite.fin_embedding
  obtain ⟨Θ₀, -, hp⟩ := exists_productChart Θ.height Θ.covers p.injective
  obtain ⟨φ, hφs, hφ⟩ := h.exists_isotopy_free Θ₀ hp hr (hL.image hic) (by
    rintro _ ⟨x, hx, rfl⟩ h1 h2
    refine hfree x hx h1 ?_
    rcases h2 with h2 | h2
    · exact .inl (by rwa [mem_closedBall_iff_norm])
    · exact .inr h2)
  obtain ⟨ψ, hψs, hψ, -⟩ := φ.exists_push (I := 𝓘(ℝ, ℝ × ℂ)) (j := j) (O := univ) isOpen_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint)
    (contDiff_iff_contDiffAt.2 fun z => (smoothPosAt_slotShift k c z).1).contMDiff.contMDiffOn
    hjinj.injOn
    (fun x _ => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      (smoothPosAt_slotShift k c x).preservesAt) (subset_univ _)
  refine ⟨ψ, ?_, fun x hx => ?_⟩
  · rw [hψs]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := (hφs hq).1
    exact ⟨⟨by simp only [hj, slotLayer]; linarith, by simp only [hj, slotLayer]; linarith⟩,
      mem_univ _⟩
  · conv_lhs => rw [← hji x]
    rw [hψ 1 _ (mem_univ _), hφ _ (mem_image_of_mem _ hx)]
    conv_rhs => rw [← hji x]
    rw [hjinj.extend_apply, comp_apply]

variable {ι' : Type*} {b : ℕ} {τ' : ι' → ℝ × ℂ → ℝ × ℂ} {r' : ι'} {Z' : Set ℂ}
  {f' : ℝ × ℂ → ℝ × ℂ}

/-- **Two layers with unused holes.**  Let the slab of the chart contain the heights from `-7/2`
to `7/2`, and let a tangle meet the layer of slot `1` at height `2` and that of slot `2` at
height `-2` in lines of the two pictures only.  Then the surgery maps of the two layers carry the
tangle to an isotopic one. -/
theorem isIsotopic_of_layers (hA : IsRootPicture a τ r Z f) (hB : IsRootPicture b τ' r' Z' f')
    (Θ : ProductChart) (hΘ : Icc (-(7 / 2) : ℝ) (7 / 2) ⊆ Θ.height '' Ioo 0 1) {n : ℕ}
    {Γ Γ' : Canon.SlabTangle n 0}
    (hfA : ∀ x ∈ Θ.map '' Γ.image, |x.1 - 2| ≤ 95 / 100 →
      slotCoord 1 x.2 ∈ closedBall 1 (21 / 10) ∪ band → slotCoord 1 x.2 ∈ Z)
    (hfB : ∀ x ∈ Θ.map '' Γ.image, |x.1 + 2| ≤ 95 / 100 →
      slotCoord 2 x.2 ∈ closedBall 1 (21 / 10) ∪ band → slotCoord 2 x.2 ∈ Z')
    (hΓ' : ∀ i, Θ.map '' (Γ'.toFun i '' Icc 0 1) =
      extend (slotLayer 1 2)
          (slotLayer 1 2 ∘ f) id ''
        (extend (slotLayer 2 (-2))
            (slotLayer 2 (-2) ∘ f') id ''
          (Θ.map '' (Γ.toFun i '' Icc 0 1)))) :
    Γ'.IsIsotopic Γ := by
  have hL := isCompact_map_image Θ Γ
  obtain ⟨φB, hBs, hBf⟩ := hB.exists_isotopy_layer Θ 2 (-2) hL
    (fun x hx h1 => hfB x hx (by rwa [sub_neg_eq_add] at h1))
  obtain ⟨φA, hAs, hAf⟩ := hA.exists_isotopy_layer Θ 1 2
    (hL.image (φB.contMDiff 1).continuous) (by
      rintro _ ⟨x, hx, rfl⟩ h1
      by_cases hm : x ∈ φB.support
      · obtain ⟨-, hlt⟩ := (hBs (φB.mapsTo_support 1 hm)).1
        linarith [(abs_le.1 h1).1]
      · rw [φB.fixed 1 x hm] at h1 ⊢
        exact hfA x hx h1)
  refine isIsotopic_of_isotopy Θ (φB.trans φA) ?_ (fun x hx => ?_)
    (fun i => (hΓ' i).trans (image_comp _ _ _).symm)
  · rw [SupportedIsotopy.trans_support]
    refine union_subset (hBs.trans ?_) (hAs.trans ?_) <;>
      refine prod_mono (fun t ht => hΘ ⟨?_, ?_⟩) Subset.rfl <;> linarith [ht.1, ht.2]
  · rw [SupportedIsotopy.trans_toFun, hAf _ (mem_image_of_mem _ hx), hBf x hx, comp_apply]

end Clasper.RootedSlab

end
