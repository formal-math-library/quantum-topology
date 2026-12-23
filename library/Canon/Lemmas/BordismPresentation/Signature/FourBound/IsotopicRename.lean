/-
Renaming the end of a filling by a diffeomorphism isotopic to the identity.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Isotopic renamings of the end

A diffeomorphism of the end which is the identity below some height extends to the filling, so
renaming the end by a diffeomorphism isotopic to the identity gives an isomorphic filling.

## Main results

* `BordismPresentation.Signature.Filling.exists_endDiffeomorph`: the extension.
* `BordismPresentation.Signature.Filling.nonempty_iso_map_of_isotopy`: the renaming.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismPresentation.Signature.Filling

open BordismB

variable {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier]

/-- A diffeomorphism of the line times `Y` fixed below a height, applied in the end. -/
theorem exists_endDiffeomorph (A : Filling Y)
    (Θ : (ℝ × Y.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y.carrier))
    (hΘo : (Manifold.lineOrientation.prod Y.orientation).Preserves
      (Manifold.lineOrientation.prod Y.orientation) Θ)
    {q : ℝ} (hΘ : ∀ p, p.1 ≤ q → Θ p = p) :
    ∃ J : A.carrier ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ A.carrier, A.orientation.Preserves A.orientation J ∧
      ∀ p, J (A.endMap p) = A.endMap (Θ p) := by
  classical
  let J : (ℝ × Y.carrier → ℝ × Y.carrier) → A.carrier → A.carrier := fun φ =>
    extend A.endMap (A.endMap ∘ φ) id
  have hJ : ∀ φ p, J φ (A.endMap p) = A.endMap (φ p) := fun φ p =>
    A.injective_endMap.extend_apply _ _ p
  have hnear : ∀ φ : ℝ × Y.carrier → ℝ × Y.carrier, (∀ p, p.1 ≤ q → φ p = p) →
      ∀ x ∉ range A.endMap, ∀ᶠ z in 𝓝 x, J φ z = z := fun φ hφ x hx => by
    obtain ⟨s, hs, hxs, hst⟩ := A.exists_core_nhd hx q
    filter_upwards [hs.mem_nhds hxs] with z hz
    by_cases hzr : z ∈ range A.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := hzr
      rw [hJ, hφ _ (hst t y hz).le]
    · exact extend_apply' _ _ _ fun ⟨p, hp⟩ => hzr ⟨p, hp⟩
  have hsymm : ∀ p, p.1 ≤ q → Θ.symm p = p := fun p hp => by
    conv_lhs => rw [← hΘ p hp, Θ.symm_apply_apply]
  have hsmooth : ∀ φ : ℝ × Y.carrier → ℝ × Y.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ φ → (∀ p, p.1 ≤ q → φ p = p) →
      ContMDiff (𝓡 4) (𝓡 4) ∞ (J φ) := fun φ hs hφ x => by
    by_cases hx : x ∈ range A.endMap
    · refine ContMDiffAt.congr_of_eventuallyEq (f := fun z => A.endMap (φ (A.coord z)))
        ((A.isLocalDiffeomorph_endMap.contMDiff.comp hs).contMDiffAt.comp x
          (A.contMDiffAt_coord hx)) ?_
      filter_upwards [A.isOpenEmbedding_endMap.isOpen_range.mem_nhds hx] with z hz
      obtain ⟨p, rfl⟩ := hz
      rw [hJ, coord_endMap]
    · exact contMDiffAt_id.congr_of_eventuallyEq (hnear φ hφ x hx)
  have hinv : ∀ φ φ' : ℝ × Y.carrier → ℝ × Y.carrier, (∀ p, φ' (φ p) = p) →
      ∀ x, J φ' (J φ x) = x := fun φ φ' h x => by
    by_cases hx : x ∈ range A.endMap
    · obtain ⟨p, rfl⟩ := hx
      rw [hJ, hJ, h]
    · have h' : ∀ χ, J χ x = x := fun χ => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, hp⟩
      rw [h', h']
  refine ⟨⟨⟨J Θ, J Θ.symm, hinv _ _ Θ.symm_apply_apply, hinv _ _ Θ.apply_symm_apply⟩,
    hsmooth Θ Θ.contMDiff hΘ, hsmooth Θ.symm Θ.symm.contMDiff hsymm⟩, fun x => ?_, fun p => hJ _ p⟩
  by_cases hx : x ∈ range A.endMap
  · obtain ⟨p, rfl⟩ := hx
    refine Manifold.Orientation.PreservesAt.of_comp_right (A.preserves_endMap p) ?_
      ((hsmooth Θ Θ.contMDiff hΘ _).mdifferentiableAt (by simp))
      ((A.isLocalDiffeomorph_endMap.contMDiff p).mdifferentiableAt (by simp))
    exact ((A.preserves_endMap _).comp (hΘo p)
      ((A.isLocalDiffeomorph_endMap.contMDiff _).mdifferentiableAt (by simp))
      ((Θ.contMDiff p).mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (hJ _ z).symm)
  · exact (A.orientation.preservesAt_id x).congr_of_eventuallyEq
      ((hnear Θ hΘ x hx).mono fun z hz => hz.symm)

/-- Renaming the end by the last of an isotopy of the identity gives an isomorphic filling. -/
theorem nonempty_iso_map_of_isotopy (A : Filling Y)
    (Φ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y.carrier => Φ p.1 p.2)
    (hΦs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y.carrier => (Φ p.1).symm p.2)
    (h0 : ∀ y, Φ 0 y = y) (he : Y.orientation.Preserves Y.orientation (Φ 1)) :
    Nonempty (Iso A (A.map (Φ 1) he)) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y.carrier => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  let Θ : (ℝ × Y.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y.carrier) :=
    { toFun := fun p => (p.1, (Φ (Real.smoothTransition p.1)).symm p.2)
      invFun := fun p => (p.1, Φ (Real.smoothTransition p.1) p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := contMDiff_fst.prodMk (hΦs.comp (hs.prodMk contMDiff_snd))
      contMDiff_invFun := contMDiff_fst.prodMk (hΦ.comp (hs.prodMk contMDiff_snd)) }
  have hlow : ∀ p : ℝ × Y.carrier, p.1 ≤ 0 → Θ p = p := fun p hp => by
    refine Prod.ext rfl ?_
    show (Φ (Real.smoothTransition p.1)).symm p.2 = p.2
    rw [Real.smoothTransition.zero_of_nonpos hp]
    conv_lhs => rw [← h0 p.2, Diffeomorph.symm_apply_apply]
  have hΘo : (Manifold.lineOrientation.prod Y.orientation).Preserves
      (Manifold.lineOrientation.prod Y.orientation) Θ := fun p => by
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (U := range fun s : ℝ => (s, p.2)) (isPreconnected_range (by fun_prop))
      (fun z _ => Θ.isLocalDiffeomorph z) (mem_range_self (-1 : ℝ)) ?_ (mem_range_self p.1)
    refine ((Manifold.lineOrientation.prod Y.orientation).preservesAt_id
      ((-1 : ℝ), p.2)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show ((-1 : ℝ), p.2).1 < 0 by norm_num)] with z hz using (hlow z (le_of_lt hz)).symm
  obtain ⟨J, hJo, hJ⟩ := A.exists_endDiffeomorph Θ hΘo hlow
  refine ⟨⟨J, hJo, 1, 0, fun t y ht => ?_⟩⟩
  show J (A.endMap (t, y)) = (A.map (Φ 1) he).endMap (t + 0, y)
  rw [hJ, map_endMap, add_zero]
  show A.endMap (t, (Φ (Real.smoothTransition t)).symm y) = _
  rw [Real.smoothTransition.one_of_one_le ht.le]

end BordismPresentation.Signature.Filling

end
