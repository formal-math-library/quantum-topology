/-
Fundamental quandles of knots carried by homeomorphisms, and completeness of the quandle.
-/
import Canon.Knot.HomeomorphEquivalence
import Canon.Knot.OrientedAmbient
import Canon.Knot.Peripheral.Proofs
import Canon.Knot.Quandle.Proofs.Comparison
import Canon.Knot.Quandle.Proofs.TubePush

/-!
# The fundamental quandle and homeomorphisms of the sphere

The transport of the fundamental quandle by a homeomorphism of the sphere, and the completeness
of the quandle.  How the homeomorphism treats orientations enters only through the hypothesis
that the carried tube preserves orientation.

## Main results

* `Knot.IsOrientedNeighbourhood.isIsomorphic_of_carriesOrientation`
* `Knot.IsOrientedNeighbourhood.isIsomorphic_reversedMirror`
* `Knot.IsOrientedNeighbourhood.orientedAmbientIsotopic_or_reversedMirror`
-/

open Metric Set Topology

noncomputable section

namespace Knot.IsOrientedNeighbourhood

-- keep the instances on `ℂ` of the peripheral theorem
attribute [local instance 2000] NormedField.toNormedCommRing

variable {k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The identity is isotopic to itself. -/
private theorem orientedAmbientIsotopic_of_eq
    {γ γ' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {θ : Circle ≃ₜ Circle}
    (hθ : (θ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle))
    (h : ∀ z, γ z = γ' (θ z)) : OrientedAmbientIsotopic γ γ' :=
  ⟨Homeomorph.refl _, θ, .refl _, hθ, h⟩

/-- A homeomorphism that carries an oriented knot onto another and the neighbourhood of the first
to an orientation-preserving tube gives an isomorphism of the fundamental quandles. -/
theorem isIsomorphic_of_carriesOrientation (h : IsOrientedNeighbourhood k ν)
    (h' : IsOrientedNeighbourhood k' ν')
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hor : PreservesOrientation fun q => g (ν (q.1, (q.2 : ℂ))))
    (hc : CarriesOrientation g k k') (p : neighbourhoodExterior ν)
    (p' : neighbourhoodExterior ν') :
    Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') := by
  obtain ⟨θ, hθ, hgk⟩ := hc
  have h'' := h.isTube.image_openEmbedding g.isOpenEmbedding
  obtain ⟨φ₁, hμ₁, hl₁⟩ := h.isTube.exists_mulEquiv_of_homeomorph h'' g fun _ => rfl
  have hiso : OrientedAmbientIsotopic
      (fun z => g (ν (z, ((0 : closedBall (0 : ℂ) 1) : ℂ))))
      (fun z => ν' (z, ((0 : closedBall (0 : ℂ) 1) : ℂ))) := by
    refine orientedAmbientIsotopic_of_eq hθ fun z => ?_
    change g (ν (z, 0)) = ν' (θ z, 0)
    rw [h.core, h'.core, hgk]
  obtain ⟨φ₂, b, hμ₂, hl₂⟩ := (orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral_proved _ _
    ⟨_, h''⟩ h'.isTame_range _ _ h'' h'.isTube hor h'.preservesOrientation (1, 1) (1, 1)).1.1 hiso
  exact h.isIsomorphic_of_mulEquiv h' p p' (φ₁.trans φ₂) b
    (by rw [MulEquiv.trans_apply, hμ₁]; exact hμ₂)
    (Or.inl (by rw [MulEquiv.trans_apply, hl₁]; exact hl₂))

/-- If the neighbourhood of a knot, carried by `ρ` with its circle reversed, is an
orientation-preserving tube, the fundamental quandles of the knot and of its reversed mirror
image are isomorphic. -/
theorem isIsomorphic_reversedMirror (h : IsOrientedNeighbourhood k ν)
    (ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hor : PreservesOrientation fun q => ρ (ν (q.1⁻¹, (q.2 : ℂ))))
    (h' : IsOrientedNeighbourhood ((ρ ∘ reverseCurve k)) ν') (p : neighbourhoodExterior ν)
    (p' : neighbourhoodExterior ν') :
    Quandle.IsIsomorphic (FundamentalQuandle h' p') (FundamentalQuandle h p) := by
  have h'' := h.isTube.comp_inv_fst.image_openEmbedding ρ.isOpenEmbedding
  obtain ⟨φ₁, hμ₁, hl₁⟩ := h.isTube.exists_mulEquiv_of_homeomorph_reverse h'' ρ fun _ => rfl
  have hiso : OrientedAmbientIsotopic
      (fun z => ν' (z, ((0 : closedBall (0 : ℂ) 1) : ℂ)))
      (fun z => ρ (ν (z⁻¹, ((0 : closedBall (0 : ℂ) 1) : ℂ)))) := by
    refine orientedAmbientIsotopic_of_eq (θ := Homeomorph.refl _) (.refl _) fun z => ?_
    change ν' (z, 0) = ρ (ν (z⁻¹, 0))
    rw [h.core, h'.core]
    rfl
  obtain ⟨φ₂, b, hμ₂, hl₂⟩ := (orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral_proved _ _
    h'.isTame_range ⟨_, h''⟩ _ _ h'.isTube h'' h'.preservesOrientation hor (1, 1) (1, 1)).1.1 hiso
  refine h'.isIsomorphic_of_mulEquiv h p' p (φ₂.trans φ₁.symm) (φ₁.symm b) ?_ (Or.inr ?_)
  · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, hμ₁]
    exact hμ₂
  · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, hl₁, inv_inv]
    exact hl₂

/-- Knots with isomorphic fundamental quandles are ambient isotopic, or the second is to the
reversed mirror image of the first. -/
theorem orientedAmbientIsotopic_or_reversedMirror (h : IsOrientedNeighbourhood k ν)
    (h' : IsOrientedNeighbourhood k' ν') {p : neighbourhoodExterior ν}
    {p' : neighbourhoodExterior ν'}
    (hQ : Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p'))
    (ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hor : PreservesOrientation fun q => ρ (ν (q.1⁻¹, (q.2 : ℂ)))) :
    OrientedAmbientIsotopic k k' ∨ OrientedAmbientIsotopic ((ρ ∘ reverseCurve k)) k' := by
  obtain ⟨φ, hμ, hl | hl⟩ := h.exists_mulEquiv_of_isIsomorphic h' hQ
  · have hiso := (orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral_proved _ _
      h.isTame_range h'.isTame_range _ _ h.isTube h'.isTube h.preservesOrientation
      h'.preservesOrientation (1, 1) (1, 1)).2 φ hμ hl
    rw [show k = fun z => ν (z, 0) from funext fun z => (h.core z).symm,
      show k' = fun z => ν' (z, 0) from funext fun z => (h'.core z).symm]
    exact Or.inl hiso
  · have h'' := h.isTube.comp_inv_fst.image_openEmbedding ρ.isOpenEmbedding
    obtain ⟨φ₁, hμ₁, hl₁⟩ := h.isTube.exists_mulEquiv_of_homeomorph_reverse h'' ρ fun _ => rfl
    have hiso := (orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral_proved _ _
      ⟨_, h''⟩ h'.isTame_range _ _ h'' h'.isTube hor
      h'.preservesOrientation (1, 1) (1, 1)).2 (φ₁.symm.trans φ)
      (by rw [MulEquiv.trans_apply, ← hμ₁, MulEquiv.symm_apply_apply, hμ]) (by
        rw [MulEquiv.trans_apply, ← inv_inv ((IsTube.longitude h'' (1, 1))), ← hl₁, map_inv,
          MulEquiv.symm_apply_apply, map_inv, hl, inv_inv])
    rw [show (ρ ∘ reverseCurve k) = fun z => ρ (ν (z⁻¹, 0)) from
        funext fun z => congrArg ρ (h.core z⁻¹).symm,
      show k' = fun z => ν' (z, 0) from funext fun z => (h'.core z).symm]
    exact Or.inr hiso

end Knot.IsOrientedNeighbourhood
