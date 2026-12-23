/-
The homeomorphisms of equivalent defect cobordisms.
-/
import Canon.DefectTQFT.RTDefect.Theory
import Canon.DefectTQFT.Proofs.RTDefect.RealisedOrientation.Realisations
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# Equivalent defect cobordisms have homeomorphic manifolds

An isomorphism of the decorated bordisms relative to their ends, read in the two triangulations,
is a homeomorphism of the manifolds that fixes the ends, keeps the labels and has in every
component a point at which it preserves orientation.

## Main definitions

* `FieldTheoryResults.RTDefect.bordismHomeomorph`: the homeomorphism of an isomorphism of complexes.

## Main results

* `FieldTheoryResults.RTDefect.exists_iso_of_isEquivalent`: the isomorphism of equivalent cobordisms, its
  homeomorphism fixes both ends.
* `FieldTheoryResults.RTDefect.exists_preservesAt_bordismHomeomorph`: the orientations.
-/

open scoped Manifold ContDiff
open BordismB DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u}

/-- An isomorphism that is the identity on marked simplices carries one marked point to the
other. -/
theorem iso_markedPoint {P : StratifiedComplex L c'} {Q Q' : StratifiedComplex L c}
    {f f' : ℕ → ℕ} (e : Iso Q Q') (he : e.Fixes P.faces f f') (hf : Set.InjOn f P.vertices)
    (hs : ∀ s ∈ P.faces, s.image f ∈ Q.faces) (hf' : Set.InjOn f' P.vertices)
    (hs' : ∀ s ∈ P.faces, s.image f' ∈ Q'.faces) (z : P.Space) :
    e.toHomeomorph (markedPoint hf hs z) = markedPoint hf' hs' z := by
  have h : ∀ g : ℕ → ℕ, markPoint g (P.support z.1) z.1 = markPoint g P.vertexFinset z.1 :=
    fun g => funext fun p => Finset.sum_subset
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) fun v hv hv' =>
        eq_zero_of_support_subset z subset_rfl fun hvs =>
          hv' (Finset.mem_filter.2 ⟨hvs, (Finset.mem_filter.1 hv).2⟩)
  obtain ⟨x, hx, hx'⟩ := he _ z.2.2.2.1 z.1 z.2.1
    (sum_eq_one P z (Finset.filter_subset _ _) subset_rfl)
  obtain rfl : x = markedPoint hf hs z := Subtype.ext (hx.trans (h f))
  exact Subtype.ext (hx'.trans (h f'))

variable {D : DefectData.{u} 3} {S S' : DefectSurface D}

/-- The homeomorphism of the manifolds of two defect cobordisms that an isomorphism of their
complexes gives. -/
def bordismHomeomorph (M M' : DefectCobordism S S')
    (e : Iso M.shape.complex M'.shape.complex) :
    M.toExtendedBordismB.toBordismB.carrier ≃ₜ M'.toExtendedBordismB.toBordismB.carrier :=
  (bordismSpace M).symm.trans (e.toHomeomorph.trans (bordismSpace M'))

variable (M M' : DefectCobordism S S')

/-- The homeomorphism of an isomorphism read on the spaces of the complexes. -/
theorem bordismHomeomorph_bordismSpace (e : Iso M.shape.complex M'.shape.complex)
    (z : M.shape.complex.Space) :
    bordismHomeomorph M M' e (bordismSpace M z) = bordismSpace M' (e.toHomeomorph z) := by
  simp [bordismHomeomorph]

/-- The homeomorphism of an isomorphism keeps the labels. -/
theorem labelAt_bordismHomeomorph (e : Iso M.shape.complex M'.shape.complex)
    (x : M.toExtendedBordismB.toBordismB.carrier) :
    M'.shape.complex.labelAt ((bordismSpace M').symm (bordismHomeomorph M M' e x)) =
      M.shape.complex.labelAt ((bordismSpace M).symm x) := by
  simp only [bordismHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  exact e.labelAt_eq _

/-- An isomorphism relative to the ends gives a homeomorphism that fixes the incoming end. -/
theorem bordismHomeomorph_inEnd {e : Iso M.shape.complex M'.shape.complex}
    (he : e.Fixes S.shape.complex.faces M.shape.inMap M'.shape.inMap)
    (y : S.toExtendedSurface.surface.carrier) :
    bordismHomeomorph M M' e (M.toExtendedBordismB.toBordismB.inEnd y) =
      M'.toExtendedBordismB.toBordismB.inEnd y := by
  obtain ⟨z, rfl⟩ := (surfaceSpace S).surjective y
  rw [← bordismSpace_inPoint, bordismHomeomorph_bordismSpace, ← bordismSpace_inPoint]
  exact congrArg _ (iso_markedPoint e he _ _ _ _ z)

/-- An isomorphism relative to the ends gives a homeomorphism that fixes the outgoing end. -/
theorem bordismHomeomorph_outEnd {e : Iso M.shape.complex M'.shape.complex}
    (he : e.Fixes S'.shape.complex.faces M.shape.outMap M'.shape.outMap)
    (y : S'.toExtendedSurface.surface.carrier) :
    bordismHomeomorph M M' e (M.toExtendedBordismB.toBordismB.outEnd y) =
      M'.toExtendedBordismB.toBordismB.outEnd y := by
  obtain ⟨z, rfl⟩ := (surfaceSpace S').surjective y
  rw [← bordismSpace_outPoint, bordismHomeomorph_bordismSpace, ← bordismSpace_outPoint]
  exact congrArg _ (iso_markedPoint e he _ _ _ _ z)

/-- The homeomorphism of an isomorphism has in every component an interior point at which it is
differentiable and preserves orientation. -/
theorem exists_preservesAt_bordismHomeomorph (e : Iso M.shape.complex M'.shape.complex)
    (x₀ : M.toExtendedBordismB.toBordismB.carrier) :
    ∃ y ∈ connectedComponent x₀, (𝓡∂ (2 + 1)).IsInteriorPoint y ∧
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (bordismHomeomorph M M' e) y ∧
      M.toExtendedBordismB.toBordismB.orientation.PreservesAt
        M'.toExtendedBordismB.toBordismB.orientation (bordismHomeomorph M M' e) y :=
  exists_preservesAt_of_iso (by simp) M.isRealisation M'.isRealisation e _
    (fun z x y hx hy => by
      rw [← realise_eq M.isRealisation z x hx, ← realise_eq M'.isRealisation _ y hy]
      exact bordismHomeomorph_bordismSpace M M' e z) x₀

variable {M M'}

/-- Equivalent defect cobordisms have one weight and isomorphic complexes, by an isomorphism
whose homeomorphism fixes the two ends point by point. -/
theorem exists_iso_of_isEquivalent (h : M.IsEquivalent M') :
    M.toExtendedBordismB.weight = M'.toExtendedBordismB.weight ∧
      ∃ e : Iso M.shape.complex M'.shape.complex,
        (∀ y, bordismHomeomorph M M' e (M.toExtendedBordismB.toBordismB.inEnd y) =
          M'.toExtendedBordismB.toBordismB.inEnd y) ∧
        ∀ y, bordismHomeomorph M M' e (M.toExtendedBordismB.toBordismB.outEnd y) =
          M'.toExtendedBordismB.toBordismB.outEnd y := by
  obtain ⟨e, hi, ho⟩ := DefectBordism.equivalent_iff_isoRelEnds.1 h.1
  exact ⟨h.2, e, bordismHomeomorph_inEnd M M' hi, bordismHomeomorph_outEnd M M' ho⟩

end FieldTheoryResults.RTDefect

end
