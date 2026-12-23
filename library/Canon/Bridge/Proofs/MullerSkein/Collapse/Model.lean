/-
A marked surface with boundary edges as a marked surface of the other part of the library with an interval
collapse.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Skein.IntervalCollapse.Edges
import Canon.Lemmas.Skein.MarkedInclusion.Diffeomorph
import Canon.Lemmas.Skein.MullerTransport.SmallCopy
import Canon.Lemmas.Skein.MullerTransport.Triangulation
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# The model of a marked surface with boundary edges

A marked surface with boundary edges in any universe has a copy with boundary edges in the lowest
universe. The edges of the copy collapse to finitely many points, which mark a surface of the
other part of the library, and a triangulation of the complement of the edges has a copy with the same sides.

## Main results

* `Skein.BoundaryEdgeSurface.exists_preimage`: the boundary edges of the copy;
* `Canon.MarkedSurface.exists_collapse_model`: the marked surface, the collapse and the
  triangulation.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.BoundaryEdgeSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}
  {S₀ : Type*} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀]
  [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]

/-- An orientation-preserving diffeomorphism onto a marked surface with boundary edges makes its
source one, with the preimages of the edges. -/
theorem exists_preimage (MS : BoundaryEdgeSurface S A) {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
    (Φ : S₀ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (ho : o₀.Preserves MS.orientation Φ) :
    ∃ MS₀ : BoundaryEdgeSurface S₀ ((Φ ⁻¹' ·) '' A), MS₀.orientation = o₀ := by
  classical
  have hsurj : ∀ b : ↥((Φ ⁻¹' ·) '' A), ∃ a : A, Φ ⁻¹' (a : Set S) = b := fun b => by
    obtain ⟨a, ha, hab⟩ := b.2
    exact ⟨⟨a, ha⟩, hab⟩
  choose a ha using hsurj
  refine ⟨{ orientation := o₀
            finite := MS.finite.image _
            param := fun b t => Φ.symm (MS.param (a b) t)
            range_param := fun b => ?_
            isOrientedEmbedding_param := fun b => ?_
            pairwiseDisjoint := ?_ }, rfl⟩
  · rw [← ha b, ← MS.range_param (a b)]
    ext x
    exact ⟨fun ⟨t, ht⟩ => ⟨t, by rw [← ht]; exact (Φ.apply_symm_apply _).symm⟩,
      fun ⟨t, ht⟩ => ⟨t, by simp [ht]⟩⟩
  · obtain ⟨ψ, ⟨hψs, hψo, hψi, hψb⟩, hψp⟩ := MS.isOrientedEmbedding_param (a b)
    refine ⟨Φ.symm ∘ ψ, ⟨Φ.symm.contMDiff.comp hψs,
      ho.diffeomorph_symm.comp hψo (Φ.symm.contMDiff.mdifferentiable (by simp))
        (hψs.mdifferentiable (by simp)), fun x hx y hy h => hψi hx hy (Φ.symm.injective h),
      fun x => ?_⟩, fun t => congrArg Φ.symm (hψp t)⟩
    rw [← hψb x, ← Φ.symm.isLocalDiffeomorph.preimage_boundary (by simp)]
    rfl
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    exact (MS.pairwiseDisjoint hc hd fun h => hne (by rw [h])).preimage _

end Skein.BoundaryEdgeSurface

namespace Canon.MarkedSurface

open _root_.Skein

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- The model of a marked surface with boundary edges: a marked surface of the other part of the library, a
diffeomorphism, the preimage of the complement of the edges with a copy of a triangulation, and a
collapse of the edges to the marked points, one in each edge. -/
theorem exists_collapse_model (MS : BoundaryEdgeSurface S A) {U : TopologicalSpace.Opens S}
    (hU : (U : Set S)ᶜ = ⋃₀ A) {F E : Type*} (T : _root_.Surface.IdealTriangulation U F E) :
    ∃ (M : MarkedSurface) (V : TopologicalSpace.Opens M.carrier)
      (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (A₀ : Set (Set M.carrier))
      (MS₀ : BoundaryEdgeSurface M.carrier A₀) (Φc : ℝ → M.carrier → M.carrier)
      (T₀ : _root_.Surface.IdealTriangulation V F E),
      MS₀.orientation = _root_.Manifold.Orientation.ofOther M.orientation ∧
      MS₀.orientation.Preserves MS.orientation Φ ∧ Φ '' V = U ∧
      (V : Set M.carrier)ᶜ = ⋃₀ A₀ ∧
      IsMarkedInclusion MS₀.orientation MS.orientation (V : Set M.carrier)ᶜ (U : Set S)ᶜ Φ ∧
      IsMarkedInclusion MS.orientation MS₀.orientation (U : Set S)ᶜ (V : Set M.carrier)ᶜ Φ.symm ∧
      T₀.side = T.side ∧ (∀ f x, Φ (T₀.faceMap f x) = T.faceMap f x) ∧
      IsIntervalCollapse MS₀.orientation (V : Set M.carrier)ᶜ (M.marked : Set M.carrier) Φc ∧
      M.BoundaryMarked ∧ (∀ a ∈ A₀, ∃! p, p ∈ M.marked ∧ p ∈ a) ∧
      (A.Nontrivial → ∃ p ∈ M.marked, ∃ p' ∈ M.marked, p ≠ p') := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  obtain ⟨S₀, _, _, _, _, _, _, o₀, Φ, ho, -⟩ := exists_smallCopy MS.orientation
  obtain ⟨MS₀, rfl⟩ := MS.exists_preimage Φ ho
  obtain ⟨P₀, Φc, hc, huniq⟩ := MS₀.exists_isIntervalCollapse
  let V : TopologicalSpace.Opens S₀ := ⟨Φ ⁻¹' U, U.isOpen.preimage Φ.continuous⟩
  have hVc : (V : Set S₀)ᶜ = ⋃₀ ((Φ ⁻¹' ·) '' A) := by
    show (Φ ⁻¹' (U : Set S))ᶜ = _
    rw [← preimage_compl, hU, sUnion_image, sUnion_eq_biUnion, preimage_iUnion₂]
  have himg : Φ '' V = U := image_preimage_eq _ Φ.surjective
  have hcompl : Φ '' (V : Set S₀)ᶜ = (U : Set S)ᶜ := by
    show Φ '' (Φ ⁻¹' (U : Set S))ᶜ = _
    rw [← preimage_compl]
    exact image_preimage_eq _ Φ.surjective
  have hinv : IsMarkedInclusion MS.orientation MS₀.orientation (U : Set S)ᶜ (V : Set S₀)ᶜ Φ.symm :=
    by
    have h := IsMarkedInclusion.of_diffeomorph Φ.symm ho.diffeomorph_symm
      (U : Set S)ᶜ
    rwa [← hcompl, Φ.symm_image_image, hcompl] at h
  obtain ⟨T₀, hside, hface⟩ := MullerSkein.exists_idealTriangulation_preimage Φ ho himg T
  refine ⟨⟨S₀, MS₀.orientation.toOther, P₀⟩, V, Φ, _, MS₀, Φc, T₀,
    (_root_.Manifold.Orientation.ofOther_toOther _).symm, ho, himg, hVc,
    hcompl ▸ IsMarkedInclusion.of_diffeomorph Φ ho _, hinv, hside, hface,
    hVc.symm ▸ hc, fun p hp => hc.subset_boundary (hc.subset hp), huniq, ?_⟩
  rintro ⟨a, ha, b, hb, hab⟩
  have hne : Φ ⁻¹' a ≠ Φ ⁻¹' b := fun h => hab (Φ.surjective.preimage_injective h)
  obtain ⟨p, ⟨hp, hpa⟩, -⟩ := huniq _ ⟨a, ha, rfl⟩
  obtain ⟨q, ⟨hq, hqb⟩, -⟩ := huniq _ ⟨b, hb, rfl⟩
  exact ⟨p, hp, q, hq, fun h =>
    (MS₀.pairwiseDisjoint ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hne).notMem_of_mem_left hpa (h ▸ hqb)⟩

end Canon.MarkedSurface

end
