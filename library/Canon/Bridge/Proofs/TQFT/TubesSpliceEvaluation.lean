/-
Links in two exteriors of several tubes glued along their tori.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Aspherical.TubeComplement
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue
import Canon.Bridge.Proofs.TQFT.TubesSplice

/-!
# Links in two exteriors of several tubes glued along their tori

A link in each of two exteriors of equally many tubes, whose composite is identified with a
closed manifold by maps of the two exteriors: the identification carries the link of the composite
to the stretched links.

## Main results

* `Canon.TubeExterior.tangentMap_image_support_comp`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.TubeExterior

variable {k : ℕ} [Nonempty (Fin k)]
  {W : Bordism (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {σ : Fin k → Circle × ℂ → W.carrier} (g : IsFramedLinkTubes W.orientation σ) {N : Type*}

/-- A map read through the stretching is the map after the stretching. -/
theorem stretchedTubesMap_apply (f : W.carrier → N) (x : (tubesBlowup g).carrier) :
    stretchedTubesMap g f x = f (stretchedTubesMap g id x) := by
  cases x <;> rfl

/-- A diffeomorphism of a closed composite that is given on the two factors carries the link of
the composite to the images of the two links. -/
theorem tangentMap_image_support_comp {T : ExtendedSurface}
    (x : LinkedBordism ExtendedSurface.empty T) (y : LinkedBordism T ExtendedSurface.empty)
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (Ψ : (x.comp y).bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ N)
    {f₁ : x.bordism.carrier → N} {f₂ : y.bordism.carrier → N}
    (h₁ : ∀ w, Ψ ((x.bordism.gluing y.bordism).inl w) = f₁ w)
    (h₂ : ∀ w, Ψ ((x.bordism.gluing y.bordism).inr w) = f₂ w) :
    tangentMap (collarModel 2) (𝓡 3) Ψ '' (x.comp y).link.support =
      tangentMap (collarModel 2) (𝓡 3) f₁ '' x.link.support ∪
        tangentMap (collarModel 2) (𝓡 3) f₂ '' y.link.support := by
  set G := x.bordism.gluing y.bordism
  let il : x.bordism.carrier → (x.comp y).bordism.carrier := G.inl
  let ir : y.bordism.carrier → (x.comp y).bordism.carrier := G.inr
  refine ((congrArg (image _) (FramedLink.support_union (x.linkLeft y) (x.linkRight y)
    (x.disjoint_linkLeft_linkRight _))).trans ?_)
  refine (image_union ..).trans (congrArg₂ (· ∪ ·) ?_ ?_)
  · have hi : ∀ i t, (x.link.band i t).proj ∈ (collarModel 2).interior x.bordism.carrier :=
      fun i t => x.link_subset_interior (x.link.proj_band_mem_image i t)
    refine ((congrArg (image _) (FramedLink.support_mapAt x.link G.inl_injective fun i t =>
      G.isLocalDiffeomorphAt_inl (LinkedBordism.notMem_zeroSections _ (hi i t)).2)).trans
        (image_image ..)).trans (image_congr fun v hv => ?_)
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    exact (tangentMap_comp_at (x.link.band i t) (f := il) (g := Ψ) (Ψ.mdifferentiable (by simp) _)
      ((G.isLocalDiffeomorphAt_inl (LinkedBordism.notMem_zeroSections _ (hi i t)).2
        ).mdifferentiableAt (by simp))).symm.trans
      (congrArg (fun φ => tangentMap (collarModel 2) (𝓡 3) φ (x.link.band i t)) (funext h₁))
  · have hi : ∀ i t, (y.link.band i t).proj ∈ (collarModel 2).interior y.bordism.carrier :=
      fun i t => y.link_subset_interior (y.link.proj_band_mem_image i t)
    refine ((congrArg (image _) (FramedLink.support_mapAt y.link G.inr_injective fun i t =>
      G.isLocalDiffeomorphAt_inr (LinkedBordism.notMem_zeroSections _ (hi i t)).1)).trans
        (image_image ..)).trans (image_congr fun v hv => ?_)
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    exact (tangentMap_comp_at (y.link.band i t) (f := ir) (g := Ψ) (Ψ.mdifferentiable (by simp) _)
      ((G.isLocalDiffeomorphAt_inr (LinkedBordism.notMem_zeroSections _ (hi i t)).1
        ).mdifferentiableAt (by simp))).symm.trans
      (congrArg (fun φ => tangentMap (collarModel 2) (𝓡 3) φ (y.link.band i t)) (funext h₂))

end Canon.TubeExterior

end
