/-
Cocones on disks read on the tame planes of a connected surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Comparisons
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskShrink
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothStraightening

/-!
# Cocones on disks read on the tame planes of a connected surface

Over a connected surface every cocone on tame planes is read from a cocone on disks.  So a map
from tame planes to the discs of a topological surface which is an equivalence on paths carries a
universal cocone on disks to factorization homology, without any developing map.

## Main definitions

* `FactorizationHomology.Bridge.surfaceSmoothDiscCocone`: the cocone on discs.
* `FactorizationHomology.Bridge.surfaceSmoothComparison`: its operations at tame planes.

## Main results

* `FactorizationHomology.Bridge.exists_iso_cocone_smooth`
* `FactorizationHomology.Bridge.isFactorizationHomology_surfaceSmoothDiscCocone`
-/

open CategoryTheory Limits MonoidalCategory
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w u uM

open DiskFunctor

variable (M : Surface.{u} false) [BoundarylessManifold M.corners M]

/-- In a connected surface some plane has every family of planes joined to planes inside it. -/
theorem exists_generating_plane [ConnectedSpace M] :
    ∃ e₁ : TamePlanes M 1, ∀ (r : ℕ) (y : TamePlanes M r), ∃ c : Canon.DiscConfiguration r 1,
      Joined ((DiscSystem.smooth M).pre c e₁) y := by
  have hint := manifoldInterior_eq_univ M
  let φ := DiscSystem.smoothMap M
  have := Canon.pathConnectedSpace_discEmbeddings hint (surfaceOrientation M) 1
  obtain ⟨e⟩ := (inferInstance : PathConnectedSpace
    (Canon.DiscEmbeddings (surfaceOrientation M) 1)).nonempty
  refine ⟨((FundamentalGroupoid.map (φ.toMap 1)).objPreimage ⟨e⟩).as, fun r y => ?_⟩
  obtain ⟨c, -⟩ := exists_target_eq (fun _ : Fin r => (0 : Fin 1))
  refine ⟨c, ?_⟩
  have := Canon.pathConnectedSpace_discEmbeddings hint (surfaceOrientation M) r
  obtain ⟨q⟩ := Path.Homotopic.Quotient.mk_surjective
    ((FundamentalGroupoid.map (φ.toMap r)).preimage
      (X := ⟨(DiscSystem.smooth M).pre c
        ((FundamentalGroupoid.map (φ.toMap 1)).objPreimage ⟨e⟩).as⟩)
      (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)))
  exact ⟨q⟩

variable {M} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} (Surface.continuous_comp.{u} false) (Surface.IsDiskUnion false)}
  {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [Canon.BalancedBraided A.carrier] {L : F.LinearStructure k}
  {Q : PlaneProducts F unionModel.{u} A.carrier} (hQ : Q.IsUniversal L) (hl : Q.Laws)

variable (M) in
/-- Every cocone on the tame planes of a connected surface is read from one on disks. -/
theorem exists_iso_cocone_smooth [ConnectedSpace M]
    (E : Canon.PresentableLinearCategory.{w, w, w + 1} k)
    (σ : DiscSystem.Cocone (DiscSystem.smooth M) A.carrier E.carrier k) :
    ∃ (G : F.PathCocone M E.carrier) (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)),
      Nonempty (PlaneProducts.cocone (smoothUnionModel M) hQ hl G hG ≅ σ) :=
  let ⟨e₁, hgen⟩ := exists_generating_plane M
  PlaneProducts.exists_iso_cocone hQ hl (tameness_smooth M) (diskShrinkSystem F M)
    unionModel_covers e₁ hgen σ

variable {S' : Type uM} [TopologicalSpace S'] {o : Canon.SurfaceOrientation S'}
  (φ : DiscSystem.Map (DiscSystem.smooth M) (DiscSystem.disc o))
  [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]
  {D : Canon.PresentableLinearCategory.{w, w, w + 1} k} (G : F.PathCocone M D.carrier)

/-- A cocone on disks over a surface, read on tame planes and carried to the discs. -/
def surfaceSmoothDiscCocone (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)) :
    Canon.DiscCocone k A.carrier D.carrier o :=
  (DiscSystem.discEquivalence o).functor.obj
    (DiscSystem.Cocone.extend φ (PlaneProducts.cocone (smoothUnionModel M) hQ hl G hG))

/-- The operations at tame planes are those of the cocone. -/
def surfaceSmoothComparison (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f)) :
    DiscSystem.Comparison (Q.ops (smoothUnionModel M) G)
      (⟨(surfaceSmoothDiscCocone hQ hl φ G hG).relabel,
        (surfaceSmoothDiscCocone hQ hl φ G hG).fuse,
        (surfaceSmoothDiscCocone hQ hl φ G hG).unit⟩ :
        DiscSystem.Ops (S := DiscSystem.disc o) (surfaceSmoothDiscCocone hQ hl φ G hG).value)
      φ (𝟭 _) :=
  (Q.ops (smoothUnionModel M) G).extendComparison φ

/-- A universal cocone on disks over a connected surface gives factorization homology. -/
theorem isFactorizationHomology_surfaceSmoothDiscCocone [ConnectedSpace M]
    (hU : L.IsUniversal G) :
    (surfaceSmoothDiscCocone hQ hl φ G hU.isLinearLeg).IsFactorizationHomology := by
  unfold surfaceSmoothDiscCocone
  exact PlaneProducts.isFactorizationHomology_extend (R := smoothUnionModel M) (hQ := hQ)
    (hl := hl) (φ := φ) hU (straightening_smooth)
    (diskShrinkSystem F M) unionModel_covers (exists_iso_cocone_smooth M hQ hl)

end FactorizationHomology.Bridge

end
