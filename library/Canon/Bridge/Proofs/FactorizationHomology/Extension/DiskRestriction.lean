/-
The restriction to disks of the extension to surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.RestrictToMap
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Surfaces
import Canon.FactorizationHomology.SurfaceHomology

/-!
# The extension on disks

* `mem_disks_vertexMember`: the members of a simplex of surfaces over the disks are unions of
  disks.
* `restrict_toUnderlying_eq`: the map of prescribed values restricts to a map on disks whose
  triangles are those of the functor on disks.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor DiskFunctor LinearStructure

/-- The disks among the surfaces. -/
abbrev disksInSurfaces :
    (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}).Subcomplex :=
  (Disk2Op.{w + 1} false false).preimage (underlying (Mfld2Op.{w + 1} false).2).ι

/-- The members of a simplex over the disks are unions of disks. -/
theorem mem_disks_vertexMember {n : ℕ} (σ : (disksInSurfaces.{w} : SSet.{w + 2}) _⦋n⦌)
    (i : ULift.{w + 1} (Fin (n + 1))) :
    Surface.IsDiskUnion false
      ((isUnarySimplex_simplexFunctor (U := Surface.forget.{w + 1} false)
        (hC := Surface.continuous_comp.{w + 1} false)
          (disksInSurfaces.ι.app (op ⦋n⦌) σ)).vertexMember ⟨i⟩) :=
  σ.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.down) _

variable {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false) (Surface.continuous_comp false)
    (Surface.IsDiskUnion false)} {L : F.LinearStructure k}

/-- The map of prescribed values restricts to a map on the disks whose triangles are those of
the functor on disks. -/
theorem restrict_toUnderlying_eq (hF : F.IsStrictId)
    (pick : ∀ M, L.Pick IsLargeSurface.{w + 1, w} M)
    (hpick : ∀ M : {M : Surface.{w + 1} false // M.IsDiskUnion false},
      pick M.1 = Pick.taut M (not_isLargeSurface_of_isDiskUnion M.2))
    (A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k)
    (hA : ∀ σ : (disksInSurfaces.{w} : SSet.{w + 2}) _⦋2⦌,
      imageTri ((Disk2Op.{w + 1} false false).fromPreimage _ ≫ A) σ (i := 0) (j := 1) (l := 2)
          (by decide) (by decide) =
        sideTriangle (D := ⟨_, mem_disks_vertexMember σ ⟨0⟩⟩)
          (D' := ⟨_, mem_disks_vertexMember σ ⟨1⟩⟩)
          (Pick.taut (L := L) (Large := IsLargeSurface.{w + 1, w})
            ⟨_, mem_disks_vertexMember σ ⟨2⟩⟩ (not_isLargeSurface_of_isDiskUnion
              (mem_disks_vertexMember σ ⟨2⟩)))
          ((isUnarySimplex_simplexFunctor (disksInSurfaces.ι.app (op ⦋2⦌) σ)).triangleClass
            (show (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ from (show (0 : Fin 3) ≤ 1 by decide))
            (show (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ from (show (1 : Fin 3) ≤ 2 by decide)))) :
    disksInSurfaces.ι ≫
        (linearData (fun {_ _} => isLargeSurface_of_hom) pick).toUnderlying
            (Surface.forget.{w + 1} false) ≫
          (underlying (PrOp.proj k)).ι =
      (Disk2Op.{w + 1} false false).fromPreimage _ ≫ A := by
  refine (congrArg (disksInSurfaces.ι ≫ ·) (LinearData.toUnderlying_ι _)).trans ?_
  refine LinearData.comp_toPrOp_eq _ _ _ fun σ => ?_
  refine Eq.trans ?_ (hA σ).symm
  exact tri_simplexData_linearData (fun {_ _} => isLargeSurface_of_hom) pick hF
    (fun D => not_isLargeSurface_of_isDiskUnion D.2) hpick
    (isUnarySimplex_simplexFunctor (disksInSurfaces.ι.app (op ⦋2⦌) σ)) _ _
    (mem_disks_vertexMember σ ⟨0⟩) (mem_disks_vertexMember σ ⟨1⟩) (mem_disks_vertexMember σ ⟨2⟩)

end FactorizationHomology.Bridge

end
