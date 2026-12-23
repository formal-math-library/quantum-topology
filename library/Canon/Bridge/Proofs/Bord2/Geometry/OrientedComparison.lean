/-
The comparison of disjoint unions of points with disjoint unions of manifolds of points.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.OrientedImage
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelSquare
import Canon.Bridge.Proofs.Bord2.Geometry.TensorNatural
import Canon.Bridge.Proofs.Bord2.Geometry.TightCoherence

/-!
# The comparison of tensor products of the two oriented models

The identifications `tightUnion` of points and the maps `slabUnion` of slabs are a natural family
of squares between the two disjoint unions, and the empty manifold is the manifold of no points.

## Main definitions

* `Bridge.Bord2.orientedChi`: the natural family of squares.
* `Bridge.Bord2.orientedComparison`: the comparison of tensor products and units.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon Canon.Bridge BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

section Cells

variable {a b a' b' : CobBicat 0} {f g : a ⟶ b}

/-- Two mapping cylinders onto a 1-morphism marked by a mapping cylinder are equal. -/
theorem isDiffeoCell_eq_of_marked [mg : (companions 0).Marked g] [hg : IsDiffeoCell mg.iso.hom]
    (η θ : f ⟶ g) [IsDiffeoCell η] [IsDiffeoCell θ] : η = θ :=
  (cancel_mono mg.iso.hom).1
    (@isDiffeoCell_eq _ _ _ mg.tight _ _ (isDiffeoCell_comp η mg.iso.hom)
      (isDiffeoCell_comp θ mg.iso.hom))

/-- A disjoint union of mapping cylinders is a mapping cylinder. -/
theorem isDiffeoCell_sum {c d : CobBicat 0} {f' g' : c ⟶ d} (η : f ⟶ g) (θ : f' ⟶ g')
    [hη : IsDiffeoCell η] [hθ : IsDiffeoCell θ] :
    IsDiffeoCell (f := homSum f f') (g := homSum g g') (Class.sum η θ) := by
  obtain ⟨p, rfl⟩ := hη.out
  obtain ⟨q, rfl⟩ := hθ.out
  exact ⟨p.sum q, Class.sum_ofDiffeo p q⟩

/-- The marking of a disjoint union is a mapping cylinder when those of the summands are. -/
theorem isDiffeoCell_iso_sum {c d : CobBicat 0} (f : a ⟶ b) (f' : c ⟶ d)
    [mf : (companions 0).Marked f] [mf' : (companions 0).Marked f'] [hf : IsDiffeoCell mf.iso.hom]
    [hf' : IsDiffeoCell mf'.iso.hom] :
    IsDiffeoCell (@Companions.Marked.iso _ _ (companions 0) _ _ (homSum f f')
      (@TensorCompanions.markedTensor _ _ (tensorCompanions 0) _ _ _ _ f f' mf mf')).hom :=
  @isDiffeoCell_comp _ _ _ _ _
    (Class.sum mf.iso.hom mf'.iso.hom :
      homSum f f' ⟶ homSum (companion mf.tight) (companion mf'.tight))
    (companionSum mf.tight mf'.tight).hom (isDiffeoCell_sum _ _ (hη := hf) (hθ := hf')) (isDiffeoCell_mapCyl _)

end Cells

variable {X Y : BordismPoints ℤˣ}

/-- An identification of Moore bordisms goes to a mapping cylinder. -/
theorem isDiffeoCell_map₂_eqToHom {M N : X ⟶ Y} (h : M = N) :
    IsDiffeoCell (show slabHom M ⟶ slabHom N from orientedSquareClass (eqToHom h)) := by
  obtain ⟨p, hp⟩ := exists_ofDiffeo_eqToHom h
  exact ⟨p, hp⟩

/-- The law of the comparison squares at an identity: both sides are mapping cylinders. -/
theorem slabUnion_naturality_id (a b : BordismPoints ℤˣ) :
    (cell (tightUnion a b) (tightUnion a b) (unionSquareDiffeo (𝟙 a) (𝟙 b))).hom ≫
        companion (tightUnion a b) ◁
          ((SymmetricMonoidalBicategoryData.tensor.comp orientedSlabFunctor).mapId (a, b)).hom =
      (((orientedSlabFunctor.prod orientedSlabFunctor).comp (CobBicat.tensor 0)).mapId (a, b)).hom ▷
          companion (tightUnion a b) ≫
        (λ_ (companion (tightUnion a b))).hom ≫ (ρ_ (companion (tightUnion a b))).inv := by
  have hc := isDiffeoCell_cell _ _ (squareDiffeo (isCellMap_slabUnion (𝟙 a) (𝟙 b)))
  have hG : IsDiffeoCell
      ((SymmetricMonoidalBicategoryData.tensor.comp orientedSlabFunctor).mapId (a, b)).hom :=
    isDiffeoCell_comp (hη := isDiffeoCell_map₂_eqToHom (MooreBordism.id_disjUnion_id a b)) _ _
      (hθ := isDiffeoCell_mapCyl (slabIdDiffeo (a.disjUnion b)))
  have hF : IsDiffeoCell
      (((orientedSlabFunctor.prod orientedSlabFunctor).comp (CobBicat.tensor 0)).mapId (a, b)).hom :=
    isDiffeoCell_comp (hη := isDiffeoCell_sum (slabIdIso a).hom (slabIdIso b).hom) _ _
      (hθ := ⟨_, rfl⟩)
  let mφ : (companions 0).Marked (companion (tightUnion a b)) :=
    (companions 0).markedCompanion (tightUnion a b)
  have : IsDiffeoCell mφ.iso.hom := isDiffeoCell_id (companion (tightUnion a b))
  exact @isDiffeoCell_eq_of_marked _ _ _ _ (Companions.markedComp (companions 0) _ _)
    (isDiffeoCell_iso_comp (companion (tightUnion a b)) (𝟙 _)) _ _
    (isDiffeoCell_comp (hη := hc) _ _ (hθ := isDiffeoCell_whiskerLeft (hη := hG) _))
    (isDiffeoCell_comp (hη := isDiffeoCell_whiskerRight (hη := hF) _) _ _
      (hθ := isDiffeoCell_comp (hη := isDiffeoCell_leftUnitor _) _ _
        (hθ := isDiffeoCell_rightUnitor_inv _)))

/-- The comparison of units at an identity, as a map of slabs. -/
def unitSlab : carrier (𝟙 (emptyObj 0)) →
    Slab (MooreBordism.id (BordismPoints.empty (ε := ℤˣ))) :=
  (slabIdDiffeo BordismPoints.empty).symm ∘ cylinderCongrDiffeomorph tightUnit.1

/-- The map of slabs of the comparison of units lies over it. -/
theorem isCellMap_unitSlab :
    IsCellMap (f := 𝟙 (emptyObj 0)) (g := slabHom (𝟙 BordismPoints.empty)) tightUnit tightUnit
      unitSlab := by
  have h := isCellMap_comp (isCellMap_cylinderCongr tightUnit)
    (isCellMap_collarDiffeo (φ := Tight.refl _) (ψ := Tight.refl _)
      (f := 𝟙 (CobBicat.of (orientedPoints BordismPoints.empty)))
      (g := slabHom (𝟙 BordismPoints.empty)) (slabIdDiffeo BordismPoints.empty).symm fun _ => rfl)
  rwa [show tightUnit.trans (Tight.refl _) = tightUnit from
    ClosedOrientedManifold.OrientedDiffeo.ext fun _ => rfl] at h

/-- The square of the comparison of units at the identity is the cell of its map of slabs. -/
theorem isSquare_unitSlab :
    (companions 0).IsSquare (f := 𝟙 (emptyObj 0))
      (g := orientedSlabFunctor.map (𝟙 BordismPoints.empty))
      (mx := (companions 0).markedCompanion tightUnit)
      (mx' := (companions 0).markedCompanion tightUnit)
      (unitorSquare orientedSlabFunctor ((companions 0).companion tightUnit)) unitSlab := by
  refine ⟨isCellMap_unitSlab, ?_⟩
  let : (companions 0).Marked (slabHom (𝟙 (BordismPoints.empty (ε := ℤˣ)))) := markedSlab _
  have hc := isDiffeoCell_cell _ _ (squareDiffeo isCellMap_unitSlab)
  have h₁ : IsDiffeoCell (orientedSlabFunctor.mapId (BordismPoints.empty (ε := ℤˣ))).inv :=
    isDiffeoCell_mapCyl_inv (slabIdDiffeo BordismPoints.empty)
  refine ((congrArg (fun t => _ ≫ t) (id_whiskerRight (companion tightUnit) _)).trans
    (Category.comp_id _)).trans ?_
  refine Eq.trans ?_ ((congrArg (fun t => t ≫ _) (whiskerLeft_id _ (companion tightUnit))).trans
    (Category.id_comp _)).symm
  let mι : (companions 0).Marked (companion tightUnit) := (companions 0).markedCompanion tightUnit
  have : IsDiffeoCell mι.iso.hom := isDiffeoCell_id (companion tightUnit)
  have h₂ : IsDiffeoCell (unitorSquare orientedSlabFunctor (companion tightUnit)).hom :=
    isDiffeoCell_comp (hη := isDiffeoCell_leftUnitor _) _ _
      (hθ := isDiffeoCell_comp (hη := isDiffeoCell_rightUnitor_inv _) _ _
        (hθ := isDiffeoCell_whiskerLeft (hη := h₁) _))
  exact @isDiffeoCell_eq_of_marked _ _ _ _ (Companions.markedComp (companions 0) _ _)
    (isDiffeoCell_iso_comp (companion tightUnit) (slabHom (𝟙 BordismPoints.empty)))
    (unitorSquare orientedSlabFunctor (companion tightUnit)).hom _ h₂ hc

/-- The natural family of squares between the two disjoint unions. -/
def orientedChi : (tensorCompanions 0).toCompanions.Natural
    ((orientedSlabFunctor.prod orientedSlabFunctor).comp (tensorCompanions 0).tensor)
    (SymmetricMonoidalBicategoryData.tensor.comp orientedSlabFunctor) where
  app X := tightUnion X.1 X.2
  core f := ⇑(slabUnion f.1 f.2)
  isOver f := isCellMap_slabUnion f.1 f.2
  naturality₂ η := cell_unionSquare_natural η.1 η.2
  naturality_id X := slabUnion_naturality_id X.1 X.2
  naturality_comp f g := (tensorMapComp_comp_cell f.1 g.1 f.2 g.2).symm.trans
    (congrArg (fun t => _ ≫ t) (cell_glue _ _))

/-- The comparison of tensor products and units. -/
def orientedComparison : TensorComparison (symMonCompanions 0) orientedSlabFunctor where
  chi := orientedChi
  chiInv a b := (tightUnion a b).symm
  chi_inv a b := ClosedOrientedManifold.OrientedDiffeo.ext fun x =>
    (tightUnion a b).symm_apply_apply x
  inv_chi a b := ClosedOrientedManifold.OrientedDiffeo.ext fun x =>
    (tightUnion a b).apply_symm_apply x
  iota := tightUnit
  iotaInv := tightUnit.symm
  iota_inv := ClosedOrientedManifold.OrientedDiffeo.ext fun x => tightUnit.symm_apply_apply x
  inv_iota := ClosedOrientedManifold.OrientedDiffeo.ext fun x => tightUnit.apply_symm_apply x
  iotaCore := unitSlab
  isSquare_iota := isSquare_unitSlab

end Bridge.Bord2
