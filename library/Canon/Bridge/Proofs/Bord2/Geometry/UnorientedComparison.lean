/-
The comparison of disjoint unions of points with disjoint unions of unoriented manifolds of points.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedImage
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedRelabelSquare
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedTensorGlue
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedTightCoherence

/-!
# The comparison of tensor products without orientations

For signs of any kind the identifications of points and the maps `slabUnion` of slabs are a
natural family of squares between the two disjoint unions, and the empty manifold is the manifold
of no points.

## Main definitions

* `Bridge.Bord2.Unsigned.chiNatural`: the natural family of squares.
* `Bridge.Bord2.Unsigned.comparison`: the comparison of tensor products and units.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod ContDiff

noncomputable section

namespace Bridge.Bord2.Unsigned

open Canon Canon.Bridge Unoriented Unoriented.BordismB Unoriented.BordismB.TwoBordism
  Unoriented.CobBicat

variable {ε : Type} [InvolutiveNeg ε]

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
    (companionSum mf.tight mf'.tight).hom (isDiffeoCell_sum _ _ (hη := hf) (hθ := hf'))
      (isDiffeoCell_mapCyl _)

end Cells

variable {X Y : BordismPoints ε}

/-- An identification of Moore bordisms goes to a mapping cylinder. -/
theorem isDiffeoCell_map₂_eqToHom {M N : X ⟶ Y} (h : M = N) :
    IsDiffeoCell (show unorientedSlabHom M ⟶ unorientedSlabHom N from squareClass (eqToHom h)) := by
  obtain ⟨p, hp⟩ := exists_squareClass_eqToHom_slabVal h
  exact ⟨p, hp.2⟩

/-- The law of the comparison squares at an identity: both sides are mapping cylinders. -/
theorem slabUnion_naturality_id (a b : BordismPoints ε) :
    (cell (unorientedTightUnion a b) (unorientedTightUnion a b)
      (unorientedUnionSquareDiffeo (𝟙 a) (𝟙 b))).hom ≫
        companion (unorientedTightUnion a b) ◁
          ((SymmetricMonoidalBicategoryData.tensor.comp unorientedSlabFunctor).mapId (a, b)).hom =
      (((unorientedSlabFunctor.prod unorientedSlabFunctor).comp (CobBicat.tensor 0)).mapId
        (a, b)).hom ▷
          companion (unorientedTightUnion a b) ≫
        (λ_ (companion (unorientedTightUnion a b))).hom ≫
          (ρ_ (companion (unorientedTightUnion a b))).inv := by
  have hc := isDiffeoCell_cell _ _ (squareDiffeo (isCellMap_unorientedSlabUnion (𝟙 a) (𝟙 b)))
  have hG : IsDiffeoCell
      ((SymmetricMonoidalBicategoryData.tensor.comp unorientedSlabFunctor).mapId (a, b)).hom :=
    isDiffeoCell_comp (hη := isDiffeoCell_map₂_eqToHom (MooreBordism.id_disjUnion_id a b)) _ _
      (hθ := isDiffeoCell_mapCyl (unorientedIdDiffeo (a.disjUnion b)))
  have hF : IsDiffeoCell
      (((unorientedSlabFunctor.prod unorientedSlabFunctor).comp (CobBicat.tensor 0)).mapId
        (a, b)).hom :=
    isDiffeoCell_comp (hη := isDiffeoCell_sum (slabIdIso a).hom (slabIdIso b).hom) _ _
      (hθ := ⟨_, rfl⟩)
  let mφ : (companions 0).Marked (companion (unorientedTightUnion a b)) :=
    (companions 0).markedCompanion (unorientedTightUnion a b)
  have : IsDiffeoCell mφ.iso.hom := isDiffeoCell_id (companion (unorientedTightUnion a b))
  exact @isDiffeoCell_eq_of_marked _ _ _ _ (Companions.markedComp (companions 0) _ _)
    (isDiffeoCell_iso_comp (companion (unorientedTightUnion a b)) (𝟙 _)) _ _
    (isDiffeoCell_comp (hη := hc) _ _ (hθ := isDiffeoCell_whiskerLeft (hη := hG) _))
    (isDiffeoCell_comp (hη := isDiffeoCell_whiskerRight (hη := hF) _) _ _
      (hθ := isDiffeoCell_comp (hη := isDiffeoCell_leftUnitor _) _ _
        (hθ := isDiffeoCell_rightUnitor_inv _)))

/-- The comparison of units at an identity, as a map of slabs. -/
def unitSlab : carrier (𝟙 (emptyObj 0)) →
    Slab (MooreBordism.id (BordismPoints.empty (ε := ε))) :=
  (unorientedIdDiffeo (BordismPoints.empty (ε := ε))).symm ∘ cylinderCongrDiffeomorph
      (tightUnit (ε := ε))

/-- The map of slabs of the comparison of units lies over it. -/
theorem isCellMap_unitSlab :
    IsCellMap (f := 𝟙 (emptyObj 0)) (g := unorientedSlabHom (𝟙 (BordismPoints.empty (ε := ε))))
      (tightUnit (ε := ε)) (tightUnit (ε := ε))
      (unitSlab (ε := ε)) := by
  have h := isCellMap_comp (isCellMap_cylinderCongr (tightUnit (ε := ε)))
    (isCellMap_collarDiffeo (φ := Tight.refl _) (ψ := Tight.refl _)
      (f := 𝟙 (unorientedPoints (BordismPoints.empty (ε := ε))))
      (g := unorientedSlabHom (𝟙 (BordismPoints.empty (ε := ε))))
        (unorientedIdDiffeo (BordismPoints.empty (ε := ε))).symm fun _ => rfl)
  rwa [show (tightUnit (ε := ε)).trans (Tight.refl _) = (tightUnit (ε := ε)) from
    Diffeomorph.ext fun _ => rfl] at h

/-- The square of the comparison of units at the identity is the cell of its map of slabs. -/
theorem isSquare_unitSlab :
    (companions 0).IsSquare (f := 𝟙 (emptyObj 0))
      (g := unorientedSlabFunctor.map (𝟙 (BordismPoints.empty (ε := ε))))
      (mx := (companions 0).markedCompanion (tightUnit (ε := ε)))
      (mx' := (companions 0).markedCompanion (tightUnit (ε := ε)))
      (unitorSquare (unorientedSlabFunctor (ε := ε))
        ((companions 0).companion (tightUnit (ε := ε)))) (unitSlab (ε := ε)) := by
  refine ⟨isCellMap_unitSlab, ?_⟩
  let : (companions 0).Marked (unorientedSlabHom (𝟙 (BordismPoints.empty (ε := ε)))) := markedSlab _
  have hc := isDiffeoCell_cell _ _ (squareDiffeo (isCellMap_unitSlab (ε := ε)))
  have h₁ : IsDiffeoCell (unorientedSlabFunctor.mapId (BordismPoints.empty (ε := ε))).inv :=
    isDiffeoCell_mapCyl_inv (unorientedIdDiffeo (BordismPoints.empty (ε := ε)))
  refine ((congrArg (fun t => _ ≫ t) (id_whiskerRight (companion (tightUnit (ε := ε))) _)).trans
    (Category.comp_id _)).trans ?_
  refine Eq.trans ?_ ((congrArg (fun t => t ≫ _)
      (whiskerLeft_id _ (companion (tightUnit (ε := ε))))).trans
    (Category.id_comp _)).symm
  let mι : (companions 0).Marked (companion (tightUnit (ε := ε))) := (companions 0).markedCompanion
      (tightUnit (ε := ε))
  have : IsDiffeoCell mι.iso.hom := isDiffeoCell_id (companion (tightUnit (ε := ε)))
  have h₂ : IsDiffeoCell (unitorSquare (unorientedSlabFunctor (ε := ε))
      (companion (tightUnit (ε := ε)))).hom :=
    isDiffeoCell_comp (hη := isDiffeoCell_leftUnitor _) _ _
      (hθ := isDiffeoCell_comp (hη := isDiffeoCell_rightUnitor_inv _) _ _
        (hθ := isDiffeoCell_whiskerLeft (hη := h₁) _))
  exact @isDiffeoCell_eq_of_marked _ _ _ _ (Companions.markedComp (companions 0) _ _)
    (isDiffeoCell_iso_comp (companion (tightUnit (ε := ε)))
      (unorientedSlabHom (𝟙 (BordismPoints.empty (ε := ε)))))
    (unitorSquare (unorientedSlabFunctor (ε := ε)) (companion (tightUnit (ε := ε)))).hom _ h₂ hc

/-- The natural family of squares between the two disjoint unions. -/
def chiNatural : (tensorCompanions 0).toCompanions.Natural
    (((unorientedSlabFunctor (ε := ε)).prod unorientedSlabFunctor).comp (tensorCompanions 0).tensor)
    (SymmetricMonoidalBicategoryData.tensor.comp unorientedSlabFunctor) where
  app X := unorientedTightUnion X.1 X.2
  core f := ⇑(slabUnion f.1 f.2)
  isOver f := isCellMap_unorientedSlabUnion f.1 f.2
  naturality₂ η := cell_unorientedUnionSquare_natural η.1 η.2
  naturality_id X := slabUnion_naturality_id X.1 X.2
  naturality_comp f g := (tensorMapComp_comp_unorientedCell f.1 g.1 f.2 g.2).symm.trans
    (congrArg (fun t => _ ≫ t) (cell_glue _ _))

/-- The comparison of tensor products and units. -/
def comparison : TensorComparison (symMonCompanions 0) (unorientedSlabFunctor (ε := ε)) where
  chi := chiNatural
  chiInv a b := (unorientedTightUnion a b).symm
  chi_inv a b := Diffeomorph.ext fun x =>
    (unorientedTightUnion a b).symm_apply_apply x
  inv_chi a b := Diffeomorph.ext fun x =>
    (unorientedTightUnion a b).apply_symm_apply x
  iota := (tightUnit (ε := ε))
  iotaInv := (tightUnit (ε := ε)).symm
  iota_inv := Diffeomorph.ext fun x => (tightUnit (ε := ε)).symm_apply_apply x
  inv_iota := Diffeomorph.ext fun x => (tightUnit (ε := ε)).apply_symm_apply x
  iotaCore := (unitSlab (ε := ε))
  isSquare_iota := isSquare_unitSlab

end Bridge.Bord2.Unsigned
