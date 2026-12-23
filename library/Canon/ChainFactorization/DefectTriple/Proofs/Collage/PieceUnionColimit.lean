/-
Extended functors take colimit values at framed manifolds.
-/
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.UnionColimit
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Uniqueness.Tracks
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CubeUnionSlices

/-!
# Extended functors at framed manifolds

A functor on unions of pieces with a marked subset that is extended by colimits from the unions of
disks takes at a framed manifold, a union of one plain split piece, the colimit of its values on
the unions of cubes over it: it inverts the merging of the cubes, and the cubes below the manifold
are cofinal among the disks over it.

See more: Lurie, *Classification of topological field theories*, Construction 4.1.18;
Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main results

* `FieldTheoryResults.DefectTriple.IsExtendedFrom.isColimitCocone_cubesCocone_pieceUnionNerve`
-/

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite SSet InfinityCat
  FactorizationHomology ChainFactorization
open InfinityCat.OperadicNerve (Objects)
open SSet.overVertex (fullSlice)

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- Collapsing cylinders on maps into a slice that lie over a map. -/
theorem slimCocone_whiskerRight_of_over {X Z Y K : SSet.{1}} (f : X ⟶ Z) {x : X _⦋0⦌}
    {y : Z _⦋0⦌} (h : f.app _ x = y) (i : K ⟶ SSet.overVertex x) (j : K ⟶ SSet.overVertex y)
    (hj : ∀ m (σ : K.obj m), (j.app m σ).1 = f.app _ (i.app m σ).1) (g : Z ⟶ Y) :
    j ▷ Δ[1] ≫ altSliceOver.slimCocone y ≫ g =
      i ▷ Δ[1] ≫ altSliceOver.slimCocone x ≫ f ≫ g := by
  subst h
  obtain rfl : j = i ≫ SSet.overVertex.mapTo f x :=
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext (hj m σ)
  rw [comp_whiskerRight_assoc, reassoc_of% (altSliceOver.mapTo_slimCocone f x)]

variable {d n : ℕ}

/-- The pieces below the manifold as unions of one piece are their families as such. -/
theorem belowMap_comp_underlyingMap (G : FramedManifold n) :
    belowMap G ≫ underlyingMap (pieceUnionNerve d n) pieceUnionNerve_comp_proj =
      belowUnionsNerve d G ≫ defectUnderlying d n := by
  refine (cancel_mono (underlying (defectProj d n)).ι).1 ?_
  simp only [Category.assoc, underlyingMap_ι]
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun S => ?_
  refine SSet.coneSlice.simplex_ext (fun _ => rfl) fun a b L p => heq_of_eq ?_
  exact OperadicNerve.Fam.simplexMap_injective (ContinuousMap.ext fun t =>
    Subtype.ext (funext fun _ => rfl))

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- A map extended from the unions of disks inverts the merging of the cubes below a manifold. -/
theorem IsExtendedFrom.isEquivalenceEdge_app_partsMerge (hq : InfinityCat.IsSymmetricMonoidal q)
    {F : defectNerve d n ⟶ V}
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F) (P : Piece n) :
    IsEquivalenceEdge_o (Edge.mk' (F.app _
      (singleEdge (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
        (partsMerge d P)))) := by
  rcases P with k | X
  · exact hF.isEquivalenceEdge_app_mergeParts hq (S := splitCubes (plainUnion d n k))
      (fun _ => isPlainSplit_cube) (Emb1.isUnion_inclCubes (singleCubes k))
  · let O := Objects (FormalUnion.continuous_comp (UA := DefectPiece.points d n)
      DefectPiece.continuous_comp)
    let S : O := pieceUnion d (Sum.inr X)
    let U := singleFamily (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
      (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
      (isEquivalenceEdge_σ ((U ≫ F).app _ (CoherentNerve.objVertex S)))
    exact (σ_naturality_apply (U ≫ F) 0 _).symm.trans
      (congrArg ((U ≫ F).app _) (CoherentNerve.nerveEdge_id S)).symm

variable (d) in
/-- The merging as a homotopy of maps of coherent nerves. -/
def mergeTransformation (G : FramedManifold n) : belowNerve G ⊗ Δ[1] ⟶ unionsNerve d n :=
  CoherentNerve.transformation _ (isNatural_mergeHom (d := d) (G := G))

/-- It starts at the unions of cubes. -/
theorem ι₀_mergeTransformation (G : FramedManifold n) :
    ι₀ ≫ mergeTransformation d G = partsNerve d G :=
  CoherentNerve.ι₀_comp_transformation _ _

/-- It ends at the unions of one piece. -/
theorem ι₁_mergeTransformation (G : FramedManifold n) :
    ι₁ ≫ mergeTransformation d G = belowUnionsNerve d G :=
  CoherentNerve.ι₁_comp_transformation _ _

/-- The values on the merging of a map extended from the unions of disks are invertible in the
underlying infinity-category. -/
theorem IsExtendedFrom.isEquivalenceEdge_track_merge [hq : InfinityCat.IsSymmetricMonoidal q]
    {F : defectNerve d n ⟶ V}
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F)
    (hFq : F ≫ q = defectProj d n) {G : FramedManifold n} (v : (belowNerve G) _⦋0⦌) :
    IsEquivalenceEdge_o (Edge.mk' (track
      (mergeTransformation d G ≫ defectUnderlying d n ≫ underlyingMap F hFq) v)) := by
  have hin : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  refine SSet.isEquivalenceEdge_of_fibre (F := (show V ⟶ nerve FinPtd.{1} from q))
    (j := (underlying q).ι) hasEquivalenceHornLifts (fibre_ι_comp q _)
    (fun u hu => ⟨Subcomplex.lift u (range_le_fibre q _ u hu), rfl⟩) _ ?_
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
    (hF.isEquivalenceEdge_app_partsMerge hq (belowPiece G v))
  exact congrArg (fun e : (unionsNerve d n) _⦋1⦌ => F.app _
    ((defectUnderlying d n).app _ e).1)
    (CoherentNerve.transformation_app_edge _ (isNatural_mergeHom (d := d) (G := G)) v).symm

/-- **A map extended from the unions of disks is, below a manifold, the colimit of its values on
the cubes.** -/
theorem IsExtendedFrom.isColimitCylinder_belowUnions [hq : InfinityCat.IsSymmetricMonoidal q]
    {F : defectNerve d n ⟶ V}
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F)
    (hFq : F ≫ q = defectProj d n) (G : FramedManifold n) :
    IsColimitCylinder ((fullSlice (topVertex G) (IsCubePiece G)).ι ▷ Δ[1] ≫
        altSliceOver.slimCocone (topVertex G) ≫
          belowUnionsNerve d G ≫ defectUnderlying d n ≫ underlyingMap F hFq)
      ((belowUnionsNerve d G ≫ defectUnderlying d n ≫ underlyingMap F hFq).app _
        (topVertex G)) := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _
  let T := partsNerve d G
  let W := defectUnderlying d n ≫ underlyingMap F hFq
  have h₀ := isColimitCylinder_congr_subcomplex (fullSlice_isDisk_eq (d := d) (Sum.inr G))
    (hF.isColimitCylinder_fullSlice hFq (unionVertex (pieceUnion d (Sum.inr G))))
  rw [← partsNerve_topVertex] at h₀
  have h₁ := ((isCofinal_partsSlice (d := d) (G := G)).isColimitCylinder_precomp_iff (by
    rw [ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_slimCocone, SSet.const_comp,
      SSet.comp_const])).2 h₀
  rw [partSliceMap_slimCocone] at h₁
  let c := (fullSlice (topVertex G) (IsCubePiece G)).ι ▷ Δ[1] ≫
    altSliceOver.slimCocone (topVertex G)
  have hc₁ : ι₁ ≫ c = SSet.const (topVertex G) := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_slimCocone, SSet.comp_const]
  let H := mergeTransformation d G ≫ W
  have hH₀ : ι₀ ≫ H = T ≫ W :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ W) (ι₀_mergeTransformation G))
  have hH₁ : ι₁ ≫ H = belowUnionsNerve d G ≫ W :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ W) (ι₁_mergeTransformation G))
  let L := Homotopy.ofCylinder (c ▷ Δ[1] ≫ H)
    (show ι₀ ≫ c ▷ Δ[1] ≫ H = c ≫ T ≫ W by rw [ι₀_comp_assoc, hH₀])
    (show ι₁ ≫ c ▷ Δ[1] ≫ H = c ≫ belowUnionsNerve d G ≫ W by rw [ι₁_comp_assoc, hH₁])
  have hL : L.IsInvertible := by
    refine (isInvertibleTransformation_iff_isInvertible _).1
      ((isInvertibleTransformation_iff_edges _).2 fun z => ?_)
    exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (track_whiskerRight_comp c H z).symm
      (hF.isEquivalenceEdge_track_merge hFq _)
  let e : Edge ((T ≫ W).app _ (topVertex G)) ((belowUnionsNerve d G ≫ W).app _ (topVertex G)) :=
    Edge.mk (track H (topVertex G))
      ((δ_one_track H _).trans (congrArg (fun k => k.app _ (topVertex G)) hH₀))
      ((δ_zero_track H _).trans (congrArg (fun k => k.app _ (topVertex G)) hH₁))
  have hLe : ι₁ ▷ Δ[1] ≫ L.h = CartesianMonoidalCategory.snd _ _ ≫ yonedaEquiv.symm e.edge := by
    show ι₁ ▷ Δ[1] ≫ c ▷ Δ[1] ≫ H = _
    rw [← comp_whiskerRight_assoc, hc₁, const_whiskerRight_comp_track]
    rfl
  have h₂ := (IsColimitCylinder.iff_of_homotopy L hL e
    (isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl (hF.isEquivalenceEdge_track_merge hFq _))
    hLe).1 (by simpa only [c, T, W, Category.assoc, NatTrans.comp_app, comp_apply] using h₁)
  simpa only [c, W, Category.assoc] using h₂

/-- **A map extended from the unions of disks takes at a framed manifold the colimit of its values
on the cubes over it.** -/
theorem IsExtendedFrom.isColimitCocone_cubesCocone_pieceUnionNerve
    (hq : InfinityCat.IsSymmetricMonoidal q) {F : defectNerve d n ⟶ V}
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F)
    (G : FramedManifold n) :
    ∃ (h : (IsChiralHomology.cubesOver.{1} G : SSet.{1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{1}))
        (x : (underlying q : SSet.{1}) _⦋0⦌),
      h ≫ (underlying q).ι = IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫
          pieceUnionNerve d n ≫ F ∧
        x.1 = (pieceUnionNerve d n ≫ F).app _ (FrOp.vertex (FrFam.single (Sum.inr G))) ∧
        IsColimitCocone h x := by
  have hFq := hF.comp_eq_defectProj
  have hPF : (pieceUnionNerve d n ≫ F) ≫ q = FrOp.proj.{1} n := by
    rw [Category.assoc, hFq, pieceUnionNerve_comp_proj]
  have := Rectification.quasicategory_underlying hq
  refine (CubeCollage.isColimitCocone_cubesCocone_iff hq (pieceUnionNerve d n ≫ F) hPF G).2 ?_
  rw [comp_whiskerRight_assoc]
  refine (Canon.RelativeExtension.isColimitCylinder_precomp_isIso_iff
    (CubeCollage.unionSlice.{1} (Sum.inr G : Piece n))).2 ?_
  have := isIso_belowSliceMap G
  refine (Canon.RelativeExtension.isColimitCylinder_precomp_isIso_iff (belowSliceMap G)).1 ?_
  have hU : underlyingMap (pieceUnionNerve d n ≫ F) hPF =
      underlyingMap (pieceUnionNerve d n) pieceUnionNerve_comp_proj ≫ underlyingMap F hFq := by
    refine (cancel_mono (underlying q).ι).1 ?_
    simp only [Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc]
  have hB : belowMap G ≫ underlyingMap (pieceUnionNerve d n ≫ F) hPF =
      belowUnionsNerve d G ≫ defectUnderlying d n ≫ underlyingMap F hFq := by
    rw [hU, reassoc_of% (belowMap_comp_underlyingMap (d := d) G)]
  rw [← comp_whiskerRight_assoc, slimCocone_whiskerRight_of_over (belowMap G)
    (belowMap_topVertex G) (fullSlice (topVertex G) (IsCubePiece G)).ι _ (fun _ _ => rfl), hB,
    show (underlyingMap (pieceUnionNerve d n ≫ F) hPF).app _
      (IsChiralHomology.pieceVertex (Sum.inr G)) =
        (belowMap G ≫ underlyingMap (pieceUnionNerve d n ≫ F) hPF).app _ (topVertex G) from
      congrArg _ (belowMap_topVertex G).symm, hB]
  exact hF.isColimitCylinder_belowUnions hFq G

end FieldTheoryResults.DefectTriple

end
