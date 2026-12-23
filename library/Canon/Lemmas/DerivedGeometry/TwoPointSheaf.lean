import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.DerivedGeometry.ZeroSheaf
import Canon.Lemmas.FurtherTheory.IntegralKernel.TwoPoints

/-!
# A quasi-coherent sheaf that differs at two points

Sections of the family of modules glue over the two values of the constant prestack on two points.
The structure sheaf at one of them and zero at the other give a sheaf, which pulls back to these
along the two maps from the point.

## Main result

* `DerivedGeometry.Prestack.exists_sheaf_twoPoints`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open FurtherTheory.IntegralKernel (twoPoints atPoint bits bitOf bitOf_map)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Two sections of the family of modules, glued over the two points. -/
def glueSections (s : Bool → (DGAlgebra k ⟶ moduleFamily k)) :
    (dgPoints (twoPoints k) : SSet.{u + 1}) ⟶ moduleFamily k where
  app n := ↾fun z => (s (bitOf z.1.1.2)).app n ((dgPoints.algebra (twoPoints k)).app n z)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    change (s (bitOf (bits.map φ z.1.1.2))).app m _ = _
    rw [bitOf_map]
    exact (congrArg ((s _).app m) (NatTrans.naturality_apply
      (dgPoints.algebra (twoPoints k)) φ z)).trans (NatTrans.naturality_apply (s _) φ _)

/-- Read at one of the two points, glued sections are the section there. -/
theorem dgPointsMap_atPoint_glueSections (s : Bool → (DGAlgebra k ⟶ moduleFamily k)) (b : Bool) :
    dgPointsMap (atPoint k b) ≫ glueSections s = dgPoints.algebra (point k) ≫ s b := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  rfl

variable [Algebra ℚ k]

/-- The sheaf of a section and its pullback. -/
theorem pullback_sheaf_eq {X Y : Prestack k} (f : X ⟶ Y) {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    {G : (QCoh X : SSet.{u + 1}) _⦋0⦌} {s : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k}
    {t : (dgPoints X : SSet.{u + 1}) ⟶ moduleFamily k}
    (hF : (homVertexEquiv _ _).symm ((QCohTensor Y).ι.app _ F.1).1 = s)
    (hG : (homVertexEquiv _ _).symm ((QCohTensor X).ι.app _ G.1).1 = t)
    (h : dgPointsMap f ≫ s = t) : (underlyingPullback f).app _ F = G := by
  have hι : pullback f ≫ (QCohTensor X).ι = (QCohTensor Y).ι ≫
      (MonoidalClosed.pre (dgPointsMap f)).app (moduleFamily k) ▷ NFin.{u + 1} := rfl
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) F.1
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
  · apply (homVertexEquiv _ _).symm.injective
    refine (congrArg (fun z => (homVertexEquiv _ _).symm z.1) e).trans ?_
    refine (homVertexEquiv_symm_pre_app (dgPointsMap f) _).trans (Eq.trans ?_ hG.symm)
    exact (congrArg (dgPointsMap f ≫ ·) hF).trans h
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback_proj f) (op ⦋0⦌)) F.1).trans
      (((vertex_mem_fibre_iff _ _ _).1 F.2).trans ((vertex_mem_fibre_iff _ _ _).1 G.2).symm)

variable (k)

/-- **A sheaf that differs at two points**: the structure sheaf at one and zero at the other. -/
theorem exists_sheaf_twoPoints : ∃ F : (QCoh (twoPoints k) : SSet.{u + 1}) _⦋0⦌,
    (underlyingPullback (atPoint k true)).app _ F = structureSheaf (point k) ∧
      (underlyingPullback (atPoint k false)).app _ F = zeroSheaf (point k) := by
  let s : Bool → (DGAlgebra k ⟶ moduleFamily k) := fun b => bif b then unitSection k else
    zeroSheafSection k
  have hs : ∀ b, s b ≫ moduleFamilyToAlgebra k = 𝟙 _ ∧
      s b ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) ∧
      ∀ e, IsCoCartesianEdge (moduleFamilyProj k) ((s b).app _ e) := by
    rintro (_ | _)
    · exact ⟨zeroSheafSection_toAlgebra k, zeroSheafSection_toNFin k,
        isCoCartesianEdge_zeroSheafSection k⟩
    · exact ⟨unitSection_algebra k, unitSection_toNFin k, isCoCartesianEdge_unitSection⟩
  have hF := vertex_mem_QCohTensor (twoPoints k) (glueSections s) (NFin.pt.{u + 1} 1)
    (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (hs (bitOf z.1.1.2)).1 n)
        ((dgPoints.algebra (twoPoints k)).app n z))
    (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (hs (bitOf z.1.1.2)).2.1 n)
        ((dgPoints.algebra (twoPoints k)).app n z))
    fun e => (hs _).2.2 _
  refine ⟨⟨⟨_, hF⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩,
    pullback_sheaf_eq _ (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
      (dgPointsMap_atPoint_glueSections s true),
    pullback_sheaf_eq _ (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
      (dgPointsMap_atPoint_glueSections s false)⟩

end DerivedGeometry.Prestack

end
