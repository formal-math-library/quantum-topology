import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.DerivedGeometry.ProperPushforward.CounitHomology
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.FinalCartesian
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SlicePushout

/-!
# The counit of a pushforward with affine slices, at initial points

Let `π : W ⟶ Z` be a map of prestacks whose map of dg points is an affine left fibration and let
`G` be any right adjoint of pullback along it.  If `w` is initial among the points of `W` under a
point `z` of `Z`, with arrow `z ⟶ π x`, then homology of `G M` at `z` maps bijectively to homology
of `M` at `x`: transport along the arrow, then the counit (Ben-Zvi, Francis and Nadler,
Proposition 3.10).  As the counit is global this is natural in the points
(`counitHomologyIn_comm`) and in the sheaf.

## Main results

* `DerivedGeometry.Prestack.bijective_counitHomologyIn`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat InfinityCat.MarkedPair InfinityCat.LocalComma SSet.ArrowRetraction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {W Z : Prestack k} (π : W ⟶ Z)

/-- The arrow of a point of `W` under a point `z` of `Z`. -/
def sliceArrow {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (w : (Limits.pullback (dgPointsMap π) (altSlice.forget (SSet.const z : Δ[0] ⟶ _))) _⦋0⦌) :
    Edge z ((dgPointsMap π).app _
      ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w)) :=
  (slicePointEdge ((Limits.pullback.snd (dgPointsMap π) (altSlice.forget _)).app _ w)).ofEq rfl
    (congrArg (fun φ => φ.app (op ⦋0⦌) w)
      (Limits.pullback.condition (f := dgPointsMap π)
        (g := altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Z : SSet.{u + 1})))).symm)

/-- The class of the arrow of a point of `W` under `z`. -/
abbrev sliceHom {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (w : (Limits.pullback (dgPointsMap π) (altSlice.forget (SSet.const z : Δ[0] ⟶ _))) _⦋0⦌) :
    HomotopyCategory.mk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1})) z ⟶
      HomotopyCategory.mk ((dgPointsMap π).app _
        ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w)) :=
  HomotopyCategory.homMk (V := (SSet.truncation 2).obj (dgPoints Z : SSet.{u + 1}))
    (sliceArrow π w).toTruncated

/-- The counit of homotopy categories, as a transformation of pullback. -/
abbrev counitTransformation {hZ : Quasicategory (QCoh Z : SSet.{u + 1})}
    {hW : Quasicategory (QCoh W : SSet.{u + 1})}
    {G : (⟨_, hW⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hZ⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback π)) G) :
    HoCat.functor G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π)) ⟶
      𝟭 _ :=
  adj.homotopyCategoryAdjunction.counit

/-- **The counit at an initial point is bijective on homology.** -/
theorem bijective_counitHomologyIn (hπ : leftFibrations (dgPointsMap π))
    (haff : IsAffineMorphism (dgPointsMap π))
    {hZ : Quasicategory (QCoh Z : SSet.{u + 1})} {hW : Quasicategory (QCoh W : SSet.{u + 1})}
    {G : (⟨_, hW⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hZ⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback π)) G)
    {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {w : (Limits.pullback (dgPointsMap π) (altSlice.forget (SSet.const z : Δ[0] ⟶ _))) _⦋0⦌}
    (hw : IsStronglyInitial w) (n : ℤ)
    (M : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory) :
    Function.Bijective ((counitHomologyIn π (HoCat.functor G)
      (counitTransformation π adj) n (sliceHom π w)).app M).map := by
  obtain ⟨M, rfl⟩ := HomotopyCategory.mk_surjective M
  revert M
  refine fun (M : (QCoh W : SSet.{u + 1}) _⦋0⦌) => ?_
  have := quasicategory_dgAlgebra k
  have : Quasicategory (dgPoints Z : SSet.{u + 1}) := quasicategory_dgPoints Z
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  obtain ⟨G₀, adj₀, -, hext, -⟩ := exists_affinePushforward π hπ haff hZ hW
  have hu := isPointwiseFinal_counitObject hM π rfl hq hext adj M
  obtain ⟨c, hc, hca, hce⟩ := InfinityCat.exists_triple_of_slice hw
  obtain ⟨t, h₂, h₀, h₁⟩ := exists_triangle_of_isPointwiseFinal hq
    exists_cartesianEdge_moduleOneProj hu hc
  let e : Edge ((underlyingPullback π).app _ (G.hom.app _ M)) M :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const M) (𝟙 Δ[1]) ≫ adj.counit))
      ((δ_one_component _ _).trans (congrArg (fun φ => φ.app (op ⦋0⦌) M) adj.ι₀_counit))
      ((δ_zero_component _ _).trans (congrArg (fun φ => φ.app (op ⦋0⦌) M) adj.ι₁_counit))
  refine bijective_counitHomologyIn_of_triangle π _ _ n (sliceArrow π w)
    (g := G.hom.app _ M) rfl e ?_ t ?_ ?_ h₁
  · exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)
  · refine h₂.trans ?_
    have hb : (overObjects.base (restriction (moduleOneProj k) (dgPointsMap π) rfl) _).app _
        ((extensionsMap hM π rfl M).app _ (adj.counitObject M)) =
          (sectionsAlong hM Z rfl).app _ (G.hom.app _ M) := by
      rw [← NatTrans.comp_app_apply]
      unfold extensionsMap
      refine (congrArg (fun φ => φ.app (op ⦋0⦌) (adj.counitObject M))
        ((Category.id_comp _).symm.trans (overObjects.comp_mapSquare_base
          (a := sectionsAlong hM Z rfl) (b := sectionsAlong hM W _) (h := _) (hd := _)
          (𝟙 _)))).trans ?_
      rw [Category.id_comp, NatTrans.comp_app_apply]
      refine congrArg ((sectionsAlong hM Z rfl).app _) ?_
      unfold InfinityCat.Adjunction.counitObject
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      exact (congrArg SSet.yonedaEquiv (overObjects.mk_base _ _ _ _)).trans
        (SSet.yonedaEquiv_const _)
    have harr : growEdge (SSet.yonedaEquiv.symm c) ≫ tripleEnd _ (𝟙 _) =
        SSet.yonedaEquiv.symm (sliceArrow π w).edge := by
      refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).symm ▸ ?_)
      refine Eq.trans ?_ hca
      rw [growEdge, Category.assoc, growTriples_end, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hb, harr]
    have hF := whiskerLeft_sectionsAlong hM (rfl : dgPoints.algebra Z = _)
    rw [← SSet.const_comp (G.hom.app _ M) (sectionsAlong hM Z rfl)]
    refine Eq.trans (congrArg SSet.yonedaEquiv (((congrArg (· ≫ _)
      (lift_whiskerLeft (SSet.yonedaEquiv.symm (sliceArrow π w).edge)
        (SSet.const (G.hom.app _ M)) (sectionsAlong hM Z rfl)).symm).trans
          (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) hF))) ?_
    rw [SSet.yonedaEquiv_comp]
    refine congrArg ((qcohSingle Z).app _) (Prod.ext
      (SSet.yonedaEquiv.apply_symm_apply (sliceArrow π w).edge) ?_)
    exact ((const_app_one_eq_σ (K := (Δ[1] : SSet.{u + 1})) (G.hom.app (op ⦋0⦌) M)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).trans (Edge.id_edge _).symm :)
  · refine h₀.trans ?_
    have hF := whiskerLeft_sectionsAlong hM
      (algebra_eq_dgPointsMap_comp π (rfl : dgPoints.algebra Z = _))
    have hh : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        overObjects.homotopy (SSet.yonedaEquiv.symm
          ((extensionsMap hM π rfl M).app _ (adj.counitObject M))) =
        (lift (SSet.const M) (𝟙 Δ[1]) ≫ adj.counit) ≫ sectionsAlong hM W
          (algebra_eq_dgPointsMap_comp π (rfl : dgPoints.algebra Z = _)) := by
      rw [← SSet.yonedaEquiv_symm_comp]
      unfold extensionsMap
      rw [overObjects.homotopy_comp_mapSquare]
      unfold InfinityCat.Adjunction.counitObject
      rw [Equiv.symm_apply_apply, overObjects.homotopy_mk]
      simp only [Category.assoc, lift_whiskerRight_assoc, const_comp, InfinityCat.const_app_vertex]
    rw [hh, hce]
    refine Eq.trans (congrArg SSet.yonedaEquiv (((congrArg (· ≫ _)
      (lift_whiskerLeft _ (lift (SSet.const M) (𝟙 Δ[1]) ≫ adj.counit) (sectionsAlong hM W
        (algebra_eq_dgPointsMap_comp π (rfl : dgPoints.algebra Z = _)))).symm).trans
          (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) hF))) ?_
    rw [SSet.yonedaEquiv_comp]
    refine congrArg ((qcohSingle W).app _) (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ (Edge.id_edge _).symm
      refine Eq.trans ?_ (const_app_one_eq_σ (K := (Δ[1] : SSet.{u + 1}))
        (X := (dgPoints W : SSet.{u + 1})) _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))
      rfl
    · rfl

end DerivedGeometry.Prestack

end
