import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ValueOfAdjunction
import Canon.Lemmas.InfinityCat.LinearTransform.RightAdjointFinal
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Values of right adjoints along exchangeable squares

A commutative square of functors with right adjoints and invertible exchange map carries arrows
that are final over their targets to such arrows.  So monoidal functors that form such a square on
underlying infinity-categories carry values of a right adjoint to values of a right adjoint.

## Main results

* `InfinityCat.arrowsFrom.isFinalOver_map_of_isExchangeEquivalence`
* `InfinityCat.IsRightAdjointValue.map_of_isExchangeEquivalence`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

attribute [local instance] Adjunction.quasicategory_obj

/-- A square with invertible exchange map carries final arrows to final arrows. -/
theorem arrowsFrom.isFinalOver_map_of_isExchangeEquivalence {C D C' D' : SSet.QCat.{u}}
    {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'} (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') (a : C ⟶ C') (b : D ⟶ D')
    (w : F.hom ≫ b.hom = a.hom ≫ F'.hom)
    (h : IsExchangeEquivalence adj adj' a b (fst _ Δ[1] ≫ (a ≫ F').hom))
    {m : (arrowsFrom F.hom) _⦋0⦌} (hm : IsFinalOver (π F.hom) m) :
    IsFinalOver (π F'.hom) ((map w).app _ m) := by
  let y := (π F.hom).app _ m
  let u := overObjects.ofArrow m
  let sq := overObjects.mapSquare (d := y) a.hom b.hom w rfl
  have := quasicategory_overObjects F.hom y
  have := quasicategory_overObjects F'.hom (b.hom.app _ y)
  have hu : IsStronglyFinal u := isStronglyFinal_ofArrow hm
  have hy := adj.isStronglyFinal_counitObject y
  obtain ⟨e⟩ := hy.nonempty_edge u
  have hv : IsStronglyFinal (sq.app _ u) :=
    (adj.isStronglyFinal_mapSquare_counitObject adj' a b w h y).of_edge_to
      ((hu.isInvertibleEdge hy e).map sq)
  have hy' : (π F'.hom).app _ ((map w).app _ m) = b.hom.app _ y := by
    rw [← NatTrans.comp_app_apply, map_π]
    rfl
  have hu' : SSet.yonedaEquiv.symm (sq.app _ u) = SSet.yonedaEquiv.symm u ≫ sq :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have hm' : SSet.yonedaEquiv.symm ((map w).app _ m) = SSet.yonedaEquiv.symm m ≫ map w :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  refine isFinalOver_of_isStronglyFinal (sq.app _ u) _ hy' hv ?_ ?_
  · rw [hu', hm', Category.assoc, map_base, Category.assoc, overObjects.comp_mapSquare_base]
    simp only [u, overObjects.ofArrow, Equiv.symm_apply_apply, ← Category.assoc,
      overObjects.mk_base]
  · rw [hu', hm', homotopy_map, overObjects.homotopy_comp_mapSquare]
    simp only [u, overObjects.ofArrow, Equiv.symm_apply_apply, overObjects.homotopy_mk]

variable {C C' E E' : SSet.{u}} {qC : C ⟶ NDelta.{u} 1} {qC' : C' ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {qE' : E' ⟶ NDelta.{u} 1} [InnerFibration qC] [InnerFibration qC']
  [InnerFibration qE] [InnerFibration qE'] {hC : C ⟶ E} {h : hC ≫ qE = qC} {hC' : C' ⟶ E'}
  {h' : hC' ≫ qE' = qC'} {v : C ⟶ C'} {k : E ⟶ E'}

/-- The underlying infinity-category of an infinity-category over `N(Δᵒᵖ)`. -/
private noncomputable abbrev corollaQCat {X : SSet.{u}} (q : X ⟶ NDelta.{u} 1) [InnerFibration q] :
    SSet.QCat.{u} :=
  ⟨(fibre q (NDelta.corolla 1) : SSet.{u}), quasicategory_fibre q _⟩

/-- **Values of a right adjoint along an exchangeable square.** -/
theorem IsRightAdjointValue.map_of_isExchangeEquivalence (hv : v ≫ qC' = qC) (hk : k ≫ qE' = qE)
    (hsq : hC ≫ k = v ≫ hC')
    {G : corollaQCat qE ⟶ corollaQCat qC} {G' : corollaQCat qE' ⟶ corollaQCat qC'}
    (adj : InfinityCat.Adjunction (C := corollaQCat qC)
      (ObjectProperty.homMk (fibreMap hC h (NDelta.corolla 1))) G)
    (adj' : InfinityCat.Adjunction (C := corollaQCat qC')
      (ObjectProperty.homMk (fibreMap hC' h' (NDelta.corolla 1))) G')
    (hex : IsExchangeEquivalence adj adj'
      (ObjectProperty.homMk (fibreMap v hv (NDelta.corolla 1)))
      (ObjectProperty.homMk (fibreMap k hk (NDelta.corolla 1)))
      (fst _ Δ[1] ≫ fibreMap v hv (NDelta.corolla 1) ≫ fibreMap hC' h' (NDelta.corolla 1)))
    {c : C _⦋0⦌} {e : E _⦋1⦌} (he : IsRightAdjointValue hC h c e) :
    IsRightAdjointValue hC' h' (v.app _ c) (k.app _ e) := by
  obtain ⟨m, hmc, hme, hfin⟩ := he.exists_isFinalOver
  have w : fibreMap hC h (NDelta.corolla 1) ≫ fibreMap k hk (NDelta.corolla 1) =
      fibreMap v hv (NDelta.corolla 1) ≫ fibreMap hC' h' (NDelta.corolla 1) := by
    rw [← cancel_mono (deltaUnderlying 1 qE').ι]
    simp only [fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    rw [hsq]
  have hfin' := IsRightAdjointValue.of_isFinalOver (h := h')
    (arrowsFrom.isFinalOver_map_of_isExchangeEquivalence adj adj' _ _ w hex hfin)
  have hc : ((arrowsFrom.base _).app _ ((arrowsFrom.map w).app _ m)).1 = v.app _ c := by
    rw [← hmc, ← NatTrans.comp_app_apply, arrowsFrom.map_base]
    rfl
  refine (congrArg₂ (IsRightAdjointValue hC' h') hc ?_).mp hfin'
  rw [← hme, ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  have hh : arrowsFrom.homotopy (SSet.const (X := Δ[0]) ((arrowsFrom.map w).app _ m)) =
      arrowsFrom.homotopy (SSet.const (X := Δ[0]) m) ≫ fibreMap k hk (NDelta.corolla 1) :=
    (congrArg arrowsFrom.homotopy (const_comp (X := Δ[0]) m (arrowsFrom.map w)).symm).trans
      (arrowsFrom.homotopy_map w _)
  refine (congrArg (fun z => lift _ _ ≫ z ≫ (deltaUnderlying 1 qE').ι) hh).trans ?_
  simp only [fibreMap, Category.assoc, Subcomplex.lift_ι]

end InfinityCat
