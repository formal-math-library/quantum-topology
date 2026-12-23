import Canon.Lemmas.DerivedGeometry.ProperPushforward.SheafRing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SemilinearLift
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Intersection
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.Quasicategory.NerveArrows
import Canon.Lemmas.RingTheory.BaseChangeMap

/-!
# Homology of sheaves from an affine open to a smaller one

Along the arrow between the initial points of two nested affine opens the homology of a
quasi-coherent sheaf changes by base change of modules over `H₀`, and at an affine open the
homology of a coherent sheaf is finite over `H₀`.

## Main results

* `LinearMap.IsSemilinearBaseChange.isBaseChangeMap`: the two forms of base change agree.
* `DerivedGeometry.Prestack.isBaseChangeMap_sheafHomology_map`: base change.
* `DerivedGeometry.Prestack.finite_sheafHomology_of_mem_coherentObjects`: finiteness.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

/-- A semilinear base change is a base change map. -/
theorem LinearMap.IsSemilinearBaseChange.isBaseChangeMap {R S M N : Type u} [CommRing R]
    [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {f : M →ₛₗ[φ] N} (hf : f.IsSemilinearBaseChange) :
    φ.IsBaseChangeMap f.toAddMonoidHom where
  map_smul := f.map_smulₛₗ
  existsUnique P _ _ v hv := by
    let v' : M →ₛₗ[φ] P := { v with map_smul' := hv }
    exact ⟨hf.liftAlong (RingHom.id S) v' (RingHom.id_comp φ).symm,
      hf.liftAlong_apply _ v' _,
      fun w hw => hf.hom_ext fun x => (hw x).trans (hf.liftAlong_apply _ v' _ x).symm⟩

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The edge of values of a sheaf along a map of dg points is that of its section. -/
theorem qcohFamily_edge (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w) :
    (qcohFamily Y).app _ (e.edge, (SSet.Edge.id F).edge) = (sectionMap Y F).app _ e.edge := by
  have h : (sectionMap Y F).app _ e.edge = (qcohFamily Y).app _
      (e.edge, (SSet.const F : (dgPoints Y : SSet.{u + 1}) ⟶ _).app _ e.edge) := by
    rw [sectionMap_eq]
    rfl
  exact (h.trans (congrArg (fun x => (qcohFamily Y).app (op ⦋1⦌) (e.edge, x))
    (const_app_one_eq_σ F e.edge))).symm

/-- The map on homology of the values along a map of dg points is that of a map of pairs with
coCartesian edge over the map of algebras. -/
theorem exists_sheafHomology_map_eq {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge v w) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ∃ f : SemifreePair.ofVertex ((qcohSingle Y).app _ (v, F)) ⟶
        SemifreePair.ofVertex ((qcohSingle Y).app _ (w, F)),
      (sheafHomologyIn n Y).map (Prod.mkHom
        (HomotopyCategory.homMk (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1}))
          e.toTruncated) (𝟙 (HomotopyCategory.mk F))) = SemifreePair.ringHomologyMapIn n f ∧
      IsCoCartesianEdge (moduleFamilyProj k) (SemifreePair.edge f) ∧
      (dgPoints.algebra Y).app _ e.edge = (algebraEdge (SemifreePair.algMap f)).edge := by
  let t : SSet.Edge ((qcohSingle Y).app _ (v, F)) ((qcohSingle Y).app _ (w, F)) :=
    SSet.Edge.mk ((qcohSingle Y).app _ (e.edge, (SSet.Edge.id F).edge))
      ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 1 _).symm.trans
        (congrArg _ (Prod.ext e.src_eq (SSet.Edge.id F).src_eq)))
      ((SSet.δ_naturality_apply (qcohSingle Y) (n := 0) 0 _).symm.trans
        (congrArg _ (Prod.ext e.tgt_eq (SSet.Edge.id F).tgt_eq)))
  have hid : (HomotopyCategory.homMk (SSet.Edge.id F).toTruncated :
      HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})) F ⟶
        HomotopyCategory.mk F) = 𝟙 _ :=
    HomotopyCategory.homMk_id (V := (SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})) F
  refine ⟨SemifreePair.edgeMap t, ?_, ?_, ?_⟩
  · rw [← hid]
    exact sheafHomology_map_homMk (n := n) Y e (SSet.Edge.id F) t rfl
  · rw [SemifreePair.edge_edgeMap]
    have h : t.edge.1 = (sectionMap Y F).app _ e.edge :=
      (congrArg (fun g => g.app (op ⦋1⦌) (e.edge, (SSet.Edge.id F).edge))
        (qcohSingle_ι Y)).trans (qcohFamily_edge F e)
    rw [h]
    exact isCoCartesianEdge_sectionMap F e.edge
  · refine Eq.trans ?_ (moduleFamilyToAlgebra_edge _)
    rw [SemifreePair.edge_edgeMap]
    exact (congrArg (fun g => g.app (op ⦋1⦌) (e.edge, (SSet.Edge.id F).edge))
      (qcohSingle_algebra Y)).symm

/-- **Homology of a sheaf changes by base change** between nested affine opens. -/
theorem isBaseChangeMap_sheafHomology_map
    {P Q : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
    (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q)
    {v : (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
      {x | x.1.1 ∈ P} : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)
    {w : (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
      {x | x.1.1 ∈ Q} : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)
    (e : SSet.Edge v.1 w.1) (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    let m := (sheafHomologyIn n Y).map (Prod.mkHom
      (HomotopyCategory.homMk (V := (SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1}))
        e.toTruncated) (𝟙 (HomotopyCategory.mk F)))
    m.ring.hom.toRingHom.IsBaseChangeMap m.map := by
  obtain ⟨f, hf, hcc, halg⟩ := exists_sheafHomology_map_eq e F n
  have key : ∀ m, m = SemifreePair.ringHomologyMapIn n f →
      m.ring.hom.toRingHom.IsBaseChangeMap m.map := by
    rintro _ rfl
    exact ((SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange f
      (isFlatMap_of_edge hP hQ hv hw e halg)).1 hcc n).isBaseChangeMap
  exact key _ hf

/-- **Homology of a coherent sheaf at an affine open is finite.** -/
theorem finite_sheafHomology_of_mem_coherentObjects
    {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hv : IsAffineOpenPoint Y v.1.1)
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hF : F ∈ coherentObjects Y) (n : ℤ) :
    let M := (sheafHomologyIn n Y).obj (HomotopyCategory.mk v, HomotopyCategory.mk F)
    Module.Finite M.ring M.module := by
  intro M
  let P := SemifreePair.ofVertex ((qcohSingle Y).app _ (v, F))
  have h : valueTuple Y F v = oneTuple P.alg P.module := by
    rw [← tupleOf_sectionMap]
    have h' : (sectionMap Y F).app _ v = (qcohFamily Y).app _
        (v, (SSet.const F : (dgPoints Y : SSet.{u + 1}) ⟶ _).app _ v) := by
      rw [sectionMap_eq]
      rfl
    have hv' : (sectionMap Y F).app _ v = (qcohFamily Y).app _ (v, F) :=
      h'.trans (congrArg (fun x => (qcohFamily Y).app (op ⦋0⦌) (v, x)) (const_app_zero F v))
    rw [hv', show (qcohFamily Y).app _ (v, F) = ((qcohSingle Y).app _ (v, F)).1 from
      (congrArg (fun g => g.app (op ⦋0⦌) (v, F)) (qcohSingle_ι Y)).symm,
      ← SemifreePair.toSingle_ofVertex ((qcohSingle Y).app _ (v, F))]
    rfl
  have hfin := hF.2 v hv
  rw [h] at hfin
  exact (DGModule.hasFiniteHomology_iff_finite n).1 (hfin (0 : Fin 1) n)

end DerivedGeometry.Prestack

end
