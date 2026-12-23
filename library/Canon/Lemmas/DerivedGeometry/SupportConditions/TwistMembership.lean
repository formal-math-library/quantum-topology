import Canon.DerivedGeometry.PerfectStack
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.DerivedGeometry.SingularSupport.PairTensorSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap

/-!
# Twists by perfect sheaves preserve coherence with prescribed singular support

A perfect module is a retract up to homotopy of a finite semifree one, so its tensor product with
a coherent module with singular support in `N` is a retract of one with a finite semifree module,
and is coherent with singular support in `N`.  As evaluation of quasi-coherent sheaves is
symmetric monoidal, the twist of a coherent sheaf with prescribed singular support by a perfect
sheaf is again one.

## Main results

* `DerivedGeometry.isCoherentWithSupport_of_iso_tensor`: modules over one algebra.
* `DerivedGeometry.Prestack.mem_supportedCoherent_of_iso_tensor`: sheaves, up to isomorphism.
* `DerivedGeometry.Prestack.mem_supportedCoherent_of_isTensorTriple`: sheaves, any tensor product.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Modules

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
  {N : Set (PrimeSpectrum (DG.SingularityRing R.1))}

/-- **The tensor product of a coherent module with singular support in `N` and a perfect module
is coherent with singular support in `N`.** -/
theorem isCoherentWithSupport_of_iso_tensor {M P : SemifreeModule R.1.obj}
    (hM : haveI : Fact (IsSemifree R.1) := ⟨R.2⟩;
      M.toDGModule.IsCoherent ∧ DG.mapSupport M ⊆ N) (hP : P.toDGModule.IsPerfect)
    {z : (moduleCategory R) _⦋0⦌}
    (e : colourAt (modTensorCategory R) z ≅
      colourAt (modTensorCategory R) (moduleObject R M) ⊗
        colourAt (modTensorCategory R) (moduleObject R P)) :
    IsCoherentWithSupport R N ((moduleCategoryIncl R).app _ z) := by
  have : Fact (IsSemifree R.1) := ⟨R.2⟩
  obtain ⟨F, hF, i, hi, r, hr, hd⟩ := P.isPerfect_iff_isRetractOfFinite.1 hP
  let s : hoObj (moduleObject R P) ⟶ hoObj (moduleObject R F) :=
    SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) ⟨i, hi⟩)
  let t : hoObj (moduleObject R F) ⟶ hoObj (moduleObject R P) :=
    SSet.Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) ⟨r, hr⟩)
  have hst : s ≫ t = 𝟙 _ := by
    refine (homMk_chainMapEdge_comp _ _).trans (Eq.trans ?_ homMk_chainMapEdge_id)
    refine homMk_chainMapEdge_eq_iff.2 ?_
    rw [DGModule.homClass, DGModule.homClass, QuotientAddGroup.eq_iff_sub_mem,
      AddSubgroup.mem_addSubgroupOf]
    have h' := neg_mem hd
    rw [neg_sub] at h'
    exact h'
  let G := underlyingToColours (modTensorCategory R)
  have : G.IsEquivalence := isEquivalence_underlyingToColours (modTensorCategory R)
  let X := colourAt (modTensorCategory R) (moduleObject R M)
  have h := (isCoherentWithSupport_moduleObject_iff (pairTensor F M)).2
    (isCoherent_and_mapSupport_pairTensor_subset M hM.1 hM.2 F)
  let ι : colourAt (modTensorCategory R) (moduleObject R F) ⊗ X ≅
      colourAt (modTensorCategory R) (moduleObject R (pairTensor F M)) :=
    (eqToIso (colour_moduleObject F) ⊗ᵢ eqToIso (colour_moduleObject M)) ≪≫
      (pairTensorIso F M).symm ≪≫ eqToIso (colour_moduleObject _).symm
  let i' := e.hom ≫ (β_ _ _).hom ≫ G.map s ▷ X ≫ ι.hom
  let r' := ι.inv ≫ G.map t ▷ X ≫ (β_ _ _).inv ≫ e.inv
  have hir : i' ≫ r' = 𝟙 _ := by
    have hG : G.map s ≫ G.map t = 𝟙 _ :=
      (G.map_comp s t).symm.trans ((congrArg G.map hst).trans (G.map_id _))
    simp only [i', r', Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hG, id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id]
  exact h.of_retract (G.preimage i') (G.preimage r') (G.map_injective
    ((G.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (G.map_preimage i') (G.map_preimage r')).trans
      (hir.trans (G.map_id _).symm))))

end Modules

namespace Prestack

variable {Y : Prestack k} {N : SupportCondition Y}

/-- Quasi-coherent sheaves with their tensor product. -/
noncomputable abbrev sheafTensorCategory [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) (Y : Prestack k) :
    SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨(QCohTensor Y : SSet.{u + 1}), qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hY : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  {x D T : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hx : x ∈ (supportedCoherent Y N).obj (op ⦋0⦌))
  (hD : IsPerfectObject Y D)

include hY hx hD

/-- **The twist of a coherent sheaf with prescribed singular support by a perfect sheaf is one.** -/
theorem mem_supportedCoherent_of_iso_tensor
    (e : colourAt (sheafTensorCategory hq Y) T ≅
      colourAt (sheafTensorCategory hq Y) x ⊗ colourAt (sheafTensorCategory hq Y) D) :
    T ∈ (supportedCoherent Y N).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff T).2 fun y => ?_
  have hx' := (vertex_mem_fullSubcomplex_iff x).1 hx y
  rw [sectionValue_eq_underlyingEvaluation] at hx' ⊢
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (F : (QCohTensor Y : SSet.{u + 1}) ⟶ Mod v)
      (hF : IsSymMonFunctor (qcohProj Y) (modProj v) F)
      (S : Set (PrimeSpectrum (DG.SingularityRing (algebraOf v).1))),
      IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf v).1) →
      IsCoherentWithSupport (algebraOf v) S ((InfinityCat.underlyingMap F hF.1).app _ x).1.1 →
      (∀ a,
        ((tupleOf ((InfinityCat.underlyingMap F hF.1).app _ D).1.1).obj a).toDGModule.IsPerfect) →
      IsCoherentWithSupport (algebraOf v) S ((InfinityCat.underlyingMap F hF.1).app _ T).1.1 from
    key _ (evaluation Y y.1) (isSymMonFunctor_evaluation hq Y y.1) (N y) (hY y) hx' (hD y.1)
  intro v F hF S hnoeth hxS hDp
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  have : IsNoetherianRing (CommDGAlgCat.zeroHomology R.1) := hnoeth
  have hf : (sheafTensorCategory hq Y).IsSymmetricMonoidalFunctor (modTensorCategory R) F := hF
  obtain ⟨M, hM⟩ := exists_eq_moduleObject (R := R) ((InfinityCat.underlyingMap F hF.1).app _ x)
  obtain ⟨P, hP⟩ := exists_eq_moduleObject (R := R) ((InfinityCat.underlyingMap F hF.1).app _ D)
  rw [hM] at hxS
  rw [hP] at hDp
  let Φ := colourFunctor (isOperatorCategory_homotopyIndex (sheafTensorCategory hq Y))
    (isOperatorCategory_homotopyIndex (modTensorCategory R)) (ofSymMon hf)
  let c : ∀ a, Φ.obj (colourAt (sheafTensorCategory hq Y) a) ≅
      colourAt (modTensorCategory R) ((InfinityCat.underlyingMap F hF.1).app _ a) :=
    fun a => (underlyingToColoursIso hf).app (Truncated.HomotopyCategory.mk a)
  exact isCoherentWithSupport_of_iso_tensor (R := R)
    (z := (InfinityCat.underlyingMap F hF.1).app _ T)
    ((isCoherentWithSupport_moduleObject_iff M).1 hxS) (hDp ⟨0, Nat.one_pos⟩)
    ((c T).symm ≪≫ Φ.mapIso e ≪≫ (Functor.Monoidal.μIso Φ _ _).symm ≪≫
      ((c x ≪≫ eqToIso (congrArg (colourAt (modTensorCategory R)) hM)) ⊗ᵢ
        (c D ≪≫ eqToIso (congrArg (colourAt (modTensorCategory R)) hP))))

/-- **Any tensor product of a coherent sheaf with prescribed singular support and a perfect sheaf
is one.** -/
theorem mem_supportedCoherent_of_isTensorTriple {p : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌}
    {r₀ : Edge p x.1} {r₁ : Edge p D.1} {t : Edge p T.1}
    (h : (sheafTensorCategory hq Y).IsTensorTriple r₀ r₁ t) :
    T ∈ (supportedCoherent Y N).obj (op ⦋0⦌) := by
  obtain ⟨-, θ, -, -⟩ :=
    exists_iso_of_isTensorTriple (C := sheafTensorCategory hq Y) (a := x) (b := D) (w := T) h
  exact mem_supportedCoherent_of_iso_tensor hq hY hx hD θ.symm

end Prestack

end DerivedGeometry
