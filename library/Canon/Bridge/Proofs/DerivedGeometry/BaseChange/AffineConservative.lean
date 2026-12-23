import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.TransportConservative
import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.InfinityCat.Monadicity.Transfer

/-!
# Pushforward along affine maps is conservative

Let `j : U → X` be a map of prestacks whose map of dg points is affine and a left fibration.  At a
dg point of `X` pushforward is restriction of scalars of the value at the initial dg point of `U`
under it, and every dg point of `U` receives an edge from such a point.  Restriction of scalars is
conservative, so pushforward is (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.isConservative_affinePushforward`: the statement.
* `DerivedGeometry.Prestack.hasPointwisePushforward_and_forall_adjoint`: with what pushforward
  along an affine map gives to base change.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat InfinityCat.MarkedPair InfinityCat.LocalComma DerivedGeometry

noncomputable section

namespace DerivedGeometry.Prestack

/-- The images of an edge under equal composites. -/
theorem edge_map_map_eq {A B B' C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'}
    {g' : B' ⟶ C} {a b : A _⦋0⦌} (e : Edge a b) (h : f ≫ g = f' ≫ g') :
    ((e.map f).map g).edge = ((e.map f').map g').edge :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge

variable {k : Type u} [Field k] [CharZero k] {U X : Prestack k} (j : U ⟶ X)
  (hj : leftFibrations (dgPointsMap j))
  (haff : IsAffineMorphism (dgPointsMap j))

include hj haff in
/-- **Pushforward along an affine map is conservative.** -/
theorem isConservative_affinePushforward {hX : Quasicategory (QCoh X : SSet.{u + 1})}
    {hU : Quasicategory (QCoh U : SSet.{u + 1})}
    {G : (⟨_, hU⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX⟩}
    (adj : InfinityCat.Adjunction (C := ⟨_, hX⟩) (D := ⟨_, hU⟩)
      (ObjectProperty.homMk (underlyingPullback j)) G) :
    IsConservative G.hom := by
  have := hX
  have := hU
  have := quasicategory_dgAlgebra k
  have : Quasicategory (dgPoints X : SSet.{u + 1}) := quasicategory_dgPoints X
  have : Quasicategory (dgPoints U : SSet.{u + 1}) := quasicategory_dgPoints U
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  obtain ⟨G₀, adj₀, -, -, -, hval⟩ := exists_affinePushforward j hj haff hX hU
  refine IsConservative.of_areNaturallyEquivalent (f := G₀.hom) (fun a b e he => ?_)
    (adj₀.areNaturallyEquivalent_right adj (areNaturallyEquivalent_refl _))
  let E := e.map (sectionsIso hM U).inv
  have hval' : ∀ c, (E.map (sectionsOverValue (moduleOneProj k) (dgPoints.algebra U) c)).edge =
      ((e.map (underlyingEvaluation U c)).map (moduleFibreIso _).inv).edge := fun c =>
    edge_map_map_eq e (valueIn_eq (q := moduleOneProj k) (v := dgPoints.algebra U) c ▸
      sectionsIso_inv_comp_valueIn hM U c)
  suffices hE : IsInvertibleEdge E by
    refine isInvertibleEdge_of_edge_eq
      ((edge_map_map_eq e (f' := 𝟙 _) (g' := 𝟙 _)
        ((Iso.inv_hom_id (sectionsIso hM U)).trans (Category.comp_id _).symm)).trans ?_)
      (hE.map (sectionsIso hM U).hom)
    rfl
  have : Quasicategory (sectionsOver (moduleOneProj k) (dgPoints.algebra U) : SSet.{u + 1}) :=
    quasicategory_sectionsOver hq.1 _
  have hfib : ∀ s, Quasicategory
      (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) :=
    quasicategory_moduleOne exists_isPresentable_moduleCategory
  refine isInvertibleEdge_sectionsOver hq.1 E fun c₀ => ?_
  -- the initial point over the image of `c₀`, with an edge to `c₀`
  let y := (dgPointsMap j).app _ c₀
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_pointFibreProduct_iff (dgPointsMap j) y).1 (haff y)
  obtain ⟨o, -, hoy⟩ := exists_isStronglyInitial_slice y
  let w₀ := SSet.yonedaEquiv (Limits.pullback.lift (SSet.yonedaEquiv.symm c₀)
    (SSet.yonedaEquiv.symm o) (f := dgPointsMap j)
    (g := altSlice.forget (SSet.const y : Δ[0] ⟶ (dgPoints X : SSet.{u + 1})))
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hoy]))
  have hw₀ : (Limits.pullback.fst (dgPointsMap j)
      (altSlice.forget (SSet.const y : Δ[0] ⟶ (dgPoints X : SSet.{u + 1})))).app _ w₀ = c₀ := by
    rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst, Equiv.apply_symm_apply]
  obtain ⟨α₀⟩ := hw.nonempty_edge w₀
  let c := (Limits.pullback.fst (dgPointsMap j) (altSlice.forget _)).app _ w
  let α : Edge c c₀ := (α₀.map (Limits.pullback.fst (dgPointsMap j) _)).ofEq rfl hw₀
  -- the value at `c` is detected by restriction of scalars
  obtain ⟨f, hf⟩ := hval hq y w hw
  obtain ⟨F, G', hF, ⟨aF⟩, -⟩ := exists_adjunction_transport_moduleOne f
    (fibreQCatAt hq _).property (fibreQCatAt hq _).property
  have hc : IsInvertibleEdge
      (E.map (sectionsOverValue (moduleOneProj k) (dgPoints.algebra U) c)) := by
    refine isConservative_of_adjunction_transport f hF aF _ ?_
    refine isInvertibleEdge_of_edge_eq
      (f := e.map ((underlyingEvaluation U c ≫ (moduleFibreIso _).inv) ≫ G'.hom))
      (congrArg (fun z => G'.hom.app (op ⦋1⦌) z) (hval' c)).symm ?_
    refine (isInvertibleEdge_map_iff_of_areNaturallyEquivalent (hf hF aF) e).1 ?_
    exact isInvertibleEdge_of_edge_eq (f := (e.map G₀.hom).map
      (underlyingEvaluation X y ≫ (moduleFibreIso _).inv)) rfl (he.map _)
  -- transport it to `c₀`
  obtain ⟨T, hT⟩ := hq.exists_isAssociatedFunctor (α.map (dgPoints.algebra U))
  exact (isInvertibleEdge_map_iff_of_areNaturallyEquivalent
    (areNaturallyEquivalent_valueIn_comp hq α rfl rfl (α.map (dgPoints.algebra U)) rfl hT) E).1
    (isInvertibleEdge_of_edge_eq
      (f := (E.map (sectionsOverValue (moduleOneProj k) (dgPoints.algebra U) c)).map T) rfl
      (hc.map T))

include hj haff in
/-- **Pushforward along an affine map** is pointwise, and every right adjoint of pullback
preserves small colimits and is conservative. -/
theorem hasPointwisePushforward_and_forall_adjoint (hX : Quasicategory (QCoh X : SSet.{u + 1}))
    (hU : Quasicategory (QCoh U : SSet.{u + 1})) :
    HasPointwisePushforward j ∧
      ∀ (G : (⟨_, hU⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX⟩)
        (_ : InfinityCat.Adjunction (C := ⟨_, hX⟩) (D := ⟨_, hU⟩)
          (ObjectProperty.homMk (underlyingPullback j)) G),
        SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom := by
  have := quasicategory_dgAlgebra k
  have := hX
  have := hU
  let _ := TwoCells.homCategoryQCat (⟨_, hU⟩ : SSet.QCat.{u + 1}) ⟨_, hX⟩
  obtain ⟨G₀, adj₀, -, hP, hcol, -⟩ := exists_affinePushforward j hj haff hX hU
  refine ⟨hP, fun G adj => ⟨?_, isConservative_affinePushforward j hj haff adj⟩⟩
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent
    (adj.areNaturallyEquivalent_right adj₀ (areNaturallyEquivalent_refl _))
  refine (preservesSmallColimits_iff _).2 fun L hL =>
    TwoCells.preservesColimitsOfShape_of_iso i.symm ?_
      ((preservesSmallColimits_iff _).1 hcol L hL)
  exact hasColimitsOfShape_of_isCocomplete (qcoh_stable_cocomplete
    (isCoCartesianFibration_moduleFamilyProj k) exists_isPresentable_moduleCategory
    (fun R => StableSheaves.isStableCategory_moduleCategory R)
    exists_adjunction_baseChange X).2.1 hL

end DerivedGeometry.Prestack
