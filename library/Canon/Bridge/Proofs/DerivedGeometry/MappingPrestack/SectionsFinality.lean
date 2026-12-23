import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PointPushforward
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.SectionsComparison
import Canon.Lemmas.InfinityCat.Proofs.SectionsUnderFree
import Canon.Lemmas.InfinityCat.Proofs.SectionsUnderTransport

/-!
# Maps out of the ground ring into the values of global sections

Let `Z` be a prestack over a field of characteristic zero whose quasi-coherent sheaves are
compactly generated, the compact objects being the dualisable ones, let `s` be its global
sections and `w` the edge from the pullback of `s` to the structure sheaf.  Pushforward to the
point is pointwise, so over an algebra `A` the value of `s` is final among the sections with an
arrow to the unit modules at the dg points of `Z` over the algebras under `A`.  The ground ring
being initial, transport along the values of `w` is then a weak equivalence from the families of
maps out of `k` into the values of `s` to those into these unit modules.

Route: gaitsgory-rozenblyum-vol1 p.181, with sections under a vertex in place of mapping spaces.

## Main results

* `DerivedGeometry.Prestack.exists_finalEdge_toPoint`: the edge `w`, final over the structure
  sheaf.
* `DerivedGeometry.Prestack.isWeakEquivalence_edgeValues`: the weak equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.LocalComma SSet.ArrowRetraction
open InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory)
open scoped Cardinal

noncomputable section

namespace InfinityCat

namespace MarkedPair

variable {X S K C : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {u : C ⟶ S}

/-- The values of a restriction are restricted values. -/
theorem valueMap_restriction (r : C ⟶ K) (h : r ≫ v = u) (b : (sectionsOver q v) _⦋0⦌) :
    valueMap ((restriction q r h).app _ b) = r ≫ valueMap b := by
  have e : lift (𝟙 C) (SSet.const ((restriction q r h).app _ b)) =
      lift (𝟙 C) (SSet.const b) ≫ C ◁ restriction q r h := by
    rw [lift_whiskerLeft, const_comp]
  rw [valueMap, e, Category.assoc, restriction_family, ← Category.assoc, lift_whiskerRight,
    Category.id_comp, valueMap, ← Category.assoc r, comp_lift, Category.comp_id, comp_const]

end MarkedPair

namespace LocalComma

variable {X S K Z : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K}
  {d : (sectionsOver q (z ≫ v)) _⦋0⦌}

/-- A pointwise final extension has at each point a strongly final object with the restricted
section and the restricted arrow. -/
theorem exists_isStronglyFinal_of_toComma {W : (restrictionComma q v z d) _⦋0⦌}
    (hW : IsPointwiseFinal ((toComma q v z d).app _ W)) (x : K _⦋0⦌) :
    ∃ w : (comma q v z d (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)) _⦋0⦌, IsStronglyFinal w ∧
      (overObjects.base _ _).app _ w =
        (restriction q (tripleEnd (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) (𝟙 K)) rfl).app _
          ((overObjects.base _ _).app _ W) ∧
      overObjects.homotopy (SSet.const w : (Δ[0] : SSet.{u}) ⟶ _) =
        overObjects.homotopy (SSet.const W : (Δ[0] : SSet.{u}) ⟶ _) ≫
          restriction q (tripleEnd (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) z) rfl := by
  have h : SSet.yonedaEquiv.symm x ≫ 𝟙 K = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) :=
    (Category.comp_id _).trans (SSet.yonedaEquiv_symm_zero x)
  let φ := toComma q v z d ≫ map q v z d (SSet.yonedaEquiv.symm x) h
  refine ⟨φ.app _ W, hW x _ h, ?_, ?_⟩
  · rw [← restriction_app_app (q := q) rfl (by rw [← Category.assoc, arrowTriplesMap_end]) rfl
      (arrowTriplesMap_end (SSet.yonedaEquiv.symm x) h (𝟙 K))]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (show φ ≫ overObjects.base _ _ = overObjects.base _ _ ≫
          restriction q (tripleEnd (𝟙 K) (𝟙 K)) rfl ≫ sliceMap q v (SSet.yonedaEquiv.symm x) h by
        simp only [φ, Category.assoc, map, toComma, restrictionSquare]
        rw [overObjects.comp_mapSquare_base, ← Category.id_comp (overObjects.mapSquare _ _ _ _),
          Category.assoc, overObjects.comp_mapSquare_base_assoc, Category.id_comp]) _) W
  · refine (congrArg overObjects.homotopy (const_comp W φ).symm).trans ?_
    refine (congrArg overObjects.homotopy (Category.assoc _ _ _).symm).trans ?_
    refine (overObjects.homotopy_comp_mapSquare _).trans ?_
    have hT : overObjects.homotopy ((SSet.const W : (Δ[0] : SSet.{u}) ⟶ _) ≫ toComma q v z d) =
        overObjects.homotopy (SSet.const W : (Δ[0] : SSet.{u}) ⟶ _) ≫
          restriction q (tripleEnd (𝟙 K) z) rfl := by
      unfold toComma restrictionSquare
      exact overObjects.homotopy_comp_mapSquare _
    refine (congrArg (· ≫ tripleMap q v z (SSet.yonedaEquiv.symm x) h) hT).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (overObjects.homotopy (SSet.const W) ≫ ·)
      (restriction_comp_eq _ _ _ (arrowTriplesMap_end (SSet.yonedaEquiv.symm x) h z)))

end LocalComma

end InfinityCat

namespace DerivedGeometry.Prestack

section Dictionary

variable {k : Type u} [CommRing k] [Algebra ℚ k] (hM : IsCoCartesianFibration (moduleFamilyProj k))

/-- The section of a sheaf has the modules of the sheaf. -/
theorem whiskerLeft_sectionsAlong_sheafFamily (X : Prestack k)
    {w : (dgPoints X : SSet.{u + 1}) ⟶ DGAlgebra k} (hw : dgPoints.algebra X = w) :
    (dgPoints X : SSet.{u + 1}) ◁ sectionsAlong hM X hw ≫ valuesOver (moduleOneProj k) w =
      sheafFamily X := by
  subst hw
  rw [← cancel_mono (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι,
    sectionsAlong, restriction_id, Category.comp_id, Category.assoc]
  exact (whiskerLeft_sectionsIso_inv hM X).trans (Subcomplex.lift_ι _ _).symm

/-- The values of the section of a sheaf are its modules. -/
theorem valueMap_sectionsAlong (X : Prestack k)
    {w : (dgPoints X : SSet.{u + 1}) ⟶ DGAlgebra k} (hw : dgPoints.algebra X = w)
    (x : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    valueMap ((sectionsAlong hM X hw).app _ x) = sheafValues x := by
  rw [sheafValues, ← whiskerLeft_sectionsAlong_sheafFamily hM X hw, valueMap, ← Category.assoc,
    lift_whiskerLeft, const_comp]

/-- A sheaf on the point has its values as modules. -/
theorem sheafValues_point (s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) :
    sheafValues s = dgPoints.algebra (point k) ≫ valuesOnPoint s := by
  have h := sheafValues_underlyingPullback (𝟙 (point k)) s
  rwa [underlyingPullback_id] at h

end Dictionary

variable {k : Type u} [Field k] [CharZero k] (Z : Prestack k)
  (hZ : InfinityCat.IsCompactlyGenerated.{u} (QCoh Z : SSet.{u + 1}))
  (hZc : ∀ x : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
    SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcohProj Z) x)

include hZ hZc in
/-- The edge from the pullback of the global sections to the structure sheaf is final among the
objects over the structure sheaf. -/
theorem exists_finalEdge_toPoint {O : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} (hO : IsUnitVertex (qcohProj Z) O.1)
    (hs : IsRightAdjointValueAt (underlyingPullback (toPoint Z)) O s) :
    ∃ w : Edge ((underlyingPullback (toPoint Z)).app _ s) (structureSheaf Z),
      IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge w)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨G, adj, -⟩ := exists_pushforward_toPoint hq Z hZ hZc
  obtain ⟨δ, i, w, hδ, hi, ⟨hw⟩⟩ := exists_edge_to_structureSheaf (toPoint Z) hO hs
  have := hZ.1
  have : Quasicategory (QCoh (point k) : SSet.{u + 1}) :=
    (underlyingQCat (qcohMonoidal hq (point k))).property
  have := quasicategory_overObjects (underlyingPullback (toPoint Z)) O
  have := (adj.isStronglyFinal_pointOfEdge_iff δ).1 ((isStronglyFinal_iff_isHomTerminal _).2 hδ)
  have := (isInvertibleEdge_iff_isIso_class i).1 hi
  refine ⟨w, (adj.isStronglyFinal_pointOfEdge_iff w).2 ?_⟩
  erw [← HomotopyCategory.homMk_comp_homMk hw.toTruncated,
    CategoryTheory.Adjunction.homEquiv_naturality_right]
  exact IsIso.comp_isIso' (by assumption) (Functor.map_isIso _ _)

/-- Transport along equal families of values. -/
theorem isWeakEquivalence_transport_of_eq {X S K C : SSet.{u}} {q : X ⟶ S} {c : X _⦋0⦌}
    {v : K ⟶ S} {u : C ⟶ S} [Quasicategory X] [Quasicategory S] [InnerFibration q]
    (hc : IsStronglyInitial (q.app _ c))
    (hfree : ∃ y : (sectionsUnder q c v) _⦋0⦌, ∀ x : K _⦋0⦌, IsCoCartesianEdge q
      (homotopyEdge (altSlice.pointCylinder c) ((sectionsUnder.family q c v).app _ (x, y))).edge)
    (r : C ⟶ K) (hr : r ≫ v = u) {N : (sectionsOver q u) _⦋0⦌}
    {w : (overObjects (restriction q r hr) N) _⦋0⦌} (hw : IsStronglyFinal w)
    {e : Δ[1] ⟶ sectionsOver q u}
    (he : overObjects.homotopy (SSet.const w : (Δ[0] : SSet.{u}) ⟶ _) = snd _ _ ≫ e)
    {mb : K ⟶ X} (hb : valueMap ((overObjects.base (restriction q r hr) N).app _ w) = mb)
    {mN : C ⟶ X} (hN : valueMap N = mN) {E : C ⊗ Δ[1] ⟶ X}
    (hE : C ◁ e ≫ valuesOver q u = E)
    (Ψ : mapOver mb (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)) ⟶
      mapOver mN (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)))
    (H : (C ⊗ mapOver mb (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X))) ⊗ Δ[1] ⟶
      altSlice (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X))
    (h₀ : ι₀ ≫ H = r ▷ _ ≫ mapOver.ev _ _) (hH : H ≫ altSlice.forget _ = fst C _ ▷ Δ[1] ≫ E)
    (h₁ : ι₁ ≫ H = C ◁ Ψ ≫ mapOver.ev _ _) : HigherCat.IsWeakEquivalence Ψ := by
  subst hb hN hE
  exact sectionsUnder.isWeakEquivalence_transport r hr hc hfree hw rfl he Ψ H h₀ hH h₁

include hZ hZc in
/-- **Global sections at the points over an algebra**: transport along the values of a final edge
`w` from the pullback of `s` to the structure sheaf is a weak equivalence on the families of maps
out of `k`. -/
theorem isWeakEquivalence_edgeValues {s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (w : Edge ((underlyingPullback (toPoint Z)).app _ s) (structureSheaf Z))
    (hw : IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge w)))
    (A : (DGAlgebra k) _⦋0⦌) :
    let σ : (Δ[0] : SSet.{u + 1}) ⟶ dgPoints (point k) :=
      SSet.const ((pointOfAlgebra (k := k)).app _ A)
    let fg := altSlice.forget
      (SSet.const (groundSingle k) : (Δ[0] : SSet.{u + 1}) ⟶ singleModules k)
    let aO := tripleEnd σ (𝟙 (dgPoints (point k) : SSet.{u + 1})) ≫ dgPoints.algebra (point k)
    let pT := tripleEnd σ (dgPointsMap (toPoint Z))
    ∀ (Ψ : mapOver (aO ≫ valuesOnPoint s) fg ⟶
        mapOver (pT ≫ dgPoints.algebra Z ≫ unitObjectsSection k) fg)
      (H : (arrowTriples σ (dgPointsMap (toPoint Z)) ⊗ mapOver (aO ≫ valuesOnPoint s) fg) ⊗ Δ[1] ⟶
        altSlice (SSet.const (groundSingle k) : (Δ[0] : SSet.{u + 1}) ⟶ singleModules k)),
      ι₀ ≫ H = toSlice σ (dgPointsMap (toPoint Z)) ▷ _ ≫ mapOver.ev _ _ →
      H ≫ fg = fst _ _ ▷ Δ[1] ≫ pT ▷ Δ[1] ≫ edgeValues w →
      ι₁ ≫ H = arrowTriples σ (dgPointsMap (toPoint Z)) ◁ Ψ ≫ mapOver.ev _ _ →
      HigherCat.IsWeakEquivalence Ψ := by
  intro σ fg aO pT Ψ H h₀ hH h₁
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleObjects (k := k)
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hM := hq.1
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hM.of_isPullback isPullback_moduleOneProj
  have := hq₁.1
  obtain ⟨G, adj, -⟩ := exists_pushforward_toPoint hq Z hZ hZc
  obtain ⟨g⟩ := hw.nonempty_edge (adj.counitObject (structureSheaf Z))
  have hpw : IsPointwiseFinal ((toComma (moduleOneProj k) (dgPoints.algebra (point k))
      (dgPointsMap (toPoint Z)) _).app _
        ((extensionsMap hM (toPoint Z) rfl (structureSheaf Z)).app _
          (SSet.yonedaEquiv (overObjects.pointOfEdge w)))) :=
    (isPointwiseFinal_counitObject_toPoint hq Z hZ hZc adj (structureSheaf Z)).of_invertible
      hq₁.1 (IsInvertibleEdge.map (IsInvertibleEdge.map
        ((adj.isStronglyFinal_counitObject _).isInvertibleEdge hw g) _) _)
  obtain ⟨wA, hwA, hb, he⟩ :=
    exists_isStronglyFinal_of_toComma hpw ((pointOfAlgebra (k := k)).app _ A)
  let hz := algebra_eq_dgPointsMap_comp (toPoint Z) (rfl : dgPoints.algebra (point k) = _)
  have hW : (overObjects.base _ _).app _
      ((extensionsMap hM (toPoint Z) rfl (structureSheaf Z)).app _
        (SSet.yonedaEquiv (overObjects.pointOfEdge w))) =
      (sectionsAlong hM (point k) rfl).app _ s := by
    rw [← NatTrans.comp_app_apply, extensionsMap,
      ← Category.id_comp (overObjects.mapSquare _ _ _ _), Category.assoc,
      overObjects.comp_mapSquare_base, Category.id_comp, NatTrans.comp_app_apply,
      overObjects.base_app_pointOfEdge]
  have hWe : overObjects.homotopy (SSet.const ((extensionsMap hM (toPoint Z) rfl
        (structureSheaf Z)).app _ (SSet.yonedaEquiv (overObjects.pointOfEdge w))) :
          (Δ[0] : SSet.{u + 1}) ⟶ _) =
      snd _ _ ≫ SSet.yonedaEquiv.symm w.edge ≫ sectionsAlong hM Z hz := by
    rw [← const_comp, extensionsMap, overObjects.homotopy_comp_mapSquare,
      ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, overObjects.homotopy_pointOfEdge,
      Category.assoc]
  have hu : unitObjectsSection k ≫ moduleOneProj k = 𝟙 _ := by
    rw [unitObjectsSection, Subcomplex.lift_ι_assoc, unitSection_algebra]
  have hc : (unitObjectsSection k).app _ (algebraVertex (groundSemifree k)) = groundSingle k :=
    Subtype.ext (unitSection_algebraVertex (groundSemifree k))
  refine isWeakEquivalence_transport_of_eq ?_
    (sectionsUnder.exists_free (unitObjectsSection k) hu (fun e => ?_)
      (isStronglyInitial_groundSemifree k) hc aO)
    (toSlice σ (dgPointsMap (toPoint Z))) _ hwA (e := SSet.yonedaEquiv.symm w.edge ≫
      sectionsAlong hM Z hz ≫ restriction (moduleOneProj k) pT rfl) ?_ ?_ ?_ ?_ Ψ H h₀ hH h₁
  · rw [← hc, ← NatTrans.comp_app_apply, hu]
    exact isStronglyInitial_groundSemifree k
  · exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hM isPullback_moduleOneProj _).1
      (isCoCartesianEdge_unitSection e)
  · rw [he, hWe, Category.assoc, Category.assoc]
  · rw [hb, hW, valueMap_restriction, valueMap_sectionsAlong, sheafValues_point, ← Category.assoc]
  · rw [valueMap_restriction, valueMap_sectionsAlong, sheafValues_structureSheaf]
  · rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, restriction_family, whisker_exchange_assoc, whisker_exchange_assoc,
      whiskerLeft_sectionsAlong_sheafFamily]
    rfl

end DerivedGeometry.Prestack

end
