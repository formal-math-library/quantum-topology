import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.NormalPairs
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.PointwiseCounit
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.ProperPushforward.SheafRing
import Canon.Lemmas.DerivedGeometry.ProperPushforward.SliceComparison
import Canon.Lemmas.DerivedGeometry.ProperPushforward.UnitClass
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# The homology of the pushforward of the structure sheaf at initial points

Let `g : X ⟶ Z` be a map whose path replacement has affine map of dg points, and `Q` the value at
the structure sheaf of a right adjoint of pullback along `g` on homotopy categories.  At a dg point
`z` of `Z` over `R`, with a point `w` over `P` initial among those of the replacement under `z`,
the counit identifies `Hₙ(Q)` at `z` with `Hₙ(P)`, linearly over `R ⟶ P`, naturally along edges of
`Z` and sending the unit to the map of algebras.  For the diagonal of the self product this is the
pointwise computation in Verdier's method for the dualising sheaf.

## Main definitions and results

* `DerivedGeometry.Prestack.replacementKappa`: the identification;
* `DerivedGeometry.Prestack.replacementKappa_smul`: it is semilinear;
* `DerivedGeometry.Prestack.replacementKappa_natural`: it is natural in the points;
* `DerivedGeometry.Prestack.replacementKappa_unit`: it carries the unit to the map of algebras;
* `DerivedGeometry.Prestack.replacementKappa_one`: so the class one goes to one.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E] {L : C ⥤ E} {G : E ⥤ C} (a : L ⊣ G) {P : C ⥤ D} {I : D ⥤ E}

/-- Restricting an adjunction along a fully faithful functor keeps transposes of
identifications. -/
theorem homEquiv_eqToHom_restrictFullyFaithful (hI : I.FullyFaithful) (e : L = P ⋙ I) {O : C}
    {M : D} {N : E} (h : P.obj O = M) (h' : L.obj O = N) (hN : G.obj N = (I ⋙ G).obj M)
    (hN' : I.obj M = N) :
    a.homEquiv O N (eqToHom h') =
      (a.restrictFullyFaithful (Functor.FullyFaithful.id _) hI
          (eqToIso ((Functor.id_comp L).trans e)) (eqToIso (Functor.comp_id _).symm)).homEquiv O M
        (eqToHom h) ≫ eqToHom hN.symm := by
  subst e h hN'
  have hu := map_restrictFullyFaithful_unit_app a (Functor.FullyFaithful.id _) hI
    (L := P) (R := I ⋙ G) (Iso.refl (𝟭 C ⋙ P ⋙ I))
    (Iso.refl (I ⋙ G) : I ⋙ G ≅ (I ⋙ G) ⋙ 𝟭 C) O
  simpa [homEquiv_unit] using hu.symm

end CategoryTheory.Adjunction

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

section Initial

variable {W Z : Prestack k} (π : W ⟶ Z)

omit [CharZero k] in
/-- The algebra of the image of a point is that of the point. -/
theorem algebra_app_dgPointsMap {x : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    {P : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hP : (dgPoints.algebra W).app _ x = algebraVertex P) :
    (dgPoints.algebra Z).app _ ((dgPointsMap π).app _ x) = algebraVertex P :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) x) (dgPointsMap_algebra π)).trans hP

/-- The class of a dg point. -/
abbrev pointObj {Y : Prestack k} (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ((SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory :=
  HomotopyCategory.mk y

variable
  {G : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory}
  (a : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π)) ⊣ G)
  (hπ : SSet.leftFibrations (dgPointsMap π)) (haff : IsAffineMorphism (dgPointsMap π))
  {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  {w : (Limits.pullback (dgPointsMap π)
    (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Z : SSet.{u + 1})))) _⦋0⦌}
  (hw : IsStronglyInitial w) (n : ℤ)

include hπ haff hw in
/-- The counit of every right adjoint on homotopy categories is bijective at an initial point. -/
theorem bijective_counit_of_adjunction
    (M : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory) :
    Function.Bijective ((counitHomologyIn π G a.counit n (sliceHom π w)).app M).map := by
  obtain ⟨G₀, adj₀, -⟩ :=
    exists_affinePushforward π hπ haff (quasicategory_qcoh Z) (quasicategory_qcoh W)
  have key : ∀ (G₀' : ((SSet.truncation 2).obj (QCoh W : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory)
      (b : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback π)) ⊣ G₀'),
      Function.Bijective ((counitHomologyIn π G₀' b.counit n (sliceHom π w)).app M).map →
      Function.Bijective ((counitHomologyIn π G a.counit n (sliceHom π w)).app M).map := by
    intro G₀' b hb
    let θ := a.rightAdjointUniq b
    have h : (sheafHomologyIn n Z).map (Prod.mkHom (𝟙 _) (θ.hom.app M)) ≫
          (counitHomologyIn π G₀' b.counit n (sliceHom π w)).app M =
        (counitHomologyIn π G a.counit n (sliceHom π w)).app M := by
      refine (Functor.map_comp_pairTransfer (prod_sheafHomology_pullback π n) b.counit _ _).trans ?_
      simp only [θ, Adjunction.rightAdjointUniq_hom_app_counit]
      rfl
    rw [← h]
    exact hb.comp (RingModule.bijective_map
      ((sheafHomologyIn n Z).mapIso (Iso.prod (Iso.refl _) (θ.app M))).hom)
  exact key _ adj₀.homotopyCategoryAdjunction (bijective_counitHomologyIn π hπ haff adj₀ hw n M)

variable {Q : ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory}
  (v : Q ≅ G.obj (HomotopyCategory.mk (structureSheaf W)))
  {P : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hP : (dgPoints.algebra W).app _
    ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w) = algebraVertex P)

/-- The map from homology at `z` of a sheaf isomorphic to the pushforward of the structure sheaf
to that of the structure sheaf at the initial point. -/
abbrev initialTransfer :=
  (sheafHomologyIn n Z).map (Prod.mkHom (𝟙 (pointObj z)) v.hom) ≫
    (counitHomologyIn π G a.counit n (sliceHom π w)).app
      (HomotopyCategory.mk (structureSheaf W))

include hπ haff hw in
/-- The transfer at an initial point is bijective. -/
theorem bijective_initialTransfer :
    Function.Bijective (initialTransfer π a (w := w) n v).map := by
  exact RingModule.bijective_map_comp (RingModule.bijective_map
      ((sheafHomologyIn n Z).mapIso (Iso.prod (Iso.refl (pointObj z)) v)).hom)
    (bijective_counit_of_adjunction π a hπ haff hw n
      (HomotopyCategory.mk (structureSheaf W)))

/-- **Homology of the pushforward of the structure sheaf at an initial point**, against the
homology of the algebra of that point. -/
def initialKappa :
    ((sheafHomologyIn n Z).obj (HomotopyCategory.mk z, Q)).module ≃+ P.1.homologyModule n :=
  (AddEquiv.ofBijective (initialTransfer π a (w := w) n v).map
    (bijective_initialTransfer π a hπ haff hw n v)).trans (structureHomology n hP)

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Z).app _ z = algebraVertex R) (φ : R.1 ⟶ P.1)
  (hφ : (dgPoints.algebra Z).app _ (sliceArrow π w).edge = (algebraEdge φ).edge)

include hφ in
/-- The transfer at an initial point acts on the rings by the map of algebras. -/
theorem sheafRingEquiv_initialTransfer (r) :
    sheafRingEquiv n hP _ ((initialTransfer π a (w := w) n v).ring.hom r) =
      CommDGAlgCat.homologyZeroMap φ (sheafRingEquiv n hR Q r) := by
  change sheafRingEquiv n hP _ (((counitHomologyIn π G a.counit n (sliceHom π w)).app
    (HomotopyCategory.mk (structureSheaf W))).ring.hom
      (((sheafHomologyIn n Z).map (Prod.mkHom (𝟙 (pointObj z)) v.hom)).ring.hom r)) = _
  refine (sheafRingEquiv_counitHomologyIn n π G a.counit (sliceArrow π w) φ hR hP
    (algebra_app_dgPointsMap π hP) hφ _ _).trans ?_
  exact congrArg _ (sheafRingEquiv_map_id n hR v.hom r)

include hφ in
set_option synthInstance.maxHeartbeats 100000 in
/-- The identification at an initial point is semilinear. -/
theorem initialKappa_smul (r : ((sheafHomologyIn n Z).obj (HomotopyCategory.mk z, Q)).ring) (m) :
    initialKappa π a hπ haff hw n v hP (r • m) =
      CommDGAlgCat.homologyZeroMap φ (sheafRingEquiv n hR Q r) •
        initialKappa π a hπ haff hw n v hP m := by
  refine (congrArg (structureHomology n hP)
    ((initialTransfer π a (w := w) n v).map_smul r m)).trans ?_
  refine (structureHomology_smul n hP _ _).trans ?_
  rw [sheafRingEquiv_initialTransfer π a n v hP hR φ hφ]
  rfl

include hR hφ in
/-- The identification at an initial point carries the transpose of a map of structure sheaves to
the map of algebras. -/
theorem initialKappa_unit
    (m : ((sheafHomologyIn n Z).obj
      (HomotopyCategory.mk z, HomotopyCategory.mk (structureSheaf Z))).module) :
    initialKappa π a hπ haff hw n v hP (((sheafHomologyIn n Z).map
      (Prod.mkHom (𝟙 (pointObj z))
        (a.homEquiv _ _ (eqToHom (mapHomotopyCategory_structureSheaf π)) ≫ v.inv))).map m) =
      CommDGAlgCat.homologyModuleMap φ n (structureHomology n hR m) := by
  have h := Functor.map_comp_map_comp_pairTransfer (prod_sheafHomology_pullback π n) a.counit
    (z := pointObj z)
    (x := pointObj ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w))
    (sliceHom π w) (a.homEquiv _ _ (eqToHom (mapHomotopyCategory_structureSheaf π)) ≫ v.inv) v.hom
    (mapHomotopyCategory_structureSheaf π) (by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (a.homEquiv_counit _ _ _).symm.trans ((a.homEquiv _ _).symm_apply_apply _))
  refine (congrArg (fun q => structureHomology n hP (q.map m)) h).trans ?_
  refine (structureHomology_eqToHom n (algebra_app_dgPointsMap π hP) hP
    ((Functor.congr_obj (prod_sheafHomology_pullback π n) (pointObj
        ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w), _)).trans
      (congrArg (fun O => (sheafHomologyIn n W).obj (pointObj
        ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w), O))
          (mapHomotopyCategory_structureSheaf π)))
    (((sheafHomologyIn n Z).map (Prod.mkHom (sliceHom π w)
      (𝟙 (HomotopyCategory.mk (structureSheaf Z))))).map m)).trans ?_
  exact structureHomology_map n (sliceArrow π w) φ hR (algebra_app_dgPointsMap π hP) hφ m

include hR hφ in
/-- The identification at initial points is natural along edges. -/
theorem exists_initialKappa_map {z' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {w' : (Limits.pullback (dgPointsMap π)
      (altSlice.forget (SSet.const z' : Δ[0] ⟶ (dgPoints Z : SSet.{u + 1})))) _⦋0⦌}
    (hw' : IsStronglyInitial w') {R' P' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR' : (dgPoints.algebra Z).app _ z' = algebraVertex R')
    (hP' : (dgPoints.algebra W).app _
      ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w') = algebraVertex P')
    (φ' : R'.1 ⟶ P'.1)
    (hφ' : (dgPoints.algebra Z).app _ (sliceArrow π w').edge = (algebraEdge φ').edge)
    (b : SSet.Edge z z') (ρ : R.1 ⟶ R'.1)
    (hρ : (dgPoints.algebra Z).app _ b.edge = (algebraEdge ρ).edge) :
    ∃ ψ : P.1 ⟶ P'.1,
      (∀ r, CommDGAlgCat.homologyZeroMap ψ (CommDGAlgCat.homologyZeroMap φ r) =
        CommDGAlgCat.homologyZeroMap φ' (CommDGAlgCat.homologyZeroMap ρ r)) ∧
      ∀ n m, initialKappa π a hπ haff hw' n v hP' (((sheafHomologyIn n Z).map
          (Prod.mkHom (HomotopyCategory.homMk b.toTruncated) (𝟙 Q))).map m) =
        CommDGAlgCat.homologyModuleMap ψ n (initialKappa π a hπ haff hw n v hP m) := by
  have := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (dgPoints Z : SSet.{u + 1}) := quasicategory_dgPoints Z
  obtain ⟨ν, hν⟩ := exists_edge_sliceVertices (dgPointsMap π) b hw rfl (sliceArrow π w) rfl
    (sliceArrow π w')
  obtain ⟨ψ, hψ⟩ := exists_algebraEdge_eq ((ν.map (dgPoints.algebra W)).ofEq hP hP')
  have hψ' : (dgPoints.algebra W).app _ ν.edge = (algebraEdge ψ).edge := hψ.symm
  have hψZ : (dgPoints.algebra Z).app _ (ν.map (dgPointsMap π)).edge = (algebraEdge ψ).edge :=
    (congrArg (fun g => g.app (op ⦋1⦌) ν.edge) (dgPointsMap_algebra π)).trans hψ'
  refine ⟨ψ, fun r => ?_, fun n m => ?_⟩
  · exact homologyZeroMap_comm_of_homMk hR (algebra_app_dgPointsMap π hP) hR'
      (algebra_app_dgPointsMap π hP') (sliceArrow π w) (sliceArrow π w') b
      (ν.map (dgPointsMap π)) hφ hφ' hρ hψZ
      (hν.trans (congrArg (_ ≫ ·) (SSet.Truncated.mapHomotopyCategory_homMk _ _))) r
  · have h := Functor.map_comp_pairTransfer_comm (prod_sheafHomology_pullback π n) a.counit
      (z := pointObj z) (z' := pointObj z')
      (x := pointObj ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w))
      (x' := pointObj ((Limits.pullback.fst (dgPointsMap π) (altSlice.forget _)).app _ w'))
      (c := sliceHom π w) (c' := sliceHom π w')
      (b := HomotopyCategory.homMk b.toTruncated) (a := HomotopyCategory.homMk ν.toTruncated)
      hν v.hom
    refine (congrArg (fun q => structureHomology n hP' (q.map m)) h).trans ?_
    exact structureHomology_map n ν ψ hP hP' hψ'
      ((initialTransfer π a (w := w) n v).map m)

end Initial

section Replacement

variable {X Z : Prestack k} (g : X ⟶ Z)

/-- Pullback along a map is pullback along the projection of its path replacement, then along the
constant paths. -/
theorem mapHomotopyCategory_pullback_replacement :
    mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) =
      mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback (pathReplacement.proj g))) ⋙
        mapHomotopyCategory
          ((SSet.truncation 2).map (underlyingPullback (pathReplacement.incl g))) := by
  refine Eq.trans ?_ (congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _))
  rw [← underlyingPullback_comp, pathReplacement.incl_proj]
  rfl

variable {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
    ((SSet.truncation 2).obj (QCoh Z : SSet.{u + 1})).HomotopyCategory}
  (a : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback g)) ⊣ G)

/-- Pullback along the constant paths is fully faithful on homotopy categories. -/
def inclFullyFaithful : (mapHomotopyCategory
    ((SSet.truncation 2).map (underlyingPullback (pathReplacement.incl g)))).FullyFaithful :=
  haveI : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  haveI : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  haveI : (mapHomotopyCategory
      ((SSet.truncation 2).map (underlyingPullback (pathReplacement.incl g)))).IsEquivalence :=
    isEquivalence_hoFunctor_map (pathReplacement.isEquivalence_underlyingPullback_incl g)
  Functor.FullyFaithful.ofFullyFaithful _

/-- The adjunction for the projection of the path replacement given by one for the map. -/
def replacementAdjunction :
    mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback (pathReplacement.proj g))) ⊣
      mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback (pathReplacement.incl g))) ⋙
        G :=
  a.restrictFullyFaithful (Functor.FullyFaithful.id _) (inclFullyFaithful g)
    (eqToIso ((Functor.id_comp _).trans (mapHomotopyCategory_pullback_replacement g)))
    (eqToIso (Functor.comp_id _).symm)

/-- The value at the structure sheaf of the right adjoint for the projection. -/
theorem replacement_obj_structureSheaf :
    G.obj (HomotopyCategory.mk (structureSheaf X)) =
      (mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback (pathReplacement.incl g))) ⋙
        G).obj (HomotopyCategory.mk (structureSheaf (pathReplacement g))) :=
  congrArg G.obj (congrArg
    (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1})))
    (Subtype.ext (pullback_structureSheaf (pathReplacement.incl g)) :
      (underlyingPullback (pathReplacement.incl g)).app _ (structureSheaf (pathReplacement g)) =
        structureSheaf X).symm)

variable (haff : IsAffineMorphism (dgPointsMap (pathReplacement.proj g)))
  {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  {w : (Limits.pullback (dgPointsMap (pathReplacement.proj g))
    (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Z : SSet.{u + 1})))) _⦋0⦌}
  (hw : IsStronglyInitial w) (n : ℤ)
  {P : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hP : (dgPoints.algebra (pathReplacement g)).app _
    ((Limits.pullback.fst (dgPointsMap (pathReplacement.proj g)) (altSlice.forget _)).app _ w) =
      algebraVertex P)

/-- **The homology at `z` of the pushforward of the structure sheaf is that of the algebra of an
initial point of the replacement under `z`.** -/
def replacementKappa :
    ((sheafHomologyIn n Z).obj (HomotopyCategory.mk z,
      G.obj (HomotopyCategory.mk (structureSheaf X)))).module ≃+ P.1.homologyModule n :=
  initialKappa (pathReplacement.proj g) (replacementAdjunction g a)
    (pathReplacement.leftFibrations_dgPoints g) haff hw n
    (eqToIso (replacement_obj_structureSheaf g)) hP

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Z).app _ z = algebraVertex R) (φ : R.1 ⟶ P.1)
  (hφ : (dgPoints.algebra Z).app _ (sliceArrow (pathReplacement.proj g) w).edge =
    (algebraEdge φ).edge)

include hφ in
set_option synthInstance.maxHeartbeats 100000 in
/-- **The identification is semilinear** along the map of the algebras. -/
theorem replacementKappa_smul (r : ((sheafHomologyIn n Z).obj (HomotopyCategory.mk z,
    G.obj (HomotopyCategory.mk (structureSheaf X)))).ring) (m) :
    replacementKappa g a haff hw n hP (r • m) =
      CommDGAlgCat.homologyZeroMap φ (sheafRingEquiv n hR _ r) •
        replacementKappa g a haff hw n hP m :=
  initialKappa_smul _ _ _ _ hw n _ hP hR φ hφ r m

include hR hφ in
/-- **The identification is natural along edges**, by one map of algebras in all degrees. -/
theorem replacementKappa_natural {z' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {w' : (Limits.pullback (dgPointsMap (pathReplacement.proj g))
      (altSlice.forget (SSet.const z' : Δ[0] ⟶ (dgPoints Z : SSet.{u + 1})))) _⦋0⦌}
    (hw' : IsStronglyInitial w') {R' P' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR' : (dgPoints.algebra Z).app _ z' = algebraVertex R')
    (hP' : (dgPoints.algebra (pathReplacement g)).app _
      ((Limits.pullback.fst (dgPointsMap (pathReplacement.proj g)) (altSlice.forget _)).app _ w') =
        algebraVertex P')
    (φ' : R'.1 ⟶ P'.1)
    (hφ' : (dgPoints.algebra Z).app _ (sliceArrow (pathReplacement.proj g) w').edge =
      (algebraEdge φ').edge)
    (b : SSet.Edge z z') (ρ : R.1 ⟶ R'.1)
    (hρ : (dgPoints.algebra Z).app _ b.edge = (algebraEdge ρ).edge) :
    ∃ ψ : P.1 ⟶ P'.1,
      (∀ r, CommDGAlgCat.homologyZeroMap ψ (CommDGAlgCat.homologyZeroMap φ r) =
        CommDGAlgCat.homologyZeroMap φ' (CommDGAlgCat.homologyZeroMap ρ r)) ∧
      ∀ n m, replacementKappa g a haff hw' n hP' (((sheafHomologyIn n Z).map
          (Prod.mkHom (HomotopyCategory.homMk b.toTruncated) (𝟙 _))).map m) =
        CommDGAlgCat.homologyModuleMap ψ n (replacementKappa g a haff hw n hP m) :=
  exists_initialKappa_map _ _ _ _ hw _ hP hR φ hφ hw' hR' hP' φ' hφ' b ρ hρ

include hR hφ in
/-- **The unit goes to the map of algebras**; so the class one goes to one. -/
theorem replacementKappa_unit
    (m : ((sheafHomologyIn n Z).obj
      (HomotopyCategory.mk z, HomotopyCategory.mk (structureSheaf Z))).module) :
    replacementKappa g a haff hw n hP (((sheafHomologyIn n Z).map
      (Prod.mkHom (𝟙 (pointObj z))
        (a.homEquiv _ _ (eqToHom (mapHomotopyCategory_structureSheaf g))))).map m) =
      CommDGAlgCat.homologyModuleMap φ n (structureHomology n hR m) := by
  refine Eq.trans ?_ (initialKappa_unit (pathReplacement.proj g) (replacementAdjunction g a)
    (pathReplacement.leftFibrations_dgPoints g) haff hw n
    (eqToIso (replacement_obj_structureSheaf g)) hP hR φ hφ m)
  refine congrArg (fun q => replacementKappa g a haff hw n hP (((sheafHomologyIn n Z).map
    (Prod.mkHom (𝟙 (pointObj z)) q)).map m)) ?_
  exact a.homEquiv_eqToHom_restrictFullyFaithful (inclFullyFaithful g)
    (mapHomotopyCategory_pullback_replacement g)
    (mapHomotopyCategory_structureSheaf (pathReplacement.proj g))
    (mapHomotopyCategory_structureSheaf g) (replacement_obj_structureSheaf g)
    (mapHomotopyCategory_structureSheaf (pathReplacement.incl g))

include hw in
/-- **The class one goes to one.** -/
theorem replacementKappa_one :
    replacementKappa g a haff hw 0 hP (((sheafHomologyIn 0 Z).map
      (Prod.mkHom (𝟙 (pointObj z))
        (a.homEquiv _ _ (eqToHom (mapHomotopyCategory_structureSheaf g))))).map
          (structureOne Z z)) =
      SemifreePair.oneClass P.1 := by
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq
    (((sliceArrow (pathReplacement.proj g) w).map (dgPoints.algebra Z)).ofEq
      (algebra_eq_pointAlgebra Z z) (algebra_app_dgPointsMap _ hP))
  refine (replacementKappa_unit g a haff hw 0 hP (algebra_eq_pointAlgebra Z z) φ hφ.symm _).trans ?_
  rw [structureOne, AddEquiv.apply_symm_apply]
  exact Subtype.ext (map_one (DGAlgCat.homologyMap φ.hom))

end Replacement

end DerivedGeometry.Prestack

end
