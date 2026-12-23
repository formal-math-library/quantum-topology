import Canon.Lemmas.Algebra.SimplicialModules.UnitTensor
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PushAdjunction

/-!
# Unit and counit of transport along a weak equivalence

Call a map of simplicial algebras a homology equivalence when it is bijective on the homology of
the unnormalised chains.  Along such a map a lift of tuples is bijective on total homology, so the
derived unit and counit of transport are total quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.IsHomologyEquivAlgebraHom φ`.
* `DerivedGeometry.SimplicialModuleTuple.totalQuasiIsos_pushFlat`,
  `verticalQuasiIso_pushResolved_app`, `verticalQuasiIso_pushCounitApp`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory InfinityCat DerivedGeometry.Koszul
  SimplicialDifferential DirectSum

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)}

/-- A map of simplicial algebras that is bijective on the homology of the alternating sums of the
faces. -/
abbrev IsHomologyEquivAlgebraHom (φ : A ⟶ B) : Prop :=
  IsTotalEquiv (ringUnit (ringHomOf φ)) 0 0

/-- Being a homology equivalence does not depend on the presentation of the ends. -/
theorem isHomologyEquivAlgebraHom_of_eq {A' B' : SimplicialObject (CommAlgCat.{u} k)}
    {φ : A ⟶ B} {φ' : A' ⟶ B'} (hA : A' = A) (hB : B' = B)
    (h : φ' = eqToHom hA ≫ φ ≫ eqToHom hB.symm) (hφ : IsHomologyEquivAlgebraHom φ) :
    IsHomologyEquivAlgebraHom φ' := by
  subst hA hB
  obtain rfl : φ' = φ := by simpa using h
  exact hφ

variable {X Y : SimplicialModuleTuple k} (ε : X ⟶ Y)
  (hε : ∀ n, ModuleTuple.IsLevelLift (ε.hom.app n))
  {a : Fin (X.obj.obj (op ⦋0⦌)).index.card} {j : Fin (Y.obj.obj (op ⦋0⦌)).index.card}

include hε in
/-- **A lift along a homology equivalence of algebras is bijective on total homology.** -/
theorem isHomologyEquiv_of_levelLift
    (hφ : IsHomologyEquivAlgebraHom ((toSimplicialAlgebra k).map ε))
    (h : fibre (ε.hom.app (op ⦋0⦌)).indexHom j = {a}) :
    IsHomologyEquiv (X.totalDifferential a) (Y.totalDifferential j) (totalHomAt ε h) := by
  rw [← isTotalQuasiIsoAt_iff ε h, ← isTotalEquiv_homAt_iff ε h]
  exact IsTotalEquiv.of_baseChange (v := ringMap ε) (X.isLevelwiseSemifree_moduleAt a)
    (differentialAt_comp_homAt ε h) (smulHom_homAt_bijective hε h) hφ

variable {φ : A ⟶ B}

/-- The map to a restricted complex is a total quasi-isomorphism when its map of totalizations
is one. -/
theorem totalQuasiIsos_flatHom {X : (base k).Fiber (singleBase A)}
    {Y : (base k).Fiber (singleBase B)} (h : X.1 ⟶ Y.1)
    (hφ : (base k).IsHomLift (pushBase φ) h)
    (hh : IsHomologyEquiv (X.1.totalDifferential (onlyPosition X))
      (Y.1.totalDifferential (onlyPosition Y)) (totalHomAt h (fibre_onlyPosition h φ hφ))) :
    totalQuasiIsos (algebraRing A) (flatHom φ h hφ) := by
  let eX := AddEquiv.ofBijective (totalValue X) bijective_totalValue
  let eY := AddEquiv.ofBijective (totalValue Y) bijective_totalValue
  have key : ∀ x, totalHomAt h (fibre_onlyPosition h φ hφ) (totalValue X x) =
      totalValue Y (totalHom _ (sumHom (flatHom φ h hφ)) x) := fun x => by
    refine DFinsupp.ext fun p => ?_
    refine (totalHom_apply _ _ _ p).trans (Eq.trans ?_ (totalValue_apply _ p).symm)
    refine Eq.trans ?_ (congrArg (valueSum Y (op ⦋p⦌)) (totalHom_apply _ _ x p)).symm
    refine Eq.trans ?_ (valueSum_flatHom φ h hφ _ _).symm
    exact congrArg (levelHom h (fibre_onlyPosition h φ hφ) _) (totalValue_apply x p)
  refine IsHomologyEquiv.of_square (F := eX.symm.toAddMonoidHom) (F' := eY.symm.toAddMonoidHom)
    eX.symm.bijective eY.symm.bijective (fun x => ?_) (fun x => ?_) (fun x => ?_) hh
  · obtain ⟨x, rfl⟩ := eX.surjective x
    exact (congrArg eX.symm (totalValue_totalMap x)).symm.trans
      ((eX.symm_apply_apply _).trans (congrArg _ (eX.symm_apply_apply x).symm))
  · obtain ⟨x, rfl⟩ := eY.surjective x
    exact (congrArg eY.symm (totalValue_totalMap x)).symm.trans
      ((eY.symm_apply_apply _).trans (congrArg _ (eY.symm_apply_apply x).symm))
  · obtain ⟨x, rfl⟩ := eX.surjective x
    exact (congrArg _ (eX.symm_apply_apply x)).trans
      ((eY.symm_apply_apply _).symm.trans (congrArg eY.symm (key x)).symm)

/-- A map of complexes is a total quasi-isomorphism when its resolution is one. -/
theorem totalQuasiIsos_of_fibreResolution_map {K L : ModuleComplex (algebraRing A)} (f : K ⟶ L)
    (hf : verticalQuasiIso k ((fibreResolution A).map f).1) : totalQuasiIsos (algebraRing A) f :=
  totalQuasiIsos_of_comp (quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit K))
    (((resolutionCounit A).naturality f) ▸ (totalQuasiIsos _).comp_mem _ _
      ((verticalQuasiIso_iff_fibreComplex _).1 hf)
      (quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit L)))

/-- The second of two maps over `A` is a total quasi-isomorphism when the first and the composite
are. -/
theorem verticalQuasiIso_of_comp {X Y Z : (base k).Fiber (singleBase A)} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : verticalQuasiIso k f.1) (hfg : verticalQuasiIso k (f ≫ g).1) :
    verticalQuasiIso k g.1 :=
  (verticalQuasiIso_iff_fibreComplex g).2 (totalQuasiIsos_of_comp
    ((verticalQuasiIso_iff_fibreComplex f).1 hf)
    ((fibreComplex A).map_comp f g ▸ (verticalQuasiIso_iff_fibreComplex (f ≫ g)).1 hfg))

/-- A lift along a homology equivalence gives a total quasi-isomorphism to the restricted
complex. -/
theorem totalQuasiIsos_flatHom_of_levelLift {X : (base k).Fiber (singleBase A)}
    {Y : (base k).Fiber (singleBase B)} (ε : X.1 ⟶ Y.1)
    (hlev : ∀ n, ModuleTuple.IsLevelLift (ε.hom.app n))
    (hε : (base k).IsHomLift (pushBase φ) ε) (hφ : IsHomologyEquivAlgebraHom φ) :
    totalQuasiIsos (algebraRing A) (flatHom φ ε hε) := by
  have hbase : (toSimplicialAlgebra k).map ε =
      eqToHom (fibre_algebra X) ≫ φ ≫ eqToHom (fibre_algebra Y).symm := by
    have h := congrArg Prod.fst (IsHomLift.fac' (base k) (pushBase φ) ε)
    simpa using h
  exact totalQuasiIsos_flatHom ε hε (isHomologyEquiv_of_levelLift ε hlev
    (isHomologyEquivAlgebraHom_of_eq (fibre_algebra X) (fibre_algebra Y) hbase hφ)
      (fibre_onlyPosition ε φ hε))

variable (hφ : IsHomologyEquivAlgebraHom φ)
include hφ

/-- **The map to the restricted transport is a total quasi-isomorphism.** -/
theorem totalQuasiIsos_pushFlat (X : (base k).Fiber (singleBase A)) :
    totalQuasiIsos (algebraRing A) (pushFlat φ X) := by
  obtain ⟨Y, ε, hlev, hε⟩ := exists_levelwise_cocartesian X.1 X.2 (pushBase φ)
  let Y' : (base k).Fiber (singleBase B) :=
    ⟨Y, @IsHomLift.codomain_eq _ _ _ _ (base k) _ _ _ _ (pushBase φ) ε hε.toIsHomLift⟩
  let ν := Functor.IsCocartesian.codomainUniqueUpToIso (base k) (pushBase φ) (pushLift φ X) ε
  have hν : (base k).IsHomLift (𝟙 (singleBase B)) ν.hom :=
    Functor.IsCocartesian.map_isHomLift (base k) (pushBase φ) (pushLift φ X) ε
  let g : (pushFunctor φ).obj X ⟶ Y' := ⟨ν.hom, hν⟩
  have hfac : pushLift φ X ≫ g.1 = ε :=
    Functor.IsCocartesian.fac (base k) (pushBase φ) (pushLift φ X) ε
  have hg : totalQuasiIsos (algebraRing B) ((fibreComplex B).map g) := by
    refine (verticalQuasiIso_iff_fibreComplex g).1 ?_
    have : IsIso g.1 := ν.isIso_hom
    refine ⟨?_, isTotalQuasiIso_of_isIso g.1⟩
    rwa [show (base k).obj ((pushFunctor φ).obj X).1 = singleBase B from (pushObj φ X).2]
  have hlift : (base k).IsHomLift (pushBase φ) (pushLift φ X ≫ g.1) := hfac ▸ hε.toIsHomLift
  have heq : pushFlat φ X ≫ (restrictComplex φ).map ((fibreComplex B).map g) =
      flatHom φ (X := X) (Y := Y') ε hε.toIsHomLift :=
    (flatHom_comp φ (Y := (pushFunctor φ).obj X) (pushLift φ X) _ g hlift).trans
      (flatHom_congr φ _ hlift hfac hε.toIsHomLift)
  refine totalQuasiIsos_of_comp_right (totalQuasiIsos_restrictComplex_map φ hg) ?_
  exact heq.symm ▸ totalQuasiIsos_flatHom_of_levelLift (X := X) (Y := Y') ε hlev hε.toIsHomLift hφ

/-- The derived unit is a total quasi-isomorphism. -/
theorem verticalQuasiIso_pushResolved_app (X : (base k).Fiber (singleBase A)) :
    verticalQuasiIso k ((pushResolved φ).app X).1 :=
  verticalQuasiIso_fibreResolution_map (totalQuasiIsos_pushFlat hφ X)

/-- The derived counit is a total quasi-isomorphism. -/
theorem verticalQuasiIso_pushCounitApp (Y : (base k).Fiber (singleBase B)) :
    verticalQuasiIso k (pushCounitApp φ Y).1 :=
  (verticalQuasiIso_iff_fibreComplex _).2 (totalQuasiIsos_of_fibreResolution_map
    ((restrictComplex φ).map ((fibreComplex B).map (pushCounitApp φ Y)))
    (verticalQuasiIso_of_comp (verticalQuasiIso_pushResolved_app hφ ((restrictTuple φ).obj Y))
      (pushResolved_comp_restrictTuple_map φ Y ▸ verticalQuasiIso_fibreResolution_map
        (quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _)))))

end DerivedGeometry.SimplicialModuleTuple
