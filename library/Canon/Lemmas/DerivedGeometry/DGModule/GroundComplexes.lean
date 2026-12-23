import Canon.Lemmas.DerivedGeometry.DG.GroundHomology
import Canon.Lemmas.DerivedGeometry.DGModule.ScalarComplexes
import Canon.Lemmas.FurtherTheory.DeRhamLine.PlainComplexes

/-!
# Semifree modules over the ground ring, localised at the quasi-isomorphisms

The complexes of pieces of semifree modules over the ground ring, followed by a localisation of the
complexes of modules at the quasi-isomorphisms, are a localisation at the quasi-isomorphisms.

## Main definitions and results

* `DerivedGeometry.semifreePieces R`: semifree modules over `R`, as complexes over the ground ring;
* `DerivedGeometry.isLocalizationAt_semifreePieces`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat CobordismGeneral.Localisation

noncomputable section

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] (R : CommDGAlgCat.{u} k)

/-- Semifree modules as complexes of modules over the ground ring. -/
abbrev semifreePieces : SemifreeModuleCat R.obj ⥤ ChainComplex (ModuleCat.{u} k) ℤ :=
  inducedFunctor SemifreeModule.toDGModule ⋙ scalarComplex R.obj

/-- Complexes of modules over homology in degree zero, as complexes over the ground ring. -/
abbrev zeroHomologyToGround :
    ChainComplex (ModuleCat.{u} (CommDGAlgCat.zeroHomology R)) ℤ ⥤
      ChainComplex (ModuleCat.{u} k) ℤ :=
  (ModuleCat.restrictScalars.{u} (algebraMap k (CommDGAlgCat.zeroHomology R))).mapHomologicalComplex
    (ComplexShape.down ℤ)

variable {R} (hA : ∀ m < 0, R.obj.deg m = ⊥)

/-- The pieces of a dg module over homology in degree zero. -/
def piecesToDeg (P : DGModule (zeroHomologyAlgebra R)) :
    pieces (P.restrictScalars (toZeroHomologyHom hA)) ⟶
      (zeroHomologyToGround R).obj (degComplex P) where
  f n := ModuleCat.ofHom (X := (pieces (P.restrictScalars (toZeroHomologyHom hA))).X n)
    (Y := ((zeroHomologyToGround R).obj (degComplex P)).X n)
    { toFun := fun x => degMk n (pieceVal _ n x) (pieceVal_mem _ n x)
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => degVal_injective n (congrArg
        (fun r : (zeroHomologyAlgebra R).carrier => r • (show P.carrier from pieceVal _ n x))
        ((toZeroHomologyHom hA).toAlgHom.commutes c)) }
  comm' i j h := by
    obtain rfl : j + 1 = i := h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => degVal_injective j ?_)
    exact (degVal_d j _).trans (pieceVal_d _ rfl x).symm

/-- It is a quasi-isomorphism. -/
theorem quasiIso_piecesToDeg (P : DGModule (zeroHomologyAlgebra R)) :
    QuasiIso (piecesToDeg hA P) :=
  FurtherTheory.DeRhamLine.quasiIso_of_bijective _ fun n =>
    ⟨fun _ _ h => pieceVal_injective _ n (congrArg (degVal n) h), fun y =>
      (exists_pieceVal (P.restrictScalars (toZeroHomologyHom hA)) (degVal_mem n y)).imp
        fun _ h => degVal_injective n h⟩

/-- The pieces of a semifree module, mapped to those of its base change to homology in degree
zero. -/
def piecesToBaseChange : semifreePieces R ⟶ zeroBaseChange hA ⋙ zeroHomologyToGround R where
  app M := piecesMap (toBaseChangeHom (toZeroHomologyHom hA) M) ≫ piecesToDeg hA _
  naturality _ _ f := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext <| LinearMap.ext
    fun x => degVal_injective n (congrArg (fun g => g.toLinearMap (pieceVal _ n x))
      (toBaseChangeHom_naturality (toZeroHomologyHom hA) f.hom))

/-- For an algebra with homology in degree zero alone this is a quasi-isomorphism. -/
theorem quasiIso_piecesToBaseChange_app
    (hR : ∀ i : ℤ, i ≠ 0 → (DGModule.self R.obj).HomologyVanishes i) (M : SemifreeModuleCat R.obj) :
    QuasiIso ((piecesToBaseChange hA).app M) :=
  @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _
    (quasiIso_scalarComplex_map (quasiIsomorphisms_toBaseChangeHom hA hR M))
    (quasiIso_piecesToDeg hA _)

variable (k) in
/-- **Complexes over the ground ring are the localisation of its semifree modules.** -/
theorem isLocalizationAt_semifreePieces {D : SSet.{u + 1}} [Quasicategory D]
    {loc : nerve (ChainComplex (ModuleCat.{u} k) ℤ) ⟶ D}
    (hloc : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso (ModuleCat.{u} k)
      (ComplexShape.down ℤ))) loc) :
    IsLocalizationAt (nerveEdges (SemifreeModuleCat.quasiIsomorphisms (groundAlgebra k).obj))
      (nerveMap (semifreePieces (groundAlgebra k)) ≫ loc) := by
  have hA := (isSemifree_groundAlgebra k).deg_eq_bot
  have hR : ∀ i : ℤ, i ≠ 0 → (DGModule.self (groundAlgebra k).obj).HomologyVanishes i :=
    fun i hi x hx => ⟨0, zero_mem _, (map_zero (DGModule.self (groundAlgebra k).obj).d).trans
      (eq_zero_of_mem_groundDeg k hi hx.1).symm⟩
  obtain ⟨L, i, hL, hi⟩ := InfinityCat.exists_isLocalizationAt
    (nerveEdges (SemifreeModuleCat.quasiIsomorphisms (groundAlgebra k).obj))
  have : Quasicategory L := hL
  have h := FurtherTheory.DeRhamLine.isLocalizationAt_restrictScalars
    (RingEquiv.ofBijective _ bijective_algebraMap_zeroHomology_groundAlgebra) hloc
  obtain ⟨e, he, hne⟩ := exists_isEquivalence_zeroBaseChange hA hR hi h
  have h₁ := natEquiv_nerveMap_comp_of_app (loc := loc) hloc.1 (piecesToBaseChange hA)
    (quasiIso_piecesToBaseChange_app hA hR)
  refine isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hi he) ?_
  exact natEquiv_trans hne (natEquiv_symm h₁)

end DerivedGeometry

end
