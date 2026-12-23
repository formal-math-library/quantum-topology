/-
The nerve of little cubes with an active map.
-/
import Canon.Lemmas.Checks.FactorizationHomology.CubeEnvelope.Pairs
import Canon.InfinityCat.LittleCubesAlgebras

/-!
# The nerve of little cubes with an active map

An object of `Pair n` has an arrow of pointed finite sets, from its cubes to the points.  On nerves
this gives the arrows of pointed finite sets and the little cubes, which agree at the sources.

## Main definitions and results

* `Checks.CubeEnvelope.arrow`: the arrow of pointed finite sets of an object.
* `Checks.CubeEnvelope.toArrows`, `Checks.CubeEnvelope.nerveToCubes`: the maps of nerves.
-/

open CategoryTheory Simplicial InfinityCat FactorizationHomology

noncomputable section

namespace Checks.CubeEnvelope

variable {n : ℕ}

/-- The map of pointed sets of an object. -/
def Pair.arrow (X : Pair n) : FinPtd.of.{1} X.size ⟶ FinPtd.of X.card :=
  fun c => some (X.index c)

/-- Forgetting the families commutes with the maps of pointed sets. -/
theorem Pair.arrow_comm {X Y : Pair n} (F : X.family ⟶ Y.family) :
    (CubeObj.forget X.number Y.number F).index ≫ Y.arrow =
      X.arrow ≫ (OperadicNerve.Fam.Hom.index F : FinPtd.of.{1} X.card ⟶ FinPtd.of Y.card) := by
  funext c
  have h := CubeObj.index_forget X.number Y.number F c
  rw [X.number_symm_fst] at h
  refine Eq.trans ?_ h
  refine Eq.trans ?_ Option.map_eq_bind.symm
  exact congrArg (Option.bind ((CubeObj.forget X.number Y.number F).index c))
    (funext fun c' => congrArg some (Y.number_symm_fst c').symm)

/-- The arrow of pointed sets of an object is functorial. -/
def arrow (n : ℕ) : Pair n ⥤ Arrow FinPtd.{1} where
  obj X := Arrow.mk X.arrow
  map {X Y} F := Arrow.homMk (CubeObj.forget X.number Y.number F).index
    (OperadicNerve.Fam.Hom.index F) (Pair.arrow_comm F)
  map_id X := by
    ext
    · exact congrArg CubeFam.Hom.index (CubeObj.forget_id X.number)
    · rfl
  map_comp {X Y Z} F G := by
    ext
    · exact (congrArg CubeFam.Hom.index
        (CubeObj.forget_comp X.number Y.number Z.number F G)).trans
          ((CubeFam.indexFunctor n).map_comp _ _)
    · exact funext fun i => OperadicNerve.Fam.Hom.index_comp F G i

/-- The functor to the little cubes forgets the families. -/
theorem underlying_toCubes_map {X Y : Pair n} (F : X ⟶ Y) :
    (CoherentNerve.underlying (toCubes n)).map F = CubeObj.forget X.number Y.number F := by
  have h : SimplicialCategory.homEquiv' X Y F = TopCat.toSSetObj₀Equiv.symm F :=
    OperadicNerve.Fam.homEquiv'_eq (X := X.family) (Y := Y.family) F
  rw [CoherentNerve.underlying_map, h]
  exact (CubeFam.homEquiv'_symm_eq _).trans rfl

/-- The functor to families of unions of cubes is the identity on morphisms. -/
theorem underlying_toFamilies_map {X Y : Pair n} (F : X ⟶ Y) :
    (CoherentNerve.underlying (toFamilies n)).map F = F := by
  rw [CoherentNerve.underlying_map]
  exact (SimplicialCategory.homEquiv' X.family Y.family).symm_apply_apply F

/-- Forgetting the families of a vertex of the simplicial set of morphisms. -/
theorem forget_homEquiv'_symm {X Y : Pair n} (s : (SimplicialCategory.sHom X Y) _⦋0⦌) :
    CubeObj.forget X.number Y.number ((SimplicialCategory.homEquiv' X Y).symm s) =
      (SimplicialCategory.homEquiv' X.cubes Y.cubes).symm (((toCubes n).map X Y).app _ s) := by
  refine (underlying_toCubes_map _).symm.trans ((CoherentNerve.underlying_map _ _).trans ?_)
  rw [Equiv.apply_symm_apply]
  rfl

/-- The arrow of pointed sets does not change along a path of morphisms. -/
theorem isConstantOnEdges_arrow : CoherentNerve.IsConstantOnEdges (arrow n) := by
  intro X Y e
  ext
  · have h := CubeFam.isConstantOnEdges_indexFunctor n (((toCubes n).map X Y).app _ e)
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply] at h
    exact (congrArg CubeFam.Hom.index (forget_homEquiv'_symm _)).trans
      (h.trans (congrArg CubeFam.Hom.index (forget_homEquiv'_symm _)).symm)
  · exact OperadicNerve.Fam.isConstantOnEdges_indexFunctor (CubeObj.points n)
      CubeObj.continuous_comp (X := X.family) (Y := Y.family) e

/-- The arrows of pointed sets of the objects, on nerves. -/
def toArrows (n : ℕ) : SimplicialNerve (Pair n) ⟶ nerve (Arrow FinPtd.{1}) where
  app d := ↾fun T => CoherentNerve.toNerveApp isConstantOnEdges_arrow d.unop.len T
  naturality d d' g := by
    ext T
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_arrow g.unop T

/-- The cubes of the objects, on nerves. -/
def nerveToCubes (n : ℕ) : SimplicialNerve (Pair n) ⟶ LittleCubesOperad.lift.{1} n where
  app _ := ↾fun T => ULift.up (EnrichedFunctor.comp SSet T (toCubes n))
  naturality _ _ _ := rfl

/-- The sources of the arrows are the pointed sets of the little cubes. -/
theorem toArrows_comp_left :
    toArrows n ≫ nerveMap Arrow.leftFunc = nerveToCubes n ≫ LittleCubesOperad.liftProj n := by
  ext d T
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  refine congrArg CubeFam.Hom.index ?_
  exact (underlying_toCubes_map _).symm.trans (CoherentNerve.underlying_comp_map T _ _).symm

/-- The targets of the arrows are the pointed sets of the families. -/
theorem toArrows_comp_right :
    toArrows n ≫ nerveMap Arrow.rightFunc =
      CoherentNerve.mapOfEnriched (toFamilies n) ≫
        OperadicNerve.proj (CubeObj.points n) CubeObj.continuous_comp := by
  ext d T
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_
  exact congrArg (OperadicNerve.Fam.Hom.index (X := Pair.family (T.obj ⟨⟨i⟩⟩))
      (Y := Pair.family (T.obj ⟨⟨j⟩⟩)))
    ((underlying_toFamilies_map _).symm.trans (CoherentNerve.underlying_comp_map T _ _).symm)

end Checks.CubeEnvelope
