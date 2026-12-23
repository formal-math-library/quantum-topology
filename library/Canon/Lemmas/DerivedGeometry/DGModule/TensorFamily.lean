import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationOperatorNerve
import Canon.Lemmas.InfinityCat.CoherentTransformation

/-!
# Tensor products of families of simplicial functors to modules

Simplicial functors `P a` to the semifree modules over `R`, one for each position, give a
simplicial functor to the tuples of modules and, through the semifree tensor product, a simplicial
functor to modules.  The universal multilinear maps from the tuples to the tensor products and
the projections of the tuples to their members are natural.

## Main definitions and results

* `DerivedGeometry.singleSpaces R`: modules as tuples with one position.
* `DerivedGeometry.familySpaces P`: the tuples of the values.
* `DerivedGeometry.tensorSpaces P`: the tensor products of the values.
* `DerivedGeometry.existsUnique_tensorSimplex`: their universal property.
* `DerivedGeometry.isNatural_familyProjection`, `DerivedGeometry.isNatural_tensorUniversal`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul
open CoherentNerve (sComp sId constSimplex)

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- A module as a tuple with one position. -/
abbrev oneOperators (M : SemifreeModule R.1.obj) : SemifreeOperators R.1 :=
  ⟨FinPtd.of 1, fun _ => M⟩

/-- Modules as tuples with one position. -/
noncomputable def singleSpaces :
    EnrichedFunctor SSet.{u} (semifreeModules R).Obj (operatorSpaces R).Obj where
  obj M := (oneOperators R M).space
  map M N := SSet.Subcomplex.lift ((semifreeModules R).hom M N).ι (by
    rintro d _ ⟨⟨F, hF⟩, rfl⟩ n θ
    exact (hF n θ).1)
  map_id _ := rfl
  map_comp _ _ _ := rfl

variable {R}

/-- The coefficients of a simplex of maps between tuples with one position. -/
theorem spaceCoefficients_singleSpaces {M N : (semifreeModules R).Obj} {d : SimplexCategoryᵒᵖ}
    (F : (sHom M N).obj d) :
    spaceCoefficients (X := oneOperators R M) (Y := oneOperators R N)
        (((singleSpaces R).map M N).app d F) =
      unfoldTuple (n := FinPtd.of 1) (P := fun _ => M) (Q := fun _ => N)
        fun _ => mapAdjoint F := by
  show (oneOperators R M).toTuple.constants d ≫ F.1.app d (𝟙 d) = _
  rw [← ofLevelHom_toMapSimplex F]
  refine ModuleTuple.Hom.ext (Category.comp_id _) (Category.id_comp _) fun j x => ?_
  exact SemifreeTuple.constants_comp_maps (X := oneTuple R M) (ofLevelHom (toMapSimplex F)) j x

/-- The coefficients of a simplex followed by a map of tuples. -/
theorem spaceCoefficients_sComp_constSimplex {X Y Z : SemifreeOperators R.1}
    {d : SimplexCategoryᵒᵖ} (s : (sHom X.space Y.space).obj d) (K : Y ⟶ Z) :
    spaceCoefficients (sComp s (constSimplex (P := Y.space) (Q := Z.space)
        ((operatorFunctor R).map K) d)) =
      spaceCoefficients s ≫ levelExtension K d :=
  spaceCoefficients_sComp s _

/-- The coefficients of a map of tuples followed by a simplex. -/
theorem spaceCoefficients_constSimplex_sComp {X Y Z : SemifreeOperators R.1}
    {d : SimplexCategoryᵒᵖ} (K : X ⟶ Y) (s : (sHom Y.space Z.space).obj d) :
    spaceCoefficients (sComp (constSimplex (P := X.space) (Q := Y.space)
        ((operatorFunctor R).map K) d) s) = K.1 ≫ spaceCoefficients s := by
  refine (spaceCoefficients_sComp _ _).trans ?_
  rw [spaceCoefficients_constSimplex]
  exact Category.assoc _ _ _

/-- The positions of the coefficients are those of the simplex. -/
theorem spaceCoefficients_indexHom {X Y : SemifreeOperators R.1} {d : SimplexCategoryᵒᵖ}
    (s : (sHom X.space Y.space).obj d) :
    (spaceCoefficients s).indexHom = (s.1.app d (𝟙 d)).indexHom :=
  Category.id_comp _

/-- The positions over which the projection to one position lies. -/
theorem fibre_rho (n : ℕ) (a : Fin n) (j : Fin 1) : fibre (FinPtd.rho.{u} n a) j = {a} := by
  ext b
  rw [mem_fibre, Finset.mem_singleton]
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  show (if b = a then some (0 : Fin 1) else none) = some (0 : Fin 1) ↔ b = a
  by_cases h : b = a <;> simp [h]

/-- All positions lie over the one of the fold map. -/
theorem fibre_fold (n : ℕ) (j : Fin 1) : fibre (FinPtd.fold.{u} n) j = Finset.univ := by
  ext b
  rw [mem_fibre]
  exact ⟨fun _ => Finset.mem_univ b, fun _ => congrArg some (Fin.fin_one_eq_zero j).symm⟩

/-- A multilinear map with its set of inputs replaced by an equal one. -/
theorem MultilinearMap.toFun_eqRec {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ}
    {M : Fin p → DGModule A} {S T : Finset (Fin p)} {N : DGModule B} (h : S = T)
    (f : MultilinearMap φ M S N) : (h ▸ f).toFun = f.toFun := by
  subst h
  rfl

/-- The projection of a tuple to one of its members. -/
noncomputable def tupleProjection (X : SemifreeOperators R.1) (a : Fin X.index.card) :
    X ⟶ oneOperators R (X.obj a) :=
  ⟨ModuleTuple.unaryHom (X := X.toModuleTuple) (Y := (oneOperators R (X.obj a)).toModuleTuple)
    (𝟙 R.1) (FinPtd.rho.{u} X.index.card a) (fun _ => a) (fibre_rho X.index.card a)
    (fun _ => ModuleTuple.toRestrictId (𝟙 _)), rfl⟩

/-- The projection at a level. -/
noncomputable def levelProjection (X : SemifreeOperators R.1) (a : Fin X.index.card)
    (d : SimplexCategoryᵒᵖ) : X.toTuple.level d ⟶ (oneOperators R (X.obj a)).toTuple.level d :=
  ModuleTuple.unaryHom (X := X.toTuple.level d) (Y := (oneOperators R (X.obj a)).toTuple.level d)
    (𝟙 _) (FinPtd.rho.{u} X.index.card a) (fun _ => a) (fibre_rho X.index.card a)
    (fun _ => ModuleTuple.toRestrictId (𝟙 _))

/-- The projection extends to the projection of a level. -/
theorem levelExtension_tupleProjection (X : SemifreeOperators R.1) (a : Fin X.index.card)
    (d : SimplexCategoryᵒᵖ) :
    levelExtension (tupleProjection X a) d = levelProjection X a d := by
  refine SemifreeTuple.hom_ext_constants (levelExtension_algHom _ d)
    (levelExtension_indexHom _ d) ((constants_levelExtension _ d).trans ?_)
  refine ModuleTuple.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) fun j x => ?_
  refine Eq.trans ?_ (SemifreeTuple.constants_comp_maps (levelProjection X a d) j x).symm
  rw [constants_eq_unfoldTuple]
  exact comp_unfoldTuple_maps (n := FinPtd.of 1) (P := fun _ => X.obj a)
    (Q := fun _ => X.obj a) _ (tupleProjection X a).1 j x

/-- At a level the projection is the projection. -/
theorem levelExtension_tupleProjection_maps {X : SemifreeOperators R.1} {a : Fin X.index.card}
    {d : SimplexCategoryᵒᵖ} {W : ModuleTuple.{u} k} (g : W ⟶ X.toTuple.level d) (j : Fin 1)
    (x : ∀ b, (W.obj b).Homog) :
    ((g ≫ levelExtension (tupleProjection X a) d).maps j).toFun x = (g.maps a).toFun x := by
  rw [levelExtension_tupleProjection]
  exact ModuleTuple.comp_unaryHom_maps (X := X.toTuple.level d)
    (Y := (oneOperators R (X.obj a)).toTuple.level d) (𝟙 _) (FinPtd.rho.{u} X.index.card a)
    (fun _ => a) (fibre_rho X.index.card a) (fun _ => ModuleTuple.toRestrictId (𝟙 _)) g j x

variable {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] {n : ℕ}
  (P : Fin n → EnrichedFunctor SSet.{u} A (semifreeModules R).Obj)

/-- The tuple of the values. -/
abbrev familyTuple (X : A) : SemifreeOperators R.1 :=
  ⟨FinPtd.of n, fun a => (P a).obj X⟩

/-- The projection of the tuple of values to one of them. -/
noncomputable abbrev familyProjection (X : A) (a : Fin n) :
    familyTuple P X ⟶ oneOperators R ((P a).obj X) :=
  tupleProjection (familyTuple P X) a

variable {P}

/-- The simplex of maps of tuples given by the values of a simplex. -/
theorem exists_familySimplex {X Y : A} {d : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d) :
    ∃ s : (sHom (familyTuple P X).space (familyTuple P Y).space).obj d,
      spaceCoefficients s =
        unfoldTuple (n := FinPtd.of n) (P := (familyTuple P X).obj) (Q := (familyTuple P Y).obj)
          fun a => mapAdjoint (((P a).map X Y).app d F) :=
  exists_spaceCoefficients_eq _ rfl

variable (P)

/-- The simplex of maps of tuples given by the values of a simplex. -/
noncomputable def familySimplex {X Y : A} {d : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d) :
    (sHom (familyTuple P X).space (familyTuple P Y).space).obj d :=
  (exists_familySimplex F).choose

/-- The coefficients of the simplex of values. -/
theorem spaceCoefficients_familySimplex {X Y : A} {d : SimplexCategoryᵒᵖ}
    (F : (sHom X Y).obj d) :
    spaceCoefficients (familySimplex P F) =
      unfoldTuple (n := FinPtd.of n) (P := (familyTuple P X).obj) (Q := (familyTuple P Y).obj)
        fun a => mapAdjoint (((P a).map X Y).app d F) :=
  (exists_familySimplex F).choose_spec

/-- A simplex of maps is the simplex of values when it keeps the positions and commutes with the
projections. -/
theorem eq_familySimplex {X Y : A} {d : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d)
    (s : (sHom (familyTuple P X).space (familyTuple P Y).space).obj d)
    (hI : (spaceCoefficients s).indexHom = 𝟙 _)
    (hs : ∀ a, sComp s (constSimplex (P := (familyTuple P Y).space)
        (Q := (oneOperators R ((P a).obj Y)).space)
        ((operatorFunctor R).map (familyProjection P Y a)) d) =
      sComp (constSimplex (P := (familyTuple P X).space)
          (Q := (oneOperators R ((P a).obj X)).space)
          ((operatorFunctor R).map (familyProjection P X a)) d)
        (((singleSpaces R).map _ _).app d (((P a).map X Y).app d F))) :
    s = familySimplex P F := by
  refine spaceCoefficients_injective ?_
  rw [spaceCoefficients_familySimplex]
  refine ModuleTuple.Hom.ext (spaceCoefficients_algHom s) hI fun a x => ?_
  have h := congrArg (fun C => (C.maps (0 : Fin 1)).toFun x)
    ((spaceCoefficients_sComp_constSimplex s (familyProjection P Y a)).symm.trans
      ((congrArg spaceCoefficients (hs a)).trans
        ((spaceCoefficients_constSimplex_sComp (familyProjection P X a) _).trans
          (congrArg ((familyProjection P X a).1 ≫ ·) (spaceCoefficients_singleSpaces _)))))
  exact ((levelExtension_tupleProjection_maps (spaceCoefficients s) (0 : Fin 1) x).symm.trans
    h).trans (comp_unfoldTuple_maps (n := FinPtd.of 1) (P := fun _ => (P a).obj X)
      (Q := fun _ => (P a).obj Y) (fun _ => mapAdjoint (((P a).map X Y).app d F))
      (familyProjection P X a).1 (0 : Fin 1) x)

/-- The simplex of values commutes with the projections. -/
theorem familySimplex_projection {X Y : A} {d : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d)
    (a : Fin n) :
    sComp (familySimplex P F) (constSimplex (P := (familyTuple P Y).space)
        (Q := (oneOperators R ((P a).obj Y)).space)
        ((operatorFunctor R).map (familyProjection P Y a)) d) =
      sComp (constSimplex (P := (familyTuple P X).space)
          (Q := (oneOperators R ((P a).obj X)).space)
          ((operatorFunctor R).map (familyProjection P X a)) d)
        (((singleSpaces R).map _ _).app d (((P a).map X Y).app d F)) := by
  refine spaceCoefficients_injective
    ((spaceCoefficients_sComp_constSimplex (familySimplex P F) (familyProjection P Y a)).trans
      (Eq.trans ?_ (spaceCoefficients_constSimplex_sComp (X := familyTuple P X)
        (Y := oneOperators R ((P a).obj X)) (Z := oneOperators R ((P a).obj Y))
        (familyProjection P X a) (((singleSpaces R).map _ _).app d
          (((P a).map X Y).app d F))).symm))
  erw [spaceCoefficients_familySimplex, spaceCoefficients_singleSpaces]
  refine ModuleTuple.Hom.ext ?_ ?_ fun j x => ?_
  · exact ((congrArg ((constIncl R.1).app d ≫ ·)
      (levelExtension_algHom (familyProjection P Y a) d)).trans
      (Category.comp_id _)).trans (Category.id_comp _).symm
  · exact ((congrArg (𝟙 _ ≫ ·) (levelExtension_indexHom (familyProjection P Y a) d)).trans
      (Category.id_comp _)).trans (Category.comp_id _).symm
  · refine (levelExtension_tupleProjection_maps _ j x).trans ?_
    exact (comp_unfoldTuple_maps (n := FinPtd.of 1) (P := fun _ => (P a).obj X)
      (Q := fun _ => (P a).obj Y) (fun _ => mapAdjoint (((P a).map X Y).app d F))
      (familyProjection P X a).1 j x).symm

/-- The simplices of values keep the positions. -/
theorem spaceCoefficients_familySimplex_indexHom {X Y : A} {d : SimplexCategoryᵒᵖ}
    (F : (sHom X Y).obj d) : (spaceCoefficients (familySimplex P F)).indexHom = 𝟙 _ := by
  rw [spaceCoefficients_familySimplex]
  rfl

/-- The simplices with given coefficients at the positions commute with the faces and
degeneracies. -/
theorem spaceCoefficients_unfoldTuple_map {m : FinPtd.{u}}
    {U V : Fin m.card → SemifreeModule R.1.obj} {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (s : (sHom (SemifreeOperators.space (R := R) ⟨m, U⟩)
      (SemifreeOperators.space (R := R) ⟨m, V⟩)).obj d)
    (t : (sHom (SemifreeOperators.space (R := R) ⟨m, U⟩)
      (SemifreeOperators.space (R := R) ⟨m, V⟩)).obj e)
    (Θ : ∀ a, (U a).toDGModule ⟶ DGModule.levelModule (V a) d)
    (Θ' : ∀ a, (U a).toDGModule ⟶ DGModule.levelModule (V a) e)
    (hs : spaceCoefficients (X := ⟨m, U⟩) (Y := ⟨m, V⟩) s = unfoldTuple Θ)
    (ht : spaceCoefficients (X := ⟨m, U⟩) (Y := ⟨m, V⟩) t = unfoldTuple Θ')
    (h : ∀ a, Θ a ≫ DGModule.levelModuleMap (V a) θ = Θ' a) :
    t = (sHom (SemifreeOperators.space (R := R) ⟨m, U⟩)
      (SemifreeOperators.space (R := R) ⟨m, V⟩)).map θ s := by
  refine spaceCoefficients_injective (ht.trans (Eq.trans ?_ (spaceCoefficients_map θ s).symm))
  rw [hs, ← funext h]
  exact (unfoldTuple_levelMap Θ θ).symm

/-- The simplices of values commute with the faces and degeneracies. -/
theorem familySimplex_map {X Y : A} {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (F : (sHom X Y).obj d) :
    familySimplex P ((sHom X Y).map θ F) =
      (sHom (familyTuple P X).space (familyTuple P Y).space).map θ (familySimplex P F) :=
  spaceCoefficients_unfoldTuple_map (m := FinPtd.of n) (U := (familyTuple P X).obj)
    (V := (familyTuple P Y).obj) θ _ _ _ _ (spaceCoefficients_familySimplex P F)
    (spaceCoefficients_familySimplex P _) fun a =>
      ((mapAdjoint_map θ (((P a).map X Y).app d F)).symm.trans
        (congrArg mapAdjoint (NatTrans.naturality_apply ((P a).map X Y) θ F).symm))

/-- The tuples of the values, as a simplicial functor. -/
noncomputable def familySpaces : EnrichedFunctor SSet.{u} A (operatorSpaces R).Obj where
  obj X := (familyTuple P X).space
  map X Y :=
    { app := fun _ => ↾fun F => familySimplex P F
      naturality := fun d e θ => by
        ext F
        exact familySimplex_map P θ F }
  map_id X := by
    ext d ⟨⟩
    refine (eq_familySimplex P (sId X d) (sId (familyTuple P X).space d) ?_ fun a => ?_).symm
    · exact (spaceCoefficients_indexHom _).trans rfl
    · rw [show ((P a).map X X).app d (sId X d) = sId ((P a).obj X) d from
        congrArg (fun φ => φ.app d PUnit.unit) ((P a).map_id X)]
      exact (CoherentNerve.sId_comp _).trans (CoherentNerve.sComp_id _).symm
  map_comp X Y Z := by
    ext d ⟨F, G⟩
    refine (eq_familySimplex P (sComp F G) (sComp (familySimplex P F) (familySimplex P G)) ?_
      fun a => ?_).symm
    · rw [spaceCoefficients_sComp]
      show (spaceCoefficients (familySimplex P F)).indexHom ≫
        ((familySimplex P G).1.app d (𝟙 d)).indexHom = _
      rw [← spaceCoefficients_indexHom, spaceCoefficients_familySimplex_indexHom,
        spaceCoefficients_familySimplex_indexHom]
      exact Category.id_comp _
    · exact (CoherentNerve.sComp_assoc _ _ _).trans
        ((congrArg (sComp _) (familySimplex_projection P G a)).trans
          ((CoherentNerve.sComp_assoc _ _ _).symm.trans
            ((congrArg (fun s => sComp s _) (familySimplex_projection P F a)).trans
              ((CoherentNerve.sComp_assoc _ _ _).trans (congrArg (sComp _)
                ((CoherentNerve.map_app_sComp (singleSpaces R) _ _).symm.trans
                  (congrArg _ (CoherentNerve.map_app_sComp (P a) F G).symm)))))))

/-- The projections are natural. -/
theorem isNatural_familyProjection (a : Fin n) :
    CoherentNerve.IsNatural (F₀ := familySpaces P) (F₁ := (P a).comp SSet (singleSpaces R))
      fun X => (operatorFunctor R).map (familyProjection P X a) :=
  fun _ _ _ F => (familySimplex_projection P F a).symm

/-! ### The tensor products of the values -/

/-- The tensor product of the values. -/
noncomputable abbrev tensorValue (X : A) : SemifreeModule R.1.obj :=
  semifreeTensor (𝟙 R.1.obj) (familyTuple P X).obj Finset.univ

/-- The universal multilinear map to the tensor product of the values. -/
noncomputable def tensorUniversal (X : A) : familyTuple P X ⟶ oneOperators R (tensorValue P X) :=
  ⟨⟨𝟙 R.1, FinPtd.fold.{u} n, fun j =>
    (fibre_fold n j).symm ▸ semifreeTensorMap (𝟙 R.1.obj) (familyTuple P X).obj Finset.univ⟩, rfl⟩

/-- The values of the universal map. -/
theorem tensorUniversal_maps (X : A) (j : Fin 1) :
    ((tensorUniversal P X).1.maps j).toFun =
      (semifreeTensorMap (𝟙 R.1.obj) (familyTuple P X).obj Finset.univ).toFun :=
  MultilinearMap.toFun_eqRec _ _

/-- At a level the universal map sends tuples of generators to generators. -/
theorem levelExtension_tensorUniversal_genTuple (X : A) (d : SimplexCategoryᵒᵖ) (j : Fin 1)
    (b : Gens (familyTuple P X).obj Finset.univ) :
    ((levelExtension (tensorUniversal P X) d).maps j).toFun
        (genTuple (M := (familyTuple P X).toTuple.levelModule d) b) =
      (((oneOperators R (tensorValue P X)).toTuple.levelModule d j).gen b).val := by
  refine (congrArg ((levelExtension (tensorUniversal P X) d).maps j).toFun
    (baseChangeElements_genTuple (familyTuple P X).obj ((constIncl R.1).app d).hom b).symm).trans ?_
  refine ((SemifreeTuple.constants_comp_maps (X := (familyTuple P X).toTuple)
    (levelExtension (tensorUniversal P X) d) j _).symm.trans ?_)
  rw [constants_levelExtension, constants_eq_unfoldTuple]
  refine (comp_unfoldTuple_maps (n := FinPtd.of 1) (P := fun _ => tensorValue P X)
    (Q := fun _ => tensorValue P X) _ (tensorUniversal P X).1 j _).trans ?_
  erw [tensorUniversal_maps, semifreeTensorMap_genTuple]
  exact SemifreeModule.toBaseChange_gen (M := tensorValue P X) ((constIncl R.1).app d).hom b

/-- A tuple of generators with its set of inputs replaced by an equal one has the same degree
and the same elements. -/
theorem sum_degree_genTuple_cast {B : CommDGAlgCat.{u} k} {p : ℕ}
    {M : Fin p → SemifreeModule B.obj}
    {S T : Finset (Fin p)} (h : S = T) (b : Gens M S) :
    (∑ a ∈ T, (genTuple (M := M) (Equiv.cast (congrArg (Gens M) h) b) a).degree) =
        ∑ a ∈ S, (genTuple (M := M) b a).degree ∧
      genTuple (M := M) (Equiv.cast (congrArg (Gens M) h) b) = genTuple (M := M) b := by
  subst h
  exact ⟨rfl, rfl⟩

/-- The universal map is strictly coCartesian in the family. -/
theorem isStrictlyCoCartesianPair_tensorUniversal (X : A) :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) ((constantFormsFunctor R).map (tensorUniversal P X)) := by
  have hfib : ∀ (d : SimplexCategoryᵒᵖ) (j : Fin 1),
      fibre (levelExtension (tensorUniversal P X) d).indexHom j = Finset.univ := fun d j => by
    rw [levelExtension_indexHom]
    exact fibre_fold.{u} n j
  refine isStrictlyCoCartesianPair_of_genTuple _
    (fun d j => Equiv.cast (congrArg (Gens (familyTuple P X).obj) (hfib d j).symm))
    fun d j b => ?_
  have h := sum_degree_genTuple_cast (M := (familyTuple P X).toTuple.levelModule d)
    (hfib d j).symm b
  refine DGModule.Homog.ext ?_ ?_
  · exact h.1.trans (sum_degree_genTuple (M := (familyTuple P X).toTuple.levelModule d) b)
  · exact (congrArg ((levelExtension (tensorUniversal P X) d).maps j).toFun h.2).trans
      (levelExtension_tensorUniversal_genTuple P X d j b)

/-- **The simplices of maps out of a tensor product** are those of multilinear maps out of the
tuple. -/
theorem existsUnique_tensorSimplex {X : A} {N : (semifreeModules R).Obj} {d : SimplexCategoryᵒᵖ}
    (x : (sHom (familyTuple P X).space (oneOperators R N).space).obj d)
    (hx : (spaceCoefficients x).indexHom = FinPtd.fold.{u} n) :
    ∃! y : (sHom (show (semifreeModules R).Obj from tensorValue P X) N).obj d,
      sComp (constSimplex (P := (familyTuple P X).space)
          (Q := (oneOperators R (tensorValue P X)).space)
          ((operatorFunctor R).map (tensorUniversal P X)) d)
        (((singleSpaces R).map _ _).app d y) = x := by
  let I := operatorSpacesIncl R
  let u : (operatorSpaces R).Obj := (familyTuple P X).space
  let t : (operatorSpaces R).Obj := (oneOperators R (tensorValue P X)).space
  let o : (operatorSpaces R).Obj := (oneOperators R N).space
  let e : u ⟶ t := (operatorFunctor R).map (tensorUniversal P X)
  let e' : I.obj u ⟶ I.obj t := (constantFormsFunctor R).map (tensorUniversal P X)
  have he : (I.map u t).app d (constSimplex e d) = constSimplex e' d := Subtype.ext rfl
  obtain ⟨y, ⟨⟨hyG, hyH⟩, hyx⟩, huniq⟩ := isStrictlyCoCartesianPair_tensorUniversal P X (I.obj o) d
    ((I.map u o).app d x) (sId (C := (semifreeAlgebras k).Obj) R d) (𝟙 _) (by
      refine Subtype.ext (Functor.functorHom_ext fun m θ => ?_)
      refine (x.2 m θ).trans ?_
      change _ = (levelExtension (tensorUniversal P X) m).algHom ≫ 𝟙 _
      rw [levelExtension_algHom]
      exact (Category.id_comp _).symm) (by
      refine (vertexValue_moduleTuplesToFinPtd _).trans ?_
      refine Eq.trans ?_ (Category.comp_id _).symm
      exact ((spaceCoefficients_indexHom x).symm.trans hx).trans
        (levelExtension_indexHom (tensorUniversal P X) (op ⦋0⦌)).symm)
  have hA : ∀ (m : SimplexCategoryᵒᵖ) (θ : d ⟶ m),
      (y.1.app m θ).algHom = 𝟙 ((tensorForms R.1).obj m) := fun m θ =>
    congrArg (fun z : (sHom (C := (semifreeAlgebras k).Obj) R R).obj d => z.1.app m θ) hyG
  have hI : ∀ (m : SimplexCategoryᵒᵖ) (θ : d ⟶ m),
      (y.1.app m θ).indexHom = 𝟙 (FinPtd.of.{u} 1) := fun m θ => by
    have h := indexHom_restrict k y.1 (𝟙 d) θ
    rw [Category.id_comp] at h
    exact h.trans ((vertexValue_moduleTuplesToFinPtd y).symm.trans hyH)
  refine ⟨⟨y.1, fun m θ => ⟨hA m θ, hI m θ⟩⟩, Subtype.ext ?_, fun z hz => Subtype.ext ?_⟩
  · have h := congrArg Subtype.val hyx
    exact h
  · have h := congrArg Subtype.val (huniq
      ((I.map t o).app d (((singleSpaces R).map _ _).app d z))
      ⟨⟨Subtype.ext (Functor.functorHom_ext fun m θ => (z.2 m θ).1),
        (vertexValue_moduleTuplesToFinPtd _).trans (z.2 d (𝟙 d)).2⟩,
        (congrArg (fun c => sComp c _) he.symm).trans
          ((CoherentNerve.map_app_sComp I (constSimplex e d) _).symm.trans (congrArg _ hz))⟩)
    exact h

/-- The positions of a simplex of values followed by the universal map. -/
theorem familySimplex_tensorUniversal_indexHom {X Y : A} {d : SimplexCategoryᵒᵖ}
    (F : (sHom X Y).obj d) :
    (spaceCoefficients (sComp (familySimplex P F) (constSimplex (P := (familyTuple P Y).space)
      (Q := (oneOperators R (tensorValue P Y)).space)
      ((operatorFunctor R).map (tensorUniversal P Y)) d))).indexHom = FinPtd.fold.{u} n := by
  rw [spaceCoefficients_sComp_constSimplex]
  show (spaceCoefficients (familySimplex P F)).indexHom ≫
    (levelExtension (tensorUniversal P Y) d).indexHom = _
  rw [spaceCoefficients_familySimplex_indexHom, levelExtension_indexHom]
  exact Category.id_comp _

/-- The simplex of maps of tensor products. -/
noncomputable def tensorSimplex {X Y : A} {d : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d) :
    (sHom (show (semifreeModules R).Obj from tensorValue P X)
      (show (semifreeModules R).Obj from tensorValue P Y)).obj d :=
  (existsUnique_tensorSimplex P _ (familySimplex_tensorUniversal_indexHom P F)).choose

/-- The simplex of tensor products commutes with the universal maps. -/
theorem tensorSimplex_universal {X Y : A} {d : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d) :
    sComp (constSimplex (P := (familyTuple P X).space)
        (Q := (oneOperators R (tensorValue P X)).space)
        ((operatorFunctor R).map (tensorUniversal P X)) d)
      (((singleSpaces R).map _ _).app d (tensorSimplex P F)) =
    sComp (familySimplex P F) (constSimplex (P := (familyTuple P Y).space)
      (Q := (oneOperators R (tensorValue P Y)).space)
      ((operatorFunctor R).map (tensorUniversal P Y)) d) :=
  (existsUnique_tensorSimplex P _ (familySimplex_tensorUniversal_indexHom P F)).choose_spec.1

/-- The simplex of tensor products is the one that commutes with the universal maps. -/
theorem eq_tensorSimplex {X Y : A} {d : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d)
    (y : (sHom (show (semifreeModules R).Obj from tensorValue P X)
      (show (semifreeModules R).Obj from tensorValue P Y)).obj d)
    (hy : sComp (constSimplex (P := (familyTuple P X).space)
        (Q := (oneOperators R (tensorValue P X)).space)
        ((operatorFunctor R).map (tensorUniversal P X)) d)
      (((singleSpaces R).map _ _).app d y) =
    sComp (familySimplex P F) (constSimplex (P := (familyTuple P Y).space)
      (Q := (oneOperators R (tensorValue P Y)).space)
      ((operatorFunctor R).map (tensorUniversal P Y)) d)) :
    y = tensorSimplex P F :=
  (existsUnique_tensorSimplex P _ (familySimplex_tensorUniversal_indexHom P F)).choose_spec.2 y hy

/-- The simplices of tensor products commute with the faces and degeneracies. -/
theorem tensorSimplex_map {X Y : A} {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (F : (sHom X Y).obj d) :
    tensorSimplex P ((sHom X Y).map θ F) =
      (sHom (show (semifreeModules R).Obj from tensorValue P X)
        (show (semifreeModules R).Obj from tensorValue P Y)).map θ (tensorSimplex P F) := by
  refine (eq_tensorSimplex P ((sHom X Y).map θ F) _ ?_).symm
  have h := (CoherentNerve.sComp_map θ _ _).symm.trans
    ((congrArg ((sHom (familyTuple P X).space
      (oneOperators R (tensorValue P Y)).space).map θ) (tensorSimplex_universal P F)).trans
      (CoherentNerve.sComp_map θ _ _))
  exact (congrArg₂ sComp (CoherentNerve.map_constSimplex _ θ).symm
    (NatTrans.naturality_apply ((singleSpaces R).map _ _) θ _)).trans (h.trans
      (congrArg₂ sComp (familySimplex_map P θ F).symm (CoherentNerve.map_constSimplex _ θ)))

/-- The tensor products of the values, as a simplicial functor. -/
noncomputable def tensorSpaces : EnrichedFunctor SSet.{u} A (semifreeModules R).Obj where
  obj X := tensorValue P X
  map X Y :=
    { app := fun _ => ↾fun F => tensorSimplex P F
      naturality := fun d e θ => by
        ext F
        exact tensorSimplex_map P θ F }
  map_id X := by
    ext d ⟨⟩
    refine (eq_tensorSimplex P (sId X d) (sId (C := (semifreeModules R).Obj) _ d) ?_).symm
    have hfam : familySimplex P (sId X d) = sId (familyTuple P X).space d :=
      congrArg (fun φ => φ.app d PUnit.unit) ((familySpaces P).map_id X)
    rw [hfam, CoherentNerve.sId_comp]
    exact CoherentNerve.sComp_id _
  map_comp X Y Z := by
    ext d ⟨F, G⟩
    refine (eq_tensorSimplex P (sComp F G) (sComp (tensorSimplex P F) (tensorSimplex P G)) ?_).symm
    have hfam : familySimplex P (sComp F G) = sComp (familySimplex P F) (familySimplex P G) :=
      CoherentNerve.map_app_sComp (familySpaces P) F G
    exact (congrArg (sComp _) (CoherentNerve.map_app_sComp (singleSpaces R)
      (tensorSimplex P F) (tensorSimplex P G))).trans ((CoherentNerve.sComp_assoc _ _ _).symm.trans
        ((congrArg (fun s => sComp s _) (tensorSimplex_universal P F)).trans
          ((CoherentNerve.sComp_assoc _ _ _).trans
            ((congrArg (sComp _) (tensorSimplex_universal P G)).trans
              ((CoherentNerve.sComp_assoc _ _ _).symm.trans
                (congrArg (fun s => sComp s _) hfam.symm))))))

/-- The universal maps are natural. -/
theorem isNatural_tensorUniversal :
    CoherentNerve.IsNatural (F₀ := familySpaces P)
      (F₁ := (tensorSpaces P).comp SSet (singleSpaces R))
      fun X => (operatorFunctor R).map (tensorUniversal P X) :=
  fun _ _ _ F => tensorSimplex_universal P F

end DerivedGeometry
