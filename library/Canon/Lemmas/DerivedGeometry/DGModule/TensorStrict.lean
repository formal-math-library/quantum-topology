import Canon.Lemmas.DerivedGeometry.DGModule.TensorFamily

/-!
# Tensor products of maps that send generators to generators

If the values of a simplex of maps send generators to generators, the simplex of maps of tensor
products sends the tuples of the first to the tuples of the second.

## Main results

* `DerivedGeometry.mapAdjoint_tensorSimplex_gen`, `DerivedGeometry.tensorSpaces_map_gen`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {A : Type (u + 1)} [Category.{u} A] [SimplicialCategory A] {n : ℕ}
  (P : Fin n → EnrichedFunctor SSet.{u} A (semifreeModules R).Obj)

/-- The tensor product of values sending generators to generators sends their tuples to
tuples. -/
theorem mapAdjoint_tensorSimplex_gen {X Y : A} {d : SimplexCategoryᵒᵖ} (F : (sHom X Y).obj d)
    (b : Gens (familyTuple P X).obj Finset.univ) (b' : Gens (familyTuple P Y).obj Finset.univ)
    (hdeg : ∀ a, ((familyTuple P Y).obj a.1).degree (b' a) =
      ((familyTuple P X).obj a.1).degree (b a))
    (hb : ∀ a, (mapAdjoint (((P a.1).map X Y).app d F)).toLinearMap
        (((familyTuple P X).obj a.1).gen (b a)).val =
      (DGModule.constantsMap ((familyTuple P Y).obj a.1) d).toLinearMap
        (((familyTuple P Y).obj a.1).gen (b' a)).val) :
    (mapAdjoint (tensorSimplex P F)).toLinearMap ((tensorValue P X).gen b).val =
      (DGModule.constantsMap (tensorValue P Y) d).toLinearMap ((tensorValue P Y).gen b').val := by
  have h := congrArg (fun C => (C.maps (0 : Fin 1)).toFun (genTuple (M := (familyTuple P X).obj) b))
    ((spaceCoefficients_constSimplex_sComp (X := familyTuple P X)
        (Y := oneOperators R (tensorValue P X)) (Z := oneOperators R (tensorValue P Y))
        (tensorUniversal P X) (((singleSpaces R).map _ _).app d (tensorSimplex P F))).symm.trans
      ((congrArg spaceCoefficients (tensorSimplex_universal P F)).trans
        (spaceCoefficients_sComp_constSimplex (familySimplex P F) (tensorUniversal P Y))))
  refine Eq.trans ?_ (h.trans ?_)
  · erw [spaceCoefficients_singleSpaces]
    refine Eq.trans ?_ (comp_unfoldTuple_maps (n := FinPtd.of 1) (P := fun _ => tensorValue P X)
      (Q := fun _ => tensorValue P Y) (fun _ => mapAdjoint (tensorSimplex P F))
      (tensorUniversal P X).1 (0 : Fin 1) _).symm
    refine congrArg _ ?_
    erw [tensorUniversal_maps, semifreeTensorMap_genTuple]
  · show ((spaceCoefficients (familySimplex P F) ≫
      levelExtension (tensorUniversal P Y) d).maps (0 : Fin 1)).toFun _ = _
    rw [spaceCoefficients_familySimplex]
    change ((crossing _ _ _).negOnePow : ℤ) •
      ((levelExtension (tensorUniversal P Y) d).maps (0 : Fin 1)).toFun _ = _
    rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    swap
    · rintro a - a' - ⟨h, i, i', hi, hi', h'⟩
      obtain rfl : a = i := Option.some_injective _ hi
      obtain rfl : a' = i' := Option.some_injective _ hi'
      exact lt_asymm h h'
    refine Eq.trans (((levelExtension (tensorUniversal P Y) d).maps (0 : Fin 1)).congr'
      fun a _ => ?_) ((levelExtension_tensorUniversal_genTuple P Y d (0 : Fin 1) b').trans
        (SemifreeModule.toBaseChange_gen (M := tensorValue P Y) ((constIncl R.1).app d).hom
          b').symm)
    rw [genTuple_of_mem (M := (familyTuple P Y).toTuple.levelModule d) b' (Finset.mem_univ a)]
    refine DGModule.Homog.ext ?_ ?_
    · refine (Finset.sum_congr (ModuleTuple.fibre_id a) fun _ _ => rfl).trans
        ((Finset.sum_singleton _ a).trans ?_)
      rw [genTuple_of_mem (M := (familyTuple P X).obj) b (Finset.mem_univ a)]
      exact (hdeg ⟨a, Finset.mem_univ a⟩).symm
    · show (mapAdjoint (((P a).map X Y).app d F)).toLinearMap
        (genTuple (M := (familyTuple P X).obj) b a).val = _
      rw [genTuple_of_mem (M := (familyTuple P X).obj) b (Finset.mem_univ a)]
      exact (hb ⟨a, Finset.mem_univ a⟩).trans
        (SemifreeModule.toBaseChange_gen (M := (familyTuple P Y).obj a)
          ((constIncl R.1).app d).hom _)

/-- A strict map with values sending generators to generators sends their tuples to tuples in
the tensor product. -/
theorem tensorSpaces_map_gen {X Y : A} (e : X ⟶ Y)
    (g : ∀ a, ((familyTuple P X).obj a).toDGModule ⟶ ((familyTuple P Y).obj a).toDGModule)
    (hg : ∀ a, (CoherentNerve.underlying (P a)).map e = moduleHom (g a))
    {g' : (tensorValue P X).toDGModule ⟶ (tensorValue P Y).toDGModule}
    (hg' : (CoherentNerve.underlying (tensorSpaces P)).map e = moduleHom g')
    (b : Gens (familyTuple P X).obj Finset.univ) (b' : Gens (familyTuple P Y).obj Finset.univ)
    (hdeg : ∀ a, ((familyTuple P Y).obj a.1).degree (b' a) =
      ((familyTuple P X).obj a.1).degree (b a))
    (hb : ∀ a, (g a.1).toLinearMap (((familyTuple P X).obj a.1).gen (b a)).val =
      (((familyTuple P Y).obj a.1).gen (b' a)).val) :
    g'.toLinearMap ((tensorValue P X).gen b).val = ((tensorValue P Y).gen b').val := by
  have hv : ∀ (Q : EnrichedFunctor SSet.{u} A (semifreeModules R).Obj)
      (q : SemifreeModule.toDGModule (Q.obj X : SemifreeModule R.1.obj) ⟶
        SemifreeModule.toDGModule (Q.obj Y : SemifreeModule R.1.obj)),
      (CoherentNerve.underlying Q).map e = moduleHom q →
        mapAdjoint ((Q.map X Y).app (op ⦋0⦌) (homEquiv' X Y e)) =
          q ≫ DGModule.constantsMap _ (op ⦋0⦌) := fun Q q h => by
    refine (congrArg mapAdjoint ?_).trans (mapAdjoint_homEquiv' q)
    rw [← h, CoherentNerve.underlying_map, Equiv.apply_symm_apply]
  have key := mapAdjoint_tensorSimplex_gen P (homEquiv' X Y e) b b' hdeg fun a => by
    rw [hv (P a.1) (g a.1) (hg a.1), DGModule.comp_apply, hb]
  have ht : mapAdjoint (tensorSimplex P (homEquiv' X Y e)) = g' ≫ DGModule.constantsMap _ _ :=
    hv (tensorSpaces P) g' hg'
  rw [ht, DGModule.comp_apply] at key
  exact (DGModule.constantsMap_zero_bijective (tensorValue P Y)).1 key

/-- The degree of a tuple of generators is the sum of their degrees. -/
theorem degree_tensorValue_congr {X Y : A} (b : Gens (familyTuple P X).obj Finset.univ)
    (b' : Gens (familyTuple P Y).obj Finset.univ)
    (hdeg : ∀ a, ((familyTuple P Y).obj a.1).degree (b' a) =
      ((familyTuple P X).obj a.1).degree (b a)) :
    (tensorValue P Y).degree b' = (tensorValue P X).degree b := by
  show ∑ a : (Finset.univ : Finset (Fin n)), _ = ∑ a : (Finset.univ : Finset (Fin n)), _
  exact Finset.sum_congr rfl fun a _ => hdeg a

end DerivedGeometry
