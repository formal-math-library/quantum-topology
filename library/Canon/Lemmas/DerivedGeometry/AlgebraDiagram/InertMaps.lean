import Canon.DerivedGeometry.DG.ConstantForms
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint

/-!
# CoCartesian edges from chain maps of tuples of semifree modules

A map of tuples of semifree modules over `R` that, over each position of its target, has one
position of the source and sends the generators there to the generators gives a coCartesian edge
of the modules over `R`.

## Main results

* `DerivedGeometry.constantForms_comp_toNFin`: the constant forms keep the positions.
* `DerivedGeometry.isCoCartesianEdge_constantForms_app`: the coCartesian edges.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The constant forms keep the maps of positions. -/
theorem constantFormsFunctor_comp_toFinPtd :
    constantFormsFunctor R ⋙ moduleTuplesToFinPtd k = SemifreeOperators.toFinPtd R.1 :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ F =>
    (levelExtension_indexHom F _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The constant forms are a map over pointed finite sets. -/
theorem constantForms_comp_toNFin :
    constantForms R ≫ modProj (algebraVertex R) = SemifreeOperators.toNFin R.1 := by
  ext d x
  exact (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len (x ⋙ constantFormsFunctor R)).trans
      (congrArg (x ⋙ ·) (constantFormsFunctor_comp_toFinPtd R))

open SemifreeTuple

variable {R} {X Y : SemifreeOperators R.1}

/-- A map into a tuple followed by the constants. -/
lemma comp_constants_maps (F : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (j : Fin Y.index.card)
    (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    ((F.1 ≫ Y.toTuple.constants n).maps j).toFun x =
      (Y.obj j).toBaseChange ((constIncl R.1).app n).hom ((F.1.maps j).toFun x) := by
  change ((crossing F.1.indexHom _ _).negOnePow : ℤ) •
    (Y.obj j).toBaseChange ((constIncl R.1).app n).hom ((F.1.maps j).toFun x) = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ e, e ∈ fibre (F.1.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
      F.1.indexHom e = some j := fun e he => by
    have he' : (F.1.indexHom e).bind some = some j := mem_fibre.1 he
    rwa [Option.bind_fun_some] at he'
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- Over a position with one position of the source, an extension to the forms sends the
generators where the map sends them. -/
lemma levelExtension_maps_genTuple (F : X ⟶ Y) (n : SimplexCategoryᵒᵖ) (j : Fin Y.index.card)
    {S : Finset (Fin X.index.card)} (b : Gens X.obj S) :
    ((levelExtension F n).maps j).toFun (genTuple (M := X.toTuple.levelModule n) (S := S) b) =
      (Y.obj j).toBaseChange ((constIncl R.1).app n).hom
        ((F.1.maps j).toFun (genTuple (M := X.obj) b)) :=
  (congrArg ((levelExtension F n).maps j).toFun
    (baseChangeElements_genTuple X.obj ((constIncl R.1).app n).hom b).symm).trans
    ((constants_comp_maps (levelExtension F n) j _).symm.trans
      ((congrArg (fun G : X.toTuple.toModuleTuple ⟶ Y.toTuple.level n =>
        (G.maps j).toFun (genTuple (M := X.obj) b)) (constants_levelExtension F n)).trans
          (comp_constants_maps F n j _)))

/-- A map of tuples with one position of the source over each position `j` of the target, at
`s j`, that sends the generators at `s j` to generators with the same name at `j`, gives a
coCartesian edge of the modules over `R`. -/
theorem isCoCartesianEdge_constantForms_app [Algebra ℚ k] (F : X ⟶ Y)
    (s : Fin Y.index.card → Fin X.index.card) (hs : ∀ j, fibre F.1.indexHom j = {s j})
    (e : ∀ j, (Y.obj j).basis ≃ (X.obj (s j)).basis)
    (hdeg : ∀ j i, (X.obj (s j)).degree (e j i) = (Y.obj j).degree i)
    (hval : ∀ j i, (F.1.maps j).toFun
      (genTuple (gensSingleEquiv X.obj (s j) (hs j) (e j i))) = ((Y.obj j).gen i).val) :
    IsCoCartesianEdge (modProj (algebraVertex R))
      ((constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) := by
  refine IsCoCartesianEdge.of_isPullback (Prestack.isPullback_mod (algebraVertex R)) ?_
  let f : @Quiver.Hom (moduleTuples k).Obj _ X.toTuple Y.toTuple :=
    (constantFormsFunctor R).map F
  have h : (ComposableArrows.mk₁ F ⋙ constantFormsFunctor R :
      ComposableArrows (moduleTuples k).Obj 1) = ComposableArrows.mk₁ f :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  change IsCoCartesianEdge (moduleFamilyProj k) ((CoherentNerve.ofNerve (moduleTuples k).Obj).app
    (op ⦋1⦌) (ComposableArrows.mk₁ F ⋙ constantFormsFunctor R))
  rw [h]
  refine CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_of_genTuple f
      (fun n j => ((e j).trans (gensSingleEquiv X.obj (s j) (hs j))).trans
        (Equiv.cast (congrArg (fun γ => Gens X.obj (fibre γ j))
          (levelExtension_indexHom F n).symm))) fun n j i => ?_)
  have main : ∀ (γ : X.index ⟶ Y.index) (h : F.1.indexHom = γ),
      (levelExtension F n).indexHom = γ →
      ((levelExtension F n).maps j).value (genTuple (M := X.toTuple.levelModule n)
        (S := fibre γ j) (Equiv.cast (congrArg (fun γ => Gens X.obj (fibre γ j)) h)
          (gensSingleEquiv X.obj (s j) (hs j) (e j i)))) =
        (Y.toTuple.levelModule n j).gen i := by
    rintro _ rfl hγ
    refine DGModule.Homog.ext ?_ ((levelExtension_maps_genTuple F n j _).trans ?_)
    · change ∑ a ∈ fibre (levelExtension F n).indexHom j, _ = _
      refine (Finset.sum_congr ((congrArg (fibre · j) hγ).trans (hs j)) fun _ _ => rfl).trans
        ((Finset.sum_singleton _ (s j)).trans ?_)
      refine (congrArg DGModule.Homog.degree (genTuple_gensSingleEquiv
        (X.toTuple.levelModule n) (s j) (hs j) (e j i))).trans ?_
      exact hdeg j i
    · refine (congrArg _ (hval j i)).trans ?_
      change Finsupp.mapRange.addMonoidHom
          ((constIncl R.1).app n).hom.toAlgHom.toRingHom.toAddMonoidHom (Finsupp.single i 1) =
        Finsupp.single i 1
      rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
      exact congrArg _ (map_one ((constIncl R.1).app n).hom.toAlgHom)
  exact main _ (levelExtension_indexHom F n).symm rfl

end DerivedGeometry
