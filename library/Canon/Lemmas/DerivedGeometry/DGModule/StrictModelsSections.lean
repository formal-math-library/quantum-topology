import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModels

/-!
# The strict base changes as coCartesian sections

The base changes of a module along a family of semifree algebras under the ground lie over the
algebras of the family and over the set with one point, and send every map to a coCartesian edge.

## Main results

* `DerivedGeometry.StrictModels.strictSection_algebra`,
  `DerivedGeometry.StrictModels.strictSection_toNFin`,
  `DerivedGeometry.StrictModels.strictSection_proj_eq`;
* `DerivedGeometry.StrictModels.isCoCartesianEdge_strictSection`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.StrictModels

variable {k : Type u} [CommRing k]

section Levels

variable {R : CommDGAlgCat.{u} k} {S T : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  {φ : R ⟶ S.1} {ψ : R ⟶ T.1} (f : S.1 ⟶ T.1) (hf : φ ≫ f = ψ) (M : SemifreeModule R.obj)

/-- The map of tuples sends the generators to the generators. -/
theorem exists_gensEquiv {n : SimplexCategoryᵒᵖ}
    {g : (oneTuple S (M.baseChange φ.hom)).level n ⟶ (oneTuple T (M.baseChange ψ.hom)).level n}
    (hg : g = changeLevelHom f hf M n) (j : Fin 1) :
    ∃ b : M.basis ≃ Gens ((oneTuple S (M.baseChange φ.hom)).levelModule n) (fibre g.indexHom j),
      ∀ i, (g.maps j).value (genTuple (b i)) =
        ((oneTuple T (M.baseChange ψ.hom)).levelModule n j).gen i := by
  subst hg
  have hj : j ∈ fibre (changeLevelHom f hf M n).indexHom j := mem_fibre.2 rfl
  refine ⟨{ toFun := fun i _ => i
            invFun := fun g => g ⟨j, hj⟩
            left_inv := fun _ => rfl
            right_inv := fun g => funext fun a => congrArg g (Subtype.ext
              ((Fin.fin_one_eq_zero j).trans
                (Fin.fin_one_eq_zero (show Fin 1 from a.1)).symm)) }, fun i => ?_⟩
  refine DGModule.Homog.ext ?_ ?_
  · show ∑ a ∈ fibre (changeLevelHom f hf M n).indexHom j, _ = M.degree i
    refine (Finset.sum_congr (ModuleTuple.fibre_id (n := InfinityCat.FinPtd.of.{u} 1) j)
      fun _ _ => rfl).trans ((Finset.sum_singleton _ j).trans ?_)
    erw [genTuple_of_mem _ hj]
    rfl
  · show levelPush M φ ψ f n _ = _
    erw [genTuple_of_mem _ hj]
    exact levelPush_gen f i

/-- The map of base changes, extended to the forms, is strictly coCartesian. -/
theorem isStrictlyCoCartesianPair_changeTupleHom :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) ((tupleConstantForms k).map (changeTupleHom f hf M)) := by
  choose b hb using fun n j => exists_gensEquiv f hf M
    (tupleExtension_changeTupleHom f hf M n) j
  exact isStrictlyCoCartesianPair_of_genTuple _ b hb

end Levels

variable {R : CommDGAlgCat.{u} k} {J : Type (u + 1)} [SmallCategory J]
  {A : J ⥤ SemifreeAlgebraMaps k}
  (φ : (Functor.const J).obj R ⟶ A ⋙ inducedFunctor _)
  (M N : SemifreeModule R.obj)

variable (A) in
/-- The algebras of the family, as simplices of semifree algebras. -/
def algebrasSection : nerve J ⟶ DGAlgebra k :=
  CoherentNerve.nerveToCoherent (A ⋙ algebraConstantForms k)

/-- The section lies over the algebras of the family. -/
theorem strictSection_algebra :
    strictSection φ M ≫ moduleFamilyToAlgebra k = algebrasSection A := by
  ext d x
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext e σ
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  exact tupleExtension_algHom _ n

/-- The section lies over the set with one point. -/
theorem strictSection_toNFin :
    strictSection φ M ≫ moduleFamilyToNFin k = SSet.const (InfinityCat.NFin.pt.{u + 1} 1) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len _).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j g => heq_of_eq ?_
  exact tupleExtension_indexHom _ (op ⦋0⦌)

/-- The sections of two modules lie over one map. -/
theorem strictSection_proj_eq :
    strictSection φ M ≫ moduleFamilyProj k = strictSection φ N ≫ moduleFamilyProj k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [moduleFamilyProj, Category.assoc, lift_fst]
    exact (strictSection_algebra φ M).trans (strictSection_algebra φ N).symm
  · simp only [moduleFamilyProj, Category.assoc, lift_snd]
    exact (strictSection_toNFin φ M).trans (strictSection_toNFin φ N).symm

/-- The section on an arrow is the constant simplices of the map of tuples. -/
theorem strictSection_app_one (e : ComposableArrows J 1) :
    (strictSection φ M).app (op ⦋1⦌) e =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((tupleConstantForms k).map ((strictFamily φ M).map e.hom))) :=
  congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
    (ComposableArrows.ext₁ (F := e ⋙ strictFamily φ M ⋙ tupleConstantForms k) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **The section sends every edge to a coCartesian edge.** -/
theorem isCoCartesianEdge_strictSection [Algebra ℚ k] (e : (nerve J) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) ((strictSection φ M).app _ e) := by
  let e' : ComposableArrows J 1 := e
  rw [show (strictSection φ M).app _ e = _ from strictSection_app_one φ M e']
  exact CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_changeTupleHom (A.map e'.hom).hom
      (app_comp_map φ e'.hom) M)

end DerivedGeometry.StrictModels
