import Canon.Lemmas.DerivedGeometry.DGModule.ModulePairCycles
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.DGModule.StrictModuleMaps

/-!
# Transformations of strict families that send generators to generators

Let two semifree modules without differentials, over two grounds of one family of algebras, have
generators in the same degrees.  Sending generators to generators is a natural transformation of
their strict base changes, invertible when it is a bijection of the generators.

## Main definitions and results

* `DerivedGeometry.StrictModels.genHom`, with `DerivedGeometry.StrictModels.genHom_gen`;
* `DerivedGeometry.StrictModels.genPairs`: the natural map of pairs;
* `DerivedGeometry.StrictModels.genTransformation`: the transformation, with
  `DerivedGeometry.StrictModels.genTransformation_app`,
  `DerivedGeometry.StrictModels.isIso_genTransformation_app`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.StrictModels

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k} {J : Type (u + 1)}
  [SmallCategory J] {P : J ⥤ DGModulePair k}
  (φ : (Functor.const J).obj R ⟶ (P ⋙ DGModulePair.toAlgebra k) ⋙ inducedFunctor _)
  (φ' : (Functor.const J).obj R' ⟶ (P ⋙ DGModulePair.toAlgebra k) ⋙ inducedFunctor _)
  {M : SemifreeModule R.obj} {M' : SemifreeModule R'.obj} (b : M.basis → M'.basis)
  (hb : ∀ i, M'.degree (b i) = M.degree i) (hM : ∀ i, M.differential i = 0)
  (hM' : ∀ i, M'.differential i = 0)

/-- The map between the base changes at an object that sends generators to generators. -/
def genHom (j : J) : (moduleAt φ M j).toDGModule ⟶ (moduleAt φ' M' j).toDGModule :=
  (moduleAt φ M j).lift (N := (moduleAt φ' M' j).toDGModule)
    (fun i => ((moduleAt φ' M' j).gen (b i)).val)
    (fun i => Eq.mp (congrArg (fun d => ((moduleAt φ' M' j).gen (b i)).val ∈
      (moduleAt φ' M' j).toDGModule.deg d) (hb i)) ((moduleAt φ' M' j).gen_mem (b i)))
    fun i => ((moduleAt φ' M' j).d_gen (b i)).trans
      ((show (moduleAt φ' M' j).differential (b i) = 0 from
          (congrArg (Finsupp.mapRange (φ'.app j).hom.toAlgHom (map_zero _)) (hM' _)).trans
            Finsupp.mapRange_zero).trans
        ((congrArg _ ((congrArg (Finsupp.mapRange (φ.app j).hom.toAlgHom (map_zero _)) (hM i)).trans
          Finsupp.mapRange_zero)).trans (map_zero _)).symm)

/-- The values on the generators. -/
theorem genHom_gen (j : J) (i : M.basis) :
    (genHom φ φ' b hb hM hM' j).toLinearMap ((moduleAt φ M j).gen i).val =
      ((moduleAt φ' M' j).gen (b i)).val :=
  (moduleAt φ M j).lift_gen _ _ _ i

/-- The natural map of pairs sending generators to generators. -/
def genPairs : strictPairs φ M ⟶ strictPairs φ' M' where
  app j := SemifreePair.ofHom (R := (P.obj j).alg) (genHom φ φ' b hb hM hM' j)
  naturality {j j'} g := DGModuleOver.hom_ext_gen
    ((Category.comp_id _).trans (Category.id_comp _).symm) fun i => by
      have e : ∀ {R₀ : CommDGAlgCat.{u} k}
          (ψ : (Functor.const J).obj R₀ ⟶ (P ⋙ DGModulePair.toAlgebra k) ⋙ inducedFunctor _)
          (N : SemifreeModule R₀.obj) (l : N.basis),
          DGModuleOver.Hom.apply ((strictPairs ψ N).map g) ((moduleAt ψ N j).gen l).val =
            ((moduleAt ψ N j').gen l).val := fun ψ N l =>
        (Finsupp.mapRange_single (hf := map_zero _)).trans
          (congrArg _ (map_one (DGModuleOver.Hom.algHom (P.map g)).toAlgHom))
      exact (congrArg (genHom φ φ' b hb hM hM' j').toLinearMap (e φ M i)).trans
        ((genHom_gen φ φ' b hb hM hM' j' i).trans ((congrArg
          (DGModuleOver.Hom.apply ((strictPairs φ' M').map g))
            (genHom_gen φ φ' b hb hM hM' j i)).trans (e φ' M' (b i))).symm)

/-- The transformation of strict families sending generators to generators. -/
def genTransformation : strictFamily φ M ⟶ strictFamily φ' M' :=
  Functor.whiskerRight (genPairs φ φ' b hb hM hM') (SemifreePair.toTuples k)

/-- Its components are the maps sending generators to generators. -/
theorem genTransformation_app (j : J) :
    (genTransformation φ φ' b hb hM hM').app j = SemifreeTuples.oneHom
      (R := (P.obj j).alg) (M := moduleAt φ M j) (N := moduleAt φ' M' j)
      (genHom φ φ' b hb hM hM' j) :=
  InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)

/-- It is invertible when the generators correspond. -/
theorem isIso_genTransformation_app (c : M'.basis → M.basis) (hbc : ∀ i, c (b i) = i)
    (hcb : ∀ i, b (c i) = i) (j : J) : IsIso ((genTransformation φ φ' b hb hM hM').app j) := by
  have hc : ∀ i, M.degree (c i) = M'.degree i := fun i => by rw [← hb (c i), hcb]
  rw [genTransformation_app]
  let f := genHom φ φ' b hb hM hM' j
  let g := genHom φ' φ c hc hM' hM j
  have h₁ : f ≫ g = 𝟙 _ := (moduleAt φ M j).hom_ext fun i =>
    (congrArg g.toLinearMap (genHom_gen φ φ' b hb hM hM' j i)).trans
      ((genHom_gen φ' φ c hc hM' hM j (b i)).trans
        (congrArg (fun l => ((moduleAt φ M j).gen l).val) (hbc i)))
  have h₂ : g ≫ f = 𝟙 _ := (moduleAt φ' M' j).hom_ext fun i =>
    (congrArg f.toLinearMap (genHom_gen φ' φ c hc hM' hM j i)).trans
      ((genHom_gen φ φ' b hb hM hM' j (c i)).trans
        (congrArg (fun l => ((moduleAt φ' M' j).gen l).val) (hcb i)))
  refine ⟨SemifreeTuples.oneHom g, ?_, ?_⟩
  · exact (SemifreeTuples.oneHom_comp f g).trans
      (InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun a x =>
        congrArg (fun e => e.toLinearMap (x a).val) h₁))
  · exact (SemifreeTuples.oneHom_comp g f).trans
      (InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun a x =>
        congrArg (fun e => e.toLinearMap (x a).val) h₂))

end DerivedGeometry.StrictModels

end
