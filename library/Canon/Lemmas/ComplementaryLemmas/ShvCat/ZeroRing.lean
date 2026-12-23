import Canon.AlgebraicGeometry.Prestack.ShvCat
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeTuples
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepTrivialFibration
import Canon.Lemmas.InfinityCat.PrLTensor.TrivialAlgebra
import Canon.Lemmas.InfinityCat.TrivialFibrationLocalization

/-!
# Modules over the zero ring

Over a ring with one element every module has one element, so that the family of the tuples of
modules over simplicial algebras is the family of the algebras and positions alone. The module
functor is then the constant functor at the trivial category.

## Main results

* `ComplementaryLemmas.trivialFibrations_simplicialModuleFamilyProj`: the family of modules is a trivial
  fibration;
* `ComplementaryLemmas.exists_moduleFunctor_of_subsingleton`: the constant functor is a module functor.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open InfinityCat.RelativeLocalization
open DerivedGeometry DerivedGeometry.SimplicialModuleTuple

noncomputable section

namespace ComplementaryLemmas

variable (k : Type u) [CommRing k] [Subsingleton k]

/-- Over a ring with one element every module has one element. -/
theorem subsingleton_levelModule (X : SimplicialModuleTuple k) (n : SimplexCategoryᵒᵖ)
    (j : Fin (X.obj.obj n).index.card) : Subsingleton ((X.obj.obj n).obj j).carrier := by
  have : Subsingleton (X.obj.obj n).alg.obj.carrier := Module.subsingleton k _
  exact Module.subsingleton (X.obj.obj n).alg.obj.carrier _

/-- Over a ring with one element, maps of tuples of modules are maps of algebras and positions. -/
theorem faithful_base : (base k).Faithful where
  map_injective {X Y} f g h := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun n => ModuleTuple.Hom.ext
      (DegreeZero.hom_ext ?_) ?_ fun j x => (subsingleton_levelModule k Y n j).elim _ _))
    · exact congrArg (fun a : (base k).obj X ⟶ (base k).obj Y => (a.1.app n).hom) h
    · have e : (f.hom.app (op ⦋0⦌)).indexHom = (g.hom.app (op ⦋0⦌)).indexHom :=
        congrArg (fun a : (base k).obj X ⟶ (base k).obj Y => a.2) h
      rw [X.indexHom_app f, X.indexHom_app g, e]

/-- Over a ring with one element every map of algebras and positions comes from tuples. -/
theorem full_base : (base k).Full where
  map_surjective {X Y} g := by
    let ψ : ∀ n, (X.obj.obj n).alg ⟶ (Y.obj.obj n).alg := fun n =>
      DegreeZero.dgHom (X.property.1 n) (Y.property.1 n) (Y.mem_deg_zero n) (g.1.app n).hom
    let β₀ : (X.obj.obj (op ⦋0⦌)).index ⟶ (Y.obj.obj (op ⦋0⦌)).index := g.2
    let β : ∀ n, (X.obj.obj n).index ⟶ (Y.obj.obj n).index := fun n =>
      eqToHom (X.index_eq n) ≫ β₀ ≫ eqToHom (Y.index_eq n).symm
    have hY := subsingleton_levelModule k Y
    let χ : ∀ n, X.obj.obj n ⟶ Y.obj.obj n := fun n =>
      { algHom := ψ n
        indexHom := β n
        maps := fun j =>
          { toFun := fun _ => 0
            mem' := fun _ => zero_mem _
            congr' := fun _ => rfl
            map_add' := fun _ _ _ _ _ _ _ => (hY n j).elim _ _
            map_smul' := fun _ _ _ _ _ => (hY n j).elim _ _
            d_apply' := fun _ => (hY n j).elim _ _ } }
    have nat : ∀ ⦃n l : SimplexCategoryᵒᵖ⦄ (f : n ⟶ l),
        X.obj.map f ≫ χ l = χ n ≫ Y.obj.map f := fun n l f => by
      refine ModuleTuple.Hom.ext (DegreeZero.hom_ext (congrArg CommAlgCat.Hom.hom
        (g.1.naturality f))) ?_ fun j x => (hY l j).elim _ _
      change (X.obj.map f).indexHom ≫ β l = β n ≫ (Y.obj.map f).indexHom
      rw [X.indexHom_map, Y.indexHom_map]
      simp [β]
    refine ⟨ObjectProperty.homMk { app := χ, naturality := nat }, Prod.ext rfl ?_⟩
    change β (op ⦋0⦌) = β₀
    simp [β]

omit [Subsingleton k] in
/-- Every simplicial algebra and every set of positions has a tuple of modules. -/
theorem surjective_base : Function.Surjective (base k).obj := fun A =>
  ⟨(freeTuples fun _ : Fin A.2.card => PUnit.{u + 1}).obj A.1, rfl⟩

/-- Over a ring with one element the tuples of modules are a trivial fibration. -/
theorem trivialFibrations_proj : SSet.trivialFibrations (SimplicialModuleTuple.proj k) := by
  have := faithful_base k
  have := full_base k
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  rw [← nerveMap_base_comp]
  exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
    (trivialFibrations_nerveMap _ (surjective_base k))
    (MorphismProperty.rlp_of_isIso _ _)

/-- **Over a ring with one element the family of modules is a trivial fibration.** -/
theorem trivialFibrations_simplicialModuleFamilyProj :
    SSet.trivialFibrations (simplicialModuleFamilyProj k) := by
  have hq := (isCoCartesianFamily_simplicialModuleFamilyProj k).1
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have := quasicategory_of_iso (asIso (nerveBase k))
  have hN : IsEquivalence (SimplicialModuleTuple.proj k) :=
    isEquivalence_of_trivialFibration _ fun _ =>
      trivialFibrations_proj k _ (MorphismProperty.monomorphisms.infer_property _)
  have := hN.1
  have hL := isLocalizationAt_relativeLocalization_unit (q := SimplicialModuleTuple.proj k)
    (W := quasiIsoEdges k)
  have : InnerFibration (simplicialModuleFamilyProj k) := hq.1
  have hX : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have : Quasicategory (relativeLocalization (SimplicialModuleTuple.proj k) (quasiIsoEdges k)) := hX
  have hu : relativeLocalization.unit (SimplicialModuleTuple.proj k) (quasiIsoEdges k) ≫
      simplicialModuleFamilyProj k = SimplicialModuleTuple.proj k :=
    (Category.assoc _ _ _).trans ((congrArg (Limits.pushout.inl _ _ ≫ ·)
      (relativeLocalizationData _ _).fac).trans (Limits.pushout.inl_desc _ _ _))
  obtain ⟨T, hT, hLT⟩ := exists_isEquivalence_of_isLocalizationAt
    (isLocalizationAt_id_of_invertible fun e he => hN.isInvertibleEdge_of_app (by
      rw [he.2]
      exact (isInvertibleEdge_iff_edge (Edge.id _)).1 (isInvertibleEdge_id _))) hL
  rw [Category.id_comp] at hLT
  exact rlp_monomorphisms_of_isIsofibration (isIsofibration_of_isCoCartesianFibration hq)
    ((hT.of_areNaturallyEquivalent
      (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv hLT)).of_comp_left
        (by rwa [hu]))

omit [CommRing k] [Subsingleton k] in
/-- The diagram of a constant family of algebras is that of the algebra. -/
theorem algebraFamilyDiagram_const {K : SSet.{u + 1}}
    (T : (commutativeAlgebras PrLTensor.proj.{u, u + 1} : SSet.{u + 2}) _⦋0⦌) :
    algebraFamilyDiagram (SSet.const T : SSet.uliftFunctor.{u + 2, u + 1}.obj K ⟶ _) =
      SSet.uliftFunctor.{u + 2, u + 1}.map (snd K NFin.{u + 1}) ≫ PrLTensor.algebraDiagram T := by
  have h : lift (SSet.uliftFunctor.{u + 2, u + 1}.map (fst K NFin) ≫ SSet.const T)
        (SSet.uliftFunctor.{u + 2, u + 1}.map (snd K NFin) ≫ NFin.ofULift) =
      SSet.uliftFunctor.{u + 2, u + 1}.map (snd K NFin.{u + 1}) ≫ NFin.ofULift ≫
        lift (SSet.const T) (𝟙 NFin.{u + 2}) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [lift_fst, Category.assoc, comp_const]
    · simp only [lift_snd, Category.assoc, Category.comp_id]
  exact (reassoc_of% h) _

/-- **Over a ring with one element there is a module functor:** it takes every algebra to the
trivial category. -/
theorem exists_moduleFunctor_of_subsingleton :
    ∃ Q : ModuleFunctor k, Q.functor = SSet.const TrivialAlgebra.algebra.{u, u + 1} := by
  let T : (commutativeAlgebras PrLTensor.proj.{u, u + 1} : SSet.{u + 2}) _⦋0⦌ :=
    TrivialAlgebra.algebra.{u, u + 1}
  refine ⟨⟨SSet.const T, ?_⟩, rfl⟩
  rw [algebraFamilyDiagram_const]
  let r := catElements.proj (SSet.uliftFunctor.{u + 2, u + 1}.map
    (snd (nerve (SimplicialObject (CommAlgCat.{u} k))) NFin.{u + 1}) ≫ PrLTensor.algebraDiagram T)
  have hr : IsIso r := MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms _)
    (isPullback_elementsPull CatObj.forget _ _) TrivialAlgebra.isIso_proj
  have hq := trivialFibrations_simplicialModuleFamilyProj k
  obtain ⟨s, hs⟩ := exists_comp_eq_of_trivialFibrations hq r
  refine ⟨s, (isCoCartesianFamily_simplicialModuleFamilyProj k).1, hs,
    simplicialModuleFamilyProj k ≫ inv r, ?_, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · exact areNaturallyEquivalentOver_of_trivialFibrations (MorphismProperty.rlp_of_isIso _ _) (by
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hs, Category.id_comp])
  · exact areNaturallyEquivalentOver_of_trivialFibrations hq (by
      rw [Category.assoc, Category.assoc, hs, IsIso.inv_hom_id, Category.comp_id, Category.id_comp])

end ComplementaryLemmas

end
