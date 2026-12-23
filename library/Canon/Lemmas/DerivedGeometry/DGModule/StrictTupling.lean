import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearRegroup
import Canon.Lemmas.DerivedGeometry.DGModule.StrictTensor

/-!
# Strict maps into tuples of semifree modules

A map into a tuple of semifree modules is given by its components, and a map out of a tuple
factors through every map that sends tuples of generators bijectively to generators.

## Main definitions and results

* `DerivedGeometry.tupleHom`: the map with given components.
* `DerivedGeometry.tupleHom_comp_tupleProjection`: its components.
* `DerivedGeometry.exists_fac_of_gensEquiv`: factorisation.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The components at a position lie over the same positions. -/
theorem fibre_comp_rho {m n : FinPtd.{u}} (α : m ⟶ n) (j : Fin n.card) :
    fibre (α ≫ FinPtd.rho.{u} n.card j : m ⟶ FinPtd.of.{u} 1) (0 : Fin 1) = fibre α j := by
  ext a
  rw [mem_fibre, mem_fibre]
  change (α a).bind (FinPtd.rho.{u} n.card j) = some 0 ↔ α a = some j
  cases α a with
  | none => simp
  | some l =>
    change (if l = j then some (0 : Fin 1) else none) = some 0 ↔ _
    split <;> simp_all

variable {X Y : SemifreeOperators R.1} (α : X.index ⟶ Y.index)
  (G : ∀ j, X ⟶ oneOperators R (Y.obj j))
  (hG : ∀ j, (G j).1.indexHom = α ≫ FinPtd.rho.{u} Y.index.card j)

include hG in
/-- A component, as a multilinear map at the positions over it. -/
theorem exists_component (j : Fin Y.index.card) :
    ∃ g : MultilinearMap (𝟙 R.1.obj) (fun a => (X.obj a).toDGModule) (fibre α j)
        (Y.obj j).toDGModule, g.toFun = ((G j).1.maps (0 : Fin 1)).toFun := by
  have key : ∀ (χ : R.1 ⟶ R.1) (γ : X.index ⟶ FinPtd.of.{u} 1),
      χ = (G j).1.algHom → γ = (G j).1.indexHom →
      ∃ g : MultilinearMap χ.hom (fun a => (X.obj a).toDGModule) (fibre γ (0 : Fin 1))
          (Y.obj j).toDGModule, g.toFun = ((G j).1.maps (0 : Fin 1)).toFun := by
    rintro _ _ rfl rfl
    exact ⟨_, rfl⟩
  have h := key (𝟙 R.1) _ (G j).2.symm (hG j).symm
  rw [fibre_comp_rho] at h
  exact h

/-- The map with given components. -/
noncomputable def tupleHom : X ⟶ Y :=
  ⟨⟨𝟙 R.1, α, fun j => (exists_component α G hG j).choose⟩, rfl⟩

@[simp] theorem tupleHom_indexHom : (tupleHom α G hG).1.indexHom = α := rfl

/-- The values of the map with given components. -/
theorem tupleHom_maps (j : Fin Y.index.card) (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    ((tupleHom α G hG).1.maps j).toFun x = ((G j).1.maps (0 : Fin 1)).toFun x :=
  congrFun (exists_component α G hG j).choose_spec x

/-- A map followed by a projection has the values of the component. -/
theorem comp_tupleProjection_maps (F : X ⟶ Y) (j : Fin Y.index.card)
    (x : ∀ a, ((X.obj a).toDGModule).Homog) :
    ((F ≫ tupleProjection Y j).1.maps (0 : Fin 1)).toFun x = (F.1.maps j).toFun x :=
  ModuleTuple.comp_unaryHom_maps (X := Y.toModuleTuple)
    (Y := (oneOperators R (Y.obj j)).toModuleTuple) (𝟙 R.1) (FinPtd.rho.{u} Y.index.card j)
    (fun _ => j) (fibre_rho Y.index.card j) (fun _ => ModuleTuple.toRestrictId (𝟙 _)) F.1
    (0 : Fin 1) x

/-- The components of the map with given components. -/
theorem tupleHom_comp_tupleProjection (j : Fin Y.index.card) :
    tupleHom α G hG ≫ tupleProjection Y j = G j := by
  refine Subtype.ext (ModuleTuple.Hom.ext ((Category.id_comp _).trans (G j).2.symm) (hG j).symm
    fun l x => ?_)
  obtain rfl : l = (0 : Fin 1) := Fin.fin_one_eq_zero l
  exact (comp_tupleProjection_maps _ j x).trans (tupleHom_maps α G hG j x)

/-- A map out of a tuple factors through a map that sends tuples of generators bijectively to
generators. -/
theorem exists_fac_of_gensEquiv {Z : SemifreeModule R.1.obj} (F : X ⟶ Y)
    (b : ∀ j, (Y.obj j).basis ≃ Gens X.obj (fibre F.1.indexHom j))
    (hb : ∀ j i, (F.1.maps j).value (genTuple (b j i)) = (Y.obj j).gen i)
    (K : X ⟶ oneOperators R Z) (β : Y.index ⟶ (oneOperators R Z).index)
    (hβ : F.1.indexHom ≫ β = K.1.indexHom) :
    ∃ H : Y ⟶ oneOperators R Z, H.1.indexHom = β ∧ F ≫ H = K := by
  have key : ∀ (χ : R.1 ⟶ R.1) (γ : X.index ⟶ (oneOperators R Z).index),
      χ = K.1.algHom → γ = K.1.indexHom →
      ∃ K' : MultilinearMap χ.hom (fun a => (X.obj a).toDGModule) (fibre γ (0 : Fin 1))
          Z.toDGModule, K'.toFun = (K.1.maps (0 : Fin 1)).toFun := by
    rintro _ _ rfl rfl
    exact ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ := key (F.1.algHom ≫ 𝟙 R.1) (F.1.indexHom ≫ β)
    ((Category.comp_id _).trans (F.2.trans K.2.symm)) hβ
  obtain ⟨H, hH, -⟩ := existsUnique_comp_eq (M₀ := X.obj) (Y := Y.obj) F.1.maps b hb
    (isPreimage_fibre F.1.indexHom β (0 : Fin 1)) K'
  have hfib : ∀ l : Fin 1, fibre β l = fibre β (0 : Fin 1) := fun l => by
    rw [Fin.fin_one_eq_zero l]
  refine ⟨⟨⟨𝟙 R.1, β, fun l => (hfib l).symm ▸ H⟩, rfl⟩, rfl, ?_⟩
  refine Subtype.ext (ModuleTuple.Hom.ext ((Category.comp_id _).trans (F.2.trans K.2.symm)) hβ
    fun l x => ?_)
  obtain rfl : l = (0 : Fin 1) := Fin.fin_one_eq_zero l
  refine Eq.trans ?_ ((congrArg (fun G' => MultilinearMap.toFun G' x) hH).trans (congrFun hK' x))
  change ((crossing _ _ _).negOnePow : ℤ) • _ = ((crossing _ _ _).negOnePow : ℤ) • _
  rfl

end DerivedGeometry
