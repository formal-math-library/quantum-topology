/-
The categories of graded modules of a weight are those of the blocks, for any set of colours.
-/
import Canon.Bridge.Proofs.KacMoody.GradedAction
import Canon.Bridge.Proofs.Stendhal.GeneralWeights
import Canon.Other.Proofs.Category.GradedModule.Restrict
import Canon.Other.Proofs.Lemmas.Category.GradedModule.Shift
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.BlockModules
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Graded modules of a weight and modules over one content

When the roots are independent a weight has at most one content. For a lift of a functor model
to the graded modules of weights over the product of all `T^λ(ν)`, the category of the weight of
`ν` is then that of the finite-dimensional graded modules over `T^λ(ν)`, and the empty word with
a shift is the shift.

## Main definitions

* `Canon.Stendhal.Components.weightEquivalence`: the equivalence.
* `Canon.Stendhal.Components.weightShiftIso`: the empty word is a shift.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open TensorProductAlgebra (degreePiece)
open GradedLeftModule (finiteDimensional finiteShiftFunctor)

universe u v w u₂ u₃

open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {X : Type w} [AddCommGroup X] {α : I → X} {Λ : X}
  {L : Type u₂} {G : Type u₃} {dom cod : G → List L}
  {E : FunctorModel k dom cod (ModuleCat.{max u v} (Components P lam))}
  {act : L → X → X} {reg : G → X} {gdeg : G → ℤ} {S : E.GradedLift act reg gdeg}
  (hS : ∀ x M Pc, S.IsGraded x M Pc ↔ IsWeightGraded P lam α Λ x M Pc)
  (hroot : LinearIndependent ℤ α) {ν : I →₀ ℕ} {x : X}
  (hx : generalWeight α Λ (contentBlock ν) = x)

section toBlock

variable (M : S.Modules x)

include hS hroot hx in
/-- The block of the content fixes a module of its weight. -/
lemma blockIdem_smul_weight (m : M.module) : blockIdem P lam (contentBlock ν) • m = m := by
  rcases ((hS _ _ _).1 M.isGraded).inWeight with h | ⟨y, hy, hM⟩
  · exact h.elim _ _
  obtain rfl := generalWeight_injective (Λ := Λ) hroot (hy.trans hx.symm)
  exact hM m

include hS hroot hx in
/-- Only the component of the content acts. -/
lemma single_smul_weight (b : Components P lam) (m : M.module) :
    (Pi.single ν (b ν) : Components P lam) • m = b • m := by
  rw [← blockIdem_contentBlock, mul_smul, blockIdem_smul_weight hS hroot hx M]

/-- The action of the component at the content. -/
@[implicit_reducible] def weightModule : Module (TensorProductAlgebra P lam ν) M.module where
  smul a m := (Pi.single ν a : Components P lam) • m
  one_smul m := (single_smul_weight hS hroot hx M 1 m).trans (one_smul _ m)
  mul_smul a a' m := by
    show (Pi.single ν (a * a') : Components P lam) • m =
      (Pi.single ν a : Components P lam) • (Pi.single ν a' : Components P lam) • m
    rw [Pi.single_mul, mul_smul]
  smul_zero a := smul_zero (Pi.single ν a : Components P lam)
  smul_add a m m' := smul_add (Pi.single ν a : Components P lam) m m'
  add_smul a a' m := by
    show (Pi.single ν (a + a') : Components P lam) • m = _
    rw [Pi.single_add, add_smul]
    rfl
  zero_smul m := by
    show (Pi.single ν (0 : TensorProductAlgebra P lam ν) : Components P lam) • m = 0
    rw [Pi.single_zero, zero_smul]

/-- The graded module over the content. -/
def toBlockObj : GradedLeftModule.{max u v} (degreePiece P lam ν) where
  carrier := M.module
  algebraModule := weightModule hS hroot hx M
  isScalarTower := letI := weightModule hS hroot hx M
    ⟨fun c a m => show (Pi.single ν (c • a) : Components P lam) • m =
      c • (Pi.single ν a : Components P lam) • m by rw [Pi.single_smul, smul_assoc]⟩
  piece := M.grade
  isInternal := by
    convert DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((hS _ _ _).1 M.isGraded).indep ((hS _ _ _).1 M.isGraded).iSup_eq_top
  smul_mem ha hm := ((hS _ _ _).1 M.isGraded).smul_mem (single_mem_degree ha) hm

end toBlock

/-- From graded modules of a weight to modules over the content. -/
def toBlock : S.Modules x ⥤
    (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory where
  obj M := ⟨toBlockObj hS hroot hx M, ((hS _ _ _).1 M.isGraded).finite⟩
  map {M N} f := ObjectProperty.homMk
    { toLinearMap :=
        { toFun := f.hom.hom
          map_add' := map_add f.hom.hom
          map_smul' := fun a m =>
            LinearMap.map_smul f.hom.hom (Pi.single ν a : Components P lam) _ }
      map_mem := fun {p m} hm =>
        show f.hom.hom m ∈ N.grade p from add_zero p ▸ f.isHomogeneous p m hm }

section ofBlock

variable (N : GradedLeftModule.{max u v} (degreePiece P lam ν))

/-- A module over a content as a module over all contents. -/
abbrev extendModule : ModuleCat.{max u v} (Components P lam) :=
  (ModuleCat.restrictScalars (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj
    (ModuleCat.of (TensorProductAlgebra P lam ν) N.carrier)

/-- The elements of the extended module in the module. -/
def extendVal : extendModule N →ₗ[k] N.carrier where
  toFun m := m
  map_add' _ _ := rfl
  map_smul' c m := algebraMap_smul (M := N.carrier) (TensorProductAlgebra P lam ν) c m

/-- Its pieces. -/
def extendPiece (p : ℤ) : Submodule k (extendModule N) := (N.piece p).comap (extendVal N)

include hx in
/-- It is a graded module of the weight of the content. -/
lemma isWeightGraded_extend (h : finiteDimensional (degreePiece P lam ν) N) :
    IsWeightGraded P lam α Λ x (extendModule N) (extendPiece N) := by
  have hN : Module.Finite k N.carrier := h
  have hbij : Function.Bijective (extendVal N) := Function.bijective_id
  let e := LinearEquiv.ofBijective (extendVal N) hbij
  have hint : DirectSum.IsInternal N.piece := by convert N.isInternal
  have hcomap : extendPiece N = Submodule.comap e.toLinearMap ∘ N.piece := rfl
  refine ⟨Or.inr ⟨contentBlock ν, hx, fun m => ?_⟩, Module.Finite.equiv e.symm, ?_, ?_, ?_⟩
  · show (if contentBlock ν = contentBlock ν then (1 : TensorProductAlgebra P lam ν) else 0) •
      (m : N.carrier) = _
    rw [if_pos rfl, one_smul]
  · rw [hcomap]
    simp only [Function.comp_def, Submodule.comap_equiv_eq_map_symm, ← Submodule.map_iSup,
      hint.submodule_iSup_eq_top, Submodule.map_top, LinearEquiv.range]
  · rw [hcomap]
    exact hint.submodule_iSupIndep.map_orderIso
      (Submodule.orderIsoMapComap e).symm
  · intro a p b m hb hm
    exact N.smul_mem (mem_degree.1 hb ν) hm

end ofBlock

/-- From modules over a content to graded modules of its weight. -/
def ofBlock :
    (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory ⥤ S.Modules x where
  obj N := ⟨extendModule N.obj, extendPiece N.obj,
    (hS _ _ _).2 (isWeightGraded_extend hx N.obj N.property)⟩
  map {M N} f := ⟨(ModuleCat.restrictScalars _).map (ModuleCat.ofHom f.hom.toLinearMap),
    fun p m hm => show f.hom.toLinearMap m ∈ N.obj.piece (p + 0) by
      rw [add_zero]; exact f.hom.map_mem hm⟩

/-- Extending the component gives the module back. -/
def weightUnitIso : 𝟭 (S.Modules x) ≅ toBlock hS hroot hx ⋙ ofBlock hS hx :=
  NatIso.ofComponents (fun M =>
    { hom := ⟨ModuleCat.ofHom (Y := extendModule (toBlockObj hS hroot hx M))
          { toFun := fun m => m
            map_add' := fun _ _ => rfl
            map_smul' := fun b m => (single_smul_weight hS hroot hx M b m).symm },
        fun p m hm => show m ∈ M.grade (p + 0) by rwa [add_zero]⟩
      inv := ⟨ModuleCat.ofHom (X := extendModule (toBlockObj hS hroot hx M))
          { toFun := fun m => (m : M.module)
            map_add' := fun _ _ => rfl
            map_smul' := fun b m => single_smul_weight hS hroot hx M b m },
        fun p m hm => show (m : M.module) ∈ M.grade (p + 0) by rw [add_zero]; exact hm⟩
      hom_inv_id := FunctorModel.GradedLift.Modules.hom_ext rfl
      inv_hom_id := FunctorModel.GradedLift.Modules.hom_ext rfl })
    fun f => FunctorModel.GradedLift.Modules.hom_ext rfl

/-- The component of an extended module is the module. -/
def weightCounitIso : ofBlock hS hx ⋙ toBlock hS hroot hx ≅ 𝟭 _ :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk _
    { hom :=
        { toLinearMap :=
            { toFun := fun m => (m : N.obj.carrier)
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => congrArg (fun c => c • (show N.obj.carrier from m))
                (Pi.single_eq_same ν a) }
          map_mem := fun h => h }
      inv :=
        { toLinearMap :=
            { toFun := fun m => m
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => (congrArg (fun c => c • (show N.obj.carrier from m))
                (Pi.single_eq_same ν a)).symm }
          map_mem := fun h => h } })
    fun f => rfl

/-- The graded modules of the weight of a content are the modules over it. -/
def weightEquivalence : S.Modules x ≌
    (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory :=
  CategoryTheory.Equivalence.mk (toBlock hS hroot hx) (ofBlock hS hx) (weightUnitIso hS hroot hx)
    (weightCounitIso hS hroot hx)

instance : (toBlock hS hroot hx).Additive where

instance : Functor.Linear k (toBlock hS hroot hx) where

instance : (weightEquivalence hS hroot hx).functor.Additive :=
  inferInstanceAs (toBlock hS hroot hx).Additive

instance : Functor.Linear k (weightEquivalence hS hroot hx).functor :=
  inferInstanceAs (Functor.Linear k (toBlock hS hroot hx))

/-- The empty word with a shift is the shift. -/
def weightShiftIso (hw : wordAct act [] x = x) (t : ℤ) :
    (weightEquivalence hS hroot hx).inverse ⋙ S.wordFunctor [] hw t ⋙
      (weightEquivalence hS hroot hx).functor ≅ finiteShiftFunctor t :=
  NatIso.ofComponents (fun N => ObjectProperty.isoMk _
    { hom :=
        { toLinearMap :=
            { toFun := fun m => (m : N.obj.carrier)
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => congrArg (fun c => c • (show N.obj.carrier from m))
                (Pi.single_eq_same ν a) }
          map_mem := fun h => h }
      inv :=
        { toLinearMap :=
            { toFun := fun m => m
              map_add' := fun _ _ => rfl
              map_smul' := fun a m => (congrArg (fun c => c • (show N.obj.carrier from m))
                (Pi.single_eq_same ν a)).symm }
          map_mem := fun h => h } })
    fun f => rfl

end Canon.Stendhal.Components

end
