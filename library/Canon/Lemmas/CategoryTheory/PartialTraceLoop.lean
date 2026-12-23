/-
The loop that closes one tensor factor with an exact pairing: its image under a monoidal
functor, and its value in the category of modules.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CategoryTheory.ModuleCatDual

/-!
# Closing a tensor factor with an exact pairing

Let `h : X ⊗ V ⟶ X ⊗ W` be a morphism of a monoidal category, and let `c : 𝟙 ⟶ X' ⊗ X` and
`e : X' ⊗ X ⟶ 𝟙` be two morphisms.  The *loop* of `h` is the composite

`V ≅ 𝟙 ⊗ V ⟶ (X' ⊗ X) ⊗ V ≅ X' ⊗ (X ⊗ V) ⟶ X' ⊗ (X ⊗ W) ≅ (X' ⊗ X) ⊗ W ⟶ 𝟙 ⊗ W ≅ W`,

which closes the factor `X` of `h`.

## Main results

* `CategoryTheory.Functor.Monoidal.map_loop`: a monoidal functor carries the loop of `h` to the
  loop of the image of `h`, with `c` and `e` replaced by their images, all three read through
  the structure isomorphisms of the functor.
* `TensorProduct.sum_lid_rTensor_coord_eq`: the partial trace over a finite free module, written
  as a sum over a basis, does not depend on the basis.
* `ModuleCat.loop_hom_apply`: in the category of modules, for an exact pairing of `A` and `B`,
  the loop of `g : A ⊗ X ⟶ A ⊗ Y` made with the coevaluation, followed by the exchange of the
  two factors, and the evaluation is the partial trace of `g` over `A`: for every finite basis
  `v` of `A` it sends `x` to the sum of the contractions of `g (vᵢ ⊗ x)` with the `i`-th
  coordinate form.
* `CategoryTheory.Functor.Braided.map_loop_hom_apply`: hence a braided monoidal functor with
  values in modules sends the loop made with an exact pairing of `X` and `X'` to the partial
  trace over the image of `X`; the loop of an identity goes to the rank of the image of `X`
  (`CategoryTheory.Functor.Braided.map_loop_id_hom_apply`) and the loop of the braiding of `X`
  with itself to the identity (`CategoryTheory.Functor.Braided.map_loop_braiding_hom_apply`).
-/

open CategoryTheory MonoidalCategory

universe v u v' u'

namespace CategoryTheory.Functor.Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor carries the loop of `h : X ⊗ V ⟶ X ⊗ W` made with `c : 𝟙 ⟶ X' ⊗ X` and
`e : X' ⊗ X ⟶ 𝟙` to the loop of `F.map h` made with `F.map c` and `F.map e`, the three
morphisms being read through the structure isomorphisms of `F`. -/
theorem map_loop {X X' V W : C} (c : 𝟙_ C ⟶ X' ⊗ X) (e : X' ⊗ X ⟶ 𝟙_ C) (h : X ⊗ V ⟶ X ⊗ W) :
    F.map ((λ_ V).inv ≫ c ▷ V ≫ (α_ X' X V).hom ≫ X' ◁ h ≫ (α_ X' X W).inv ≫ e ▷ W ≫
        (λ_ W).hom) =
      (λ_ (F.obj V)).inv ≫ (ε F ≫ F.map c ≫ δ F X' X) ▷ F.obj V ≫
        (α_ (F.obj X') (F.obj X) (F.obj V)).hom ≫
        F.obj X' ◁ (μ F X V ≫ F.map h ≫ δ F X W) ≫
        (α_ (F.obj X') (F.obj X) (F.obj W)).inv ≫
        (μ F X' X ≫ F.map e ≫ η F) ▷ F.obj W ≫ (λ_ (F.obj W)).hom := by
  simp only [Functor.map_comp, map_whiskerLeft, map_whiskerRight, map_associator,
    map_associator_inv, map_leftUnitor, map_leftUnitor_inv, Category.assoc, μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

end CategoryTheory.Functor.Monoidal

namespace TensorProduct

variable {k : Type*} [CommRing k] {A X Y : Type*} [AddCommGroup A] [Module k A] [AddCommGroup X]
  [Module k X] [AddCommGroup Y] [Module k Y]

/-- The linear map from `A* ⊗ A` to `Y` attached to a linear map `g` from `A ⊗ X` to `A ⊗ Y` and
a vector `x` of `X`: it sends `φ ⊗ a` to `g (a ⊗ x)` contracted with `φ` in its first factor. -/
noncomputable def contractLoop (g : A ⊗[k] X →ₗ[k] A ⊗[k] Y) (x : X) :
    Module.Dual k A ⊗[k] A →ₗ[k] Y :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun (φ : Module.Dual k A) (a : A) =>
      TensorProduct.lid k Y (φ.rTensor Y (g (a ⊗ₜ[k] x))))
      (fun φ φ' a => by simp [LinearMap.rTensor_add])
      (fun c φ a => by simp [LinearMap.rTensor_smul])
      (fun φ a a' => by simp [TensorProduct.add_tmul])
      (fun c φ a => by simp [← TensorProduct.smul_tmul']))

/-- On a pure tensor `φ ⊗ a` the map `contractLoop g x` is `g (a ⊗ x)` contracted with `φ` in its
first factor. -/
@[simp]
theorem contractLoop_tmul (g : A ⊗[k] X →ₗ[k] A ⊗[k] Y) (x : X) (φ : Module.Dual k A) (a : A) :
    contractLoop g x (φ ⊗ₜ[k] a) = TensorProduct.lid k Y (φ.rTensor Y (g (a ⊗ₜ[k] x))) :=
  rfl

/-- The element `∑ vⁱ ⊗ vᵢ` of `A* ⊗ A` is the same for all finite bases `v` of `A`. -/
theorem sum_coord_tmul_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (v : Module.Basis ι k A)
    (w : Module.Basis κ k A) : ∑ i, v.coord i ⊗ₜ[k] v i = ∑ j, w.coord j ⊗ₜ[k] w j := by
  classical
  apply (dualTensorHomEquivOfBasis v).injective
  refine LinearMap.ext fun a => ?_
  simp only [dualTensorHomEquivOfBasis_apply, map_sum, LinearMap.sum_apply, dualTensorHom_apply,
    Module.Basis.coord_apply]
  rw [v.sum_repr a, w.sum_repr a]

/-- The partial trace of a linear map `g` from `A ⊗ X` to `A ⊗ Y` over `A` does not depend on
the basis: the sum over `i` of `g (vᵢ ⊗ x)` contracted with the `i`-th coordinate form is the
same for all finite bases `v` of `A`. -/
theorem sum_lid_rTensor_coord_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (v : Module.Basis ι k A)
    (w : Module.Basis κ k A) (g : A ⊗[k] X →ₗ[k] A ⊗[k] Y) (x : X) :
    ∑ i, TensorProduct.lid k Y ((v.coord i).rTensor Y (g (v i ⊗ₜ[k] x))) =
      ∑ j, TensorProduct.lid k Y ((w.coord j).rTensor Y (g (w j ⊗ₜ[k] x))) := by
  have h := congrArg (contractLoop g x) (sum_coord_tmul_eq v w)
  simpa only [map_sum, contractLoop_tmul] using h

end TensorProduct

namespace ModuleCat

open TensorProduct

variable {k : Type u} [CommRing k] (A B : ModuleCat.{u} k) [ExactPairing A B]

/-- If the coevaluation of an exact pairing of modules sends `1` to `∑ aⱼ ⊗ bⱼ` and `v` is a
finite basis of `A`, then `∑ ev (bⱼ ⊗ -) ⊗ aⱼ = ∑ vⁱ ⊗ vᵢ` in `A* ⊗ A`: both are the element
of the identity of `A`. -/
theorem sum_exactPairingDualEquiv_tmul_eq {ι : Type*} [Fintype ι] (v : Module.Basis ι k A)
    (S : Finset (A × B)) (hS : (η_ A B).hom (1 : k) = ∑ j ∈ S, j.1 ⊗ₜ[k] j.2) :
    ∑ j ∈ S, exactPairingDualEquiv A B j.2 ⊗ₜ[k] j.1 = ∑ i, v.coord i ⊗ₜ[k] v i := by
  classical
  apply (dualTensorHomEquivOfBasis v).injective
  refine LinearMap.ext fun a => ?_
  simp only [dualTensorHomEquivOfBasis_apply, map_sum, LinearMap.sum_apply, dualTensorHom_apply,
    exactPairingDualEquiv_apply, Module.Basis.coord_apply]
  rw [sum_evaluation_smul_eq A B S hS a]
  exact (v.sum_repr a).symm

/-- Contracting `b ⊗ y`, for `y` in `A ⊗ Y`, with the evaluation of an exact pairing in its
first two factors is applying the linear form `ev (b ⊗ -)` to the first factor of `y`. -/
theorem lid_rTensor_evaluation_assoc_symm {Y : Type u} [AddCommGroup Y] [Module k Y] (b : B)
    (y : A ⊗[k] Y) :
    TensorProduct.lid k Y
        ((ε_ A B).hom.rTensor Y ((TensorProduct.assoc k B A Y).symm (b ⊗ₜ[k] y))) =
      TensorProduct.lid k Y ((exactPairingDualEquiv A B b).rTensor Y y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => simp
  | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']

/-- In the category of modules, the loop of `g : A ⊗ X ⟶ A ⊗ Y` made with the coevaluation of
an exact pairing of `A` and `B`, followed by the exchange of the two factors, and with its
evaluation is the partial trace of `g` over `A`: for a finite basis `v` of `A`, it sends `x` to
the sum over `i` of `g (vᵢ ⊗ x)` contracted with the `i`-th coordinate form of `v`. -/
theorem loop_hom_apply {ι : Type*} [Fintype ι] (v : Module.Basis ι k A) {X Y : ModuleCat.{u} k}
    (g : A ⊗ X ⟶ A ⊗ Y) (x : X) :
    ((λ_ X).inv ≫ (η_ A B ≫ (β_ A B).hom) ▷ X ≫ (α_ B A X).hom ≫ B ◁ g ≫ (α_ B A Y).inv ≫
        ε_ A B ▷ Y ≫ (λ_ Y).hom).hom x =
      ∑ i, TensorProduct.lid k Y ((v.coord i).rTensor Y (g.hom (v i ⊗ₜ[k] x))) := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset ((η_ A B).hom (1 : k))
  have hL : ((λ_ X).inv ≫ (η_ A B ≫ (β_ A B).hom) ▷ X ≫ (α_ B A X).hom ≫ B ◁ g ≫
      (α_ B A Y).inv ≫ ε_ A B ▷ Y ≫ (λ_ Y).hom).hom x =
      contractLoop g.hom x (∑ j ∈ S, exactPairingDualEquiv A B j.2 ⊗ₜ[k] j.1) := by
    rw [map_sum]
    simp only [contractLoop_tmul, ← lid_rTensor_evaluation_assoc_symm]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply]
    have h0 : (η_ A B ≫ (β_ A B).hom).hom (1 : k) = ∑ j ∈ S, j.2 ⊗ₜ[k] j.1 := by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, hS, map_sum]
      rfl
    have h1 : ((η_ A B ≫ (β_ A B).hom) ▷ X).hom ((1 : k) ⊗ₜ[k] x) =
        ∑ j ∈ S, (j.2 ⊗ₜ[k] j.1) ⊗ₜ[k] x := by
      erw [ModuleCat.MonoidalCategory.whiskerRight_apply]
      erw [h0]
      rw [TensorProduct.sum_tmul]
    erw [h1]
    simp only [map_sum]
    rfl
  rw [hL, sum_exactPairingDualEquiv_tmul_eq A B v S hS, map_sum]
  simp only [contractLoop_tmul]

end ModuleCat

namespace CategoryTheory.Functor.Braided

open Functor.LaxMonoidal Functor.OplaxMonoidal TensorProduct

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [BraidedCategory C] {k : Type u}
  [CommRing k] (F : C ⥤ ModuleCat.{u} k) [F.Braided]

/-- A braided monoidal functor `F` with values in modules sends the loop of
`h : X ⊗ V ⟶ X ⊗ W` made with the coevaluation of an exact pairing of `X` and `X'`, followed
by the braiding, and with its evaluation to the partial trace over `F.obj X` of `F.map h` read
through the tensor comparisons of `F`: for a finite basis `v` of `F.obj X`, it sends `x` to the
sum over `i` of the image of `vᵢ ⊗ x` contracted with the `i`-th coordinate form of `v`. -/
theorem map_loop_hom_apply {X X' V W : C} [ExactPairing X X'] {ι : Type*} [Fintype ι]
    (v : Module.Basis ι k (F.obj X)) (h : X ⊗ V ⟶ X ⊗ W) (x : F.obj V) :
    (F.map ((λ_ V).inv ≫ (η_ X X' ≫ (β_ X X').hom) ▷ V ≫ (α_ X' X V).hom ≫ X' ◁ h ≫
        (α_ X' X W).inv ≫ ε_ X X' ▷ W ≫ (λ_ W).hom)).hom x =
      ∑ i, TensorProduct.lid k (F.obj W) ((v.coord i).rTensor (F.obj W)
        ((μ F X V ≫ F.map h ≫ δ F X W).hom (v i ⊗ₜ[k] x))) := by
  let _ := Functor.Monoidal.mapExactPairing F X X'
  have hc : ε F ≫ F.map (η_ X X' ≫ (β_ X X').hom) ≫ δ F X' X =
      η_ (F.obj X) (F.obj X') ≫ (β_ (F.obj X) (F.obj X')).hom := by
    change _ = (ε F ≫ F.map (η_ X X') ≫ δ F X X') ≫ _
    simp only [Functor.map_comp, Functor.map_braiding, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  have he : μ F X' X ≫ F.map (ε_ X X') ≫ η F = ε_ (F.obj X) (F.obj X') := rfl
  rw [Functor.Monoidal.map_loop, hc, he]
  exact ModuleCat.loop_hom_apply (F.obj X) (F.obj X') v _ x

/-- A braided monoidal functor with values in modules sends the loop of the identity of `X ⊗ V`
to the multiplication by the number of vectors of a finite basis of `F.obj X`. -/
theorem map_loop_id_hom_apply {X X' V : C} [ExactPairing X X'] {ι : Type*} [Fintype ι]
    (v : Module.Basis ι k (F.obj X)) (x : F.obj V) :
    (F.map ((λ_ V).inv ≫ (η_ X X' ≫ (β_ X X').hom) ▷ V ≫ (α_ X' X V).hom ≫ X' ◁ 𝟙 (X ⊗ V) ≫
        (α_ X' X V).inv ≫ ε_ X X' ▷ V ≫ (λ_ V).hom)).hom x = Fintype.card ι • x := by
  rw [map_loop_hom_apply F v]
  have h : μ F X V ≫ F.map (𝟙 (X ⊗ V)) ≫ δ F X V = 𝟙 _ := by simp
  rw [h]
  simp

/-- A braided monoidal functor with values in modules sends the loop of the braiding of `X`
with itself to the identity, when `F.obj X` has a finite basis. -/
theorem map_loop_braiding_hom_apply {X X' : C} [ExactPairing X X'] {ι : Type*} [Fintype ι]
    (v : Module.Basis ι k (F.obj X)) (x : F.obj X) :
    (F.map ((λ_ X).inv ≫ (η_ X X' ≫ (β_ X X').hom) ▷ X ≫ (α_ X' X X).hom ≫
        X' ◁ (β_ X X).hom ≫ (α_ X' X X).inv ≫ ε_ X X' ▷ X ≫ (λ_ X).hom)).hom x = x := by
  rw [map_loop_hom_apply F v]
  have h : μ F X X ≫ F.map (β_ X X).hom ≫ δ F X X = (β_ (F.obj X) (F.obj X)).hom := by
    simp [Functor.map_braiding]
  rw [h]
  have hβ : ∀ y z : F.obj X, (β_ (F.obj X) (F.obj X)).hom.hom (y ⊗ₜ[k] z) = z ⊗ₜ[k] y :=
    fun y z => rfl
  simp only [hβ, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply]
  exact v.sum_repr x

end CategoryTheory.Functor.Braided
