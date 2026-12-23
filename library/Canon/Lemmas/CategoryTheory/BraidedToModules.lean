/-
Functors to modules that are full on maps out of the unit.
-/
import Canon.Lemmas.CategoryTheory.BraidedTensorator
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Braided functors to modules

Let `W` be a functor from a symmetric monoidal category to the modules over a ring `k` that turns
tensor products into tensor products, naturally.  If the value at the unit is free on a generator
`e` and every element of a value `W X` is the image of `e` under a map from the unit to `X`, then
`W` is a braided functor: all laws hold up to one scalar, by which the unit is corrected.

## Main results

* `Supplements.nonempty_braided_of_exists_map_unit`
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace Supplements

variable {k : Type u} [CommRing k] {D : Type*} [Category* D] [MonoidalCategory D]
  [SymmetricCategory D] (W : D ⥤ ModuleCat.{u} k)

/-- A functor to modules with natural isomorphisms `W X ⊗ W Y ≅ W (X ⊗ Y)` whose values are the
images of one generator under the maps out of the unit is braided. -/
theorem nonempty_braided_of_exists_map_unit (μ : ∀ X Y, W.obj X ⊗ W.obj Y ≅ W.obj (X ⊗ Y))
    (hμ : ∀ {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y'),
      (W.map f ⊗ₘ W.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ W.map (f ⊗ₘ g))
    (e : 𝟙_ (ModuleCat.{u} k) ≅ W.obj (𝟙_ D))
    (hW : ∀ (X : D) (v : W.obj X), ∃ f : 𝟙_ D ⟶ X, W.map f (e.hom (1 : k)) = v) :
    Nonempty W.Braided := by
  set l : W.obj (𝟙_ D) := e.hom (1 : k) with hl
  have hnat : ∀ {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') (x : W.obj X) (y : W.obj Y),
      (μ X' Y').hom (W.map f x ⊗ₜ W.map g y) = W.map (f ⊗ₘ g) ((μ X Y).hom (x ⊗ₜ y)) :=
    fun f g x y => congrArg (fun t => t.hom (x ⊗ₜ y)) (hμ f g)
  have hcomp : ∀ {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (x : W.obj X),
      W.map g (W.map f x) = W.map (f ≫ g) x := fun f g x =>
    congrArg (fun t => t.hom x) (W.map_comp f g).symm
  -- the product of the generator with itself is the generator up to a scalar `c`
  obtain ⟨c, hc⟩ : ∃ c : k, W.map (λ_ (𝟙_ D)).hom ((μ _ _).hom (l ⊗ₜ l)) = c • l := by
    refine ⟨e.inv (W.map (λ_ (𝟙_ D)).hom ((μ _ _).hom (l ⊗ₜ l))), ?_⟩
    rw [hl, ← map_smul, smul_eq_mul, mul_one]
    exact (congrArg (fun t => t.hom (W.map (λ_ (𝟙_ D)).hom ((μ _ _).hom (l ⊗ₜ l))))
      e.inv_hom_id).symm
  have hl₂ : (μ _ _).hom (l ⊗ₜ l) = c • W.map (λ_ (𝟙_ D)).inv l := by
    rw [← map_smul, ← hc]
    exact (congrArg (fun t => t.hom ((μ _ _).hom (l ⊗ₜ l)))
      (W.mapIso (λ_ (𝟙_ D))).hom_inv_id).symm
  -- this scalar is invertible
  obtain ⟨d, hd⟩ : ∃ d : k, d * c = 1 := by
    let θ : 𝟙_ (ModuleCat.{u} k) ≅ 𝟙_ (ModuleCat.{u} k) := (λ_ _).symm ≪≫ (e ⊗ᵢ e) ≪≫ μ _ _ ≪≫
      W.mapIso (λ_ (𝟙_ D)) ≪≫ e.symm
    have h₁ : θ.hom (1 : k) = c := by
      change e.inv (W.map (λ_ (𝟙_ D)).hom ((μ _ _).hom (l ⊗ₜ l))) = c
      have h : e.inv (e.hom (1 : k)) = (1 : k) := congrArg (fun t => t.hom (1 : k)) e.hom_inv_id
      rw [hc, map_smul, hl, h, smul_eq_mul, mul_one]
    have h₂ : θ.hom (θ.inv (1 : k)) = (1 : k) := congrArg (fun t => t.hom (1 : k)) θ.inv_hom_id
    refine ⟨θ.inv (1 : k), ?_⟩
    rw [← h₁, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    exact h₂
  let η : 𝟙_ (ModuleCat.{u} k) ≅ W.obj (𝟙_ D) :=
    { hom := d • e.hom
      inv := c • e.inv
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, hd, one_smul, e.hom_inv_id]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm, hd, one_smul, e.inv_hom_id] }
  have hid : W.map (𝟙 (𝟙_ D)) l = l := congrArg (fun t => t.hom l) (W.map_id _)
  refine W.nonempty_braided_of_tensorator μ η hμ (fun X Y Z => ?_) (fun X => ?_) fun X Y => ?_
  · refine ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z => ?_
    obtain ⟨f, rfl⟩ := hW X x
    obtain ⟨g, rfl⟩ := hW Y y
    obtain ⟨h, rfl⟩ := hW Z z
    change W.map (α_ X Y Z).hom ((μ _ _).hom ((μ _ _).hom (W.map f l ⊗ₜ W.map g l) ⊗ₜ W.map h l)) =
      (μ _ _).hom (W.map f l ⊗ₜ (μ _ _).hom (W.map g l ⊗ₜ W.map h l))
    have h₁ := hnat (λ_ (𝟙_ D)).inv (𝟙 _) l l
    have h₂ := hnat (𝟙 _) (λ_ (𝟙_ D)).inv l l
    rw [hid] at h₁ h₂
    rw [hnat, hnat, hnat, hnat, hl₂]
    simp only [← smul_tmul', tmul_smul, map_smul, h₁, h₂, hcomp, hl₂]
    have h₃ : (λ_ (𝟙_ D)).inv ≫ ((λ_ (𝟙_ D)).inv ⊗ₘ 𝟙 (𝟙_ D)) ≫ (α_ _ _ _).hom =
        (λ_ (𝟙_ D)).inv ≫ (𝟙 (𝟙_ D) ⊗ₘ (λ_ (𝟙_ D)).inv) := by monoidal
    simp only [Category.assoc, associator_naturality, reassoc_of% h₃]
  · refine ModuleCat.MonoidalCategory.tensor_ext fun r x => ?_
    obtain ⟨f, rfl⟩ := hW X x
    have h₁ := hnat (𝟙 _) f l l
    rw [hid] at h₁
    have h₂ : η.hom r = (r * d) • l := by
      have h : e.hom r = r • l := by rw [hl, ← map_smul, smul_eq_mul, mul_one]
      change d • e.hom r = _
      rw [h, smul_smul, mul_comm]
    change r • W.map f l = W.map (λ_ X).hom ((μ _ _).hom (η.hom r ⊗ₜ W.map f l))
    rw [h₂, ← smul_tmul', map_smul, map_smul, h₁, hcomp, id_tensorHom,
      leftUnitor_naturality, ← hcomp, hc, map_smul, smul_smul, mul_assoc, hd, mul_one]
  · refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    obtain ⟨f, rfl⟩ := hW X x
    obtain ⟨g, rfl⟩ := hW Y y
    change W.map (β_ X Y).hom ((μ _ _).hom (W.map f l ⊗ₜ W.map g l)) =
      (μ _ _).hom (W.map g l ⊗ₜ W.map f l)
    have h : (β_ (𝟙_ D) (𝟙_ D)).hom = 𝟙 _ := by
      rw [braiding_tensorUnit_left]
      monoidal
    rw [hnat, hnat, hcomp, BraidedCategory.braiding_naturality, h, Category.id_comp]

end Supplements
