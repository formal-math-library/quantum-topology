import Canon.RepresentationTheory.FiniteGroup.Character
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Transport

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- The labels of the `ω`-twisted pointed fusion theory on `M` (Kitaev's `f` is `ω`), as a type:
one object for each `x ∈ M`. These are the simple objects of `Vec_M^ω`, with `End x = ℂ` and
`Hom(x, y) = 0` for `x ≠ y`. The type is declared for every `M : Type u` and every function
`ω : M → M → M → Circle`; its category is `ℂ`-linear with morphisms in `Type`, and is monoidal
when `M` is a group and `ω` satisfies the cocycle equation (183) (`instMonoidalCategory`).
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 2, Eqs. (182)-(185).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
structure TwistedGroupCategory (M : Type u) (ω : M → M → M → Circle) where
  /-- The label `x ∈ M` of the simple object. -/
  label : M

namespace TwistedGroupCategory

variable {M : Type u} [Group M] {ω : M → M → M → Circle}

/-- `End x = ℂ`, `Hom(x, y) = 0` for `x ≠ y`: a morphism is a scalar vanishing off the diagonal.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 2, Eqs. (182)-(185).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
instance : Category (TwistedGroupCategory M ω) where
  Hom x y := {c : ℂ // c ≠ 0 → x.label = y.label}
  id _ := ⟨1, fun _ => rfl⟩
  comp f g := ⟨f.1 * g.1, fun h =>
    (f.2 (left_ne_zero_of_mul h)).trans (g.2 (right_ne_zero_of_mul h))⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- `Hom(x, y)` as a subspace of `ℂ`: all of `ℂ` if `x = y`, and `0` otherwise.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 2, Eqs. (182)-(185).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
def homSubmodule (x y : TwistedGroupCategory M ω) : Submodule ℂ ℂ where
  carrier := {c | c ≠ 0 → x.label = y.label}
  add_mem' {a b} ha hb h := by
    by_cases h0 : a = 0
    · exact hb fun hb0 => h (by rw [h0, hb0, add_zero])
    · exact ha h0
  zero_mem' h := absurd rfl h
  smul_mem' c a ha h := ha (right_ne_zero_of_mul h)

/-- The hom-spaces of `Vec_M^f` on labels are abelian groups under addition of scalars.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 2, Eqs. (182)-(185).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
instance : Preadditive (TwistedGroupCategory M ω) where
  homGroup x y := inferInstanceAs (AddCommGroup (homSubmodule x y))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

/-- `Vec_M^f` on labels is `ℂ`-linear.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 2, Eqs. (182)-(185).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
instance : Linear ℂ (TwistedGroupCategory M ω) where
  homModule x y := inferInstanceAs (Module ℂ (homSubmodule x y))
  smul_comp _ _ _ r f g := Subtype.ext (mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_left_comm f.1 r g.1)

section Monoidal

variable [hω : Fact (∀ x y z w : M,
  ω (x * y) z w * ω x y (z * w) = ω x y z * ω x (y * z) w * ω y z w)]

/-- The monoidal structure of the `ω`-twisted theory on labels (Kitaev's `f` is `ω`), for a
group `M` and `ω` satisfying the cocycle equation (183), which is the pentagon: `x ⊗ y = xy`,
unit `1`, the tensor product of morphisms is the product of scalars, the associator
`(x ⊗ y) ⊗ z ⟶ x ⊗ (y ⊗ z)` is the scalar `ω(x,y,z)` (Eq. 182: `ψ ↦ ψ ≫ α` sends the `(xy)z`
tree to `ω(x,y,z)` times the `x(yz)` tree), and the unitors are the scalars `ρ_x = ω(x,1,1)`,
`λ_x = ω(1,1,x)⁻¹`, the inverses of Kitaev's `α_x`, `β_x` of Eq. (184) at `ζ = 1`.
Not claimed: the unitors at another phase `ζ`; that `ω` is normalised; duals; that this is
`Vec_M^ω` (it is the category of its simple objects only).
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 2, Eqs. (182)-(185).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
instance instMonoidalCategory : MonoidalCategory (TwistedGroupCategory M ω) :=
  have key {x y : TwistedGroupCategory M ω} (f : x ⟶ y) (φ : M → ℂ) :
      Subtype.val f * φ y.label = φ x.label * Subtype.val f := by
    by_cases hf : Subtype.val f = 0
    · simp only [hf, zero_mul, mul_zero]
    · obtain ⟨a⟩ := x
      obtain ⟨b⟩ := y
      obtain rfl : a = b := Subtype.property f hf
      exact mul_comm _ _
  have inv_r (c : Circle) : (c : ℂ) * ((c⁻¹ : Circle) : ℂ) = 1 := by
    simp only [Circle.coe_inv, Circle.coe_ne_zero, ne_eq, not_false_eq_true, mul_inv_cancel₀]
  have inv_l (c : Circle) : ((c⁻¹ : Circle) : ℂ) * (c : ℂ) = 1 := by
    simp only [Circle.coe_inv, Circle.coe_ne_zero, ne_eq, not_false_eq_true, inv_mul_cancel₀]
  { tensorObj := fun x y => ⟨x.label * y.label⟩
    whiskerLeft := fun x _ _ f => ⟨Subtype.val f, fun h => congrArg (x.label * ·) (f.2 h)⟩
    whiskerRight := fun f y => ⟨Subtype.val f, fun h => congrArg (· * y.label) (f.2 h)⟩
    tensorHom := fun f g => ⟨Subtype.val f * Subtype.val g, fun h =>
      congrArg₂ (· * ·) (f.2 (left_ne_zero_of_mul h)) (g.2 (right_ne_zero_of_mul h))⟩
    tensorUnit := ⟨1⟩
    associator := fun x y z =>
      ⟨⟨(ω x.label y.label z.label : ℂ), fun _ => mul_assoc _ _ _⟩,
        ⟨(((ω x.label y.label z.label)⁻¹ : Circle) : ℂ), fun _ => (mul_assoc _ _ _).symm⟩,
        Subtype.ext (inv_r (ω x.label y.label z.label)),
        Subtype.ext (inv_l (ω x.label y.label z.label))⟩
    leftUnitor := fun x =>
      ⟨⟨(((ω 1 1 x.label)⁻¹ : Circle) : ℂ), fun _ => one_mul _⟩,
        ⟨(ω 1 1 x.label : ℂ), fun _ => (one_mul _).symm⟩,
        Subtype.ext (inv_l (ω 1 1 x.label)),
        Subtype.ext (inv_r (ω 1 1 x.label))⟩
    rightUnitor := fun x =>
      ⟨⟨(ω x.label 1 1 : ℂ), fun _ => mul_one _⟩,
        ⟨(((ω x.label 1 1)⁻¹ : Circle) : ℂ), fun _ => (mul_one _).symm⟩,
        Subtype.ext (inv_r (ω x.label 1 1)),
        Subtype.ext (inv_l (ω x.label 1 1))⟩
    tensorHom_def := fun _ _ => rfl
    id_tensorHom_id := fun _ _ => Subtype.ext (one_mul 1)
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => Subtype.ext (mul_mul_mul_comm
      (Subtype.val f₁) (Subtype.val f₂) (Subtype.val g₁) (Subtype.val g₂))
    whiskerLeft_id := fun _ _ => rfl
    id_whiskerRight := fun _ _ => rfl
    associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => Subtype.ext <| by
      change Subtype.val f₁ * Subtype.val f₂ * Subtype.val f₃ *
          (ω Y₁.label Y₂.label Y₃.label : ℂ) =
        (ω X₁.label X₂.label X₃.label : ℂ) *
          (Subtype.val f₁ * (Subtype.val f₂ * Subtype.val f₃))
      have k₃ := key f₃ fun c => (ω Y₁.label Y₂.label c : ℂ)
      have k₂ := key f₂ fun c => (ω Y₁.label c X₃.label : ℂ)
      have k₁ := key f₁ fun c => (ω c X₂.label X₃.label : ℂ)
      linear_combination (Subtype.val f₁ * Subtype.val f₂) * k₃ +
        (Subtype.val f₁ * Subtype.val f₃) * k₂ + (Subtype.val f₂ * Subtype.val f₃) * k₁
    leftUnitor_naturality := fun f =>
      Subtype.ext (key f fun c => (((ω 1 1 c)⁻¹ : Circle) : ℂ))
    rightUnitor_naturality := fun f => Subtype.ext (key f fun c => (ω c 1 1 : ℂ))
    pentagon := fun W X Y Z => Subtype.ext <| by
      change (ω W.label X.label Y.label : ℂ) * ((ω W.label (X.label * Y.label) Z.label : ℂ) *
          (ω X.label Y.label Z.label : ℂ)) =
        (ω (W.label * X.label) Y.label Z.label : ℂ) *
          (ω W.label X.label (Y.label * Z.label) : ℂ)
      have h := congrArg (fun c : Circle => (c : ℂ)) (hω.out W.label X.label Y.label Z.label)
      simp only [Circle.coe_mul] at h
      linear_combination -h
    triangle := fun X Y => Subtype.ext <| by
      change (ω X.label 1 Y.label : ℂ) * (((ω 1 1 Y.label)⁻¹ : Circle) : ℂ) =
        (ω X.label 1 1 : ℂ)
      have h := hω.out X.label 1 1 Y.label
      simp only [mul_one, one_mul] at h
      have h' : ω X.label 1 Y.label = ω X.label 1 1 * ω 1 1 Y.label :=
        mul_left_cancel (h.trans (by rw [mul_comm (ω X.label 1 1), mul_assoc]))
      rw [h', Circle.coe_inv, Circle.coe_mul, mul_assoc,
        mul_inv_cancel₀ (Circle.coe_ne_zero _), mul_one] }

/-- Whiskering in `Vec_M^f` on labels is additive.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 2, Eqs. (182)-(185).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
instance : MonoidalPreadditive (TwistedGroupCategory M ω) where
  whiskerLeft_zero := Subtype.ext rfl
  zero_whiskerRight := Subtype.ext rfl
  whiskerLeft_add _ _ := Subtype.ext rfl
  add_whiskerRight _ _ := Subtype.ext rfl

/-- Whiskering in `Vec_M^f` on labels is `ℂ`-linear.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 2, Eqs. (182)-(185).
Catalogue: qt-con-dijkgraaf-witten-twist-of-a-pointed-fusion-category-by-a-3-c. -/
instance : MonoidalLinear ℂ (TwistedGroupCategory M ω) where
  whiskerLeft_smul _ _ _ _ _ := Subtype.ext rfl
  smul_whiskerRight _ _ _ _ _ := Subtype.ext rfl

end Monoidal

end TwistedGroupCategory

end CategoryTheory

namespace ConjEquivariantBundle

open scoped TensorProduct

variable {k : Type u} [Field k] {G : Type*} [Group G] [Fintype G]

/-- `D(G)-mod`: morphisms are `D(G)`-linear maps, i.e. linear maps commuting with the action and
the fibre projections.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
instance : Category (ConjEquivariantBundle.{u} k G) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ => by rw [LinearMap.id_comp, LinearMap.comp_id],
    fun _ => by rw [LinearMap.id_comp, LinearMap.comp_id]⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap,
    fun a => by rw [LinearMap.comp_assoc, f.comm_ρ, ← LinearMap.comp_assoc, g.comm_ρ,
      LinearMap.comp_assoc],
    fun a => by rw [LinearMap.comp_assoc, f.comm_proj, ← LinearMap.comp_assoc, g.comm_proj,
      LinearMap.comp_assoc]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The `D(G)`-linear maps `V → W` as a subspace of the linear maps of total spaces.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
def homSubmodule (V W : ConjEquivariantBundle.{u} k G) :
    Submodule k (V.carrier →ₗ[k] W.carrier) where
  carrier := {f | (∀ g, f ∘ₗ V.ρ g = W.ρ g ∘ₗ f) ∧ ∀ g, f ∘ₗ V.proj g = W.proj g ∘ₗ f}
  add_mem' {f f'} hf hf' :=
    ⟨fun g => by rw [LinearMap.add_comp, LinearMap.comp_add, hf.1 g, hf'.1 g],
      fun g => by rw [LinearMap.add_comp, LinearMap.comp_add, hf.2 g, hf'.2 g]⟩
  zero_mem' := ⟨fun _ => by rw [LinearMap.zero_comp, LinearMap.comp_zero],
    fun _ => by rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩
  smul_mem' c f hf := ⟨fun g => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.1 g],
    fun g => by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.2 g]⟩

/-- Morphisms of `D(G)-mod` are the elements of `homSubmodule`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
def homEquiv (V W : ConjEquivariantBundle.{u} k G) : (V ⟶ W) ≃ homSubmodule V W where
  toFun f := ⟨f.toLinearMap, f.comm_ρ, f.comm_proj⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `D(G)-mod` is preadditive: morphisms add as linear maps.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
instance : Preadditive (ConjEquivariantBundle.{u} k G) where
  homGroup V W := (homEquiv V W).addCommGroup
  add_comp _ _ _ _ _ g :=
    (homEquiv _ _).injective (Subtype.ext (LinearMap.comp_add _ _ g.toLinearMap))
  comp_add _ _ _ f _ _ :=
    (homEquiv _ _).injective (Subtype.ext (LinearMap.add_comp f.toLinearMap _ _))

/-- `D(G)-mod` is `k`-linear.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
instance : Linear k (ConjEquivariantBundle.{u} k G) where
  homModule V W := (homEquiv V W).module k
  smul_comp _ _ _ r f g :=
    (homEquiv _ _).injective (Subtype.ext (LinearMap.comp_smul g.toLinearMap r f.toLinearMap))
  comp_smul _ _ _ f r g :=
    (homEquiv _ _).injective (Subtype.ext (LinearMap.smul_comp r g.toLinearMap f.toLinearMap))

/-- The forgetful functor `D(G)-mod ⥤ Vect_k`, `V ↦ ⊕_g V_g`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
def forget : ConjEquivariantBundle.{u} k G ⥤ ModuleCat.{u} k where
  obj V := ModuleCat.of k V.carrier
  map f := ModuleCat.ofHom f.toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The forgetful functor is faithful.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
instance : (forget (k := k) (G := G)).Faithful where
  map_injective {_ _} f g h := by
    cases f; cases g
    congr 1
    exact congrArg ModuleCat.Hom.hom h

/-- An isomorphism of `D(G)`-modules from a linear equivalence intertwining actions and gradings.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
def isoMk {V W : ConjEquivariantBundle.{u} k G} (e : V.carrier ≃ₗ[k] W.carrier)
    (hρ : ∀ g, e.toLinearMap ∘ₗ V.ρ g = W.ρ g ∘ₗ e.toLinearMap)
    (hp : ∀ g, e.toLinearMap ∘ₗ V.proj g = W.proj g ∘ₗ e.toLinearMap) : V ≅ W where
  hom := ⟨e.toLinearMap, hρ, hp⟩
  inv := ⟨e.symm.toLinearMap,
    fun g => LinearMap.ext fun w => e.injective <| by
      simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.apply_symm_apply] using (LinearMap.congr_fun (hρ g) (e.symm w)).symm,
    fun g => LinearMap.ext fun w => e.injective <| by
      simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.apply_symm_apply] using (LinearMap.congr_fun (hp g) (e.symm w)).symm⟩
  hom_inv_id := by
    change Hom.mk _ _ _ = Hom.mk _ _ _
    congr 1
    exact LinearMap.ext e.symm_apply_apply
  inv_hom_id := by
    change Hom.mk _ _ _ = Hom.mk _ _ _
    congr 1
    exact LinearMap.ext e.apply_symm_apply

variable [DecidableEq G]

/-- The one-dimensional `D(G)`-module of flux `g` (central) and charge `χ`: `k` in degree `g`,
`h` acting by `χ(h)`.
See more: Müger, On the structure of modular categories, §4.2, unnumbered, p. 13.
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
def ofCentral (g : G) (hg : ∀ h, h * g = g * h) (χ : G →* kˣ) :
    ConjEquivariantBundle.{u} k G where
  carrier := k
  ρ := { toFun := fun h => (χ h : k) • LinearMap.id
         map_one' := LinearMap.ext fun c => by
           simp only [map_one, Units.val_one, one_smul, LinearMap.id_coe, id_eq,
             Module.End.one_apply]
         map_mul' := fun a b => LinearMap.ext fun c => by
           simp only [map_mul, Units.val_mul, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
             smul_eq_mul, Module.End.mul_apply, mul_assoc] }
  proj h := if h = g then 1 else 0
  proj_mul_self h := by split_ifs <;> simp only [mul_one, mul_zero]
  proj_mul_proj_of_ne h h' hne := by
    split_ifs <;> simp_all only [ne_eq, not_true_eq_false, not_false_eq_true, mul_zero, mul_one]
  sum_proj := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ρ_mul_proj h h' := by
    have e : h * h' * h⁻¹ = g ↔ h' = g := by
      rw [mul_inv_eq_iff_eq_mul, ← hg h, mul_right_inj]
    simp only [e]
    split_ifs <;> simp only [MonoidHom.coe_mk, OneHom.coe_mk, Algebra.mul_smul_comm,
      mul_one, one_mul, mul_zero, zero_mul, smul_zero]

/-- The monoidal data of `D(G)-mod`: Lusztig's product, unit `k` in degree `1`, and the
associator and unitors of `Vect_k`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (ConjEquivariantBundle.{u} k G) where
  tensorObj V W := V.mul W
  whiskerLeft V {W W'} f := ⟨f.toLinearMap.lTensor V.carrier,
    fun g => TensorProduct.ext' fun x y => by
      have h := LinearMap.congr_fun (f.comm_ρ g) y
      simp only [LinearMap.comp_apply] at h
      simp only [mul, Representation.tprod_apply, LinearMap.lTensor_comp_map,
        TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply, h,
        LinearMap.map_comp_lTensor],
    fun g => TensorProduct.ext' fun x y => by
      have h (a : G) : f.toLinearMap (W.proj a y) = W'.proj a (f.toLinearMap y) :=
        LinearMap.congr_fun (f.comm_proj a) y
      simp only [mul, LinearMap.coe_comp, LinearMap.coe_sum, Function.comp_apply,
        Finset.sum_apply, TensorProduct.map_tmul, map_sum, LinearMap.lTensor_tmul, h]⟩
  whiskerRight {V V'} f W := ⟨f.toLinearMap.rTensor W.carrier,
    fun g => TensorProduct.ext' fun x y => by
      have h := LinearMap.congr_fun (f.comm_ρ g) x
      simp only [LinearMap.comp_apply] at h
      simp only [mul, Representation.tprod_apply, LinearMap.rTensor_comp_map,
        TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply, h,
        LinearMap.map_comp_rTensor],
    fun g => TensorProduct.ext' fun x y => by
      have h (a : G) : f.toLinearMap (V.proj a x) = V'.proj a (f.toLinearMap x) :=
        LinearMap.congr_fun (f.comm_proj a) x
      simp only [mul, LinearMap.coe_comp, LinearMap.coe_sum, Function.comp_apply,
        Finset.sum_apply, TensorProduct.map_tmul, map_sum, LinearMap.rTensor_tmul, h]⟩
  tensorHom {V V' W W'} f f' := ⟨TensorProduct.map f.toLinearMap f'.toLinearMap,
    fun g => TensorProduct.ext' fun x y => by
      have h := LinearMap.congr_fun (f.comm_ρ g) x
      have h' := LinearMap.congr_fun (f'.comm_ρ g) y
      simp only [LinearMap.comp_apply] at h h'
      simp only [mul, Representation.tprod_apply, LinearMap.coe_comp, Function.comp_apply,
        TensorProduct.map_tmul, h, h'],
    fun g => TensorProduct.ext' fun x y => by
      have h (a : G) : f.toLinearMap (V.proj a x) = V'.proj a (f.toLinearMap x) :=
        LinearMap.congr_fun (f.comm_proj a) x
      have h' (a : G) : f'.toLinearMap (W.proj a y) = W'.proj a (f'.toLinearMap y) :=
        LinearMap.congr_fun (f'.comm_proj a) y
      simp only [mul, LinearMap.coe_comp, LinearMap.coe_sum, Function.comp_apply,
        Finset.sum_apply, TensorProduct.map_tmul, map_sum, h, h']⟩
  tensorUnit := ofCentral 1 (fun h => by rw [mul_one, one_mul]) 1
  associator V W U := isoMk (TensorProduct.assoc k V.carrier W.carrier U.carrier)
    (fun g => TensorProduct.ext_threefold fun x y z => by
      simp only [mul, Representation.tprod_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, TensorProduct.map_tmul, TensorProduct.assoc_tmul])
    (fun g => TensorProduct.ext_threefold fun x y z => by
      simp only [mul, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sum_apply,
        TensorProduct.map_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
        TensorProduct.assoc_tmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ =>
        Fintype.sum_equiv (Equiv.mulLeft b⁻¹) _ _ fun a => ?_
      simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left])
  leftUnitor V := isoMk (TensorProduct.lid k V.carrier)
    (fun g => TensorProduct.ext' fun (c : k) v => by
      change TensorProduct.lid k V.carrier (((((1 : G →* kˣ) g : kˣ) : k) • c) ⊗ₜ[k] V.ρ g v) =
        V.ρ g (TensorProduct.lid k V.carrier (c ⊗ₜ[k] v))
      rw [MonoidHom.one_apply, Units.val_one, one_smul, TensorProduct.lid_tmul,
        TensorProduct.lid_tmul, map_smul])
    (fun g => TensorProduct.ext' fun (c : k) v => by
      erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
        Finset.sum_eq_single (1 : G) (fun a _ ha => ?_) (fun h => absurd (Finset.mem_univ _) h)]
      · change TensorProduct.lid k V.carrier ((if (1 : G) = 1 then (1 : Module.End k k) else 0) c
            ⊗ₜ[k] V.proj (1⁻¹ * g) v) = V.proj g (TensorProduct.lid k V.carrier (c ⊗ₜ[k] v))
        rw [if_pos rfl, Module.End.one_apply, inv_one, one_mul, TensorProduct.lid_tmul,
          TensorProduct.lid_tmul, map_smul]
      · change TensorProduct.lid k V.carrier ((if a = 1 then (1 : Module.End k k) else 0) c
            ⊗ₜ[k] V.proj (a⁻¹ * g) v) = 0
        rw [if_neg ha, LinearMap.zero_apply, TensorProduct.zero_tmul, map_zero])
  rightUnitor V := isoMk (TensorProduct.rid k V.carrier)
    (fun g => TensorProduct.ext' fun v (c : k) => by
      change TensorProduct.rid k V.carrier (V.ρ g v ⊗ₜ[k] ((((1 : G →* kˣ) g : kˣ) : k) • c)) =
        V.ρ g (TensorProduct.rid k V.carrier (v ⊗ₜ[k] c))
      rw [MonoidHom.one_apply, Units.val_one, one_smul, TensorProduct.rid_tmul,
        TensorProduct.rid_tmul, map_smul])
    (fun g => TensorProduct.ext' fun v (c : k) => by
      erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
        Finset.sum_eq_single g (fun a _ ha => ?_) (fun h => absurd (Finset.mem_univ _) h)]
      · change TensorProduct.rid k V.carrier (V.proj g v ⊗ₜ[k]
            (if g⁻¹ * g = 1 then (1 : Module.End k k) else 0) c) =
          V.proj g (TensorProduct.rid k V.carrier (v ⊗ₜ[k] c))
        rw [if_pos (inv_mul_cancel g), Module.End.one_apply, TensorProduct.rid_tmul,
          TensorProduct.rid_tmul, map_smul]
      · have h : a⁻¹ * g ≠ 1 := fun h => ha (inv_mul_eq_one.mp h)
        change TensorProduct.rid k V.carrier (V.proj a v ⊗ₜ[k]
            (if a⁻¹ * g = 1 then (1 : Module.End k k) else 0) c) = 0
        rw [if_neg h, LinearMap.zero_apply, TensorProduct.tmul_zero, map_zero])

/-- `forget` preserves the monoidal data strictly.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
def inducingFunctorData : Monoidal.InducingFunctorData (forget (k := k) (G := G)) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv]; rfl
  whiskerRight_eq _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv]; rfl
  tensorHom_eq _ _ := by
    simp only [Iso.refl_hom, Iso.refl_inv]; rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := by ext1; exact TensorProduct.ext (TensorProduct.ext rfl)
  leftUnitor_eq _ := by ext1; exact TensorProduct.ext rfl
  rightUnitor_eq _ := by ext1; exact TensorProduct.ext rfl

/-- `D(G)-mod` is monoidal; the laws are induced along the faithful `forget`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
instance : MonoidalCategory (ConjEquivariantBundle.{u} k G) :=
  Monoidal.induced forget inducingFunctorData

/-- The tensor product of `D(G)-mod` is additive in each variable.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
instance : MonoidalPreadditive (ConjEquivariantBundle.{u} k G) where
  whiskerLeft_zero := (homEquiv _ _).injective (Subtype.ext (LinearMap.lTensor_zero _))
  zero_whiskerRight := (homEquiv _ _).injective (Subtype.ext (LinearMap.rTensor_zero _))
  whiskerLeft_add f g :=
    (homEquiv _ _).injective (Subtype.ext (LinearMap.lTensor_add _ f.toLinearMap g.toLinearMap))
  add_whiskerRight f g :=
    (homEquiv _ _).injective (Subtype.ext (LinearMap.rTensor_add _ f.toLinearMap g.toLinearMap))

/-- The tensor product of `D(G)-mod` is `k`-linear in each variable.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
instance : MonoidalLinear k (ConjEquivariantBundle.{u} k G) where
  whiskerLeft_smul V _ _ r f :=
    (homEquiv _ _).injective (Subtype.ext (LinearMap.lTensor_smul V.carrier r f.toLinearMap))
  smul_whiskerRight r _ _ f V :=
    (homEquiv _ _).injective (Subtype.ext (LinearMap.rTensor_smul V.carrier r f.toLinearMap))

/-- The braiding of `D(G)-mod` on total spaces, `c_{V,W}(v ⊗ w) = g · w ⊗ v` for `v ∈ V_g`: the
action of the universal `R`-matrix `∑_g δ_g ⊗ g`, i.e. `∑_g proj_g ⊗ ρ_g`, followed by the flip.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
def braidingLinearMap (V W : ConjEquivariantBundle.{u} k G) :
    TensorProduct k V.carrier W.carrier →ₗ[k] TensorProduct k W.carrier V.carrier :=
  (TensorProduct.comm k V.carrier W.carrier).toLinearMap ∘ₗ
    ∑ g, TensorProduct.map (V.proj g) (W.ρ g)

/-- `D(G)-mod` is braided, with `c_{V,W}(v ⊗ w) = g · w ⊗ v` for `v ∈ V_g` and inverse
`w ⊗ v ↦ ∑_g proj_g v ⊗ g⁻¹ · w`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
instance : BraidedCategory (ConjEquivariantBundle.{u} k G) :=
  have ext {V W : ConjEquivariantBundle.{u} k G} {f f' : V ⟶ W}
      (h : f.toLinearMap = f'.toLinearMap) : f = f' :=
    (homEquiv V W).injective (Subtype.ext h)
  have comp_apply {U V W : ConjEquivariantBundle.{u} k G} (f : U ⟶ V) (f' : V ⟶ W)
      (x : U.carrier) : (f ≫ f').toLinearMap x = f'.toLinearMap (f.toLinearMap x) := rfl
  have whiskerLeft_tmul (U : ConjEquivariantBundle.{u} k G) {V W : ConjEquivariantBundle.{u} k G}
      (f : V ⟶ W) (x : U.carrier) (y : V.carrier) :
      (U ◁ f).toLinearMap (x ⊗ₜ y) = x ⊗ₜ f.toLinearMap y := rfl
  have whiskerRight_tmul {U V : ConjEquivariantBundle.{u} k G} (f : U ⟶ V)
      (W : ConjEquivariantBundle.{u} k G) (x : U.carrier) (y : W.carrier) :
      (f ▷ W).toLinearMap (x ⊗ₜ y) = f.toLinearMap x ⊗ₜ y := rfl
  have assoc_hom_tmul (U V W : ConjEquivariantBundle.{u} k G) (x : U.carrier) (y : V.carrier)
      (z : W.carrier) : (α_ U V W).hom.toLinearMap ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ (y ⊗ₜ z) := rfl
  have assoc_inv_tmul (U V W : ConjEquivariantBundle.{u} k G) (x : U.carrier) (y : V.carrier)
      (z : W.carrier) : (α_ U V W).inv.toLinearMap (x ⊗ₜ (y ⊗ₜ z)) = (x ⊗ₜ y) ⊗ₜ z :=
    TensorProduct.assoc_symm_tmul x y z
  have isoMk_hom_apply {V W : ConjEquivariantBundle.{u} k G} (e : V.carrier ≃ₗ[k] W.carrier)
      (hρ : ∀ g, e.toLinearMap ∘ₗ V.ρ g = W.ρ g ∘ₗ e.toLinearMap)
      (hp : ∀ g, e.toLinearMap ∘ₗ V.proj g = W.proj g ∘ₗ e.toLinearMap) (x : V.carrier) :
      (isoMk e hρ hp).hom.toLinearMap x = e x := rfl
  have tensor_ρ_tmul (V W : ConjEquivariantBundle.{u} k G) (g : G) (v : V.carrier)
      (w : W.carrier) : (V ⊗ W).ρ g (v ⊗ₜ w) = V.ρ g v ⊗ₜ W.ρ g w := rfl
  have tensor_proj_tmul (V W : ConjEquivariantBundle.{u} k G) (g : G) (v : V.carrier)
      (w : W.carrier) :
      (V ⊗ W).proj g (v ⊗ₜ w) = ∑ a, V.proj a v ⊗ₜ[k] W.proj (a⁻¹ * g) w :=
    (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun _ _ => rfl)
  have c_tmul (V W : ConjEquivariantBundle.{u} k G) (v : V.carrier) (w : W.carrier) :
      braidingLinearMap V W (v ⊗ₜ w) = ∑ g, W.ρ g w ⊗ₜ V.proj g v := by
    simp only [braidingLinearMap, LinearMap.comp_apply, LinearMap.sum_apply,
      TensorProduct.map_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  have proj_self (V : ConjEquivariantBundle.{u} k G) (g : G) (v : V.carrier) :
      V.proj g (V.proj g v) = V.proj g v := LinearMap.congr_fun (V.proj_mul_self g) v
  have proj_ne (V : ConjEquivariantBundle.{u} k G) {g h : G} (hne : h ≠ g) (v : V.carrier) :
      V.proj h (V.proj g v) = 0 := LinearMap.congr_fun (V.proj_mul_proj_of_ne h g hne) v
  have sum_proj (V : ConjEquivariantBundle.{u} k G) (v : V.carrier) : ∑ g, V.proj g v = v := by
    have h := LinearMap.congr_fun V.sum_proj v
    rwa [LinearMap.sum_apply] at h
  have ρ_proj (V : ConjEquivariantBundle.{u} k G) (g h : G) (v : V.carrier) :
      V.ρ g (V.proj h v) = V.proj (g * h * g⁻¹) (V.ρ g v) :=
    LinearMap.congr_fun (V.ρ_mul_proj g h) v
  have ρ_ρ (V : ConjEquivariantBundle.{u} k G) (g h : G) (v : V.carrier) :
      V.ρ g (V.ρ h v) = V.ρ (g * h) v := by
    rw [map_mul, Module.End.mul_apply]
  have tmul_proj_sum {V W : ConjEquivariantBundle.{u} k G} (x : G → W.carrier) (g : G)
      (v : V.carrier) : ∑ h, x h ⊗ₜ[k] V.proj h (V.proj g v) = x g ⊗ₜ[k] V.proj g v := by
    rw [Finset.sum_eq_single g (fun h _ hne => by rw [proj_ne V hne, TensorProduct.tmul_zero])
      (fun hg => absurd (Finset.mem_univ g) hg), proj_self]
  have proj_tmul_sum {V W : ConjEquivariantBundle.{u} k G} (x : G → W.carrier) (g : G)
      (v : V.carrier) : ∑ h, V.proj h (V.proj g v) ⊗ₜ[k] x h = V.proj g v ⊗ₜ[k] x g := by
    rw [Finset.sum_eq_single g (fun h _ hne => by rw [proj_ne V hne, TensorProduct.zero_tmul])
      (fun hg => absurd (Finset.mem_univ g) hg), proj_self]
  { braiding := fun V W => isoMk
      ((LinearEquiv.ofLinearMap (braidingLinearMap V W)
        ((TensorProduct.comm k W.carrier V.carrier).toLinearMap ∘ₗ
          ∑ g, TensorProduct.map (W.ρ g⁻¹) (V.proj g))
        (TensorProduct.ext' fun w v => by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
            LinearMap.sum_apply, TensorProduct.map_tmul, map_sum, c_tmul, ρ_ρ,
            LinearMap.id_apply, tmul_proj_sum, mul_inv_cancel, map_one, Module.End.one_apply]
          rw [← TensorProduct.tmul_sum, sum_proj])
        (TensorProduct.ext' fun v w => by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
            LinearMap.sum_apply, TensorProduct.map_tmul, map_sum, c_tmul, ρ_ρ,
            LinearMap.id_apply, proj_tmul_sum, inv_mul_cancel, map_one, Module.End.one_apply]
          rw [← TensorProduct.sum_tmul, sum_proj])) :
        TensorProduct k V.carrier W.carrier ≃ₗ[k] TensorProduct k W.carrier V.carrier)
      (fun g => TensorProduct.ext' fun v w => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_ofLinearMap,
          tensor_ρ_tmul, c_tmul, map_sum, ρ_proj, ρ_ρ]
        symm
        refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun h => ?_
        simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply]
        rw [show g * h * g⁻¹ * g = g * h by group])
      (fun g => TensorProduct.ext' fun v w => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_ofLinearMap,
          tensor_proj_tmul, c_tmul, map_sum, tmul_proj_sum, ρ_proj]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_eq_single (g * h⁻¹) (fun b _ hb => by
            rw [proj_ne V (fun e => hb (by rw [← e, mul_inv_rev, inv_inv, mul_inv_cancel_left])),
              TensorProduct.tmul_zero])
          (fun hg => absurd (Finset.mem_univ _) hg),
          show h * (h⁻¹ * g) * h⁻¹ = g * h⁻¹ by group, show (g * h⁻¹)⁻¹ * g = h by group,
          proj_self])
    braiding_naturality_right := fun X Y Z f => ext (TensorProduct.ext' fun x y => by
      simp only [comp_apply, whiskerLeft_tmul, whiskerRight_tmul, isoMk_hom_apply,
        LinearEquiv.coe_ofLinearMap, c_tmul, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← LinearMap.comp_apply (f.toLinearMap), f.comm_ρ, LinearMap.comp_apply])
    braiding_naturality_left := fun {X Y} f Z => ext (TensorProduct.ext' fun x z => by
      simp only [comp_apply, whiskerLeft_tmul, whiskerRight_tmul, isoMk_hom_apply,
        LinearEquiv.coe_ofLinearMap, c_tmul, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← LinearMap.comp_apply (f.toLinearMap), f.comm_proj, LinearMap.comp_apply])
    hexagon_forward := fun X Y Z => ext (TensorProduct.ext_threefold fun x y z => by
      simp only [comp_apply, assoc_hom_tmul, whiskerLeft_tmul, whiskerRight_tmul,
        isoMk_hom_apply, LinearEquiv.coe_ofLinearMap, c_tmul, map_sum, tensor_ρ_tmul,
        TensorProduct.sum_tmul, tmul_proj_sum])
    hexagon_reverse := fun X Y Z => ext (TensorProduct.ext_threefold' fun x y z => by
      simp only [comp_apply, assoc_inv_tmul, whiskerLeft_tmul, whiskerRight_tmul,
        isoMk_hom_apply, LinearEquiv.coe_ofLinearMap, c_tmul, map_sum, tensor_proj_tmul,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, ρ_ρ]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      symm
      refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
      rw [Equiv.coe_mulLeft, inv_mul_cancel_left]) }

end ConjEquivariantBundle

/-- `D(G)-mod`, the module category of the Drinfeld double of a finite group `G` over a
field `k`, modelled as follows: finite-dimensional `G`-graded `G`-representations with
`g · V_h = V_{ghg⁻¹}` (the library's `ConjEquivariantBundle k G`). It is `k`-linear, monoidal with
the `D(G)` tensor product `(V ⊗ W)_g = ⊕_{ab=g} V_a ⊗ W_b`, and braided with
`c_{V,W}(v ⊗ w) = g · w ⊗ v` for `v ∈ V_g`; the monoidal and braided instances ask for
`[DecidableEq G]`. Universes: `k : Type u` and the total spaces lie in the same `Type u`; `G` is
in any universe.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.1.3, Example 4.
Catalogue: qt-con-representation-category-of-the-drinfeld-double-d-g-of-a-fini. -/
abbrev DrinfeldDoubleRep (k : Type u) [Field k] (G : Type*) [Group G] [Fintype G] :=
  ConjEquivariantBundle.{u} k G

/-- The group `G × Ĝ`, `Ĝ = Hom(G, kˣ)`, of a commutative group `G` and a field `k`: the labels
`(g, χ)` of the one-dimensional objects `toRep` of `D(G)-mod` (flux `g`, charge `χ`). For `G`
finite and `k` algebraically closed of characteristic not dividing `|G|` (Müger: `k = ℂ`) this
is Müger's `Γ(C) = G × Ĝ`, the isomorphism classes of simple objects of `C = D(G)-mod` with
their tensor product.
Not claimed: that `G` is finite (there is no such binder); over other fields, that every simple
object is a `toRep γ`, or that the group has order `|G|²` (over `𝔽₂` with `G = ℤ/2` it has
order `2`).
See more: Müger, On the structure of modular categories, §4.2, unnumbered, p. 13.
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
abbrev DrinfeldDoubleCharge (k : Type u) [Field k] (G : Type*) [CommGroup G] :=
  G × (G →* kˣ)

/-- The simple object of `D(G)-mod` labelled by `(g, χ) ∈ Γ(C)`: flux `g`, charge `χ`.
See more: Müger, On the structure of modular categories, §4.2, unnumbered, p. 13.
Catalogue: qt-con-quantum-double-category-d-g-mod-for-g-finite-abelian. -/
def DrinfeldDoubleCharge.toRep {k : Type u} [Field k] {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] (γ : DrinfeldDoubleCharge k G) : DrinfeldDoubleRep k G :=
  ConjEquivariantBundle.ofCentral γ.1 (fun h => mul_comm h γ.1) γ.2
