/-
Tests for the tensorator of a tensor product pseudofunctor.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Tensorator
import Canon.Lemmas.Bicategory.CatCartesian
import Canon.Lemmas.Bicategory.DoubleDeloopMonoidal

/-!
# Tests for the tensorator

* The tensorator is the composition constraint of the tensor product, read backwards: it is the
  only 2-morphism that cancels `mapComp` (`tensorator_hom_mapComp_hom`,
  `eq_tensorator_hom_iff`), it is natural in both pairs of 1-morphisms
  (`tensorator_naturality_left`, `tensorator_naturality_right`), and it satisfies the
  associativity and unit laws of a pseudofunctor (`tensorator_associativity`,
  `tensorator_id_left`, `tensorator_id_right`).
* It is the declaration `CategoryTheory.Bicategory.tensorator` of the library of monoidal
  bicategories (`tensorator_eq_bicategory_tensorator`), and for a monoidal bicategory it is a
  2-morphism `(f ⊗ g) ∘ (f' ⊗ g') ⇒ (f ∘ f') ⊗ (g ∘ g')` between tensor products of 1-morphisms
  (`tensorator_monoidalBicategory`).
* Examples: for the cartesian product of categories the tensorator is an identity
  (`tensorator_cartesian`); in the monoidal bicategory `B²A` whose tensor product has the
  composition constraint `c` it is `-c` (`val_tensorator_hom`, `val_tensorator_monoidal`), so
  over the integers it is `-1`: neither an identity 2-morphism nor the composition constraint
  itself, which is `1` (`val_tensorator_hom_int`, `tensorator_hom_ne_id`,
  `tensorator_hom_ne_mapComp_hom`).
-/

namespace CategoryTheory.Pseudofunctor.TensoratorSanity

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

/-- A pair of 2-morphisms, as a 2-morphism of the product of two bicategories. -/
abbrev cellPair {B₁ : Type*} [Bicategory B₁] {B₂ : Type*} [Bicategory B₂]
    {a a' : B₁} {b b' : B₂} {f₁ f₂ : a ⟶ a'} {g₁ g₂ : b ⟶ b'} (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    (f₁ ×ₘ g₁ : (a, b) ⟶ (a', b')) ⟶ (f₂ ×ₘ g₂) := (η, θ)

section General

variable {M : Type u} [Bicategory.{w, v} M] (T : M × M ⥤ᵖ M) {a b c d a' b' c' d' : M}

/-- The tensorator followed by the composition constraint of `T` is the identity. -/
theorem tensorator_hom_mapComp_hom (f : b ⟶ c) (g : b' ⟶ c') (f' : a ⟶ b) (g' : a' ⟶ b') :
    (T.tensorator f g f' g').hom ≫ (T.mapComp (f' ×ₘ g') (f ×ₘ g)).hom = 𝟙 _ :=
  Iso.inv_hom_id _

/-- The composition constraint of `T` followed by the tensorator is the identity. -/
theorem mapComp_hom_tensorator_hom (f : b ⟶ c) (g : b' ⟶ c') (f' : a ⟶ b) (g' : a' ⟶ b') :
    (T.mapComp (f' ×ₘ g') (f ×ₘ g)).hom ≫ (T.tensorator f g f' g').hom = 𝟙 _ :=
  Iso.hom_inv_id _

/-- The tensorator is the only 2-morphism `(f ⊗ g) ∘ (f' ⊗ g') ⇒ (f ∘ f') ⊗ (g ∘ g')` which
cancels the composition constraint of `T`. -/
theorem eq_tensorator_hom_iff (f : b ⟶ c) (g : b' ⟶ c') (f' : a ⟶ b) (g' : a' ⟶ b')
    (e : T.map (f' ×ₘ g') ≫ T.map (f ×ₘ g) ⟶ T.map ((f' ≫ f) ×ₘ (g' ≫ g))) :
    e = (T.tensorator f g f' g').hom ↔ e ≫ (T.mapComp (f' ×ₘ g') (f ×ₘ g)).hom = 𝟙 _ := by
  constructor
  · rintro rfl
    exact tensorator_hom_mapComp_hom T f g f' g'
  · intro h
    rw [← cancel_mono (T.mapComp (f' ×ₘ g') (f ×ₘ g)).hom, h, tensorator_hom_mapComp_hom]

/-- The tensorator is natural in the pair `(f', g')` of 1-morphisms that is applied first. -/
theorem tensorator_naturality_left (f : b ⟶ c) (g : b' ⟶ c') {f₁ f₂ : a ⟶ b} {g₁ g₂ : a' ⟶ b'}
    (η : f₁ ⟶ f₂) (θ : g₁ ⟶ g₂) :
    T.map₂ (cellPair η θ) ▷ T.map (f ×ₘ g) ≫ (T.tensorator f g f₂ g₂).hom =
      (T.tensorator f g f₁ g₁).hom ≫ T.map₂ (cellPair (η ▷ f) (θ ▷ g)) := by
  have h : T.map₂ (cellPair (η ▷ f) (θ ▷ g)) = _ :=
    T.map₂_whisker_right (cellPair η θ) (f ×ₘ g)
  rw [h]
  simp [tensorator]

/-- The tensorator is natural in the pair `(f, g)` of 1-morphisms that is applied second. -/
theorem tensorator_naturality_right {f₁ f₂ : b ⟶ c} {g₁ g₂ : b' ⟶ c'} (η : f₁ ⟶ f₂)
    (θ : g₁ ⟶ g₂) (f' : a ⟶ b) (g' : a' ⟶ b') :
    T.map (f' ×ₘ g') ◁ T.map₂ (cellPair η θ) ≫ (T.tensorator f₂ g₂ f' g').hom =
      (T.tensorator f₁ g₁ f' g').hom ≫ T.map₂ (cellPair (f' ◁ η) (g' ◁ θ)) := by
  have h : T.map₂ (cellPair (f' ◁ η) (g' ◁ θ)) = _ :=
    T.map₂_whisker_left (f' ×ₘ g') (cellPair η θ)
  rw [h]
  simp [tensorator]

/-- Associativity: the two ways of composing three tensor products of 1-morphisms with
tensorators agree, up to the associators of `M` and the value of `T` at the associators of
`M × M`. -/
theorem tensorator_associativity (f₁ : a ⟶ b) (f₂ : b ⟶ c) (f₃ : c ⟶ d) (g₁ : a' ⟶ b')
    (g₂ : b' ⟶ c') (g₃ : c' ⟶ d') :
    (T.tensorator f₂ g₂ f₁ g₁).hom ▷ T.map (f₃ ×ₘ g₃) ≫
        (T.tensorator f₃ g₃ (f₁ ≫ f₂) (g₁ ≫ g₂)).hom ≫
        T.map₂ (cellPair (α_ f₁ f₂ f₃).hom (α_ g₁ g₂ g₃).hom) =
      (α_ _ _ _).hom ≫ T.map (f₁ ×ₘ g₁) ◁ (T.tensorator f₃ g₃ f₂ g₂).hom ≫
        (T.tensorator (f₂ ≫ f₃) (g₂ ≫ g₃) f₁ g₁).hom := by
  have h : T.map₂ (cellPair (α_ f₁ f₂ f₃).hom (α_ g₁ g₂ g₃).hom) = _ :=
    T.map₂_associator (f₁ ×ₘ g₁) (f₂ ×ₘ g₂) (f₃ ×ₘ g₃)
  rw [h]
  simp [tensorator]

/-- Left unit law: the tensorator at an identity pair and `(f, g)`, followed by the value of `T`
at the two left unitors, is the unit constraint of `T` followed by the left unitor of
`f ⊗ g`. -/
theorem tensorator_id_left (f : a ⟶ b) (g : a' ⟶ b') :
    (T.tensorator f g (𝟙 a) (𝟙 a')).hom ≫ T.map₂ (cellPair (λ_ f).hom (λ_ g).hom) =
      (T.mapId (a, a')).hom ▷ T.map (f ×ₘ g) ≫ (λ_ (T.map (f ×ₘ g))).hom := by
  have h : T.map₂ (cellPair (λ_ f).hom (λ_ g).hom) = _ := T.map₂_left_unitor (f ×ₘ g)
  rw [h]
  simp [tensorator]

/-- Right unit law: the tensorator at `(f, g)` and an identity pair, followed by the value of
`T` at the two right unitors, is the unit constraint of `T` followed by the right unitor of
`f ⊗ g`. -/
theorem tensorator_id_right (f : a ⟶ b) (g : a' ⟶ b') :
    (T.tensorator (𝟙 b) (𝟙 b') f g).hom ≫ T.map₂ (cellPair (ρ_ f).hom (ρ_ g).hom) =
      T.map (f ×ₘ g) ◁ (T.mapId (b, b')).hom ≫ (ρ_ (T.map (f ×ₘ g))).hom := by
  have h : T.map₂ (cellPair (ρ_ f).hom (ρ_ g).hom) = _ := T.map₂_right_unitor (f ×ₘ g)
  rw [h]
  simp [tensorator]

/-- The tensorator is the tensorator `CategoryTheory.Bicategory.tensorator` of the library of
monoidal bicategories, which lists the 1-morphisms in the order of composition. -/
theorem tensorator_eq_bicategory_tensorator (f : b ⟶ c) (g : b' ⟶ c') (f' : a ⟶ b)
    (g' : a' ⟶ b') : T.tensorator f g f' g' = Bicategory.tensorator T f' f g' g :=
  rfl

/-- In a monoidal bicategory the tensorator of the tensor product is an invertible 2-morphism
`(f ⊗ g) ∘ (f' ⊗ g') ⇒ (f ∘ f') ⊗ (g ∘ g')` between tensor products of 1-morphisms, whose
inverse is the composition constraint of the tensor product. -/
theorem tensorator_monoidalBicategory (B : MonoidalBicategory M) (f : b ⟶ c) (g : b' ⟶ c')
    (f' : a ⟶ b) (g' : a' ⟶ b') :
    ∃ e : B.tensorHom f' g' ≫ B.tensorHom f g ≅ B.tensorHom (f' ≫ f) (g' ≫ g),
      e = B.tensor.tensorator f g f' g' ∧
        e.inv = (B.tensor.mapComp (f' ×ₘ g') (f ×ₘ g)).hom :=
  ⟨_, rfl, rfl⟩

end General

section Cartesian

/-- For the cartesian product of categories, which preserves the composition of functors on the
nose, the tensorator is an identity. -/
theorem tensorator_cartesian {p q r : Cat.{u, u} × Cat.{u, u}} (F' : p.1 ⟶ q.1) (F : q.1 ⟶ r.1)
    (G' : p.2 ⟶ q.2) (G : q.2 ⟶ r.2) :
    Cat.Cartesian.tensor.tensorator F G F' G' = Iso.refl _ :=
  rfl

end Cartesian

section DoubleDeloop

open DoubleDeloop

variable {A : Type u} [AddCommGroup A] (c : A) (φ : A →+ A) {x y z x' y' z' : DoubleDeloop A}

/-- In the double delooping `B²A`, for the tensor product with composition constraint `c`, the
tensorator is `-c`. -/
theorem val_tensorator_hom (f : y ⟶ z) (g : y' ⟶ z') (f' : x ⟶ y) (g' : x' ⟶ y') :
    val A ((tensor c φ).tensorator f g f' g').hom = -c :=
  rfl

/-- The tensorator of the monoidal bicategory `B²A` with composition constraint `c` is `-c`,
whatever its associator, pentagonator, unitors and 2-unitors are. -/
theorem val_tensorator_monoidal (e eₗ eᵣ m p : A) (f : y ⟶ z) (g : y' ⟶ z') (f' : x ⟶ y)
    (g' : x' ⟶ y') :
    val A ((monoidalBicategory c e eₗ eᵣ m p).tensor.tensorator f g f' g').hom = -c :=
  rfl

/-- Over the integers, for the composition constraint `1`, the tensorator is `-1`. -/
theorem val_tensorator_hom_int :
    val ℤ ((tensor (1 : ℤ) (weight ℤ true)).tensorator (𝟙 (pt ℤ)) (𝟙 (pt ℤ)) (𝟙 (pt ℤ))
      (𝟙 (pt ℤ))).hom = -1 :=
  rfl

/-- The tensorator need not be an identity 2-morphism, even where its source and target are the
same 1-morphism. -/
theorem tensorator_hom_ne_id :
    ((tensor (1 : ℤ) (weight ℤ true)).tensorator (𝟙 (pt ℤ)) (𝟙 (pt ℤ)) (𝟙 (pt ℤ))
      (𝟙 (pt ℤ))).hom ≠ 𝟙 (𝟙 (pt ℤ)) := by
  intro h
  have h' := congrArg (val ℤ) h
  rw [val_tensorator_hom_int] at h'
  exact absurd h' (by decide)

/-- The tensorator is not the composition constraint itself, which runs the other way. -/
theorem tensorator_hom_ne_mapComp_hom :
    ((tensor (1 : ℤ) (weight ℤ true)).tensorator (𝟙 (pt ℤ)) (𝟙 (pt ℤ)) (𝟙 (pt ℤ))
      (𝟙 (pt ℤ))).hom ≠
      ((tensor (1 : ℤ) (weight ℤ true)).mapComp (𝟙 (pt ℤ, pt ℤ)) (𝟙 (pt ℤ, pt ℤ))).hom := by
  intro h
  have h' := congrArg (val ℤ) h
  rw [val_tensorator_hom_int] at h'
  exact absurd h' (by decide)

end DoubleDeloop

end CategoryTheory.Pseudofunctor.TensoratorSanity
