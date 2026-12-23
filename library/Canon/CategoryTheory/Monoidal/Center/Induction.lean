import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Functor.Category

universe v u w₁ w₂

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {A : Type w₁} {Z : Type w₂} [CommGroup A] [CommGroup Z]

/-- The induced `Z`-category `C ⊗_A Z` of an `A`-category `C` (with `A`-structure
`α : A →* End (𝟭 C)`) along a morphism of abelian groups `φ : A →* Z`: its objects are the
objects of `C`, its morphisms are `(Mor_C(c₁, c₂) × Z)/A`.
See more: beilinson-drinfeld-hitchin, §3.4.4, unnumbered.
Catalogue: rt-con-induced-z-category-c-tensor-z-universal-property. -/
@[ext]
structure ExtendCentralAction (α : A →* End (𝟭 C)) (φ : A →* Z) where
  /-- The underlying object of `C`. -/
  as : C

namespace ExtendCentralAction

variable (α : A →* End (𝟭 C)) (φ : A →* Z)

/-- The relation on `Mor_C(c, d) × Z` whose quotient is the morphism set of `C ⊗_A Z`:
`(f, z) ~ (f ≫ α(a), φ(a)⁻¹ z)`, i.e. `(a · f, z) ~ (f, φ(a) z)` for `a ∈ A`.
See more: beilinson-drinfeld-hitchin, §3.4.4, unnumbered.
Catalogue: rt-con-induced-z-category-c-tensor-z-universal-property. -/
def Rel (c d : C) (p q : (c ⟶ d) × Z) : Prop :=
  ∃ a : A, q = (p.1 ≫ (α a).app d, (φ a)⁻¹ * p.2)

/-- The category structure of `C ⊗_A Z`: morphisms are classes `[(f, z)]`, composed by
`[(f, z)] ≫ [(g, w)] = [(f ≫ g, z w)]`, with identity `[(𝟙, 1)]`.
See more: beilinson-drinfeld-hitchin, §3.4.4, unnumbered.
Catalogue: rt-con-induced-z-category-c-tensor-z-universal-property. -/
instance category : Category.{max v w₂} (ExtendCentralAction α φ) where
  Hom c d := Quot (Rel α φ c.as d.as)
  id c := Quot.mk _ (𝟙 c.as, 1)
  comp := Quot.map₂ (fun p q => (p.1 ≫ q.1, p.2 * q.2))
    (by
      rintro p q₁ q₂ ⟨a, rfl⟩
      exact ⟨a, Prod.ext (by simp only [Functor.id_obj, Category.assoc]) (mul_left_comm _ _ _)⟩)
    (by
      rintro p₁ p₂ q ⟨a, rfl⟩
      refine ⟨a, Prod.ext ?_ (by simp only [mul_assoc])⟩
      have h := (α a).naturality q.1
      simp only [Functor.id_map] at h
      simp only [Functor.id_obj, Category.assoc, h])
  id_comp := by
    rintro _ _ ⟨p⟩
    exact congrArg (Quot.mk _) (Prod.ext (Category.id_comp _) (one_mul _))
  comp_id := by
    rintro _ _ ⟨p⟩
    exact congrArg (Quot.mk _) (Prod.ext (Category.comp_id _) (mul_one _))
  assoc := by
    rintro _ _ _ _ ⟨p⟩ ⟨q⟩ ⟨r⟩
    exact congrArg (Quot.mk _) (Prod.ext (Category.assoc _ _ _) (mul_assoc _ _ _))

/-- The natural `A`-functor `C → C ⊗_A Z`, `c ↦ c`, `f ↦ [(f, 1)]`.
See more: beilinson-drinfeld-hitchin, §3.4.4, unnumbered.
Catalogue: rt-con-induced-z-category-c-tensor-z-universal-property. -/
def incl : C ⥤ ExtendCentralAction α φ where
  obj c := ⟨c⟩
  map f := Quot.mk _ (f, 1)
  map_id _ := rfl
  map_comp _ _ := congrArg (Quot.mk _) (Prod.ext rfl (mul_one 1).symm)

/-- The `Z`-structure of `C ⊗_A Z`: `z ∈ Z` acts on the object `c` by `[(𝟙 c, z)]`, so on
morphisms by `[(f, w)] ↦ [(f, z w)]`.
See more: beilinson-drinfeld-hitchin, §3.4.4, unnumbered.
Catalogue: rt-con-induced-z-category-c-tensor-z-universal-property. -/
def action : Z →* End (𝟭 (ExtendCentralAction α φ)) where
  toFun z :=
    { app := fun c => Quot.mk _ (𝟙 c.as, z)
      naturality := by
        rintro _ _ ⟨p⟩
        exact congrArg (Quot.mk _) (Prod.ext
          (by simp only [Functor.id_obj, Category.comp_id, Category.id_comp]) (mul_comm _ _)) }
  map_one' := NatTrans.ext (funext fun _ => rfl)
  map_mul' z₁ z₂ := NatTrans.ext <| funext fun _ =>
    congrArg (Quot.mk _) (Prod.ext (Category.comp_id _).symm (mul_comm _ _))

end ExtendCentralAction

end CategoryTheory
