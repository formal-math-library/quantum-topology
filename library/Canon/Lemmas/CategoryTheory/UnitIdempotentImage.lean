import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.End

/-!
# Images of idempotent endomorphisms of the unit object

For an idempotent endomorphism `p` of the unit `𝟙` of an abelian monoidal category, the image
`1_p` of `p` is a retract of `𝟙` on which `p` acts as the identity from both sides, and
`X ⊗ 1_q ≅ X` as soon as `q` acts on `X` as the identity from the right.

The second half is a model in which the two sides differ: the endofunctors of the category of
modules over `ℚ × ℚ`, with composition as tensor product. Its unit is the identity functor, the
two coordinate idempotents `(1, 0)` and `(0, 1)` of `ℚ × ℚ` act on it, and a constant functor is
blind to anything done to its argument, that is, on its left.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory

section Image

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] {p q : 𝟙_ C ⟶ 𝟙_ C}

/-- The image of an idempotent `p` is a retract: `ι ≫ π = 𝟙`. -/
theorem image_ι_comp_factorThruImage (hp : p ≫ p = p) :
    image.ι p ≫ factorThruImage p = 𝟙 _ := by
  rw [← cancel_mono (image.ι p), Category.assoc, image.fac, Category.id_comp,
    ← cancel_epi (factorThruImage p), image.fac_assoc, image.fac, hp]

/-- An idempotent `p` fixes the inclusion of its image. -/
theorem image_ι_comp_self (hp : p ≫ p = p) : image.ι p ≫ p = image.ι p := by
  rw [← cancel_epi (factorThruImage p), image.fac_assoc, image.fac, hp]

/-- An idempotent `p` of the unit acts on its image from the right as the identity. -/
theorem image_whiskerLeft_self (hp : p ≫ p = p) : image p ◁ p = 𝟙 _ :=
  (show image p ◁ p = (image.ι p ▷ 𝟙_ C ≫ 𝟙_ C ◁ p) ≫ factorThruImage p ▷ 𝟙_ C by
    rw [← whisker_exchange, Category.assoc, ← comp_whiskerRight,
      image_ι_comp_factorThruImage hp, id_whiskerRight, Category.comp_id]).trans
    (by simp [unitors_equal, unitors_inv_equal, reassoc_of% (image_ι_comp_self hp),
      reassoc_of% (image_ι_comp_factorThruImage hp)])

omit [Abelian C] in
/-- Acting as the identity from the right passes to isomorphic objects. -/
theorem whiskerLeft_eq_id_of_iso {W Z X : C} (f : W ⟶ W) (e : Z ≅ X) (h : Z ◁ f = 𝟙 _) :
    X ◁ f = 𝟙 _ := by
  have := whisker_exchange e.hom f
  rw [h, Category.id_comp] at this
  rw [← cancel_epi (e.hom ▷ W), ← this, Category.comp_id]

/-- `X ⊗ 1_q ≅ X` when the idempotent `q` acts on `X` from the right as the identity. -/
noncomputable def tensorImageIso (hq : q ≫ q = q) (X : C) (h : X ◁ q = 𝟙 _) :
    X ⊗ image q ≅ X where
  hom := X ◁ image.ι q ≫ (ρ_ X).hom
  inv := (ρ_ X).inv ≫ X ◁ factorThruImage q
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp,
      image_ι_comp_factorThruImage hq, whiskerLeft_id]
  inv_hom_id := by
    rw [Category.assoc, ← whiskerLeft_comp_assoc, image.fac, h, Category.id_comp,
      Iso.inv_hom_id]

end Image

end CategoryTheory.MonoidalCategory

namespace ModuleCat

/-- The endofunctors of the category of modules over `ℚ × ℚ`. -/
def EndoRatProd : Type 1 := ModuleCat.{0} (ℚ × ℚ) ⥤ ModuleCat.{0} (ℚ × ℚ)

namespace EndoRatProd

noncomputable instance : Category EndoRatProd :=
  inferInstanceAs (Category (ModuleCat.{0} (ℚ × ℚ) ⥤ ModuleCat.{0} (ℚ × ℚ)))

noncomputable instance : Abelian EndoRatProd :=
  inferInstanceAs (Abelian (ModuleCat.{0} (ℚ × ℚ) ⥤ ModuleCat.{0} (ℚ × ℚ)))

/-- The tensor product of endofunctors is composition, `F ⊗ G = F ⋙ G`; the unit is the identity
functor. -/
noncomputable instance : MonoidalCategory EndoRatProd :=
  endofunctorMonoidalCategory (ModuleCat.{0} (ℚ × ℚ))

/-- Multiplication by `e`, as a natural endomorphism of the identity functor. -/
def scalarNat (e : ℚ × ℚ) : 𝟭 (ModuleCat.{0} (ℚ × ℚ)) ⟶ 𝟭 (ModuleCat.{0} (ℚ × ℚ)) where
  app M := e • 𝟙 M
  naturality M N f := by simp [Linear.smul_comp, Linear.comp_smul]

/-- The component of `scalarNat e` at a module `M` sends `x` to `e • x`. -/
theorem scalarNat_app_apply (e : ℚ × ℚ) (M : ModuleCat.{0} (ℚ × ℚ)) (x : M) :
    ((scalarNat e).app M).hom x = e • x := rfl

/-- Every natural endomorphism of the identity functor is multiplication by a scalar, its value
at `1` in the free module of rank one. -/
theorem eq_scalarNat (η : 𝟭 (ModuleCat.{0} (ℚ × ℚ)) ⟶ 𝟭 (ModuleCat.{0} (ℚ × ℚ))) :
    η = scalarNat ((η.app (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ))).hom (1 : ℚ × ℚ)) := by
  ext M x
  have h := congrArg (fun t => t.hom (1 : ℚ × ℚ))
    (η.naturality (ModuleCat.ofHom (LinearMap.toSpanSingleton (ℚ × ℚ) M x)))
  show (η.app M).hom x = (η.app (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ))).hom (1 : ℚ × ℚ) • (x : M)
  simpa using h

/-- Multiplication by `e`, as an endomorphism of the unit object of `EndoRatProd`. -/
def scalar (e : ℚ × ℚ) : 𝟙_ EndoRatProd ⟶ 𝟙_ EndoRatProd := scalarNat e

/-- The composite of `scalar e` followed by `scalar f` is `scalar (f * e)`. -/
theorem scalar_comp (e f : ℚ × ℚ) : scalar e ≫ scalar f = scalar (f * e) := by
  show scalarNat e ≫ scalarNat f = scalarNat (f * e)
  ext M x
  exact (mul_smul f e (x : M)).symm

/-- Multiplication by `0` is the zero endomorphism of the unit object. -/
theorem scalar_zero : scalar 0 = 0 := by
  show scalarNat 0 = 0
  ext M x
  exact zero_smul _ (x : M)

/-- Multiplication by `1` is the identity of the unit object. -/
theorem scalar_one : scalar 1 = 𝟙 _ := by
  show scalarNat 1 = 𝟙 _
  ext M x
  exact one_smul _ (x : M)

/-- Multiplication by `e + f` is the sum of the multiplications by `e` and by `f`. -/
theorem scalar_add (e f : ℚ × ℚ) : scalar (e + f) = scalar e + scalar f := by
  show scalarNat (e + f) = scalarNat e + scalarNat f
  ext M x
  exact add_smul e f (x : M)

/-- Distinct scalars give distinct endomorphisms of the unit object: `scalar` is injective. -/
theorem scalar_injective : Function.Injective scalar := by
  intro e f h
  have h1 : ((scalarNat e).app (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ))).hom (1 : ℚ × ℚ) =
      ((scalarNat f).app (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ))).hom (1 : ℚ × ℚ) :=
    congrArg (fun t : 𝟭 (ModuleCat.{0} (ℚ × ℚ)) ⟶ 𝟭 (ModuleCat.{0} (ℚ × ℚ)) =>
      (t.app (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ))).hom (1 : ℚ × ℚ)) h
  have h2 : e • (1 : ℚ × ℚ) = f • (1 : ℚ × ℚ) := h1
  simpa using h2

/-- Every endomorphism of the unit object of `EndoRatProd` is multiplication by a scalar: `scalar`
is surjective. -/
theorem scalar_surjective : Function.Surjective scalar := fun η =>
  ⟨_, (eq_scalarNat (show 𝟭 (ModuleCat.{0} (ℚ × ℚ)) ⟶ 𝟭 (ModuleCat.{0} (ℚ × ℚ)) from η)).symm⟩

/-- The submodule `0 × ℚ` of `ℚ × ℚ`, on which `(0, 1)` acts as the identity and `(1, 0)` as
zero. -/
def sndSubmodule : Submodule (ℚ × ℚ) (ℚ × ℚ) where
  carrier := {x | x.1 = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c x hx; simp_all

/-- The constant endofunctor with value the module `0 × ℚ`. -/
def constSnd : EndoRatProd :=
  (Functor.const (ModuleCat.{0} (ℚ × ℚ))).obj (ModuleCat.of (ℚ × ℚ) sndSubmodule)

/-- A constant functor does not see what is done to its argument: every endomorphism of the
unit acts on it from the left as the identity. -/
theorem whiskerRight_constSnd (p : 𝟙_ EndoRatProd ⟶ 𝟙_ EndoRatProd) : p ▷ constSnd = 𝟙 _ :=
  rfl

/-- From the right, a scalar acts on the constant functor as it does on the module `0 × ℚ`. -/
theorem constSnd_whiskerLeft_scalar_iff (e : ℚ × ℚ) :
    constSnd ◁ scalar e = 𝟙 _ ↔ ∀ x : sndSubmodule, e • x = x := by
  show Functor.whiskerLeft ((Functor.const (ModuleCat.{0} (ℚ × ℚ))).obj
    (ModuleCat.of (ℚ × ℚ) sndSubmodule)) (scalarNat e) = 𝟙 _ ↔ _
  constructor
  · intro h x
    exact congrArg (fun t => (t.app (ModuleCat.of (ℚ × ℚ) (ℚ × ℚ))).hom x) h
  · intro h
    ext M x
    exact h x

/-- The scalar `(0, 1)` acts on the constant functor `constSnd` from the right as the identity. -/
theorem constSnd_whiskerLeft_scalar_snd : constSnd ◁ scalar (0, 1) = 𝟙 _ := by
  refine (constSnd_whiskerLeft_scalar_iff _).2 ?_
  rintro ⟨⟨a, b⟩, hx⟩
  change a = 0 at hx
  subst hx
  apply Subtype.ext
  simp

/-- The scalar `(1, 0)` does not act on the constant functor `constSnd` from the right as the
identity. -/
theorem constSnd_whiskerLeft_scalar_fst : constSnd ◁ scalar (1, 0) ≠ 𝟙 _ := by
  intro h
  have h2 := congrArg (fun t : sndSubmodule => t.1.2)
    ((constSnd_whiskerLeft_scalar_iff _).1 h ⟨(0, 1), rfl⟩)
  simp at h2

end EndoRatProd

end ModuleCat
