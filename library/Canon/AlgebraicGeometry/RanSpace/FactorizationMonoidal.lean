import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Products.Associator
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Operations

universe v w u v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Prod

section Sect

variable (C₁ : Type u₁) [Category.{v₁} C₁] [MonoidalCategory C₁] (C₂ : Type u₂)
  [Category.{v₂} C₂] [MonoidalCategory C₂]

set_option backward.defeqAttrib.useBackward true in
/-- `X ↦ (X, 1)` is strong monoidal, `(X, 1) ⊗ (Y, 1) ≅ (X ⊗ Y, 1)` through `λ_ 1`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.2.3, unnumbered.
Catalogue: rt-def-factorization-monoidal-category. -/
instance sectLMonoidal : (Prod.sectL C₁ (𝟙_ C₂)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.prod (Iso.refl (X ⊗ Y)) (λ_ (𝟙_ C₂))
      associativity := fun _ _ _ => by
        ext <;>
          simp only [sectL_obj, prodMonoidal_tensorObj, Iso.prod_hom, Iso.refl_hom,
            prodMonoidal_whiskerRight, id_whiskerRight, whiskerRight_id, sectL_map, prod_comp,
            Category.id_comp, Category.comp_id, Category.assoc, prodMonoidal_associator,
            prodMonoidal_whiskerLeft, whiskerLeft_id, id_whiskerLeft, Iso.hom_inv_id]
        monoidal
      left_unitality := fun _ => by
        ext <;>
          simp only [prodMonoidal_tensorUnit, sectL_obj, prodMonoidal_tensorObj,
            prodMonoidal_leftUnitor, Iso.prod_hom, Iso.refl_hom, prod_id,
            prodMonoidal_whiskerRight, id_whiskerRight, whiskerRight_id, Category.id_comp,
            Iso.hom_inv_id, sectL_map, prod_comp, Category.comp_id]
      right_unitality := fun _ => by
        ext <;>
          simp only [sectL_obj, prodMonoidal_tensorUnit, prodMonoidal_tensorObj,
            prodMonoidal_rightUnitor, Iso.prod_hom, Iso.refl_hom, prod_id,
            prodMonoidal_whiskerLeft, whiskerLeft_id, sectL_map, prod_comp, Category.id_comp,
            Category.comp_id]
        monoidal }

set_option backward.defeqAttrib.useBackward true in
/-- `Y ↦ (1, Y)` is strong monoidal, `(1, X) ⊗ (1, Y) ≅ (1, X ⊗ Y)` through `λ_ 1`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.2.3, unnumbered.
Catalogue: rt-def-factorization-monoidal-category. -/
instance sectRMonoidal : (Prod.sectR (𝟙_ C₁) C₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.prod (λ_ (𝟙_ C₁)) (Iso.refl (X ⊗ Y))
      associativity := fun _ _ _ => by
        ext <;>
          simp only [sectR_obj, prodMonoidal_tensorObj, Iso.prod_hom, Iso.refl_hom,
            prodMonoidal_whiskerRight, whiskerRight_id, id_whiskerRight, sectR_map, prod_comp,
            Category.comp_id, Category.id_comp, Category.assoc, prodMonoidal_associator,
            prodMonoidal_whiskerLeft, id_whiskerLeft, Iso.hom_inv_id, whiskerLeft_id]
        monoidal
      left_unitality := fun _ => by
        ext <;>
          simp only [prodMonoidal_tensorUnit, sectR_obj, prodMonoidal_tensorObj,
            prodMonoidal_leftUnitor, Iso.prod_hom, Iso.refl_hom, prod_id,
            prodMonoidal_whiskerRight, whiskerRight_id, Category.id_comp, Iso.hom_inv_id,
            id_whiskerRight, sectR_map, prod_comp, Category.comp_id]
      right_unitality := fun _ => by
        ext <;>
          simp only [sectR_obj, prodMonoidal_tensorUnit, prodMonoidal_tensorObj,
            prodMonoidal_rightUnitor, Iso.prod_hom, Iso.refl_hom, prod_id,
            prodMonoidal_whiskerLeft, whiskerLeft_id, sectR_map, prod_comp, Category.comp_id,
            Category.id_comp]
        monoidal }

open Functor.LaxMonoidal in
/-- The unit of `X ↦ (X, 1)` is the identity.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.2.3, unnumbered.
Catalogue: rt-def-factorization-monoidal-category. -/
@[simp]
lemma sectL_ε : ε (Prod.sectL C₁ (𝟙_ C₂)) = 𝟙 _ := rfl

open Functor.LaxMonoidal in
/-- The tensorator of `X ↦ (X, 1)` is `(𝟙, λ_ 1)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.2.3, unnumbered.
Catalogue: rt-def-factorization-monoidal-category. -/
@[simp]
lemma sectL_μ_fst (X Y : C₁) : (μ (Prod.sectL C₁ (𝟙_ C₂)) X Y).1 = 𝟙 (X ⊗ Y) := rfl

open Functor.LaxMonoidal in
/-- The tensorator of `X ↦ (X, 1)` is `(𝟙, λ_ 1)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.2.3, unnumbered.
Catalogue: rt-def-factorization-monoidal-category. -/
@[simp]
lemma sectL_μ_snd (X Y : C₁) : (μ (Prod.sectL C₁ (𝟙_ C₂)) X Y).2 = (λ_ (𝟙_ C₂)).hom := rfl

open Functor.LaxMonoidal in
/-- The unit of `Y ↦ (1, Y)` is the identity.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.2.3, unnumbered.
Catalogue: rt-def-factorization-monoidal-category. -/
@[simp]
lemma sectR_ε : ε (Prod.sectR (𝟙_ C₁) C₂) = 𝟙 _ := rfl

open Functor.LaxMonoidal in
/-- The tensorator of `Y ↦ (1, Y)` is `(λ_ 1, 𝟙)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.2.3, unnumbered.
Catalogue: rt-def-factorization-monoidal-category. -/
@[simp]
lemma sectR_μ_fst (X Y : C₂) : (μ (Prod.sectR (𝟙_ C₁) C₂) X Y).1 = (λ_ (𝟙_ C₁)).hom := rfl

open Functor.LaxMonoidal in
/-- The tensorator of `Y ↦ (1, Y)` is `(λ_ 1, 𝟙)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §16.2.3, unnumbered.
Catalogue: rt-def-factorization-monoidal-category. -/
@[simp]
lemma sectR_μ_snd (X Y : C₂) : (μ (Prod.sectR (𝟙_ C₁) C₂) X Y).2 = 𝟙 (X ⊗ Y) := rfl

end Sect

end CategoryTheory.Prod

namespace Submodule

variable {R D N : Type*} [CommRing R] [Ring D] [AddCommGroup N] [Module D N]

/-- `n` lies in `M` *generically*, away from the point `x = V(I)`: some power `I^k` carries `n`
into `M` (through `φ : R → D`, the action of functions). The set of such `n` is `j_*j^*M ∩ N`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.6.4, unnumbered.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
def IsGenericallyIn (φ : R →+* D) (I : Ideal R) (M : Submodule D N) (n : N) : Prop :=
  ∃ k : ℕ, ∀ r ∈ I ^ k, φ r • n ∈ M

/-- `M'` is a *modification of `M` at `x = V(I)`*, `M'|_{X-x} = M|_{X-x}` inside `N`: every element
of `M'` lies generically in `M` and every element of `M` lies generically in `M'`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.6.4, unnumbered.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
def IsModificationAt (φ : R →+* D) (I : Ideal R) (M M' : Submodule D N) : Prop :=
  (∀ n ∈ M', IsGenericallyIn φ I M n) ∧ ∀ n ∈ M, IsGenericallyIn φ I M' n

/-- For `M = colim_i M_i = ⨆ i, M_i` (finitely generated `M_i`), a modification `M'` of `M` at
`x = V(I)` is *quasi-finitely generated* if every intersection `M' ∩ j_*j^*M_i` (the elements of
`M'` lying generically in `M_i`) is a finitely generated `D`-module.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §D.6.4, unnumbered.
Catalogue: rt-def-quasi-finitely-generated-modification. -/
def IsQuasiFGModification (φ : R →+* D) (I : Ideal R) {ι : Type*} (M_ : ι → Submodule D N)
    (M' : Submodule D N) : Prop :=
  IsModificationAt φ I (⨆ i, M_ i) M' ∧
    ∀ i, (span D {n | n ∈ M' ∧ IsGenericallyIn φ I (M_ i) n}).FG

end Submodule
