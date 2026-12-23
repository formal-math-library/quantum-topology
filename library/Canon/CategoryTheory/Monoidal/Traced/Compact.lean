import Canon.CategoryTheory.Dagger.Pivotal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Widesubcategory

namespace CategoryTheory

open MonoidalCategory

universe v u

namespace BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]

/-- The double-dual comparison `b_A : A** ≅ A` of a braided (right) autonomous category. `A` and
`A**` are both duals of `A*`: `A**` through `η_{A*}, ε_{A*}`, and `A` through the braided pairing
`η_A ≫ c⁻¹_{A,A*}`, `c_{A*,A} ≫ ε_A`. `b_A` is the canonical isomorphism between them. As a map,
`b_A = (ε_{A*} ⊗ id_A) ∘ (id_{A*} ⊗ c_{A,A**}) ∘ (η_A ⊗ id_{A**})`, and
`b_A⁻¹ = (id_{A**} ⊗ ε_A) ∘ (c⁻¹_{A**,A} ⊗ id_{A*}) ∘ (id_A ⊗ η_{A*})`.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.5, unnumbered
(following Lemma 4.17) (p. 26).
Catalogue: qt-con-the-natural-isomorphism-b-a-a-a-in-a-braided-autonomous-cate. -/
def leftDualLeftDualIso (A : C) : (ᘁ(ᘁA) : C) ≅ A :=
  leftDualIso (inferInstance : ExactPairing (ᘁ(ᘁA) : C) (ᘁA)) (exactPairing_swap (ᘁA) A)

end BraidedCategory

end CategoryTheory

namespace FGModuleCat

open CategoryTheory MonoidalCategory Module

universe u

variable (K : Type u) [Field K]

/-- The objects of `C∼` (Remark 4.32): the finite-dimensional vector spaces of positive
dimension. The zero space is excluded: the source's relation is not transitive through it, and
with it `C∼` cannot be compact closed.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
def finrankPos : ObjectProperty (FGModuleCat.{u} K) := fun X => 0 < finrank K X

/-- The positive-dimensional spaces contain the unit `K` (dimension `1`) and are closed under `⊗`
(dimensions multiply), so their full subcategory is symmetric monoidal.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
instance instIsMonoidalFinrankPos : (finrankPos K).IsMonoidal where
  prop_unit := by
    show 0 < finrank K (𝟙_ (FGModuleCat.{u} K) : FGModuleCat.{u} K)
    rw [show finrank K (𝟙_ (FGModuleCat.{u} K) : FGModuleCat.{u} K) = 1 from
      Module.finrank_self K]
    exact Nat.one_pos
  prop_tensor X Y hX hY := by
    have h : finrank K (X ⊗ Y : FGModuleCat.{u} K) = finrank K X * finrank K Y :=
      Module.finrank_tensorProduct (R := K) (S := K) (M := X) (M' := Y)
    show 0 < finrank K (X ⊗ Y : FGModuleCat.{u} K)
    rw [h]; exact Nat.mul_pos hX hY

/-- The relation `A ∼ B` of Remark 4.32 on positive-dimensional vector spaces, as a property of
the morphisms `A ⟶ B`. It holds when `dim A · dim B = dim(A ⊗ B)` is a perfect square, that is,
when `dim A` and `dim B` have the same squarefree part.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
def dimSquareRel : MorphismProperty (finrankPos.{u} K).FullSubcategory := fun X Y _ =>
  IsSquare (finrank K X.obj * finrank K Y.obj)

/-- `∼` is reflexive and transitive on positive dimensions, and it is compatible with `⊗`. Every
isomorphism joins spaces of equal dimension. So the morphisms between related spaces are closed
under composition, tensor products, associators, unitors and braidings.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
instance instIsStableUnderBraidingDimSquareRel : (dimSquareRel K).IsStableUnderBraiding :=
  have refl (a : ℕ) : IsSquare (a * a) := ⟨a, rfl⟩
  have ofIso {X Y : (finrankPos.{u} K).FullSubcategory} (e : X ≅ Y) :
      dimSquareRel K e.hom ∧ dimSquareRel K e.inv := by
    have h : finrank K X.obj = finrank K Y.obj :=
      (isoToLinearEquiv ((finrankPos.{u} K).ι.mapIso e)).finrank_eq
    exact ⟨by unfold dimSquareRel; rw [h]; exact refl _,
      by unfold dimSquareRel; rw [h]; exact refl _⟩
  have tensor (X Y : (finrankPos.{u} K).FullSubcategory) :
      finrank K (X ⊗ Y).obj = finrank K X.obj * finrank K Y.obj :=
    Module.finrank_tensorProduct (R := K) (S := K) (M := X.obj) (M' := Y.obj)
  have mul {a a' b b' : ℕ} (ha : IsSquare (a * a')) (hb : IsSquare (b * b')) :
      IsSquare (a * b * (a' * b')) := by
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    refine ⟨x * y, ?_⟩
    calc a * b * (a' * b') = (a * a') * (b * b') := by ring
      _ = x * y * (x * y) := by rw [hx, hy]; ring
  { id_mem := fun X => refl _
    comp_mem := fun {X Y Z} f g hf hg => by
      obtain ⟨x, hx⟩ := hf
      obtain ⟨y, hy⟩ := hg
      show IsSquare (finrank K X.obj * finrank K Z.obj)
      have hb : 0 < finrank K Y.obj := Y.property
      have key : finrank K X.obj * finrank K Z.obj * (finrank K Y.obj * finrank K Y.obj) =
          x * y * (x * y) := by
        calc _ = (finrank K X.obj * finrank K Y.obj) * (finrank K Y.obj * finrank K Z.obj) := by
              ring
          _ = _ := by rw [hx, hy]; ring
      obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp
        (⟨finrank K X.obj * finrank K Z.obj, by rw [pow_two, pow_two, ← key]; ring⟩ :
          finrank K Y.obj ^ 2 ∣ (x * y) ^ 2)
      refine ⟨k, Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hb hb) ?_⟩
      rw [key, hk]; ring
    whiskerLeft := fun X Y₁ Y₂ g hg => by
      show IsSquare (finrank K (X ⊗ Y₁).obj * finrank K (X ⊗ Y₂).obj)
      rw [tensor, tensor]; exact mul (refl _) hg
    whiskerRight := fun {X₁ X₂} f hf Y => by
      show IsSquare (finrank K (X₁ ⊗ Y).obj * finrank K (X₂ ⊗ Y).obj)
      rw [tensor, tensor]; exact mul hf (refl _)
    associator_hom_mem := fun X Y Z => (ofIso (α_ X Y Z)).1
    associator_inv_mem := fun X Y Z => (ofIso (α_ X Y Z)).2
    leftUnitor_hom_mem := fun X => (ofIso (λ_ X)).1
    leftUnitor_inv_mem := fun X => (ofIso (λ_ X)).2
    rightUnitor_hom_mem := fun X => (ofIso (ρ_ X)).1
    rightUnitor_inv_mem := fun X => (ofIso (ρ_ X)).2
    braiding_hom_mem := fun X Y => (ofIso (β_ X Y)).1
    braiding_inv_mem := fun X Y => (ofIso (β_ X Y)).2 }

/-- The category `C∼`: positive-dimensional `K`-vector spaces, with `hom_{C∼}(A, B) = hom(A, B)` if
`A ∼ B` and `∅` otherwise. It is a wide subcategory of the full subcategory of `FGModuleCat K` on
`finrankPos K`, and it inherits the symmetric monoidal structure.
See more: Selinger, A survey of graphical languages for monoidal categories, Remark 4.32, unnumbered
construction (p. 31).
Catalogue: qt-con-subcategory-c-of-finite-dimensional-real-vector-spaces-via-a. -/
abbrev DimSquareSubcategory : Type (u + 1) := WideSubcategory (dimSquareRel K)

end FGModuleCat
