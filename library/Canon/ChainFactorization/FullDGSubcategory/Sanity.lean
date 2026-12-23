/-
Tests for full subcategories of differential graded symmetric monoidal categories.
-/
import Canon.ChainFactorization.FullDGSubcategory
import Canon.Models.OddLinePowers

/-!
# Tests for tensor-closed full subcategories

Degrees and differentials of a full subcategory are those of the category and its inclusion is
bijective on morphisms and strictly monoidal. On the powers of the odd line: in the even powers a
morphism from the `0`-th to the `2`nd has degree two and no other, and in the subcategory of all
powers the exchange of two odd lines is still `-1`.
-/

noncomputable section

namespace ChainFactorization.FullDGSubcategoryTests

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

section General

universe w v u

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] (P : ObjectProperty C)

/-- Degrees and the differential are those of the category. -/
theorem degree_and_differential {X Y : P.FullSubcategory} (f : X ⟶ Y) (n : ℤ) :
    (f ∈ homDeg X Y n ↔ f.hom ∈ homDeg X.obj Y.obj n) ∧ (d X Y f).hom = d X.obj Y.obj f.hom :=
  ⟨Iff.rfl, rfl⟩

variable [DGSymmetricMonoidalCategory R C]

/-- The inclusion is bijective on morphisms, and its comparison maps are identities. -/
theorem inclusion_strict (hP : ∀ X Y : C, P X → P Y → P (tensorObj X Y))
    (X Y : P.FullSubcategory) :
    letI := fullDGSymmetricMonoidal P hP
    Function.Bijective (fun f : X ⟶ Y => (fullInclusion P hP).map f) ∧
      (fullInclusion P hP).obj (tensorObj X Y) = tensorObj X.obj Y.obj ∧
      (fullInclusion P hP).μ X Y = 𝟙 (tensorObj X.obj Y.obj) ∧
      ∀ (X' Y' : P.FullSubcategory) (f : X ⟶ X') (g : Y ⟶ Y'),
        (fullInclusion P hP).map (tensorHom f g) = tensorHom f.hom g.hom :=
  ⟨⟨fun _ _ h => InducedCategory.hom_ext h, fun f => ⟨P.homMk f, rfl⟩⟩, rfl, rfl,
    fun _ _ _ _ => rfl⟩

end General

section OddLine

open CategoryTheory.OddLineModel

open scoped CategoryTheory.OddLineModel.OddPow

/-- The even powers of the odd line. -/
def evenPowers : ObjectProperty OddPow := fun X => Even X.n

/-- All powers of the odd line. -/
def allPowers : ObjectProperty OddPow := fun _ => True

/-- The `n`-th power, among all. -/
def line (n : ℕ) : allPowers.FullSubcategory := ⟨⟨n⟩, trivial⟩

/-- Between the `0`-th and the second power of the even subcategory the unit has degree two and
no other. -/
theorem even_degree (k : ℤ) :
    (evenPowers.homMk (OddPow.ofQ 1) :
        (⟨⟨0⟩, Even.zero⟩ : evenPowers.FullSubcategory) ⟶ ⟨⟨2⟩, even_two⟩) ∈
      homDeg (R := ℚ) _ _ k ↔ k = 2 := by
  change (k ≠ OddPow.shift ⟨0⟩ ⟨2⟩ → OddPow.q (OddPow.ofQ 1 : (⟨0⟩ : OddPow) ⟶ ⟨2⟩) = 0) ↔ k = 2
  simp [OddPow.shift, OddPow.q_ofQ]

/-- The even powers are closed under the tensor product, the odd ones are not. -/
theorem even_closed :
    (∀ X Y : OddPow, evenPowers X → evenPowers Y → evenPowers (tensorObj X Y)) ∧
      ¬ ∀ X Y : OddPow, Odd X.n → Odd Y.n → Odd (tensorObj X Y : OddPow).n := by
  refine ⟨fun X Y hX hY => Even.add hX hY, fun h => ?_⟩
  have := h ⟨1⟩ ⟨1⟩ odd_one odd_one
  exact Nat.not_odd_iff_even.2 even_two this

/-- In the subcategory of all powers the exchange of two odd lines is `-1`. -/
theorem braiding_sign :
    letI := fullDGSymmetricMonoidal allPowers (fun _ _ _ _ => trivial)
    OddPow.q (braiding (line 1) (line 1)).hom.hom = -1 := by
  change ((((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ)).negOnePow : ℤ) = (-1 : ℚ)
  simp

end OddLine

end ChainFactorization.FullDGSubcategoryTests

end
