/-
Adjunctions in the bicategory of integers: every equation between their units, counits, mates
and images under the tensor product is an equation between integers.
-/
import Canon.Lemmas.Bicategory.IntegerModel
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjunctions in the bicategory of integers

In the model `IntegerModel.GModel` a 1-cell `f : a ⟶ b` of degree `k` has the 1-cell
`negCell f : b ⟶ a` of degree `-k` as a right adjoint, and the adjunctions `f ⊣ negCell f` are
the pairs of a unit of any value `n` and the counit of value `-n` (`adjOfInt`,
`val_counit`). The values of the units and counits of identity and composite adjunctions, of
conjugate 2-cells and of the images of an adjunction under tensoring with an object are sums of
the values that enter them.
-/

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.IntegerModel

/-- The 2-cell of an equality of 1-cells has value `0`. -/
theorem val_eqToHom {a b : GModel.{u}} {f g : a ⟶ b} (h : f = g) : val (eqToHom h) = 0 := by
  subst h; rfl

/-- The 1-cell `b ⟶ a` of degree `-k`, for a 1-cell `f : a ⟶ b` of degree `k`. -/
def negCell {a b : GModel.{u}} (f : a ⟶ b) : b ⟶ a :=
  GCell₁.mk (GCell₁.eq f).symm (-GCell₁.k f)

/-- The degree of `negCell f` is the opposite of the degree of `f`. -/
theorem deg_negCell {a b : GModel.{u}} (f : a ⟶ b) : deg (negCell f) = -deg f := rfl

/-- 1-cells of the model with the same degree are equal. -/
theorem hom_ext {a b : GModel.{u}} {f g : a ⟶ b} (h : deg f = deg g) : f = g := by
  cases f; cases g; cases h; rfl

/-- The adjunction `f ⊣ negCell f` whose unit has value `n`; its counit has value `-n`. -/
def adjOfInt {a b : GModel.{u}} (f : a ⟶ b) (n : ℤ) : f ⊣ negCell f where
  unit := cell (show deg (𝟙 a) = deg (f ≫ negCell f) from (add_neg_cancel _).symm) n
  counit := cell (show deg (negCell f ≫ f) = deg (𝟙 b) from neg_add_cancel _) (-n)
  left_triangle := hom₂_ext (by
    simp only [leftZigzag, bicategoricalComp]
    show n + (0 + -n) = 0 + 0
    omega)
  right_triangle := hom₂_ext (by
    simp only [rightZigzag, bicategoricalComp]
    show n + (0 + -n) = 0 + 0
    omega)

/-- The unit of `adjOfInt f n` has value `n`. -/
theorem val_adjOfInt_unit {a b : GModel.{u}} (f : a ⟶ b) (n : ℤ) :
    val (adjOfInt f n).unit = n := rfl

/-- The counit of `adjOfInt f n` has value `-n`. -/
theorem val_adjOfInt_counit {a b : GModel.{u}} (f : a ⟶ b) (n : ℤ) :
    val (adjOfInt f n).counit = -n := rfl

/-- In the model the counit of an adjunction has the opposite value of its unit. -/
theorem val_counit {a b : GModel.{u}} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    val adj.counit = -val adj.unit := by
  have h := congrArg val adj.left_triangle
  simp only [leftZigzag, bicategoricalComp] at h
  have h' : val adj.unit + (0 + val adj.counit) = 0 + 0 := h
  omega

/-- The unit of the identity adjunction has value `0`. -/
theorem val_id_unit (a : GModel.{u}) : val (Adjunction.id a).unit = 0 := rfl

/-- The counit of the identity adjunction has value `0`. -/
theorem val_id_counit (a : GModel.{u}) : val (Adjunction.id a).counit = 0 := rfl

/-- The unit of a composite adjunction has the sum of the values of the two units. -/
theorem val_comp_unit {a b c : GModel.{u}} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    val (adj₁.comp adj₂).unit = val adj₁.unit + val adj₂.unit := by
  simp only [Adjunction.comp, Adjunction.compUnit, bicategoricalComp]
  show val adj₁.unit + (0 + (val adj₂.unit + 0)) = _
  omega

/-- The counit of a composite adjunction has the sum of the values of the two counits. -/
theorem val_comp_counit {a b c : GModel.{u}} {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c}
    {g₂ : c ⟶ b} (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    val (adj₁.comp adj₂).counit = val adj₁.counit + val adj₂.counit := by
  simp only [Adjunction.comp, Adjunction.compCounit, bicategoricalComp]
  show 0 + (0 + (val adj₁.counit + (0 + val adj₂.counit))) = _
  omega

/-- The conjugate of a 2-cell `α` under two adjunctions has the value of `α` plus the values of
the unit of the second and of the counit of the first. -/
theorem val_conjugateEquiv {a b : GModel.{u}} {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    val (conjugateEquiv adj₁ adj₂ α) = val adj₂.unit + val α + val adj₁.counit := by
  rw [conjugateEquiv_apply']
  show 0 + (val adj₂.unit + (val α + (0 + (val adj₁.counit + 0)))) = _
  omega

/-- Tensoring with an object on the left keeps the value of the unit of an adjunction. -/
theorem val_mapAdjunction_sectR_unit (A : GModel.{u}) {a b : GModel.{u}} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) :
    val (((Prod.sectR A GModel.{u}).toPseudofunctor.comp
      intSym.{u}.monoidal.tensor).mapAdjunction adj).unit = val adj.unit := by
  show 0 + ((0 + val adj.unit) + (0 + 0)) = _
  omega

/-- Tensoring with an object on the left keeps the value of the counit of an adjunction. -/
theorem val_mapAdjunction_sectR_counit (A : GModel.{u}) {a b : GModel.{u}} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) :
    val (((Prod.sectR A GModel.{u}).toPseudofunctor.comp
      intSym.{u}.monoidal.tensor).mapAdjunction adj).counit = val adj.counit := by
  show (0 + 0) + ((0 + val adj.counit) + 0) = _
  omega

/-- Tensoring with an object on the right keeps the value of the unit of an adjunction. -/
theorem val_mapAdjunction_sectL_unit (A : GModel.{u}) {a b : GModel.{u}} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) :
    val (((Prod.sectL GModel.{u} A).toPseudofunctor.comp
      intSym.{u}.monoidal.tensor).mapAdjunction adj).unit = val adj.unit := by
  show 0 + ((val adj.unit + 0) + (0 + 0)) = _
  omega

/-- Tensoring with an object on the right keeps the value of the counit of an adjunction. -/
theorem val_mapAdjunction_sectL_counit (A : GModel.{u}) {a b : GModel.{u}} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) :
    val (((Prod.sectL GModel.{u} A).toPseudofunctor.comp
      intSym.{u}.monoidal.tensor).mapAdjunction adj).counit = val adj.counit := by
  show (0 + 0) + ((val adj.counit + 0) + 0) = _
  omega

end CategoryTheory.Bicategory.IntegerModel
