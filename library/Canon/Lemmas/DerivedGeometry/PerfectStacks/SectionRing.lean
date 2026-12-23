import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The ring of sections of a commutative algebra

For a commutative monoid object `P` of a braided monoidal preadditive category the maps
`𝟙 ⟶ P` form a commutative ring, naturally in maps of monoids. For the algebra `⊕ₙ Lⁿ` of a line
bundle on an open of a derived scheme it is the ring in which powers of sections are lifted
(`LiftPowers`), and composition with `mulBy z` is multiplication by `z`, so a section killed by
iterating it (`SectionLocalisation`) is killed by a power of `z`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

universe v u

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C]

/-- The maps from the unit to `P`, a commutative ring when `P` is a commutative monoid. -/
def Sections (P : C) : Type v := 𝟙_ C ⟶ P

instance (P : C) : AddCommGroup (Sections P) := inferInstanceAs (AddCommGroup (𝟙_ C ⟶ P))

variable {P Q : C} [MonObj P] [IsCommMonObj P] [MonObj Q] [IsCommMonObj Q]

/-- The product of two sections. -/
def Sections.mul (x y : Sections P) : Sections P :=
  (λ_ (𝟙_ C)).inv ≫ ((show 𝟙_ C ⟶ P from x) ⊗ₘ (show 𝟙_ C ⟶ P from y)) ≫ μ

omit [MonoidalPreadditive C] [Preadditive C] in
/-- The product is commutative. -/
lemma Sections.mul_comm' (x y : 𝟙_ C ⟶ P) :
    (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ = (λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ x) ≫ μ := by
  have h : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  calc (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ
      = (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ (β_ P P).hom ≫ μ := by rw [IsCommMonObj.mul_comm]
    _ = (λ_ (𝟙_ C)).inv ≫ (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (y ⊗ₘ x) ≫ μ := by
      rw [BraidedCategory.braiding_naturality_assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ x) ≫ μ := by rw [h, Category.id_comp]

omit [MonoidalPreadditive C] [Preadditive C] [BraidedCategory C] [IsCommMonObj P] in
/-- The product is associative. -/
lemma Sections.mul_assoc' (x y z : 𝟙_ C ⟶ P) :
    (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ) ⊗ₘ z) ≫ μ =
      (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ z) ≫ μ)) ≫ μ := by
  have hl : ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ) ⊗ₘ z =
      (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ ((x ⊗ₘ y) ⊗ₘ z) ≫ μ ▷ P := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have hr : x ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (y ⊗ₘ z) ≫ μ) =
      𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ (y ⊗ₘ z)) ≫ P ◁ μ := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have hc : (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
      𝟙_ C ◁ (λ_ (𝟙_ C)).inv := by monoidal
  rw [hl, hr]
  simp only [Category.assoc]
  rw [MonObj.mul_assoc, associator_naturality_assoc, reassoc_of% hc]

omit [BraidedCategory C] [IsCommMonObj P] in
/-- The product is additive in the second factor. -/
lemma Sections.mul_add' (x y z : 𝟙_ C ⟶ P) :
    (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ (y + z)) ≫ μ =
      (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ + (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ z) ≫ μ := by
  rw [MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add]

omit [MonoidalPreadditive C] [Preadditive C] [BraidedCategory C] [IsCommMonObj P]
  [IsCommMonObj Q] in
/-- A map of monoids respects the product. -/
lemma Sections.map_mul' (f : P ⟶ Q) [IsMonHom f] (x y : 𝟙_ C ⟶ P) :
    ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ μ) ≫ f = (λ_ (𝟙_ C)).inv ≫ ((x ≫ f) ⊗ₘ (y ≫ f)) ≫ μ := by
  rw [← tensorHom_comp_tensorHom]
  simp [IsMonHom.mul_hom]

instance : Mul (Sections P) := ⟨Sections.mul⟩
instance : One (Sections P) := ⟨(η : 𝟙_ C ⟶ P)⟩

/-- The ring structure on sections. -/
instance : CommRing (Sections P) :=
  { (inferInstance : AddCommGroup (Sections P)),
    CommRing.ofMinimalAxioms (R := Sections P) (add_assoc) (zero_add) (neg_add_cancel)
      (fun x y z => Sections.mul_assoc' x y z)
      (fun x y => Sections.mul_comm' x y)
      (fun x => (Mathlib.Tactic.MonTauto.leftUnitor_inv_one_tensor_mul x : _))
      (fun x y z => Sections.mul_add' x y z) with }

/-- A map of monoids induces a ring map on sections. -/
def Sections.map (f : P ⟶ Q) [IsMonHom f] : Sections P →+* Sections Q where
  toFun x := (show 𝟙_ C ⟶ P from x) ≫ f
  map_one' := IsMonHom.one_hom f
  map_mul' x y := Sections.map_mul' f x y
  map_zero' := Limits.zero_comp
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _

/-- Multiplication of `P` by a section. -/
def mulBy (z : 𝟙_ C ⟶ P) : P ⟶ P := (λ_ P).inv ≫ z ▷ P ≫ μ

omit [MonoidalPreadditive C] [Preadditive C] [BraidedCategory C] [IsCommMonObj P] in
/-- Composing with `mulBy z` multiplies by `z`. -/
lemma comp_mulBy (z x : 𝟙_ C ⟶ P) :
    x ≫ mulBy z = (λ_ (𝟙_ C)).inv ≫ (z ⊗ₘ x) ≫ μ := by
  rw [mulBy, tensorHom_def', leftUnitor_inv_naturality_assoc, Category.assoc]

/-- A section killed by iterating `mulBy z` is killed by a power of `z`. -/
theorem exists_pow_mul_eq_zero (z x : Sections P)
    (h : ∃ r : ℕ, (fun y : 𝟙_ C ⟶ P => y ≫ mulBy (show 𝟙_ C ⟶ P from z))^[r] x = (0 : 𝟙_ C ⟶ P)) :
    ∃ r : ℕ, z ^ r * x = 0 := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  suffices ∀ r : ℕ, z ^ r * x =
      (fun y : 𝟙_ C ⟶ P => y ≫ mulBy (show 𝟙_ C ⟶ P from z))^[r] x from (this r).trans hr
  intro r
  induction r with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ r ih =>
    refine Eq.trans ?_ (Function.iterate_succ_apply' _ r _).symm
    rw [pow_succ', mul_assoc, ih]
    exact (comp_mulBy _ _).symm

omit [MonoidalPreadditive C] [Preadditive C] [BraidedCategory C] [IsCommMonObj P] in
/-- Multiplication of `P` by the unit. -/
lemma mulBy_one : mulBy (η : 𝟙_ C ⟶ P) = 𝟙 P := by
  rw [mulBy, MonObj.one_mul, Iso.inv_hom_id]

omit [MonoidalPreadditive C] [Preadditive C] [BraidedCategory C] [IsCommMonObj P] in
/-- Multiplying by a multiple of a section multiplies twice. -/
lemma mulBy_comp_mulBy (a b : 𝟙_ C ⟶ P) : mulBy (b ≫ mulBy a) = mulBy b ≫ mulBy a := by
  simp only [mulBy, comp_whiskerRight, Category.assoc]
  rw [MonObj.mul_assoc, leftUnitor_inv_naturality_assoc (μ : P ⊗ P ⟶ P), whisker_exchange_assoc]
  simp

omit [MonoidalPreadditive C] [Preadditive C] [BraidedCategory C] [IsCommMonObj P] in
/-- Multiplying by a product is multiplying by the factors in turn. -/
lemma mulBy_mul (a b : Sections P) :
    mulBy (show 𝟙_ C ⟶ P from a * b) =
      mulBy (show 𝟙_ C ⟶ P from b) ≫ mulBy (show 𝟙_ C ⟶ P from a) :=
  (congrArg mulBy (comp_mulBy (show 𝟙_ C ⟶ P from a) (show 𝟙_ C ⟶ P from b)).symm).trans
    (mulBy_comp_mulBy _ _)

omit [MonoidalPreadditive C] [Preadditive C] [BraidedCategory C] [IsCommMonObj P]
  [IsCommMonObj Q] in
/-- A map of monoids commutes with the multiplication by a section. -/
lemma mulBy_comp (f : P ⟶ Q) [IsMonHom f] (z : 𝟙_ C ⟶ P) :
    mulBy z ≫ f = f ≫ mulBy (z ≫ f) := by
  simp only [mulBy, Category.assoc, IsMonHom.mul_hom, comp_whiskerRight]
  rw [tensorHom_def, Category.assoc, leftUnitor_inv_naturality_assoc f, whisker_exchange_assoc,
    whisker_exchange_assoc]

omit [MonoidalPreadditive C] [Preadditive C] [IsCommMonObj P] [IsCommMonObj Q] in
/-- On a product of monoids a section of the second factor multiplies that factor alone. -/
lemma mulBy_tensor (g : 𝟙_ C ⟶ Q) :
    mulBy (g ≫ (λ_ Q).inv ≫ η[P] ▷ Q) = P ◁ mulBy g := by
  have h : g ≫ (λ_ Q).inv ≫ η[P] ▷ Q = (λ_ (𝟙_ C)).inv ≫ (η[P] ⊗ₘ g) := by
    rw [tensorHom_def', leftUnitor_inv_naturality_assoc]
  have hμ : (λ_ (P ⊗ Q)).inv ≫ (λ_ (𝟙_ C)).inv ▷ (P ⊗ Q) ≫ tensorμ (𝟙_ C) (𝟙_ C) P Q =
      (λ_ P).inv ⊗ₘ (λ_ Q).inv := by
    rw [← cancel_mono ((λ_ P).hom ⊗ₘ (λ_ Q).hom), Category.assoc, Category.assoc,
      ← tensor_left_unitality, Iso.inv_hom_id, tensorHom_comp_tensorHom, Iso.inv_hom_id,
      Iso.inv_hom_id, id_tensorHom_id]
  rw [h]
  simp only [mulBy, comp_whiskerRight, Category.assoc, MonObj.tensorObj.mul_def]
  rw [tensorμ_natural_left_assoc, reassoc_of% hμ, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, MonObj.one_mul, Iso.inv_hom_id, id_tensorHom]

end DerivedGeometry.PerfectStacks
