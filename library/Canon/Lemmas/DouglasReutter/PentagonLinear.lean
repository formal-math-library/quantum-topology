import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion
import Canon.DouglasReutter.Pentagon

/-!
# Linearity of the pentagonator endomorphisms

In a prefusion 2-category the pentagonator endomorphisms of ten 1-morphisms are linear in each
of their five 2-morphisms, and so are their 2-spherical traces, read as scalars.

## Main results

* `DouglasReutter.pentagonPos_isLinearMap₄`, ..., `DouglasReutter.pentagonNeg_isLinearMap₄`:
  linearity of the pentagonator endomorphisms in each 2-morphism.
* `DouglasReutter.isLinearMap_endUnitEquiv_backTrace`: the trace of a linear family of
  2-endomorphisms is linear.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)

section Pentagon

variable {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

include h in
/-- The pentagonator endomorphism of a positive 4-simplex is linear in the 2-morphism `a₄`. -/
theorem pentagonPos_isLinearMap₄
    {φ : (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂ ⟶
      (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄}
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) :
    IsLinearMap k fun a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃ =>
      pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ φ
        a₄ a₂ a₀ b₃ b₁ := by
  have := h.locallyLinear
  constructor
  · intro a a'
    simp only [pentagonPos, h.tensorRight_map_add, LocallyLinear.add_whiskerRight (k := k),
      Preadditive.add_comp]
  · intro r a
    simp only [pentagonPos, h.tensorRight_map_smul, LocallyLinear.smul_whiskerRight,
      Linear.smul_comp]

include h in
/-- The pentagonator endomorphism of a positive 4-simplex is linear in the 2-morphism `a₂`. -/
theorem pentagonPos_isLinearMap₂
    {φ : (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂ ⟶
      (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄}
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) :
    IsLinearMap k fun a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄ =>
      pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ φ
        a₄ a₂ a₀ b₃ b₁ := by
  have := h.locallyLinear
  constructor
  · intro a a'
    simp only [pentagonPos, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
      Preadditive.comp_add]
  · intro r a
    simp only [pentagonPos, LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

include h in
/-- The pentagonator endomorphism of a positive 4-simplex is linear in the 2-morphism `a₀`. -/
theorem pentagonPos_isLinearMap₀
    {φ : (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂ ⟶
      (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄}
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) :
    IsLinearMap k fun a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄ =>
      pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ φ
        a₄ a₂ a₀ b₃ b₁ := by
  have := h.locallyLinear
  constructor
  · intro a a'
    simp only [pentagonPos, h.tensorLeft_map_add, LocallyLinear.add_whiskerRight (k := k),
      LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp, Preadditive.comp_add]
  · intro r a
    simp only [pentagonPos, h.tensorLeft_map_smul, LocallyLinear.smul_whiskerRight,
      LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

include h in
/-- The pentagonator endomorphism of a positive 4-simplex is linear in the 2-morphism `b₃`. -/
theorem pentagonPos_isLinearMap₃
    {φ : (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂ ⟶
      (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄}
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) :
    IsLinearMap k fun b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄ =>
      pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ φ
        a₄ a₂ a₀ b₃ b₁ := by
  have := h.locallyLinear
  constructor
  · intro a a'
    simp only [pentagonPos, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
      Preadditive.comp_add]
  · intro r a
    simp only [pentagonPos, LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

include h in
/-- The pentagonator endomorphism of a positive 4-simplex is linear in the 2-morphism `b₁`. -/
theorem pentagonPos_isLinearMap₁
    {φ : (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂ ⟶
      (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄}
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄) :
    IsLinearMap k fun b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄ =>
      pentagonPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ φ
        a₄ a₂ a₀ b₃ b₁ := by
  have := h.locallyLinear
  constructor
  · intro a a'
    simp only [pentagonPos, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
      Preadditive.comp_add]
  · intro r a
    simp only [pentagonPos, LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

include h in
/-- The pentagonator endomorphism of a negative 4-simplex is linear in the 2-morphism `a₁`. -/
theorem pentagonNeg_isLinearMap₁
    {φ : (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄ ⟶
      (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂}
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    IsLinearMap k fun a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄ =>
      pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ φ
        a₁ a₃ b₀ b₂ b₄ := by
  have := h.locallyLinear
  constructor
  · intro a a'
    simp only [pentagonNeg, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
      Preadditive.comp_add]
  · intro r a
    simp only [pentagonNeg, LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

include h in
/-- The pentagonator endomorphism of a negative 4-simplex is linear in the 2-morphism `a₃`. -/
theorem pentagonNeg_isLinearMap₃
    {φ : (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄ ⟶
      (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂}
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    IsLinearMap k fun a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄ =>
      pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ φ
        a₁ a₃ b₀ b₂ b₄ := by
  have := h.locallyLinear
  constructor
  · intro a a'
    simp only [pentagonNeg, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
      Preadditive.comp_add]
  · intro r a
    simp only [pentagonNeg, LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

include h in
/-- The pentagonator endomorphism of a negative 4-simplex is linear in the 2-morphism `b₀`. -/
theorem pentagonNeg_isLinearMap₀
    {φ : (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄ ⟶
      (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂}
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    IsLinearMap k fun b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄ =>
      pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ φ
        a₁ a₃ b₀ b₂ b₄ := by
  have := h.locallyLinear
  constructor
  · intro a a'
    simp only [pentagonNeg, h.tensorLeft_map_add, LocallyLinear.add_whiskerRight (k := k),
      LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp, Preadditive.comp_add]
  · intro r a
    simp only [pentagonNeg, h.tensorLeft_map_smul, LocallyLinear.smul_whiskerRight,
      LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

include h in
/-- The pentagonator endomorphism of a negative 4-simplex is linear in the 2-morphism `b₂`. -/
theorem pentagonNeg_isLinearMap₂
    {φ : (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄ ⟶
      (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂}
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    IsLinearMap k fun b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄ =>
      pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ φ
        a₁ a₃ b₀ b₂ b₄ := by
  have := h.locallyLinear
  constructor
  · intro a a'
    simp only [pentagonNeg, LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp,
      Preadditive.comp_add]
  · intro r a
    simp only [pentagonNeg, LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

include h in
/-- The pentagonator endomorphism of a negative 4-simplex is linear in the 2-morphism `b₄`. -/
theorem pentagonNeg_isLinearMap₄
    {φ : (M.tensorRight (M.tensorObj O₂₃ O₃₄)).obj t₀₁₂ ≫ (M.tensorLeft O₀₂).obj t₂₃₄ ⟶
      (M.tensorLeft (M.tensorObj O₀₁ O₁₂)).obj t₂₃₄ ≫ (M.tensorRight O₂₄).obj t₀₁₂}
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄) :
    IsLinearMap k fun b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃ =>
      pentagonNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ φ
        a₁ a₃ b₀ b₂ b₄ := by
  have := h.locallyLinear
  constructor
  · intro a a'
    simp only [pentagonNeg, h.tensorRight_map_add, LocallyLinear.add_whiskerRight (k := k),
      Preadditive.comp_add]
  · intro r a
    simp only [pentagonNeg, h.tensorRight_map_smul, LocallyLinear.smul_whiskerRight,
      Linear.comp_smul]

end Pentagon

variable [IsAlgClosed k] {P : M.PlanarPivotal} (S : Pivotal P)

include h in
/-- The 2-spherical trace, read as a scalar, of a linear family of 2-endomorphisms is linear. -/
theorem isLinearMap_endUnitEquiv_backTrace {A X : B} {f : A ⟶ X} {W : Type*} [AddCommGroup W]
    [Module k W] {F : W → (f ⟶ f)} (hF : IsLinearMap k F) :
    IsLinearMap k fun w => h.endUnitEquiv (S.backTrace (F w)) where
  map_add w w' := by rw [hF.map_add, h.backTrace_add, map_add]
  map_smul r w := by rw [hF.map_smul, h.backTrace_smul, map_smul]

end DouglasReutter
