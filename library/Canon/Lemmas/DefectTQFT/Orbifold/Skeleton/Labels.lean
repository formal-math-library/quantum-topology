/-
The lines of a foam as multimodules, and labels of its points with points of the discs.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Weights
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Acting

/-!
# Lines of a foam as multimodules

The three actions on a line of a foam are those of a multimodule: any two of them commute, the two
from the right up to a crossing.  So the points of the discs act on the line by linear maps, and a
label of a point of the foam stays one when linear maps of the lines are composed with it.

## Main definitions

* `DefectTQFT.ActedLine.IsMultimodule`: the laws of the three actions.
* `DefectTQFT.ActedLine.IsLinear`: morphisms of lines that are linear for the three actions.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.isMultimodule_actedLine`: the labels of lines are multimodules.
* `DefectTQFT.ActedLine.IsMultimodule.isLinear_act`: central endomorphisms act by linear maps.
* `DefectTQFT.IsPointLabel.comp`: linear maps of the lines keep the labels of points.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B M : C}

/-- The morphism `φ` from the line `L` to the line `L'` is linear for the three actions. -/
structure ActedLine.IsLinear (L L' : ActedLine A) (φ : L.X ⟶ L'.X) : Prop where
  left : A ◁ φ ≫ L'.left = L.left ≫ φ
  right (front : Bool) : φ ▷ A ≫ L'.right front = L.right front ≫ φ

variable [BraidedCategory C]

/-- The three actions on the line `L` are unital and associative, and each two of them commute. -/
structure ActedLine.IsMultimodule [MonObj A] (L : ActedLine A) : Prop where
  one_left : η[A] ▷ L.X ≫ L.left = (λ_ L.X).hom
  mul_left : μ[A] ▷ L.X ≫ L.left = (α_ A A L.X).hom ≫ A ◁ L.left ≫ L.left
  right_one (front : Bool) : L.X ◁ η[A] ≫ L.right front = (ρ_ L.X).hom
  right_mul (front : Bool) : L.X ◁ μ[A] ≫ L.right front =
    (α_ L.X A A).inv ≫ L.right front ▷ A ≫ L.right front
  left_right (front : Bool) : L.left ▷ A ≫ L.right front =
    (α_ A L.X A).hom ≫ A ◁ L.right front ≫ L.left
  right_right (front : Bool) : L.right (!front) ▷ A ≫ L.right front =
    actFirstRight front (L.right front) A ≫ L.right (!front)

/-- The action of an element from the right is a map of right modules for an action that commutes
with it. -/
theorem actRightBy_actRight [MonObj A] {r : M ⊗ A ⟶ M} {r' : M ⊗ B ⟶ M} {ov : Bool}
    (comm : r ▷ B ≫ r' = actFirstRight ov r' A ≫ r) (f : A ⟶ A) :
    actRightBy r f ▷ B ≫ r' = r' ≫ actRightBy r f := by
  have hn (e : 𝟙_ C ⟶ A) : e ▷ B ≫ (crossLeftwards ov B A).hom =
      (λ_ B).hom ≫ (ρ_ B).inv ≫ B ◁ e := by
    cases ov <;>
      simp [crossLeftwards, braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
  simp only [actRightBy, actFirstRight] at comm ⊢
  calc
    _ = 𝟙 _ ⊗≫ M ◁ ((η[A] ≫ f) ▷ B) ⊗≫ (r ▷ B ≫ r') := by monoidal
    _ = 𝟙 _ ⊗≫ M ◁ ((η[A] ≫ f) ▷ B ≫ (crossLeftwards ov B A).hom) ⊗≫ r' ▷ A ≫ r := by
      rw [comm]; monoidal
    _ = 𝟙 _ ⊗≫ ((M ⊗ B) ◁ (η[A] ≫ f) ≫ r' ▷ A) ≫ r := by rw [hn]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

namespace ActedLine.IsMultimodule

variable [MonObj A] {L : ActedLine A} (hL : L.IsMultimodule) {γ γ' : A ⟶ A}
include hL

/-- **Central endomorphisms act on a line by linear maps**, for each of the three discs. -/
theorem isLinear_act (hγ : IsCentralEnd γ) (i : Fin 3) : L.IsLinear L (L.act i γ) := by
  have hr (b : Bool) : L.IsLinear L (actRightBy (L.right b) γ) := by
    refine ⟨actRightBy_actLeft (hL.left_right b) γ, fun c => ?_⟩
    obtain rfl | rfl : c = b ∨ b = !c := by cases b <;> cases c <;> simp
    · exact whiskerRight_actRightBy (hL.right_mul c) hγ.mul_left hγ.mul_right
    · exact actRightBy_actRight (hL.right_right c) γ
  have hl : L.IsLinear L (actLeftBy L.left γ) :=
    ⟨whiskerLeft_actLeftBy hL.mul_left hγ.mul_left hγ.mul_right,
      fun b => actLeftBy_actRight (hL.left_right b) γ⟩
  fin_cases i
  exacts [hr true, hl, hr false]

/-- The identity acts as the identity. -/
theorem act_id (i : Fin 3) : L.act i (𝟙 A) = 𝟙 L.X := by
  fin_cases i
  exacts [actRightBy_id (hL.right_one true), actLeftBy_id hL.one_left,
    actRightBy_id (hL.right_one false)]

/-- Points act naturally in linear maps. -/
theorem act_comm (hγ : IsCentralEnd γ) (i j : Fin 3) :
    L.act i γ ≫ L.act j γ' = L.act j γ' ≫ L.act i γ := by
  have h := hL.isLinear_act hγ i
  fin_cases j
  exacts [(actRightBy_naturality (h.right true) γ').symm, (actLeftBy_naturality h.left γ').symm,
    (actRightBy_naturality (h.right false) γ').symm]

end ActedLine.IsMultimodule

section Factors

variable [MonObj A] (B : BimoduleStructure A (A ⊗ A) M)

/-- The unit acts through each factor of `A ⊗ A` as the identity. -/
theorem actFactor_one : M ◁ η[A] ≫ actFactorFst B.actRight = (ρ_ M).hom ∧
    M ◁ η[A] ≫ actFactorSnd B.actRight = (ρ_ M).hom := by
  have h := B.actRight_one
  rw [MonObj.tensorObj.one_def] at h
  constructor <;> refine Eq.trans ?_ h <;>
    simp only [actFactorFst, actFactorSnd, ← MonoidalCategory.whiskerLeft_comp_assoc] <;>
    congr 2 <;> simp only [MonoidalCategory.tensorHom_def]
  · rw [rightUnitor_inv_naturality_assoc]; monoidal
  · rw [leftUnitor_inv_naturality_assoc, whisker_exchange]

/-- The left action commutes with the actions of both factors of `A ⊗ A`. -/
theorem actLeft_actFactor :
    B.actLeft ▷ A ≫ actFactorFst B.actRight =
        (α_ A M A).hom ≫ A ◁ actFactorFst B.actRight ≫ B.actLeft ∧
      B.actLeft ▷ A ≫ actFactorSnd B.actRight =
        (α_ A M A).hom ≫ A ◁ actFactorSnd B.actRight ≫ B.actLeft := by
  constructor <;> simp only [actFactorFst, actFactorSnd] <;>
    rw [← whisker_exchange_assoc, B.actLeft_actRight] <;> monoidal

/-- The action of the second factor of `A ⊗ A` after that of the first one is the action of the
first factor after that of the second one, across a braiding. -/
theorem actFactorSnd_actFactorFst : actFactorSnd B.actRight ▷ A ≫ actFactorFst B.actRight =
    (α_ M A A).hom ≫ M ◁ (β_ A A).hom ≫ (α_ M A A).inv ≫
      actFactorFst B.actRight ▷ A ≫ actFactorSnd B.actRight := by
  have h (a b : A ⟶ A ⊗ A) : (M ◁ a ≫ B.actRight) ▷ A ≫ M ◁ b ≫ B.actRight =
      (α_ M A A).hom ≫ M ◁ ((a ⊗ₘ b) ≫ μ[A ⊗ A]) ≫ B.actRight := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [B.actRight_mul, comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc,
      MonoidalCategory.tensorHom_def]
    monoidal
  simp only [actFactorFst, actFactorSnd]
  rw [h, h, factorFst_factorSnd_mul, factorSnd_factorFst_mul]
  simp

end Factors

/-- **The label of a line is a multimodule.** -/
theorem SpecialOrbifoldDatum.isMultimodule_actedLine [RightRigidCategory C] {k : Type w} [Field k]
    [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ) (M : D.LineLabel) :
    (D.actedLine M).IsMultimodule where
  one_left := M.2.one_actLeft
  mul_left := M.2.mul_actLeft
  right_one
    | true => (actFactor_one M.2).2
    | false => (actFactor_one M.2).1
  right_mul
    | true => (mul_actFactor M.2.actRight_mul).2
    | false => (mul_actFactor M.2.actRight_mul).1
  left_right
    | true => (actLeft_actFactor M.2).2
    | false => (actLeft_actFactor M.2).1
  right_right
    | true => by
      change actFactorFst M.2.actRight ▷ D.A ≫ actFactorSnd M.2.actRight =
        actFirstRight true (actFactorSnd M.2.actRight) D.A ≫ actFactorFst M.2.actRight
      simp [actFirstRight, crossLeftwards, actFactorSnd_actFactorFst]
    | false => by
      change actFactorSnd M.2.actRight ▷ D.A ≫ actFactorFst M.2.actRight =
        actFirstRight false (actFactorFst M.2.actRight) D.A ≫ actFactorSnd M.2.actRight
      simp [actFirstRight, crossLeftwards, actFactorSnd_actFactorFst]

section Natural

variable {M' N N' Z : C} {a : M ⟶ M'} {b : N ⟶ N'}

omit [BraidedCategory C] in
/-- The action on the first of two factors from the left is natural. -/
@[reassoc]
theorem actFirstLeft_tensorHom {l : A ⊗ M ⟶ M} {l' : A ⊗ M' ⟶ M'} (ha : A ◁ a ≫ l' = l ≫ a) :
    actFirstLeft l N ≫ (a ⊗ₘ b) = A ◁ (a ⊗ₘ b) ≫ actFirstLeft l' N' := by
  simp only [actFirstLeft, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (l ≫ a) ▷ N ≫ M' ◁ b := by monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ a) ▷ N ⊗≫ (l' ▷ N ≫ M' ◁ b) := by rw [← ha]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [BraidedCategory C] in
/-- The action on the second of two factors from the right is natural. -/
@[reassoc]
theorem actSecondRight_tensorHom {r : N ⊗ A ⟶ N} {r' : N' ⊗ A ⟶ N'} (hb : b ▷ A ≫ r' = r ≫ b) :
    actSecondRight r M ≫ (a ⊗ₘ b) = (a ⊗ₘ b) ▷ A ≫ actSecondRight r' M' := by
  simp only [actSecondRight, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (M ◁ r ≫ a ▷ N) ≫ M' ◁ b := by monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (N ⊗ A) ⊗≫ M' ◁ (r ≫ b) := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [← hb]; monoidal

/-- The action on the first of two factors from the right is natural. -/
@[reassoc]
theorem actFirstRight_tensorHom (ov : Bool) {r : M ⊗ A ⟶ M} {r' : M' ⊗ A ⟶ M'}
    (ha : a ▷ A ≫ r' = r ≫ a) :
    actFirstRight ov r N ≫ (a ⊗ₘ b) = (a ⊗ₘ b) ▷ A ≫ actFirstRight ov r' N' := by
  have hn : b ▷ A ≫ (crossLeftwards ov A N').hom = (crossLeftwards ov A N).hom ≫ A ◁ b := by
    cases ov <;> simp [crossLeftwards]
  simp only [actFirstRight, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (crossLeftwards ov A N).hom ⊗≫ (r ≫ a) ▷ N ≫ M' ◁ b := by monoidal
    _ = 𝟙 _ ⊗≫ (M ◁ (crossLeftwards ov A N).hom ≫ a ▷ (A ⊗ N)) ⊗≫ (r' ▷ N ≫ M' ◁ b) := by
      rw [← ha]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (N ⊗ A) ⊗≫ M' ◁ (crossLeftwards ov A N).hom ⊗≫ (r' ▷ N ≫ M' ◁ b) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (N ⊗ A) ⊗≫ M' ◁ ((crossLeftwards ov A N).hom ≫ A ◁ b) ⊗≫ r' ▷ N' := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← hn]; monoidal

omit [BraidedCategory C] in
/-- Linear maps before a balanced morphism. -/
theorem IsBalancedPairing.tensorHom_comp {r : M ⊗ A ⟶ M} {r' : M' ⊗ A ⟶ M'} {l : A ⊗ N ⟶ N}
    {l' : A ⊗ N' ⟶ N'} {h : M' ⊗ N' ⟶ Z} (hh : IsBalancedPairing r' l' h)
    (ha : a ▷ A ≫ r' = r ≫ a) (hb : A ◁ b ≫ l' = l ≫ b) :
    IsBalancedPairing r l ((a ⊗ₘ b) ≫ h) := by
  unfold IsBalancedPairing at hh ⊢
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  calc
    _ = (r ≫ a) ▷ N ≫ M' ◁ b ≫ h := by monoidal
    _ = (a ▷ A) ▷ N ≫ (r' ▷ N ≫ M' ◁ b) ≫ h := by rw [← ha]; monoidal
    _ = (a ▷ A) ▷ N ≫ (M' ⊗ A) ◁ b ≫ (r' ▷ N' ≫ h) := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a ▷ (A ⊗ N) ⊗≫ M' ◁ (A ◁ b ≫ l') ≫ h := by rw [hh]; monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ (A ⊗ N) ≫ M' ◁ l) ⊗≫ M' ◁ b ≫ h := by rw [hb]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

omit [BraidedCategory C] in
/-- Linear maps after a morphism for which the coactions on two lines agree. -/
theorem comp_tensorHom_coRight [FrobeniusObj A] {r : M ⊗ A ⟶ M} {r' : M' ⊗ A ⟶ M'}
    {l : A ⊗ N ⟶ N} {l' : A ⊗ N' ⟶ N'} {h : Z ⟶ M ⊗ N}
    (hh : h ≫ coRight r ▷ N ≫ (α_ _ _ _).hom = h ≫ M ◁ coLeft l)
    (ha : a ▷ A ≫ r' = r ≫ a) (hb : A ◁ b ≫ l' = l ≫ b) :
    (h ≫ (a ⊗ₘ b)) ≫ coRight r' ▷ N' ≫ (α_ _ _ _).hom = (h ≫ (a ⊗ₘ b)) ≫ M' ◁ coLeft l' := by
  have h₁ := coRight_natural ha
  have h₂ := coLeft_natural hb
  calc
    _ = h ≫ (a ≫ coRight r') ▷ N ⊗≫ M' ◁ A ◁ b := by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, whisker_exchange_assoc]
      monoidal
    _ = (h ≫ coRight r ▷ N ≫ (α_ _ _ _).hom) ≫ a ▷ (A ⊗ N) ≫ M' ◁ A ◁ b := by
      rw [h₁]; monoidal
    _ = h ≫ (M ◁ coLeft l ≫ a ▷ (A ⊗ N)) ≫ M' ◁ A ◁ b := by rw [hh]; monoidal
    _ = h ≫ a ▷ N ≫ M' ◁ (coLeft l ≫ A ◁ b) := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [← h₂, MonoidalCategory.tensorHom_def]; monoidal

end Natural

section Labels

variable [FrobeniusObj A] {L L' : Fin 4 → ActedLine A}

/-- Linear maps of the lines keep the labels of the point at a positive tetrahedron. -/
theorem IsPositiveLabel.comp {f : (L 2).X ⊗ (L 0).X ⟶ (L 1).X ⊗ (L 3).X}
    (hf : IsPositiveLabel L f) {φ : ∀ i, (L' i).X ⟶ (L i).X} {φ' : ∀ i, (L i).X ⟶ (L' i).X}
    (hφ : ∀ i, (L' i).IsLinear (L i) (φ i)) (hφ' : ∀ i, (L i).IsLinear (L' i) (φ' i)) :
    IsPositiveLabel L' ((φ 2 ⊗ₘ φ 0) ≫ f ≫ (φ' 1 ⊗ₘ φ' 3)) where
  at01 := by
    rw [actFirstRight_tensorHom_assoc false ((hφ 2).right false), reassoc_of% hf.at01,
      actSecondRight_tensorHom ((hφ' 3).right false)]
    simp
  at02 := by
    simpa only [Category.assoc] using congr((φ 2 ⊗ₘ φ 0) ≫ $(comp_tensorHom_coRight hf.at02
      ((hφ' 1).right false) (hφ' 3).left))
  at03 := by
    rw [actFirstLeft_tensorHom_assoc (hφ 2).left, reassoc_of% hf.at03,
      actFirstLeft_tensorHom (hφ' 1).left]
    simp
  at12 := by
    rw [actSecondRight_tensorHom_assoc ((hφ 0).right false), reassoc_of% hf.at12,
      actSecondRight_tensorHom ((hφ' 3).right true)]
    simp
  at13 := by
    have h := hf.at13.tensorHom_comp ((hφ 2).right true) (hφ 0).left
    unfold IsBalancedPairing at h ⊢
    simpa only [Category.assoc] using congr($h ≫ (φ' 1 ⊗ₘ φ' 3))
  at23 := by
    rw [actSecondRight_tensorHom_assoc ((hφ 0).right true), reassoc_of% hf.at23,
      actFirstRight_tensorHom true ((hφ' 1).right true)]
    simp

/-- Linear maps of the lines keep the labels of the point at a negative tetrahedron. -/
theorem IsNegativeLabel.comp {f : (L 1).X ⊗ (L 3).X ⟶ (L 2).X ⊗ (L 0).X}
    (hf : IsNegativeLabel L f) {φ : ∀ i, (L' i).X ⟶ (L i).X} {φ' : ∀ i, (L i).X ⟶ (L' i).X}
    (hφ : ∀ i, (L' i).IsLinear (L i) (φ i)) (hφ' : ∀ i, (L i).IsLinear (L' i) (φ' i)) :
    IsNegativeLabel L' ((φ 1 ⊗ₘ φ 3) ≫ f ≫ (φ' 2 ⊗ₘ φ' 0)) where
  at01 := by
    rw [actSecondRight_tensorHom_assoc ((hφ 3).right false), reassoc_of% hf.at01,
      actFirstRight_tensorHom false ((hφ' 2).right false)]
    simp
  at02 := by
    have h := hf.at02.tensorHom_comp ((hφ 1).right false) (hφ 3).left
    unfold IsBalancedPairing at h ⊢
    simpa only [Category.assoc] using congr($h ≫ (φ' 2 ⊗ₘ φ' 0))
  at03 := by
    rw [actFirstLeft_tensorHom_assoc (hφ 1).left, reassoc_of% hf.at03,
      actFirstLeft_tensorHom (hφ' 2).left]
    simp
  at12 := by
    rw [actSecondRight_tensorHom_assoc ((hφ 3).right true), reassoc_of% hf.at12,
      actSecondRight_tensorHom ((hφ' 0).right false)]
    simp
  at13 := by
    simpa only [Category.assoc] using congr((φ 1 ⊗ₘ φ 3) ≫ $(comp_tensorHom_coRight hf.at13
      ((hφ' 2).right true) (hφ' 0).left))
  at23 := by
    rw [actFirstRight_tensorHom_assoc true ((hφ 1).right true), reassoc_of% hf.at23,
      actSecondRight_tensorHom ((hφ' 0).right true)]
    simp

/-- **Linear maps of the lines keep the labels of points.** -/
theorem IsPointLabel.comp {positive : Bool}
    {f : lineProduct (fun i => (L i).X) (!positive) ⟶ lineProduct (fun i => (L i).X) positive}
    (hf : IsPointLabel L f) {φ : ∀ i, (L' i).X ⟶ (L i).X} {φ' : ∀ i, (L i).X ⟶ (L' i).X}
    (hφ : ∀ i, (L' i).IsLinear (L i) (φ i)) (hφ' : ∀ i, (L i).IsLinear (L' i) (φ' i)) :
    IsPointLabel L' (lineMap φ (!positive) ≫ f ≫ lineMap φ' positive) := by
  cases positive
  exacts [IsNegativeLabel.comp hf hφ hφ', IsPositiveLabel.comp hf hφ hφ']

end Labels

end DefectTQFT

end
