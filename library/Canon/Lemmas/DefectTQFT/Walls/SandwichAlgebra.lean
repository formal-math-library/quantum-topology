/-
Algebras sandwiched between an object and its dual.
-/
import Canon.Lemmas.Bimod.TensorPi
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Algebras sandwiched between an object and its dual

For an algebra `Y` and an exact pairing of `V` and `V'`, the object `V ⊗ (Y ⊗ V')` is an algebra
`X`.  If the evaluation `V' ⊗ V ⟶ 𝟙` has a section, the bimodules `V ⊗ Y` and `Y ⊗ V'` are inverse
to one another over `X` and `Y`.

* `DefectTQFT.Walls.nonempty_tensorBimod_iso`: recognition of a tensor product over an algebra
  by a split coequaliser.
* `DefectTQFT.Walls.Sandwich.mon`: the algebra `X`.
* `DefectTQFT.Walls.Sandwich.nonempty_iso_regular`, `nonempty_iso_regular_right`: the two
  isomorphisms.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Split

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A balanced bilinear morphism with a section, whose idempotent is absorbed by the quotient
morphism, exhibits a tensor product over the middle algebra. -/
theorem nonempty_tensorBimod_iso {R S T : Mon C} (M : Bimod R S) (N : Bimod S T) (W : Bimod R T)
    (f : M.X ⊗ N.X ⟶ W.X) (hb : M.actRight ▷ N.X ≫ f = (α_ _ _ _).hom ≫ M.X ◁ N.actLeft ≫ f)
    (hl : R.X ◁ f ≫ W.actLeft = (α_ _ _ _).inv ≫ M.actLeft ▷ N.X ≫ f)
    (hr : f ▷ T.X ≫ W.actRight = (α_ _ _ _).hom ≫ M.X ◁ N.actRight ≫ f)
    (g : W.X ⟶ M.X ⊗ N.X) (hgf : g ≫ f = 𝟙 W.X)
    (hfg : f ≫ g ≫ Bimod.tensorπ M N = Bimod.tensorπ M N) :
    Nonempty (M.tensorBimod N ≅ W) := by
  let e : (M.tensorBimod N).X ≅ W.X :=
    { hom := Bimod.tensorDesc M N f hb
      inv := g ≫ Bimod.tensorπ M N
      hom_inv_id := by rw [← cancel_epi (Bimod.tensorπ M N)]; simp [hfg]
      inv_hom_id := by simp [hgf] }
  refine ⟨Bimod.isoOfIso e ?_ ?_⟩
  · rw [← cancel_epi (R.X ◁ Bimod.tensorπ M N), Bimod.whiskerLeft_tensorπ_actLeft_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Bimod.tensorπ_tensorDesc]
    exact hl.symm
  · rw [← cancel_epi (Bimod.tensorπ M N ▷ T.X), Bimod.tensorπ_whiskerRight_actRight_assoc,
      ← comp_whiskerRight_assoc, Bimod.tensorπ_tensorDesc]
    exact hr.symm

end Split

namespace Sandwich

variable (Y : Mon C) (V V' : C) [ExactPairing V V']

/-- The contraction `V' ⊗ (V ⊗ W) ⟶ W` by the evaluation. -/
def contract (W : C) : V' ⊗ (V ⊗ W) ⟶ W :=
  (α_ V' V W).inv ≫ ε_ V V' ▷ W ≫ (λ_ W).hom

/-- The contraction is natural. -/
@[reassoc]
theorem contract_naturality {W W' : C} (f : W ⟶ W') :
    V' ◁ V ◁ f ≫ contract V V' W' = contract V V' W ≫ f := by
  simp only [contract, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- For an action `a` of `Y` on `N`, the morphism `(y ⊗ v') ⊗ (v ⊗ n) ↦ ⟨v', v⟩ y n`. -/
def pairAct {N : C} (a : Y.X ⊗ N ⟶ N) : (Y.X ⊗ V') ⊗ (V ⊗ N) ⟶ N :=
  (α_ _ _ _).hom ≫ Y.X ◁ contract V V' N ≫ a

/-- `pairAct` is natural in morphisms commuting with the actions. -/
@[reassoc]
theorem pairAct_naturality {N N' : C} {a : Y.X ⊗ N ⟶ N} {a' : Y.X ⊗ N' ⟶ N'} (f : N ⟶ N')
    (h : Y.X ◁ f ≫ a' = a ≫ f) :
    (Y.X ⊗ V') ◁ V ◁ f ≫ pairAct Y V V' a' = pairAct Y V V' a ≫ f := by
  simp only [pairAct, Category.assoc]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    contract_naturality, MonoidalCategory.whiskerLeft_comp_assoc, h]

/-- `pairAct` of an action tensored with a further object. -/
@[reassoc]
theorem pairAct_tensor {N : C} (a : Y.X ⊗ N ⟶ N) (Z : C) :
    pairAct Y V V' ((α_ Y.X N Z).inv ≫ a ▷ Z) =
      (Y.X ⊗ V') ◁ (α_ V N Z).inv ≫ (α_ _ _ _).inv ≫ pairAct Y V V' a ▷ Z := by
  simp only [pairAct, contract]
  monoidal

/-- The left action of `Y` on `Y ⊗ V'`. -/
abbrev leftMul : Y.X ⊗ (Y.X ⊗ V') ⟶ Y.X ⊗ V' :=
  (α_ _ _ _).inv ≫ μ[Y.X] ▷ V'

/-- `pairAct` commutes with the actions of `Y`. -/
@[reassoc]
theorem pairAct_linear {N : C} (a : Y.X ⊗ N ⟶ N)
    (ha : μ[Y.X] ▷ N ≫ a = (α_ _ _ _).hom ≫ Y.X ◁ a ≫ a) :
    Y.X ◁ pairAct Y V V' a ≫ a =
      (α_ _ _ _).inv ≫ leftMul Y V' ▷ (V ⊗ N) ≫ pairAct Y V V' a := by
  have ha' : Y.X ◁ a ≫ a = (α_ _ _ _).inv ≫ μ[Y.X] ▷ N ≫ a := by rw [ha, Iso.inv_hom_id_assoc]
  simp only [pairAct, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, ha',
    associator_naturality_left_assoc, ← whisker_exchange_assoc]
  monoidal

/-- `pairAct` along a morphism out of a tensor product commuting with the actions. -/
theorem pairAct_map {N N' Z : C} {a : Y.X ⊗ N ⟶ N} {a' : Y.X ⊗ N' ⟶ N'} (f : N ⊗ Z ⟶ N')
    (h : Y.X ◁ f ≫ a' = ((α_ _ _ _).inv ≫ a ▷ Z) ≫ f) :
    pairAct Y V V' a ▷ Z ≫ f =
      (α_ _ _ _).hom ≫ (Y.X ⊗ V') ◁ ((α_ _ _ _).hom ≫ V ◁ f) ≫ pairAct Y V V' a' := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    pairAct_naturality Y V V' f h, pairAct_tensor, whiskerLeft_hom_inv_assoc,
    Iso.hom_inv_id_assoc]

/-- `pairAct` is associative. -/
@[reassoc]
theorem pairAct_assoc {N : C} (a : Y.X ⊗ N ⟶ N)
    (ha : μ[Y.X] ▷ N ≫ a = (α_ _ _ _).hom ≫ Y.X ◁ a ≫ a) :
    pairAct Y V V' (leftMul Y V') ▷ (V ⊗ N) ≫ pairAct Y V V' a =
      (α_ _ _ _).hom ≫ (Y.X ⊗ V') ◁ ((α_ _ _ _).hom ≫ V ◁ pairAct Y V V' a) ≫
        pairAct Y V V' a :=
  pairAct_map Y V V' _ (by rw [Category.assoc]; exact pairAct_linear Y V V' a ha)

/-- The action of the sandwiched algebra commutes with morphisms commuting with the actions. -/
theorem act_map {N N' Z : C} {a : Y.X ⊗ N ⟶ N} {a' : Y.X ⊗ N' ⟶ N'} (f : N ⊗ Z ⟶ N')
    (h : Y.X ◁ f ≫ a' = ((α_ _ _ _).inv ≫ a ▷ Z) ≫ f) :
    ((α_ _ _ _).hom ≫ V ◁ pairAct Y V V' a) ▷ Z ≫ (α_ _ _ _).hom ≫ V ◁ f =
      (α_ _ _ _).hom ≫ (V ⊗ (Y.X ⊗ V')) ◁ ((α_ _ _ _).hom ≫ V ◁ f) ≫ (α_ _ _ _).hom ≫
        V ◁ pairAct Y V V' a' := by
  rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp, pairAct_map Y V V' f h]
  monoidal

/-- `leftMul` is associative. -/
theorem leftMul_assoc :
    μ[Y.X] ▷ (Y.X ⊗ V') ≫ leftMul Y V' =
      (α_ _ _ _).hom ≫ Y.X ◁ leftMul Y V' ≫ leftMul Y V' := by
  have h := congrArg (fun f => f ▷ V') (MonObj.mul_assoc Y.X)
  simp only [comp_whiskerRight] at h
  simp only [leftMul, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_left_assoc, h]
  monoidal

/-- The unit of the sandwiched algebra. -/
def one : 𝟙_ C ⟶ V ⊗ (Y.X ⊗ V') :=
  η_ V V' ≫ V ◁ ((λ_ V').inv ≫ η[Y.X] ▷ V')

/-- The unit acts trivially through `pairAct`. -/
theorem one_pairAct {N : C} (a : Y.X ⊗ N ⟶ N) (ha : η[Y.X] ▷ N ≫ a = (λ_ N).hom) :
    one Y V V' ▷ (V ⊗ N) ≫ (α_ _ _ _).hom ≫ V ◁ pairAct Y V V' a = (λ_ _).hom := by
  simp only [one, comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  simp only [pairAct, associator_naturality_left_assoc, ← whisker_exchange_assoc, ha]
  calc _ = 𝟙 _ ⊗≫ (η_ V V' ▷ V ⊗≫ V ◁ ε_ V V') ▷ N ⊗≫ 𝟙 _ := by
        simp only [contract]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The unit acts trivially on `Y ⊗ V'` from the right. -/
theorem pairAct_one :
    (Y.X ⊗ V') ◁ one Y V V' ≫ pairAct Y V V' (leftMul Y V') = (ρ_ _).hom := by
  let e : V' ⟶ Y.X ⊗ V' := (λ_ V').inv ≫ η[Y.X] ▷ V'
  have he : Y.X ◁ e ≫ leftMul Y V' = 𝟙 _ := by
    simp only [e, leftMul, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
    monoidal
  have h : V' ◁ η_ V V' ≫ contract V V' V' = (ρ_ V').hom := by
    calc _ = 𝟙 _ ⊗≫ (V' ◁ η_ V V' ⊗≫ ε_ V V' ▷ V') ⊗≫ 𝟙 _ := by simp only [contract]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  change (Y.X ⊗ V') ◁ (η_ V V' ≫ V ◁ e) ≫ (α_ _ _ _).hom ≫ Y.X ◁ contract V V' _ ≫ _ = _
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp V', Category.assoc, contract_naturality, reassoc_of% h,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, he]
  monoidal

/-- The algebra `V ⊗ (Y ⊗ V')`, with product `⟨v', v⟩ y y'` in the middle. -/
@[instance_reducible]
def monObj : MonObj (V ⊗ (Y.X ⊗ V')) where
  one := one Y V V'
  mul := (α_ _ _ _).hom ≫ V ◁ pairAct Y V V' (leftMul Y V')
  one_mul := one_pairAct Y V V' _ (by simp [leftMul, ← comp_whiskerRight])
  mul_one := by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, pairAct_one]
    monoidal
  mul_assoc := act_map Y V V' _ (by
    rw [Category.assoc]; exact pairAct_linear Y V V' _ (leftMul_assoc Y V'))

/-- The sandwiched algebra. -/
abbrev mon : Mon C :=
  @Mon.mk _ _ _ (V ⊗ (Y.X ⊗ V')) (monObj Y V V')

/-- The bimodule `V ⊗ Y`. -/
abbrev left : Bimod (mon Y V V') Y where
  X := V ⊗ Y.X
  actLeft := (α_ _ _ _).hom ≫ V ◁ pairAct Y V V' μ[Y.X]
  actRight := (α_ _ _ _).hom ≫ V ◁ μ[Y.X]
  one_actLeft := one_pairAct Y V V' _ (MonObj.one_mul _)
  left_assoc := act_map Y V V' _ (by
    rw [Category.assoc]; exact pairAct_linear Y V V' _ (MonObj.mul_assoc _))
  actRight_one := by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.mul_one]
    monoidal
  right_assoc := by
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_right_assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, MonObj.mul_assoc]
    monoidal
  middle_assoc := act_map Y V V' _ (by rw [Category.assoc, MonObj.mul_assoc,
    Iso.inv_hom_id_assoc])

/-- The bimodule `Y ⊗ V'`. -/
abbrev right : Bimod Y (mon Y V V') where
  X := Y.X ⊗ V'
  actLeft := leftMul Y V'
  actRight := pairAct Y V V' (leftMul Y V')
  one_actLeft := by simp [leftMul, ← comp_whiskerRight]
  left_assoc := leftMul_assoc Y V'
  actRight_one := pairAct_one Y V V'
  right_assoc := by
    change _ ◁ ((α_ _ _ _).hom ≫ _) ≫ _ = _
    rw [pairAct_assoc Y V V' _ (leftMul_assoc Y V'), Iso.inv_hom_id_assoc]
  middle_assoc := by
    change leftMul Y V' ▷ (V ⊗ (Y.X ⊗ V')) ≫ _ = (α_ _ _ _).hom ≫ _
    rw [pairAct_linear Y V V' _ (leftMul_assoc Y V'), Iso.hom_inv_id_assoc]

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- `(V ⊗ Y) ⊗_Y (Y ⊗ V')` is the sandwiched algebra. -/
theorem nonempty_iso_regular :
    Nonempty ((left Y V V').tensorBimod (right Y V V') ≅ Bimod.regular (mon Y V V')) := by
  let e : V' ⟶ Y.X ⊗ V' := (λ_ V').inv ≫ η[Y.X] ▷ V'
  have he : Y.X ◁ e ≫ leftMul Y V' = 𝟙 _ := by
    simp only [e, leftMul, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
    monoidal
  refine nonempty_tensorBimod_iso _ _ _ ((α_ _ _ _).hom ≫ V ◁ leftMul Y V') ?_ ?_ ?_
    (V ◁ (Y.X ◁ e) ≫ (α_ _ _ _).inv) ?_ ?_
  · change ((α_ _ _ _).hom ≫ V ◁ μ[Y.X]) ▷ (Y.X ⊗ V') ≫ (α_ _ _ _).hom ≫ V ◁ leftMul Y V' =
      (α_ _ _ _).hom ≫ (V ⊗ Y.X) ◁ leftMul Y V' ≫ (α_ _ _ _).hom ≫ V ◁ leftMul Y V'
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp, leftMul_assoc]
    monoidal
  · refine (Iso.eq_inv_comp _).2 (act_map Y V V' _ ?_).symm
    change Y.X ◁ leftMul Y V' ≫ leftMul Y V' =
      ((α_ Y.X Y.X (Y.X ⊗ V')).inv ≫ μ[Y.X] ▷ (Y.X ⊗ V')) ≫ leftMul Y V'
    rw [Category.assoc, leftMul_assoc, Iso.inv_hom_id_assoc]
  · change ((α_ _ _ _).hom ≫ V ◁ leftMul Y V') ▷ (V ⊗ (Y.X ⊗ V')) ≫ (α_ _ _ _).hom ≫
      V ◁ pairAct Y V V' (leftMul Y V') = (α_ _ _ _).hom ≫
        (V ⊗ Y.X) ◁ pairAct Y V V' (leftMul Y V') ≫ (α_ _ _ _).hom ≫ V ◁ leftMul Y V'
    rw [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp,
      pairAct_linear Y V V' _ (leftMul_assoc Y V')]
    monoidal
  · change (V ◁ Y.X ◁ e ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).hom ≫ V ◁ leftMul Y V' = 𝟙 _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, he,
      MonoidalCategory.whiskerLeft_id]
  · have h : ((α_ _ _ _).hom ≫ V ◁ leftMul Y V') ≫ V ◁ (Y.X ◁ e) ≫ (α_ _ _ _).inv =
        (V ⊗ Y.X) ◁ (Y.X ◁ e) ≫ (α_ _ _ _).inv ≫ (left Y V V').actRight ▷ (Y.X ⊗ V') := by
      change _ = _ ≫ _ ≫ ((α_ _ _ _).hom ≫ V ◁ μ[Y.X]) ▷ (Y.X ⊗ V')
      simp only [leftMul, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc V (μ[Y.X] ▷ V'), ← whisker_exchange]
      monoidal
    change ((α_ _ _ _).hom ≫ V ◁ leftMul Y V') ≫ (V ◁ Y.X ◁ e ≫ (α_ _ _ _).inv) ≫ _ = _
    simp only [Category.assoc] at h ⊢
    rw [reassoc_of% h]
    have hc : ((α_ V Y.X Y.X).hom ≫ V ◁ μ[Y.X]) ▷ (Y.X ⊗ V') ≫
        (left Y V V').tensorπ (right Y V V') = (α_ _ _ _).hom ≫
          (V ⊗ Y.X) ◁ leftMul Y V' ≫ (left Y V V').tensorπ (right Y V V') :=
      Bimod.tensorπ_condition (left Y V V') (right Y V V')
    rw [hc, Iso.inv_hom_id_assoc]
    change (V ⊗ Y.X) ◁ (Y.X ◁ e) ≫ (V ⊗ Y.X) ◁ leftMul Y V' ≫ _ = _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, he, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]

/-- If the evaluation has a section, `(Y ⊗ V') ⊗_X (V ⊗ Y)` is `Y`. -/
theorem nonempty_iso_regular_right (s : 𝟙_ C ⟶ V' ⊗ V) (hs : s ≫ ε_ V V' = 𝟙 _) :
    Nonempty ((right Y V V').tensorBimod (left Y V V') ≅ Bimod.regular Y) := by
  let t : 𝟙_ C ⟶ V' ⊗ (V ⊗ Y.X) := s ≫ V' ◁ ((ρ_ V).inv ≫ V ◁ η[Y.X])
  let g : Y.X ⟶ (Y.X ⊗ V') ⊗ (V ⊗ Y.X) := (ρ_ _).inv ≫ Y.X ◁ t ≫ (α_ _ _ _).inv
  have hgπ : g ≫ pairAct Y V V' μ[Y.X] = 𝟙 _ := by
    have ht : t ≫ contract V V' Y.X = η[Y.X] := by
      simp only [t, MonoidalCategory.whiskerLeft_comp, Category.assoc, contract_naturality]
      calc _ = ((s ≫ ε_ V V') ⊗≫ 𝟙 (𝟙_ C)) ≫ η[Y.X] := by simp only [contract]; monoidal
        _ = _ := by rw [hs]; monoidal
    simp only [g, pairAct, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ht, MonObj.mul_one]
    exact Iso.inv_hom_id _
  refine nonempty_tensorBimod_iso _ _ _ (pairAct Y V V' μ[Y.X]) ?_ ?_ ?_ g ?_ ?_
  · exact pairAct_assoc Y V V' μ[Y.X] (MonObj.mul_assoc Y.X)
  · exact pairAct_linear Y V V' μ[Y.X] (MonObj.mul_assoc Y.X)
  · refine pairAct_map Y V V' (N := Y.X) (N' := Y.X) (Z := Y.X) (a := μ[Y.X]) (a' := μ[Y.X])
      μ[Y.X] ?_
    rw [Category.assoc, MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  · exact hgπ
  · have hg : Y.X ◁ g ≫ (α_ _ _ _).inv ≫ leftMul Y V' ▷ (V ⊗ Y.X) = μ[Y.X] ≫ g := by
      simp only [g, leftMul, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left]
      monoidal
    change pairAct Y V V' μ[Y.X] ≫ g ≫ _ = _
    rw [← pairAct_naturality_assoc Y V V' g hg, pairAct_tensor]
    simp only [Category.assoc]
    have hc : pairAct Y V V' (leftMul Y V') ▷ (V ⊗ Y.X) ≫
        (right Y V V').tensorπ (left Y V V') = (α_ _ _ _).hom ≫
          (Y.X ⊗ V') ◁ ((α_ _ _ _).hom ≫ V ◁ pairAct Y V V' μ[Y.X]) ≫
            (right Y V V').tensorπ (left Y V V') :=
      Bimod.tensorπ_condition (right Y V V') (left Y V V')
    rw [hc, Iso.inv_hom_id_assoc]
    change (Y.X ⊗ V') ◁ V ◁ g ≫ (Y.X ⊗ V') ◁ (α_ _ _ _).inv ≫
      (Y.X ⊗ V') ◁ ((α_ _ _ _).hom ≫ V ◁ pairAct Y V V' μ[Y.X]) ≫ _ = _
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp V, hgπ, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Sandwich

end DefectTQFT.Walls
