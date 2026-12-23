/-
The closure of a region whose coupon leaves the end lines alone.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SpareBracket
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.UnitObject

/-!
# The closure of a coupon between straight end lines

A morphism of the middle of a region, beside the two end lines of the region, closes at both ends
to itself times the scalars of two loops of a line.

## Main results

* `FieldTheoryResults.Orbifold.leftClosure_whisker`, `FieldTheoryResults.Orbifold.rightClosure_whisker`: one end.
* `FieldTheoryResults.Orbifold.averageMap_regionClosure_whisker`: both ends, averaged.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {N N' Z Z' : C}

/-- A loop of a line through a right action is a scalar. -/
theorem loop_bubbleWeight_contraction {r : N ⊗ D.A ⟶ N} (hr : N ◁ η[D.A] ≫ r = (ρ_ N).hom) :
    loop θ (N ◁ D.bubbleWeight ≫ contraction r D.bimodule.actLeft) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • 𝟙 N := by
  rw [loop_whiskerLeft_comm, ← average_contraction D hr, average, smul_smul, ← Units.val_mul]
  simp [zpow_neg]

/-- The end line of a coupon that leaves it alone closes to a scalar, on the right. -/
theorem rightClosure_whisker (g : N ⟶ N') {r : N' ⊗ D.A ⟶ N'}
    (hr : N' ◁ η[D.A] ≫ r = (ρ_ N').hom) :
    rightClosure (g ▷ D.T) r = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • g := by
  rw [rightClosure, whisker_exchange_assoc, loop_whiskerRight_comp,
    loop_bubbleWeight_contraction hr, Linear.comp_smul, Category.comp_id]

/-- The element of the algebra that a loop of a line gives through its coaction is a scalar. -/
theorem line_cap_unit :
    (𝟙 (𝟙_ C) ⊗≫ η_ D.T (D.Tᘁ : C) ⊗≫
        (D.bubbleWeight ≫ coLeft D.bimodule.actLeft) ▷ (D.Tᘁ : C) ⊗≫
          D.A ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 D.A) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • η[D.A] := by
  let U : C := (D.Tᘁ : C)
  let a : 𝟙_ C ⟶ D.A := 𝟙 (𝟙_ C) ⊗≫ η_ D.T U ⊗≫
    (D.bubbleWeight ≫ coLeft D.bimodule.actLeft) ▷ U ⊗≫ D.A ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 D.A
  have e : D.A ◁ a ≫ μ[D.A] = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (ρ_ D.A).hom := by
    have h := loop_bubbleWeight_contraction (θ := θ) (D := D) (N := D.A) (r := μ[D.A])
      (MonObj.mul_one D.A)
    rw [← coLeft_contraction] at h
    rw [← Category.comp_id (ρ_ D.A).hom, ← Linear.comp_smul, ← h]
    symm
    calc
      _ = 𝟙 _ ⊗≫ D.A ◁ η_ D.T U ⊗≫
          D.A ◁ (D.bubbleWeight ≫ coLeft D.bimodule.actLeft) ▷ U ⊗≫
            (μ[D.A] ▷ (D.T ⊗ U) ≫ D.A ◁ evaluationTwisted θ D.T) ⊗≫ 𝟙 _ := by
        simp only [loop, U]; monoidal
      _ = _ := by
        rw [← whisker_exchange]; simp only [a, U]; monoidal
  calc
    _ = a := rfl
    _ = (λ_ (𝟙_ C)).inv ≫ η[D.A] ▷ 𝟙_ C ≫ D.A ◁ a ≫ μ[D.A] := by
      rw [← whisker_exchange_assoc, MonObj.one_mul]
      simp
    _ = _ := by
      rw [e, Linear.comp_smul, Linear.comp_smul, rightUnitor_naturality]
      simp [unitors_inv_equal]

/-- The end line of a coupon that leaves it alone closes to a scalar, on the left. -/
theorem leftClosure_whisker (g : Z ⟶ Z') {l : D.A ⊗ Z' ⟶ Z'}
    (hl : η[D.A] ▷ Z' ≫ l = (λ_ Z').hom) :
    leftClosure ((D.Tᘁ : C) ◁ g) l = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • g := by
  let U : C := (D.Tᘁ : C)
  unfold leftClosure
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, contraction_cap]
  calc
    _ = 𝟙 _ ⊗≫ (η_ D.T U ▷ Z ≫ (D.T ⊗ U) ◁ g) ⊗≫
        (D.bubbleWeight ≫ coLeft D.bimodule.actLeft) ▷ (U ⊗ Z') ⊗≫
          D.A ◁ evaluationTwisted θ D.T ▷ Z' ⊗≫ l := by
      simp only [U]; monoidal
    _ = g ≫ (λ_ Z').inv ≫ (𝟙 (𝟙_ C) ⊗≫ η_ D.T U ⊗≫
        (D.bubbleWeight ≫ coLeft D.bimodule.actLeft) ▷ U ⊗≫
          D.A ◁ evaluationTwisted θ D.T ⊗≫ 𝟙 D.A) ▷ Z' ≫ l := by
      rw [← whisker_exchange]; simp only [U]; monoidal
    _ = _ := by
      rw [line_cap_unit, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        Linear.comp_smul, hl, Iso.inv_hom_id, Category.comp_id]

variable [IsIdempotentComplete C] [IsAlgClosed k] [TensorCat.IsFusion k C]

omit [IsIdempotentComplete C] in
/-- **A morphism of `C_A` between straight end lines** averages, closed at both ends, to itself
times the two scalars. -/
theorem averageMap_regionClosure_whisker {Y : D.CrossingObject} (f : Y ⟶ Y) :
    averageMap (regionClosure Y ((D.Tᘁ : C) ◁ f.1 ▷ D.T)) =
      ((D.phi ^ (-4 : ℤ) : kˣ) : k) • f := by
  have hr : ((D.Tᘁ : C) ⊗ Y.X) ◁ η[D.A] ≫ actSecondRight Y.bimodule.actRight (D.Tᘁ : C) =
      (ρ_ ((D.Tᘁ : C) ⊗ Y.X)).hom := by
    simp only [actSecondRight]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Y.bimodule.actRight_one]
    simp
  have e : (α_ (D.Tᘁ : C) Y.X D.T).hom ≫ (D.Tᘁ : C) ◁ f.1 ▷ D.T ≫
      (α_ (D.Tᘁ : C) Y.X D.T).inv = ((D.Tᘁ : C) ◁ f.1) ▷ D.T := by
    simp
  have lin : ∀ (a : k) (F : (D.Tᘁ : C) ⊗ Y.X ⟶ (D.Tᘁ : C) ⊗ Y.X),
      leftClosure (a • F) Y.bimodule.actLeft = a • leftClosure F Y.bimodule.actLeft :=
    fun a F => by simp [leftClosure]
  rw [regionClosure, e, rightClosure_whisker _ hr, lin,
    leftClosure_whisker f.1 Y.bimodule.one_actLeft, smul_smul, ← Units.val_mul, ← zpow_add,
    averageMap_smul, averageMap_eq_self]
  rfl

end FieldTheoryResults.Orbifold

end
