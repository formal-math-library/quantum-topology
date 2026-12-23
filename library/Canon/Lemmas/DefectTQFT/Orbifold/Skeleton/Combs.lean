/-
Skeleta as parts of one line.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Networks
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Drawing
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Growing

/-!
# Skeleta as parts of one line

The strands of a skeleton beside a line are parts of one strand that begins on the line, by iterated
coproducts.  They stay so beyond every part of the skeleton, up to the points of the disc.

## Main definitions

* `DefectTQFT.fan A n`, `DefectTQFT.comb A n`: `n` strands that are parts of one.
* `DefectTQFT.retractRight`, `DefectTQFT.retractLeft`: a line is a retract of the line with strands.

## Main results

* `DefectTQFT.SkeletonPart.stripRight_strip`: a part of a skeleton is one morphism for all lines.
* `DefectTQFT.SkeletonPart.comb_strip`, `DefectTQFT.SkeletonPart.growRight_draw`,
  `DefectTQFT.SkeletonPart.stripLeft_strip`: a part of a skeleton on strands that are parts of one.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

/-- A strand of `A` with `n` further strands that begin on it. -/
def fan (A : C) [ComonObj A] : ∀ n, A ⟶ A ⊗ strandRow A n
  | 0 => (ρ_ A).inv
  | n + 1 => Δ[A] ≫ A ◁ fan A n

variable [FrobeniusObj A]

/-- The coaction of `A` on itself is the coproduct. -/
theorem coRight_mul_eq_comul : coRight μ[A] = Δ[A] := by
  rw [coRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← FrobeniusObj.mul_comul',
    MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- A product before or after the further strands. -/
theorem fan_mul (n : ℕ) :
    A ◁ fan A n ≫ (α_ A A (strandRow A n)).inv ≫ μ[A] ▷ strandRow A n = μ[A] ≫ fan A n := by
  cases n with
  | zero => simp only [fan, strandRow]; monoidal
  | succ n =>
    calc
      _ = A ◁ Δ[A] ≫ (α_ A A A).inv ≫ ((A ⊗ A) ◁ fan A n ≫ μ[A] ▷ (A ⊗ strandRow A n)) := by
        simp only [fan, strandRow]; monoidal
      _ = _ := by
        rw [whisker_exchange, fan, ← reassoc_of% FrobeniusObj.mul_comul' A]

/-- A strand of the fan that begins or ends on its first strand. -/
theorem fan_comul (n : ℕ) :
    fan A n ≫ Δ[A] ▷ strandRow A n ≫ (α_ A A (strandRow A n)).hom = fan A (n + 1) := by
  cases n with
  | zero => simp only [fan, strandRow]; monoidal
  | succ n =>
    calc
      _ = Δ[A] ≫ (A ◁ fan A n ≫ Δ[A] ▷ (A ⊗ strandRow A n)) ≫ (α_ A A (A ⊗ strandRow A n)).hom := by
        simp only [fan, strandRow]; monoidal
      _ = Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (A ◁ fan A n) := by
        rw [whisker_exchange]; monoidal
      _ = _ := by
        rw [← ComonObj.comul_assoc_assoc, fan, fan, MonoidalCategory.whiskerLeft_comp]

/-- The first strand of the fan ends on the line again. -/
theorem fan_stop (hA : Δ[A] ≫ μ[A] = 𝟙 A) (n : ℕ) :
    fan A (n + 1) ≫ (α_ A A (strandRow A n)).inv ≫ μ[A] ▷ strandRow A n = fan A n := by
  rw [← fan_comul, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, hA,
    id_whiskerRight, Category.comp_id]

/-- A strand that ends does not count. -/
theorem fan_counit (n : ℕ) :
    fan A (n + 1) ≫ A ◁ (ε[A] ▷ strandRow A n ≫ (λ_ (strandRow A n)).hom) = fan A n := by
  cases n with
  | zero =>
    calc
      _ = (Δ[A] ≫ A ◁ ε[A]) ⊗≫ 𝟙 _ := by simp only [fan]; monoidal
      _ = _ := by rw [ComonObj.comul_counit, fan]; monoidal
  | succ n =>
    calc
      _ = Δ[A] ≫ A ◁ (Δ[A] ≫ (A ◁ fan A n ≫ ε[A] ▷ (A ⊗ strandRow A n)) ≫ (λ_ _).hom) := by
        simp only [fan]; monoidal
      _ = Δ[A] ≫ A ◁ ((Δ[A] ≫ ε[A] ▷ A) ≫ (λ_ A).hom ≫ fan A n) := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [ComonObj.counit_comul, Iso.inv_hom_id_assoc, fan]

/-- A central point on the line or on the first strand. -/
theorem fan_whiskerRight {γ : A ⟶ A} (hγ : IsCentralEnd γ) (n : ℕ) :
    fan A n ≫ γ ▷ strandRow A n = γ ≫ fan A n := by
  cases n with
  | zero => simp only [fan, strandRow]; monoidal
  | succ n =>
    rw [fan, Category.assoc, whisker_exchange, reassoc_of% hγ.comul_left]

/-- The powers of a central endomorphism are central. -/
theorem IsCentralEnd.pow {γ : A ⟶ A} (hγ : IsCentralEnd γ) (n : ℕ) :
    IsCentralEnd (End.of γ ^ n : End A) := by
  induction n with
  | zero => exact ⟨by simp [End.one_def], by simp [End.one_def]⟩
  | succ n ih => exact pow_succ' (End.of γ) n ▸ ih.comp hγ

/-- **The strands of a skeleton are parts of one strand**, also beyond a part of it. -/
theorem SkeletonPart.fan_draw (hA : Δ[A] ≫ μ[A] = 𝟙 A) {γ : A ⟶ A} (hγ : IsCentralEnd γ)
    {m n : ℕ} (P : SkeletonPart m n) :
    fan A m ≫ P.draw γ μ[A] = (End.of γ ^ P.points : End A) ≫ fan A n := by
  have hone (n : ℕ) : (End.of γ ^ 0 : End A) ≫ fan A n = fan A n := Category.id_comp _
  induction P with
  | strands n => exact (Category.comp_id _).trans (hone n).symm
  | start n => simp only [draw, points, coRight_mul_eq_comul, fan_comul, hone]
  | stop n => simp only [draw, points, fan_stop hA, hone]
  | turn n =>
    calc
      _ = Δ[A] ≫ A ◁ ((fan A (n + 1) ≫ (α_ A A (strandRow A n)).inv ≫ μ[A] ▷ strandRow A n) ≫
          ε[A] ▷ strandRow A n ≫ (λ_ _).hom) := by
        rw [draw, fan]; monoidal
      _ = fan A (n + 1) ≫ A ◁ (ε[A] ▷ strandRow A n ≫ (λ_ (strandRow A n)).hom) := by
        rw [fan_stop hA, MonoidalCategory.whiskerLeft_comp, fan, Category.assoc]
      _ = _ := (fan_counit n).trans (hone n).symm
  | point n =>
    calc
      _ = Δ[A] ≫ A ◁ (fan A n ≫ γ ▷ strandRow A n) := by rw [draw, fan]; monoidal
      _ = (Δ[A] ≫ A ◁ γ) ≫ A ◁ fan A n := by rw [fan_whiskerRight hγ]; monoidal
      _ = _ := by
        rw [hγ.comul_right, Category.assoc, points, pow_one, fan]
  | @beside m n P ih =>
    calc
      _ = Δ[A] ≫ A ◁ (fan A m ≫ P.draw γ μ[A]) := by rw [draw, fan]; monoidal
      _ = _ := by
        rw [ih, MonoidalCategory.whiskerLeft_comp, reassoc_of% (hγ.pow _).comul_right, points, fan]
  | comp P Q ihP ihQ =>
    rw [draw, reassoc_of% ihP, ihQ, points, add_comm, pow_add]
    exact (Category.assoc _ _ _).symm

section Strips

variable {M : C} {r : M ⊗ A ⟶ M} {γ : A ⟶ A} {m n : ℕ}

/-- What happens beside a strand that begins on a line and ends there happens beside the line. -/
theorem stripRight_unit (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom) {w w' : C} (g : w ⟶ w') :
    stripRight r ((λ_ w).inv ≫ η[A] ▷ w ≫ A ◁ g) = M ◁ g := by
  calc
    _ = 𝟙 _ ⊗≫ M ◁ η[A] ▷ w ⊗≫ ((M ⊗ A) ◁ g ≫ r ▷ w') := by rw [stripRight]; monoidal
    _ = 𝟙 _ ⊗≫ (M ◁ η[A] ≫ r) ▷ w ⊗≫ M ◁ g := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [one_r]; monoidal

/-- **A part of a skeleton beside a line** may be drawn beside a strand that begins on the line
before it and ends there after it. -/
theorem SkeletonPart.stripRight_strip (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom)
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (P : SkeletonPart m n) :
    stripRight r (P.strip γ) = P.draw γ r := by
  induction P generalizing M r with
  | strands n => simpa [strip, draw] using stripRight_unit one_r (𝟙 (strandRow A n))
  | start n =>
    calc
      _ = stripRight r ((λ_ _).inv ≫ (η[A] ≫ Δ[A]) ▷ strandRow A n ≫ (α_ A A _).hom) := by
        rw [strip, draw, coRight_mul_eq_comul, comp_whiskerRight, Category.assoc]
      _ = _ := by rw [stripRight, draw, coRight]; monoidal
  | stop n =>
    calc
      _ = stripRight r ((λ_ A).inv ▷ strandRow A n ≫ (η[A] ▷ A ≫ μ[A]) ▷ strandRow A n) := by
        rw [strip, draw]; congr 1; monoidal
      _ = _ := by rw [MonObj.one_mul, stripRight, draw]; monoidal
  | turn n => exact stripRight_unit one_r _
  | point n => exact stripRight_unit one_r _
  | beside P => exact stripRight_unit one_r _
  | comp P Q ihP ihQ =>
    have h : (comp P Q).strip γ = P.strip γ ≫ Q.draw γ μ[A] := by
      simp only [strip, draw, Category.assoc]
    rw [draw, ← ihP one_r mul_r, ← ihQ one_r mul_r, stripRight_comp mul_r, h,
      ← ihQ (MonObj.mul_one A) (MonObj.mul_assoc_flip A), stripRight.eq_def μ[A]]

variable (A) in
/-- The strands of a skeleton as parts of one strand that begins on the line. -/
def comb (n : ℕ) : 𝟙_ C ⟶ A ⊗ strandRow A n :=
  η[A] ≫ fan A n

/-- An element of the algebra on the strand that `n` strands are parts of. -/
theorem one_fan (z : 𝟙_ C ⟶ A) (n : ℕ) : z ≫ fan A n =
    (z ≫ (ρ_ A).inv) ≫ A ◁ comb A n ≫ (α_ A A (strandRow A n)).inv ≫ μ[A] ▷ strandRow A n := by
  rw [comb, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, fan_mul,
    MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- **A part of a skeleton on strands that are parts of one strand.** -/
theorem SkeletonPart.comb_strip (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hγ : IsCentralEnd γ)
    (P : SkeletonPart m n) :
    comb A m ≫ A ◁ P.strip γ ≫ (α_ A A (strandRow A n)).inv ≫ μ[A] ▷ strandRow A n =
      (η[A] ≫ (End.of γ ^ P.points : End A)) ≫ fan A n := by
  have h := P.stripRight_strip (γ := γ) (MonObj.mul_one A) (MonObj.mul_assoc_flip A)
  rw [stripRight] at h
  rw [h, comb, Category.assoc, P.fan_draw hA hγ, Category.assoc]

/-- A part of a skeleton on the right of a line, on strands that are parts of one strand. -/
theorem SkeletonPart.growRight_draw (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hγ : IsCentralEnd γ)
    (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom)
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (P : SkeletonPart m n) :
    growRight r (comb A m) ≫ P.draw γ r =
      actRightBy r (End.of γ ^ P.points : End A) ≫ growRight r (comb A n) := by
  obtain ⟨f, hf⟩ : ∃ f : A ⟶ A, f = (End.of γ ^ P.points : End A) := ⟨_, rfl⟩
  rw [← P.stripRight_strip one_r mul_r, growRight_stripRight mul_r, P.comb_strip hA hγ, one_fan,
    ← growRight_stripRight mul_r, ← hf, growRight, growRight, actRightBy]
  have h : stripRight r ((η[A] ≫ f) ≫ (ρ_ A).inv) =
      (M ◁ (η[A] ≫ f) ≫ r) ≫ (ρ_ M).inv := by
    rw [stripRight]; monoidal
  rw [h]
  simp only [Category.assoc]

end Strips

section Left

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {M w : C} {l : A ⊗ M ⟶ M}
  {γ : A ⟶ A} {m n : ℕ}

/-- An element of the algebra on strands that end on the left of a line. -/
theorem shrinkLeft_mul (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (z : 𝟙_ C ⟶ A)
    (c : 𝟙_ C ⟶ A ⊗ w) :
    shrinkLeft θ l ((z ≫ (ρ_ A).inv) ≫ A ◁ c ≫ (α_ A A w).inv ≫ μ[A] ▷ w) =
      shrinkLeft θ l c ≫ (λ_ M).inv ≫ z ▷ M ≫ l := by
  simp only [shrinkLeft]
  calc
    _ = 𝟙 _ ⊗≫ z ▷ (wᘁ : C) ▷ M ⊗≫ A ◁ c ▷ (wᘁ : C) ▷ M ⊗≫
        (μ[A] ▷ (w ⊗ (wᘁ : C)) ≫ A ◁ evaluationTwisted θ w) ▷ M ⊗≫ l := by monoidal
    _ = 𝟙 _ ⊗≫ z ▷ (wᘁ : C) ▷ M ⊗≫ A ◁ c ▷ (wᘁ : C) ▷ M ⊗≫
        (A ⊗ A) ◁ evaluationTwisted θ w ▷ M ⊗≫ (μ[A] ▷ M ≫ l) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (z ▷ ((wᘁ : C) ⊗ M) ≫ A ◁ (((λ_ (wᘁ : C)).inv ≫ c ▷ (wᘁ : C) ≫
        (α_ A w (wᘁ : C)).hom ≫ A ◁ evaluationTwisted θ w ≫ (ρ_ A).hom) ▷ M ≫ l)) ≫ l := by
      rw [mul_l]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- A part of a skeleton on the left of a line, on strands that are parts of one strand. -/
theorem SkeletonPart.stripLeft_strip (hθ : TensorCat.IsRibbon θ) (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (hγ : IsCentralEnd γ) (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l)
    (P : SkeletonPart m n) :
    stripLeft l (turnedStrip θ (P.strip γ)) ≫ shrinkLeft θ l (comb A m) =
      shrinkLeft θ l (comb A n) ≫ actLeftBy l (End.of γ ^ P.points : End A) := by
  rw [stripLeft_shrinkLeft hθ mul_l, P.comb_strip hA hγ, one_fan, shrinkLeft_mul mul_l, actLeftBy]

end Left

section Retract

/-- Strands that come together and end on the line as one strand. -/
def SkeletonPart.gather : ∀ n, SkeletonPart n 0
  | 0 => .strands 0
  | n + 1 => .comp (.beside (gather n)) (.stop 0)

/-- There are no points on the strands that come together. -/
theorem SkeletonPart.points_gather (n : ℕ) : (gather n).points = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

omit [MonoidalCategory C] in
/-- A retraction to an object itself is trivial if its maps are. -/
theorem retract_eq_refl {X : C} {R : Retract X X} (hi : R.i = 𝟙 X) (hr : R.r = 𝟙 X) :
    R = Retract.refl X := by
  cases R
  subst hi hr
  rfl

variable {M : C} {r : M ⊗ A ⟶ M} {l : A ⊗ M ⟶ M}

/-- Without strands nothing begins on the line. -/
theorem growRight_comb_zero (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom) :
    growRight r (comb A 0) = (ρ_ M).inv := by
  calc
    _ = (ρ_ M).inv ≫ (M ◁ η[A] ≫ r) ≫ (ρ_ M).inv := by
      rw [growRight, comb, fan, stripRight]; monoidal
    _ = _ := by rw [one_r, Iso.hom_inv_id, Category.comp_id]

/-- **A line is a retract of the line with strands on its right**: the strands begin on the line as
parts of one strand, and they end there together. -/
def retractRight (hA : Δ[A] ≫ μ[A] = 𝟙 A) (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom)
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (n : ℕ) : Retract M (withRight A M n) where
  i := growRight r (comb A n) ≫ (withRightIso A M n).inv
  r := (withRightIso A M n).hom ≫ (SkeletonPart.gather n).draw (𝟙 A) r ≫ (ρ_ M).hom
  retract := by
    have h := (SkeletonPart.gather n).growRight_draw hA (γ := 𝟙 A) ⟨by simp, by simp⟩ one_r mul_r
    rw [SkeletonPart.points_gather, growRight_comb_zero one_r] at h
    have h1 : actRightBy r (End.of (𝟙 A) ^ 0 : End A) = 𝟙 M := by
      rw [actRightBy]
      exact (congrArg (fun g => (ρ_ M).inv ≫ M ◁ g ≫ r) (Category.comp_id _)).trans
        (by rw [one_r, Iso.inv_hom_id])
    rw [h1, Category.id_comp] at h
    rw [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h, Iso.inv_hom_id]

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable (C) in
/-- The map from the dual of the unit object to the unit object. -/
def dualUnit : (RightRigidCategory.rightDual (𝟙_ C)).rightDual ⟶ 𝟙_ C :=
  let E := RightRigidCategory.rightDual (𝟙_ C)
  (ρ_ E.rightDual).inv ≫ ε_ (𝟙_ C) E.rightDual

omit [BraidedCategory C] [FrobeniusObj A] in
/-- No strands on the left of a line are the dual of the unit object. -/
theorem withLeftIso_zero_inv : (withLeftIso A M 0).inv = dualUnit C ▷ M ≫ (λ_ M).hom := by
  let E := RightRigidCategory.rightDual (𝟙_ C)
  have h : (rightDualIso exactPairingUnit E.exact).inv = dualUnit C := by
    change (ρ_ E.rightDual).inv ≫ E.rightDual ◁ (ρ_ (𝟙_ C)).inv ≫ E.rightDual ◁ 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫
      (α_ _ _ _).inv ≫ ε_ (𝟙_ C) E.rightDual ▷ 𝟙_ C ≫ (λ_ _).hom = _
    rw [dualUnit]
    monoidal
  exact congrArg (fun u => u ▷ M ≫ (λ_ M).hom) h

/-- The twisted evaluation of the unit object. -/
theorem evaluationTwisted_unit (hθ : TensorCat.IsRibbon θ) :
    evaluationTwisted θ (𝟙_ C) = (λ_ _).hom ≫ dualUnit C := by
  rw [evaluationTwisted, hθ.1.app_unit]
  simp [dualUnit, braiding_tensorUnit_left]

/-- Without strands nothing ends on the line. -/
theorem shrinkLeft_comb_zero (hθ : TensorCat.IsRibbon θ) (one_l : η[A] ▷ M ≫ l = (λ_ M).hom) :
    shrinkLeft θ l (comb A 0) = (withLeftIso A M 0).inv := by
  rw [withLeftIso_zero_inv, shrinkLeft, comb, fan, evaluationTwisted_unit hθ]
  calc
    _ = 𝟙 _ ⊗≫ (η[A] ▷ _ ≫ A ◁ dualUnit C) ▷ M ⊗≫ l := by monoidal
    _ = dualUnit C ▷ M ≫ η[A] ▷ M ≫ l := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [one_l]

/-- **A line is a retract of the line with strands on its left.** -/
def retractLeft (hθ : TensorCat.IsRibbon θ) (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (one_l : η[A] ▷ M ≫ l = (λ_ M).hom)
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (n : ℕ) : Retract M (withLeft A M n) where
  i := (withLeftIso A M 0).hom ≫
    stripLeft l (turnedStrip θ ((SkeletonPart.gather n).strip (𝟙 A))) ≫ (withLeftIso A M n).inv
  r := (withLeftIso A M n).hom ≫ shrinkLeft θ l (comb A n)
  retract := by
    have h := (SkeletonPart.gather n).stripLeft_strip hθ hA (γ := 𝟙 A) ⟨by simp, by simp⟩ mul_l
    rw [SkeletonPart.points_gather, shrinkLeft_comb_zero hθ one_l] at h
    have h1 : actLeftBy l (End.of (𝟙 A) ^ 0 : End A) = 𝟙 M := by
      rw [actLeftBy]
      exact (congrArg (fun g => (λ_ M).inv ≫ g ▷ M ≫ l) (Category.comp_id _)).trans
        (by rw [one_l, Iso.inv_hom_id])
    rw [h1, Category.comp_id] at h
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, h, Iso.hom_inv_id]

/-- Without strands the retraction is the identity. -/
theorem retractLeft_zero (hθ : TensorCat.IsRibbon θ) (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (one_l : η[A] ▷ M ≫ l = (λ_ M).hom)
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) :
    retractLeft hθ hA one_l mul_l 0 = Retract.refl M := by
  have h : (retractLeft hθ hA one_l mul_l 0).r = 𝟙 M :=
    (congrArg ((withLeftIso A M 0).hom ≫ ·) (shrinkLeft_comb_zero hθ one_l)).trans
      (withLeftIso A M 0).hom_inv_id
  exact retract_eq_refl ((Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) h.symm).trans (retractLeft hθ hA one_l mul_l 0).retract)) h

end Retract

end DefectTQFT

end
