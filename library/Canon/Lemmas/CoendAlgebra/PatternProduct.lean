import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern
import Canon.Lemmas.CoendAlgebra.Crossing
import Canon.Lemmas.CoendAlgebra.LevelBraiding
import Canon.Lemmas.CoendAlgebra.Passing

/-!
# The product of a gluing pattern is associative and unital

In a braided category where tensoring with each object is a left adjoint, the crossing of two
handles of a gluing pattern restricts along the legs of the coend algebra `F` to the crossing of
two pairs of strands at the levels of their feet. So it passes the unit and the product of `F`,
and any three of these crossings satisfy the braid relation. Hence the product of the pattern on
`F^{⊗n}` is associative, with the unit of `F` in every factor.

## Main results

* `GluingPattern.tensorPowMul_laws`: the monoid laws of `tensorPowMul` from those properties.
* `GluingPattern.algebraMul_laws`: the monoid laws of the product of a gluing pattern.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory

namespace CategoryTheory.BraidedCategory.CoendAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  (A : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- Maps out of `(F ⊗ F) ⊗ F` are determined by their restrictions along three legs. -/
theorem tensor₃_hom_ext {M : C} {f g : (A.X ⊗ A.X) ⊗ A.X ⟶ M}
    (h : ∀ (U V W : C) [HasRightDual U] [HasRightDual V] [HasRightDual W],
      ((A.ι U ⊗ₘ A.ι V) ⊗ₘ A.ι W) ≫ f = ((A.ι U ⊗ₘ A.ι V) ⊗ₘ A.ι W) ≫ g) : f = g := by
  refine A.whiskerLeft_hom_ext _ fun W _ => ?_
  rw [← cancel_epi (α_ A.X A.X (Wᘁ ⊗ W)).inv]
  refine A.whiskerRight_hom_ext _ fun U _ => ?_
  rw [← cancel_epi ((Uᘁ ⊗ U) ◁ (β_ (Wᘁ ⊗ W) A.X).hom),
    ← cancel_epi (α_ (Uᘁ ⊗ U) (Wᘁ ⊗ W) A.X).hom]
  refine A.whiskerLeft_hom_ext _ fun V _ => ?_
  have key : ∀ k : (A.X ⊗ A.X) ⊗ A.X ⟶ M,
      (((Uᘁ : C) ⊗ U) ⊗ (Wᘁ : C) ⊗ W) ◁ A.ι V ≫ (α_ _ _ _).hom ≫ ((Uᘁ : C) ⊗ U) ◁ (β_ ((Wᘁ : C) ⊗ W) A.X).hom ≫
          A.ι U ▷ (A.X ⊗ (Wᘁ : C) ⊗ W) ≫ (α_ A.X A.X ((Wᘁ : C) ⊗ W)).inv ≫ (A.X ⊗ A.X) ◁ A.ι W ≫ k =
        ((α_ _ _ _).hom ≫ ((Uᘁ : C) ⊗ U) ◁ (β_ ((Wᘁ : C) ⊗ W) ((Vᘁ : C) ⊗ V)).hom ≫ (α_ _ _ _).inv) ≫
          ((A.ι U ⊗ₘ A.ι V) ⊗ₘ A.ι W) ≫ k := fun k => by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      braiding_naturality_right, MonoidalCategory.whiskerLeft_comp_assoc,
      whisker_exchange_assoc]
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
    monoidal
  rw [key f, key g, h U V W]

end CategoryTheory.BraidedCategory.CoendAlgebra

namespace GluingPattern

section Iterated

variable {C : Type*} [Category C] [MonoidalCategory C] {F : C}

/-- The braid relation of three crossings, of the copies `i < j < l`. -/
def IsBraided (cij cil cjl : F ⊗ F ⟶ F ⊗ F) : Prop :=
  (α_ F F F).hom ≫ F ◁ cij ≫ (α_ F F F).inv ≫ cil ▷ F ≫ (α_ F F F).hom ≫ F ◁ cjl ≫
      (α_ F F F).inv =
    cjl ▷ F ≫ (α_ F F F).hom ≫ F ◁ cil ≫ (α_ F F F).inv ≫ cij ▷ F

/-- Two factors that pass one after the other pass a tensor power as they pass each other. -/
theorem passAcross_hexagon (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) (k j : ℕ) :
    ∀ l, (∀ i < l, IsBraided (c i k) (c i j) (c k j)) →
      (α_ F F (tensorPow F l)).hom ≫ F ◁ passAcross c k l ≫ (α_ F (tensorPow F l) F).inv ≫
          passAcross c j l ▷ F ≫ (α_ (tensorPow F l) F F).hom ≫ tensorPow F l ◁ c k j ≫
          (α_ (tensorPow F l) F F).inv =
        c k j ▷ tensorPow F l ≫ (α_ F F (tensorPow F l)).hom ≫ F ◁ passAcross c j l ≫
          (α_ F (tensorPow F l) F).inv ≫ passAcross c k l ▷ F
  | 0, _ => by
    simp only [passAcross, tensorPow]
    calc
      _ = 𝟙 _ ⊗≫ c k j ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by monoidal
  | l + 1, h => by
    have ih := passAcross_hexagon c k j l fun i hi => h i (by omega)
    have hb := h l (by omega)
    simp only [passAcross, tensorPow]
    calc
      _ = 𝟙 _ ⊗≫ F ◁ passAcross c k l ▷ F ⊗≫
            ((F ⊗ tensorPow F l) ◁ c l k ≫ passAcross c j l ▷ (F ⊗ F)) ⊗≫
            tensorPow F l ◁ c l j ▷ F ⊗≫ (tensorPow F l ⊗ F) ◁ c k j ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ F ◁ passAcross c k l ▷ F ⊗≫ passAcross c j l ▷ F ▷ F ⊗≫
            tensorPow F l ◁ ((α_ F F F).hom ≫ F ◁ c l k ≫ (α_ F F F).inv ≫ c l j ▷ F ≫
              (α_ F F F).hom ≫ F ◁ c k j ≫ (α_ F F F).inv) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ((α_ F F (tensorPow F l)).hom ≫ F ◁ passAcross c k l ≫
              (α_ F (tensorPow F l) F).inv ≫ passAcross c j l ▷ F ≫
              (α_ (tensorPow F l) F F).hom ≫ tensorPow F l ◁ c k j ≫
              (α_ (tensorPow F l) F F).inv) ▷ F ⊗≫
            (tensorPow F l ⊗ F) ◁ c l j ⊗≫ tensorPow F l ◁ c l k ▷ F ⊗≫ 𝟙 _ := by
        rw [hb]; monoidal
      _ = 𝟙 _ ⊗≫ c k j ▷ tensorPow F l ▷ F ⊗≫ F ◁ passAcross c j l ▷ F ⊗≫
            (passAcross c k l ▷ (F ⊗ F) ≫ (tensorPow F l ⊗ F) ◁ c l j) ⊗≫
            tensorPow F l ◁ c l k ▷ F ⊗≫ 𝟙 _ := by
        rw [ih]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- A factor that passes each factor with its unit and its product passes the whole power. -/
theorem isPassing_passAcross {η : 𝟙_ C ⟶ F} {μ : F ⊗ F ⟶ F} (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F))
    (j : ℕ) : ∀ k, (∀ i < k, IsPassing η μ η μ (c i j)) →
      (∀ i l, i < l → l < k → IsBraided (c i l) (c i j) (c l j)) →
      IsPassing (tensorPowUnit η k) (tensorPowMul (fun _ => μ) c k) η μ (passAcross c j k)
  | 0, _, _ => by
    constructor <;> simp only [passAcross, tensorPowUnit, tensorPowMul, tensorPow] <;> monoidal
  | k + 1, hc, hb =>
    (isPassing_passAcross c j k (fun i hi => hc i (by omega))
      fun i l hil hl => hb i l hil (by omega)).extend (τ := passAcross c k k) (hc k (by omega))
      (passAcross_hexagon c k j k fun i hi => hb i k hi (by omega))

/-- **The monoid laws of `tensorPowMul`.** If every crossing passes the unit and the product of a
monoid `F` and any three satisfy the braid relation, the product on `F^{⊗k}` is associative, with
the unit of `F` in every factor. -/
theorem tensorPowMul_laws {η : 𝟙_ C ⟶ F} {μ : F ⊗ F ⟶ F} (hη : η ▷ F ≫ μ = (λ_ F).hom)
    (hη' : F ◁ η ≫ μ = (ρ_ F).hom)
    (hμ : μ ▷ F ≫ μ = (α_ F F F).hom ≫ F ◁ μ ≫ μ) (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) :
    ∀ k, (∀ i j, i < j → j < k → IsPassing η μ η μ (c i j)) →
      (∀ i j l, i < j → j < l → l < k → IsBraided (c i j) (c i l) (c j l)) →
      tensorPowUnit η k ▷ tensorPow F k ≫ tensorPowMul (fun _ => μ) c k =
          (λ_ (tensorPow F k)).hom ∧
        tensorPow F k ◁ tensorPowUnit η k ≫ tensorPowMul (fun _ => μ) c k =
          (ρ_ (tensorPow F k)).hom ∧
        tensorPowMul (fun _ => μ) c k ▷ tensorPow F k ≫ tensorPowMul (fun _ => μ) c k =
          (α_ _ _ _).hom ≫ tensorPow F k ◁ tensorPowMul (fun _ => μ) c k ≫
            tensorPowMul (fun _ => μ) c k
  | 0, _, _ => by
    simp only [tensorPowUnit, tensorPowMul, tensorPow]
    exact ⟨by monoidal, by monoidal, by monoidal⟩
  | k + 1, hc, hb => by
    obtain ⟨h₁, h₂, h₃⟩ := tensorPowMul_laws hη hη' hμ c k
      (fun i j hij hj => hc i j hij (by omega))
      (fun i j l hij hjl hl => hb i j l hij hjl (by omega))
    have h := isPassing_passAcross c k k (fun i hi => hc i k hi (by omega))
      fun i l hil hl => hb i l k hil hl (by omega)
    exact ⟨h.one_mul h₁ hη, h.mul_one h₂ hη', h.mul_assoc h₃ hμ⟩

end Iterated

variable {n : ℕ} {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The levels of the handle `H_i`: its two feet. -/
def feet (P : GluingPattern n) (i : Fin n) : Fin (2 * n) × Fin (2 * n) :=
  (P.foot (.inl i), P.foot (.inr i))

/-- Two handles have no foot in common. -/
theorem isApart_feet (P : GluingPattern n) {i j : Fin n} (h : i ≠ j) :
    IsApart (P.feet i) (P.feet j) := by
  simp [IsApart, feet, h]

variable (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The crossing of the handles `H_i`, `H_j` restricts along the legs to the crossing of two
pairs of strands at the levels of their feet. -/
theorem ι_crossing (P : GluingPattern n) {i j : Fin n} (h : i ≠ j) (W V : C) [HasRightDual W]
    [HasRightDual V] :
    (A.ι W ⊗ₘ A.ι V) ≫ P.crossing A.linkedCrossing A.nestedCrossing i j =
      (pairCrossing (P.feet j) (P.feet i) (Wᘁ) W (Vᘁ) V).hom ≫ (A.ι V ⊗ₘ A.ι W) := by
  have hi : P.foot (.inl i) < P.foot (.inr i) := P.lt i
  have hj : P.foot (.inl j) < P.foot (.inr j) := P.lt j
  have hne : ∀ {x y : Fin n ⊕ Fin n}, x ≠ y → P.foot x ≠ P.foot y := fun hxy =>
    P.foot.injective.ne hxy
  have h₁ := hne (x := .inl i) (y := .inl j) (by simp [h])
  have h₂ := hne (x := .inl i) (y := .inr j) (by simp)
  have h₃ := hne (x := .inr i) (y := .inl j) (by simp)
  have h₄ := hne (x := .inr i) (y := .inr j) (by simp [h])
  have hap := P.isApart_feet h
  unfold GluingPattern.crossing
  rw [dif_pos ⟨i.isLt, j.isLt⟩]
  dsimp only [Fin.eta]
  split_ifs with c₁ c₂ c₃ c₄ c₅ c₆
  · rw [pairCrossing_eq_linkedBraid (p := P.feet j) (q := P.feet i) c₁.1 c₁.2.1 c₁.2.2]
    exact A.ι_linkedCrossing_hom V W
  · rw [← pairCrossing_symm hap,
      pairCrossing_eq_linkedBraid (p := P.feet i) (q := P.feet j) c₂.1 c₂.2.1 c₂.2.2]
    exact A.ι_descBraid _ isNaturalBraid_linkedBraid.inv W V
  · rw [pairCrossing_eq_nestedBraid (p := P.feet j) (q := P.feet i) c₃.1 c₃.2.1 c₃.2.2]
    exact A.ι_descBraid _ isNaturalBraid_nestedBraid W V
  · rw [← pairCrossing_symm hap,
      pairCrossing_eq_nestedBraid (p := P.feet i) (q := P.feet j) c₄.1 c₄.2.1 c₄.2.2]
    exact A.ι_descBraid _ isNaturalBraid_nestedBraid.inv W V
  · rw [pairCrossing_eq_braiding (p := P.feet j) (q := P.feet i) c₅.1 c₅.2.1 c₅.2.2]
    exact braiding_naturality (A.ι W) (A.ι V)
  · rw [← pairCrossing_symm hap,
      pairCrossing_eq_braiding (p := P.feet i) (q := P.feet j) c₆.1 c₆.2.1 c₆.2.2]
    exact braiding_inv_naturality (A.ι W) (A.ι V)
  · exfalso
    simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at *
    omega

/-- The crossing of two handles is undone by the crossing read from the other one. -/
theorem crossing_comp_crossing (P : GluingPattern n) {i j : Fin n} (h : i ≠ j) :
    P.crossing A.linkedCrossing A.nestedCrossing i j ≫
      P.crossing A.linkedCrossing A.nestedCrossing j i = 𝟙 _ := by
  refine A.tensor_hom_ext fun V W _ _ => ?_
  rw [← Category.assoc, ι_crossing A P h, Category.assoc, ι_crossing A P h.symm,
    ← pairCrossing_symm (P.isApart_feet h.symm), Iso.symm_hom, Iso.hom_inv_id_assoc,
    Category.comp_id]

/-- The crossing of two handles passes the unit of the coend algebra from the left. -/
theorem one_crossing (P : GluingPattern n) {i j : Fin n} (h : i ≠ j) :
    A.one ▷ A.X ≫ P.crossing A.linkedCrossing A.nestedCrossing i j =
      (λ_ A.X).hom ≫ (ρ_ A.X).inv ≫ A.X ◁ A.one := by
  refine A.whiskerLeft_hom_ext _ fun V _ => ?_
  calc
    _ = (λ_ (𝟙_ C)).inv ▷ (Vᘁ ⊗ V) ≫ (A.ι (𝟙_ C) ⊗ₘ A.ι V) ≫
          P.crossing A.linkedCrossing A.nestedCrossing i j := by
      rw [A.one_eq, whisker_exchange_assoc, comp_whiskerRight_assoc, ← tensorHom_def_assoc]
    _ = (λ_ (𝟙_ C)).inv ▷ (Vᘁ ⊗ V) ≫
          (pairCrossing (P.feet j) (P.feet i) (𝟙_ C) (𝟙_ C) (Vᘁ) V).hom ≫
          (A.ι V ⊗ₘ A.ι (𝟙_ C)) := by
      rw [ι_crossing A P h (𝟙_ C) V]; rfl
    _ = _ := by
      have hu : ∀ (p q : Fin (2 * n)) (Y : C),
          (levelBraiding p q (𝟙_ C) Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv := fun p q Y => by
        unfold levelBraiding
        split_ifs
        · exact braiding_tensorUnit_left Y
        · exact braiding_inv_tensorUnit_right Y
      simp only [pairCrossing, crossLeft, crossRight, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom, hu]
      rw [A.one_eq, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
      calc
        _ = 𝟙 _ ⊗≫ A.ι V ⊗≫ (ρ_ A.X).inv ≫ A.X ◁ (λ_ (𝟙_ C)).inv ≫ A.X ◁ A.ι (𝟙_ C) := by
          monoidal
        _ = _ := by monoidal

/-- The crossing of two handles passes a product of the coend algebra from the left. -/
theorem mul_crossing (P : GluingPattern n) {i j : Fin n} (h : i ≠ j) :
    A.mul ▷ A.X ≫ P.crossing A.linkedCrossing A.nestedCrossing i j =
      (α_ A.X A.X A.X).hom ≫ A.X ◁ P.crossing A.linkedCrossing A.nestedCrossing i j ≫
        (α_ A.X A.X A.X).inv ≫ P.crossing A.linkedCrossing A.nestedCrossing i j ▷ A.X ≫
        (α_ A.X A.X A.X).hom ≫ A.X ◁ A.mul := by
  refine A.tensor₃_hom_ext fun U V W _ _ _ => ?_
  let _ : HasRightDual (U ⊗ V) := hasRightDualTensor
  let p := P.feet j
  let q := P.feet i
  have key := slides_coendBraid (show p.1 < p.2 from P.lt j) (P.isApart_feet h.symm)
    (Uᘁ : C) U (Vᘁ : C) V (Wᘁ : C) W
  unfold Slides at key
  have e : (A.ι (U ⊗ V) ⊗ₘ A.ι W) ≫ P.crossing A.linkedCrossing A.nestedCrossing i j =
      (pairCrossing p q ((Vᘁ : C) ⊗ (Uᘁ : C)) (U ⊗ V) (Wᘁ : C) W).hom ≫
        (A.ι W ⊗ₘ A.ι (U ⊗ V)) := ι_crossing A P h (U ⊗ V) W
  have eU := ι_crossing A P h U W
  have eV := ι_crossing A P h V W
  have hm := A.mul_ι U V
  calc
    _ = ((A.ι U ⊗ₘ A.ι V) ≫ A.mul ⊗ₘ A.ι W) ≫
          P.crossing A.linkedCrossing A.nestedCrossing i j := by
      rw [← Category.assoc, tensorHom_comp_whiskerRight]
    _ = coendBraid (Uᘁ : C) U (Vᘁ : C) V ▷ ((Wᘁ : C) ⊗ W) ≫
          (pairCrossing p q ((Vᘁ : C) ⊗ (Uᘁ : C)) (U ⊗ V) (Wᘁ : C) W).hom ≫
          (A.ι W ⊗ₘ A.ι (U ⊗ V)) := by
      refine ((congrArg (fun x => (x ⊗ₘ A.ι W) ≫ _) hm).trans ?_)
      refine (congrArg (· ≫ _) (whiskerRight_comp_tensorHom _ _ _).symm).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e)
    _ = (crossLeft (pairCrossing p q (Uᘁ : C) U (Wᘁ : C) W)
          (pairCrossing p q (Vᘁ : C) V (Wᘁ : C) W)).hom ≫
          (A.ι W ⊗ₘ ((A.ι U ⊗ₘ A.ι V) ≫ A.mul)) := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
      exact (whiskerLeft_comp_tensorHom _ _ _).trans (congrArg (A.ι W ⊗ₘ ·) hm.symm)
    _ = _ := by
      simp only [crossLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Category.assoc]
      rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, eV,
        ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
        tensorHom_comp_whiskerRight_assoc, eU, ← whiskerRight_comp_tensorHom_assoc,
        associator_naturality_assoc, tensorHom_comp_whiskerLeft]

/-- The crossing of two handles passes the unit and the product of the coend algebra on both
sides. -/
theorem isPassing_crossing (P : GluingPattern n) {i j : Fin n} (h : i ≠ j) :
    IsPassing A.one A.mul A.one A.mul (P.crossing A.linkedCrossing A.nestedCrossing i j) where
  one_left := one_crossing A P h
  mul_left := mul_crossing A P h
  one_right := by
    have h1 := one_crossing A P h.symm
    have : IsIso (P.crossing A.linkedCrossing A.nestedCrossing j i) :=
      ⟨_, crossing_comp_crossing A P h.symm, crossing_comp_crossing A P h⟩
    rw [← cancel_mono (P.crossing A.linkedCrossing A.nestedCrossing j i), Category.assoc,
      crossing_comp_crossing A P h, Category.comp_id]
    simp only [Category.assoc, h1]
    monoidal
  mul_right := by
    set c := P.crossing A.linkedCrossing A.nestedCrossing i j
    set c' := P.crossing A.linkedCrossing A.nestedCrossing j i
    have hcc : c ≫ c' = 𝟙 _ := crossing_comp_crossing A P h
    have : IsIso c' := ⟨c, crossing_comp_crossing A P h.symm, hcc⟩
    rw [← cancel_mono c', Category.assoc, hcc, Category.comp_id]
    simp only [Category.assoc]
    rw [mul_crossing A P h.symm]
    calc
      _ = 𝟙 _ ⊗≫ (c ≫ c') ▷ A.X ⊗≫ A.X ◁ A.mul := by rw [hcc]; monoidal
      _ = 𝟙 _ ⊗≫ c ▷ A.X ⊗≫ A.X ◁ (c ≫ c') ⊗≫ c' ▷ A.X ⊗≫ A.X ◁ A.mul := by
        conv_rhs => rw [hcc]
        monoidal
      _ = _ := by monoidal

/-- The crossings of three handles satisfy the braid relation. -/
theorem isBraided_crossing (P : GluingPattern n) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    IsBraided (P.crossing A.linkedCrossing A.nestedCrossing i j)
      (P.crossing A.linkedCrossing A.nestedCrossing i l)
      (P.crossing A.linkedCrossing A.nestedCrossing j l) := by
  refine A.tensor₃_hom_ext fun U V W _ _ _ => ?_
  have key := slides_pairCrossing (P.isApart_feet hjl.symm) (P.isApart_feet hil.symm)
    (P.isApart_feet hij.symm) (Uᘁ) U (Vᘁ) V (Wᘁ) W
  simp only [Slides, crossLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at key
  rw [← cancel_mono (α_ A.X A.X A.X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, ι_crossing A P hij,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, ι_crossing A P hil, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft, ι_crossing A P hjl,
    ← whiskerLeft_comp_tensorHom]
  rw [tensorHom_comp_whiskerRight_assoc, ι_crossing A P hjl, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, ι_crossing A P hil,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, ι_crossing A P hij, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality]
  simp only [← Category.assoc] at key ⊢
  rw [key]

/-- **The monoid laws of the product of a gluing pattern**: `algebraUnit` is a two-sided unit of
`algebraMul`, which is associative. -/
theorem algebraMul_laws (P : GluingPattern n) :
    P.algebraUnit A ▷ tensorPow A.X n ≫ P.algebraMul A = (λ_ (tensorPow A.X n)).hom ∧
      tensorPow A.X n ◁ P.algebraUnit A ≫ P.algebraMul A = (ρ_ (tensorPow A.X n)).hom ∧
      P.algebraMul A ▷ tensorPow A.X n ≫ P.algebraMul A =
        (α_ _ _ _).hom ≫ tensorPow A.X n ◁ P.algebraMul A ≫ P.algebraMul A :=
  tensorPowMul_laws A.one_mul A.mul_one A.mul_assoc _ n
    (fun i j hij hj => isPassing_crossing A P (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩)
      (by simp [Fin.ext_iff, hij.ne]))
    fun i j l hij hjl hl => isBraided_crossing A P (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩)
      (l := ⟨l, hl⟩) (by simp [Fin.ext_iff, hij.ne]) (by simp [Fin.ext_iff, (hij.trans hjl).ne])
      (by simp [Fin.ext_iff, hjl.ne])

end GluingPattern
