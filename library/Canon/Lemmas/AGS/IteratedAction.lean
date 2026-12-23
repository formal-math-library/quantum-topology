import Canon.AGS.Monodromy

/-!
# Actions of a tensor power through its factors

For a monoid `F`, crossings `c` and actions `b i` of `F` on one object `W` with the exchange
relations of these crossings, the tensor power of `F` with the product `tensorPowMul` acts on
`W`, the last factor first.

## Main results

* `AGS.iterAction`: the action.
* `AGS.tensorPowMul_comp_iterAction`, `AGS.tensorPowUnit_comp_iterAction`: its laws.
* `AGS.factorIncl_comp_iterAction`: a factor acts by its action.
-/

open CategoryTheory MonoidalCategory GluingPattern

namespace AGS

variable {C : Type*} [Category C] [MonoidalCategory C] {F W : C}

/-- The factors of a tensor power act one after the other, the last first. -/
def iterAction (b : ℕ → (F ⊗ W ⟶ W)) : (k : ℕ) → GluingPattern.tensorPow F k ⊗ W ⟶ W
  | 0 => (λ_ W).hom
  | k + 1 => (α_ _ F W).hom ≫ GluingPattern.tensorPow F k ◁ b k ≫ iterAction b k

variable {b : ℕ → (F ⊗ W ⟶ W)} {c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)}

/-- A factor passes the action of a tensor power. -/
theorem passAcross_comp_iterAction (j : ℕ) : ∀ k,
    (∀ i < k, (α_ F F W).hom ≫ F ◁ b i ≫ b j = c i j ▷ W ≫ (α_ F F W).hom ≫ F ◁ b j ≫ b i) →
    (α_ F _ W).hom ≫ F ◁ iterAction b k ≫ b j =
      passAcross c j k ▷ W ≫ (α_ _ F W).hom ≫ GluingPattern.tensorPow F k ◁ b j ≫ iterAction b k
  | 0, _ => by
    simp only [iterAction, passAcross, GluingPattern.tensorPow]
    monoidal
  | k + 1, h => by
    have ih := passAcross_comp_iterAction j k fun i hi => h i (by omega)
    simp only [iterAction, passAcross, GluingPattern.tensorPow]
    calc _ = 𝟙 _ ⊗≫ (F ⊗ GluingPattern.tensorPow F k) ◁ b k ≫
          ((α_ F _ W).hom ≫ F ◁ iterAction b k ≫ b j) := by monoidal
      _ = 𝟙 _ ⊗≫ ((F ⊗ GluingPattern.tensorPow F k) ◁ b k ≫ passAcross c j k ▷ W) ⊗≫
            GluingPattern.tensorPow F k ◁ b j ≫ iterAction b k := by rw [ih]; monoidal
      _ = 𝟙 _ ⊗≫ passAcross c j k ▷ (F ⊗ W) ⊗≫ GluingPattern.tensorPow F k ◁
            ((α_ F F W).hom ≫ F ◁ b k ≫ b j) ≫ iterAction b k := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [h k (Nat.lt_succ_self k)]; monoidal

/-- The tensor power of a monoid acts through the factors. -/
theorem tensorPowMul_comp_iterAction {μ : F ⊗ F ⟶ F} : ∀ k,
    (∀ i < k, μ ▷ W ≫ b i = (α_ F F W).hom ≫ F ◁ b i ≫ b i) →
    (∀ i j, i < j → j < k →
      (α_ F F W).hom ≫ F ◁ b i ≫ b j = c i j ▷ W ≫ (α_ F F W).hom ≫ F ◁ b j ≫ b i) →
    tensorPowMul (fun _ => μ) c k ▷ W ≫ iterAction b k =
      (α_ _ _ W).hom ≫ GluingPattern.tensorPow F k ◁ iterAction b k ≫ iterAction b k
  | 0, _, _ => by
    simp only [iterAction, tensorPowMul, GluingPattern.tensorPow]
    monoidal
  | k + 1, hb, hx => by
    have ih := tensorPowMul_comp_iterAction k (fun i hi => hb i (by omega))
      fun i j hij hj => hx i j hij (by omega)
    have hp := passAcross_comp_iterAction (b := b) (c := c) k k
      fun i hi => hx i k hi (Nat.lt_succ_self k)
    simp only [iterAction, tensorPowMul, GluingPattern.tensorPow]
    set T := GluingPattern.tensorPow F k
    set m := tensorPowMul (fun _ => μ) c k
    calc _ = 𝟙 _ ⊗≫ T ◁ passAcross c k k ▷ (F ⊗ W) ⊗≫
          (m ▷ ((F ⊗ F) ⊗ W) ≫ T ◁ (μ ▷ W ≫ b k)) ≫ iterAction b k := by
          simp only [MonoidalCategory.tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ T ◁ passAcross c k k ▷ (F ⊗ W) ⊗≫ (T ⊗ T) ◁ (μ ▷ W ≫ b k) ≫
            (m ▷ W ≫ iterAction b k) := by
          rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ T ◁ (passAcross c k k ▷ (F ⊗ W) ≫ (T ⊗ F) ◁ b k) ⊗≫
            T ◁ (T ◁ b k ≫ iterAction b k) ≫ iterAction b k := by
          rw [ih, hb k (Nat.lt_succ_self k)]; monoidal
      _ = 𝟙 _ ⊗≫ T ◁ ((F ⊗ T) ◁ b k ≫ (passAcross c k k ▷ W ≫ (α_ T F W).hom ≫
            T ◁ b k ≫ iterAction b k)) ≫ iterAction b k := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [← hp]; monoidal

/-- The unit of the tensor power acts trivially. -/
theorem tensorPowUnit_comp_iterAction {η : 𝟙_ C ⟶ F} : ∀ k,
    (∀ i < k, η ▷ W ≫ b i = (λ_ W).hom) →
    tensorPowUnit η k ▷ W ≫ iterAction b k = (λ_ W).hom
  | 0, _ => by
    simp only [iterAction, tensorPowUnit, GluingPattern.tensorPow]
    monoidal
  | k + 1, h => by
    have ih := tensorPowUnit_comp_iterAction (η := η) k fun i hi => h i (by omega)
    simp only [iterAction, tensorPowUnit, GluingPattern.tensorPow]
    calc _ = 𝟙 _ ⊗≫ tensorPowUnit η k ▷ (𝟙_ C ⊗ W) ⊗≫
          GluingPattern.tensorPow F k ◁ (η ▷ W ≫ b k) ≫ iterAction b k := by
          simp only [MonoidalCategory.tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ (tensorPowUnit η k ▷ W ≫ iterAction b k) := by
          rw [h k (Nat.lt_succ_self k)]; monoidal
      _ = _ := by rw [ih]; monoidal

/-- A factor of the tensor power acts by its action. -/
theorem factorIncl_comp_iterAction {η : 𝟙_ C ⟶ F} : ∀ k, (∀ i < k, η ▷ W ≫ b i = (λ_ W).hom) →
    ∀ i : Fin k, factorIncl η k i ▷ W ≫ iterAction b k = b i
  | 0, _, i => i.elim0
  | k + 1, h, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have hu := tensorPowUnit_comp_iterAction (η := η) k fun i hi => h i (by omega)
      simp only [iterAction, factorIncl, Fin.lastCases_last, Fin.val_last,
        GluingPattern.tensorPow]
      calc _ = 𝟙 _ ⊗≫ (tensorPowUnit η k ▷ (F ⊗ W) ≫ GluingPattern.tensorPow F k ◁ b k) ≫
            iterAction b k := by monoidal
        _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ b k ≫ (tensorPowUnit η k ▷ W ≫ iterAction b k) := by
          rw [← whisker_exchange]; monoidal
        _ = _ := by rw [hu]; monoidal
    · have ih := factorIncl_comp_iterAction (η := η) k (fun i hi => h i (by omega)) i
      simp only [iterAction, factorIncl, Fin.lastCases_castSucc, Fin.val_castSucc,
        GluingPattern.tensorPow]
      calc _ = 𝟙 _ ⊗≫ factorIncl η k i ▷ (𝟙_ C ⊗ W) ⊗≫
            GluingPattern.tensorPow F k ◁ (η ▷ W ≫ b k) ≫ iterAction b k := by
            simp only [MonoidalCategory.tensorHom_def]
            monoidal
        _ = factorIncl η k i ▷ W ≫ iterAction b k := by
          rw [h k (Nat.lt_succ_self k)]; monoidal
        _ = _ := ih

end AGS
