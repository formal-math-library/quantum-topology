/-
The product of two systems of multiplicity-free fusion data: fusion rules, F-symbols and
R-symbols on pairs of labels.
-/
import Canon.FusionMat.Monoidal
import Canon.Lemmas.FSymbol.Hexagon
import Canon.Lemmas.FusionMat.Braiding

/-!
# Products of fusion data

For fusion rules `N₁` on labels `S₁` and `N₂` on labels `S₂`, the product rules on `S₁ × S₂`
admit `(u₁, u₂)` in `(s₁, s₂) ⊗ (t₁, t₂)` when `u₁` is admissible for `s₁`, `t₁` and `u₂` for
`s₂`, `t₂`.  The products of F-symbols and of R-symbols are taken entrywise.  These are the
symbols of the Deligne product of two fusion categories in the bases
`v s₁ t₁ u₁ ⊠ v s₂ t₂ u₂`.

* `FSymbol.prodRules`, `FSymbol.prodF`, `FSymbol.prodR`: the product data.
* `FSymbol.Supported.prod`, `FSymbol.Pentagon.prod`, `FSymbol.IsInverse.prod`,
  `FSymbol.Normalized.prod`, `FSymbol.HexagonForward.prod`, `FSymbol.IsInverseBraiding.prod`:
  each law of fusion data passes to products.
* `FusionMat.Coherent.prod`: the product of two coherent systems of fusion data is coherent,
  so that it defines a matrix model.
-/

namespace FSymbol

variable {S₁ S₂ : Type*} {k : Type*}

/-- The product of two systems of fusion rules: `(u₁, u₂)` occurs in `(s₁, s₂) ⊗ (t₁, t₂)`
when `u₁` occurs in `s₁ ⊗ t₁` and `u₂` occurs in `s₂ ⊗ t₂`. -/
abbrev prodRules (N₁ : S₁ → S₁ → S₁ → Prop) (N₂ : S₂ → S₂ → S₂ → Prop) :
    S₁ × S₂ → S₁ × S₂ → S₁ × S₂ → Prop :=
  fun s t u => N₁ s.1 t.1 u.1 ∧ N₂ s.2 t.2 u.2

/-- The product of two systems of F-symbols, entrywise on pairs of labels. -/
def prodF [Mul k] (F₁ : S₁ → S₁ → S₁ → S₁ → S₁ → S₁ → k)
    (F₂ : S₂ → S₂ → S₂ → S₂ → S₂ → S₂ → k) :
    S₁ × S₂ → S₁ × S₂ → S₁ × S₂ → S₁ × S₂ → S₁ × S₂ → S₁ × S₂ → k :=
  fun s t u v x y => F₁ s.1 t.1 u.1 v.1 x.1 y.1 * F₂ s.2 t.2 u.2 v.2 x.2 y.2

/-- The product of two systems of R-symbols, entrywise on pairs of labels. -/
def prodR [Mul k] (R₁ : S₁ → S₁ → S₁ → k) (R₂ : S₂ → S₂ → S₂ → k) :
    S₁ × S₂ → S₁ × S₂ → S₁ × S₂ → k :=
  fun s t u => R₁ s.1 t.1 u.1 * R₂ s.2 t.2 u.2

/-- The product of two systems of F-symbols vanishes outside the admissible labels of the
product rules. -/
theorem Supported.prod [MulZeroClass k] {N₁ : S₁ → S₁ → S₁ → Prop} {N₂ : S₂ → S₂ → S₂ → Prop}
    {F₁ : S₁ → S₁ → S₁ → S₁ → S₁ → S₁ → k} {F₂ : S₂ → S₂ → S₂ → S₂ → S₂ → S₂ → k}
    (h₁ : Supported N₁ F₁) (h₂ : Supported N₂ F₂) :
    Supported (prodRules N₁ N₂) (prodF F₁ F₂) := by
  intro s t u v x y h
  have e1 : F₁ s.1 t.1 u.1 v.1 x.1 y.1 ≠ 0 := fun h0 => h (by simp [prodF, h0])
  have e2 : F₂ s.2 t.2 u.2 v.2 x.2 y.2 ≠ 0 := fun h0 => h (by simp [prodF, h0])
  obtain ⟨a1, a2, a3, a4⟩ := h₁ _ _ _ _ _ _ e1
  obtain ⟨b1, b2, b3, b4⟩ := h₂ _ _ _ _ _ _ e2
  exact ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩⟩

/-- The product of two solutions of the pentagon equation is a solution. -/
theorem Pentagon.prod [Fintype S₁] [Fintype S₂] [CommSemiring k]
    {F₁ : S₁ → S₁ → S₁ → S₁ → S₁ → S₁ → k} {F₂ : S₂ → S₂ → S₂ → S₂ → S₂ → S₂ → k}
    (h₁ : Pentagon F₁) (h₂ : Pentagon F₂) : Pentagon (prodF F₁ F₂) := by
  intro s t u w v x y q p
  simp only [prodF]
  rw [Fintype.sum_prod_type]
  have e := congrArg₂ (· * ·) (h₁ s.1 t.1 u.1 w.1 v.1 x.1 y.1 q.1 p.1)
    (h₂ s.2 t.2 u.2 w.2 v.2 x.2 y.2 q.2 p.2)
  simp only [Finset.sum_mul_sum] at e
  rw [mul_mul_mul_comm, mul_mul_mul_comm (F₁ x.1 u.1 w.1 v.1 y.1 q.1)] 
  rw [mul_mul_mul_comm] at e
  refine e.trans (Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_)
  ring

/-- The product of the blockwise inverses is the blockwise inverse of the product. -/
theorem IsInverse.prod [Fintype S₁] [Fintype S₂] [DecidableEq S₁] [DecidableEq S₂]
    [CommSemiring k] {N₁ : S₁ → S₁ → S₁ → Prop} {N₂ : S₂ → S₂ → S₂ → Prop}
    [∀ s t u, Decidable (N₁ s t u)] [∀ s t u, Decidable (N₂ s t u)]
    {F₁ G₁ : S₁ → S₁ → S₁ → S₁ → S₁ → S₁ → k} {F₂ G₂ : S₂ → S₂ → S₂ → S₂ → S₂ → S₂ → k}
    (h₁ : IsInverse N₁ F₁ G₁) (h₂ : IsInverse N₂ F₂ G₂) :
    IsInverse (prodRules N₁ N₂) (prodF F₁ F₂) (prodF G₁ G₂) := by
  constructor
  · intro s t u v x x'
    simp only [prodF, prodRules]
    rw [Fintype.sum_prod_type]
    have e := congrArg₂ (· * ·) (h₁.1 s.1 t.1 u.1 v.1 x.1 x'.1) (h₂.1 s.2 t.2 u.2 v.2 x.2 x'.2)
    simp only [Finset.sum_mul_sum] at e
    have e' : ∑ y₁, ∑ y₂, F₁ s.1 t.1 u.1 v.1 x.1 y₁ * F₂ s.2 t.2 u.2 v.2 x.2 y₂ *
        (G₁ s.1 t.1 u.1 v.1 y₁ x'.1 * G₂ s.2 t.2 u.2 v.2 y₂ x'.2) =
        ∑ y₁, ∑ y₂, F₁ s.1 t.1 u.1 v.1 x.1 y₁ * G₁ s.1 t.1 u.1 v.1 y₁ x'.1 *
          (F₂ s.2 t.2 u.2 v.2 x.2 y₂ * G₂ s.2 t.2 u.2 v.2 y₂ x'.2) :=
      Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by ring
    rw [e', e]
    by_cases c1 : x.1 = x'.1 ∧ N₁ s.1 t.1 x.1 ∧ N₁ x.1 u.1 v.1
    · by_cases c2 : x.2 = x'.2 ∧ N₂ s.2 t.2 x.2 ∧ N₂ x.2 u.2 v.2
      · rw [if_pos c1, if_pos c2,
          if_pos ⟨Prod.ext c1.1 c2.1, ⟨c1.2.1, c2.2.1⟩, ⟨c1.2.2, c2.2.2⟩⟩, mul_one]
      · rw [if_neg c2, mul_zero, if_neg]
        exact fun h => c2 ⟨congrArg Prod.snd h.1, h.2.1.2, h.2.2.2⟩
    · rw [if_neg c1, zero_mul, if_neg]
      exact fun h => c1 ⟨congrArg Prod.fst h.1, h.2.1.1, h.2.2.1⟩
  · intro s t u v y y'
    simp only [prodF, prodRules]
    rw [Fintype.sum_prod_type]
    have e := congrArg₂ (· * ·) (h₁.2 s.1 t.1 u.1 v.1 y.1 y'.1) (h₂.2 s.2 t.2 u.2 v.2 y.2 y'.2)
    simp only [Finset.sum_mul_sum] at e
    have e' : ∑ x₁, ∑ x₂, G₁ s.1 t.1 u.1 v.1 y.1 x₁ * G₂ s.2 t.2 u.2 v.2 y.2 x₂ *
        (F₁ s.1 t.1 u.1 v.1 x₁ y'.1 * F₂ s.2 t.2 u.2 v.2 x₂ y'.2) =
        ∑ x₁, ∑ x₂, G₁ s.1 t.1 u.1 v.1 y.1 x₁ * F₁ s.1 t.1 u.1 v.1 x₁ y'.1 *
          (G₂ s.2 t.2 u.2 v.2 y.2 x₂ * F₂ s.2 t.2 u.2 v.2 x₂ y'.2) :=
      Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [e', e]
    by_cases c1 : y.1 = y'.1 ∧ N₁ t.1 u.1 y.1 ∧ N₁ s.1 y.1 v.1
    · by_cases c2 : y.2 = y'.2 ∧ N₂ t.2 u.2 y.2 ∧ N₂ s.2 y.2 v.2
      · rw [if_pos c1, if_pos c2,
          if_pos ⟨Prod.ext c1.1 c2.1, ⟨c1.2.1, c2.2.1⟩, ⟨c1.2.2, c2.2.2⟩⟩, mul_one]
      · rw [if_neg c2, mul_zero, if_neg]
        exact fun h => c2 ⟨congrArg Prod.snd h.1, h.2.1.2, h.2.2.2⟩
    · rw [if_neg c1, zero_mul, if_neg]
      exact fun h => c1 ⟨congrArg Prod.fst h.1, h.2.1.1, h.2.2.1⟩

/-- The product of two normalised systems of F-symbols is normalised at the pair of unit
labels. -/
theorem Normalized.prod [MulOneClass k] {N₁ : S₁ → S₁ → S₁ → Prop} {N₂ : S₂ → S₂ → S₂ → Prop}
    {e₁ : S₁} {e₂ : S₂} {F₁ : S₁ → S₁ → S₁ → S₁ → S₁ → S₁ → k}
    {F₂ : S₂ → S₂ → S₂ → S₂ → S₂ → S₂ → k} (h₁ : Normalized N₁ e₁ F₁)
    (h₂ : Normalized N₂ e₂ F₂) : Normalized (prodRules N₁ N₂) (e₁, e₂) (prodF F₁ F₂) := by
  intro s t v h
  simp only [prodF]
  rw [h₁ s.1 t.1 v.1 h.1, h₂ s.2 t.2 v.2 h.2, mul_one]

/-- The product of two solutions of the hexagon equation is a solution, for the product of the
F-symbols. -/
theorem HexagonForward.prod [Fintype S₁] [Fintype S₂] [CommSemiring k]
    {F₁ : S₁ → S₁ → S₁ → S₁ → S₁ → S₁ → k} {F₂ : S₂ → S₂ → S₂ → S₂ → S₂ → S₂ → k}
    {R₁ : S₁ → S₁ → S₁ → k} {R₂ : S₂ → S₂ → S₂ → k} (h₁ : HexagonForward F₁ R₁)
    (h₂ : HexagonForward F₂ R₂) : HexagonForward (prodF F₁ F₂) (prodR R₁ R₂) := by
  intro s t u v x z
  simp only [prodF, prodR]
  rw [Fintype.sum_prod_type]
  have e := congrArg₂ (· * ·) (h₁ s.1 t.1 u.1 v.1 x.1 z.1) (h₂ s.2 t.2 u.2 v.2 x.2 z.2)
  simp only [Finset.sum_mul_sum] at e
  have e' : ∑ y₁, ∑ y₂, F₁ s.1 t.1 u.1 v.1 x.1 y₁ * F₂ s.2 t.2 u.2 v.2 x.2 y₂ *
      (R₁ s.1 y₁ v.1 * R₂ s.2 y₂ v.2) * (F₁ t.1 u.1 s.1 v.1 y₁ z.1 * F₂ t.2 u.2 s.2 v.2 y₂ z.2) =
      ∑ y₁, ∑ y₂, F₁ s.1 t.1 u.1 v.1 x.1 y₁ * R₁ s.1 y₁ v.1 * F₁ t.1 u.1 s.1 v.1 y₁ z.1 *
        (F₂ s.2 t.2 u.2 v.2 x.2 y₂ * R₂ s.2 y₂ v.2 * F₂ t.2 u.2 s.2 v.2 y₂ z.2) :=
    Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by ring
  rw [e', e]
  ring

/-- The product of two pairs of mutually inverse systems of R-symbols is such a pair. -/
theorem IsInverseBraiding.prod [CommMonoidWithZero k] {N₁ : S₁ → S₁ → S₁ → Prop}
    {N₂ : S₂ → S₂ → S₂ → Prop} [∀ s t u, Decidable (N₁ s t u)] [∀ s t u, Decidable (N₂ s t u)]
    {R₁ R₁' : S₁ → S₁ → S₁ → k} {R₂ R₂' : S₂ → S₂ → S₂ → k} (h₁ : IsInverseBraiding N₁ R₁ R₁')
    (h₂ : IsInverseBraiding N₂ R₂ R₂') :
    IsInverseBraiding (prodRules N₁ N₂) (prodR R₁ R₂) (prodR R₁' R₂') := by
  intro s t u
  simp only [prodR, prodRules]
  rw [mul_mul_mul_comm, h₁ s.1 t.1 u.1, h₂ s.2 t.2 u.2]
  by_cases c1 : N₁ s.1 t.1 u.1
  · by_cases c2 : N₂ s.2 t.2 u.2
    · rw [if_pos c1, if_pos c2, if_pos ⟨c1, c2⟩, mul_one]
    · rw [if_neg c2, mul_zero, if_neg fun h => c2 h.2]
  · rw [if_neg c1, zero_mul, if_neg fun h => c1 h.1]

end FSymbol

namespace FusionMat

open FSymbol

variable {k : Type*} [CommRing k] {S₁ S₂ : Type*} [Fintype S₁] [DecidableEq S₁] [Fintype S₂]
  [DecidableEq S₂] {N₁ : S₁ → S₁ → S₁ → Prop} {N₂ : S₂ → S₂ → S₂ → Prop}
  [∀ s t u, Decidable (N₁ s t u)] [∀ s t u, Decidable (N₂ s t u)]
  {F₁ G₁ : S₁ → S₁ → S₁ → S₁ → S₁ → S₁ → k} {F₂ G₂ : S₂ → S₂ → S₂ → S₂ → S₂ → S₂ → k}
  {e₁ : S₁} {e₂ : S₂}

/-- The product of two coherent systems of fusion data is coherent: it defines a monoidal
structure on the matrix model with labels the pairs of labels. -/
theorem Coherent.prod (h₁ : Coherent N₁ F₁ G₁ e₁) (h₂ : Coherent N₂ F₂ G₂ e₂) :
    Coherent (prodRules N₁ N₂) (prodF F₁ F₂) (prodF G₁ G₂) (e₁, e₂) :=
  ⟨h₁.1.prod h₂.1, h₁.2.1.prod h₂.2.1, h₁.2.2.1.prod h₂.2.2.1, h₁.2.2.2.1.prod h₂.2.2.2.1,
    fun s u => ⟨fun h => Prod.ext ((h₁.2.2.2.2.1 s.1 u.1).1 h.1) ((h₂.2.2.2.2.1 s.2 u.2).1 h.2),
      fun h => ⟨(h₁.2.2.2.2.1 s.1 u.1).2 (congrArg Prod.fst h),
        (h₂.2.2.2.2.1 s.2 u.2).2 (congrArg Prod.snd h)⟩⟩,
    fun s u => ⟨fun h => Prod.ext ((h₁.2.2.2.2.2 s.1 u.1).1 h.1) ((h₂.2.2.2.2.2 s.2 u.2).1 h.2),
      fun h => ⟨(h₁.2.2.2.2.2 s.1 u.1).2 (congrArg Prod.fst h),
        (h₂.2.2.2.2.2 s.2 u.2).2 (congrArg Prod.snd h)⟩⟩⟩

omit [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]
  [∀ s t u, Decidable (N₁ s t u)] [∀ s t u, Decidable (N₂ s t u)] in
/-- The product of two symmetric systems of fusion rules is symmetric. -/
theorem SymmFusion.prod (h₁ : SymmFusion N₁) (h₂ : SymmFusion N₂) :
    SymmFusion (prodRules N₁ N₂) :=
  fun s t u h => ⟨h₁ s.1 t.1 u.1 h.1, h₂ s.2 t.2 u.2 h.2⟩

end FusionMat
