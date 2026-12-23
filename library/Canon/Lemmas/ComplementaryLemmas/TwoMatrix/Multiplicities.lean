import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.BlockSum
import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.DividedDifference

/-!
# The Schwinger–Dyson equation for divided differences

* `box`: the multiplicities up to a bound.
* `weight`: the product of the factors of all blocks.
* `multDifference_equation`: the equation for the sum over all multiplicities.
-/

open MvPolynomial Finset Matrix

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

open RandomMatrix

section box

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multiplicities up to `N`. -/
def box (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range (N + 1)

/-- The sum over one multiplicity. -/
theorem sum_box {M : Type*} [AddCommMonoid M] (N : ℕ) (a : ι) (F : (ι → ℕ) → M) :
    ∑ κ ∈ box ι N, F κ =
      ∑ κ ∈ box ι N with κ a = 0, ∑ k ∈ range (N + 1), F (Function.update κ a k) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun κ => (Function.update κ a 0, κ a))
    (fun x => Function.update x.1 a x.2) ?_ ?_ ?_ ?_ ?_
  · intro κ h
    simp only [box, Fintype.mem_piFinset, mem_product, mem_filter, mem_range] at h ⊢
    refine ⟨⟨fun i => ?_, Function.update_self _ _ _⟩, h a⟩
    by_cases hi : i = a
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact h i
  · rintro ⟨κ, k⟩ h
    simp only [box, Fintype.mem_piFinset, mem_product, mem_filter, mem_range] at h ⊢
    intro i
    by_cases hi : i = a
    · subst hi; simpa using h.2
    · rw [Function.update_of_ne hi]; exact h.1.1 i
  · intro κ _
    simp
  · rintro ⟨κ, k⟩ h
    simp only [box, mem_product, mem_filter] at h
    simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
    rw [← h.1.2, Function.update_eq_self]
  · intro κ _
    simp

/-- The sum over one multiplicity in each of two arguments. -/
theorem sum_box_sum_box {M : Type*} [AddCommMonoid M] (N : ℕ) (a : ι)
    (F : (ι → ℕ) → (ι → ℕ) → M) :
    ∑ κ ∈ box ι N, ∑ μ ∈ box ι N, F κ μ = ∑ κ ∈ box ι N with κ a = 0, ∑ μ ∈ box ι N with μ a = 0,
      ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
        F (Function.update κ a k) (Function.update μ a l) := by
  rw [sum_box N a]
  refine sum_congr rfl fun κ _ => ?_
  rw [sum_congr rfl fun k _ => sum_box N a _, Finset.sum_comm]

/-- An outer sum moved inside two others. -/
theorem sum_sum_sum_comm {α β γ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (u : Finset γ) (F : α → β → γ → M) :
    ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, F i j k = ∑ j ∈ t, ∑ k ∈ u, ∑ i ∈ s, F i j k := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => Finset.sum_comm

end box

section model

variable {m : TwoMatrixModel}

/-- `(-T/n)^|S| Π_{i ∈ S} Tr A_i^(κ_i - 1) B_i^(μ_i - 1)` if `S` is the support of `κ` and of `μ`,
and `0` if the supports differ. -/
def weight (s : Bool) (κ μ : Fin m.d → ℕ) : PowerSeries (MvPolynomial m.Var ℂ) :=
  ∏ i, blockFactor s i (κ i) (μ i)

/-- The factor of one block. -/
theorem weight_update (s : Bool) (a : Fin m.d) (κ μ : Fin m.d → ℕ) (k l : ℕ) :
    weight s (Function.update κ a k) (Function.update μ a l) =
      blockFactor s a k l * ∏ i ∈ univ.erase a, blockFactor s i (κ i) (μ i) := by
  rw [weight, ← mul_prod_erase _ _ (mem_univ a), Function.update_self, Function.update_self]
  exact congrArg _ (prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (ne_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hi)])

/-- The factor of another block does not contain the entries of the block `a`. -/
theorem coeffDerivation_blockFactor (s : Bool) {a i : Fin m.d} (hi : i ≠ a) (k l : ℕ)
    (p q : Fin (m.filling a)) : coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))
      (blockFactor s i k l) = 0 := by
  have h1 (t : Bool) (k : ℕ) :
      (m.entryMatrix t i ^ k).map (pderiv (⟨a, s, p, q⟩ : m.Var)) = 0 := by
    rw [map_derivation_pow, map_pderiv_entryMatrix_of_ne m (.inl hi)]
    simp
  have h2 (k l : ℕ) : pderiv (⟨a, s, p, q⟩ : m.Var)
      (m.entryMatrix s i ^ k * m.entryMatrix (!s) i ^ l).trace = 0 := by
    rw [AddMonoidHom.map_trace, map_derivation_mul, h1, h1, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, trace_zero]
  match k, l with
  | 0, 0 => exact Derivation.map_one_eq_zero _
  | k + 1, l + 1 =>
    rw [blockFactor, Derivation.map_smul, coeffDerivation_X_pow_mul, smul_zero]
    rw [coeffDerivation_scale, h2, map_zero, mul_zero]
  | k + 1, 0 => exact map_zero _
  | 0, l + 1 => exact map_zero _

/-- The factors of the other blocks do not contain the entries of the block `a`. -/
theorem coeffDerivation_prod_blockFactor (s : Bool) (a : Fin m.d) (κ μ : Fin m.d → ℕ)
    (p q : Fin (m.filling a)) : coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var))
      (∏ i ∈ univ.erase a, blockFactor s i (κ i) (μ i)) = 0 := by
  rw [derivation_prod]
  exact sum_eq_zero fun i hi => by
    rw [coeffDerivation_blockFactor s (ne_of_mem_erase hi), zero_mul]

/-- **The equation of the point `a`.** -/
theorem pointPart_equation (N : ℕ) (s : Bool) (a : Fin m.d) (f : PowerSeries ℂ)
    {G G' : (Fin m.d → ℕ) → ℂ} (hG : ∀ μ l, G' (Function.update μ a (l + 1)) =
      saddle m (!s) a * G (Function.update μ a (l + 1)) + G (Function.update μ a l)) :
    ∑ κ ∈ box _ N, ∑ μ ∈ box _ N, pointPart (saddle m s) a (potential m s a * f) κ * G μ *
        average m N (1 * weight s κ μ) -
      ∑ κ ∈ box _ N, ∑ μ ∈ box _ N, pointPart (saddle m s) a f κ * G' μ *
        average m N (1 * weight s κ μ) =
      ∑ b, ∑ i ∈ range (N + 1), ∑ κ ∈ box _ N, ∑ μ ∈ box _ N,
        pointPart (saddle m s) a f (κ + Pi.single b (i + 1)) * G μ *
          average m N (traceFactor s b i * weight s κ μ) := by
  rw [← add_sum_erase _ _ (mem_univ a)]
  have h1 : ∀ b ∈ univ.erase a, ∑ i ∈ range (N + 1), ∑ κ ∈ box _ N, ∑ μ ∈ box _ N,
        pointPart (saddle m s) a f (κ + Pi.single b (i + 1)) * G μ *
          average m N (traceFactor s b i * weight s κ μ) =
      ∑ κ ∈ box _ N with κ a = 0, ∑ μ ∈ box _ N with μ a = 0, ∑ i ∈ range (N + 1),
        ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), (if k = 0 then 0 else PowerSeries.coeff (k - 1)
          ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (i + 1) *
            (f * ∏ j ∈ univ.erase a,
              (PowerSeries.C (saddle m s a - saddle m s j) + PowerSeries.X)⁻¹ ^ κ j))) *
          G (Function.update μ a l) * average m N (traceFactor s b i *
            (blockFactor s a k l * ∏ i ∈ univ.erase a, blockFactor s i (κ i) (μ i))) := by
    intro b hb
    rw [← sum_sum_sum_comm (range (N + 1))]
    simp only [sum_box_sum_box N a, weight_update,
      pointPart_update_add_of_ne _ (ne_of_mem_erase hb)]
  rw [sum_congr rfl h1]
  simp only [sum_box_sum_box N a, weight_update, pointPart_update, pointPart_update_add_self]
  rw [sum_sum_sum_comm (range (N + 1)), sum_sum_sum_comm (univ.erase a), ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun κ _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun μ _ => ?_
  simp only [mul_assoc (potential m s a)]
  exact block_equation N s a _ (hG μ) (coeffDerivation_prod_blockFactor s a κ μ)

/-- **The Schwinger–Dyson equation** for divided differences with multiplicities. -/
theorem multDifference_equation (N : ℕ) (s : Bool) (f : Fin m.d → PowerSeries ℂ)
    {G G' : (Fin m.d → ℕ) → ℂ} (hG : ∀ a μ l, G' (Function.update μ a (l + 1)) =
      saddle m (!s) a * G (Function.update μ a (l + 1)) + G (Function.update μ a l)) :
    ∑ κ ∈ box _ N, ∑ μ ∈ box _ N, multDifference (saddle m s) (fun a => potential m s a * f a) κ *
        G μ * average m N (1 * weight s κ μ) -
      ∑ κ ∈ box _ N, ∑ μ ∈ box _ N, multDifference (saddle m s) f κ * G' μ *
        average m N (1 * weight s κ μ) =
      ∑ b, ∑ i ∈ range (N + 1), ∑ κ ∈ box _ N, ∑ μ ∈ box _ N,
        multDifference (saddle m s) f (κ + Pi.single b (i + 1)) * G μ *
          average m N (traceFactor s b i * weight s κ μ) := by
  have h := sum_congr (s₁ := univ) rfl fun a (_ : a ∈ univ) =>
    pointPart_equation N s a (f a) (hG a)
  rw [sum_sub_distrib] at h
  simp only [multDifference, Finset.sum_mul]
  refine Eq.trans (congrArg₂ (· - ·) (sum_sum_sum_comm univ _ _ _).symm
    (sum_sum_sum_comm univ _ _ _).symm) (h.trans ((sum_sum_sum_comm univ _ _ _).trans ?_))
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_sum_sum_comm univ _ _ _

end model

end ComplementaryLemmas.TwoMatrix
