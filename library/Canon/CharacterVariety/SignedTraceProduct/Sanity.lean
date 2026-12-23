import Canon.CharacterVariety.SignedTraceProduct
import Canon.CharacterVariety.LoopTraceFunction.Sanity

namespace CharacterVariety

namespace SignedTraceProductSanity

open Matrix FundamentalGroup LoopTraceFunctionSanity

variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]

/-! ### The formula -/

/-- The value of `n_Γ` at a representation `ρ` is the product of the numbers `-tr_{γ_i}(ρ)`. -/
theorem signedTraceProduct_apply (x₀ : M) {ι : Type*} [Fintype ι] (Γ : ι → C(Circle, M))
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin 2) ℂ) :
    (signedTraceProduct x₀ Γ).1 ρ = ∏ i, -loopTraceFunction x₀ (Γ i) ρ := by
  simp [signedTraceProduct, Finset.prod_apply]

/-- For the empty union the element `n_Γ` is `1`. -/
theorem signedTraceProduct_of_isEmpty (x₀ : M) {ι : Type*} [Fintype ι] [IsEmpty ι]
    (Γ : ι → C(Circle, M)) : signedTraceProduct x₀ Γ = 1 :=
  Subtype.ext (by simp [signedTraceProduct])

/-- For a single curve `γ` the element `n_Γ` is `-tr_γ`. -/
theorem signedTraceProduct_single (x₀ : M) (γ : C(Circle, M)) :
    (signedTraceProduct x₀ fun _ : Unit => γ).1 = -loopTraceFunction x₀ γ := by
  simp [signedTraceProduct]

/-- The element of a disjoint union is the product of the elements of the two parts: sending a
link to `n_Γ` turns the union of links into the product of the ring of characters. -/
theorem signedTraceProduct_sumElim (x₀ : M) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Γ : ι → C(Circle, M)) (Γ' : κ → C(Circle, M)) :
    signedTraceProduct x₀ (Sum.elim Γ Γ') = signedTraceProduct x₀ Γ * signedTraceProduct x₀ Γ' :=
  Subtype.ext (by simp [signedTraceProduct, Fintype.prod_sum_type])

/-- The element does not depend on the numbering of the curves. -/
theorem signedTraceProduct_comp_equiv (x₀ : M) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Γ : ι → C(Circle, M)) (e : κ ≃ ι) :
    signedTraceProduct x₀ (Γ ∘ e) = signedTraceProduct x₀ Γ :=
  Subtype.ext (Fintype.prod_equiv e _ _ fun _ => rfl)

/-! ### Homotopy, orientation, conjugation -/

/-- Unions of curves that are freely homotopic curve by curve give the same element: links that
are homotopic give the same element. -/
theorem signedTraceProduct_congr_homotopic (x₀ : M) {ι : Type*} [Fintype ι]
    {Γ Γ' : ι → C(Circle, M)} (h : ∀ i, (Γ i).Homotopic (Γ' i)) :
    signedTraceProduct x₀ Γ = signedTraceProduct x₀ Γ' :=
  Subtype.ext (Finset.prod_congr rfl fun i _ => by
    rw [loopTraceFunction_congr_homotopic x₀ (h i)])

/-- Running some of the curves backwards does not change the element: no orientation is used. -/
theorem signedTraceProduct_reverse (x₀ : M) {ι : Type*} [Fintype ι]
    {Γ Γ' : ι → C(Circle, M)} (h : ∀ i, (∀ z, Γ' i z = Γ i z) ∨ ∀ z, Γ' i z = Γ i z⁻¹) :
    signedTraceProduct x₀ Γ' = signedTraceProduct x₀ Γ :=
  Subtype.ext (Finset.prod_congr rfl fun i _ => by
    rcases h i with h | h
    · rw [show Γ' i = Γ i from ContinuousMap.ext h]
    · rw [loopTraceFunction_reverse x₀ h])

/-- The element is a function of the character: it takes the same value at a representation and
at its conjugate by a matrix of `SL₂(ℂ)`. -/
theorem signedTraceProduct_conj (x₀ : M) {ι : Type*} [Fintype ι] (Γ : ι → C(Circle, M))
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin 2) ℂ) (A : SpecialLinearGroup (Fin 2) ℂ) :
    (signedTraceProduct x₀ Γ).1 ((MulAut.conj A).toMonoidHom.comp ρ) =
      (signedTraceProduct x₀ Γ).1 ρ := by
  rw [signedTraceProduct_apply, signedTraceProduct_apply]
  exact Finset.prod_congr rfl fun i _ => by rw [loopTraceFunction_conj]

/-! ### Values -/

/-- A union of `n` constant curves has the value `(-2) ^ n` at every representation: a trivial
loop counts `-2`, the value of the Kauffman bracket of the unknot at `A = -1`. -/
theorem signedTraceProduct_const (x₀ : M) {ι : Type*} [Fintype ι] (c : ι → M)
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin 2) ℂ) :
    (signedTraceProduct x₀ fun i => ContinuousMap.const Circle (c i)).1 ρ =
      (-2) ^ Fintype.card ι := by
  rw [signedTraceProduct_apply]
  simp [loopTraceFunction_const, Finset.card_univ]

/-- One constant curve on the circle: the value is `-2`. -/
theorem signedTraceProduct_const_circle
    (ρ : FundamentalGroup Circle 1 →* SpecialLinearGroup (Fin 2) ℂ) :
    (signedTraceProduct (1 : Circle) fun _ : Unit => ContinuousMap.const Circle (1 : Circle)).1 ρ =
      -2 := by
  rw [signedTraceProduct_const]
  simp

/-- The empty union on the circle: the element is `1`. -/
theorem signedTraceProduct_empty_circle :
    signedTraceProduct (1 : Circle) (fun i : Fin 0 => i.elim0) = 1 :=
  signedTraceProduct_of_isEmpty _ _

/-- On the circle, at the representation that sends the generator to a matrix of trace `c`, the
curve that winds once has the value `-c`, and that curve taken twice has the value `c ^ 2`. -/
theorem signedTraceProduct_circle (c : ℂ) :
    (signedTraceProduct (1 : Circle) fun _ : Unit => Circle.zpowMap 1).1 (windingRep c) = -c ∧
      (signedTraceProduct (1 : Circle) fun _ : Fin 2 => Circle.zpowMap 1).1 (windingRep c) =
        c ^ 2 := by
  constructor
  · rw [signedTraceProduct_apply]
    simp [loopTraceFunction_circle_id]
  · rw [signedTraceProduct_apply]
    simp [loopTraceFunction_circle_id]

/-- The skein relation at `A = -1`: if the closed curves `α`, `β`, `γ`, `δ` are represented by
`a`, `b`, `a * b` and `a * b⁻¹`, then `n_γ + n_δ + n_{α ∪ β} = 0`. -/
theorem signedTraceProduct_skein {x₀ : M} {α β γ δ : C(Circle, M)} {a b : FundamentalGroup M x₀}
    (hα : RepresentsLoop a α) (hβ : RepresentsLoop b β) (hγ : RepresentsLoop (a * b) γ)
    (hδ : RepresentsLoop (a * b⁻¹) δ) :
    signedTraceProduct x₀ (fun _ : Unit => γ) + signedTraceProduct x₀ (fun _ : Unit => δ) +
      signedTraceProduct x₀ ![α, β] = 0 := by
  refine Subtype.ext ?_
  have h := loopTraceFunction_add hα hβ hγ hδ
  simp only [signedTraceProduct, Subalgebra.coe_add, Subalgebra.coe_zero, Finset.univ_unique,
    Finset.prod_singleton, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [neg_mul_neg, ← h]
  abel

end SignedTraceProductSanity

end CharacterVariety
