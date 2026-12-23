import Canon.AlgebraicTopology.Operad.SymmetricSequence
import Canon.AlgebraicTopology.Operad.SymmetricSequence.Sanity

open CategoryTheory SigmaObject SigmaObject.Sanity

namespace HT.Witnesses.AlgebraicTopology.Operad.SymmetricSequence

/-- The Σ-object of the unbased endomorphism operad `E_ℝ`: `E_ℝ[n] = map(ℝⁿ, ℝ)` with the
compact-open topology and `(fσ)(y) = f(σy)` (Rezk, §11.3: every operad is a Σ-object). -/
noncomputable def endRealSeq : SigmaObject.{0} := (UnreducedOperad.End ℝ).toSigmaObject

/-- The Σ-object of the associative operad `M`, `M[n] = Σₙ` (discrete, free action). -/
def assocSeq : SigmaObject.{0} := Operad.associative.toUnreducedOperad.toSigmaObject

/-- The map of Σ-objects `M → E_ℝ` sending every `σ ∈ Σₙ` to the `n`-fold product
`(y₀, …, yₙ₋₁) ↦ ∏ᵢ yᵢ`; it is equivariant because the product is symmetric. -/
noncomputable def assocToEndRealSeq : SigmaObject.Hom assocSeq endRealSeq where
  app n := ⟨fun _ ↦ (⟨fun y ↦ ∏ i, y i, by fun_prop⟩ : C(Fin n → ℝ, ℝ)), continuous_const⟩
  map_relabel e _ := ContinuousMap.ext fun y ↦ (Equiv.prod_comp e y).symm

/-- The map `assocToEndRealSeq` is not trivial: on binary operations it is the product,
`2 · 3 = 6`. -/
theorem assocToEndRealSeq_app_two (σ : assocSeq.obj 2) :
    (show C(Fin 2 → ℝ, ℝ) from assocToEndRealSeq.app 2 σ) ![2, 3] = 6 := by
  change ∏ i, (![2, 3] : Fin 2 → ℝ) i = 6
  rw [Fin.prod_univ_two]; norm_num

/-- The `∘`-monoid `(Bool, ∧)` on `n ↦ Bool`, `η = t`, `γ(c; d₁, …, dₖ) = c ∧ d₁ ∧ ⋯ ∧ dₖ`, as an
object of the category of `∘`-monoids. -/
def andMonoidObj : CompMonoidCat.{0} := ⟨constSeq Bool, andMonoid⟩

/-- The map of `∘`-monoids `Comm → (Bool, ∧)` sending the point of every arity to `t`. -/
def commToAnd : CompMonoid.Hom commMonoid andMonoid where
  hom := constMap true
  one_hom := rfl
  mul_hom := Hom.ext <| funext fun _ ↦ ContinuousMap.ext fun x ↦ by
    induction x using Quot.ind
    change true = (true && allTrue fun _ ↦ true)
    simp only [allTrue, implies_true, decide_true, Bool.and_self]

end HT.Witnesses.AlgebraicTopology.Operad.SymmetricSequence

