/-
The lattice algebra of a simple graph with characters as labels is not zero.
-/
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.CharModel

/-!
# Lattice algebras with characters as labels

For characters as labels the lattice algebra of a simple ciliated graph with finitely many links acts
by the operators `gaugeOp` and `linkOp`. So for every R-matrix the gauge transformations are a
subalgebra and the generators of one link are linearly independent.

## Main results

* `ComplementaryLemmas.LatticeGauge.charModel`: the representation.
* `ComplementaryLemmas.LatticeGauge.gauge_injective`, `ComplementaryLemmas.LatticeGauge.linearIndependent_link`.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra Combinatorics

noncomputable section

namespace ComplementaryLemmas.LatticeGauge

variable {A ι S L : Type*} [Ring A] [HopfAlgebra ℂ A] [AddCommGroup ι] [LinearOrder L] [Fintype L]
  [Fintype S] [DecidableEq S] (Γ : CiliatedLinkGraph S L)
  (hΓ : (∀ i, Γ.target (Γ.reverse i) ≠ Γ.target i) ∧
    Function.Injective fun i => (Γ.target (Γ.reverse i), Γ.target i))
  (R : {R : A ⊗[ℂ] A // IsUniversalRMatrix ℂ R}) (χ : ι → A →ₐ[ℂ] ℂ)
  (hχ : ∀ I J, χ (I + J) = charMul (χ I) (χ J)) (hR : ∀ I J, ‖charPair (χ I) (χ J) R.1‖ = 1)

/-- The lattice algebra of a simple graph with characters as labels acts on the finitely supported
functions on the labellings of the edges with values in the gauge algebra. -/
def charModel : LatticeAlgebra Γ hΓ (charData S R χ hχ hR) →ₐ[ℂ]
    Module.End ℂ ((Edge Γ → ι) →₀ ⨂[ℂ] _ : S, A) :=
  liftChar Γ hΓ (gaugeOp Γ hχ) (linkOp Γ hχ R.2 hR) (gaugeOp_mul_linkOp Γ hχ hΓ.1 R.2 hR)
    (linkOp_mul_linkOp Γ hχ R.2 hR) (linkOp_mul_reverse Γ hχ R.2 hR)
    (fun i j h hij => linkOp_exchange_of_before Γ hχ hΓ.1 R.2 hR ⟨h, hij⟩ fun hs => by
      obtain rfl : i = j := hΓ.2 (Prod.ext hs h)
      exact @lt_irrefl _ (Γ.order (Γ.target i)).toPreorder _ hij)
    fun _ _ => linkOp_exchange_of_apart Γ hχ hΓ.1 R.2 hR

/-- The gauge transformations are a subalgebra of the lattice algebra. -/
theorem gauge_injective : Function.Injective (gauge Γ hΓ (charData S R χ hχ hR)) := by
  refine Function.Injective.of_comp (f := charModel Γ hΓ R χ hχ hR) ?_
  have h : charModel Γ hΓ R χ hχ hR ∘ gauge Γ hΓ (charData S R χ hχ hR) = gaugeOp Γ hχ :=
    funext fun ξ => liftChar_gauge ξ
  rw [h]
  exact gaugeOp_injective Γ hχ

/-- The generators of one link with different labels are linearly independent. -/
theorem linearIndependent_link (i : L) :
    LinearIndependent ℂ fun I => link Γ hΓ (charData S R χ hχ hR) i I ((), ()) := by
  have _ := nontrivial_piTensor A S
  refine LinearIndependent.of_comp (charModel Γ hΓ R χ hχ hR).toLinearMap ?_
  have h : (charModel Γ hΓ R χ hχ hR).toLinearMap ∘
      (fun I => link Γ hΓ (charData S R χ hχ hR) i I ((), ())) = linkOp Γ hχ R.2 hR i :=
    funext fun I => liftChar_link i I ((), ())
  rw [h]
  exact linearIndependent_linkOp Γ hχ R.2 hR i

end ComplementaryLemmas.LatticeGauge
