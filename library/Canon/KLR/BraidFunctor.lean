/-
The braiding functor of a braid, after Webster, Knot invariants and higher representation theory,
Definition 6.16.
-/
import Canon.Braid.LeftGreedy
import Canon.Braid.Perm
import Canon.KLR.TangleFunctor

/-!
# The braiding functor of a braid

A braid with Garside normal form `τ ^ p * ξ₁ * ⋯ * ξₘ` gets the composite of the `p`-th power of
the braiding functor of the longest permutation and the braiding functors of the permutations of
the factors, for a negative `p` with quasi-inverses.

## Main definitions

* `KLR.braidingFunctorBlocks B Q lam Λ w`: the functor `B_w` on all blocks at once.
* `KLR.IsBraidFunctor B Q σ lam Λ mu F`: the functor `F` is `B_σ`.
-/

universe u v w

open CategoryTheory

namespace KLR

attribute [local instance] HasDerivedCategory.standard

variable {I : Type u} [Fintype I] {k : Type v} [Field k] {D : QuantumGroup.CartanDatum I}
  {E : Type w} [AddCommGroup E] [Module ℂ E] {Rz : QuantumGroup.Realization D E}
  (B : Rz.InvariantForm) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (KLRAlgebra.IsHomogeneous D.pairing Q)] {l : ℕ}

/-- The weights of the red strands after the permutation `w`. -/
def RedWeights.perm {lam : Fin l → I → ℕ} (Λ : RedWeights Rz lam) (w : Equiv.Perm (Fin l)) :
    RedWeights Rz (lam ∘ ⇑w⁻¹) :=
  ⟨Λ.1 ∘ ⇑w⁻¹, fun a => Λ.2 (w⁻¹ a)⟩

/-- The weights of the red strands before the permutation `w`. -/
def RedWeights.unperm {lam κ : Fin l → I → ℕ} (Λ : RedWeights Rz lam) (w : Equiv.Perm (Fin l))
    (h : κ ∘ ⇑w⁻¹ = lam) : RedWeights Rz κ :=
  ⟨Λ.1 ∘ ⇑w, fun a i => by
    rw [show κ a = lam (w a) by simp [← h]]
    exact Λ.2 (w a) i⟩

/-- The braiding functor `B_w` on all blocks at once. -/
noncomputable def braidingFunctorBlocks (lam : Fin l → I → ℕ) (Λ : RedWeights Rz lam)
    (w : Equiv.Perm (Fin l)) :
    TangleFunctor.Cat D Q lam ⥤ TangleFunctor.Cat D Q (lam ∘ ⇑w⁻¹) :=
  Functor.pi fun ν => (BraidingBimodule.gradedBimodule B Q lam Λ w ν).tensor.leftDerivedMinus

/-- The functor `F` is the composite along a list of factors, the first one applied first: a
factor `(true, w)` is `B_w` and `(false, w)` is a quasi-inverse of `B_w`, the labels being
permuted at each factor. -/
def IsBraidingWordFunctor : List (Bool × Equiv.Perm (Fin l)) → (lam : Fin l → I → ℕ) →
    RedWeights Rz lam → (mu : Fin l → I → ℕ) →
    (TangleFunctor.Cat D Q lam ⥤ TangleFunctor.Cat D Q mu) → Prop
  | [], lam, _, mu, F => ∃ h : lam = mu, Nonempty (F ≅ h ▸ 𝟭 (TangleFunctor.Cat D Q lam))
  | (true, w) :: ws, lam, Λ, mu, F =>
    ∃ G, IsBraidingWordFunctor ws (lam ∘ ⇑w⁻¹) (Λ.perm w) mu G ∧
      Nonempty (F ≅ braidingFunctorBlocks B Q lam Λ w ⋙ G)
  | (false, w) :: ws, lam, Λ, mu, F =>
    ∃ (κ : Fin l → I → ℕ) (h : κ ∘ ⇑w⁻¹ = lam)
      (R : TangleFunctor.Cat D Q (κ ∘ ⇑w⁻¹) ⥤ TangleFunctor.Cat D Q κ)
      (G : TangleFunctor.Cat D Q κ ⥤ TangleFunctor.Cat D Q mu),
      Nonempty (braidingFunctorBlocks B Q κ (Λ.unperm w h) w ⋙ R ≅ 𝟭 _) ∧
        Nonempty (R ⋙ braidingFunctorBlocks B Q κ (Λ.unperm w h) w ≅ 𝟭 _) ∧
          IsBraidingWordFunctor ws κ (Λ.unperm w h) mu G ∧ Nonempty (F ≅ (h ▸ R) ⋙ G)

/-- The functor `F` is Webster's braiding functor `B_σ` of the braid `σ`, from the derived
category of the labels `lam` to that of `mu`: with `σ = τ ^ p * ξ₁ * ⋯ * ξₘ` the Garside normal
form and `w_j` the permutation of `ξ_j`, it is the composite `B_τ ^ p B_{w₁} ⋯ B_{w_m}`, the
powers for negative `p` being those of a quasi-inverse and the labels being permuted at each
factor.

Convention: pairing: an invariant form of a realization; Λ: the weights of the red strands, permuted along; composites apply the first functor first, up to iso; braids read downwards from the first letter, so w_j is the inverse of toPerm; product over blocks ν; at most one strand: identity functor.

See more: webster-knot-invariants-higher-rep p.69
See more: webster-knot-invariants-higher-rep p.69 -/
def IsBraidFunctor (σ : Braid.BraidGroup l) (lam : Fin l → I → ℕ) (Λ : RedWeights Rz lam)
    (mu : Fin l → I → ℕ)
    (F : TangleFunctor.Cat D Q lam ⥤ TangleFunctor.Cat D Q mu) : Prop :=
  (l ≤ 1 ∧ IsBraidingWordFunctor B Q [] lam Λ mu F) ∨
    ∃ (p : ℤ) (ξ : List (Braid.BraidGroup l)), Braid.IsLeftGreedyNormalForm σ p ξ ∧
      IsBraidingWordFunctor B Q
        (List.replicate p.natAbs (decide (0 ≤ p), Fin.revPerm) ++
          ξ.map fun A => (true, (Braid.BraidGroup.toPerm l A)⁻¹)) lam Λ mu F

end KLR
