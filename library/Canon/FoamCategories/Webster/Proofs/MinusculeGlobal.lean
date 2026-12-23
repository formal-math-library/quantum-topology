import Canon.FoamCategories.Webster.Proofs.MinusculeMatrix
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings
import Canon.Lemmas.FloerLinks.Webster.StandardGlobalDimension
import Canon.Lemmas.FloerLinks.Webster.StandardStrata
import Canon.Lemmas.KLR.TensorProductFinite
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Finite global dimension for minuscule weights

With minuscule labels every block of `T^λ` has finite global dimension, by induction on the red
strands along the standard stratification at the last one, whose strata are products of tensor
products of blocks with one red strand fewer and blocks of one minuscule strand.

## Main statements

* `FloerLinks.Webster.hasFiniteGlobalDimension_tensorProductAlgebra`: Webster's Proposition 8.3
  for modules without grading, from the bases and the splittings of the strata.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace FloerLinks.Webster

open QuantumGroup KLR

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k}

variable (Q) in
/-- The layers along the last red strand have bases and the algebra of each stratum is a product
of tensor products of a block of the red strands before the last and a block of the last one. -/
def HasStratumSplittings : Prop :=
  ∀ (l : ℕ) (lam : Fin (l + 2) → I → ℕ) (ν : Multiset I),
    ∃ hB : HasLastRedBases Q lam ν, ∀ q, ∃ (ι : Type u) (_ : Finite ι) (ν₁ ν₂ : ι → Multiset I),
      Nonempty ((lastRedStratification Q lam hB).StratumRing q ≃+*
        ∀ x, TensorProductAlgebra Q (Fin.init lam) (ν₁ x) ⊗[k]
          TensorProductAlgebra Q (fun _ : Fin 1 => lam (Fin.last (l + 1))) (ν₂ x))

/-- A block over parameter polynomials is Noetherian. -/
theorem isNoetherianRing_tensorProductAlgebra (hQ : IsParameterPolynomials C Q) {l : ℕ}
    (lam : Fin l → I → ℕ) (ν : Multiset I) :
    IsNoetherianRing (TensorProductAlgebra Q lam ν) :=
  have := TensorProductAlgebra.finite_of_parameters hQ lam ν
  IsNoetherianRing.of_finite k _

/-- With minuscule labels every block of `T^λ` has finite global dimension on Noetherian
modules. -/
theorem hasFiniteGlobalDimension_tensorProductAlgebra (hQ : IsParameterPolynomials C Q)
    (hsplit : HasStratumSplittings Q) : ∀ (l : ℕ) (lam : Fin (l + 1) → I → ℕ),
      (∀ p, IsMinusculeWeight C fun i => (lam p i : ℤ)) →
      ∀ ν, HasFiniteGlobalDimension (TensorProductAlgebra Q lam ν) := by
  intro l
  induction l with
  | zero =>
    intro lam h ν
    obtain ⟨n, ⟨f⟩⟩ := exists_algEquiv_matrix_minuscule hQ lam (h 0) ν
    have : IsSemisimpleRing (TensorProductAlgebra Q lam ν) :=
      f.toRingEquiv.symm.isSemisimpleRing
    exact hasFiniteGlobalDimension_of_isSemisimpleRing _
  | succ l ih =>
    intro lam h ν
    obtain ⟨hB, hS⟩ := hsplit l lam ν
    have := isNoetherianRing_tensorProductAlgebra hQ lam ν
    have hfgd : ∀ q, HasFiniteGlobalDimension
        ((lastRedStratification Q lam hB).StratumRing q) := fun q => by
      obtain ⟨ι, _, ν₁, ν₂, ⟨e⟩⟩ := hS q
      refine hasFiniteGlobalDimension_of_ringEquiv e.symm (hasFiniteGlobalDimension_pi fun x => ?_)
      obtain ⟨n, ⟨f⟩⟩ := exists_algEquiv_matrix_minuscule hQ
        (fun _ : Fin 1 => lam (Fin.last (l + 1))) (h _) (ν₂ x)
      have := isNoetherianRing_tensorProductAlgebra hQ (Fin.init lam) (ν₁ x)
      exact hasFiniteGlobalDimension_tensor.{max u v, v}
        (ih (Fin.init lam) (fun p => h p.castSucc) (ν₁ x)) f
    choose d hd using hfgd
    obtain ⟨b, hb⟩ : ∃ b, ∀ q, d q ≤ b :=
      ⟨Finset.univ.sup d, fun q => Finset.le_sup (Finset.mem_univ q)⟩
    refine ⟨(lastRedStratification Q lam hB).length *
      (b + (lastRedStratification Q lam hB).length + 1), fun M _ _ _ => ?_⟩
    have h1 := hasProjectiveDimensionLT_of_stratumRings (lastRedStratification Q lam hB) b
      (fun q => projective_lastRedStandardBimodule Q lam hB q)
      (fun q N _ _ _ => by
        have := hd q N
        exact CategoryTheory.hasProjectiveDimensionLT_of_ge _ (d q + 1) (b + 1)
          (Nat.succ_le_succ (hb q))) M
    exact CategoryTheory.hasProjectiveDimensionLT_of_ge _ _ _ (Nat.le_succ _)

end FloerLinks.Webster

end
