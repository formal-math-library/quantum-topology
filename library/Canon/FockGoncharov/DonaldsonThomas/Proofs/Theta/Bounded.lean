import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Run
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Spanning
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Weight
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The basis of theta functions of the upper cluster algebra with principal coefficients

With a Donaldson–Thomas transformation of the exchangeable block the theta functions are Laurent
polynomials in every seed and span the regular functions: in the seed where the transformation
ends the least exponents of the initial coefficients give a weight that bounds the degrees of an
expansion.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_basis_frozenAPrinUpperAlgebra`: the basis.
-/

open Cluster Matrix Finset MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

attribute [local instance 2000] OreLocalization.instAlgebra Field.toCommRing

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J} {η : Matrix J J ℤ}

/-- **The theta functions form a basis of the upper cluster algebra with principal coefficients
when the exchangeable block has a Donaldson–Thomas transformation.** -/
theorem exists_basis_frozenAPrinUpperAlgebra (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hdt : HasClusterDTTransformation (η.submatrix (Subtype.val : ex → J) Subtype.val)) :
    ∃ b : Module.Basis (J ⊕ J → ℤ) ℚ ↥(frozenAPrinUpperAlgebra η ex ℚ),
      ∀ g, (b g : FractionRing (MvPolynomial (J ⊕ J) ℚ)) = thetaElement η ex (fun s =>
        algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s)) g := by
  set z₀ := fun s : J ⊕ J =>
    algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s)
  have hfin := hasFiniteThetas_of_dt hη hdt
  obtain ⟨ks, π, hks⟩ := hdt
  set η' := (ks.map Subtype.val).foldl (matrixMutation id) η
  have hη' : ∀ i ∈ ex, ∀ j, η' i j = -η' j i := foldl_matrixMutation_skew_of_mem ks hη
  have hfin' : HasFiniteThetas η' ex := hasFiniteThetas_foldl hη ks hfin
  have hz₀ : LinearIndependent ℚ fun r : J ⊕ J → ℤ => ∏ s, z₀ s ^ r s :=
    linearIndependent_prod_zpow (F := ℚ) (coordinates_principalARun_X ℚ hη []).1
  have hmem := thetaElement_mem_frozenAPrinUpperAlgebra hη hfin
  set τ := thetaRun η (ks.map Subtype.val)
  have hrun : ∀ g, thetaElement η ex z₀ g =
      thetaElement η' ex (principalARun η (ks.map Subtype.val) z₀) (τ g) :=
    thetaElement_run ks hη hfin (coordinates_principalARun_X ℚ hη []).1
      (coordinates_principalARun_X ℚ hη []).2
  obtain ⟨v, hv, hw⟩ := exists_weight hη hks
  have hval : ∀ g (j : ex) u, HasTropicalValue (Sum.inr j.1)
      (thetaElement η' ex (principalARun η (ks.map Subtype.val) z₀) g) u →
      u ≤ ∑ s, g s * v j s := fun _ j _ =>
    le_of_hasTropicalValue_thetaElement hη' hfin' (hv j)
  have hex : ∀ f ∈ frozenAPrinUpperAlgebra η ex ℚ, ∃ P P', monomialSum z₀ P = f ∧
      ∀ q, expansionCoeff η' ex P' (τ q) = expansionCoeff η ex P q := fun f hf => by
    obtain ⟨P, hP⟩ := (mem_frozenAPrinUpperAlgebra_iff hη).1 hf []
    obtain ⟨P', hP'⟩ := (mem_frozenAPrinUpperAlgebra_iff hη).1 hf ks
    exact ⟨P, P', hP, expansionCoeff_run hη hfin hf ks hP hP'⟩
  let w : (J ⊕ J → ℤ) →+ ℤ :=
    { toFun := fun r => ∑ j, ∑ s, r s * v j s
      map_zero' := by simp
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib] }
  have hle : ∀ q, coefficientDegree ex q ≤ w (τ q) := fun q =>
    (Finset.sum_coe_sort ex fun i => q (.inr i)).symm.trans_le <| Finset.sum_le_sum fun j _ =>
      hval (τ q) j _ (hrun q ▸ hasTropicalValue_thetaElement_X hη hfin q j.1)
  have hli : LinearIndependent ℚ fun g => (⟨thetaElement η ex z₀ g, hmem g⟩ :
      frozenAPrinUpperAlgebra η ex ℚ) :=
    LinearIndependent.of_comp (frozenAPrinUpperAlgebra η ex ℚ).val.toLinearMap
      (linearIndependent_thetaElement hη hfin hz₀)
  refine ⟨Module.Basis.mk hli fun f _ => ?_, fun g => by rw [Module.Basis.mk_apply]⟩
  obtain ⟨P, P', hP, hα⟩ := hex f f.2
  obtain ⟨h, hh⟩ :=
    exists_thetaCombination_eq hη hfin hη' hfin' τ w (fun ν => (hw ν).le) hle hα
  rw [Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨h, Subtype.ext ?_⟩
  rw [← hP, ← hh, monomialSum_thetaCombination hfin, Finsupp.linearCombination_apply]
  simp [Finsupp.sum]

end

end GarsideBaxter.DonaldsonThomas
