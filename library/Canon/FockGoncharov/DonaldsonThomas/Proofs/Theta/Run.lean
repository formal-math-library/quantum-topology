import Canon.FockGoncharov.DonaldsonThomas.Proofs.Theta.Adjacent
import Canon.GarsideBaxter.FrozenUpperAlgebras
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalChart

/-!
# Theta functions along runs of mutations

Along a run of mutations at exchangeable indices of rational coordinates of `A_prin` a theta
function stays the same element, with the label changed by the run.  The regular functions on
`A_prin` are those that are combinations of monomials in every seed; so the theta functions are
regular, and the expansions of a regular function in them agree in all seeds.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.thetaRun`: the change of labels along a run.

## Main statements

* `GarsideBaxter.DonaldsonThomas.thetaElement_run`: one element in every seed.
* `GarsideBaxter.DonaldsonThomas.mem_frozenAPrinUpperAlgebra_iff`: regular functions as Laurent
  polynomials in every seed.
* `GarsideBaxter.DonaldsonThomas.expansionCoeff_run`: one expansion in every seed.
-/

open Cluster MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {ex : Finset J}

/-- The change of labels of theta functions along a run of mutations. -/
def thetaRun : Matrix J J ℤ → List J → (J ⊕ J → ℤ) → J ⊕ J → ℤ
  | _, [], g => g
  | η, k :: ks, g => thetaRun (matrixMutation id η k) ks (thetaMutation η k g)

/-- The change of labels along a run is a bijection. -/
theorem thetaRun_bijective (ks : List ex) :
    ∀ {η : Matrix J J ℤ}, (∀ i ∈ ex, ∀ j, η i j = -η j i) →
      Function.Bijective (thetaRun η (ks.map Subtype.val)) := by
  induction ks with
  | nil => exact fun _ => Function.bijective_id
  | cons k ks ih =>
    intro η hη
    exact (ih (matrixMutation_skew_of_mem hη k)).comp
      (thetaMutationEquiv (η := η) (k := k.1) (apply_self_eq_zero_of_mem hη k)).bijective

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- **One element in every seed.** -/
theorem thetaElement_run (ks : List ex) :
    ∀ {η : Matrix J J ℤ}, (∀ i ∈ ex, ∀ j, η i j = -η j i) → HasFiniteThetas η ex →
      ∀ {z : J ⊕ J → F}, AlgebraicIndependent ℚ z →
        IntermediateField.adjoin ℚ (Set.range z) = ⊤ →
        ∀ g, thetaElement η ex z g =
          thetaElement ((ks.map Subtype.val).foldl (matrixMutation id) η) ex
            (principalARun η (ks.map Subtype.val) z) (thetaRun η (ks.map Subtype.val) g) := by
  induction ks with
  | nil => exact fun _ _ _ _ _ _ => rfl
  | cons k ks ih =>
    intro η hη hfin z hz hzt g
    have h := coordinates_principalAMutation (apply_self_eq_zero_of_mem hη k) hz hzt
    have hfin' := hasFiniteThetas_mutation hη k hfin
    rw [thetaElement_mutation hη k hfin' hz.ne_zero (h.1.ne_zero _) g]
    exact ih (matrixMutation_skew_of_mem hη k) hfin' h.1 h.2 _

/-- An element that is a Laurent polynomial in every seed has one expansion in all of them. -/
theorem expansionCoeff_principalARun (ks : List ex) :
    ∀ {η : Matrix J J ℤ}, (∀ i ∈ ex, ∀ j, η i j = -η j i) → HasFiniteThetas η ex →
      ∀ {z : J ⊕ J → F}, AlgebraicIndependent ℚ z →
        IntermediateField.adjoin ℚ (Set.range z) = ⊤ →
        ∀ {f : F}, (∀ ls : List ex,
            ∃ P, monomialSum (principalARun η (ls.map Subtype.val) z) P = f) →
          ∀ {P P' : (J ⊕ J → ℤ) →₀ ℚ}, monomialSum z P = f →
            monomialSum (principalARun η (ks.map Subtype.val) z) P' = f →
              ∀ q, expansionCoeff ((ks.map Subtype.val).foldl (matrixMutation id) η) ex P'
                  (thetaRun η (ks.map Subtype.val) q) = expansionCoeff η ex P q := by
  induction ks with
  | nil =>
    intro η _ _ z hz _ f _ P P' hP hP' q
    rw [(linearIndependent_prod_zpow hz).finsuppLinearCombination_injective
      (hP'.trans hP.symm)]
    rfl
  | cons k ks ih =>
    intro η hη hfin z hz hzt f hf P P' hP hP' q
    have h := coordinates_principalAMutation (apply_self_eq_zero_of_mem hη k) hz hzt
    obtain ⟨P₁, hP₁⟩ := hf [k]
    rw [← expansionCoeff_mutation hη hfin k (linearIndependent_prod_zpow hz)
      (linearIndependent_prod_zpow h.1) (hP.trans hP₁.symm) q]
    exact ih (matrixMutation_skew_of_mem hη k) (hasFiniteThetas_mutation hη k hfin) h.1 h.2
      (fun ls => hf (k :: ls)) hP₁ hP' _

section Variables

attribute [local instance 2000] OreLocalization.instAlgebra Field.toCommRing

variable {η : Matrix J J ℤ}

/-- **A function on `A_prin` is regular if and only if it is a Laurent polynomial in every
seed.** -/
theorem mem_frozenAPrinUpperAlgebra_iff (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    {f : FractionRing (MvPolynomial (J ⊕ J) ℚ)} :
    f ∈ frozenAPrinUpperAlgebra η ex ℚ ↔
      ∀ ks : List ex, ∃ P, monomialSum (principalARun η (ks.map Subtype.val) fun s =>
        algebraMap (MvPolynomial (J ⊕ J) ℚ) (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s)) P
          = f := by
  rw [frozenAPrinUpperAlgebra, Algebra.mem_iInf]
  refine forall_congr' fun ks => ?_
  rw [← Subalgebra.mem_toSubmodule, adjoin_toSubmodule_eq_span_prod_zpow
    (coordinates_principalARun_X ℚ hη ks).1.ne_zero, Finsupp.mem_span_range_iff_exists_finsupp]
  rfl

/-- **The theta functions of a seed are regular.** -/
theorem thetaElement_mem_frozenAPrinUpperAlgebra (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i)
    (hfin : HasFiniteThetas η ex) (g : J ⊕ J → ℤ) :
    thetaElement η ex (fun s => algebraMap (MvPolynomial (J ⊕ J) ℚ)
      (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s)) g ∈ frozenAPrinUpperAlgebra η ex ℚ := by
  refine (mem_frozenAPrinUpperAlgebra_iff hη).2 fun ks =>
    ⟨thetaPoly ((ks.map Subtype.val).foldl (matrixMutation id) η) ex
      (thetaRun η (ks.map Subtype.val) g), ?_⟩
  rw [monomialSum_thetaPoly (hasFiniteThetas_foldl hη ks hfin)]
  exact (thetaElement_run ks hη hfin (coordinates_principalARun_X ℚ hη []).1
    (coordinates_principalARun_X ℚ hη []).2 g).symm

/-- **One expansion in every seed.** -/
theorem expansionCoeff_run (hη : ∀ i ∈ ex, ∀ j, η i j = -η j i) (hfin : HasFiniteThetas η ex)
    {f : FractionRing (MvPolynomial (J ⊕ J) ℚ)} (hf : f ∈ frozenAPrinUpperAlgebra η ex ℚ)
    (ks : List ex) {P P' : (J ⊕ J → ℤ) →₀ ℚ}
    (hP : monomialSum (fun s => algebraMap (MvPolynomial (J ⊕ J) ℚ)
      (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s)) P = f)
    (hP' : monomialSum (principalARun η (ks.map Subtype.val) fun s =>
      algebraMap (MvPolynomial (J ⊕ J) ℚ)
        (FractionRing (MvPolynomial (J ⊕ J) ℚ)) (X s)) P' = f) (q : J ⊕ J → ℤ) :
    expansionCoeff ((ks.map Subtype.val).foldl (matrixMutation id) η) ex P'
      (thetaRun η (ks.map Subtype.val) q) = expansionCoeff η ex P q :=
  expansionCoeff_principalARun ks hη hfin (coordinates_principalARun_X ℚ hη []).1
    (coordinates_principalARun_X ℚ hη []).2 ((mem_frozenAPrinUpperAlgebra_iff hη).1 hf) hP hP' q

end Variables

end

end GarsideBaxter.DonaldsonThomas
