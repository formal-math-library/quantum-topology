/-
The regular functions on a cluster Poisson variety do not depend on the seed.
-/
import Canon.Cluster.UpperAlgebras
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PrincipalLift

/-!
# Regular functions in another seed

A cluster Poisson variety is glued from the tori of all its seeds, so its regular functions may be
read in any of them. `Cluster.xUpperAlgebra ε k` reads them in the torus of the seed with the matrix
`ε`.

## Main result

* `Checks.RegularFunctions.exists_algEquiv_map_eq`: for every sequence of mutations, the birational
  map that glues the torus of the last seed to that of the first carries the regular functions
  read in the last seed onto those read in the first.
-/

open Cluster MvPolynomial GarsideBaxter.DonaldsonThomas

namespace Checks.RegularFunctions

variable {I : Type*} {K : Type*} [Field K]

/-- The Laurent polynomials in the elements of a family. -/
abbrev laurent (F : Type*) [Field F] [Algebra F K] (y : I → K) : Subalgebra F K :=
  Algebra.adjoin F (Set.range y ∪ Set.range fun i => (y i)⁻¹)

/-- A homomorphism of fields over `F` maps the Laurent polynomials in some functions onto those in
their images. -/
theorem map_laurent {F L : Type*} [Field F] [Algebra F K] [Field L] [Algebra F L] (σ : K →ₐ[F] L)
    (y : I → K) : (laurent F y).map σ = laurent F fun i => σ (y i) := by
  rw [laurent, AlgHom.map_adjoin, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  simp only [Function.comp_def, map_inv₀]

variable [DecidableEq I]

/-- A mutation is undone by the mutation at the same index in the new seed. -/
theorem xMutationValue_xMutationValue (ε : Matrix I I ℤ) (k : I) {x : I → K} (hk : x k ≠ 0)
    (hk' : 1 + x k ≠ 0) :
    xMutationValue (matrixMutation id ε k) k (xMutationValue ε k x) = x := by
  funext i
  by_cases hi : i = k
  · simp [xMutationValue, hi]
  simp only [xMutationValue, hi, if_false, if_true, matrixMutation_of_eq id ε k i k (.inr rfl),
    Int.sign_neg, neg_neg, inv_zpow']
  rcases eq_or_ne (ε i k) 0 with h | h
  · simp [h]
  · have h1 : 1 + x k ^ (-Int.sign (ε i k)) ≠ 0 := by
      rcases lt_or_gt_of_ne h with hn | hn
      · rwa [Int.sign_eq_neg_one_of_neg hn, neg_neg, zpow_one]
      · rw [Int.sign_eq_one_of_pos hn, zpow_neg_one]
        intro h0
        exact hk' (by linear_combination x k * h0 - mul_inv_cancel₀ hk)
    rw [mul_assoc, ← zpow_add₀ h1, neg_add_cancel, zpow_zero, mul_one]

variable [Fintype I] (F : Type*) [Field F]

/-- One mutation: the gluing map of the two tori carries the regular functions read in the new seed
onto those read in the old one. -/
theorem exists_algEquiv_map_eq_mutation (ε : Matrix I I ℤ) (k : I) :
    ∃ σ : FractionRing (MvPolynomial I F) ≃ₐ[F] FractionRing (MvPolynomial I F),
      (∀ i, σ (algebraMap (MvPolynomial I F) _ (X i)) =
        xMutationValue ε k (fun j => algebraMap (MvPolynomial I F) _ (X j)) i) ∧
      (xUpperAlgebra (matrixMutation id ε k) F).map σ.toAlgHom = xUpperAlgebra ε F := by
  let x : I → FractionRing (MvPolynomial I F) := fun i => algebraMap (MvPolynomial I F) _ (X i)
  have hx : AlgebraicIndependent F x := (isTranscendenceBasis_algebraMap_X I F).1
  have hxt : IntermediateField.adjoin F (Set.range x) = ⊤ := adjoin_range_algebraMap_X I F
  obtain ⟨hy, hyt⟩ := coordinates_xMutationValue ε k hx hxt
  let σ := hy.coordEquiv hyt
  have hσ : ∀ i, σ (x i) = xMutationValue ε k x i := hy.coordEquiv_X hyt
  have hrun : ∀ ks, (laurent F (xMutationRun (matrixMutation id ε k) ks x)).map σ.toAlgHom =
      laurent F (xMutationRun ε (k :: ks) x) := fun ks => by
    rw [map_laurent]
    congr 1
    funext i
    exact (map_xMutationRun σ.toRingHom ks _ x i).trans
      (congrFun (congrArg (xMutationRun _ ks) (funext hσ)) i)
  have htwice : ∀ ks, xMutationRun ε (k :: k :: ks) x = xMutationRun ε ks x := fun ks => by
    rw [xMutationRun, xMutationRun, matrixMutation_matrixMutation,
      xMutationValue_xMutationValue ε k (hx.ne_zero k) (hx.one_add_ne_zero k)]
  refine ⟨σ, hσ, ?_⟩
  show (⨅ ks, laurent F (xMutationRun _ ks x)).map σ.toAlgHom =
    ⨅ ks, laurent F (xMutationRun ε ks x)
  rw [Algebra.map_iInf _ σ.injective]
  simp only [hrun]
  refine le_antisymm (le_iInf fun ks => ?_) (le_iInf fun ks => iInf_le _ _)
  exact (iInf_le _ (k :: ks)).trans_eq (by rw [htwice])

/-- **The regular functions do not depend on the seed in which they are read.** For a sequence of
mutations let `σ` be the birational map that glues the torus of the last seed to that of the first,
so that `σ (X i)` is the coordinate `i` of the last seed as a function on the first torus. Then `σ`
carries the regular functions read in the last seed onto those read in the first. -/
theorem exists_algEquiv_map_eq (ks : List I) : ∀ ε : Matrix I I ℤ,
    ∃ σ : FractionRing (MvPolynomial I F) ≃ₐ[F] FractionRing (MvPolynomial I F),
      (∀ i, σ (algebraMap (MvPolynomial I F) _ (X i)) =
        xMutationRun ε ks (fun j => algebraMap (MvPolynomial I F) _ (X j)) i) ∧
      (xUpperAlgebra (ks.foldl (matrixMutation id) ε) F).map σ.toAlgHom = xUpperAlgebra ε F := by
  induction ks with
  | nil => exact fun ε => ⟨AlgEquiv.refl, fun i => rfl, Subalgebra.map_id _⟩
  | cons k ks ih =>
    intro ε
    obtain ⟨σ, hσ, hσ'⟩ := exists_algEquiv_map_eq_mutation F ε k
    obtain ⟨τ, hτ, hτ'⟩ := ih (matrixMutation id ε k)
    refine ⟨τ.trans σ, fun i => ?_, ?_⟩
    · rw [AlgEquiv.trans_apply, hτ]
      exact (map_xMutationRun σ.toRingHom ks _ _ i).trans
        (congrFun (congrArg (xMutationRun _ ks) (funext hσ)) i)
    · rw [← hσ', ← hτ', Subalgebra.map_map]
      rfl

end Checks.RegularFunctions
