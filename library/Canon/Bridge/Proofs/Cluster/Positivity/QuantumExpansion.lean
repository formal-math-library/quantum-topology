import Canon.Bridge.Proofs.Cluster.Positivity.Transport
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.Chamber
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Laurent

/-!
# Non-negative expansions of cluster monomials at `v = 1`

A quantum seed whose compatibility is the identity has such seeds as its mutations. If the wall
functions of its quantum diagram are non-negative at `v = 1`, its monomials with non-negative
exponents at the exchangeable indices are combinations, with coefficients non-negative at `v = 1`,
of the monomials of every seed reached by mutations: near the chamber of the other seed the
transported monomial is that expansion.

## Main statements

* `Canon.QuantumSeed.IsMutationAt.isScalarCompatible`;
* `Canon.QuantumSeed.exists_expansion_evalOne_nonneg`.
-/

noncomputable section

open scoped LaurentPolynomial
open Matrix Finset Cluster

namespace Canon.QuantumSeed

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}

section

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S S' : QuantumSeed v F ex}

/-- A mutation of a seed with scalar compatibility one has scalar compatibility one. -/
theorem IsMutationAt.isScalarCompatible {i : ex} (hm : IsMutationAt i S S')
    (h : IsScalarCompatible S.B S.Λ 1) : IsScalarCompatible S'.B S'.Λ 1 := by
  have hd : ∀ l : ex, S.compatDiag l = 1 := fun l => by
    rw [← compatCoeff_seed S l]
    exact (h.2.2 l l).trans (if_pos rfl)
  obtain rfl := hm.eq_mutate
  refine ⟨one_pos, (S.mutate i).Λ_skew, fun j l => ?_⟩
  split_ifs with hjl
  swap
  · rw [(S.mutate i).compatible.choose_spec.2, if_neg hjl]
  subst hjl
  have key : ((S.mutate i).Λ * (S.mutate i).B) (l : ι) l = Pi.single (l : ι) 1 ⬝ᵥ
      (S.mutatedMatrix i *ᵥ fun m => mutateExchangeMatrix S.B i m l) := by
    rw [single_dotProduct, one_mul]
    rfl
  rw [key, dotProduct_mutatedMatrix_mulVec]
  by_cases hl : l = i
  · subst hl
    rw [show (fun m => mutateExchangeMatrix S.B l m l) = -fun m => S.B m l from
        funext fun m => by simp [mutateExchangeMatrix_apply_col],
      exchangeMap_of_eq_zero (γ := -fun m => S.B m l) _ _ (by simp), pairing_neg_right,
      pairing_col, exchangeMap_apply_self, hd]
    simp
  · have hne : (l : ι) ≠ i := fun h => hl (Subtype.ext h)
    rw [exchangeMap_of_eq_zero (γ := Pi.single (l : ι) 1) _ _ (Pi.single_eq_of_ne hne.symm _),
      exchangeMap_mutate_col _ _ hl, pairing_add_right, pairing_smul_right, pairing_col,
      pairing_col, hd]
    simp [Pi.single_eq_of_ne hne.symm]

/-- Seeds joined by mutations are mutation equivalent. -/
theorem mutationEquivalent_of_reflTransGen
    (h : Relation.ReflTransGen (fun a b => ∃ i, IsMutationAt i a b) S S') :
    MutationEquivalent S S' := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact ih.trans _ _ _ (.rel _ _ (.inl h))

end

variable {v : ℤ[T;T⁻¹]ˣ} {F : Type*} [DivisionRing F] [Algebra ℤ[T;T⁻¹] F]
  {S U : QuantumSeed v F ex}

/-- A monomial with non-negative exponents at the exchangeable indices is a combination of the
monomials of a seed reached by mutations with coefficients that are non-negative at `v = 1`, when
the wall functions of the diagram of its seed are. -/
theorem exists_expansion_evalOne_nonneg (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsScalarCompatible S.B S.Λ 1)
    (hpos : ∀ 𝔇 : ScatteringDiagram S.B ℤ[T;T⁻¹], 𝔇.IsQuantumClusterDiagram v →
      ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y →
        ∀ N j : ℕ, j * n.degree ≤ N → 0 ≤ evalOne (PowerSeries.coeff j (𝔇.wallProductAt N y)))
    (hU : Relation.ReflTransGen (fun a b => ∃ i, IsMutationAt i a b) S U)
    {m : ι → ℤ} (hm : ∀ j ∈ ex, 0 ≤ m j) :
    ∃ L : (ι → ℤ) →₀ ℤ[T;T⁻¹], (∀ α, 0 ≤ evalOne (L α)) ∧
      S.M m = Finsupp.linearCombination ℤ[T;T⁻¹] U.M L := by
  classical
  have hφ : laurentHom (v : ℤ[T;T⁻¹]) = (qUnit : RatFunc ℚ) := by
    rw [hv, laurentHom, LaurentPolynomial.eval₂_T, zpow_one]
  have hq : Units.map laurentHom.toMonoidHom v = qUnit ^ (1 : ℤ) := by
    simpa using map_laurentHom_pow hv 1
  have hf : S.M m ∈ S.quantumUpperClusterAlgebra :=
    S.quantumClusterAlgebra_le_upper (S.M_mem_quantumClusterAlgebra m hm)
  -- the expansions along the mutations
  set P : (ex →₀ ℕ) → ℤ[T;T⁻¹] := fun n => if n = 0 then 1 else 0 with hP
  have hP0 : S.IsExpansion m P (S.M m) := by
    refine ⟨{0}, fun n hn => if_neg (by simpa using hn), ?_⟩
    simp [hP, seriesExponent, show (fun _ : ex => (0 : ℤ)) = 0 from rfl, S.M_zero]
  have hchain : Relation.ReflTransGen IsTropicalStep (S, (0 : ι → ℤ)) (U, 0) := by
    induction hU with
    | refl => exact .refl
    | @tail V W _ hW ih =>
      obtain ⟨i, hi⟩ := hW
      refine ih.tail ⟨i, hi, funext fun j => ?_⟩
      simp [tropicalExchange]
  have hexp : ∃ m' P', U.IsExpansion m' P' (S.M m) := by
    clear hchain
    induction hU with
    | refl => exact ⟨m, P, hP0⟩
    | @tail V W hV hW ih =>
      obtain ⟨i, hi⟩ := hW
      obtain ⟨m', P', h'⟩ := ih
      exact hi.exists_isExpansion laurentHom hφ h'
        ((iInf₂_le W (mutationEquivalent_of_reflTransGen (hV.tail ⟨i, hi⟩)) :
          S.quantumUpperClusterAlgebra ≤ W.laurentTorus) hf)
  obtain ⟨m', P', hP'⟩ := hexp
  obtain ⟨G, p, -, -, -, hseen⟩ := exists_isSeenThrough hφ hchain fun j _ => le_rfl
  obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries S.B S.Λ S.Λ_skew
  have hW := hseen 0 le_rfl g hg _ hf m P m' P' hP0 hP'
  have hone : laurentHom ∘ P = seriesOne := funext fun n => by
    by_cases hn : n = 0 <;> simp [hP, seriesOne, hn]
  rw [hone] at hW
  obtain ⟨𝔇, h𝔇⟩ := hS.exists_isQuantumClusterDiagram laurentHom_injective hq
  obtain ⟨s, hs, hsum⟩ := hP'
  -- the coefficients
  have hc : ∀ n, 0 ≤ evalOne (((v ^ seriesPairing U.B U.Λ n m' : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
      P' n) := by
    intro n
    set c := ((v ^ seriesPairing U.B U.Λ n m' : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * P' n with hcdef
    have e : laurentHom c = weylCoeff U.B U.Λ m' (laurentHom ∘ P')
        (m' + seriesExponent U.B n) := by
      rw [weylCoeff_apply U.seriesExponent_injective, hcdef, map_mul,
        map_units_zpow v laurentHom hφ, Function.comp_apply]
    rw [hW, Function.comp_apply] at e
    by_cases hc0 : laurentHom c = 0
    · rw [laurentHom_injective (hc0.trans (map_zero _).symm), map_zero]
    obtain ⟨ν, hν, -⟩ := exists_of_weylCoeff_ne_zero S.seriesExponent_injective (e ▸ hc0)
    obtain ⟨R, hR, hR'⟩ := hS.exists_laurentHom_eq_coeff_transportFamily hv h𝔇 (hpos 𝔇 h𝔇) hg
      (fun j : ex => hm j j.2) ((0 : ℤ) • (0 : ι → ℤ) + G p) ν
    rw [hν, weylCoeff_apply S.seriesExponent_injective, ← coeff_transportFamily, ← hR'] at e
    rwa [laurentHom_injective e]
  refine ⟨∑ n ∈ s, Finsupp.single (m' + seriesExponent U.B n)
    (((v ^ seriesPairing U.B U.Λ n m' : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * P' n), fun α => ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply, map_sum]
    refine Finset.sum_nonneg fun n _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact hc n
    · rw [map_zero]
  · rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.linearCombination_single, M_mul_M, smul_smul, mul_comm (P' n)]
    rfl

end Canon.QuantumSeed
