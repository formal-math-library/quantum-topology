/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.ThetaBases.Statements
import Canon.Cluster.ThetaBases.Proofs.MiddleAlgebra
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.RunTheta
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.ThetaChambers

/-!
# Proof of the theorem on the theta functions of global monomials

The global monomials on `A` and `X` are cluster monomials of `A_prin` at the coefficients `1` and at
the variables `1`, so one statement on the cluster monomials of `A_prin` at a point of its initial
torus gives all parts.
-/

namespace FurtherTheorems.ThetaBases

open Cluster MvPolynomial Matrix FockGoncharov

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d : ι → ℕ+} {ε : Matrix ι ι ℤ}
  {F : Type*} [Field F] {P : Set F} {y : ι ⊕ ι → F}

/-- **The cluster monomials of `A_prin`** at a point of the initial torus: finitely many broken
lines inside the chambers, and the value of the theta function. -/
theorem finite_and_exists_finsupp {k : Type*} [Field k] [CharZero k] [Algebra k F]
    {𝔇 : ScatteringDiagram (principalCoefficientMatrix
      (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d) k}
    (h : 𝔇.IsClusterDiagram (Sum.elim d d))
    (hε : ∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (hrank : IsScaledFullRank (Sum.elim d d)
      ((fromBlocks ε 1 (-1) 0).transpose.submatrix id Subtype.val :
        Matrix (ι ⊕ ι) (ex.map Function.Embedding.inl : Finset (ι ⊕ ι)) ℤ))
    (hP : IsPositivePart P) (hy : ∀ t, y t ∈ P)
    (ks : List (ex.map Function.Embedding.inl : Finset (ι ⊕ ι))) {q : ι ⊕ ι → ℤ}
    (hq : ∀ t ∈ ex.map Function.Embedding.inl,
      0 ≤ tropicalXRun (fromBlocks ε 1 (-1) 0).transpose (ks.map Subtype.val) q t) :
    (∀ (ls : List ex) (Q : ι ⊕ ι → ℝ), Q ∘ Sum.inl ∈ interior (fockGoncharovChamber ε ls) →
      Finite (MultiplierBrokenLine 𝔇 (Sum.elim d d) (dualBasisPoint (Sum.elim d d) q) Q)) ∧
    dualBasisPoint (Sum.elim d d) q ∈ 𝔇.thetaIndexSet h ∧
    ∃ θ : (ι ⊕ ι → ℤ) →₀ k,
      (∀ Q ∈ {Q ∈ interior (positiveChamber (ex.map Function.Embedding.inl)) |
        LinearIndependent ℚ Q}, (fun a => 𝔇.multiplierTheta (Sum.elim d d) Q
          (dualBasisPoint (Sum.elim d d) q) (dualBasisPoint (Sum.elim d d) a)) = θ) ∧
      (∏ t, principalARun (fromBlocks ε 1 (-1) 0) (ks.map Subtype.val) (Sum.elim y 1) (.inl t) ^
          tropicalXRun (fromBlocks ε 1 (-1) 0).transpose (ks.map Subtype.val) q t) =
        θ.sum fun a c => algebraMap k F c * ∏ t, y t ^ a t := by
  have hB := (scaledMatrix_fromBlocks ex d ε).symm
  refine ⟨fun ls Q hQ => ?_, ⟨isMultiplierExponent_dualBasisPoint _ q, fun Q hQ hli => ?_⟩, ?_⟩
  · obtain ⟨T, w, hT, hw⟩ := exists_isChamberVectors_interior hε hrank hP hy ls
    exact finite_multiplierBrokenLine_run h hB hrank hP hy ks hq hT (hw Q hQ)
  · exact finite_multiplierBrokenLine_run h hB hrank hP hy ks hq (.refl _)
      (mem_chamberCone_single.2 fun t ht => pos_of_mem_interior_positiveChamber hQ hli ht)
  · obtain ⟨θ, hθ, hsum⟩ := exists_finsupp_eq_prod_run h hB hrank hP hy ks hq
    exact ⟨θ, fun Q hQ => funext fun a => hθ Q (.of_linearIndependent hQ.2)
      (fun t ht => pos_of_mem_interior_positiveChamber hQ.1 hQ.2 ht) a, hsum.symm⟩

end

/-- **The theta functions of global monomials.**

Route: Gross, Hacking, Keel and Kontsevich's proof of their Theorem 7.5. In the positive chamber
of its own seed the series of a g-vector is one monomial (Corollary 3.9,
`Cluster.lineSum_eq_one_of_pos`). Exchanges carry it to the cluster monomial in the initial seed
(Theorem 4.9, `Cluster.IsChamberVectors.finsum_eq_prod`), and finiteness passes to the chambers of
all seeds (Proposition 7.1, `Cluster.IsChamberVectors.finite_support_lineSum_iff`). The variety
`A` is the case `t = 1`. A regular monomial on `X` is a cluster monomial on `A_prin` (Lemmas 7.8
and 7.10, `FurtherTheorems.ThetaBases.nonneg_tropicalXRun_of_mem`). Departures: broken lines that end
at a special point are deformed to a general one
(`FurtherTheorems.ThetaBases.finite_multiplierBrokenLine_of_isOpen`); theta functions over `k` are
compared with those over `ℚ` (`FurtherTheorems.ThetaBases.algebraMap_lineSum`); the diagram exists by a
weighted quantum scattering series at `v = 1` (`Cluster.exists_isClusterDiagram`). -/
theorem thetaFunction_eq_globalMonomial_proved {k : Type*} [Field k] [CharZero k] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (s : CoordinateSeed ι) (d : ι → ℕ+) (hd : ∀ i, s.d i = (d i : ℕ))
    {ex : Finset ι} (hex : ∀ i, i ∈ ex ↔ i ∉ s.frozen) (ε : Matrix ι ι ℤ)
    (hε : ∀ i j, i ∉ s.frozen ∨ j ∉ s.frozen → (ε i j : ℚ) = s.ε i j) :
    let dd : ι ⊕ ι → ℕ+ := Sum.elim d d
    let B := principalCoefficientMatrix (Matrix.of fun i (j : ex) => dualBasisPoint d (ε j) i) d
    let x : ι → FractionRing (MvPolynomial ι k) := fun i =>
      algebraMap (MvPolynomial ι k) _ (X i)
    let z : ι ⊕ ι → FractionRing (MvPolynomial (ι ⊕ ι) k) := fun i =>
      algebraMap (MvPolynomial (ι ⊕ ι) k) _ (X i)
    (∃ 𝔇 : ScatteringDiagram B k, 𝔇.IsClusterDiagram dd) ∧
    ∀ (𝔇 : ScatteringDiagram B k) (h : 𝔇.IsClusterDiagram dd),
      let FinitelyMany : (ι ⊕ ι → ℤ) → Prop := fun q => ∀ (ks : List ex) (Q : ι ⊕ ι → ℝ),
        Q ∘ Sum.inl ∈ interior (fockGoncharovChamber ε ks) →
          Finite (MultiplierBrokenLine 𝔇 dd (dualBasisPoint dd q) Q)
      let ϑ : (ι ⊕ ι → ℝ) → (ι ⊕ ι → ℤ) → (ι ⊕ ι → ℤ) → k := fun Q q a =>
        𝔇.multiplierTheta dd Q (dualBasisPoint dd q) (dualBasisPoint dd a)
      let C : Set (ι ⊕ ι → ℝ) :=
        {Q ∈ interior (positiveChamber (ex.map Function.Embedding.inl)) | LinearIndependent ℚ Q}
      (∀ q f, IsPrincipalClusterMonomial ε ex q f → FinitelyMany q ∧
        dualBasisPoint dd q ∈ 𝔇.thetaIndexSet h ∧ ∃ θ : (ι ⊕ ι → ℤ) →₀ k, (∀ Q ∈ C, ϑ Q q = θ) ∧
          f = θ.sum fun a c => algebraMap k _ c * ∏ i, z i ^ a i) ∧
      (∀ (ks : List ex) q f, IsClusterMonomial ε ks q f → FinitelyMany (Sum.elim q 0) ∧
        dualBasisPoint dd (Sum.elim q 0) ∈ 𝔇.thetaIndexSet h ∧
          ∃ θ : (ι ⊕ ι → ℤ) →₀ k, (∀ Q ∈ C, ϑ Q (Sum.elim q 0) = θ) ∧
            f = θ.sum fun a c => algebraMap k _ c * ∏ i, x i ^ a (.inl i)) ∧
      (∀ q f, IsXGlobalMonomial ε ex q f → FinitelyMany q ∧
        dualBasisPoint dd q ∈ 𝔇.thetaIndexSet h ∧ ∃ θ : (ι ⊕ ι → ℤ) →₀ k, (∀ Q ∈ C, ϑ Q q = θ) ∧
          f = θ.sum fun a c => algebraMap k _ c * ∏ i, x i ^ a (.inr i)) := by
  intro dd B x z
  have hcol := isMultipliedSkew_columns s d hd hex (E := fun i (j : ex) => ε j i) fun i j =>
    hε j i (Or.inl ((hex _).1 j.2))
  have hrank := isScaledFullRank_fromBlocks (hasMultipliers_of_dualBasisPoint hcol.1) hcol.2
  have hskew := fun i j => mul_eq_neg_mul_of_coordinateSeed s d hd hex hε i (j := j)
  have hX : ∀ (σ : Type _) (i : σ), algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))
      (X i) ∈ {z | ∃ p q : MvPolynomial σ k, (∃ a b : ℚ, 0 < a ∧ 0 < b ∧ eval 1 p = a ∧
        eval 1 q = b) ∧ z * algebraMap _ (FractionRing (MvPolynomial σ k)) q = algebraMap _ _ p} :=
    fun σ i => ⟨X i, 1, ⟨1, 1, one_pos, one_pos, by simp, by simp⟩, by simp⟩
  have hP := isPositivePart_fractionRing k ι
  refine ⟨exists_isClusterDiagram_principal k _ d hcol.1 hcol.2, fun 𝔇 h => ⟨?_, ?_, ?_⟩⟩
  · rintro q f ⟨ks, hq, rfl⟩
    exact finite_and_exists_finsupp h hskew hrank (isPositivePart_fractionRing k (ι ⊕ ι))
      (hX (ι ⊕ ι)) ks hq
  · rintro ks q f ⟨hq, rfl⟩
    have hrun := tropicalXRun_fromBlocks_inl ε ks (Sum.elim q 0)
    have hc := finite_and_exists_finsupp h hskew hrank hP (y := Sum.elim x 1)
      (by rintro (i | i); exacts [hX ι i, hP.one_mem]) (ks.map firstIndex) (q := Sum.elim q 0)
      fun t ht => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ht
        exact (hrun i).symm ▸ hq i hi
    rw [prod_principalARun_fromBlocks] at hc
    simp only [hrun, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.one_apply,
      _root_.one_zpow, Finset.prod_const_one, mul_one] at hc
    exact hc
  · rintro q f ⟨hf, n, ks, rfl, rfl⟩
    have hc := finite_and_exists_finsupp h hskew hrank hP (y := Sum.elim 1 x)
      (by rintro (i | i); exacts [hP.one_mem, hX ι i]) (ks.map firstIndex)
      (q := Sum.elim (Matrix.vecMul n ε) n) fun t ht => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ht
        exact nonneg_tropicalXRun_of_mem hrank ks n hf hi
    rw [prod_principalARun_eq_prod_xMutationRun hP (hX ι) hrank] at hc
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, _root_.one_zpow,
      Finset.prod_const_one, one_mul] at hc
    exact hc

end FurtherTheorems.ThetaBases
