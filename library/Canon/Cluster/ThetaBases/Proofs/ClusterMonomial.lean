/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.ThetaBases.Statements
import Canon.Bridge.Proofs.Cluster.ThetaBases.Monomial
import Canon.Bridge.Proofs.Cluster.ThetaScattering.Main
import Canon.Lemmas.Cluster.Scattering.StructureConstants

/-!
# Proof that cluster monomials are theta functions
-/

noncomputable section

open MvPolynomial Matrix Finset

namespace Cluster

open SkewSymmetrizableSeed ScatteringDiagram

-- the algebra structure over `ℚ` of the statement is that of the localisation
attribute [local instance 10] DivisionRing.toRatAlgebra

/-- **Cluster monomials are theta functions.**

Route: that of Gross, Hacking, Keel and Kontsevich for their Theorem 4.9.  Path-ordered products
carry theta functions from one end point to another (their Theorem 3.5;
`Cluster.ScatteringDiagram.lineSum_eq_coeff_thetaTransport`), and crossing the hyperplane of `e k`
is the mutation at `k` (Theorem 4.4; `Cluster.IsClusterFamily.coeff_thetaTransport_cross`).  For
an exponent in the chamber of the end point only the monomial is left (Corollary 3.9;
`Cluster.IsChamberVectors.lineSum_eq_ite`), since mutations carry theta functions to theta functions
(Proposition 3.6; `Cluster.IsClusterFamily.coeff_thetaTransport_shear`).  The coefficients are
natural numbers (`Cluster.ScatteringDiagram.IsClusterDiagram.exists_nat_multiplierTheta`) by the
positivity of the walls (Theorem 1.13; `Cluster.IsConsistentFamily.isGoodExponent_eulerExponent`).

Departures: in place of the chambers of all seeds in one variety (Proposition 4.3), the chambers are
built by induction on the mutations, each on one side of every hyperplane of a basis vector
(`Cluster.IsChamberVectors.exists_sign`), and the sum in the positive chamber is carried along by
crossing only the hyperplane of the mutated index (`Cluster.finsum_monomial_eq_of_crossing`).  That
the sums are finite follows from positivity and not from the Laurent phenomenon. -/
theorem clusterMonomial_eq_thetaFunction_proved {m : ℕ} {ex : Finset (Fin m)} (_hex : ex.Nonempty)
    (B : Matrix (Fin m) ex ℤ) (hrank : Function.Injective B.mulVec) (d : ex → ℕ+)
    (hB : ∀ i j : ex, ((d i : ℕ) : ℤ) * B i j = -(((d j : ℕ) : ℤ) * B j i)) :
    let e : Fin m → ℕ+ := fun i => if h : i ∈ ex then
      ((Finset.univ.lcm fun j => (d j : ℕ)) / d ⟨i, h⟩).toPNat' else 1
    let B' : Matrix (Fin m) ex ℤ := Matrix.of fun i j => dualBasisPoint e (fun a => B a j) i
    let x₀ : Fin m → FractionRing (MvPolynomial (Fin m) ℚ) := fun i =>
      algebraMap (MvPolynomial (Fin m) ℚ) _ (X i)
    (∃ 𝔇 : ScatteringDiagram B' ℚ, 𝔇.IsClusterDiagram e) ∧
    ∀ 𝔇 : ScatteringDiagram B' ℚ, 𝔇.IsClusterDiagram e →
      ∀ Q ∈ interior (positiveChamber ex), LinearIndependent ℚ Q →
        ∀ M ∈ SkewSymmetrizableSeed.laurentClusterMonomials (x₀, B), ∃ g : Fin m → ℤ,
          (Function.support (𝔇.multiplierTheta e Q (dualBasisPoint e g))).Finite ∧
          ∑ᶠ b : Fin m → ℤ,
            algebraMap ℚ (FractionRing (MvPolynomial (Fin m) ℚ))
                (𝔇.multiplierTheta e Q (dualBasisPoint e g) (dualBasisPoint e b)) *
              ∏ i, x₀ i ^ b i = M := by
  intro e B' x₀
  have hd : ∀ i ∉ ex, e i = 1 := fun i hi => dif_neg hi
  have hL : ∀ i : ex, ((d i : ℕ) : ℤ) * ((e i : ℕ) : ℤ) =
      ((Finset.univ.lcm fun j : ex => (d j : ℕ) : ℕ) : ℤ) := fun i => by
    have hdvd : (d i : ℕ) ∣ Finset.univ.lcm fun j : ex => (d j : ℕ) :=
      Finset.dvd_lcm (f := fun j : ex => (d j : ℕ)) (Finset.mem_univ i)
    have h0 : (Finset.univ.lcm fun j : ex => (d j : ℕ)) ≠ 0 := fun h => by
      obtain ⟨l, -, hl⟩ := Finset.lcm_eq_zero_iff.1 h
      exact (d l).pos.ne' hl
    rw [show (e i : ℕ) = (Finset.univ.lcm fun j : ex => (d j : ℕ)) / d i by
      simp only [e, dif_pos i.2, Subtype.coe_eta]
      rw [Nat.toPNat'_coe,
        if_pos (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd) (d i).pos)],
      ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  have hB' : ∀ i j : ex, ((e j : ℕ) : ℤ) * B i j = -(((e i : ℕ) : ℤ) * B j i) := fun i j => by
    refine mul_left_cancel₀ (show ((d i : ℕ) : ℤ) * (d j : ℕ) ≠ 0 by simp) ?_
    linear_combination (((d i : ℕ) : ℤ) * B i j) * hL j + (((d j : ℕ) : ℤ) * B j i) * hL i +
      ((Finset.univ.lcm fun l : ex => (d l : ℕ) : ℕ) : ℤ) * hB i j
  clear_value e
  have hinjB : Function.Injective (scaledMatrix e B).mulVec := fun v w hvw => hrank
    (dualBasisHom_injective e (show dualBasisPoint e _ = dualBasisPoint e _ by
      rw [← scaledMatrix_mulVec, ← scaledMatrix_mulVec]
      exact hvw))
  have hskew := scaledMatrix_skew hB'
  have hmult := hasMultipliers_scaledMatrix hd hB'
  refine ⟨exists_isClusterDiagram ℚ hmult hskew hinjB, fun 𝔇 h Q hQ hQli M hM => ?_⟩
  obtain ⟨S, hS, a, ha, rfl⟩ := hM
  have hgen := isGenericOn_zero_of_linearIndependent hQli
  have hQpos : ∀ i ∈ ex, 0 < Q i := fun i hi =>
    lt_of_le_of_ne (interior_subset hQ i hi) fun h0 => hQli.ne_zero i h0.symm
  obtain ⟨g, hg⟩ := exists_lineSum_eq_clusterMonomial (S := S) hS ⟨hskew, hmult, hinjB⟩ ha
  obtain ⟨hfin, hsum⟩ := hg 𝔇 h Q hgen hQpos
  set G := dualBasisPoint e g
  have hG : IsMultiplierExponent e G := isMultiplierExponent_dualBasisPoint e g
  have hinj : Function.Injective (wallExponent B') := fun p q hpq => Finsupp.ext fun j =>
    Int.ofNat.inj (congrFun (hinjB hpq) j)
  have hval : ∀ ν, 𝔇.multiplierTheta e Q G (G + wallExponent B' ν) =
      (𝔇.rescale e).lineSum 1 G Q ν := multiplierTheta_add_wallExponent h hinj hgen hG
  have hE : ∀ ν : ex →₀ ℕ,
      G + wallExponent B' ν = dualBasisPoint e (g + B *ᵥ (Nat.cast ∘ ν)) := fun ν => by
    rw [wallExponent, show B' = scaledMatrix e B from rfl, scaledMatrix_mulVec]
    exact (map_add (dualBasisHom e) _ _).symm
  have hmem : ∀ c, 𝔇.multiplierTheta e Q G c ≠ 0 → ∃ ν ∈ hfin.toFinset,
      G + wallExponent B' ν = c := by
    intro c hc
    obtain ⟨ν, rfl⟩ := (h.exists_nat_multiplierTheta h.skew Q hG c).2 hc
    exact ⟨ν, hfin.mem_toFinset.2 fun h0 => hc ((hval ν).trans h0), rfl⟩
  refine ⟨g, (hfin.toFinset.image fun ν => G + wallExponent B' ν).finite_toSet.subset
    fun c hc => Finset.mem_coe.2 (Finset.mem_image.2 (hmem c hc)), ?_⟩
  rw [finsum_eq_sum_of_support_subset _
    (s := hfin.toFinset.image fun ν : ex →₀ ℕ => g + B *ᵥ (Nat.cast ∘ ν)) fun b hb => ?_,
    Finset.sum_image fun p _ q _ hpq => hinj (add_left_cancel (a := G) (by rw [hE, hE, hpq]))]
  · rw [← hsum, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun ν hν => ?_]
    · refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← hE, hval]
      exact congrArg₂ _ (RingHom.congr_fun (Subsingleton.elim _ _) _) rfl
    · exact hfin.mem_toFinset.2 fun h0 => hν (by simp [h0])
  · obtain ⟨ν, hν, hνb⟩ := hmem (dualBasisPoint e b) fun h0 =>
      hb (mul_eq_zero_of_left ((congrArg (algebraMap ℚ _) h0).trans (map_zero _)) _)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨ν, hν, dualBasisHom_injective e ?_⟩)
    exact (hE ν).symm.trans hνb

end Cluster
