/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.ThetaBases.Proofs.ClusterMonomial
import Canon.Lemmas.Cluster.LatticeScattering.Theta
import Canon.Lemmas.FurtherTheorems.ThetaBases.LineDeformation

/-!
# Cluster monomials are theta functions, in the coordinates of the exponents

Let `B` be an exchange matrix of full rank with a skew-symmetrisable principal part. Gross, Hacking,
Keel and Kontsevich proved that every cluster monomial is a theta function. The library has this for
the walls of `Cluster.Wall`. Here it is carried over to the walls, broken lines and theta functions
of `Cluster.LatticeDiagram`, which live on the space of the exponents of the Laurent monomials.

## Main results

* `Cluster.finite_latticeBrokenLine`: a theta function with finitely many terms is a sum over
  finitely many broken lines.
* `Cluster.exists_latticeTheta_eq_clusterMonomial`: every cluster monomial is a theta function.
-/

open MvPolynomial Matrix

noncomputable section

namespace Cluster

open SkewSymmetrizableSeed

/-- A point with coordinates that are linearly independent over `ℚ` scales to such a point. -/
theorem linearIndependent_wallPoint {ι : Type*} [Fintype ι] (e : ι → ℕ+) {Q : ι → ℝ}
    (hQ : LinearIndependent ℚ Q) : LinearIndependent ℚ (wallPoint e Q) := by
  have h (i : ι) : ((multiplierLcm e / e i : ℕ) : ℚ) ≠ 0 := mod_cast multiplierLcm_div_ne_zero e i
  convert hQ.units_smul fun i => Units.mk0 _ (h i) using 1
  funext i
  rw [wallPoint_apply]
  simp [Units.smul_def, Rat.smul_def]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d : ex → ℕ+} {e : ι → ℕ+}
  {B : Matrix ι ex ℤ}

/-- A theta function with finitely many terms comes from finitely many broken lines. -/
theorem finite_latticeBrokenLine (h : IsWallScaling d e B) {𝔇 : LatticeDiagram d ℚ}
    (hc : 𝔇.IsClusterDiagram B) {Q : ι → ℝ} (hQ : LinearIndependent ℚ Q) {g : ι → ℤ}
    (hfin : (Function.support (𝔇.theta B Q g)).Finite) : Finite (LatticeBrokenLine 𝔇 B g Q) := by
  have hc' := (isClusterDiagram_latticeDiagramEquiv h 𝔇).2 hc
  have hgen := isGenericOn_zero_of_linearIndependent (linearIndependent_wallPoint e hQ)
  have hoff : ∀ W ∈ 𝔇.walls, Q ∉ W.support := fun W hW hQW =>
    hgen.notMem_support (latticeDiagramEquiv h 𝔇) ((wallPoint_mem_support h 𝔇 Q).2 ⟨W, hW, hQW⟩)
  have hm := isMultiplierExponent_dualBasisPoint e g
  have hinj : Function.Injective (wallExponent (scaledMatrix e B)) := fun p q hpq =>
    Finsupp.ext fun j => Int.ofNat.inj (congrFun (h.injective hpq) j)
  have hadd (ν : ex →₀ ℕ) : dualBasisPoint e (g + wallExponent B ν) =
      dualBasisPoint e g + wallExponent (scaledMatrix e B) ν := by
    rw [dualBasisPoint_add, wallExponent_scaledMatrix]
  choose N hN using fun ν => hc'.exists_nat_lineSum h.skew hm ν (wallPoint e Q)
    (hgen.isArrivalPoint _)
  have hinj' : Function.Injective fun ν => g + wallExponent B ν := fun p q hpq => hinj <|
    add_left_cancel (a := dualBasisPoint e g) (by rw [← hadd, ← hadd]; exact congrArg _ hpq)
  have := (FurtherTheorems.ThetaBases.card_multiplierBrokenLine_le hc' hinj hgen hm hN
    (s := (hfin.preimage hinj'.injOn).toFinset) fun ν hν => ?_).1
  · exact Finite.of_equiv _ (LatticeBrokenLine.scaleEquiv h hoff).symm
  · rw [Set.Finite.mem_toFinset, Set.mem_preimage, Function.notMem_support,
      theta_eq_multiplierTheta h 𝔇 hoff, hadd, multiplierTheta_add_wallExponent hc' hinj hgen hm,
      hN] at hν
    exact_mod_cast hν

-- the algebra structure over `ℚ` of the statement is that of the localisation
attribute [local instance 10] DivisionRing.toRatAlgebra

/-- **Every cluster monomial is a theta function**, on the space of the exponents `g` of `x ^ g`. The
exchange matrix `B` has linearly independent columns, and the positive integers `d` skew-symmetrise
its principal part. There is a consistent diagram that contains the walls `({g : g j = 0}, 1 + ŷ j)`
and has no other incoming wall. For every such diagram and every general point `Q` with positive
coordinates at `ex`, each cluster monomial is `ϑ_g` for some `g`, a sum over finitely many broken
lines. -/
theorem exists_latticeTheta_eq_clusterMonomial {m : ℕ} {ex : Finset (Fin m)} (hex : ex.Nonempty)
    (B : Matrix (Fin m) ex ℤ) (hrank : Function.Injective B.mulVec) (d : ex → ℕ+)
    (hB : ∀ i j : ex, ((d i : ℕ) : ℤ) * B i j = -(((d j : ℕ) : ℤ) * B j i)) :
    (∃ 𝔇 : LatticeDiagram d ℚ, 𝔇.IsClusterDiagram B) ∧
    ∀ 𝔇 : LatticeDiagram d ℚ, 𝔇.IsClusterDiagram B →
      ∀ Q : Fin m → ℝ, (∀ i ∈ ex, 0 < Q i) → LinearIndependent ℚ Q →
        ∀ M ∈ laurentClusterMonomials (fun i => algebraMap (MvPolynomial (Fin m) ℚ)
          (FractionRing (MvPolynomial (Fin m) ℚ)) (X i), B), ∃ g : Fin m → ℤ,
          Finite (LatticeBrokenLine 𝔇 B g Q) ∧ (Function.support (𝔇.theta B Q g)).Finite ∧
          ∑ᶠ b : Fin m → ℤ,
            algebraMap ℚ (FractionRing (MvPolynomial (Fin m) ℚ)) (𝔇.theta B Q g b) *
              ∏ i, algebraMap (MvPolynomial (Fin m) ℚ) _ (X i) ^ b i = M := by
  have h := isWallScaling_latticeMultiplier hrank hB
  set e := latticeMultiplier d
  have key : (∃ 𝔇 : ScatteringDiagram (scaledMatrix e B) ℚ, 𝔇.IsClusterDiagram e) ∧
      ∀ 𝔇 : ScatteringDiagram (scaledMatrix e B) ℚ, 𝔇.IsClusterDiagram e →
      ∀ Q ∈ interior (positiveChamber ex), LinearIndependent ℚ Q →
        ∀ M ∈ laurentClusterMonomials (fun i => algebraMap (MvPolynomial (Fin m) ℚ)
          (FractionRing (MvPolynomial (Fin m) ℚ)) (X i), B), ∃ g : Fin m → ℤ,
          (Function.support (𝔇.multiplierTheta e Q (dualBasisPoint e g))).Finite ∧
          ∑ᶠ b : Fin m → ℤ, algebraMap ℚ (FractionRing (MvPolynomial (Fin m) ℚ))
            (𝔇.multiplierTheta e Q (dualBasisPoint e g) (dualBasisPoint e b)) *
              ∏ i, algebraMap (MvPolynomial (Fin m) ℚ) _ (X i) ^ b i = M :=
    clusterMonomial_eq_thetaFunction_proved hex B hrank d hB
  obtain ⟨⟨𝔇₀, h₀⟩, hall⟩ := key
  refine ⟨⟨(latticeDiagramEquiv h).symm 𝔇₀, ?_⟩, fun 𝔇 h𝔇 Q hpos hQ M hM => ?_⟩
  · rwa [← isClusterDiagram_latticeDiagramEquiv h, Equiv.apply_symm_apply]
  have hQ' := linearIndependent_wallPoint e hQ
  have hint : wallPoint e Q ∈ interior (positiveChamber ex) := by
    refine mem_interior.2 ⟨⋂ i ∈ ex, {x | 0 < x i}, fun x hx i hi =>
      (show 0 < x i from Set.mem_iInter₂.1 hx i hi).le, isOpen_biInter_finset fun i _ =>
        isOpen_lt continuous_const (continuous_apply i), Set.mem_iInter₂.2 fun i hi => ?_⟩
    rw [Set.mem_ofPred_eq, wallPoint_apply]
    exact mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 =>
      multiplierLcm_div_ne_zero e i (mod_cast h0))) (hpos i hi)
  obtain ⟨g, hfin, hsum⟩ := hall _ ((isClusterDiagram_latticeDiagramEquiv h 𝔇).2 h𝔇) _ hint hQ' M hM
  have hoff : ∀ W ∈ 𝔇.walls, Q ∉ W.support := fun W hW hQW =>
    (isGenericOn_zero_of_linearIndependent hQ').notMem_support (latticeDiagramEquiv h 𝔇)
      ((wallPoint_mem_support h 𝔇 Q).2 ⟨W, hW, hQW⟩)
  have hθ (b : Fin m → ℤ) := theta_eq_multiplierTheta h 𝔇 hoff g b
  have hfin' : (Function.support (𝔇.theta B Q g)).Finite :=
    (hfin.preimage (dualBasisHom_injective e).injOn).subset fun b hb =>
      show _ ≠ _ from hθ b ▸ hb
  refine ⟨g, finite_latticeBrokenLine h h𝔇 hQ hfin', hfin', ?_⟩
  simp only [hθ]
  exact hsum

end Cluster
