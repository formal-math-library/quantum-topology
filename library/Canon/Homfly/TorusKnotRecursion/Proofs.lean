/-
Topological recursion and the coloured invariants of torus knots: the proof.
-/
import Canon.Homfly.TorusKnotRecursion.Statements
import Canon.Lemmas.Homfly.TorusKnot.Determined
import Canon.Lemmas.Homfly.TorusKnot.InsertionBase
import Canon.Lemmas.Homfly.TorusKnot.IsExpansion
import Canon.Lemmas.Homfly.TorusKnot.LocalCoordinate
import Canon.Lemmas.Homfly.TorusKnot.RationalityField
import Canon.Lemmas.Homfly.TorusKnot.Recursion
import Canon.Lemmas.Homfly.TorusKnot.RecursionPotential
import Canon.Lemmas.Homfly.TorusKnot.RecursionUnstable
import Canon.Lemmas.StatementNotions.TorusKnotCurve.Exists

/-!
# Topological recursion for torus knots: proof

The connected invariants are the expansion data of `Homfly.TorusKnot.IsExpansion`
(`Homfly.TorusKnot.isExpansion`), the invariants of the curve have the coefficients of any such
data (`Homfly.TorusKnot.CurveSetting.testInvariant_coordTests_eq`), and a local coordinate is
a multiple of the coordinate `ζ = s V^(-Q/P)` of that expansion.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion FurtherNotions.TopologicalRecursion
open scoped Topology

-- The statement elaborates through the normed field structure of `ℂ`.
attribute [local instance 50] CStarAlgebra.toNormedRing CommCStarAlgebra.toNormedCommRing
  CStarAlgebra.toNormedAlgebra IsDomain.of_isSimpleRing

/-- **Topological recursion for torus knots**: the proof of `torusKnot_topologicalRecursion`.

Route: the cited paper finds the curve from the mirror curve of the resolved conifold with
fractional framing (recursion for the framed unknot) and again from the matrix model of torus knots
with its loop equations, and checks the recursion on low orders. Departure: neither is used here;
the proof follows the operator proof of Dunin-Barkowski, Kazarian, Popolitov, Shadrin and Sleptsov,
in elementary form. The Rosso–Jones formula makes the correlators evaluated cumulants of products of
vertex operators (`twistedDimension_prod_powerSum`, `orderedCorrelator_eq_evalStar_cumulant`, by the
framing operator `framing` and `evalStar_schur`), whence the powers of the coupling
(`exists_genus_of_coeff_connectedCorrelator_ne_zero`).
Quasi-polynomiality and the projection property are the one-variable structure
(`exists_vertexSeries_structure`, `exists_expansion_data`), the linear loop equation is
`exists_analyticAt_polyOp_add_comp`, and the quadratic loop equation is the insertion identity of
the cumulants (`isInsertionBase`, `insertionCoeff_insertion`), which with the residue formula gives
the recursion (`CurveSetting.testInvariant_coordTests_eq`). The disc and annulus functions are
`Homfly.TorusKnot.RecursionSetting.exists_discSeries_correlator` and
`Homfly.TorusKnot.RecursionSetting.exists_annulusSeries_correlator`. Departures: power sums replace
the semi-infinite wedge, coefficients in `ζ` are residues at `s = 0`, and the sign of `(g, h)` is
`(-1) ^ h` in the stable range and `1` otherwise. The correlators determine the invariants by
`eq_of_connectedCorrelator_eq`, and rationality is `exists_element_colouredTorusKnot`. -/
theorem torusKnot_topologicalRecursion_proved :
    ∃ sgn : ℕ → ℕ → ℤˣ, ∀ P Q : ℕ, 0 < P → 0 < Q → P.Coprime Q →
      (∀ (l : ℂˣ) (h : ℕ), 0 < h → ∀ (w : Fin h → ℕ+) (n : ℤ),
        (connectedCorrelator (colouredTorusKnot P Q l) w).coeff n ≠ 0 →
          ∃ g : ℕ, n = 2 * (g : ℤ) - 2 + h) ∧
      (∀ c d : ℤ, (P : ℤ) * d + (Q : ℤ) * c = 1 → ∀ l : ℂˣ, (l : ℂ) ^ 2 ≠ 1 →
        ((P : ℂ) + Q) ^ 2 * (l : ℂ) ^ 2 ≠ (P - Q) ^ 2 →
        let V : ℂ → ℂ := fun s => (1 - s) / (1 - (l : ℂ) ^ 2 * s)
        let X : ℂ → ℂ := fun s => (l : ℂ) ^ ((P : ℤ) - Q) * s ^ P * V s ^ (-(Q : ℤ))
        let Y : ℂ → ℂ := fun s => s ^ c * V s ^ d
        (∀ u v : ℂ, 1 - u - v + (l : ℂ) ^ 2 * u * v = 0 ↔ (l : ℂ) ^ 2 * u ≠ 1 ∧ v = V u) ∧
        (∃ S : GenusZeroCurve, S.X = X ∧ S.Y = Y) ∧ (∃ s, IsLocalCoordinate P Q l s) ∧
        ∀ S : GenusZeroCurve, S.X = X → S.Y = Y →
          S.ramification.card = 2 ∧
          ∀ s, IsLocalCoordinate P Q l s →
            let W := colouredTorusKnot P Q l
            (∀ᶠ z in 𝓝 0, X (s z) = z ^ P) ∧
            (∃ a : ℕ → ℂ,
              (∀ᶠ z in 𝓝[≠] 0, HasSum (fun k => a k * z ^ k)
                (S.dy (s z) * deriv s z - c / z)) ∧
              ∀ w : ℕ+, (connectedCorrelator W ![w]).coeff (-1) =
                ((sgn 0 1 : ℤ) : ℂ) * (a (P * w - 1) / (w : ℂ))) ∧
            (∃ b : (Fin 2 → ℕ) → ℂ,
              (∀ᶠ ξ in 𝓝 (0 : Fin 2 → ℂ), ξ 0 ≠ ξ 1 →
                HasSum (fun e => b e * ∏ i, ξ i ^ e i)
                  (S.form 0 2 (fun i => s (ξ i)) * ∏ i, deriv s (ξ i) -
                    1 / (ξ 0 - ξ 1) ^ 2)) ∧
              ∀ w : Fin 2 → ℕ+, (connectedCorrelator W w).coeff 0 =
                ((sgn 0 2 : ℤ) : ℂ) * b (fun i => P * w i - 1)) ∧
            ∀ g h : ℕ, 0 < h → 2 < 2 * g + h →
              let F := potential (S.form g h)
              let A : (Fin h → ℕ+) → ℂ := fun w =>
                (connectedCorrelator W w).coeff (2 * (g : ℤ) - 2 + h) / ∏ i, (w i : ℂ)
              (∃ cf : (Fin h → ℕ) → ℂ,
                (∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ),
                  HasSum (fun e => cf e * ∏ i, ξ i ^ e i) (F fun i => s (ξ i))) ∧
                ∀ w : Fin h → ℕ+,
                  (P : ℂ) ^ h * cf (fun i => P * w i) = ((sgn g h : ℤ) : ℂ) * A w) ∧
              ∀ᶠ ξ in 𝓝 (0 : Fin h → ℂ),
                HasSum (fun w => ((sgn g h : ℤ) : ℂ) * A w * ∏ i, ξ i ^ (P * (w i : ℕ)))
                  (∑ ζ ∈ Fintype.piFinset fun _ : Fin h => Polynomial.nthRootsFinset P (1 : ℂ),
                    F fun i => s (ζ i * ξ i))) ∧
      (∀ (l : ℂˣ) (W' : YoungDiagram → LaurentSeries ℂ), W' ⊥ = 1 →
        (∀ (h : ℕ) (w : Fin h → ℕ+), 0 < h →
          connectedCorrelator W' w = connectedCorrelator (colouredTorusKnot P Q l) w) →
        W' = colouredTorusKnot P Q l) ∧
      ∀ R : YoungDiagram, ∃ f : AQField,
        IsExpansionFamily f (fun l => colouredTorusKnot P Q l R) ∧ IsRegularAtRank 2 f ∧
          ∀ f', IsExpansionFamily f' (fun l => colouredTorusKnot P Q l R) → f' = f := by
  refine ⟨fun g h => if 2 * g + h ≤ 2 then 1 else (-1) ^ h, fun P Q hP hQ _ => ?_⟩
  have hf : (Q : ℂ) / P ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 hQ.ne') (Nat.cast_ne_zero.2 hP.ne')
  refine ⟨fun l h hh w n hn =>
      exists_genus_of_coeff_connectedCorrelator_ne_zero hP hQ l h hh w n hn,
    fun c d hcd l hl hPQ => ?_,
    fun l W' h' he => eq_colouredTorusKnot_of_connectedCorrelator_eq P Q l h'
      fun n w hn => he n w hn,
    exists_element_colouredTorusKnot Q hP fun l L => twistedDimension_prod_powerSum hf l L⟩
  have hdet : (P : ℤ) * d + Q * c ≠ 0 := by rw [hcd]; exact one_ne_zero
  have hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0 := by
    have := mul_ne_zero (sub_ne_zero.2 hl.symm) (sub_ne_zero.2 hPQ.symm)
    convert this using 1
    ring
  intro V X Y
  have hV : ∀ s, conifoldV l s = (V s)⁻¹ := fun s => by simp only [conifoldV, V, inv_div]
  have hX : spectralX P Q l = X := by
    funext t
    simp only [spectralX, X, hV, zpow_neg, zpow_natCast, inv_pow]
  have hY : logDeriv Y = spectralDy c d l := by
    funext s
    simp only [spectralDy, Y, hV, inv_inv]
  have hYm : IsMeromorphic Y := isMeromorphic_iff.2 ⟨fun a => by unfold Y V; fun_prop,
    by unfold Y V; fun_prop⟩
  obtain ⟨S₀, hX₀, hY₀⟩ := exists_genusZeroCurve hP hQ hl hD (δ := -d) (by rwa [neg_neg])
  refine ⟨fun u v => ⟨fun h => ?_, ?_⟩, ⟨{ S₀ with
      Y := Y
      isMeromorphic_Y := hYm
      dy_eq := by rw [S₀.dy_eq, hY₀, logDeriv_spectralY, neg_neg, hY] }, hX₀.trans hX,
      rfl⟩, exists_isLocalCoordinate hP, fun S hSX hSY => ?_⟩
  · have hu : (l : ℂ) ^ 2 * u ≠ 1 := fun hu => hl (by
      have h1 : u = 1 := by linear_combination v * hu - h
      rwa [h1, mul_one] at hu)
    exact ⟨hu, (eq_div_iff (sub_ne_zero.2 hu.symm)).2 (by linear_combination -h)⟩
  · rintro ⟨hu, rfl⟩
    linear_combination -(mul_div_cancel₀ (1 - u) (sub_ne_zero.2 hu.symm))
  have hS : S.X = spectralX P Q l := hSX.trans hX.symm
  have hdx : S.dx = spectralDx P Q l := S.dx_eq.trans (congrArg logDeriv hS)
  have hdy : S.dy = spectralDy c d l := by rw [S.dy_eq, hSY, hY]
  refine ⟨card_ramification hS hP hQ hl hD, fun s hs => ?_⟩
  intro W
  have hmem := mem_ramification hS hP hQ hl hD
  have hω : IsGenusZeroInvariants (spectralDx P Q l) (spectralDy c d l) S.ramification S.conj
      S.form := hdx ▸ hdy ▸ S.isGenusZeroInvariants
  have hset : RecursionSetting P Q l c d S.ramification S.conj
      (expansionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2))
      (insertionCoeff ((Q : ℂ) / P) l ((l : ℂ) ^ 2)) :=
    ⟨hP, hQ, hcd, hl, hmem, fun a ha => (hω.2.1 a ha).2.2.2.2.2.2, hω.2.1,
      isExpansion (isInsertionBase hf) hf l _⟩
  refine ⟨hs.2.2.2.2.mono fun z hz => hX ▸ hz,
    by simpa [hdy] using hset.exists_discSeries_correlator hs,
    by simpa using hset.exists_annulusSeries_correlator hω hs, fun g h hh hs' => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  intro F A
  obtain ⟨h1, h2⟩ := hset.exists_hasSum_potential hω hs (g := g) (n := n) (by omega) (A := A)
    fun w₀ w => by
      simp only [A, W, coeff_connectedCorrelator_eq_mul]
      rw [mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun i _ =>
          Nat.cast_ne_zero.2 (PNat.ne_zero _))]
      exact coeff_orderedCorrelator hP hQ l g w₀ w
  have hsgn : ((((-1 : ℤˣ) ^ (n + 1) : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ (n + 1) := by simp
  simp only [if_neg (Nat.not_le.2 hs')]
  simp only [hsgn]
  exact ⟨h1, h2⟩

end Homfly.TorusKnot
