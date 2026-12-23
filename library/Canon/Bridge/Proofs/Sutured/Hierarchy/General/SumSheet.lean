/-
A sphere free sheet in the product of two classes, superadditive in the Euler characteristic.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossNoSphere
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossSumEuler
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossingRemoval

/-!
# A sphere free sheet in the product of two classes

In a piece whose spheres bound balls two transverse sphere free sheets, the second away from the
edge, give a sphere free sheet of the class of the first times minus the conjugate of the second,
equal to the first in class on the edge, with Euler characteristic at least their sum.

Route: while the double curve sum has a sphere, one sheet is compressed along a disc of the other,
which lowers the number of crossing curves.

## Main results

* `Canon.Sutured.Piece.IsTransversePair.exists_sum_sheet`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ ψ : N → ℂ}

/-- Two transverse sphere free sheets, the second minus one on the edge, give a sphere free sheet
of the class of their product with Euler characteristic at least the sum. -/
theorem IsTransversePair.exists_sum_sheet (hN : IsOrientableManifold 3 N)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (hp : P.IsTransversePair φ ψ)
    (hφfree : SphereFree (P.sheet φ)) (hψfree : SphereFree (P.sheet ψ))
    (hψe : EqOn ψ (fun _ => -1) P.edge) :
    ∃ (Ω : N → ℂ) (u : N → ℝ), P.IsSheet Ω ∧ SphereFree (P.sheet Ω) ∧
      eulerCharacteristic ↥(P.sheet φ) + eulerCharacteristic ↥(P.sheet ψ) ≤
        eulerCharacteristic ↥(P.sheet Ω) ∧
      ContinuousOn u P.side ∧ EqOn u 0 P.edge ∧
      ∀ x ∈ P.side, Ω x = φ x * -conj (ψ x) * (Circle.exp (2 * π * u x) : ℂ) := by
  induction hn : crossings P φ ψ using Nat.strong_induction_on generalizing φ ψ with
  | h n ih =>
    obtain ⟨w₀, hw₀, hdisc⟩ := hp.exists_disc_of_crossSum_not_sphereFree hψe
    obtain ⟨w₁, hw₁, -, hsheet⟩ := hp.exists_isSheet_crossSum hψe
    obtain ⟨w₂, hw₂, -, hsum⟩ := hp.hasEulerChar_crossSum
    obtain ⟨w, hw, hlt⟩ := exists_between (lt_min hw₀ (lt_min hw₁ hw₂))
    simp only [lt_min_iff] at hlt
    obtain ⟨Ω, u, hΩ, hΩL, huc, hu0, hclass⟩ := hsheet w ⟨hw, hlt.2.1⟩
    by_cases hfree : SphereFree (P.crossSum w φ ψ)
    · obtain ⟨a, ha⟩ := hp.isSheet_left.exists_hasEulerChar hN
      obtain ⟨b, hb⟩ := hp.isSheet_right.exists_hasEulerChar hN
      have hab := (hsum w ⟨hw, hlt.2.2⟩ a b ha hb).eulerCharacteristic_eq
      refine ⟨Ω, u, hΩ, hΩL ▸ hfree, ?_, huc, hu0, hclass⟩
      rw [ha.eulerCharacteristic_eq, hb.eulerCharacteristic_eq, hΩL, hab]
    obtain ⟨g, hg, hgP, hgΓ, -, hcase⟩ := hdisc w ⟨hw, hlt.1⟩ hφfree hψfree hfree
    rcases hcase with hgφ | hgψ
    · -- the second sheet is compressed
      obtain ⟨ψ', d, hp', hfree', hχ, hlt', hedge, hd0, hdc, hd'⟩ :=
        hp.symm.exists_compressed_of_crossing hN hB hψfree hg hgP hgφ fun z hz => (hgΓ hz).2
      have hcross : crossings P φ ψ' < n := by
        rw [← hn, crossings, crossings, inter_comm (P.sheet φ) (P.sheet ψ'),
          inter_comm (P.sheet φ) (P.sheet ψ)]
        exact hlt'
      obtain ⟨Ω', v, h1, h2, h3, hvc, hv0, h4⟩ :=
        ih _ hcross hp'.symm hφfree hfree' (hedge.trans hψe) rfl
      refine ⟨Ω', fun x => v x - d x, h1, h2, by linarith, hvc.sub hdc,
        fun x hx => by simp [hv0 hx, hd0 hx], fun x hx => ?_⟩
      rw [h4 x hx, hd' x hx, map_mul, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, ← neg_mul,
        ← mul_assoc, mul_assoc (φ x * -conj (ψ x)), ← Circle.coe_mul, ← Circle.exp_add]
      ring_nf
    · -- the first sheet is compressed
      obtain ⟨φ', d, hp', hfree', hχ, hlt', hedge, hd0, hdc, hd'⟩ :=
        hp.exists_compressed_of_crossing hN hB hφfree hg hgP hgψ fun z hz => (hgΓ hz).1
      obtain ⟨Ω', v, h1, h2, h3, hvc, hv0, h4⟩ := ih _ (hn ▸ hlt') hp' hfree' hψfree hψe rfl
      refine ⟨Ω', fun x => v x + d x, h1, h2, by linarith, hvc.add hdc,
        fun x hx => by simp [hv0 hx, hd0 hx], fun x hx => ?_⟩
      rw [h4 x hx, hd' x hx, mul_add, Circle.exp_add, Circle.coe_mul]
      ring

end Canon.Sutured.Piece

end
