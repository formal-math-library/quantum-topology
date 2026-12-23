/-
The curve of characters of a cusped manifold on which the norm of CGLS is a norm.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HolonomyLift.Manifold
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.ProjectiveLift
import Canon.Lemmas.Manifold3.CyclicSurgery.CurveSelection

/-!
# The curve of characters of a manifold bounded by one torus

For a compact orientable manifold bounded by one torus with a complete structure of finite
volume on its interior, the preimage `G` in `SL(2, ℂ)` of the group contains commuting preimages
of the meridian and the longitude, and some curve of characters of `G` has a commutator trace
other than `2` and no constant trace on a non-zero element of the lattice they generate.

## Main results

* `Hyperbolic.CompleteStructure.exists_curve_peripheral_nonconstant`: the lattice and the curve.
-/

noncomputable section

open Metric Topology AlgebraicSet CharacterVariety
open scoped Manifold ContDiff MatrixGroups

namespace Hyperbolic.CompleteStructure

/-- The meridian and the longitude of a cusp have commuting preimages in `SL(2, ℂ)`. -/
theorem CuspBasis.exists_commute_moebius_eq {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {k : ℕ} (c : S.CuspBasis k) (i : Fin k) :
    ∃ A B : S.Γ.comap moebius, Commute A B ∧ moebius.subgroupComap S.Γ A = c.meridian i ∧
      moebius.subgroupComap S.Γ B = c.longitude i := by
  obtain ⟨g, a, b, -, hm, hl, -⟩ := c.isCuspBasis
  have hconj : ∀ w : ℂ, moebius (g i * translationMatrix w * (g i)⁻¹) =
      moebius (g i) * translation w * (moebius (g i))⁻¹ := fun w => by
    rw [map_mul, map_mul, map_inv, moebius_translationMatrix]
  refine ⟨⟨g i * translationMatrix (a i) * (g i)⁻¹, ?_⟩,
    ⟨g i * translationMatrix (b i) * (g i)⁻¹, ?_⟩, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [Subgroup.mem_comap, hconj, ← eq_conj_translation (hm i)]
    exact (c.meridian i).2
  · rw [Subgroup.mem_comap, hconj, ← eq_conj_translation (hl i)]
    exact (c.longitude i).2
  · simp only [Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (translationMatrix (a i)), ← mul_assoc (translationMatrix (b i)),
      ← translationMatrix_add_eq_mul, ← translationMatrix_add_eq_mul, add_comm]
  · exact (hconj _).trans (eq_conj_translation (hm i)).symm
  · exact (hconj _).trans (eq_conj_translation (hl i)).symm

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The curve of the norm.** If the interior of a compact orientable manifold bounded by one
torus has a complete structure of finite volume, then there are a basis of the cusp in which the
curve `(p, q)` of the torus has slope `(p, q)`, a homomorphism `ι` of `ℤ²` into the preimage `G` of
the group in `SL(2, ℂ)` over the meridian and the longitude, and a curve of characters of `G`
through that of the inclusion, with a commutator trace other than `2` and non-constant trace at
every `ι v`, `v ≠ 0`. -/
theorem exists_curve_peripheral_nonconstant
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (T : Manifold3.BoundaryTori M 1)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤) :
    let G := S.Γ.comap moebius
    Group.FG G ∧ Function.Surjective (moebius.subgroupComap S.Γ) ∧ ∃ c : S.CuspBasis 1,
      (∀ p q, S.HasSlope Subtype.val (T.curve 0 p q) (c.meridian 0) (c.longitude 0) p q) ∧
      ∃ ι : Multiplicative (ℤ × ℤ) →* G,
        (∀ v : ℤ × ℤ, moebius.subgroupComap S.Γ (ι (.ofAdd v)) =
          c.meridian 0 ^ v.1 * c.longitude 0 ^ v.2) ∧
        ∃ C : Curve (characterCoordinateRing G), characterMapB G.subtype ∈ C.carrier ∧
          (∀ v : ℤ × ℤ, v ≠ 0 → ∀ z : ℂ,
            curveTrace C (ι (.ofAdd v)) ≠ algebraMap ℂ C.functionField z) ∧
          ∃ g h : G, curveTrace C (g * h * g⁻¹ * h⁻¹) ≠ 2 := by
  intro G
  obtain ⟨hfg, hπ, c, hslope, r, hr, R, v, hR0, hR, hv, hv0, hv', htr, g, h, hgh⟩ :=
    S.exists_cuspBasis_holonomyFamily hor T hvol
  obtain ⟨A, B, hAB, hA, hB⟩ := c.exists_commute_moebius_eq 0
  let ι : Multiplicative (ℤ × ℤ) →* G :=
    { toFun := fun w => A ^ w.toAdd.1 * B ^ w.toAdd.2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        rw [mul_assoc, mul_assoc, ← mul_assoc (A ^ y.toAdd.1),
          ((hAB.zpow_zpow y.toAdd.1 x.toAdd.2)).eq, ← mul_assoc (B ^ x.toAdd.2), mul_assoc] }
  have hι : ∀ w : ℤ × ℤ, moebius.subgroupComap S.Γ (ι (.ofAdd w)) =
      c.meridian 0 ^ w.1 * c.longitude 0 ^ w.2 := fun w => by
    simp [ι, map_mul, map_zpow, hA, hB]
  obtain ⟨C, hC, hne, hirr⟩ := Manifold3.CyclicSurgery.exists_curve_of_cosh_arc hr R hR hv hv0 hv'
    (fun a b => ι (.ofAdd (a, b))) (fun z hz a b => htr z hz a b _ (hι (a, b))) hgh
  rw [hR0] at hC
  exact ⟨hfg, hπ, c, hslope, ι, hι, C, hC, fun w hw => hne w.1 w.2 hw, g, h, hirr⟩

end Hyperbolic.CompleteStructure

end
