/-
The torsion of a knot exterior with coefficients in the rational functions.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.CyclicCoverModule
import Canon.Lemmas.Alexander.LaurentCoefficients
import Canon.Lemmas.Alexander.SquarePresentation
import Canon.Lemmas.CWComplex.CyclicCoveringHomology
import Canon.Lemmas.CWComplex.TorsionComp
import Canon.Lemmas.Knot.ExteriorCyclicCovering
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.Torsion.ModelComplex

/-!
# The torsion of a knot exterior

Let `X` be the exterior of a knot `K` in the 3-sphere, with a finite CW structure, let
`p : E → X` be a regular covering with group `G` and path connected total space, and let `ψ` be
a homomorphism from `G` onto the infinite cyclic group.  The cellular chain complex `C_*(E)` is
a complex of free modules over `ℤ[G]`.

* `Alexander.exists_homology_extendScalars_exterior`: the homology of the complex
  `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` is `ℤ[t, t⁻¹] / (t - 1)` in degree `0`, the cokernel of a square
  matrix whose determinant is an Alexander polynomial of `K` in degree `1`, and zero in the
  other degrees.  Indeed this homology is the homology of an infinite cyclic covering of `X`,
  whose first homology group is the Alexander module of the knot.
* `Alexander.isReidemeisterTorsion_exterior_of_surjective`: the complex `ℚ(t) ⊗_ψ C_*(E)` is
  acyclic, and its torsion is `± t ^ k Δ(t) / (t - 1)`, where `Δ` is an Alexander polynomial
  of `K`.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial

namespace Alexander

variable (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  (N : Knot.Tube K) [Topology.CWComplex (Set.univ : Set ↥N.exterior)]
  [Topology.CWComplex.Finite (Set.univ : Set ↥N.exterior)]
  {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {G : Type} [Group G] [MulAction G E]
  {p : E → ↥N.exterior}

/-- **The homology of the chain complex of a knot exterior with coefficients in `ℤ[t, t⁻¹]`.**
Let `p : E → X` be a regular covering, with group `G` and path connected total space, of the
exterior `X` of a knot `K` in the 3-sphere with a finite CW structure, and `ψ` a homomorphism
from `G` onto the infinite cyclic group.  The homology of `ℤ[t, t⁻¹] ⊗_ψ C_*(E)` is
`ℤ[t, t⁻¹] / (t - 1)` in degree `0`, the cokernel of a square matrix `P` whose determinant is an
Alexander polynomial of `K` in degree `1`, and zero in the degrees at least `2`. -/
theorem exists_homology_extendScalars_exterior (hp : IsQuotientCoveringMap p G)
    (ψ : G →* Multiplicative ℤ) (hψ : Function.Surjective ψ) :
    haveI := hp.toContinuousConstSMul
    ∃ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℤ[T;T⁻¹]),
      IsAlexanderPolynomial ↥K.complement P.det ∧
      Nonempty ((ExtendScalars.complex (groupRingHom ψ)
        (Topology.RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set ↥N.exterior) G
          fun g _ => hp.map_smul g)).homology 0 ≃ₗ[ℤ[T;T⁻¹]]
            ℤ[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : ℤ[T;T⁻¹])}) ∧
      Nonempty ((ExtendScalars.complex (groupRingHom ψ)
        (Topology.RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set ↥N.exterior) G
          fun g _ => hp.map_smul g)).homology 1 ≃ₗ[ℤ[T;T⁻¹]]
            (Fin n → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin) ∧
      ∀ i, 2 ≤ i → Subsingleton ((ExtendScalars.complex (groupRingHom ψ)
        (Topology.RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set ↥N.exterior) G
          fun g _ => hp.map_smul g)).homology i) := by
  have := hp.toContinuousConstSMul
  obtain ⟨E', tE', aE', p', hp', hE', hΦ⟩ :=
    Topology.CWComplex.exists_cyclicCovering_homology_addEquiv hp ψ hψ
  obtain ⟨e'⟩ := hE'.nonempty
  obtain ⟨Φ₀, hΦ₀⟩ := hΦ 0
  obtain ⟨Φ₁, hΦ₁⟩ := hΦ 1
  -- the first homology of the infinite cyclic covering is the Alexander module of the knot
  obtain ⟨g₁⟩ := nonempty_linearEquiv_module_of_homology_one hp' e' Φ₁ hΦ₁
  obtain ⟨n, P, ⟨iso⟩, hP⟩ := Module.exists_square_presentation_of_knot K
    (N.exteriorHomotopyEquiv (p' e'))
    (FundamentalGroup.mulEquivOfHomotopyEquiv N.exteriorHomotopyEquiv (p' e'))
    (Hurewicz.monodromyInt hp' e')⁻¹ (surjective_inv (Hurewicz.monodromyInt_surjective hp' e'))
  refine ⟨n, P, isAlexanderPolynomial_complement_of_isOrder_of_mulEquiv K _
    (FundamentalGroup.mulEquivOfHomotopyEquiv N.exteriorHomotopyEquiv (p' e')) _ _ hP,
    nonempty_linearEquiv_quotient_of_homology_zero _ Φ₀ hΦ₀, ⟨g₁.trans iso⟩, fun i hi => ?_⟩
  obtain ⟨Φ, -⟩ := hΦ i
  have := N.subsingleton_singularHomology_cyclicCovering_exterior hp' i hi
  exact Φ.injective.subsingleton

/-- **The torsion of a knot exterior is the Alexander polynomial divided by `t - 1`.**  Let
`p : E → X` be a regular covering, with group `G` and path connected total space, of the
exterior `X` of a knot `K` in the 3-sphere with a finite CW structure, and `ψ` a homomorphism
from `G` onto the infinite cyclic group; let `φ : ℤ[G] → ℚ(t)` be the ring homomorphism that
sends `g` to the power `ψ(g)` of `t`.  Then the complex `ℚ(t) ⊗_φ C_*(E)` is acyclic, a
Reidemeister torsion of `X` with respect to `φ` exists, and every value of it is non-zero and
equal to `ε t ^ k Δ(t) / (t - 1)` for a sign `ε` and an integer `k`, for every Alexander
polynomial `Δ` of `K`. -/
theorem isReidemeisterTorsion_exterior_of_surjective (hp : IsQuotientCoveringMap p G)
    (ψ : G →* Multiplicative ℤ) (hψ : Function.Surjective ψ) :
    (Topology.CWComplex.twistedCellularChainComplex hp
        (laurentToRatFunc.comp (groupRingHom ψ))).Acyclic ∧
      (∃ τ, Topology.CWComplex.IsReidemeisterTorsion hp
        (laurentToRatFunc.comp (groupRingHom ψ)) τ) ∧
      ∀ τ, Topology.CWComplex.IsReidemeisterTorsion hp
          (laurentToRatFunc.comp (groupRingHom ψ)) τ →
        τ ≠ 0 ∧ ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial ↥K.complement Δ →
          ∃ (ε : ℤˣ) (k : ℤ),
            τ = ((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ k * laurentToRatFunc Δ /
              (RatFunc.X - 1) := by
  have := hp.toContinuousConstSMul
  obtain ⟨n, P, hA, h0, h1, h2⟩ := exists_homology_extendScalars_exterior K N hp ψ hψ
  have hdet : laurentToRatFunc P.det ≠ 0 := fun h =>
    hA.ne_zero_of_knot (laurentToRatFunc_injective (h.trans (map_zero _).symm))
  have hT1 : laurentToRatFunc (T 1 - 1) = RatFunc.X - 1 := by
    rw [map_sub, map_one, laurentToRatFunc_T, zpow_one]
  have ha : laurentToRatFunc (T 1 - 1) ≠ 0 := fun h =>
    TwistedAlexanderB.T_one_sub_one_ne_zero
      (laurentToRatFunc_injective (h.trans (map_zero _).symm))
  -- a value of the torsion exists
  have hex : ∃ τ, Topology.CWComplex.IsReidemeisterTorsion hp
      (laurentToRatFunc.comp (groupRingHom ψ)) τ := by
    obtain ⟨f⟩ := Topology.CWComplex.FundamentalFamily.nonempty_iff.2
      ⟨hp.isCoveringMap, hp.surjective⟩
    have hfin : ∀ n, Finite (Topology.RelCWComplex.cell (Set.univ : Set ↥N.exterior) n) :=
      fun n => Topology.RelCWComplex.FiniteType.finite_cell n
    obtain ⟨c, hc⟩ := Topology.RelCWComplex.exists_basis_extendScalars hp
      (laurentToRatFunc.comp (groupRingHom ψ)) f (fun _ _ => 1)
      (fun n => (Finite.equivFin (Topology.RelCWComplex.cell (Set.univ : Set ↥N.exterior)
        n)).symm)
    exact ⟨_, f, fun _ _ => 1, _, _, c, hc, rfl⟩
  -- every value is the torsion of a based complex over `ℤ[t, t⁻¹]` with the homology above
  have hτ : ∀ τ, Topology.CWComplex.IsReidemeisterTorsion hp
      (laurentToRatFunc.comp (groupRingHom ψ)) τ →
      (ExtendScalars.complex laurentToRatFunc (ExtendScalars.complex (groupRingHom ψ)
        (Topology.RelCWComplex.equivariantCellularComplex ℤ (Set.univ : Set ↥N.exterior) G
          fun g _ => hp.map_smul g))).Acyclic ∧
      ∃ u : ℤ[T;T⁻¹]ˣ, τ =
        laurentToRatFunc u * laurentToRatFunc P.det / laurentToRatFunc (T 1 - 1) := by
    intro τ h
    obtain ⟨k, d, m, hm, rfl⟩ := h.exists_basis_of_comp
    exact Torsion.exists_unit_acyclicTorsion_extendScalars_eq_det_div laurentToRatFunc _ d m hm
      (T 1 - 1) ha P hdet h0 h1 h2
  refine ⟨?_, hex, fun τ h => ?_⟩
  · obtain ⟨τ, h⟩ := hex
    exact (Topology.CWComplex.twistedCellularChainComplex_comp_acyclic_iff hp _ _).2 (hτ τ h).1
  · obtain ⟨-, u, rfl⟩ := hτ τ h
    have hu0 : laurentToRatFunc (u : ℤ[T;T⁻¹]) ≠ 0 := fun h0 =>
      u.ne_zero (laurentToRatFunc_injective (h0.trans (map_zero _).symm))
    refine ⟨div_ne_zero (mul_ne_zero hu0 hdet) ha, fun Δ hΔ => ?_⟩
    -- two Alexander polynomials of a knot differ by a unit, and the units are the `± t ^ j`
    have hassoc : Associated Δ P.det :=
      (hΔ.associated_or hA).elim id fun h' => h'.trans hA.associated_invert_of_knot
    obtain ⟨v, hv⟩ := hassoc
    obtain ⟨j, hj⟩ := LaurentPolynomial.int_isUnit_iff.1 (u * v).isUnit
    have hval : laurentToRatFunc (u : ℤ[T;T⁻¹]) * laurentToRatFunc P.det =
        laurentToRatFunc ((u * v : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * laurentToRatFunc Δ := by
      rw [← hv, Units.val_mul, ← map_mul, ← map_mul]
      congr 1
      ring
    rw [hval, hT1]
    rcases hj with hj | hj
    · refine ⟨1, j, ?_⟩
      rw [hj, laurentToRatFunc_T]
      simp
    · refine ⟨-1, j, ?_⟩
      rw [hj, map_neg, laurentToRatFunc_T]
      simp

end Alexander
