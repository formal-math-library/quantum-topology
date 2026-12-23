/-
Vanishing of twisted relative second cohomology when twisted homology is torsion.
-/
import Canon.Lemmas.CassonGordon.Twisted.Cohomology
import Canon.Lemmas.Algebra.FreeSubmodule

/-!
# Vanishing of twisted relative cohomology

If the twisted homology of `X` is torsion in degrees one and two and that of `S` in degrees zero
and one, then so is the twisted cohomology of `(X, S)` in degree two, and the empty matrix is a
twisted intersection matrix of `(X, S)`.

## Main results

* `Knot.CassonGordon.exists_twistedDifferential_eq_smul`: a cocycle is a coboundary up to a
  nonzero scalar when homology is torsion.
* `Knot.CassonGordon.isBasisMatrix_zero_of_torsion`: the empty matrix.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

/-- A functional vanishing on the kernel of `d₂` factors through it up to a scalar, when that
scalar carries the kernel of `d₁` into the image of `d₂`. -/
theorem exists_comp_eq_smul_of_torsion {R C₂ C₁ C₀ : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₁] [Module R C₁]
    [AddCommGroup C₀] [Module R C₀] [Module.Free R C₀] (d₂ : C₂ →ₗ[R] C₁) (d₁ : C₁ →ₗ[R] C₀)
    (hd : ∀ c, d₁ (d₂ c) = 0) {ρ : R} (hr : ∀ c, d₁ c = 0 → ρ • c ∈ LinearMap.range d₂)
    (ψ : C₂ →ₗ[R] R) (hψ : LinearMap.ker d₂ ≤ LinearMap.ker ψ) :
    ∃ η : C₁ →ₗ[R] R, η ∘ₗ d₂ = ρ • ψ := by
  let ψ' := (LinearMap.ker d₂).liftQ ψ hψ ∘ₗ d₂.quotKerEquivRange.symm.toLinearMap
  have hψ' : ∀ x, ψ' ⟨d₂ x, x, rfl⟩ = ψ x := fun x =>
    congrArg ((LinearMap.ker d₂).liftQ ψ hψ) (d₂.quotKerEquivRange_symm_apply_image x _)
  obtain ⟨η, hη⟩ := LinearMap.exists_comp_subtype_eq_of_free d₁
    (ψ' ∘ₗ (ρ • (LinearMap.ker d₁).subtype).codRestrict (LinearMap.range d₂) fun c => hr c c.2)
  refine ⟨η, LinearMap.ext fun x => ?_⟩
  refine (LinearMap.congr_fun hη ⟨d₂ x, hd x⟩).trans ?_
  rw [LinearMap.smul_apply, ← hψ', ← map_smul]
  rfl

variable {X : Type} [TopologicalSpace X]

/-- **A twisted cocycle is a coboundary up to a nonzero scalar** when the twisted homology is
torsion in its degree and the one below. -/
theorem exists_twistedDifferential_eq_smul {R : Type} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (u : singularCochain X R 1) (k : ℕ)
    (hd : ∀ c, twistedBoundary u k (twistedBoundary u (k + 1) c) = 0) {ρ ρ' : R}
    (hr : ∀ c, twistedBoundary u k c = 0 →
      ρ • c ∈ LinearMap.range (twistedBoundary u (k + 1)))
    (hρ' : ρ' ≠ 0) (hr' : ∀ c, twistedBoundary u (k + 1) c = 0 →
      ρ' • c ∈ LinearMap.range (twistedBoundary u (k + 2)))
    {ψ : singularCochain X R (k + 1)} (hψ : twistedDifferential u (k + 1) ψ = 0) :
    ∃ η : singularCochain X R k, twistedDifferential u k η = ρ • ψ := by
  obtain ⟨η, hη⟩ := exists_comp_eq_smul_of_torsion (twistedBoundary u (k + 1))
    (twistedBoundary u k) hd hr (Finsupp.linearCombination R ψ) fun c hc => by
      obtain ⟨y, hy⟩ := hr' c hc
      have h := (congrArg (Finsupp.linearCombination R ψ) hy).symm.trans
        (linearCombination_twistedDifferential u (k + 1) ψ y).symm
      rw [hψ, map_smul, Finsupp.linearCombination_zero, LinearMap.zero_apply, smul_eq_mul,
        mul_eq_zero] at h
      exact h.resolve_left hρ'
  have heq : Finsupp.linearCombination R (fun σ => η (Finsupp.single σ 1)) = η :=
    Finsupp.lhom_ext fun σ r => by
      rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single_one]
  refine ⟨fun σ => η (Finsupp.single σ 1), funext fun σ => ?_⟩
  have h := linearCombination_twistedDifferential u k (fun σ => η (Finsupp.single σ 1))
    (Finsupp.single σ 1)
  rw [Finsupp.linearCombination_single, one_smul] at h
  refine h.trans ((LinearMap.congr_fun heq _).trans ((LinearMap.congr_fun hη _).trans ?_))
  rw [LinearMap.smul_apply, Finsupp.linearCombination_single, one_smul, Pi.smul_apply]

/-- **The empty matrix is a twisted intersection matrix** of `(X, S)` when the twisted homology of
`X` is torsion in degrees one and two and that of `S` in degrees zero and one. -/
theorem isBasisMatrix_zero_of_torsion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} [NeZero m] {a : singularCochain X (ZMod m × ℤ) 1}
    (hX : ∀ x : X, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
    (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) {S : Set X}
    (h₁ : ∃ ρ : ℂ[T;T⁻¹], ρ ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ ℂ[T;T⁻¹],
      twistedBoundary (multiplier a) 1 c = 0 →
        ρ • c ∈ LinearMap.range (twistedBoundary (multiplier a) 2))
    (h₂ : ∃ ρ : ℂ[T;T⁻¹], ρ ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ ℂ[T;T⁻¹],
      twistedBoundary (multiplier a) 2 c = 0 →
        ρ • c ∈ LinearMap.range (twistedBoundary (multiplier a) 3))
    (hS₀ : ∃ ρ : ℂ[T;T⁻¹], ρ ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of S)) _⦋0⦌ →₀ ℂ[T;T⁻¹],
      ρ • c ∈ LinearMap.range
        (twistedBoundary (multiplier fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) 1))
    (hS₁ : ∃ ρ : ℂ[T;T⁻¹], ρ ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of S)) _⦋1⦌ →₀ ℂ[T;T⁻¹],
      twistedBoundary (multiplier fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) 1 c = 0 →
        ρ • c ∈ LinearMap.range
          (twistedBoundary (multiplier fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) 2))
    (z : singularChain X 4) :
    IsTwistedIntersectionMatrix.IsBasisMatrix S a z (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) := by
  have := Skein.isPrincipalIdealRing_laurentPolynomial ℂ
  obtain ⟨ρ₁, hρ₁, hr₁⟩ := h₁
  obtain ⟨ρ₂, hρ₂, hr₂⟩ := h₂
  obtain ⟨σ₀, hσ₀, hs₀⟩ := hS₀
  obtain ⟨σ₁, hσ₁, hs₁⟩ := hS₁
  refine ⟨Nat.pos_of_neZero m, ha, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    fun ψ hψ => ⟨σ₀ * ρ₁, Fin.elim0, mul_ne_zero hσ₀ hρ₁, ?_⟩,
    fun b _ => funext fun i => i.elim0⟩
  obtain ⟨η, hη⟩ := exists_twistedDifferential_eq_smul (multiplier a) 1
    (twistedBoundary_twistedBoundary hX ha 1) hr₁ hρ₂ hr₂
    ((twistedDifferential_monomial a ψ).trans hψ.2)
  obtain ⟨κ, hκ⟩ := exists_twistedDifferential_eq_smul
    (multiplier fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) 0 (fun _ => rfl)
    (fun c _ => hs₀ c) hσ₁ hs₁ (ψ := restrictCochain S 1 η) (by
      rw [multiplier_comp, ← restrictCochain_twistedDifferential, hη, map_smul,
        restrictCochain_eq_zero_iff.2 hψ.1, smul_zero])
  refine ⟨σ₀ • η - twistedDifferential (multiplier a) 0 (extendByZero S κ),
    restrictCochain_eq_zero_iff.1 ?_, ?_⟩
  · rw [map_sub, map_smul, restrictCochain_twistedDifferential,
      show restrictCochain S 0 (extendByZero S κ) = κ from
        funext (extendByZero_singularSimplexMap κ), ← multiplier_comp, hκ, sub_self]
  · rw [← twistedDifferential_monomial]
    change twistedDifferential (multiplier a) 1 _ = _
    rw [map_sub, map_smul, twistedDifferential_twistedDifferential hX ha, sub_zero, hη]
    funext σ
    simp [mul_assoc]

end Knot.CassonGordon
