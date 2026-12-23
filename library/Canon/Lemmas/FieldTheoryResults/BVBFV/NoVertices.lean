/-
The boundary operator of a theory without vertices, and the Laplacian of the residual fields.
-/
import Canon.FieldTheoryResults.BVBFV.BoundaryOperator
import Canon.FieldTheoryResults.BVBFV.VertexSum
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates

/-!
# Theories without vertices

Without vertices the boundary operator is the differential of the fields, and on a boundary of
dimension zero it vanishes.  The Laplacian acts on series in `ħ` coefficient by coefficient.

## Main definitions

* `FieldTheoryResults.BVBFV.freeTheory`: the theory without vertices.

## Main results

* `FieldTheoryResults.BVBFV.boundaryOperator_free`: its boundary operator vanishes in dimension zero.
* `FieldTheoryResults.BVBFV.isFormalImage_coordinateLaplacian`: the Laplacian of a series in `ħ`.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section FreeTheory

variable {n : ℕ} (P : PolarisedManifold n) (ι : Type)

/-- The theory without vertices. -/
def freeTheory : BFLikeTheory n P.M (1 : ι → ℤ) where
  Monomial := Empty
  arity := Empty.elim
  field t := t.elim
  coeffDegree := Empty.elim
  coeff t := t.elim
  degree_eq t := t.elim
  isSmooth t := t.elim
  closed t := t.elim
  masterEquation _ _ _ _ := rfl

variable {P ι} {ρ : Type} {deg : ρ → ℕ}

/-- Without vertices the boundary operator has no perturbation. -/
theorem perturbationOperator_free (W : ResidualSpace P)
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing) :
    W.perturbationOperator (freeTheory P ι) F = 0 := by
  have h : ∀ k l, W.collapseTerm (freeTheory P ι) k F l = 0 := fun k l => by
    refine Finset.sum_eq_zero fun inA _ => List.sum_eq_zero fun x hx => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact Finset.sum_eq_zero fun Γ _ => (Γ.monomial 0).elim
    · rfl
  funext l
  ext K
  simp [ResidualSpace.perturbationOperator, h]

end FreeTheory

section Points

variable {P : PolarisedManifold 0} {ι ρ : Type} {deg : ρ → ℕ} {R : Type} [CommRing R]

/-- A linear map to a homogeneous part where it is zero. -/
theorem toDegreePart_eq_zero {W : GradedSpace.{0}} {m : ℤ} {X : Type} [AddCommGroup X] [Module ℝ X]
    (i : W.Index) (h : W.degree i = m) (φ : X →ₗ[ℝ] W.space i) (x : X) (hx : φ x = 0) :
    toDegreePart i h φ x = 0 := by
  rw [toDegreePart, LinearMap.comp_apply, hx, map_zero]

/-- On a boundary of dimension zero fields have no differential. -/
theorem derivation_of_dim_zero
    (F : List (compositeSpace 0 P.N ι ρ P.aPart deg).Point → R) :
    (deRhamField P ι ρ deg).derivation F = 0 := by
  have h : ∀ x : (compositeSpace 0 P.N ι ρ P.aPart deg).Point,
      (deRhamField P ι ρ deg).toFun x.1 x.2 = 0 := by
    rintro ⟨_ | ⟨inA, I, q⟩, α⟩
    · rfl
    · have h0 : ∀ β : sideForms 0 P.N (bif inA then P.aPart else P.aPartᶜ) (q + 1), β = 0 :=
        ResidualStates.sideForms_eq_zero (Nat.succ_ne_zero q)
      exact toDegreePart_eq_zero _ _ _ _ (h0 _)
  funext l
  induction l generalizing F with
  | nil => rfl
  | cons x l ih => simp [GradedLinearMap.derivation, GradedLinearMap.sumImage, h, ih,
    DFinsupp.sum_zero_index]

/-- There the boundary operator of the theory without vertices is zero. -/
theorem boundaryOperator_free (W : ResidualSpace P) :
    W.boundaryOperator (ρ := ρ) (deg := deg) (freeTheory P ι) = 0 := by
  funext F l
  simp [ResidualSpace.boundaryOperator, perturbationOperator_free, derivation_of_dim_zero]

/-- The image under the zero operator is zero. -/
theorem isFormalImage_zero {W : GradedSpace.{0}} {F F' : List W.Point → LaurentSeries ℂ} :
    IsFormalImage 0 F F' ↔ F' = 0 := by
  have h : ∀ l e (p : ℤ × ℕ), (PowerSeries.coeff p.2
      ((0 : (List W.Point → StateRing) → List W.Point → StateRing) (orderPart F p.1) l)).coeff
        e = 0 :=
    fun _ _ p => by simp
  simp only [IsFormalImage, h]
  refine ⟨fun h => funext fun l => ?_, ?_⟩
  · ext e
    simpa using (h l e).2
  · rintro rfl l e
    simp

end Points

section Laplacian

variable {n : ℕ} {P : PolarisedManifold n} {ι ρ : Type} {deg : ρ → ℕ} [Fintype ι]

/-- Images may be added. -/
theorem isFormalImage_add {W : GradedSpace.{0}}
    {T T' : (List W.Point → StateRing) → List W.Point → StateRing}
    {F G G' : List W.Point → LaurentSeries ℂ} (h : IsFormalImage T F G)
    (h' : IsFormalImage T' F G') : IsFormalImage (fun F => T F + T' F) F (G + G') := by
  intro l e
  have hadd : ∀ p : ℤ × ℕ,
      (PowerSeries.coeff p.2 ((T (orderPart F p.1) + T' (orderPart F p.1)) l)).coeff e = (PowerSeries.coeff p.2 (T (orderPart F p.1) l)).coeff e +
        (PowerSeries.coeff p.2 (T' (orderPart F p.1) l)).coeff e := fun p => by
    rw [Pi.add_apply, map_add]
    rfl
  simp only [hadd]
  refine ⟨((h l e).1.union (h' l e).1).subset fun p hp => ?_, ?_⟩
  · by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hp (by rw [hn.1, hn.2, add_zero])
  · rw [finsum_add_distrib (h l e).1 (h' l e).1, ← (h l e).2, ← (h' l e).2]
    rfl

/-- The Laplacian of a series in `ħ` is taken coefficient by coefficient. -/
theorem isFormalImage_coordinateLaplacian [Fintype ρ]
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ) :
    IsFormalImage (fun F l => hbarPower 1 2 * coordinateLaplacian F l) F
      (HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian F) := by
  have hk : ∀ (a : ℤ) (z : LaurentSeries ℂ) (e : ℤ),
      ((a : LaurentSeries ℂ) * z).coeff e = a * z.coeff e :=
    fun a z e => by rw [← zsmul_eq_mul, HahnSeries.coeff_smul, zsmul_eq_mul]
  have hval : ∀ (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) (e : ℤ) (p : ℤ × ℕ),
      (PowerSeries.coeff p.2 (hbarPower 1 2 * coordinateLaplacian (orderPart F p.1) l)).coeff e =
        if p = (e - 2, 0) then (coordinateLaplacian F l).coeff (e - 2) else 0 := by
    rintro l e ⟨e', K⟩
    have hc : ∀ z, constantCoefficient z e' = PowerSeries.C (hbarMonomial z e') := fun _ => rfl
    have h0 : coordinateLaplacian (orderPart F e') l =
        PowerSeries.C (hbarMonomial ((coordinateLaplacian F l).coeff e') e') := by
      simp only [coordinateLaplacian, orderPart, hc, HahnSeries.coeff_sum, hbarMonomial, map_sum,
        Finset.sum_mul, koszulSign, hk, map_mul, map_intCast, mul_assoc]
    have h1 : hbarPower 1 2 * coordinateLaplacian (orderPart F e') l =
        PowerSeries.C (hbarMonomial ((coordinateLaplacian F l).coeff e') (e' + 2)) := by
      rw [h0, hbarPower, ← map_mul, hbarMonomial, hbarMonomial, hbarMonomial, map_one, one_mul,
        mul_left_comm, ← LaurentPolynomial.T_add, add_comm 2 e']
    rw [h1, PowerSeries.coeff_C]
    rcases K with _ | K
    · rw [if_pos rfl, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T]
      refine (Finsupp.single_apply).trans ?_
      by_cases h : e' + 2 = e
      · obtain rfl : e' = e - 2 := by omega
        simp
      · rw [if_neg h, if_neg (by simp; omega)]
    · simp
  intro l e
  refine ⟨(Set.finite_singleton (e - 2, 0)).subset fun p hp => ?_, ?_⟩
  · by_contra h
    exact hp ((hval l e p).trans (if_neg h))
  · rw [finsum_eq_single _ (e - 2, 0) fun p hp => (hval l e p).trans (if_neg hp), hval, if_pos rfl]
    exact HahnSeries.coeff_single_mul.trans (one_mul _)

variable [Fintype ρ]
  (F G : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ)

theorem coordinateLaplacian_add :
    coordinateLaplacian (F + G) = coordinateLaplacian F + coordinateLaplacian G := by
  funext l
  simp only [coordinateLaplacian, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit F G in
theorem coordinateLaplacian_zero :
    coordinateLaplacian (0 : List (compositeSpace n P.N ι ρ P.aPart deg).Point →
      LaurentSeries ℂ) = 0 := by
  funext l
  simp [coordinateLaplacian]

theorem coordinateLaplacian_smul (z : LaurentSeries ℂ) :
    coordinateLaplacian (z • F) = z • coordinateLaplacian F := by
  funext l
  simp only [coordinateLaplacian, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm z]

end Laplacian

end FieldTheoryResults.BVBFV
