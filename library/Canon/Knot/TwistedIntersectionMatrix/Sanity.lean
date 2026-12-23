/-
Tests for twisted intersection matrices.
-/
import Canon.Knot.TwistedIntersectionMatrix
import Canon.Lemmas.Knot.RankOnePair
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Knot.TwistedPairing
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Lemmas.Manifold.TorusCubeCup
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Tests for twisted intersection matrices

* The monomial of `ℤ/m × ℤ` is multiplicative, with `(1, 3)` for `m = 4` giving `i t³`; the
  conjugation is an involutive ring map sending `c tᵏ` to `c̄ t⁻ᵏ`, and inverts every monomial.
* For the zero cocycle the twisted coboundary, cocycles, coboundaries and pairing are the
  ordinary ones; for any cocycle two coboundaries in a row vanish.
* The pairing of a coboundary with a cocycle vanishes on a relative cycle; on one simplex it
  carries the back face along the edge from the vertex `0` to the vertex `2`.
* Relative to the whole space only the empty matrix occurs, and only for a cocycle; a matrix
  may be rescaled by a nonzero scalar.
* The disc bundle of the quadric, a compact 4-manifold, has the matrix `(-2)` relative to its
  boundary and not the empty one, and so for every exact character.
* The form of the source: on a chain with boundary in `S` a matrix is hermitian
  (`conjugate_apply`), it does not change when representatives change by coboundaries
  (`add_twistedCoboundary`) or the character by a coboundary (`iff_gauge`), two matrices have the
  same size (`size_eq`) and are congruent over the rational functions (`congr_apply`).
* The twist matters: on the 4-torus a character of degree one on the first coordinate has only
  the empty matrix, and the zero character does not (`torus_empty_iff`, `not_torus_zero_empty`);
  a point has only the empty matrix (`point_iff`).
-/

namespace Knot

open scoped LaurentPolynomial Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Set

noncomputable section

namespace IsTwistedIntersectionMatrix

variable {X : Type} [TopologicalSpace X] {m : ℕ}

section Coefficients

theorem monomial_one_three :
    monomial ((1, 3) : ZMod 4 × ℤ) = LaurentPolynomial.C Complex.I * LaurentPolynomial.T 3 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I * ((1 : ZMod 4).val : ℕ) / (4 : ℕ)) =
      Real.pi / 2 * Complex.I := by
    rw [show (1 : ZMod 4).val = 1 from rfl]
    push_cast
    ring
  rw [monomial, h, Complex.exp_pi_div_two_mul_I]

theorem conjugate_C_mul_T (c : ℂ) (k : ℤ) :
    conjugate (LaurentPolynomial.C c * LaurentPolynomial.T k) =
      LaurentPolynomial.C (starRingEnd ℂ c) * LaurentPolynomial.T (-k) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T, conjugate,
    AddMonoidAlgebra.mapRingHom_single]
  simp [LaurentPolynomial.single_eq_C_mul_T]

theorem conjugate_monomial_mul [NeZero m] (x : ZMod m × ℤ) :
    conjugate (monomial x) * monomial x = 1 := by
  have hu : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * x.1.val / m)) *
      Complex.exp (2 * Real.pi * Complex.I * x.1.val / m) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    ring
  rw [monomial, conjugate_C_mul_T, mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add, hu,
    neg_add_cancel, LaurentPolynomial.T_zero, map_one, one_mul]

end Coefficients

section Coboundary

theorem twistedCoboundary_zero {k : ℕ} (φ : singularCochain X ℂ[T;T⁻¹] k) :
    twistedCoboundary (0 : singularCochain X (ZMod m × ℤ) 1) φ =
      singularCoboundary ℤ X ℂ[T;T⁻¹] k φ := by
  funext σ
  rw [singularCoboundary_apply, Fin.sum_univ_succ (n := k + 1)]
  simp [twistedCoboundary, monomial_zero]

theorem twistedCoboundary_mul (a : singularCochain X (ZMod m × ℤ) 1) {k : ℕ} (c : ℂ[T;T⁻¹])
    (φ : singularCochain X ℂ[T;T⁻¹] k) :
    twistedCoboundary a (fun σ => c * φ σ) = fun σ => c * twistedCoboundary a φ σ := by
  funext σ
  simp only [twistedCoboundary, mul_add, Finset.mul_sum, mul_smul_comm]
  ring

theorem twistedCoboundary_const :
    twistedCoboundary (fun _ => (1, 3) : singularCochain PUnit (ZMod 4 × ℤ) 1) (k := 0)
      (fun _ => 1) = fun _ => LaurentPolynomial.C Complex.I * LaurentPolynomial.T 3 - 1 := by
  funext σ
  simp [twistedCoboundary, monomial_one_three, sub_eq_add_neg]

theorem twistedCocycles_zero (S : Set X) :
    twistedCocycles S (0 : singularCochain X (ZMod m × ℤ) 1) =
      (relativeCocycles ℤ X ℂ[T;T⁻¹] S 2 : Set _) := by
  ext φ
  simp [twistedCocycles, twistedCoboundary_zero, relativeCocycles, singularCocyclesB,
    LinearMap.mem_ker]

theorem twistedCoboundaries_zero (S : Set X) :
    twistedCoboundaries S (0 : singularCochain X (ZMod m × ℤ) 1) =
      (relativeCoboundaries ℤ X ℂ[T;T⁻¹] S 2 : Set _) := by
  ext φ
  simp [twistedCoboundaries, twistedCoboundary_zero, relativeCoboundaries]

end Coboundary

section Pairing

theorem twistedPairing_zero (z : singularChain X 4) (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    twistedPairing (0 : singularCochain X (ZMod m × ℤ) 1) z φ ψ =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℤ ℂ[T;T⁻¹]) 2 2 φ (fun σ => conjugate (ψ σ))) z := by
  simp only [twistedPairing, Pi.zero_apply, monomial_zero, one_mul]
  rfl

theorem twistedPairing_mul_left (a : singularCochain X (ZMod m × ℤ) 1) (z : singularChain X 4)
    (c : ℂ[T;T⁻¹]) (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    twistedPairing a z (fun σ => c * φ σ) ψ = c * twistedPairing a z φ ψ := by
  simp only [twistedPairing, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
    mul_assoc, mul_smul_comm]

theorem twistedPairing_mul_right (a : singularCochain X (ZMod m × ℤ) 1) (z : singularChain X 4)
    (c : ℂ[T;T⁻¹]) (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    twistedPairing a z φ (fun σ => c * ψ σ) = conjugate c * twistedPairing a z φ ψ := by
  simp only [twistedPairing, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
    mul_smul_comm, conjugate_mul]
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem twistedPairing_coboundary [NeZero m] {S : Set X}
    {a : singularCochain X (ZMod m × ℤ) 1} (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    {z : singularChain X 4} (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    {η : singularCochain X ℂ[T;T⁻¹] 1} (hη : η ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S 1)
    {ψ : singularCochain X ℂ[T;T⁻¹] 2} (hψ : twistedCoboundary a ψ = 0) :
    twistedPairing a z (twistedCoboundary a η) ψ = 0 := by
  have hη' := mem_relativeCochains_iff_forall.1 hη
  let h : singularCochain X ℂ[T;T⁻¹] 3 := fun σ =>
    η ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 3).op σ) *
      conjugate (monomial (a ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 3).op σ)) *
        ψ ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 3).op σ))
  have hh : IsVanishingOn h S := fun σ hσ => by
    have h0 := hη' ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 3).op σ) fun s => by
      rw [← SingularSimplex.ofMap_toMap σ]
      exact hσ (stdSimplex.map (frontFace 1 3).toOrderHom s)
    simp only [h, h0, zero_mul]
  have key : twistedPairing a z (twistedCoboundary a η) ψ =
      Finsupp.linearCombination ℤ (singularCoboundary ℤ X ℂ[T;T⁻¹] 3 h) z := by
    refine congrArg (fun f => Finsupp.linearCombination ℤ f z) (funext fun σ => ?_)
    have h1 := congrFun hψ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)
    have h2 := congrFun (LinearMap.mem_ker.1 ha)
      ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op σ)
    rw [singularCoboundary_apply] at h2 ⊢
    simp only [h, twistedCoboundary, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.reduceAdd,
      SimplicialObject.δ, sset_map_map, Fin.reduceSucc, Pi.zero_apply] at h1 h2 ⊢
    simp only [show frontFace 1 2 ≫ frontFace 2 4 =
        frontFace 1 4 from by decide,
      show SimplexCategory.δ (0 : Fin 3) ≫ frontFace 2 4 =
        frontFace 1 3 ≫ SimplexCategory.δ (0 : Fin 5) from by decide,
      show SimplexCategory.δ (1 : Fin 3) ≫ frontFace 2 4 =
        frontFace 1 3 ≫ SimplexCategory.δ (1 : Fin 5) from by decide,
      show SimplexCategory.δ (2 : Fin 3) ≫ frontFace 2 4 =
        frontFace 1 4 from by decide,
      show frontFace 1 3 ≫ SimplexCategory.δ (2 : Fin 5) =
        frontFace 1 4 from by decide,
      show frontFace 1 3 ≫ SimplexCategory.δ (3 : Fin 5) =
        frontFace 1 4 from by decide,
      show frontFace 1 3 ≫ SimplexCategory.δ (4 : Fin 5) =
        frontFace 1 4 from by decide,
      show SimplexCategory.δ (0 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) =
        backFace 2 4 from by decide,
      show backFace 2 3 ≫ SimplexCategory.δ (0 : Fin 5) =
        backFace 2 4 from by decide,
      show backFace 2 3 ≫ SimplexCategory.δ (1 : Fin 5) =
        backFace 2 4 from by decide,
      show backFace 2 3 ≫ SimplexCategory.δ (2 : Fin 5) =
        SimplexCategory.δ (1 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) from by decide,
      show backFace 2 3 ≫ SimplexCategory.δ (3 : Fin 5) =
        SimplexCategory.δ (2 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) from by decide,
      show backFace 2 3 ≫ SimplexCategory.δ (4 : Fin 5) =
        SimplexCategory.δ (3 : Fin 4) ≫ SimplexCategory.δ (0 : Fin 5) from by decide] at h1 h2 ⊢
    set a₀₁ := a ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 4).op σ)
    set a₁₂ := a ((TopCat.toSSet.obj (TopCat.of X)).map
      (frontFace 1 3 ≫ SimplexCategory.δ (0 : Fin 5)).op σ)
    set a₀₂ := a ((TopCat.toSSet.obj (TopCat.of X)).map
      (frontFace 1 3 ≫ SimplexCategory.δ (1 : Fin 5)).op σ)
    have hε : a₀₂ = a₀₁ + a₁₂ := by
      simp at h2
      linear_combination (norm := module) (-1 : ℤ) • h2
    have h1' := congrArg conjugate h1
    simp only [conjugate_add, conjugate_mul, conjugate_zero, conjugate_zsmul] at h1'
    rw [hε, monomial_add]
    simp only [conjugate_mul]
    linear_combination (norm := (simp; ring))
      η ((TopCat.toSSet.obj (TopCat.of X)).map
          (frontFace 1 3 ≫ SimplexCategory.δ (0 : Fin 5)).op σ) *
          conjugate (monomial a₁₂) *
          conjugate (ψ ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 4).op σ)) *
          conjugate_monomial_mul a₀₁ +
        η ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 4).op σ) *
          conjugate (monomial a₀₁) * h1'
  rw [key, linearCombination_singularCoboundary_eq, hh.linearCombination_eq_zero hz]

theorem twistedPairing_coboundary_vertex :
    twistedPairing
      (singularCoboundary ℤ (stdSimplex ℝ (Fin 5)) (ZMod 4 × ℤ) 0
        (fun τ => if (SingularSimplex.toMap τ default).1 2 = 1 then (1, 5) else 0))
      (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1)
      (fun _ => 1) (fun _ => 1) =
      LaurentPolynomial.C (-Complex.I) * LaurentPolynomial.T (-5) := by
  let X : Type := stdSimplex ℝ (Fin 5)
  let g : singularCochain X (ZMod 4 × ℤ) 0 := fun τ =>
    if (SingularSimplex.toMap τ default).1 2 = 1 then (1, 5) else 0
  change twistedPairing (singularCoboundary ℤ X (ZMod 4 × ℤ) 0 g)
    (Finsupp.single (SingularSimplex.ofMap (ContinuousMap.id _)) 1) _ _ = _
  have he : singularCoboundary ℤ X (ZMod 4 × ℤ) 0 g
      ((TopCat.toSSet.obj (TopCat.of X)).δ 1
        ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 2 4).op
          (SingularSimplex.ofMap (ContinuousMap.id _)))) = (1, 5) := by
    rw [singularCoboundary_apply, Fin.sum_univ_two]
    simp only [SimplicialObject.δ, sset_map_map, g]
    rw [show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) ≫ frontFace 2 4 =
        SimplexCategory.const ⦋0⦌ ⦋4⦌ 2 from by decide,
      show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) ≫ frontFace 2 4 =
        SimplexCategory.const ⦋0⦌ ⦋4⦌ 0 from by decide]
    change (-1 : ℤ) ^ 0 • (if (stdSimplex.map _ default : X).1 2 = 1 then _ else _) +
      (-1 : ℤ) ^ 1 • (if (stdSimplex.map _ default : X).1 2 = 1 then _ else _) = _
    have hd : (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex 0 := Subsingleton.elim _ _
    erw [hd, stdSimplex.map_vertex, stdSimplex.map_vertex]
    change (-1 : ℤ) ^ 0 • (if (stdSimplex.vertex (2 : Fin 5) : X).1 2 = 1 then _ else _) +
      (-1 : ℤ) ^ 1 • (if (stdSimplex.vertex (0 : Fin 5) : X).1 2 = 1 then _ else _) = _
    simp
  rw [twistedPairing, Finsupp.linearCombination_single, one_smul, he, one_mul, mul_one, monomial,
    conjugate_C_mul_T]
  rw [show ((1, 5) : ZMod 4 × ℤ).1.val = 1 from rfl,
    show (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / (4 : ℕ)) = Real.pi / 2 * Complex.I by
      push_cast; ring,
    Complex.exp_pi_div_two_mul_I, Complex.conj_I]

end Pairing

section Matrices

theorem isTwistedIntersectionMatrix_univ_iff (a : singularCochain X (ZMod m × ℤ) 1)
    (z : singularChain X 4) {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) :
    IsBasisMatrix Set.univ a z A ↔
      0 < m ∧ a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1 ∧ k = 0 := by
  have h0 : ∀ {n : ℕ} {φ : singularCochain X ℂ[T;T⁻¹] n},
      φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] Set.univ n → φ = 0 := fun hφ =>
    funext fun σ => mem_relativeCochains_iff_forall.1 hφ σ fun _ => mem_univ _
  have hzero : (0 : singularCochain X ℂ[T;T⁻¹] 2) ∈ twistedCoboundaries Set.univ a :=
    ⟨0, Submodule.zero_mem _, funext fun σ => by simp [twistedCoboundary]⟩
  constructor
  · rintro ⟨hm, ha, φ, hφ, -, -, hind⟩
    refine ⟨hm, ha, ?_⟩
    by_contra hk
    have h := hind (fun _ => 1) (by
      convert hzero using 1
      funext σ
      simp [fun i => h0 (hφ i).1])
    exact one_ne_zero (congrFun h ⟨0, Nat.pos_of_ne_zero hk⟩)
  · rintro ⟨hm, ha, rfl⟩
    refine ⟨hm, ha, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun ψ hψ => ?_,
      fun b _ => funext fun i => i.elim0⟩
    refine ⟨1, fun i => i.elim0, one_ne_zero, ?_⟩
    convert hzero using 1
    funext σ
    simp [h0 hψ.1]

theorem not_isTwistedIntersectionMatrix_const {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) :
    ¬ IsBasisMatrix Set.univ
      (fun _ => (0, 1) : singularCochain PUnit (ZMod 2 × ℤ) 1) 0 A := by
  rw [isTwistedIntersectionMatrix_univ_iff]
  rintro ⟨-, h, -⟩
  have h2 := congrFun (LinearMap.mem_ker.1 h)
    (SingularSimplex.ofMap (ContinuousMap.const _ PUnit.unit))
  rw [singularCoboundary_apply, Fin.sum_univ_three] at h2
  simp at h2

theorem not_isTwistedIntersectionMatrix_order_zero {S : Set X}
    (a : singularCochain X (ZMod 0 × ℤ) 1) (z : singularChain X 4) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) : ¬ IsBasisMatrix S a z A :=
  fun h => lt_irrefl 0 h.1

theorem isTwistedIntersectionMatrix_smul {S : Set X} {a : singularCochain X (ZMod m × ℤ) 1}
    {z : singularChain X 4} {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (h : IsBasisMatrix S a z A) {c : ℂ[T;T⁻¹]} (hc : c ≠ 0) :
    IsBasisMatrix S a z ((c * conjugate c) • A) := by
  obtain ⟨hm, ha, φ, hφ, hA, hspan, hind⟩ := h
  refine ⟨hm, ha, fun i σ => c * φ i σ, fun i => ⟨?_, ?_⟩, fun i j => ?_, fun ψ hψ => ?_,
    fun b hb => ?_⟩
  · exact mem_relativeCochains_iff_forall.2 fun σ hσ => by
      dsimp only
      rw [mem_relativeCochains_iff_forall.1 (hφ i).1 σ hσ, mul_zero]
  · rw [twistedCoboundary_mul, (hφ i).2]
    funext σ
    exact mul_zero c
  · rw [twistedPairing_mul_left, twistedPairing_mul_right, Matrix.smul_apply, hA, smul_eq_mul]
    ring
  · obtain ⟨c', b, hc', η, hη, hδ⟩ := hspan ψ hψ
    refine ⟨c * c', b, mul_ne_zero hc hc', fun σ => c * η σ,
      mem_relativeCochains_iff_forall.2 fun σ hσ => by
        rw [mem_relativeCochains_iff_forall.1 hη σ hσ, mul_zero], ?_⟩
    rw [twistedCoboundary_mul, hδ]
    funext σ
    rw [mul_sub, Finset.mul_sum]
    exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun i _ => by ring)
  · have h' := hind (fun i => b i * c) (by simpa [mul_assoc] using hb)
    exact funext fun i => (mul_eq_zero.1 (congrFun h' i)).resolve_right hc

theorem not_isTwistedIntersectionMatrix_of_twistedPairing_ne_zero [NeZero m] {S : Set X}
    {a : singularCochain X (ZMod m × ℤ) 1} {z : singularChain X 4}
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    {φ : singularCochain X ℂ[T;T⁻¹] 2} (hφ : φ ∈ twistedCocycles S a)
    (hp : twistedPairing a z φ φ ≠ 0) (A : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) :
    ¬ IsBasisMatrix S a z A := by
  rintro ⟨-, ha, φ', -, -, hspan, -⟩
  obtain ⟨c, b, hc, η, hη, hδ⟩ := hspan φ hφ
  have h := twistedPairing_coboundary ha hz hη hφ.2
  simp only [hδ, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
  rw [twistedPairing_mul_left] at h
  exact mul_ne_zero hc hp h

theorem exists_isTwistedIntersectionMatrix_quadric :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W 4),
      T2Space W ∧ CompactSpace W ∧ Manifold.IsFundamentalCycle oW z ∧
      IsTwistedIntersectionMatrix oW
        (0 : singularCochain W (ZMod 2 × ℤ) 1) z !![(-2 : ℂ[T;T⁻¹])] ∧
      IsTwistedIntersectionMatrix oW
        (0 : singularCochain W (ZMod 2 × ℤ) 1) z
        (((LaurentPolynomial.T 1 - 1) * conjugate (LaurentPolynomial.T 1 - 1)) •
          !![(-2 : ℂ[T;T⁻¹])]) ∧
      (∀ A : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹],
        ¬ IsTwistedIntersectionMatrix oW (0 : singularCochain W (ZMod 2 × ℤ) 1) z A) ∧
      ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]),
        ¬ IsTwistedIntersectionMatrix (-oW) (0 : singularCochain W (ZMod 2 × ℤ) 1) z A ∧
        ¬ IsTwistedIntersectionMatrix oW (0 : singularCochain W (ZMod 2 × ℤ) 1) 0 A := by
  obtain ⟨W, _, _, _, oW, z, g, κ, hT2, hcpt, hz, -, hgen, hκ, hval⟩ :=
    RankOnePair.exists_manifold
  obtain ⟨hκ1, hκ2⟩ := Submodule.mem_inf.1 hκ
  let f : ℝ →+ ℂ[T;T⁻¹] := ((LaurentPolynomial.C).comp Complex.ofRealHom).toAddMonoidHom
  have hf : ∀ r, conjugate (f r) = f r := fun r => by simp [f, conjugate_C]
  let φ : singularCochain W ℂ[T;T⁻¹] 2 := fun σ => f (κ σ)
  have ha : (0 : singularCochain W (ZMod 2 × ℤ) 1) ∈ singularCocyclesB ℤ W (ZMod 2 × ℤ) 1 :=
    Submodule.zero_mem _
  have hφ : φ ∈ twistedCocycles ((𝓡∂ 4).boundary W) (0 : singularCochain W (ZMod 2 × ℤ) 1) := by
    refine ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
    · simp only [φ, mem_relativeCochains_iff_forall.1 hκ1 σ hσ, map_zero]
    · funext σ
      have h := congrFun (LinearMap.mem_ker.1 hκ2) σ
      rw [twistedCoboundary_zero, singularCoboundary_apply]
      rw [singularCoboundary_apply] at h
      simp only [φ, ← map_zsmul, ← map_sum]
      rw [h]
      exact map_zero f
  have hp : twistedPairing (0 : singularCochain W (ZMod 2 × ℤ) 1) z φ φ = -2 := by
    rw [twistedPairing_zero, ← show f (-2) = (-2 : ℂ[T;T⁻¹]) by simp [f, map_ofNat], ← hval]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zsmul, cochainCup_apply,
      φ, hf, LinearMap.mul_apply']
    simp [f]
  have hb : singularChainBoundary W 4 z ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 3 := hz.2.1
  have hne : ∀ c : ℂ[T;T⁻¹], c ≠ 0 →
      (fun σ => c * φ σ) ∉
        twistedCoboundaries ((𝓡∂ 4).boundary W) (0 : singularCochain W (ZMod 2 × ℤ) 1) := by
    rintro c hc ⟨η, hη, hδ⟩
    have h := twistedPairing_coboundary ha hb hη hφ.2
    rw [hδ, twistedPairing_mul_left, hp] at h
    refine hc ((mul_eq_zero.1 h).resolve_right fun h2 => ?_)
    have h3 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1) h2
    rw [← map_ofNat LaurentPolynomial.C 2] at h3
    simp at h3
  set c₀ := Finsupp.linearCombination ℤ φ g with hc₀
  have hc₀0 : c₀ ≠ 0 := fun h => by
    obtain ⟨η, hη, hδ⟩ := RankOnePair.exists_coboundary_eq hgen
      (θ := φ) (by simpa [twistedCocycles_zero] using hφ) h
    exact hne 1 one_ne_zero ⟨η, hη, by simpa [twistedCoboundary_zero] using hδ⟩
  have hA : IsBasisMatrix ((𝓡∂ 4).boundary W)
      (0 : singularCochain W (ZMod 2 × ℤ) 1) z !![(-2 : ℂ[T;T⁻¹])] := by
    refine ⟨two_pos, ha, fun _ => φ, fun _ => hφ, fun i j => by fin_cases i; fin_cases j; simp [hp],
      fun ψ hψ => ?_, fun b h => ?_⟩
    · refine ⟨c₀, fun _ => Finsupp.linearCombination ℤ ψ g, hc₀0, ?_⟩
      rw [twistedCocycles_zero, SetLike.mem_coe] at hψ
      have hφ' := hφ
      rw [twistedCocycles_zero, SetLike.mem_coe] at hφ'
      obtain ⟨η, hη, hδ⟩ := RankOnePair.exists_coboundary_eq hgen
        (θ := fun σ => c₀ * ψ σ - Finsupp.linearCombination ℤ ψ g * φ σ)
        (by
          have h1 : (fun σ => c₀ * ψ σ) ∈ twistedCocycles ((𝓡∂ 4).boundary W)
              (0 : singularCochain W (ZMod 2 × ℤ) 1) := by
            rw [← SetLike.mem_coe, ← twistedCocycles_zero (m := 2)] at hψ
            exact ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
              rw [mem_relativeCochains_iff_forall.1 hψ.1 σ hσ, mul_zero],
              by rw [twistedCoboundary_mul, hψ.2]; funext σ; exact mul_zero c₀⟩
          have h2 : (fun σ => Finsupp.linearCombination ℤ ψ g * φ σ) ∈
              twistedCocycles ((𝓡∂ 4).boundary W) (0 : singularCochain W (ZMod 2 × ℤ) 1) :=
            ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
              rw [mem_relativeCochains_iff_forall.1 hφ.1 σ hσ, mul_zero],
              by rw [twistedCoboundary_mul, hφ.2]; funext σ; exact mul_zero _⟩
          rw [twistedCocycles_zero, SetLike.mem_coe] at h1 h2
          exact Submodule.sub_mem _ h1 h2)
        (by
          simp only [hc₀, Finsupp.linearCombination_apply, Finsupp.sum, smul_sub,
            Finset.sum_sub_distrib, ← mul_smul_comm, ← Finset.mul_sum]
          ring)
      exact ⟨η, hη, by simpa [twistedCoboundary_zero] using hδ⟩
    · funext i
      rw [Subsingleton.elim i 0]
      by_contra hb0
      exact hne (b 0) hb0 (by simpa using h)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [twistedPairing, map_zero] at hp
    have h3 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1) hp
    rw [← map_ofNat LaurentPolynomial.C 2] at h3
    simp at h3
  obtain ⟨τ, -⟩ := Finsupp.support_nonempty_iff.2 hz0
  have hne' : Nonempty W :=
    ⟨TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋4⦌) τ (stdSimplex.vertex 0)⟩
  obtain ⟨x, hx⟩ := ((𝓡∂ 4).dense_interior (M := W)).nonempty
  refine ⟨W, inferInstance, inferInstance, inferInstance, oW, z, hT2, hcpt, hz,
    ⟨hT2, hcpt, hz, hA⟩,
    ⟨hT2, hcpt, hz, isTwistedIntersectionMatrix_smul hA ?_⟩, fun A h => ?_,
    fun k A => ⟨fun h => hz.not_neg_orientation hx h.2.2.1, fun h => h.2.2.1.ne_zero hx rfl⟩⟩
  · intro h
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 2 two_ne_zero)) h
    simp at h1
    norm_num at h1
  · refine not_isTwistedIntersectionMatrix_of_twistedPairing_ne_zero hb hφ ?_ A h.2.2.2
    rw [hp]
    intro h2
    have h3 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1) h2
    rw [← map_ofNat LaurentPolynomial.C 2] at h3
    simp at h3

end Matrices

end IsTwistedIntersectionMatrix

end

end Knot

namespace Knot.TwistedIntersectionMatrixSanity

open scoped LaurentPolynomial Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set
open IsTwistedIntersectionMatrix

noncomputable section

variable {m : ℕ} {X : Type} [TopologicalSpace X]

/-- The generator of `ℤ` acts by `t`. -/
theorem monomial_generator_int (k : ℤ) :
    monomial ((0, k) : ZMod m × ℤ) = LaurentPolynomial.T k := by
  simp [monomial]

/-! ### Linearity -/

/-- The twisted coboundary is linear over the Laurent polynomials. -/
theorem twistedCoboundary_smul (a : singularCochain X (ZMod m × ℤ) 1) {k : ℕ} (c : ℂ[T;T⁻¹])
    (φ : singularCochain X ℂ[T;T⁻¹] k) :
    twistedCoboundary a (c • φ) = c • twistedCoboundary a φ := by
  funext σ
  simp only [twistedCoboundary, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_smul_comm]
  ring

/-- The twisted coboundary is additive. -/
theorem twistedCoboundary_add (a : singularCochain X (ZMod m × ℤ) 1) {k : ℕ}
    (φ ψ : singularCochain X ℂ[T;T⁻¹] k) :
    twistedCoboundary a (φ + ψ) = twistedCoboundary a φ + twistedCoboundary a ψ := by
  funext σ
  simp only [twistedCoboundary, Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]
  abel

/-- A relative cochain times a Laurent polynomial is relative. -/
theorem smul_mem_relative {S : Set X} {k : ℕ} (c : ℂ[T;T⁻¹]) {φ : singularCochain X ℂ[T;T⁻¹] k}
    (h : φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S k) :
    c • φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S k :=
  mem_relativeCochains_iff_forall.2 fun σ hσ => by
    rw [Pi.smul_apply, mem_relativeCochains_iff_forall.1 h σ hσ, smul_zero]

/-- The twisted relative coboundaries form a submodule over the Laurent polynomials. -/
def coboundaryModule (S : Set X) (a : singularCochain X (ZMod m × ℤ) 1) :
    Submodule ℂ[T;T⁻¹] (singularCochain X ℂ[T;T⁻¹] 2) where
  carrier := twistedCoboundaries S a
  zero_mem' := ⟨0, Submodule.zero_mem _, by funext σ; simp [twistedCoboundary]⟩
  add_mem' := by
    rintro _ _ ⟨η, hη, rfl⟩ ⟨θ, hθ, rfl⟩
    exact ⟨η + θ, Submodule.add_mem _ hη hθ, twistedCoboundary_add a η θ⟩
  smul_mem' := by
    rintro c _ ⟨η, hη, rfl⟩
    exact ⟨c • η, smul_mem_relative c hη, twistedCoboundary_smul a c η⟩

/-- Membership in the module of coboundaries. -/
theorem mem_coboundaryModule {S : Set X} {a : singularCochain X (ZMod m × ℤ) 1}
    {φ : singularCochain X ℂ[T;T⁻¹] 2} :
    φ ∈ coboundaryModule S a ↔ φ ∈ twistedCoboundaries S a := Iff.rfl

/-- A combination of cochains, as a function of the simplices. -/
theorem combination_eq {k : ℕ} (b : Fin k → ℂ[T;T⁻¹])
    (φ : Fin k → singularCochain X ℂ[T;T⁻¹] 2) :
    (fun σ => ∑ i, b i * φ i σ) = ∑ i, b i • φ i := by
  funext σ
  simp [Finset.sum_apply]

/-- The intersection number is linear in the first cochain. -/
theorem twistedPairing_add_left (a : singularCochain X (ZMod m × ℤ) 1) (z : singularChain X 4)
    (φ φ' ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    twistedPairing a z (φ + φ') ψ = twistedPairing a z φ ψ + twistedPairing a z φ' ψ := by
  simp only [twistedPairing, Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, add_mul,
    smul_add, Finset.sum_add_distrib]

/-- The intersection number is additive in the second cochain. -/
theorem twistedPairing_add_right (a : singularCochain X (ZMod m × ℤ) 1) (z : singularChain X 4)
    (φ ψ ψ' : singularCochain X ℂ[T;T⁻¹] 2) :
    twistedPairing a z φ (ψ + ψ') = twistedPairing a z φ ψ + twistedPairing a z φ ψ' := by
  simp only [twistedPairing, Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, mul_add,
    conjugate_add, smul_add, Finset.sum_add_distrib]

/-- Scalars come out of the first cochain. -/
theorem twistedPairing_smul_left (a : singularCochain X (ZMod m × ℤ) 1) (z : singularChain X 4)
    (c : ℂ[T;T⁻¹]) (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    twistedPairing a z (c • φ) ψ = c * twistedPairing a z φ ψ := by
  simp only [twistedPairing, Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_smul_comm, mul_assoc]

/-- Scalars come out of the second cochain conjugated. -/
theorem twistedPairing_smul_right (a : singularCochain X (ZMod m × ℤ) 1) (z : singularChain X 4)
    (c : ℂ[T;T⁻¹]) (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    twistedPairing a z φ (c • ψ) = conjugate c * twistedPairing a z φ ψ := by
  simp only [twistedPairing, Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_smul_comm, conjugate_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  ring

/-! ### The form -/

variable {S : Set X} {a : singularCochain X (ZMod m × ℤ) 1} {z : singularChain X 4}
  {k k' : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} {A' : Matrix (Fin k') (Fin k') ℂ[T;T⁻¹]}

/-- **The form is hermitian** on a chain with boundary in the subset. -/
theorem conjugate_apply (h : IsBasisMatrix S a z A)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) (i j : Fin k) :
    conjugate (A j i) = A i j := by
  obtain ⟨-, ha, φ, hφ, hA, -⟩ := h
  rw [hA, hA]
  exact conjugate_twistedPairing ha hz (hφ i).1 (hφ i).2 (hφ j).2

/-- Twisted coboundaries are cocycles and pair to zero with cocycles on either side. -/
theorem twistedCoboundaries_pairing (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    {β ψ : singularCochain X ℂ[T;T⁻¹] 2} (hβ : β ∈ twistedCoboundaries S a)
    (hψ : ψ ∈ twistedCocycles S a) :
    twistedCoboundary a β = 0 ∧ twistedPairing a z β ψ = 0 ∧ twistedPairing a z ψ β = 0 := by
  obtain ⟨η, hη, rfl⟩ := hβ
  exact ⟨twistedCoboundary_twistedCoboundary ha η,
    twistedPairing_twistedCoboundary_left ha hz hη hψ.2,
    twistedPairing_twistedCoboundary_right ha hz hψ.1 hψ.2 η⟩

/-- **The form lives on cohomology**: cocycles that differ by coboundaries have the same
intersection numbers. -/
theorem add_twistedCoboundary (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
    {φ ψ φ' ψ' : singularCochain X ℂ[T;T⁻¹] 2}
    (hφ' : φ' ∈ twistedCocycles S a) (hψ : ψ ∈ twistedCocycles S a)
    (h₁ : φ' - φ ∈ twistedCoboundaries S a) (h₂ : ψ' - ψ ∈ twistedCoboundaries S a) :
    twistedPairing a z φ' ψ' = twistedPairing a z φ ψ := by
  rw [show ψ' = ψ + (ψ' - ψ) by abel, twistedPairing_add_right,
    (twistedCoboundaries_pairing ha hz h₂ hφ').2.2, add_zero,
    show φ' = φ + (φ' - φ) by abel, twistedPairing_add_left,
    (twistedCoboundaries_pairing ha hz h₁ hψ).2.1, add_zero]

/-- The matrix of one basis expressed in another. -/
theorem exists_change_of_basis (h : IsBasisMatrix S a z A)
    (h' : IsBasisMatrix S a z A') :
    ∃ (φ : Fin k → singularCochain X ℂ[T;T⁻¹] 2) (φ' : Fin k' → singularCochain X ℂ[T;T⁻¹] 2)
      (c : Fin k' → ℂ[T;T⁻¹]) (b : Matrix (Fin k') (Fin k) ℂ[T;T⁻¹]),
      (∀ i, c i ≠ 0) ∧ (∀ i, φ i ∈ twistedCocycles S a) ∧ (∀ i, φ' i ∈ twistedCocycles S a) ∧
      (∀ i j, A i j = twistedPairing a z (φ i) (φ j)) ∧
      (∀ i j, A' i j = twistedPairing a z (φ' i) (φ' j)) ∧
      (∀ i, c i • φ' i - ∑ j, b i j • φ j ∈ coboundaryModule S a) ∧
      ∀ x : Fin k' → ℂ[T;T⁻¹], (∑ i, x i • φ' i) ∈ coboundaryModule S a → x = 0 := by
  obtain ⟨-, -, φ, hφ, hA, hspan, -⟩ := h
  obtain ⟨-, -, φ', hφ', hA', -, hind⟩ := h'
  choose c b hc hb using fun i => hspan (φ' i) (hφ' i)
  refine ⟨φ, φ', c, b, hc, hφ, hφ', hA, hA', fun i => ?_, fun x hx => hind x ?_⟩
  · rw [mem_coboundaryModule]
    convert hb i using 1
    funext σ
    simp [Finset.sum_apply]
  · rwa [combination_eq]

/-- One basis is not larger than another. -/
theorem size_le (h : IsBasisMatrix S a z A)
    (h' : IsBasisMatrix S a z A') : k' ≤ k := by
  obtain ⟨φ, φ', c, b, hc, -, -, -, -, hb, hind⟩ := exists_change_of_basis h h'
  have hli : LinearIndependent ℂ[T;T⁻¹] (fun i => (b i : Fin k → ℂ[T;T⁻¹])) := by
    rw [Fintype.linearIndependent_iff]
    intro x hx i
    have hmem : ∑ i, (x i * c i) • φ' i ∈ coboundaryModule S a := by
      have h1 := Submodule.sum_mem (coboundaryModule S a) (t := Finset.univ)
        (f := fun i => x i • (c i • φ' i - ∑ j, b i j • φ j))
        fun i _ => Submodule.smul_mem _ _ (hb i)
      have h2 : ∑ i, x i • ∑ j, b i j • φ j = 0 := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_smul,
          show ∑ i, x i * b i j = 0 by simpa [Finset.sum_apply] using congrFun hx j, zero_smul]
      simpa [smul_sub, smul_smul, h2] using h1
    exact (mul_eq_zero.1 (congrFun (hind _ hmem) i)).resolve_right (hc i)
  simpa using hli.fintype_card_le_finrank

/-- **The dimension is unique.** -/
theorem size_eq (h : IsBasisMatrix S a z A)
    (h' : IsBasisMatrix S a z A') : k = k' :=
  le_antisymm (size_le h' h) (size_le h h')

/-- **Two matrices are congruent over the rational functions**: after scaling, one is the
transform of the other by a matrix and its conjugate. -/
theorem congr_apply (h : IsBasisMatrix S a z A)
    (h' : IsBasisMatrix S a z A')
    (hz : singularChainBoundary X 4 z ∈ singularChainsIn X S 3) :
    ∃ (c : Fin k' → ℂ[T;T⁻¹]) (b : Matrix (Fin k') (Fin k) ℂ[T;T⁻¹]), (∀ i, c i ≠ 0) ∧
      ∀ i j, c i * conjugate (c j) * A' i j = (b * A * (b.map conjugate).transpose) i j := by
  have ha := h.2.1
  obtain ⟨φ, φ', c, b, hc, hφ, hφ', hA, hA', hb, -⟩ := exists_change_of_basis h h'
  refine ⟨c, b, hc, fun i j => ?_⟩
  let L : Submodule ℂ[T;T⁻¹] (singularCochain X ℂ[T;T⁻¹] 2) :=
    { carrier := twistedCocycles S a
      zero_mem' := ⟨Submodule.zero_mem _, by funext σ; simp [twistedCoboundary]⟩
      add_mem' := fun {u v} hu hv => ⟨Submodule.add_mem _ hu.1 hv.1, by
        rw [twistedCoboundary_add, hu.2, hv.2, add_zero]⟩
      smul_mem' := fun x u hu => ⟨smul_mem_relative x hu.1, by
        rw [twistedCoboundary_smul, hu.2, smul_zero]⟩ }
  have hsum : ∀ i, (∑ j, b i j • φ j) ∈ twistedCocycles S a := fun i =>
    L.sum_mem fun j _ => L.smul_mem (b i j) (hφ j)
  have e := add_twistedCoboundary ha hz (L.smul_mem (c i) (hφ' i)) (hsum j)
    (mem_coboundaryModule.1 (hb i)) (mem_coboundaryModule.1 (hb j))
  rw [twistedPairing_smul_left, twistedPairing_smul_right, ← hA'] at e
  rw [mul_assoc, e]
  let P : Fin k' → Fin k' → ℂ[T;T⁻¹] := fun i j =>
    twistedPairing a z (∑ l, b i l • φ l) (∑ l, b j l • φ l)
  let l : singularCochain X ℂ[T;T⁻¹] 2 →+ ℂ[T;T⁻¹] :=
    AddMonoidHom.mk' (fun u => twistedPairing a z u (∑ l, b j l • φ l))
      fun u v => twistedPairing_add_left a z u v _
  change l (∑ l, b i l • φ l) = _
  rw [map_sum, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul, l,
    AddMonoidHom.mk'_apply, twistedPairing_smul_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  let r : singularCochain X ℂ[T;T⁻¹] 2 →+ ℂ[T;T⁻¹] :=
    AddMonoidHom.mk' (twistedPairing a z (φ p)) fun u v => twistedPairing_add_right a z (φ p) u v
  change b i p * r (∑ l, b j l • φ l) = _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [r, AddMonoidHom.mk'_apply, twistedPairing_smul_right, hA]
  ring

/-! ### Invariance under change of the character by a coboundary -/

/-- A cochain multiplied by the monomial of a `0`-cochain at the first vertex. -/
def gauge (f : singularCochain X (ZMod m × ℤ) 0) {k : ℕ} (φ : singularCochain X ℂ[T;T⁻¹] k) :
    singularCochain X ℂ[T;T⁻¹] k :=
  fun σ => monomial (-f (reindex ![0] σ)) * φ σ

/-- The value of a coboundary of a `0`-cochain on an edge. -/
theorem coboundary_edge (f : singularCochain X (ZMod m × ℤ) 0) {n : ℕ}
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i j : Fin (n + 1)) :
    singularCoboundary ℤ X (ZMod m × ℤ) 0 f (reindex ![i, j] ρ) =
      f (reindex ![j] ρ) - f (reindex ![i] ρ) := by
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two]
  simp only [δ_eq_reindex, reindex_reindex]
  have e0 : ![i, j] ∘ (0 : Fin 2).succAbove = ![j] := by funext l; fin_cases l; rfl
  have e1 : ![i, j] ∘ (1 : Fin 2).succAbove = ![i] := by funext l; fin_cases l; rfl
  rw [e0, e1]
  simp [sub_eq_add_neg]

/-- The gauge of a cochain on a face. -/
theorem gauge_reindex (f : singularCochain X (ZMod m × ℤ) 0) {k n : ℕ}
    (φ : singularCochain X ℂ[T;T⁻¹] k) (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (p : Fin (k + 1) → Fin (n + 1)) :
    gauge f φ (reindex p ρ) = monomial (-f (reindex ![p 0] ρ)) * φ (reindex p ρ) := by
  rw [gauge, reindex_reindex,
    show p ∘ ![0] = ![p 0] from funext fun l => by fin_cases l; rfl]

/-- The gauge undoes the monomial of a coboundary. -/
theorem monomial_gauge (x u v : ZMod m × ℤ) :
    monomial (x + (v - u)) * monomial (-v) = monomial (-u) * monomial x := by
  rw [← monomial_add, ← monomial_add]
  congr 1
  abel

/-- The gauge carries twisted coboundaries to those of the changed character, in degree one. -/
theorem twistedCoboundary_gauge_one (a : singularCochain X (ZMod m × ℤ) 1)
    (f : singularCochain X (ZMod m × ℤ) 0) (η : singularCochain X ℂ[T;T⁻¹] 1) :
    twistedCoboundary (a + singularCoboundary ℤ X (ZMod m × ℤ) 0 f) (gauge f η) =
      gauge f (twistedCoboundary a η) := by
  funext σ
  rw [← reindex_id σ]
  simp only [twistedCoboundary_one, gauge_reindex, Pi.add_apply, coboundary_edge, id_eq, Matrix.cons_val_zero]
  linear_combination η (reindex ![1, 2] σ) *
    monomial_gauge (a (reindex ![0, 1] σ)) (f (reindex ![0] σ)) (f (reindex ![1] σ))

/-- The gauge carries twisted coboundaries to those of the changed character, in degree two. -/
theorem twistedCoboundary_gauge_two (a : singularCochain X (ZMod m × ℤ) 1)
    (f : singularCochain X (ZMod m × ℤ) 0) (φ : singularCochain X ℂ[T;T⁻¹] 2) :
    twistedCoboundary (a + singularCoboundary ℤ X (ZMod m × ℤ) 0 f) (gauge f φ) =
      gauge f (twistedCoboundary a φ) := by
  funext σ
  rw [← reindex_id σ]
  simp only [twistedCoboundary_two, gauge_reindex, Pi.add_apply, coboundary_edge, id_eq, Matrix.cons_val_zero]
  linear_combination φ (reindex ![1, 2, 3] σ) *
    monomial_gauge (a (reindex ![0, 1] σ)) (f (reindex ![0] σ)) (f (reindex ![1] σ))

/-- The gauge preserves intersection numbers. -/
theorem twistedPairing_gauge (a : singularCochain X (ZMod m × ℤ) 1)
    (f : singularCochain X (ZMod m × ℤ) 0) (z : singularChain X 4)
    (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    twistedPairing (a + singularCoboundary ℤ X (ZMod m × ℤ) 0 f) z (gauge f φ) (gauge f ψ) =
      twistedPairing a z φ ψ := by
  induction z using Finsupp.induction_linear with
  | zero => simp [twistedPairing]
  | add u v hu hv =>
    simp only [twistedPairing, map_add] at hu hv ⊢
    rw [hu, hv]
  | single ρ j =>
    simp only [twistedPairing_single]
    refine congrArg (j • ·) ?_
    simp only [gauge_reindex, Pi.add_apply, coboundary_edge, Matrix.cons_val_zero]
    have e := congrArg conjugate (monomial_gauge (a (reindex ![0, 2] ρ)) (f (reindex ![0] ρ))
      (f (reindex ![2] ρ)))
    simp only [conjugate_mul, conjugate_monomial, neg_neg] at e ⊢
    linear_combination (monomial (-f (reindex ![0] ρ)) * φ (reindex ![0, 1, 2] ρ) *
        conjugate (ψ (reindex ![2, 3, 4] ρ))) * e +
      (φ (reindex ![0, 1, 2] ρ) * monomial (-a (reindex ![0, 2] ρ)) *
        conjugate (ψ (reindex ![2, 3, 4] ρ))) * monomial_neg_mul (f (reindex ![0] ρ))

/-- Gauges compose. -/
theorem gauge_gauge (f g : singularCochain X (ZMod m × ℤ) 0) {k : ℕ}
    (φ : singularCochain X ℂ[T;T⁻¹] k) : gauge f (gauge g φ) = gauge (f + g) φ := by
  funext σ
  simp only [gauge, ← mul_assoc, ← monomial_add, Pi.add_apply, neg_add]

/-- The gauge by zero does nothing. -/
theorem gauge_zero {k : ℕ} (φ : singularCochain X ℂ[T;T⁻¹] k) :
    gauge (0 : singularCochain X (ZMod m × ℤ) 0) φ = φ := by
  funext σ
  simp [gauge, monomial_zero]

/-- The gauge of a combination. -/
theorem gauge_combination (f : singularCochain X (ZMod m × ℤ) 0) (c : ℂ[T;T⁻¹])
    (ψ : singularCochain X ℂ[T;T⁻¹] 2) {k : ℕ} (b : Fin k → ℂ[T;T⁻¹])
    (φ : Fin k → singularCochain X ℂ[T;T⁻¹] 2) :
    gauge f (fun σ => c * ψ σ - ∑ i, b i * φ i σ) =
      fun σ => c * gauge f ψ σ - ∑ i, b i * gauge f (φ i) σ := by
  funext σ
  simp only [gauge, mul_sub, Finset.mul_sum, mul_left_comm]

/-- The gauge preserves relative cochains. -/
theorem gauge_mem_relative (f : singularCochain X (ZMod m × ℤ) 0) {k : ℕ}
    {φ : singularCochain X ℂ[T;T⁻¹] k} (h : φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S k) :
    gauge f φ ∈ relativeCochains ℤ X ℂ[T;T⁻¹] S k :=
  mem_relativeCochains_iff_forall.2 fun σ hσ => by
    rw [gauge, mem_relativeCochains_iff_forall.1 h σ hσ, mul_zero]

/-- A matrix of a character is one of the character changed by a coboundary. -/
theorem of_gauge (f : singularCochain X (ZMod m × ℤ) 0) (h : IsBasisMatrix S a z A) :
    IsBasisMatrix S (a + singularCoboundary ℤ X (ZMod m × ℤ) 0 f) z A := by
  obtain ⟨hm, ha, φ, hφ, hA, hspan, hind⟩ := h
  set a' := a + singularCoboundary ℤ X (ZMod m × ℤ) 0 f with ha'
  have hcob : ∀ ψ : singularCochain X ℂ[T;T⁻¹] 2, ψ ∈ twistedCocycles S a' →
      gauge (-f) ψ ∈ twistedCocycles S a := fun ψ hψ => ⟨gauge_mem_relative _ hψ.1, by
    have e := twistedCoboundary_gauge_two a' (-f) ψ
    rw [hψ.2, map_neg, ha', add_neg_cancel_right] at e
    rw [e]
    funext σ
    simp [gauge]⟩
  have hinv : ∀ {l : ℕ} (ψ : singularCochain X ℂ[T;T⁻¹] l), gauge f (gauge (-f) ψ) = ψ :=
    fun ψ => by rw [gauge_gauge, add_neg_cancel, gauge_zero]
  have hinv' : ∀ {l : ℕ} (ψ : singularCochain X ℂ[T;T⁻¹] l), gauge (-f) (gauge f ψ) = ψ :=
    fun ψ => by rw [gauge_gauge, neg_add_cancel, gauge_zero]
  have hf : singularCoboundary ℤ X (ZMod m × ℤ) 0 f ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1 :=
    mem_singularCocycles_iff.2 (singularCoboundary_sq_apply ℤ X (ZMod m × ℤ) 0 f)
  refine ⟨hm, Submodule.add_mem _ ha hf, fun i => gauge f (φ i), fun i => ⟨gauge_mem_relative f
    (hφ i).1, ?_⟩, fun i j => ?_, fun ψ hψ => ?_, fun b hb => hind b ?_⟩
  · rw [twistedCoboundary_gauge_two, (hφ i).2]
    funext σ
    simp [gauge]
  · rw [twistedPairing_gauge, hA]
  · obtain ⟨c, b, hc, η, hη, e⟩ := hspan _ (hcob ψ hψ)
    refine ⟨c, b, hc, gauge f η, gauge_mem_relative f hη, ?_⟩
    rw [twistedCoboundary_gauge_one, e, gauge_combination, hinv]
  · obtain ⟨η, hη, e⟩ := hb
    refine ⟨gauge (-f) η, gauge_mem_relative _ hη, ?_⟩
    have e' := twistedCoboundary_gauge_one a' (-f) η
    rw [e, map_neg, ha', add_neg_cancel_right] at e'
    rw [e']
    funext σ
    simp only [gauge, Finset.mul_sum, mul_left_comm (monomial _) (b _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (b i * ·) (congrFun (hinv' (φ i)) σ)

/-- **Only the cohomology class of the character matters.** -/
theorem iff_gauge (f : singularCochain X (ZMod m × ℤ) 0) :
    IsBasisMatrix S (a + singularCoboundary ℤ X (ZMod m × ℤ) 0 f) z A ↔
      IsBasisMatrix S a z A := by
  refine ⟨fun h => ?_, of_gauge f⟩
  have h' := of_gauge (-f) h
  rwa [map_neg, add_neg_cancel_right] at h'

/-! ### The empty matrix and a point -/

/-- The empty matrix is one exactly when every class is torsion. -/
theorem empty_iff [NeZero m] (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (A₀ : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) :
    IsBasisMatrix S a z A₀ ↔
      ∀ ψ ∈ twistedCocycles S a, ∃ c : ℂ[T;T⁻¹], c ≠ 0 ∧ (c • ψ) ∈ coboundaryModule S a := by
  constructor
  · rintro ⟨-, -, φ, -, -, hspan, -⟩ ψ hψ
    obtain ⟨c, b, hc, e⟩ := hspan ψ hψ
    exact ⟨c, hc, by simpa [mem_coboundaryModule, Pi.smul_def] using e⟩
  · intro h
    refine ⟨NeZero.pos m, ha, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun ψ hψ => ?_,
      fun b _ => funext fun i => i.elim0⟩
    obtain ⟨c, hc, e⟩ := h ψ hψ
    exact ⟨c, fun i => i.elim0, hc, by simpa [mem_coboundaryModule, Pi.smul_def] using e⟩

/-- Without a cocycle there is no matrix, even when every cochain is relative. -/
theorem not_of_not_cocycle (ha : a ∉ singularCocyclesB ℤ X (ZMod m × ℤ) 1) :
    ¬ IsBasisMatrix S a z A :=
  fun h => ha h.2.1

/-- All simplices of a point with the same dimension are equal. -/
theorem point_subsingleton (n : ℕ) (σ τ : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋n⦌) :
    σ = τ :=
  ext_toMap fun _ => Subsingleton.elim _ _

/-- **The point has only the empty matrix**, whatever the subset. -/
theorem point_iff [NeZero m] {S₀ : Set PUnit.{1}} {a₀ : singularCochain PUnit.{1} (ZMod m × ℤ) 1}
    {z₀ : singularChain PUnit.{1} 4} (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) :
    IsBasisMatrix S₀ a₀ z₀ A ↔
      a₀ ∈ singularCocyclesB ℤ PUnit.{1} (ZMod m × ℤ) 1 ∧ k = 0 := by
  have zero : ∀ ha : a₀ ∈ singularCocyclesB ℤ PUnit.{1} (ZMod m × ℤ) 1,
      ∀ A₀ : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹], IsBasisMatrix S₀ a₀ z₀ A₀ := by
    intro ha A₀
    refine (empty_iff ha A₀).2 fun ψ hψ => ⟨1, one_ne_zero, ?_⟩
    rw [one_smul, mem_coboundaryModule]
    let σ₂ : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋2⦌ := ofMap (ContinuousMap.const _ PUnit.unit)
    refine ⟨fun _ => ψ σ₂, mem_relativeCochains_iff_forall.2 fun τ hτ => ?_, funext fun σ => ?_⟩
    · refine mem_relativeCochains_iff_forall.1 hψ.1 σ₂ fun s => ?_
      rw [Subsingleton.elim (toMap σ₂ s) (toMap τ stdSimplex.barycenter)]
      exact hτ _
    · have h0 := monomial_edge_self ha σ
      rw [point_subsingleton 1 (reindex ![0, 0] σ) (reindex ![0, 1] σ₂)] at h0
      rw [← reindex_id σ, twistedCoboundary_one]
      simp only [id_eq, reindex_id, point_subsingleton 2 σ σ₂, h0]
      ring
  refine ⟨fun h => ⟨h.2.1, size_eq h (zero h.2.1 default)⟩, ?_⟩
  rintro ⟨ha, rfl⟩
  exact zero ha A

/-! ### A loop of the space kills the twisted classes -/

/-- The cochain on triangles given by the prisms of a homotopy. -/
def prismCochain {k : ℕ} (H : C(unitInterval × X, X)) (ψ : singularCochain X ℂ[T;T⁻¹] (k + 1)) :
    singularCochain X ℂ[T;T⁻¹] k :=
  fun σ => ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • ψ (prismSimplex H σ i)

/-- **The twisted prism identity**: for a homotopy from the identity to itself along loops on
which the character has the value `c`, a twisted cocycle times `t^c - 1` is a coboundary. -/
theorem smul_mem_coboundaryModule_of_loop (H : C(unitInterval × X, X))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = x) (hS : ∀ x ∈ S, ∀ t, H (t, x) ∈ S)
    {c : ZMod m × ℤ}
    (htrack : ∀ v : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌, a (prismSimplex H v 0) = c)
    {ψ : singularCochain X ℂ[T;T⁻¹] 2} (hψ : ψ ∈ twistedCocycles S a) :
    (monomial c - 1) • ψ ∈ coboundaryModule S a := by
  refine mem_coboundaryModule.2 ⟨prismCochain H ψ, mem_relativeCochains_iff_forall.2
    fun σ hσ => Finset.sum_eq_zero fun i _ => ?_, funext fun σ => ?_⟩
  · rw [mem_relativeCochains_iff_forall.1 hψ.1 _ fun s => ?_, smul_zero]
    rw [prismSimplex, toMap_ofMap]
    exact hS _ (hσ _) _
  · have hid1 : singularSimplexMap 2 (homotopySlice H 1) σ = σ := by
      rw [singularSimplexMap_eq_ofMap, show (homotopySlice H 1).comp (toMap σ) = toMap σ from
        ContinuousMap.ext fun s => h1 _, ofMap_toMap]
    have hid0 : ∀ {l : ℕ} (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋l⦌),
        prismLevelSimplex H τ (l + 1) = τ := fun τ => by
      rw [prismLevelSimplex_succ, singularSimplexMap_eq_ofMap,
        show (homotopySlice H 0).comp (toMap τ) = toMap τ from
          ContinuousMap.ext fun s => h0 _, ofMap_toMap]
    let e : Fin 3 → ℂ[T;T⁻¹] := fun i =>
      monomial (a (reindex ![0, 1] (prismSimplex H σ i)))
    have he : ∀ i, reindex ![0, 1] (prismSimplex H σ i) =
        (TopCat.toSSet.obj (TopCat.of X)).δ (2 : Fin 3)
          ((TopCat.toSSet.obj (TopCat.of X)).δ (3 : Fin 4) (prismSimplex H σ i)) := fun i => by
      rw [δ_eq_reindex, δ_eq_reindex, reindex_reindex]
      congr 1
      funext l
      fin_cases l <;> rfl
    have he0 : e 0 = monomial c := by
      simp only [e]
      rw [he, show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
        show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        δ_succ_prismSimplex_castSucc H σ (by decide), show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
        show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
        δ_succ_prismSimplex_castSucc H _ (by decide), htrack]
    have he1 : e 1 = monomial (a (reindex ![0, 1] σ)) := by
      simp only [e]
      rw [he, show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
        show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
        δ_succ_prismSimplex_castSucc H σ (by decide), show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
        δ_succ_prismSimplex]
      change monomial (a (prismLevelSimplex H _ (1 + 1))) = _
      rw [hid0, δ_eq_reindex]
      congr 3
      funext l
      fin_cases l <;> rfl
    have he2 : e 2 = monomial (a (reindex ![0, 1] σ)) := by
      simp only [e]
      rw [he, show (3 : Fin 4) = (2 : Fin 3).succ from rfl, δ_succ_prismSimplex]
      change monomial (a ((TopCat.toSSet.obj (TopCat.of X)).δ (2 : Fin 3)
        (prismLevelSimplex H σ (2 + 1)))) = _
      rw [hid0, δ_eq_reindex]
      congr 3
      funext l
      fin_cases l <;> rfl
    let F : Fin 3 → Fin 4 → ℂ[T;T⁻¹] := fun i j => (if j = 0 then e i else 1) *
      ψ ((TopCat.toSSet.obj (TopCat.of X)).δ j (prismSimplex H σ i))
    let Q : Fin 3 → Fin 2 → ℂ[T;T⁻¹] := fun k i =>
      (if k = 0 then monomial (a (reindex ![0, 1] σ)) else 1) *
      ψ (prismSimplex H ((TopCat.toSSet.obj (TopCat.of X)).δ k σ) i)
    let L : ℕ → ℂ[T;T⁻¹] := fun l =>
      (if l = 0 then monomial c else 1) * ψ (prismLevelSimplex H σ l)
    have hF : ∀ i, ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) • F i j = 0 := fun i => by
      have hc := congrFun hψ.2 (reindex id (prismSimplex H σ i))
      rw [twistedCoboundary_two] at hc
      simp only [id_eq, Pi.zero_apply] at hc
      rw [Fin.sum_univ_four]
      simp only [F, e, δ_eq_reindex]
      have e0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by funext l; fin_cases l <;> rfl
      have e1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by funext l; fin_cases l <;> rfl
      have e2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by funext l; fin_cases l <;> rfl
      have e3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by funext l; fin_cases l <;> rfl
      rw [e0, e1, e2, e3]
      norm_num [if_neg (show (2 : Fin 4) ≠ 0 by decide), if_neg (show (3 : Fin 4) ≠ 0 by decide)]
      linear_combination hc
    have key := sum_prism_faces 1 F Q L
      (fun i => by
        simp only [F, L]
        rw [δ_castSucc_prismSimplex]
        fin_cases i <;> simp [he0])
      (fun i => by simp only [F, L]; rw [δ_succ_prismSimplex]; fin_cases i <;> simp)
      (fun i k h => by
        simp only [F, Q]
        rw [δ_castSucc_prismSimplex_succ H σ h]
        have hes : ∀ l : Fin 2, e l.succ = monomial (a (reindex ![0, 1] σ)) :=
          Fin.forall_fin_two.2 ⟨he1, he2⟩
        rcases eq_or_ne k 0 with rfl | hk
        · rw [if_pos rfl, if_pos (Fin.castSucc_zero), hes]
        · rw [if_neg hk, if_neg (fun h' => hk (Fin.castSucc_eq_zero_iff.1 h'))])
      (fun i k h => by
        simp only [F, Q]
        rw [δ_succ_prismSimplex_castSucc H σ h, if_neg (Fin.succ_ne_zero k),
          if_neg (fun h' : k = 0 => absurd (h' ▸ h) (Fin.not_lt_zero _))])
    simp only [hF, smul_zero, Finset.sum_const_zero, L, Q] at key
    have hl : prismLevelSimplex H σ (1 + 2) = σ := hid0 σ
    rw [prismLevelSimplex_zero, hid1, hl, if_pos trivial, if_neg (by omega : ¬ 1 + 2 = 0), one_mul,
      Fin.sum_univ_three] at key
    rw [← reindex_id σ, twistedCoboundary_one, reindex_id]
    simp only [prismCochain, id_eq]
    have d0 : (TopCat.toSSet.obj (TopCat.of X)).δ (0 : Fin 3) σ = reindex ![1, 2] σ := by
      rw [δ_eq_reindex]; congr 1; funext l; fin_cases l <;> rfl
    have d1 : (TopCat.toSSet.obj (TopCat.of X)).δ (1 : Fin 3) σ = reindex ![0, 2] σ := by
      rw [δ_eq_reindex]; congr 1; funext l; fin_cases l <;> rfl
    have d2 : (TopCat.toSSet.obj (TopCat.of X)).δ (2 : Fin 3) σ = reindex ![0, 1] σ := by
      rw [δ_eq_reindex]; congr 1; funext l; fin_cases l <;> rfl
    rw [d0, d1, d2] at key
    simp [Fin.sum_univ_two] at key ⊢
    linear_combination key

/-- A loop homotopy with nontrivial monomial leaves only the empty matrix. -/
theorem iff_size_zero_of_loop [NeZero m] (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (H : C(unitInterval × X, X)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = x)
    (hS : ∀ x ∈ S, ∀ t, H (t, x) ∈ S) {c : ZMod m × ℤ}
    (htrack : ∀ v : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌, a (prismSimplex H v 0) = c)
    (hc : monomial c ≠ 1) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) :
    IsBasisMatrix S a z A ↔ k = 0 := by
  have zero : ∀ A₀ : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹], IsBasisMatrix S a z A₀ :=
    fun A₀ => (empty_iff ha A₀).2 fun ψ hψ =>
      ⟨monomial c - 1, sub_ne_zero.2 hc, smul_mem_coboundaryModule_of_loop H h0 h1 hS htrack hψ⟩
  refine ⟨fun h => size_eq h (zero default), ?_⟩
  rintro rfl
  exact zero A

/-- The value of a cocycle on the loop of a homotopy does not depend on the point. -/
theorem track_eq [PathConnectedSpace X] (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
    (H : C(unitInterval × X, X)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = x)
    (v w : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    a (prismSimplex H v 0) = a (prismSimplex H w 0) := by
  let γ := PathConnectedSpace.somePath (toMap v (stdSimplex.vertex 0))
    (toMap w (stdSimplex.vertex 0))
  let σ := ofPath γ
  have hv : (TopCat.toSSet.obj (TopCat.of X)).δ 1 σ = v := by
    rw [δ_one_ofPath]
    refine ext_toMap fun s => ?_
    rw [Subsingleton.elim s (stdSimplex.vertex 0), vertexAt, toMap_ofMap]
    rfl
  have hw : (TopCat.toSSet.obj (TopCat.of X)).δ 0 σ = w := by
    rw [δ_zero_ofPath]
    refine ext_toMap fun s => ?_
    rw [Subsingleton.elim s (stdSimplex.vertex 0), vertexAt, toMap_ofMap]
    rfl
  have top : prismLevelSimplex H σ 0 = σ := by
    rw [prismLevelSimplex_zero, singularSimplexMap_eq_ofMap,
      show (homotopySlice H 1).comp (toMap σ) = toMap σ from ContinuousMap.ext fun s => h1 _,
      ofMap_toMap]
  have bot : prismLevelSimplex H σ 2 = σ := by
    rw [show 2 = 1 + 1 from rfl, prismLevelSimplex_succ, singularSimplexMap_eq_ofMap,
      show (homotopySlice H 0).comp (toMap σ) = toMap σ from ContinuousMap.ext fun s => h0 _,
      ofMap_toMap]
  have hc := fun i => congrFun (mem_singularCocycles_iff.1 ha) (prismSimplex H σ i)
  have e0 := hc 0
  have e1 := hc 1
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    at e0 e1
  have f00 : (TopCat.toSSet.obj (TopCat.of X)).δ (0 : Fin 3) (prismSimplex H σ 0) = σ :=
    (δ_castSucc_prismSimplex H σ 0).trans top
  have f01 : (TopCat.toSSet.obj (TopCat.of X)).δ (Fin.succ 0 : Fin 3) (prismSimplex H σ 0) =
      prismLevelSimplex H σ 1 := δ_succ_prismSimplex H σ 0
  have f02 : (TopCat.toSSet.obj (TopCat.of X)).δ (Fin.succ (Fin.succ 0) : Fin 3)
      (prismSimplex H σ 0) = prismSimplex H v 0 :=
    (δ_succ_prismSimplex_castSucc H σ (i := (0 : Fin 1)) (k := Fin.succ 0) (by decide)).trans
      (congrArg (fun u => prismSimplex H u 0) hv)
  have f10 : (TopCat.toSSet.obj (TopCat.of X)).δ (0 : Fin 3) (prismSimplex H σ 1) =
      prismSimplex H w 0 :=
    (δ_castSucc_prismSimplex_succ H σ (i := (0 : Fin 1)) (k := (0 : Fin 2)) (by decide)).trans
      (congrArg (fun u => prismSimplex H u 0) hw)
  have f11 : (TopCat.toSSet.obj (TopCat.of X)).δ (Fin.succ 0 : Fin 3) (prismSimplex H σ 1) =
      prismLevelSimplex H σ 1 := δ_castSucc_prismSimplex H σ 1
  have f12 : (TopCat.toSSet.obj (TopCat.of X)).δ (Fin.succ (Fin.succ 0) : Fin 3)
      (prismSimplex H σ 1) = σ := (δ_succ_prismSimplex H σ 1).trans bot
  rw [f00, f01, f02] at e0
  rw [f10, f11, f12] at e1
  simp at e0 e1
  linear_combination (norm := abel) e0 - e1

/-! ### Real cochains -/

/-- A real cochain as a cochain of constant Laurent polynomials. -/
def realCochain {k : ℕ} (φ : singularCochain X ℝ k) : singularCochain X ℂ[T;T⁻¹] k :=
  fun σ => LaurentPolynomial.C ((φ σ : ℂ))

/-- The real numbers as constant Laurent polynomials. -/
def realConst : ℝ →+* ℂ[T;T⁻¹] :=
  (LaurentPolynomial.C : ℂ →+* ℂ[T;T⁻¹]).comp Complex.ofRealHom

/-- A real cochain is read through the constants. -/
theorem realCochain_apply {k : ℕ} (φ : singularCochain X ℝ k)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) : realCochain φ σ = realConst (φ σ) := rfl

/-- Coboundaries of real cochains, read as twisted ones for the zero character. -/
theorem twistedCoboundary_realCochain {k : ℕ} (φ : singularCochain X ℝ k) :
    twistedCoboundary (0 : singularCochain X (ZMod m × ℤ) 1) (realCochain φ) =
      realCochain (singularCoboundary ℝ X ℝ k φ) := by
  funext σ
  simp only [twistedCoboundary_zero, singularCoboundary_apply_eq_sum, realCochain_apply, map_sum,
    map_zsmul]

/-- A real relative cocycle is a twisted one for the zero character. -/
theorem realCochain_mem (φ : relativeCocycles ℝ X ℝ S 2) :
    realCochain φ.1 ∈ twistedCocycles S (0 : singularCochain X (ZMod m × ℤ) 1) :=
  ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
    rw [realCochain_apply, mem_relativeCochains_iff_forall.1 (Submodule.mem_inf.1 φ.2).1 σ hσ,
      map_zero], by
    rw [twistedCoboundary_realCochain, mem_singularCocycles_iff.1 (Submodule.mem_inf.1 φ.2).2]
    funext σ
    exact map_zero realConst⟩

/-- The intersection number of real cochains is the value of their cup product. -/
theorem twistedPairing_realCochain (z : singularChain X 4) (φ ψ : singularCochain X ℝ 2) :
    twistedPairing (0 : singularCochain X (ZMod m × ℤ) 1) z (realCochain φ) (realCochain ψ) =
      realConst (Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ ψ) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [twistedPairing]
  | add u v hu hv =>
    simp only [twistedPairing, map_add] at hu hv ⊢
    rw [hu, hv]
  | single ρ j =>
    simp only [twistedPairing, Pi.zero_apply, monomial_zero, one_mul,
      Finsupp.linearCombination_single, realCochain_apply, map_zsmul]
    refine congrArg (j • ·) ?_
    have hconj : ∀ r : ℝ, conjugate (realConst r) = realConst r := fun r => by
      simp [realConst, conjugate_C, Complex.conj_ofReal]
    rw [hconj, ← map_mul]
    rfl

/-- The real constants are injective. -/
theorem realConst_injective : Function.Injective realConst := RingHom.injective _

/-- The zero cochain is a character. -/
theorem zero_mem_cocycles :
    (0 : singularCochain X (ZMod m × ℤ) 1) ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1 :=
  Submodule.zero_mem _

/-! ### The torus -/

open Manifold

/-- The 4-torus is path connected. -/
theorem pathConnectedSpace_torus : PathConnectedSpace (FlatTorus 4) :=
  inferInstanceAs (PathConnectedSpace (Fin 4 → UnitAddCircle))

/-- The loops of the first coordinate. -/
def rotate : C(unitInterval × FlatTorus 4, FlatTorus 4) where
  toFun q := q.2 + FlatTorus.proj (EuclideanSpace.single 0 (q.1 : ℝ))
  continuous_toFun := by
    refine continuous_snd.add (FlatTorus.continuous_proj.comp ?_)
    have h : (fun q : unitInterval × FlatTorus 4 => EuclideanSpace.single (0 : Fin 4) (q.1 : ℝ)) =
        fun q => (q.1 : ℝ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
      funext q
      ext i
      simp [PiLp.single_apply]
    rw [h]
    fun_prop

/-- The character of degree one on the first coordinate, with trivial finite part. -/
def winding (m : ℕ) : singularCochain (FlatTorus 4) (ZMod m × ℤ) 1 := fun e =>
  ((0 : ZMod m), TorusCup.windCochainOne
    ((TopCat.toSSet.map (TopCat.ofHom (FlatTorus.coordPair (0 : Fin 4) 1))).app (op ⦋1⦌) e))

/-- It is a cocycle. -/
theorem winding_mem : winding m ∈ singularCocyclesB ℤ (FlatTorus 4) (ZMod m × ℤ) 1 := by
  have h := mem_singularCocycles_iff.1 (singularCocycleMap ℤ ℤ 1
    (FlatTorus.coordPair (0 : Fin 4) 1) ⟨_, TorusCup.windCochainOne_mem⟩).2
  refine mem_singularCocycles_iff.2 (funext fun σ => ?_)
  have hσ := congrFun h σ
  rw [singularCoboundary_apply_eq_sum] at hσ ⊢
  refine Prod.ext ?_ ?_
  · simp [winding, Prod.fst_sum]
  · rw [Prod.snd_sum]
    exact hσ

/-- **On the torus the twist kills everything**: only the empty matrix, for every chain. -/
theorem torus_empty_iff [NeZero m] (z : singularChain (FlatTorus 4) 4)
    (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) :
    IsBasisMatrix ∅ (winding m) z A ↔ k = 0 := by
  have := pathConnectedSpace_torus
  have h0 : ∀ x, rotate (0, x) = x := fun x => by
    funext i
    change x i + ((EuclideanSpace.single (0 : Fin 4) ((0 : unitInterval) : ℝ) i : ℝ) :
      AddCircle (1 : ℝ)) = x i
    simp
  have h1 : ∀ x, rotate (1, x) = x := fun x => by
    funext i
    change x i + ((EuclideanSpace.single (0 : Fin 4) ((1 : unitInterval) : ℝ) i : ℝ) :
      AddCircle (1 : ℝ)) = x i
    rcases eq_or_ne i 0 with rfl | hi
    · simp [AddCircle.coe_period]
    · simp [hi]
  let o : (TopCat.toSSet.obj (TopCat.of (FlatTorus 4))) _⦋0⦌ :=
    ofMap (ContinuousMap.const _ (0 : FlatTorus 4))
  have ho : winding m (prismSimplex rotate o 0) = (0, 1) := by
    refine Prod.ext rfl ?_
    change TorusCup.windCochainOne _ = 1
    rw [show (TopCat.toSSet.map (TopCat.ofHom (FlatTorus.coordPair (0 : Fin 4) 1))).app (op ⦋1⦌)
        (prismSimplex rotate o 0) = seg TorusCup.cover (0, 0) (1, 0) from ?_]
    · exact TorusCup.windCochainOne_seg (0, 0) (1, 0) TorusCup.cover_zero TorusCup.cover_one_zero 1
        (by simp)
    refine ext_toMap fun s => ?_
    rw [seg, affineSimplex, toMap_ofMap]
    change FlatTorus.coordPair (0 : Fin 4) 1
        (toMap (prismSimplex rotate o 0) s) = TorusCup.cover (affine ![(0, 0), (1, 0)] s)
    rw [prismSimplex, toMap_ofMap, affine_pair]
    have ht : ((prismMap (0 : Fin 1) s).2 : ℝ) = s 1 := by
      change ∑ l ∈ Finset.univ.filter (fun l : Fin 2 => (0 : Fin 1).castSucc < l), s l = s 1
      rw [show (Finset.univ.filter fun l : Fin 2 => (0 : Fin 1).castSucc < l) = {1} by decide]
      exact Finset.sum_singleton _ _
    change (toMap o (prismMap (0 : Fin 1) s).1 0 + ((EuclideanSpace.single (0 : Fin 4)
        ((prismMap (0 : Fin 1) s).2 : ℝ) 0 : ℝ) : AddCircle (1 : ℝ)),
      toMap o (prismMap (0 : Fin 1) s).1 1 + ((EuclideanSpace.single (0 : Fin 4)
        ((prismMap (0 : Fin 1) s).2 : ℝ) 1 : ℝ) : AddCircle (1 : ℝ))) = _
    simp only [o, toMap_ofMap, ContinuousMap.const_apply, ht]
    simp [TorusCup.cover_apply]
    exact ⟨rfl, rfl⟩
  refine iff_size_zero_of_loop winding_mem rotate h0 h1 (fun x hx => hx.elim)
    (c := (0, 1)) (fun v => (track_eq winding_mem rotate h0 h1 v o).trans ho) ?_ A
  rw [monomial_generator_int]
  intro h
  have := congrArg LaurentPolynomial.degree h
  rw [LaurentPolynomial.degree_T, ← LaurentPolynomial.T_zero, LaurentPolynomial.degree_T] at this
  exact absurd this (by simp)

/-- **For the zero character the torus has more**: the empty matrix is not one for the cube. -/
theorem not_torus_zero_empty [NeZero m] (A : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) :
    ¬ IsBasisMatrix ∅ (0 : singularCochain (FlatTorus 4) (ZMod m × ℤ) 1)
      (FlatTorus.cubeCycle 4) A := by
  intro h
  obtain ⟨φ, hφ⟩ := FlatTorus.exists_relativeCocycles_cochainCup_self_cubeCycle 1
  have hrel : φ.1 ∈ relativeCocycles ℝ (FlatTorus 4) ℝ ∅ 2 :=
    Submodule.mem_inf.2 ⟨relativeCochains_le_of_subset (Set.empty_subset _) 2
      (Submodule.mem_inf.1 φ.2).1, (Submodule.mem_inf.1 φ.2).2⟩
  have hmem := realCochain_mem (m := m) ⟨φ.1, hrel⟩
  obtain ⟨c, hc, hcob⟩ := (empty_iff zero_mem_cocycles A).1 h _ hmem
  have hz : singularChainBoundary (FlatTorus 4) 4 (FlatTorus.cubeCycle 4) ∈
      singularChainsIn (FlatTorus 4) ∅ 3 := by
    have := (FlatTorus.isFundamentalCycle_cubeCycle 3).2.1
    rwa [ModelWithCorners.Boundaryless.boundary_eq_empty] at this
  have e := (twistedCoboundaries_pairing zero_mem_cocycles hz hcob hmem).2.1
  rw [twistedPairing_smul_left, twistedPairing_realCochain, hφ, mul_one, mul_eq_zero,
    map_eq_zero_iff _ realConst_injective] at e
  exact hc (e.resolve_right two_ne_zero)

/-- On the disc bundle of the quadric every exact character has the matrix `(-2)`. -/
theorem exists_matrix_exact_character :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (z : singularChain W 4),
      Manifold.IsFundamentalCycle oW z ∧
      ∀ f : singularCochain W (ZMod 2 × ℤ) 0,
        IsTwistedIntersectionMatrix oW
          (singularCoboundary ℤ W (ZMod 2 × ℤ) 0 f) z !![(-2 : ℂ[T;T⁻¹])] := by
  obtain ⟨W, i₁, i₂, i₃, oW, z, hT, hC, hz, hA, -, -⟩ := exists_isTwistedIntersectionMatrix_quadric
  refine ⟨W, i₁, i₂, i₃, oW, z, hz, fun f => ⟨hT, hC, hz, ?_⟩⟩
  have h := of_gauge f hA.2.2.2
  rwa [zero_add] at h

end

end Knot.TwistedIntersectionMatrixSanity
