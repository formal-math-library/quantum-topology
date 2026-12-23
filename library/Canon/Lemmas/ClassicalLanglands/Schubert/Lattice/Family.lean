/-
Polynomial families of loops.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Cells

/-!
# Polynomial families of loops

A family of loops over `k^τ` with bounded poles and polynomial coefficients moves the Plücker
points of a lattice continuously.  Products of root points with polynomial parameters form such
families.

## Main definitions

* `HopfAlgebra.WeightRep.IsPolyFamily`: polynomial families of loops.
* `HopfAlgebra.WeightRep.rootProd`: products of monomial root points at given parameters.

## Main results

* `HopfAlgebra.WeightRep.exists_isPolyFamily_rootProd`: these products are polynomial families.
* `HopfAlgebra.WeightRep.IsPolyFamily.continuous_points`: the orbit maps are continuous.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries Grassmannian
open scoped Matrix

universe u

namespace LaurentSeries

variable {k : Type*} [Field k]

/-- The coefficients of a product, as a finite sum over the possible degrees. -/
theorem coeff_mul_eq_sum {p q : ℤ} {r s : LaurentSeries k} (hr : r ∈ degreeGE p)
    (hs : s ∈ degreeGE q) (m : ℤ) :
    (r * s).coeff m = ∑ a ∈ Finset.Icc p (m - q), r.coeff a * s.coeff (m - a) := by
  classical
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij hne
    obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
    refine Finset.mem_Icc.2 ⟨not_lt.1 fun h => left_ne_zero_of_mul hne (hr _ h), ?_⟩
    have h2 : q ≤ ij.2 := not_lt.1 fun h => right_ne_zero_of_mul hne (hs _ h)
    omega
  · intro a ha _ c hc _ he
    obtain ⟨-, -, hsa⟩ := Finset.mem_antidiagonal.1 ha
    obtain ⟨-, -, hsc⟩ := Finset.mem_antidiagonal.1 hc
    exact Prod.ext he (by omega)
  · intro a _ hne
    exact ⟨(a, m - a), Finset.mem_antidiagonal.2
      ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne, by simp⟩, hne, rfl⟩
  · intro ij hij _
    obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
    rw [← hsum, add_sub_cancel_left]

end LaurentSeries

namespace HopfAlgebra.WeightRep

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  {τ : Type*}

/-- A family of loops over `k^τ` whose matrices have bounded poles, for the inverses too, and
polynomial coefficients. -/
def IsPolyFamily (M : ℕ) (γ : (τ → k) → LoopGroup k H k) : Prop :=
  (∀ a i j, V.mat (γ a) i j ∈ degreeGE (-M : ℤ) ∧ V.mat (γ a)⁻¹ i j ∈ degreeGE (-M : ℤ)) ∧
    ∀ i j m, ∃ p : MvPolynomial τ k, ∀ a, (V.mat (γ a) i j).coeff m = MvPolynomial.eval a p

/-- A larger bound on the poles. -/
theorem IsPolyFamily.mono {M M' : ℕ} (h : M ≤ M') {γ : (τ → k) → LoopGroup k H k}
    (hγ : V.IsPolyFamily M γ) : V.IsPolyFamily M' γ :=
  ⟨fun a i j => ⟨degreeGE_anti (by omega) (hγ.1 a i j).1,
    degreeGE_anti (by omega) (hγ.1 a i j).2⟩, hγ.2⟩

/-- A curve gives a family along a coordinate. -/
theorem IsPolyCurve.family {M : ℕ} {γ : k → LoopGroup k H k} (hγ : V.IsPolyCurve M γ) (v : τ) :
    V.IsPolyFamily M fun a => γ (a v) := by
  refine ⟨fun a => hγ.1 (a v), fun i j m => ?_⟩
  obtain ⟨p, hp⟩ := hγ.2 i j m
  refine ⟨Polynomial.aeval (MvPolynomial.X v) p, fun a => ?_⟩
  rw [← AffineVariety.aeval_apply_eq_eval, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
    Polynomial.coe_aeval_eq_eval, hp]

/-- A constant family is polynomial. -/
theorem exists_isPolyFamily_const (g : LoopGroup k H k) :
    ∃ M, V.IsPolyFamily M fun _ : τ → k => g := by
  obtain ⟨M, hM⟩ := V.exists_poles_le g
  exact ⟨M, fun _ i j => hM i j, fun i j m =>
    ⟨MvPolynomial.C ((V.mat g i j).coeff m), fun a => (MvPolynomial.eval_C _).symm⟩⟩

/-- Products of families are families. -/
theorem IsPolyFamily.mul {M M' : ℕ} {γ γ' : (τ → k) → LoopGroup k H k}
    (hγ : V.IsPolyFamily M γ) (hγ' : V.IsPolyFamily M' γ') :
    V.IsPolyFamily (M + M') fun a => γ a * γ' a := by
  refine ⟨fun a i j => ⟨?_, ?_⟩, fun i j m => ?_⟩
  · rw [mat_mul, Matrix.mul_apply]
    exact sum_mem fun l _ =>
      degreeGE_anti (by omega) (mul_mem_degreeGE (hγ.1 a i l).1 (hγ'.1 a l j).1)
  · rw [mul_inv_rev, mat_mul, Matrix.mul_apply]
    exact sum_mem fun l _ =>
      degreeGE_anti (by omega) (mul_mem_degreeGE (hγ'.1 a i l).2 (hγ.1 a l j).2)
  · choose p hp using hγ.2
    choose p' hp' using hγ'.2
    refine ⟨∑ l, ∑ q ∈ Finset.Icc (-M : ℤ) (m - -(M' : ℤ)), p i l q * p' l j (m - q), fun a => ?_⟩
    simp only [mat_mul, Matrix.mul_apply, HahnSeries.coeff_sum, map_sum, map_mul, ← hp, ← hp']
    exact Finset.sum_congr rfl fun l _ => coeff_mul_eq_sum (hγ.1 a i l).1 (hγ'.1 a l j).1 m

/-- The product of monomial root points of given roots and degrees, at the parameters. -/
def rootProd (D : CellDatum k H ι X Y) (L : List (ι × ℤ × τ)) (a : τ → k) : LoopGroup k H k :=
  (L.map fun q => D.x q.1 (HahnSeries.single q.2.1 (a q.2.2))).prod

/-- Products of monomial root points are polynomial families, as are their inverses. -/
theorem exists_isPolyFamily_rootProd [NeZero (2 : k)] (L : List (ι × ℤ × τ)) :
    ∃ M, V.IsPolyFamily M (rootProd D L) ∧ V.IsPolyFamily M fun a => (rootProd D L a)⁻¹ := by
  induction L with
  | nil =>
    obtain ⟨M, hM⟩ := V.exists_isPolyFamily_const (τ := τ) 1
    refine ⟨M, ?_, ?_⟩
    · rw [show rootProd D ([] : List (ι × ℤ × τ)) = fun _ => 1 from funext fun _ => rfl]
      exact hM
    · rw [show (fun a => (rootProd D ([] : List (ι × ℤ × τ)) a)⁻¹) = fun _ => 1 from
        funext fun _ => inv_one]
      exact hM
  | cons q L ih =>
    obtain ⟨M, hM, hM'⟩ := ih
    obtain ⟨M₁, h₁⟩ := V.exists_isPolyCurve q.1 q.2.1 1 1
    obtain ⟨M₂, h₂⟩ := V.exists_isPolyCurve q.1 q.2.1 (-1) 1
    simp only [one_mul, mul_one, neg_one_mul] at h₁ h₂
    refine ⟨M₁ + M₂ + M, ?_, ?_⟩
    · exact (((h₁.family V q.2.2).mono V (Nat.le_add_right _ M₂)).mul V hM)
    · have h := hM'.mul V ((h₂.family V q.2.2).mono V (Nat.le_add_left _ M₁))
      refine IsPolyFamily.mono V (show M + (M₁ + M₂) ≤ M₁ + M₂ + M by omega) ?_
      convert h using 1
      funext a
      simp [rootProd, D.x_inv, HahnSeries.single_neg]

variable [NeZero n]

/-- A family whose inverses are polynomial moves the Plücker point of a lattice continuously. -/
theorem IsPolyFamily.continuous_points {M : ℕ} {γ : (τ → k) → LoopGroup k H k}
    (hγ : V.IsPolyFamily M fun a => (γ a)⁻¹) (g : LoopGroup k H k) {N d : ℕ}
    [Nonempty (Fin d → Fin n × Fin (2 * N))] (hN : 0 < N)
    (hband : ∀ a, InBand N (V.lattice (γ a * g)))
    (hd : ∀ a, Module.finrank k
      ((Fin n × Fin (2 * N) → k) ⧸ bandWindow N (V.lattice (γ a * g))) = d) :
    Continuous fun a => pluckerPoint d (bandWindow N (V.lattice (γ a * g))) := by
  have hg : InBand (N + M) (V.lattice g) := by
    have h := (hband 0).comap (fun i j => by simpa using (hγ.1 0 i j).2)
      (fun i j => (hγ.1 0 i j).1) (V.mat_inv_mul (γ 0))
    convert h using 1
    rw [show V.mat (γ 0) = V.mat ((γ 0)⁻¹)⁻¹ by rw [inv_inv], ← lattice_mul, inv_mul_cancel_left]
  have hw : ∀ a, bandWindow N (V.lattice (γ a * g)) =
      (bandWindow (N + M) (V.lattice g)).comap (windowMatrix N (N + M) (V.mat (γ a)⁻¹)).mulVecLin :=
    fun a => by rw [lattice_mul, window_comap le_rfl (fun i j => (hγ.1 a i j).1) hg]
  choose p hp using hγ.2
  let L : Matrix (Fin n × Fin (2 * (N + M))) (Fin n × Fin (2 * N)) (MvPolynomial τ k) :=
    Matrix.of fun q r => p q.1 r.1 (((q.2 : ℤ) - ((N + M : ℕ) : ℤ)) - ((r.2 : ℤ) - N))
  have hL : ∀ a, L.map (MvPolynomial.eval a) = windowMatrix N (N + M) (V.mat (γ a)⁻¹) := fun a =>
    Matrix.ext fun q r => (hp _ _ _ a).symm
  set d' := Module.finrank k ((Fin n × Fin (2 * (N + M)) → k) ⧸ bandWindow (N + M) (V.lattice g))
    with hd'
  have hle : d ≤ d' := by
    have h := finrank_comap_add (windowMatrix N (N + M) (V.mat (γ 0)⁻¹)).mulVecLin
      (bandWindow (N + M) (V.lattice g))
    rw [← hw 0, hd 0, ← hd'] at h
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  have : NeZero (2 * (N + M)) := ⟨by omega⟩
  have : Nonempty (Fin (d + m) → Fin n × Fin (2 * (N + M))) := ⟨fun _ => (0, 0)⟩
  refine continuous_iff_isClosed.2 fun Z hZ => (AffineVariety.isClosed_iff_isAlgebraicSet _).2 ?_
  convert isAlgebraicSet_comap_mem (hd'.symm.trans hm) L
    (fun a => by rw [hL, ← hw]; exact hd a) hZ using 1
  ext a
  rw [Set.mem_preimage, Set.mem_ofPred_eq, hL, hw]

end HopfAlgebra.WeightRep
