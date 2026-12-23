/-
Points and edges in the singular chains of the real line.
-/
import Canon.ChainFactorization.ChainAlgebra
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Chains on the multiplicative monoid of real numbers

The chains of points and the edge from `0` to `1`, with their products and boundary.

## Main results

* `ChainFactorization.RealChains.point_mul_point`: points multiply as numbers.
* `ChainFactorization.RealChains.d_edge`: the boundary of the edge is the difference of its ends.
* `ChainFactorization.RealChains.coeff_point`, `ChainFactorization.RealChains.coeff_edge`: the
  coefficient functionals.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open ChainFactorization.EilenbergZilber

noncomputable section

namespace ChainFactorization.RealChains

variable (R : Type) [CommRing R]

/-- The chains of the real line. -/
abbrev C : ChainComplex (ModuleCat.{0} R) ℕ :=
  (TopCat.singularChainComplex R).obj (TopCat.of ℝ)

/-- The constant simplex at a number. -/
def constSimplex (n : ℕ) (x : ℝ) : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ x)

/-- The point at a number. -/
def point (x : ℝ) : (C R).X 0 := TopCat.simplexChain R (constSimplex 0 x)

/-- The edge from `0` to `1`. -/
def edgeSimplex : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv _ _).symm
    ⟨fun t => (t : Fin 2 → ℝ) 1, (continuous_apply 1).comp continuous_subtype_val⟩

/-- The edge from `0` to `1`, as a chain. -/
def edge : (C R).X 1 := TopCat.simplexChain R edgeSimplex

open Classical in
/-- The coefficient of one simplex. -/
def coeff {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋n⦌) : (C R).X n →ₗ[R] R :=
  (Sigma.desc fun τ => if τ = σ then 𝟙 (ModuleCat.of R R) else 0 :
    (C R).X n ⟶ ModuleCat.of R R).hom

open Classical in
/-- The coefficient of a simplex in the chain of another. -/
theorem coeff_apply {n : ℕ} (σ τ : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋n⦌) :
    coeff R σ (TopCat.simplexChain R τ) = if τ = σ then 1 else 0 := by
  refine Eq.trans (congr(ModuleCat.Hom.hom $(Sigma.ι_desc
    (fun τ => if τ = σ then 𝟙 (ModuleCat.of R R) else 0) τ) 1)) ?_
  by_cases h : τ = σ
  · simp [h]
  · simp [h]

/-- Constant simplices are different at different numbers. -/
theorem constSimplex_injective (n : ℕ) : Function.Injective (constSimplex n) := fun x y h => by
  have h' := (TopCat.toSSetObjEquiv _ _).symm.injective h
  have v : stdSimplex ℝ (Fin (n + 1)) := stdSimplex.vertex 0
  exact DFunLike.congr_fun h' v

/-- The edge is no constant simplex. -/
theorem edgeSimplex_ne (x : ℝ) : edgeSimplex ≠ constSimplex 1 x := fun h => by
  have h' := (TopCat.toSSetObjEquiv _ _).symm.injective h
  have e0 := DFunLike.congr_fun h' (stdSimplex.vertex 0)
  have e1 := DFunLike.congr_fun h' (stdSimplex.vertex 1)
  simp at e0 e1
  exact zero_ne_one (e0.trans e1.symm)

open Classical in
/-- The coefficient of a point in the chain of another. -/
theorem coeff_point (x y : ℝ) :
    coeff R (constSimplex 0 x) (point R y) = if y = x then 1 else 0 := by
  refine (coeff_apply R _ _).trans ?_
  by_cases h : y = x
  · simp [h]
  · rw [if_neg h, if_neg fun e => h (constSimplex_injective 0 e)]

/-- The coefficient of the edge in itself. -/
theorem coeff_edge : coeff R edgeSimplex (edge R) = 1 :=
  (coeff_apply R _ _).trans (if_pos rfl)

/-- A number is determined by its zero-simplex. -/
theorem constSimplex_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : ℝ) :
    (TopCat.toSSet.obj (TopCat.of ℝ)).map θ.op (constSimplex n x) = constSimplex m x := rfl

/-- Points multiply as numbers. -/
theorem point_mul_point (x y : ℝ) :
    degreeMul (shuffleProduct R ℝ) (n := 0) rfl (point R x) (point R y) = point R (x * y) := by
  refine (shuffleProduct_apply R rfl (constSimplex 0 x) (constSimplex 0 y)).trans ?_
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  simp only [EZ.sgn, Finset.sum_empty, Finset.range_zero, add_zero, pow_zero, one_smul,
    productTerm]
  rfl

/-- The boundary of the edge is the difference of its ends. -/
theorem d_edge : ((C R).d 1 0).hom (edge R) = point R 1 - point R 0 := by
  have e := congr(ModuleCat.Hom.hom $(ι_d_gop (R := R) (TopCat.toSSet.obj (TopCat.of ℝ))
    (p := 0) edgeSimplex) 1)
  refine e.trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_smul, pow_one, neg_smul, ← sub_eq_add_neg]
  have key : ∀ (i : ℕ) (hi : i < 2) (x : ℝ), (x = if i = 0 then 1 else 0) →
      (TopCat.toSSet.obj (TopCat.of ℝ)).map (gop 0 1 _ (skip_mono i)).op edgeSimplex =
        constSimplex 0 x := by
    intro i hi x hx
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext t
    show (stdSimplex.map _ t : Fin 2 → ℝ) 1 = x
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hx]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [if_pos rfl, Finset.filter_true_of_mem]
      · exact t.2.2
      · intro k _
        apply Fin.ext
        show min (if (k : ℕ) < 0 then (k : ℕ) else k + 1) 1 = 1
        simp
    · rw [if_neg one_ne_zero, Finset.filter_false_of_mem, Finset.sum_empty]
      intro k _ h
      have h' : min (if (k : ℕ) < 1 then (k : ℕ) else k + 1) 1 = 1 := congrArg Fin.val h
      simp at h'
  erw [key 0 (by norm_num) 1 (by simp), key 1 (by norm_num) 0 (by simp)]
  rfl

/-- The point at `1` is a right unit on homogeneous chains. -/
theorem mul_point_one {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋n⦌) :
    degreeMul (shuffleProduct R ℝ) (add_zero n) (TopCat.simplexChain R σ) (point R 1) =
      TopCat.simplexChain R σ := by
  refine (shuffleProduct_apply R (add_zero n) σ (constSimplex 0 1)).trans ?_
  rw [show (Finset.range n).powersetCard n = {Finset.range n} by
      simpa using Finset.powersetCard_self (Finset.range n), Finset.sum_singleton]
  have hs : EZ.sgn n (Finset.range n) = 1 := by
    rw [EZ.sgn, ← two_mul, pow_mul]; simp
  simp only [hs, one_smul, productTerm]
  congr 1
  rw [gop_ext (EZ.lv_mono _) monotone_id (fun x hx => by
      have := EZ.lv_compl (∅ : Finset ℕ) (n := n) x hx
      simp [EZ.lv] at this ⊢
      omega), show gop n n id monotone_id = 𝟙 _ from gop_id n]
  simp only [op_id, Functor.map_id_apply]
  exact simplexMul_oneSimplex σ

/-- An edge times the point at `0` is the constant edge at `0`. -/
theorem edge_mul_point_zero :
    degreeMul (shuffleProduct R ℝ) (n := 1) rfl (edge R) (point R 0) =
      TopCat.simplexChain R (constSimplex 1 0) := by
  refine (shuffleProduct_apply R (n := 1) rfl edgeSimplex (constSimplex 0 0)).trans ?_
  rw [show (Finset.range 1).powersetCard 1 = {Finset.range 1} by
      simpa using Finset.powersetCard_self (Finset.range 1), Finset.sum_singleton]
  have hs : EZ.sgn 1 (Finset.range 1) = 1 := by simp [EZ.sgn]
  simp only [hs, one_smul, productTerm, constSimplex_map]
  congr 1
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext t
  exact mul_zero _

end ChainFactorization.RealChains

end
