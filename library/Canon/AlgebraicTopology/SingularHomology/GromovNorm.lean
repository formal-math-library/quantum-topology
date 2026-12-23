import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Canon.Geometry.Hyperbolic.Hyperboloid

open CategoryTheory Simplicial Opposite
open scoped Matrix

universe u

noncomputable section

namespace TopCat

variable (X : TopCat.{u})

/-- The real singular `n`-chains `C_n(X)` of a topological space `X`: the real vector space with
a basis indexed by the singular `n`-simplices of `X`, the continuous maps from the standard
`n`-simplex to `X`. It is realised as the finitely supported real functions on the
`n`-simplices of the singular simplicial set of `X`.
See more: thurston-gt3m-notes p.136 -/
abbrev RealSingularChain (n : ℕ) : Type u := (toSSet.obj X) _⦋n⦌ →₀ ℝ

/-- The singular boundary map `∂ : C_{n+1}(X) → C_n(X)`, the differential of the real singular
chain complex of `X`: the linear map sending a singular simplex `σ` to the alternating sum
`∑ᵢ (-1)ⁱ dᵢσ` of its faces, where `dᵢσ` is the restriction of `σ` to the face of the standard
simplex opposite to its `i`-th vertex.
See more: thurston-gt3m-notes p.136 -/
def realSingularBoundary (n : ℕ) : X.RealSingularChain (n + 1) →ₗ[ℝ] X.RealSingularChain n :=
  Finsupp.linearCombination ℝ fun σ =>
    ∑ i : Fin _, ((-1 : ℝ) ^ (i : ℕ)) • Finsupp.single ((toSSet.obj X).δ i σ) 1

variable {X} in
/-- The linear map `C_n(X) → C_n(Y)` induced on real singular chains by a continuous map
`f : X → Y`: it sends a singular simplex `σ` to the singular simplex `f ∘ σ`. These maps
commute with the boundary maps, so the real singular chain complex is functorial in the space.
See more: thurston-gt3m-notes p.136
See more: thurston-gt3m-notes p.136
Convention: the real singular chain complex of the page is functorial in the space, and this is its map `C_n(X) → C_n(Y)` for a continuous `f : X → Y`, which the source uses on the same page: the cycle `∑ aᵢ f ∘ σᵢ` represents `f_* α`. -/
def pushRealChain {Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    X.RealSingularChain n →ₗ[ℝ] Y.RealSingularChain n :=
  Finsupp.lmapDomain ℝ ℝ ((toSSet.map f).app _)

variable {X} in
/-- The `ℓ¹`-norm `‖c‖ = ∑ᵢ |aᵢ|` of a real singular chain `c = ∑ᵢ aᵢ σᵢ` of a topological
space `X`, the `σᵢ` being distinct singular simplices: the sum of the absolute values of the
coefficients of `c` in the basis of `C_n(X)` that the singular `n`-simplices form.
See more: thurston-gt3m-notes p.136
See more: thurston-gt3m-notes p.136 -/
def l1Norm {n : ℕ} (c : X.RealSingularChain n) : ℝ := c.sum fun _ a => |a|

/-- The real singular `n`-cycles `Z_n(X)` of a topological space `X`: the singular chains with
boundary zero, a subspace of `C_n(X)`. In degree `0` every chain is a cycle.
See more: thurston-gt3m-notes p.136 -/
def realSingularCycles (n : ℕ) : Submodule ℝ (X.RealSingularChain n) :=
  match n with
  | 0 => ⊤
  | n + 1 => LinearMap.ker (X.realSingularBoundary n)

/-- The `n`-th singular homology `H_n(X; ℝ)` of a topological space `X` with real coefficients:
the cycles modulo the boundaries. It is realised as the image of the space of `n`-cycles in the
quotient of the space of `n`-chains by the boundaries of the `(n + 1)`-chains.
See more: thurston-gt3m-notes p.136 -/
abbrev RealSingularHomology (n : ℕ) : Type u :=
  (X.realSingularCycles n).map (LinearMap.range (X.realSingularBoundary n)).mkQ

variable {X} in
/-- The homology class `[z]` of a real singular cycle `z`: the linear map from the `n`-cycles
onto the homology `H_n(X; ℝ)` that sends a cycle to its coset modulo the boundaries.
See more: thurston-gt3m-notes p.136 -/
def RealSingularHomology.mk {n : ℕ} : X.realSingularCycles n →ₗ[ℝ] X.RealSingularHomology n :=
  (Submodule.mkQ _).submoduleMap _

variable {X} in
def RealSingularHomology.map {Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    X.RealSingularHomology n →ₗ[ℝ] Y.RealSingularHomology n :=
  have hchain (k : ℕ) : pushRealChain f k ∘ₗ X.realSingularBoundary k =
      Y.realSingularBoundary k ∘ₗ pushRealChain f (k + 1) :=
    Finsupp.lhom_ext fun σ a => by
      have hδ (i : Fin _) : (toSSet.map f).app _ ((toSSet.obj X).δ i σ) =
          (toSSet.obj Y).δ i ((toSSet.map f).app _ σ) :=
        (ConcreteCategory.congr_hom (SimplicialObject.δ_naturality (toSSet.map f) i) σ).symm
      simp only [LinearMap.comp_apply, pushRealChain, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, realSingularBoundary, Finsupp.linearCombination_single,
        Finset.smul_sum, map_sum, map_smul, hδ]
  have hcyc : ∀ c ∈ X.realSingularCycles n, pushRealChain f n c ∈ Y.realSingularCycles n :=
    match n with
    | 0 => fun _ _ => Submodule.mem_top
    | k + 1 => fun c hc => by
      simp only [realSingularCycles, LinearMap.mem_ker] at hc ⊢
      rw [← LinearMap.comp_apply, ← hchain, LinearMap.comp_apply, hc, map_zero]
  have hbd : LinearMap.range (X.realSingularBoundary n) ≤
      (LinearMap.range (Y.realSingularBoundary n)).comap (pushRealChain f n) := by
    rintro _ ⟨b, rfl⟩
    exact ⟨pushRealChain f (n + 1) b, by
      rw [← LinearMap.comp_apply, ← hchain, LinearMap.comp_apply]⟩
  (Submodule.mapQ _ _ (pushRealChain f n) hbd).restrict fun _ hx => by
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
    exact Submodule.mem_map_of_mem (hcyc c hc)

variable {X} in
/-- The Gromov norm `‖α‖` of a real singular homology class `α`: the infimum of the ℓ¹-norms
`‖z‖ = ∑ᵢ |aᵢ|` of the singular cycles `z = ∑ᵢ aᵢ σᵢ` whose homology class is `α`. It is a
seminorm on `H_n(X; ℝ)`, and in general not a norm.
See more: thurston-gt3m-notes p.136 -/
def gromovNorm {n : ℕ} (α : X.RealSingularHomology n) : ℝ :=
  ⨅ z : {z : X.realSingularCycles n // Submodule.mkQ _ (z : X.RealSingularChain n) = α.1},
    l1Norm (z.1 : X.RealSingularChain n)

def chainsIn (A : Set X) (n : ℕ) : Submodule ℝ (X.RealSingularChain n) :=
  Finsupp.supported ℝ ℝ {σ | Set.range (X.toSSetObjEquiv _ σ) ⊆ A}

open Classical in
def relativeChainNorm (A : Set X) {n : ℕ} : X.RealSingularChain n ⧸ X.chainsIn A n → ℝ :=
  Quotient.lift (fun c => l1Norm (c.filter fun σ => ¬Set.range (X.toSSetObjEquiv _ σ) ⊆ A))
    fun a b h => by
      have h' := (Finsupp.mem_supported' _ _).1 ((Submodule.quotientRel_def _).1 h)
      congr 1
      ext σ
      simp only [Finsupp.filter_apply]
      split_ifs with hσ
      · rfl
      · have hσ' := h' σ hσ
        simp only [Finsupp.coe_sub, Pi.sub_apply, sub_eq_zero] at hσ'
        exact hσ'

def relativeCycles (A : Set X) (n : ℕ) : Submodule ℝ (X.RealSingularChain n) :=
  match n with
  | 0 => ⊤
  | n + 1 => (X.chainsIn A n).comap (X.realSingularBoundary n)

def relativeBoundaries (A : Set X) (n : ℕ) : Submodule ℝ (X.RealSingularChain n) :=
  (LinearMap.range (X.realSingularBoundary n) : Submodule ℝ (X.RealSingularChain n)) ⊔
    X.chainsIn A n

abbrev RelativeRealSingularHomology (A : Set X) (n : ℕ) : Type u :=
  (X.relativeCycles A n).map (X.relativeBoundaries A n).mkQ

variable {X} in
def relativeGromovNorm {A : Set X} {n : ℕ} (γ : X.RelativeRealSingularHomology A n) : ℝ :=
  ⨅ z : {z : X.relativeCycles A n // (X.relativeBoundaries A n).mkQ z = γ.1},
    X.relativeChainNorm A (Submodule.Quotient.mk (z.1 : X.RealSingularChain n))

variable {X} in
def IsIntegralChain {n : ℕ} (c : X.RealSingularChain n) : Prop := ∀ σ, ∃ m : ℤ, c σ = m

/-- An integral chain that is a cycle modulo `A` and a primitive non-zero class locally at every
point outside `A`. It orients the complement of `A` by itself; no orientation is prescribed. -/
structure OrientingCycle (A : Set X) (n : ℕ) where
  cycle : X.RealSingularChain n
  mem_relativeCycles : cycle ∈ X.relativeCycles A n
  isIntegral : IsIntegralChain cycle
  local_ne_zero : ∀ x ∉ A, cycle ∉ X.relativeBoundaries {x}ᶜ n
  local_primitive : ∀ x ∉ A, ∀ m : ℤ, 2 ≤ m → ∀ (w e : X.RealSingularChain n)
    (b : X.RealSingularChain (n + 1)), IsIntegralChain w → IsIntegralChain b → IsIntegralChain e →
      e ∈ X.chainsIn {x}ᶜ n → cycle ≠ m • w + X.realSingularBoundary n b + e

namespace OrientingCycle

variable {X} {A : Set X}

/-- The norm of the class of an orienting cycle in the relative real singular homology, the
infimum of the norms of the relative cycles homologous to it. -/
def simplicialVolume {n : ℕ} (F : X.OrientingCycle A n) : ℝ :=
  relativeGromovNorm ⟨_, Submodule.mem_map_of_mem F.mem_relativeCycles⟩

end OrientingCycle

end TopCat

namespace Hyperboloid

def straightSimplex {n k : ℕ} (v : Fin (k + 1) → sheet n) :
    C(stdSimplex ℝ (Fin (k + 1)), sheet n) :=
  have hQ (x : Fin (n + 1) → ℝ) :
      lorentzForm n x = -(x 0 * x 0) + ∑ i : Fin n, x i.succ * x i.succ := by
    simp only [lorentzForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ,
      Fin.succ_ne_zero, ↓reduceIte, smul_eq_mul, neg_one_mul, one_mul]
  have hcone : Convex ℝ ({x | lorentzForm n x < 0 ∧ 0 < x 0} : Set (Fin (n + 1) → ℝ)) := by
    rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ a b ha hb hab
    simp only [Set.mem_ofPred_eq, hQ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    set X := ∑ i : Fin n, x i.succ * x i.succ
    set Y := ∑ i : Fin n, y i.succ * y i.succ
    set P := ∑ i : Fin n, x i.succ * y i.succ
    have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hY : 0 ≤ Y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hP : P ^ 2 ≤ X * Y := by
      simpa only [sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => x i.succ) (fun i => y i.succ)
    have hXY : X * Y < (x 0 * y 0) ^ 2 :=
      calc X * Y ≤ X * (y 0 * y 0) := mul_le_mul_of_nonneg_left (by linarith) hX
        _ < x 0 * x 0 * (y 0 * y 0) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = (x 0 * y 0) ^ 2 := by ring
    have hP' : P < x 0 * y 0 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (hP.trans_lt hXY)
    have hsum : ∑ i : Fin n, (a * x i.succ + b * y i.succ) * (a * x i.succ + b * y i.succ) =
        a * a * X + 2 * (a * b) * P + b * b * Y := by
      simp only [X, Y, P, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : a * b * (P - x 0 * y 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) (by linarith)
    have h4 : a * a * (X - x 0 * x 0) + b * b * (Y - y 0 * y 0) < 0 := by
      rcases ha.eq_or_lt with rfl | ha'
      · obtain rfl : b = 1 := by linarith
        linarith
      · have h1 : a * a * (X - x 0 * x 0) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (by linarith)
        have h2 : b * b * (Y - y 0 * y 0) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg b) (by linarith)
        linarith
    refine ⟨?_, ?_⟩
    · rw [hsum]
      linarith
    · rcases ha.eq_or_lt with rfl | ha'
      · obtain rfl : b = 1 := by linarith
        linarith
      · linarith [mul_pos ha' hx0, mul_nonneg hb hy0.le]
  have htime (t : stdSimplex ℝ (Fin (k + 1))) :
      lorentzForm n (∑ i, t i • (v i : Fin (n + 1) → ℝ)) < 0 ∧
        0 < (∑ i, t i • (v i : Fin (n + 1) → ℝ)) 0 :=
    hcone.sum_mem (fun i _ => stdSimplex.zero_le t i) (stdSimplex.sum_eq_one t)
      fun i _ => ⟨by rw [(v i).2.1]; norm_num, (v i).2.2⟩
  { toFun t := ⟨(√(-lorentzForm n (∑ i, t i • (v i : Fin (n + 1) → ℝ))))⁻¹ •
        ∑ i, t i • (v i : Fin (n + 1) → ℝ), by
      obtain ⟨hq, h0⟩ := htime t
      refine ⟨?_, mul_pos (inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 hq))) h0⟩
      rw [QuadraticMap.map_smul, smul_eq_mul, ← mul_inv, Real.mul_self_sqrt (neg_nonneg.2 hq.le),
        inv_neg, neg_mul, inv_mul_cancel₀ hq.ne]⟩
    continuous_toFun := by
      have hα : Continuous fun t : stdSimplex ℝ (Fin (k + 1)) =>
          ∑ i, t i • (v i : Fin (n + 1) → ℝ) :=
        continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
      have hQc : Continuous fun x : Fin (n + 1) → ℝ => lorentzForm n x := by
        simp only [hQ]
        fun_prop
      exact ((((hQc.comp hα).neg.sqrt).inv₀ fun t =>
        (Real.sqrt_pos.2 (neg_pos.2 (htime t).1)).ne').smul hα).subtype_mk _ }

structure Uniformization (n : ℕ) (M : TopCat.{u}) where
  cover : C(sheet n, M)
  isCoveringMap : IsCoveringMap cover
  surjective : Function.Surjective cover
  exists_deck : ∀ x y, cover x = cover y → ∃ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (φ : sheet n → sheet n), (∀ v, lorentzForm n (g *ᵥ v) = lorentzForm n v) ∧
      (∀ z, (φ z : Fin (n + 1) → ℝ) = g *ᵥ z) ∧ φ x = y ∧ cover ∘ φ = cover

namespace Uniformization

variable {n : ℕ} {M : TopCat.{u}} (U : Uniformization n M)

def straightenSimplex {k : ℕ} (τ : (TopCat.toSSet.obj M) _⦋k⦌) : (TopCat.toSSet.obj M) _⦋k⦌ :=
  haveI : SimplyConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    haveI := (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
      ⟨_, single_mem_stdSimplex ℝ (0 : Fin (k + 1))⟩
    inferInstance
  haveI := (convex_stdSimplex ℝ (Fin (k + 1))).locallyPathConnectedSpace
  (M.toSSetObjEquiv _).symm (U.cover.comp (straightSimplex fun i =>
    (U.isCoveringMap.existsUnique_continuousMap_lifts (M.toSSetObjEquiv _ τ) (stdSimplex.vertex 0)
      _ (U.surjective _).choose_spec).exists.choose (stdSimplex.vertex i)))

def straighten (k : ℕ) : M.RealSingularChain k →ₗ[ℝ] M.RealSingularChain k :=
  Finsupp.lmapDomain ℝ ℝ U.straightenSimplex

end Uniformization

end Hyperboloid
