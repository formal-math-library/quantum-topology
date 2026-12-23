import Canon.AlgebraicTopology.SingularHomology.GromovNorm
import Canon.Lemmas.Manifold3.ThickenedTorusCycle
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Lemmas.SingularHomology.KerQuotRange
import Canon.Lemmas.SingularHomology.RealChainOf
import Canon.Lemmas.SingularHomology.SphereSquareHomology
import Canon.Lemmas.SingularHomology.SweptAngle
import Canon.Lemmas.TopManifold.IntervalCycle
import Canon.Lemmas.Topology.TwoPointFibres
import Canon.TopManifold.SimplicialVolume
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Topology.Covering.AddCircle

/-!
# Tests for the real singular chain complex and the Gromov norm
-/

namespace TopCat

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

/-! ### The real singular chain complex: chain groups -/

section Chains

variable (X : TopCat.{u})

/-- `C_n(X)` has a basis indexed by the continuous maps `Δⁿ → X`, the singular `n`-simplices. -/
def singularBasis (n : ℕ) :
    Module.Basis C(stdSimplex ℝ (Fin (n + 1)), X) ℝ (X.RealSingularChain n) :=
  (Finsupp.basisSingleOne (R := ℝ)).reindex (X.toSSetObjEquiv (op ⦋n⦌))

/-- The basis vector of a singular simplex is the chain it carries. -/
theorem singularBasis_apply {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    X.singularBasis n σ = X.realChainOf σ := by
  simp [singularBasis, realChainOf]

/-- The coordinate of a chain `c` at a singular simplex `σ` is the value of `c` there. -/
theorem singularBasis_repr {n : ℕ} (c : X.RealSingularChain n)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (X.singularBasis n).repr c σ = c ((X.toSSetObjEquiv (op ⦋n⦌)).symm σ) := by
  simp [singularBasis]

/-- The chains `z_k` of the loops winding `k` times around the circle are linearly independent
in `C₁(S¹)`: the loops are pairwise distinct singular simplices. -/
theorem linearIndependent_realChainOf_circleLoopSimplex :
    LinearIndependent ℝ fun k : ℤ => (TopCat.of Circle).realChainOf (circleLoopSimplex k) := by
  have h := ((TopCat.of Circle).singularBasis 1).linearIndependent.comp circleLoopSimplex
    circleLoopSimplex_injective
  have h' : (⇑((TopCat.of Circle).singularBasis 1) ∘ circleLoopSimplex) =
      fun k : ℤ => (TopCat.of Circle).realChainOf (circleLoopSimplex k) :=
    funext fun k => singularBasis_apply _ _
  rwa [h'] at h

/-- The `0`-chains of `X` have a basis indexed by the points of `X`: `dim C₀(X)` is the number
of points of `X` (zero when `X` is infinite). -/
theorem finrank_realSingularChain_zero :
    Module.finrank ℝ (X.RealSingularChain 0) = Nat.card X := by
  rw [Module.finrank_eq_nat_card_basis (X.singularBasis 0)]
  exact Nat.card_congr
    { toFun := fun σ => σ default
      invFun := fun x => ContinuousMap.const _ x
      left_inv := fun σ => ContinuousMap.ext fun s => by
        rw [Subsingleton.elim s default]
        rfl
      right_inv := fun x => rfl }

/-- As a set, the `0`-chains of `X` are the finitely supported real functions on the points of
`X`: a singular `0`-simplex is a point of `X`, and the coefficients are real numbers. -/
theorem nonempty_realSingularChain_zero_equiv :
    Nonempty (X.RealSingularChain 0 ≃ (X →₀ ℝ)) :=
  ⟨Finsupp.equivCongrLeft ((X.toSSetObjEquiv (op ⦋0⦌)).trans
    { toFun := fun σ => σ default
      invFun := fun x => ContinuousMap.const _ x
      left_inv := fun σ => ContinuousMap.ext fun s => by
        rw [Subsingleton.elim s default]
        rfl
      right_inv := fun x => rfl })⟩

/-- A one-point space has exactly one singular simplex in each degree, so each of its chain
groups is a line. -/
theorem finrank_realSingularChain_punit (n : ℕ) :
    Module.finrank ℝ ((TopCat.of PUnit.{u + 1}).RealSingularChain n) = 1 := by
  have : Unique C(stdSimplex ℝ (Fin (n + 1)), TopCat.of PUnit.{u + 1}) :=
    ⟨⟨ContinuousMap.const _ PUnit.unit⟩, fun f => ContinuousMap.ext fun _ => rfl⟩
  rw [Module.finrank_eq_nat_card_basis ((TopCat.of PUnit.{u + 1}).singularBasis n),
    Nat.card_unique]

/-- The empty space has no singular simplices: all its chains vanish. -/
theorem realSingularChain_pempty (n : ℕ) (c : (TopCat.of PEmpty.{u + 1}).RealSingularChain n) :
    c = 0 := by
  have : IsEmpty C(stdSimplex ℝ (Fin (n + 1)), TopCat.of PEmpty.{u + 1}) :=
    ⟨fun σ => (σ (stdSimplex.vertex 0)).elim⟩
  exact ((TopCat.of PEmpty.{u + 1}).singularBasis n).repr.injective (Subsingleton.elim _ _)

end Chains

/-! ### The real singular chain complex: the boundary -/

section Boundary

variable (X : TopCat.{u})

/-- The boundary of the chain of a singular simplex `σ : Δⁿ⁺¹ → X` is the alternating sum of the
chains of its faces: `∂σ = ∑ᵢ (-1)ⁱ σ|[v₀, …, v̂ᵢ, …, vₙ₊₁]`. -/
theorem realSingularBoundary_realChainOf {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    X.realSingularBoundary n (X.realChainOf σ) =
      ∑ i : Fin (n + 2), ((-1 : ℝ) ^ (i : ℕ)) • X.realChainOf (σ.comp (stdFace i)) := by
  simp only [realSingularBoundary, realChainOf, Finsupp.linearCombination_single, one_smul,
    toSSet_δ_symm]

/-- The boundary of a singular `1`-simplex is its end point minus its starting point: the face
opposite to the vertex `0` minus the face opposite to the vertex `1`. -/
theorem realSingularBoundary_realChainOf_one (σ : C(stdSimplex ℝ (Fin 2), X)) :
    X.realSingularBoundary 0 (X.realChainOf σ) =
      X.realChainOf (σ.comp (stdFace 0)) - X.realChainOf (σ.comp (stdFace 1)) := by
  rw [realSingularBoundary_realChainOf, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- The boundary of the unit path of the real line is the point `1` minus the point `0`. -/
theorem realSingularBoundary_unitPathSimplex :
    (TopCat.of ℝ).realSingularBoundary 0 ((TopCat.of ℝ).realChainOf unitPathSimplex) =
      (TopCat.of ℝ).realChainOf (constantSimplex (X := TopCat.of ℝ) (1 : ℝ) 0) -
        (TopCat.of ℝ).realChainOf (constantSimplex (X := TopCat.of ℝ) (0 : ℝ) 0) := by
  rw [realSingularBoundary_realChainOf_one, unitPathSimplex_comp_stdFace_zero,
    unitPathSimplex_comp_stdFace_one]

/-- The unit path of the real line is not a cycle. -/
theorem realSingularBoundary_unitPathSimplex_ne_zero :
    (TopCat.of ℝ).realSingularBoundary 0 ((TopCat.of ℝ).realChainOf unitPathSimplex) ≠ 0 := by
  rw [realSingularBoundary_unitPathSimplex, Ne, sub_eq_zero]
  intro h
  have h1 := constantSimplex_injective (X := TopCat.of ℝ) 0 (realChainOf_injective 0 h)
  exact one_ne_zero (α := ℝ) h1

/-- The chains `z_k` of the loops of the circle are cycles. -/
theorem realSingularBoundary_circleLoopSimplex (k : ℤ) :
    (TopCat.of Circle).realSingularBoundary 0
      ((TopCat.of Circle).realChainOf (circleLoopSimplex k)) = 0 := by
  rw [realSingularBoundary_realChainOf_one, circleLoopSimplex_comp_stdFace,
    circleLoopSimplex_comp_stdFace, sub_self]

/-- The three faces of a constant `2`-simplex are the constant `1`-simplex, with signs `+ - +`:
its boundary is the constant `1`-simplex, so it is not a cycle. -/
theorem realSingularBoundary_constantSimplex_two (x : X) :
    X.realSingularBoundary 1 (X.realChainOf (constantSimplex x 2)) =
      X.realChainOf (constantSimplex x 1) := by
  rw [realSingularBoundary_realChainOf]
  simp only [constantSimplex_comp_stdFace]
  rw [← Finset.sum_smul]
  norm_num [Fin.sum_univ_succ]

/-- The simplicial real vector space of singular chains: the simplex category acts on chains
through its action on singular simplices. -/
def chainSimplicialModule : SimplicialObject (ModuleCat.{u} ℝ) where
  obj n := ModuleCat.of ℝ ((toSSet.obj X).obj n →₀ ℝ)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℝ ℝ ((toSSet.obj X).map f))
  map_id n := by
    ext : 1
    exact Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by simp)
  map_comp f g := by
    ext : 1
    exact Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by simp)

/-- The boundary map is the alternating sum of the maps induced on chains by the face maps. -/
theorem realSingularBoundary_eq_sum (n : ℕ) :
    X.realSingularBoundary n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain ℝ ℝ ((toSSet.obj X).δ i) := by
  refine Finsupp.lhom_ext fun σ a => ?_
  simp only [realSingularBoundary, Finsupp.linearCombination_single, LinearMap.sum_apply,
    LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> simp [hi.neg_one_pow]

/-- The boundary map is the differential of Mathlib's alternating face map complex of the
simplicial vector space of chains. -/
theorem realSingularBoundary_eq_objD (n : ℕ) :
    X.realSingularBoundary n =
      (AlternatingFaceMapComplex.objD X.chainSimplicialModule n).hom := by
  rw [realSingularBoundary_eq_sum]
  simp only [AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
  rfl

/-- `∂ ∘ ∂ = 0`: the real singular chains with the boundary maps form a chain complex. -/
theorem realSingularBoundary_comp_realSingularBoundary (n : ℕ) :
    X.realSingularBoundary n ∘ₗ X.realSingularBoundary (n + 1) = 0 := by
  refine LinearMap.ext fun c => ?_
  rw [realSingularBoundary_eq_objD, realSingularBoundary_eq_objD]
  exact congrArg (fun f => f.hom c) (AlternatingFaceMapComplex.d_squared X.chainSimplicialModule n)

end Boundary

/-! ### The real singular chain complex: induced maps -/

section Push

variable {X Y Z : TopCat.{u}}

/-- A continuous map `f` sends the chain of a singular simplex `σ` to the chain of `f ∘ σ`. -/
theorem pushRealChain_realChainOf (f : X ⟶ Y) {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    pushRealChain f n (X.realChainOf σ) = Y.realChainOf (f.hom.comp σ) := by
  simp only [pushRealChain, realChainOf, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    toSSet_map_symm]

/-- The identity map induces the identity on chains. -/
theorem pushRealChain_id (n : ℕ) : pushRealChain (𝟙 X) n = LinearMap.id := by
  refine (X.singularBasis n).ext fun σ => ?_
  rw [singularBasis_apply, pushRealChain_realChainOf]
  rfl

/-- The induced maps on chains compose. -/
theorem pushRealChain_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    pushRealChain (f ≫ g) n = pushRealChain g n ∘ₗ pushRealChain f n := by
  refine (X.singularBasis n).ext fun σ => ?_
  rw [singularBasis_apply, LinearMap.comp_apply, pushRealChain_realChainOf,
    pushRealChain_realChainOf, pushRealChain_realChainOf]
  rfl

/-- The induced maps on chains commute with the boundary: they form a chain map. -/
theorem realSingularBoundary_pushRealChain (f : X ⟶ Y) (n : ℕ) :
    Y.realSingularBoundary n ∘ₗ pushRealChain f (n + 1) =
      pushRealChain f n ∘ₗ X.realSingularBoundary n := by
  refine (X.singularBasis (n + 1)).ext fun σ => ?_
  simp only [singularBasis_apply, LinearMap.comp_apply, pushRealChain_realChainOf,
    realSingularBoundary_realChainOf, map_sum, map_smul]
  rfl

/-- The map `ℝ → S¹`, `t ↦ exp (2πkt i)`, sends the unit path to the loop winding `k` times
around the circle. -/
theorem pushRealChain_unitPathSimplex (k : ℤ) :
    pushRealChain (TopCat.ofHom (X := ℝ) (Y := Circle)
        ⟨fun t => Circle.exp (2 * Real.pi * k * t),
          Circle.exp.continuous.comp (continuous_const.mul continuous_id)⟩) 1
      ((TopCat.of ℝ).realChainOf unitPathSimplex) =
      (TopCat.of Circle).realChainOf (circleLoopSimplex k) := by
  rw [pushRealChain_realChainOf]
  rfl

/-- Pushing forward adds the coefficients of simplices with the same image: under the map from
the real line to a point, the `0`-chain `[1] + [0]` goes to twice the point, and the boundary
`[1] - [0]` of the unit path goes to zero. -/
theorem pushRealChain_const_add {W : TopCat.{0}} (y : W) :
    pushRealChain (TopCat.ofHom (X := ℝ) (ContinuousMap.const ℝ y)) 0
        ((TopCat.of ℝ).realChainOf (constantSimplex (X := TopCat.of ℝ) (1 : ℝ) 0) +
          (TopCat.of ℝ).realChainOf (constantSimplex (X := TopCat.of ℝ) (0 : ℝ) 0)) =
      (2 : ℝ) • W.realChainOf (constantSimplex y 0) := by
  rw [map_add, pushRealChain_realChainOf, pushRealChain_realChainOf, two_smul]
  rfl

end Push

/-! ### The ℓ¹-norm of a chain -/

section Norm

variable {X Y : TopCat.{u}}

/-- The norm of the multiple `a σ` of one singular simplex is `|a|`. -/
theorem l1Norm_smul_realChainOf {n : ℕ} (a : ℝ) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    l1Norm (a • X.realChainOf σ) = |a| := by
  simp [l1Norm, realChainOf, Finsupp.smul_single, Finsupp.sum_single_index]

/-- The chain of a singular simplex has norm `1`. -/
theorem l1Norm_realChainOf {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    l1Norm (X.realChainOf σ) = 1 := by
  simpa using l1Norm_smul_realChainOf 1 σ

/-- The negative of the chain of a singular simplex has norm `1` as well: the norm is not
linear. -/
theorem l1Norm_neg_realChainOf {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    l1Norm (-X.realChainOf σ) = 1 := by
  simpa using l1Norm_smul_realChainOf (-1) σ

/-- The zero chain has norm `0`. -/
theorem l1Norm_zero_chain (n : ℕ) : l1Norm (0 : X.RealSingularChain n) = 0 :=
  Finsupp.sum_zero_index

/-- The norm is additive on chains that have no singular simplex in common. -/
theorem l1Norm_add_of_disjoint {n : ℕ} (c d : X.RealSingularChain n)
    (h : Disjoint c.support d.support) : l1Norm (c + d) = l1Norm c + l1Norm d :=
  Finsupp.sum_add_index_of_disjoint h _

/-- The passage's formula: a finite combination `∑ᵢ aᵢ σᵢ` of pairwise distinct singular
simplices has norm `∑ᵢ |aᵢ|`. -/
theorem l1Norm_sum_smul_realChainOf {n : ℕ} {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (σ : ι → C(stdSimplex ℝ (Fin (n + 1)), X)) (hσ : Set.InjOn σ s) :
    l1Norm (∑ i ∈ s, a i • X.realChainOf (σ i)) = ∑ i ∈ s, |a i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using l1Norm_zero_chain (X := X) n
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, l1Norm_add_of_disjoint,
      l1Norm_smul_realChainOf, ih (hσ.mono (by simp))]
    rw [Finset.disjoint_left]
    intro τ hτ hτ'
    have h1 : τ = (X.toSSetObjEquiv (op ⦋n⦌)).symm (σ j) := by
      have := Finsupp.support_smul hτ
      simpa [realChainOf, Finsupp.support_single] using this
    obtain ⟨i, hi, hi'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hτ')
    have h2 : τ = (X.toSSetObjEquiv (op ⦋n⦌)).symm (σ i) := by
      have := Finsupp.support_smul hi'
      simpa [realChainOf, Finsupp.support_single] using this
    have h3 : σ j = σ i := (X.toSSetObjEquiv (op ⦋n⦌)).symm.injective (h1.symm.trans h2)
    exact hj (hσ (by simp) (by simp [hi]) h3 ▸ hi)

/-- Two distinct singular simplices do not cancel: `a σ + b τ` has norm `|a| + |b|`. -/
theorem l1Norm_smul_add_smul_of_ne {n : ℕ} (a b : ℝ) {σ τ : C(stdSimplex ℝ (Fin (n + 1)), X)}
    (h : σ ≠ τ) : l1Norm (a • X.realChainOf σ + b • X.realChainOf τ) = |a| + |b| := by
  classical
  have key := l1Norm_sum_smul_realChainOf (X := X) ({true, false} : Finset Bool)
    (fun i => if i then a else b) (fun i => if i then σ else τ) (by
      intro i _ j _ hij
      cases i <;> cases j <;> simp_all)
  simpa using key

/-- The difference of two distinct singular simplices has norm `2`, although its coefficients
add up to zero. -/
theorem l1Norm_realChainOf_sub_of_ne {n : ℕ} {σ τ : C(stdSimplex ℝ (Fin (n + 1)), X)}
    (h : σ ≠ τ) : l1Norm (X.realChainOf σ - X.realChainOf τ) = 2 := by
  have key := l1Norm_smul_add_smul_of_ne 1 (-1) h
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at key
  rw [key]
  norm_num

/-- The `0`-chain `[1] - [0]` of the real line has norm `2`. -/
theorem l1Norm_point_one_sub_point_zero :
    l1Norm ((TopCat.of ℝ).realChainOf (constantSimplex (X := TopCat.of ℝ) (1 : ℝ) 0) -
      (TopCat.of ℝ).realChainOf (constantSimplex (X := TopCat.of ℝ) (0 : ℝ) 0)) = 2 :=
  l1Norm_realChainOf_sub_of_ne fun h =>
    one_ne_zero (α := ℝ) (constantSimplex_injective (X := TopCat.of ℝ) 0 h)

/-- The coefficients of one and the same singular simplex are added before absolute values are
taken: `a σ + b σ` has norm `|a + b|`. -/
theorem l1Norm_smul_add_smul_same {n : ℕ} (a b : ℝ) (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    l1Norm (a • X.realChainOf σ + b • X.realChainOf σ) = |a + b| := by
  rw [← add_smul, l1Norm_smul_realChainOf]

/-- The norm of a chain is not negative. -/
theorem l1Norm_nonneg {n : ℕ} (c : X.RealSingularChain n) : 0 ≤ l1Norm c :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Only the zero chain has norm `0`. -/
theorem l1Norm_eq_zero_iff {n : ℕ} (c : X.RealSingularChain n) : l1Norm c = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ l1Norm_zero_chain n⟩
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => abs_nonneg (c σ)).1 h
  refine Finsupp.ext fun σ => ?_
  by_cases hσ : σ ∈ c.support
  · exact abs_eq_zero.1 (h0 σ hσ)
  · exact Finsupp.notMem_support_iff.1 hσ

/-- The norm is absolutely homogeneous. -/
theorem l1Norm_smul_chain {n : ℕ} (a : ℝ) (c : X.RealSingularChain n) :
    l1Norm (a • c) = |a| * l1Norm c := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [l1Norm_zero_chain]
  · rw [l1Norm, Finsupp.sum_smul_index' (fun _ => abs_zero), l1Norm, Finsupp.mul_sum]
    simp [abs_mul]

/-- The triangle inequality. -/
theorem l1Norm_add_le {n : ℕ} (c d : X.RealSingularChain n) :
    l1Norm (c + d) ≤ l1Norm c + l1Norm d := by
  classical
  have hc : l1Norm c = ∑ σ ∈ c.support ∪ d.support, |c σ| :=
    Finsupp.sum_of_support_subset c Finset.subset_union_left _ fun _ _ => abs_zero
  have hd : l1Norm d = ∑ σ ∈ c.support ∪ d.support, |d σ| :=
    Finsupp.sum_of_support_subset d Finset.subset_union_right _ fun _ _ => abs_zero
  have hcd : l1Norm (c + d) = ∑ σ ∈ c.support ∪ d.support, |(c + d) σ| :=
    Finsupp.sum_of_support_subset (c + d) Finsupp.support_add _ fun _ _ => abs_zero
  rw [hc, hd, hcd, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun σ _ => abs_add_le (c σ) (d σ)

/-- The norm of a finite sum of chains is at most the sum of their norms. -/
theorem l1Norm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → X.RealSingularChain n) :
    l1Norm (∑ i ∈ s, c i) ≤ ∑ i ∈ s, l1Norm (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_zero_chain]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (l1Norm_add_le _ _).trans (by gcongr)

/-- A continuous map does not increase the norm of a chain. -/
theorem l1Norm_pushRealChain_le (f : X ⟶ Y) {n : ℕ} (c : X.RealSingularChain n) :
    l1Norm (pushRealChain f n c) ≤ l1Norm c := by
  have h : pushRealChain f n c =
      ∑ σ ∈ c.support, Finsupp.single ((toSSet.map f).app (op ⦋n⦌) σ) (c σ) := by
    simp [pushRealChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum]
  rw [h]
  refine (l1Norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [l1Norm, Finsupp.sum_single_index]

/-- Thurston's example: the loop `σᵢ` winding `i` times around the circle, divided by `i`, is a
cycle of norm `1 / i`. -/
theorem l1Norm_circleLoop_div (i : ℕ) :
    l1Norm ((1 / (i : ℝ)) • (TopCat.of Circle).realChainOf (circleLoopSimplex i)) = 1 / i := by
  rw [l1Norm_smul_realChainOf, abs_of_nonneg (by positivity)]

/-- The chains `(1 / i) σᵢ` of the circle are cycles. -/
theorem realSingularBoundary_circleLoop_div (i : ℕ) :
    (TopCat.of Circle).realSingularBoundary 0
      ((1 / (i : ℝ)) • (TopCat.of Circle).realChainOf (circleLoopSimplex i)) = 0 := by
  rw [map_smul, realSingularBoundary_circleLoopSimplex, smul_zero]

/-- The boundary `[1] - [0]` of the unit path of the real line has norm `2`. -/
theorem l1Norm_realSingularBoundary_unitPathSimplex :
    l1Norm ((TopCat.of ℝ).realSingularBoundary 0 ((TopCat.of ℝ).realChainOf unitPathSimplex)) =
      2 := by
  rw [realSingularBoundary_unitPathSimplex]
  exact l1Norm_realChainOf_sub_of_ne fun h =>
    one_ne_zero (α := ℝ) (constantSimplex_injective (X := TopCat.of ℝ) 0 h)

/-- A continuous map can decrease the norm: the chain `[1] - [0]` of the real line has norm `2`
and its image in a one-point space has norm `0`. -/
theorem l1Norm_pushRealChain_const_sub {W : TopCat.{0}} (y : W) :
    l1Norm (pushRealChain (TopCat.ofHom (X := ℝ) (ContinuousMap.const ℝ y)) 0
        ((TopCat.of ℝ).realChainOf (constantSimplex (X := TopCat.of ℝ) (1 : ℝ) 0) -
          (TopCat.of ℝ).realChainOf (constantSimplex (X := TopCat.of ℝ) (0 : ℝ) 0))) = 0 := by
  rw [map_sub, pushRealChain_realChainOf, pushRealChain_realChainOf]
  have : (ContinuousMap.const ℝ y).comp (constantSimplex (X := TopCat.of ℝ) (1 : ℝ) 0) =
      (ContinuousMap.const ℝ y).comp (constantSimplex (X := TopCat.of ℝ) (0 : ℝ) 0) := rfl
  change l1Norm (W.realChainOf ((ContinuousMap.const ℝ y).comp _) -
    W.realChainOf ((ContinuousMap.const ℝ y).comp _)) = 0
  rw [this, sub_self, l1Norm_zero_chain]

end Norm

/-! ### Cycles -/

section Cycles

variable {X Y : TopCat.{u}}

/-- Every singular `0`-simplex, a point of the space, is a cycle: in degree `0` there is no
condition. -/
theorem realChainOf_mem_realSingularCycles_zero (σ : C(stdSimplex ℝ (Fin 1), X)) :
    X.realChainOf σ ∈ X.realSingularCycles 0 :=
  Submodule.mem_top

/-- In positive degrees the cycles are the chains whose boundary is zero. -/
theorem mem_realSingularCycles_succ {n : ℕ} (c : X.RealSingularChain (n + 1)) :
    c ∈ X.realSingularCycles (n + 1) ↔ X.realSingularBoundary n c = 0 :=
  LinearMap.mem_ker

/-- Boundaries are cycles. -/
theorem range_realSingularBoundary_le_realSingularCycles (n : ℕ) :
    LinearMap.range (X.realSingularBoundary n) ≤ X.realSingularCycles n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    rintro _ ⟨b, rfl⟩
    exact LinearMap.congr_fun (realSingularBoundary_comp_realSingularBoundary X n) b

/-- Example. The loops of the circle are `1`-cycles. -/
theorem circleLoopSimplex_mem_realSingularCycles (k : ℤ) :
    (TopCat.of Circle).realChainOf (circleLoopSimplex k) ∈
      (TopCat.of Circle).realSingularCycles 1 :=
  realSingularBoundary_circleLoopSimplex k

/-- Non-example. The unit path of the real line is not a cycle: its two ends are different. -/
theorem unitPathSimplex_notMem_realSingularCycles :
    (TopCat.of ℝ).realChainOf unitPathSimplex ∉ (TopCat.of ℝ).realSingularCycles 1 :=
  realSingularBoundary_unitPathSimplex_ne_zero

/-- Example. A constant `1`-simplex is a cycle. -/
theorem constantSimplex_one_mem_realSingularCycles (x : X) :
    X.realChainOf (constantSimplex x 1) ∈ X.realSingularCycles 1 := by
  rw [mem_realSingularCycles_succ, realSingularBoundary_realChainOf_one,
    constantSimplex_comp_stdFace, constantSimplex_comp_stdFace, sub_self]

/-- Non-example. A constant `2`-simplex is not a cycle: its boundary is the constant
`1`-simplex. -/
theorem constantSimplex_two_notMem_realSingularCycles (x : X) :
    X.realChainOf (constantSimplex x 2) ∉ X.realSingularCycles 2 := by
  rw [mem_realSingularCycles_succ, realSingularBoundary_constantSimplex_two]
  exact fun h => one_ne_zero (α := ℝ) (Finsupp.single_eq_zero.1 h)

/-- A continuous map sends cycles to cycles. -/
theorem pushRealChain_mem_realSingularCycles (f : X ⟶ Y) {n : ℕ} {c : X.RealSingularChain n}
    (hc : c ∈ X.realSingularCycles n) : pushRealChain f n c ∈ Y.realSingularCycles n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    rw [mem_realSingularCycles_succ] at hc ⊢
    rw [← LinearMap.comp_apply, realSingularBoundary_pushRealChain, LinearMap.comp_apply, hc,
      map_zero]

end Cycles

/-! ### Homology classes -/

section Classes

variable {X Y : TopCat.{u}}

/-- Every homology class is the class of a cycle. -/
theorem RealSingularHomology.mk_surjective (n : ℕ) :
    Function.Surjective (RealSingularHomology.mk (X := X) (n := n)) :=
  LinearMap.submoduleMap_surjective _ _

/-- The class of a cycle is its coset in the quotient of the chains by the boundaries. -/
theorem RealSingularHomology.coe_mk {n : ℕ} (z : X.realSingularCycles n) :
    ((RealSingularHomology.mk z : X.RealSingularHomology n) :
        X.RealSingularChain n ⧸ LinearMap.range (X.realSingularBoundary n)) =
      Submodule.Quotient.mk (z : X.RealSingularChain n) :=
  rfl

/-- Two cycles have the same homology class exactly when their difference is a boundary. -/
theorem RealSingularHomology.mk_eq_mk_iff {n : ℕ} (z z' : X.realSingularCycles n) :
    RealSingularHomology.mk z = RealSingularHomology.mk z' ↔
      (z : X.RealSingularChain n) - z' ∈ LinearMap.range (X.realSingularBoundary n) := by
  rw [Subtype.ext_iff]
  exact Submodule.Quotient.eq _

/-- The class of a cycle is zero exactly when the cycle is a boundary. -/
theorem RealSingularHomology.mk_eq_zero_iff {n : ℕ} (z : X.realSingularCycles n) :
    RealSingularHomology.mk z = 0 ↔
      (z : X.RealSingularChain n) ∈ LinearMap.range (X.realSingularBoundary n) := by
  have h := RealSingularHomology.mk_eq_mk_iff z 0
  rwa [map_zero, Submodule.coe_zero, sub_zero] at h

/-- The augmentation `C₀(X) → ℝ`: the sum of the coefficients of a `0`-chain. -/
def realAugmentation (X : TopCat.{u}) : X.RealSingularChain 0 →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun _ => (1 : ℝ)

/-- The augmentation of a point is `1`. -/
theorem realAugmentation_realChainOf (σ : C(stdSimplex ℝ (Fin 1), X)) :
    X.realAugmentation (X.realChainOf σ) = 1 := by
  simp [realAugmentation, realChainOf]

/-- The augmentation vanishes on the boundaries of `1`-chains. -/
theorem realAugmentation_realSingularBoundary (b : X.RealSingularChain 1) :
    X.realAugmentation (X.realSingularBoundary 0 b) = 0 := by
  have h : X.realAugmentation ∘ₗ X.realSingularBoundary 0 = 0 := by
    refine (X.singularBasis 1).ext fun σ => ?_
    rw [singularBasis_apply, LinearMap.comp_apply, realSingularBoundary_realChainOf_one, map_sub,
      realAugmentation_realChainOf, realAugmentation_realChainOf, sub_self]
    rfl
  exact LinearMap.congr_fun h b

/-- Homologous `0`-cycles have the same sum of coefficients. -/
theorem realAugmentation_eq_of_mk_eq {z z' : X.realSingularCycles 0}
    (h : RealSingularHomology.mk z = RealSingularHomology.mk z') :
    X.realAugmentation z = X.realAugmentation z' := by
  obtain ⟨b, hb⟩ := (RealSingularHomology.mk_eq_mk_iff z z').1 h
  rw [← sub_eq_zero, ← map_sub, ← hb, realAugmentation_realSingularBoundary]

/-- The absolute value of the sum of the coefficients of a `0`-chain is at most its norm. -/
theorem abs_realAugmentation_le (c : X.RealSingularChain 0) :
    |X.realAugmentation c| ≤ l1Norm c := by
  simp only [realAugmentation, Finsupp.linearCombination_apply, smul_eq_mul, mul_one, l1Norm,
    Finsupp.sum]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Example. In the real line the points `0` and `1` have the same class in `H₀`, being the two
ends of the unit path, although they are different cycles. -/
theorem mk_point_one_eq_mk_point_zero :
    RealSingularHomology.mk (⟨(TopCat.of ℝ).realChainOf
        (constantSimplex (X := TopCat.of ℝ) (1 : ℝ) 0), Submodule.mem_top⟩ :
          (TopCat.of ℝ).realSingularCycles 0) =
      RealSingularHomology.mk (⟨(TopCat.of ℝ).realChainOf
        (constantSimplex (X := TopCat.of ℝ) (0 : ℝ) 0), Submodule.mem_top⟩ :
          (TopCat.of ℝ).realSingularCycles 0) := by
  rw [RealSingularHomology.mk_eq_mk_iff]
  exact ⟨_, realSingularBoundary_unitPathSimplex⟩

/-- Non-example. The class in `H₀` of a point is not zero, and the multiples `a [x]`, `b [x]` of
a point with `a ≠ b` have different classes. -/
theorem mk_smul_point_injective (x : X) :
    Function.Injective fun a : ℝ => RealSingularHomology.mk
      (⟨a • X.realChainOf (constantSimplex x 0), Submodule.mem_top⟩ : X.realSingularCycles 0) := by
  intro a b h
  have h' := realAugmentation_eq_of_mk_eq h
  simpa [realAugmentation_realChainOf] using h'

/-- The Kronecker pairing. A linear functional `φ` on the `n`-chains that vanishes on the
boundaries descends to the quotient of the chains by the boundaries, and its value at the class
of a cycle `z` is `φ z`. -/
theorem RealSingularHomology.liftQ_mk {n : ℕ} (φ : X.RealSingularChain n →ₗ[ℝ] ℝ)
    (hφ : LinearMap.range (X.realSingularBoundary n) ≤ LinearMap.ker φ)
    (z : X.realSingularCycles n) :
    (LinearMap.range (X.realSingularBoundary n)).liftQ φ hφ
      (RealSingularHomology.mk z : X.RealSingularHomology n) = φ z :=
  rfl

/-- The boundaries of `1`-chains have augmentation zero. -/
theorem range_realSingularBoundary_le_ker_realAugmentation :
    LinearMap.range (X.realSingularBoundary 0) ≤ LinearMap.ker X.realAugmentation := by
  rintro _ ⟨b, rfl⟩
  exact realAugmentation_realSingularBoundary b

/-- Value. The augmentation descends to `H₀`, and at the class of `a` times a point it takes the
value `a`: the class of a point has degree `1`, not `-1`. -/
theorem liftQ_realAugmentation_mk_smul_point (x : X) (a : ℝ) :
    (LinearMap.range (X.realSingularBoundary 0)).liftQ X.realAugmentation
      range_realSingularBoundary_le_ker_realAugmentation
      (RealSingularHomology.mk (⟨a • X.realChainOf (constantSimplex x 0), Submodule.mem_top⟩ :
        X.realSingularCycles 0) : X.RealSingularHomology 0) = a := by
  rw [RealSingularHomology.liftQ_mk, map_smul, realAugmentation_realChainOf, smul_eq_mul, mul_one]

/-- Example. The class of a constant `1`-simplex is zero: it is the boundary of the constant
`2`-simplex. -/
theorem mk_constantSimplex_one (x : X) :
    RealSingularHomology.mk (⟨X.realChainOf (constantSimplex x 1),
      constantSimplex_one_mem_realSingularCycles x⟩ : X.realSingularCycles 1) = 0 := by
  rw [RealSingularHomology.mk_eq_zero_iff]
  exact ⟨_, realSingularBoundary_constantSimplex_two X x⟩

/-- The map induced on homology by a continuous map sends the class of a cycle `z` to the class
of the cycle `f ∘ z`. -/
theorem RealSingularHomology.map_mk (f : X ⟶ Y) {n : ℕ} (z : X.realSingularCycles n) :
    RealSingularHomology.map f n (RealSingularHomology.mk z) =
      RealSingularHomology.mk ⟨pushRealChain f n z, pushRealChain_mem_realSingularCycles f z.2⟩ :=
  rfl

end Classes

/-! ### The Gromov norm -/

section Gromov

variable {X Y : TopCat.{u}}

/-- The Gromov norm is not negative. -/
theorem gromovNorm_nonneg {n : ℕ} (α : X.RealSingularHomology n) : 0 ≤ gromovNorm α :=
  Real.iInf_nonneg fun _ => l1Norm_nonneg _

/-- The Gromov norm of the class of a cycle is at most the norm of the cycle. -/
theorem gromovNorm_mk_le {n : ℕ} (z : X.realSingularCycles n) :
    gromovNorm (RealSingularHomology.mk z) ≤ l1Norm (z : X.RealSingularChain n) :=
  ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact l1Norm_nonneg _⟩
    (⟨z, rfl⟩ : {w : X.realSingularCycles n //
      (LinearMap.range (X.realSingularBoundary n)).mkQ w = (RealSingularHomology.mk z).1})

/-- The passage's formula: the Gromov norm of a class is the greatest lower bound of the norms
of the cycles in this class. -/
theorem le_gromovNorm_iff {n : ℕ} (α : X.RealSingularHomology n) (r : ℝ) :
    r ≤ gromovNorm α ↔
      ∀ z : X.realSingularCycles n, RealSingularHomology.mk z = α →
        r ≤ l1Norm (z : X.RealSingularChain n) := by
  constructor
  · rintro h z rfl
    exact h.trans (gromovNorm_mk_le z)
  · intro h
    obtain ⟨z₀, hz₀⟩ := RealSingularHomology.mk_surjective n α
    have : Nonempty {w : X.realSingularCycles n //
        (LinearMap.range (X.realSingularBoundary n)).mkQ w = α.1} :=
      ⟨⟨z₀, congrArg Subtype.val hz₀⟩⟩
    exact le_ciInf fun w => h w.1 (Subtype.ext w.2)

/-- The Gromov norm of the zero class is `0`. -/
theorem gromovNorm_zero (n : ℕ) : gromovNorm (0 : X.RealSingularHomology n) = 0 := by
  refine le_antisymm ?_ (gromovNorm_nonneg _)
  have h := gromovNorm_mk_le (0 : X.realSingularCycles n)
  rwa [map_zero, Submodule.coe_zero, l1Norm_zero_chain] at h

/-- The Gromov norm is absolutely homogeneous. -/
theorem gromovNorm_smul {n : ℕ} (a : ℝ) (α : X.RealSingularHomology n) :
    gromovNorm (a • α) = |a| * gromovNorm α := by
  have key : ∀ (b : ℝ) (β : X.RealSingularHomology n),
      gromovNorm (b • β) ≤ |b| * gromovNorm β := by
    intro b β
    rcases eq_or_ne b 0 with rfl | hb
    · rw [zero_smul, gromovNorm_zero, abs_zero, zero_mul]
    · have hb' : 0 < |b| := abs_pos.2 hb
      rw [← div_le_iff₀' hb', le_gromovNorm_iff]
      rintro z rfl
      rw [div_le_iff₀' hb', ← l1Norm_smul_chain, ← map_smul]
      exact gromovNorm_mk_le (b • z)
  refine le_antisymm (key a α) ?_
  rcases eq_or_ne a 0 with rfl | ha
  · rw [abs_zero, zero_mul]
    exact gromovNorm_nonneg _
  · have h := key a⁻¹ (a • α)
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul, abs_inv] at h
    calc |a| * gromovNorm α ≤ |a| * (|a|⁻¹ * gromovNorm (a • α)) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg a)
      _ = gromovNorm (a • α) := mul_inv_cancel_left₀ (abs_ne_zero.2 ha) _

/-- The Gromov norm satisfies the triangle inequality: with the two properties before, it is a
seminorm on the homology. -/
theorem gromovNorm_add_le {n : ℕ} (α β : X.RealSingularHomology n) :
    gromovNorm (α + β) ≤ gromovNorm α + gromovNorm β := by
  rw [← sub_le_iff_le_add, le_gromovNorm_iff]
  rintro z rfl
  rw [sub_le_comm, le_gromovNorm_iff]
  rintro w rfl
  rw [sub_le_iff_le_add]
  calc gromovNorm (RealSingularHomology.mk z + RealSingularHomology.mk w)
      = gromovNorm (RealSingularHomology.mk (z + w)) := by rw [map_add]
    _ ≤ l1Norm ((z + w : X.realSingularCycles n) : X.RealSingularChain n) := gromovNorm_mk_le _
    _ ≤ l1Norm (z : X.RealSingularChain n) + l1Norm (w : X.RealSingularChain n) :=
      l1Norm_add_le _ _
    _ = l1Norm (w : X.RealSingularChain n) + l1Norm (z : X.RealSingularChain n) := add_comm _ _

/-- A continuous map does not increase the Gromov norm. -/
theorem gromovNorm_map_le (f : X ⟶ Y) {n : ℕ} (α : X.RealSingularHomology n) :
    gromovNorm (RealSingularHomology.map f n α) ≤ gromovNorm α := by
  rw [le_gromovNorm_iff]
  rintro z rfl
  rw [RealSingularHomology.map_mk]
  exact (gromovNorm_mk_le _).trans (l1Norm_pushRealChain_le f _)

/-- Value. In degree `0` the class `a [x]` of a multiple of a point has Gromov norm `|a|`: every
cycle in this class has sum of coefficients `a`. -/
theorem gromovNorm_smul_point (x : X) (a : ℝ) :
    gromovNorm (RealSingularHomology.mk
      (⟨a • X.realChainOf (constantSimplex x 0), Submodule.mem_top⟩ : X.realSingularCycles 0)) =
      |a| := by
  refine le_antisymm ((gromovNorm_mk_le _).trans (le_of_eq (l1Norm_smul_realChainOf a _))) ?_
  rw [le_gromovNorm_iff]
  intro z hz
  have h := realAugmentation_eq_of_mk_eq hz
  rw [map_smul, realAugmentation_realChainOf, smul_eq_mul, mul_one] at h
  rw [← h]
  exact abs_realAugmentation_le _

/-- The singular `2`-simplex `(t₀, t₁, t₂) ↦ exp (2π (a t₁ + (a + b) t₂) i)` of the circle: its
faces are the loops winding `b`, `a + b` and `a` times. -/
def circleTriangleSimplex (a b : ℤ) : C(stdSimplex ℝ (Fin 3), TopCat.of Circle) :=
  ⟨fun t => Circle.exp (2 * Real.pi * (a * t.1 1 + (a + b) * t.1 2)),
    Circle.exp.continuous.comp (continuous_const.mul
      ((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).add
        (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))))⟩

/-- The faces of the `2`-simplex `circleTriangleSimplex a b`. -/
theorem circleTriangleSimplex_comp_stdFace (a b : ℤ) :
    (circleTriangleSimplex a b).comp (stdFace 0) = circleLoopSimplex b ∧
      (circleTriangleSimplex a b).comp (stdFace 1) = circleLoopSimplex (a + b) ∧
      (circleTriangleSimplex a b).comp (stdFace 2) = circleLoopSimplex a := by
  refine ⟨ContinuousMap.ext fun s => ?_, ContinuousMap.ext fun s => ?_,
    ContinuousMap.ext fun s => ?_⟩
  · have h1 : (stdFace (0 : Fin 3) s) 1 = s 0 := stdFace_apply_succAbove (0 : Fin 3) s 0
    have h2 : (stdFace (0 : Fin 3) s) 2 = s 1 := stdFace_apply_succAbove (0 : Fin 3) s 1
    have hs : s 0 = 1 - s 1 := by
      have := stdSimplex.sum_eq_one s
      rw [Fin.sum_univ_two] at this
      linarith
    show Circle.exp (2 * Real.pi * (a * (stdFace (0 : Fin 3) s) 1 +
      (a + b) * (stdFace (0 : Fin 3) s) 2)) = Circle.exp (2 * Real.pi * b * s 1)
    rw [h1, h2, hs]
    have e : 2 * Real.pi * ((a : ℝ) * (1 - s 1) + (a + b) * s 1) =
        2 * Real.pi * b * s 1 + 2 * Real.pi * a := by ring
    rw [e, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]
  · have h1 : (stdFace (1 : Fin 3) s) 1 = 0 := stdFace_apply_self (1 : Fin 3) s
    have h2 : (stdFace (1 : Fin 3) s) 2 = s 1 := stdFace_apply_succAbove (1 : Fin 3) s 1
    show Circle.exp (2 * Real.pi * (a * (stdFace (1 : Fin 3) s) 1 +
      (a + b) * (stdFace (1 : Fin 3) s) 2)) = Circle.exp (2 * Real.pi * ((a + b : ℤ) : ℝ) * s 1)
    rw [h1, h2]
    push_cast
    congr 1
    ring
  · have h1 : (stdFace (2 : Fin 3) s) 1 = s 1 := stdFace_apply_succAbove (2 : Fin 3) s 1
    have h2 : (stdFace (2 : Fin 3) s) 2 = 0 := stdFace_apply_self (2 : Fin 3) s
    show Circle.exp (2 * Real.pi * (a * (stdFace (2 : Fin 3) s) 1 +
      (a + b) * (stdFace (2 : Fin 3) s) 2)) = Circle.exp (2 * Real.pi * a * s 1)
    rw [h1, h2]
    congr 1
    ring

/-- The loop winding `a + b` times around the circle is homologous to the sum of the loops
winding `a` times and `b` times. -/
theorem circleLoopSimplex_add_sub_mem_range (a b : ℤ) :
    (TopCat.of Circle).realChainOf (circleLoopSimplex a) +
        (TopCat.of Circle).realChainOf (circleLoopSimplex b) -
        (TopCat.of Circle).realChainOf (circleLoopSimplex (a + b)) ∈
      LinearMap.range ((TopCat.of Circle).realSingularBoundary 1) := by
  refine ⟨(TopCat.of Circle).realChainOf (circleTriangleSimplex a b), ?_⟩
  obtain ⟨h0, h1, h2⟩ := circleTriangleSimplex_comp_stdFace a b
  rw [realSingularBoundary_realChainOf, Fin.sum_univ_three, h0, h1, h2]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two]
  norm_num
  abel

/-- Thurston's cycles: for `k ≥ 1` the cycle `(1 / k) σ_k`, where `σ_k` winds `k` times around
the circle, is homologous to the loop `σ₁` going once around the circle. -/
theorem mk_circleLoop_div (k : ℕ) (hk : 1 ≤ k) :
    RealSingularHomology.mk (⟨(1 / (k : ℝ)) • (TopCat.of Circle).realChainOf
        (circleLoopSimplex k), realSingularBoundary_circleLoop_div k⟩ :
          (TopCat.of Circle).realSingularCycles 1) =
      RealSingularHomology.mk (⟨(TopCat.of Circle).realChainOf (circleLoopSimplex 1),
        circleLoopSimplex_mem_realSingularCycles 1⟩ : (TopCat.of Circle).realSingularCycles 1) := by
  have key : ∀ m : ℕ, 1 ≤ m → (TopCat.of Circle).realChainOf (circleLoopSimplex m) -
      (m : ℝ) • (TopCat.of Circle).realChainOf (circleLoopSimplex 1) ∈
        LinearMap.range ((TopCat.of Circle).realSingularBoundary 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h := circleLoopSimplex_add_sub_mem_range m 1
      have e : (TopCat.of Circle).realChainOf (circleLoopSimplex ((m + 1 : ℕ) : ℤ)) -
          ((m + 1 : ℕ) : ℝ) • (TopCat.of Circle).realChainOf (circleLoopSimplex 1) =
          ((TopCat.of Circle).realChainOf (circleLoopSimplex m) -
            (m : ℝ) • (TopCat.of Circle).realChainOf (circleLoopSimplex 1)) -
          ((TopCat.of Circle).realChainOf (circleLoopSimplex m) +
            (TopCat.of Circle).realChainOf (circleLoopSimplex 1) -
            (TopCat.of Circle).realChainOf (circleLoopSimplex (m + 1))) := by
        push_cast
        rw [add_smul, one_smul]
        abel
      rw [e]
      exact Submodule.sub_mem _ ih h
  rw [RealSingularHomology.mk_eq_mk_iff]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : (1 / (k : ℝ)) • (TopCat.of Circle).realChainOf (circleLoopSimplex k) -
      (TopCat.of Circle).realChainOf (circleLoopSimplex 1) =
      (1 / (k : ℝ)) • ((TopCat.of Circle).realChainOf (circleLoopSimplex k) -
        (k : ℝ) • (TopCat.of Circle).realChainOf (circleLoopSimplex 1)) := by
    rw [smul_sub, smul_smul, one_div, inv_mul_cancel₀ hk', one_smul]
  show (1 / (k : ℝ)) • (TopCat.of Circle).realChainOf (circleLoopSimplex k) -
      (TopCat.of Circle).realChainOf (circleLoopSimplex 1) ∈ _
  rw [e]
  exact Submodule.smul_mem _ _ (key k hk)

/-- Example (Thurston). The class in `H₁(S¹; ℝ)` of the loop going once around the circle has
Gromov norm `0`: it is the class of the cycles `(1 / k) σ_k`, of norm `1 / k`. -/
theorem gromovNorm_circleLoop :
    gromovNorm (RealSingularHomology.mk (⟨(TopCat.of Circle).realChainOf (circleLoopSimplex 1),
      circleLoopSimplex_mem_realSingularCycles 1⟩ : (TopCat.of Circle).realSingularCycles 1)) =
      0 := by
  refine le_antisymm ?_ (gromovNorm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have h := gromovNorm_mk_le (⟨(1 / ((k + 1 : ℕ) : ℝ)) • (TopCat.of Circle).realChainOf
    (circleLoopSimplex (k + 1 : ℕ)), realSingularBoundary_circleLoop_div (k + 1)⟩ :
      (TopCat.of Circle).realSingularCycles 1)
  rw [mk_circleLoop_div (k + 1) (by omega)] at h
  have h2 := l1Norm_circleLoop_div (k + 1)
  rw [zero_add]
  refine h.trans ?_
  show l1Norm ((1 / ((k + 1 : ℕ) : ℝ)) • (TopCat.of Circle).realChainOf
    (circleLoopSimplex (k + 1 : ℕ))) ≤ ε
  rw [h2]
  push_cast
  exact hk.le

end Gromov

/-! ### The angle swept by a chain of the circle -/

section Winding

/-- The linear functional on the `1`-chains of the circle whose value at a singular simplex is
the angle that it sweeps. -/
def sweptAngleFunctional : (TopCat.of Circle).RealSingularChain 1 →ₗ[ℝ] ℝ :=
  ((TopCat.of Circle).singularBasis 1).constr ℝ sweptAngle

/-- The functional takes the swept angle on the chain of a singular simplex. -/
theorem sweptAngleFunctional_realChainOf (σ : C(stdSimplex ℝ (Fin 2), TopCat.of Circle)) :
    sweptAngleFunctional ((TopCat.of Circle).realChainOf σ) = sweptAngle σ := by
  rw [sweptAngleFunctional, ← singularBasis_apply, Module.Basis.constr_basis]

/-- The total angle swept by the boundary of a `2`-chain is zero. -/
theorem sweptAngleFunctional_realSingularBoundary (b : (TopCat.of Circle).RealSingularChain 2) :
    sweptAngleFunctional ((TopCat.of Circle).realSingularBoundary 1 b) = 0 := by
  have h : sweptAngleFunctional ∘ₗ (TopCat.of Circle).realSingularBoundary 1 = 0 := by
    refine ((TopCat.of Circle).singularBasis 2).ext fun τ => ?_
    rw [singularBasis_apply, LinearMap.comp_apply, realSingularBoundary_realChainOf,
      Fin.sum_univ_three, LinearMap.zero_apply]
    simp only [map_add, map_smul, sweptAngleFunctional_realChainOf]
    simpa [sub_eq_add_neg] using sweptAngle_faces τ
  exact LinearMap.congr_fun h b

/-- Non-example. The class in `H₁(S¹; ℝ)` of the loop going once around the circle is not zero:
the loop sweeps the angle `2π`, and boundaries sweep the angle `0`.  With
`gromovNorm_circleLoop` this is a non-zero class of Gromov norm `0`. -/
theorem mk_circleLoop_ne_zero :
    RealSingularHomology.mk (⟨(TopCat.of Circle).realChainOf (circleLoopSimplex 1),
      circleLoopSimplex_mem_realSingularCycles 1⟩ : (TopCat.of Circle).realSingularCycles 1) ≠
      0 := by
  rw [Ne, RealSingularHomology.mk_eq_zero_iff]
  rintro ⟨b, hb⟩
  have h := sweptAngleFunctional_realSingularBoundary b
  rw [hb] at h
  have h' : sweptAngleFunctional ((TopCat.of Circle).realChainOf (circleLoopSimplex 1)) = 0 := h
  rw [sweptAngleFunctional_realChainOf, sweptAngle_circleLoopSimplex] at h'
  norm_num at h'

/-- Value. The functional of the swept angle takes the value `2πk` at the class of the loop winding
`k` times around the circle: classes are formed without a sign or a factor in degree `1`. -/
theorem liftQ_sweptAngle_mk_circleLoop (k : ℤ) :
    (LinearMap.range ((TopCat.of Circle).realSingularBoundary 1)).liftQ sweptAngleFunctional
      (by rintro _ ⟨b, rfl⟩; exact sweptAngleFunctional_realSingularBoundary b)
      (RealSingularHomology.mk (⟨(TopCat.of Circle).realChainOf (circleLoopSimplex k),
        circleLoopSimplex_mem_realSingularCycles k⟩ : (TopCat.of Circle).realSingularCycles 1) :
          (TopCat.of Circle).RealSingularHomology 1) = 2 * Real.pi * k := by
  rw [RealSingularHomology.liftQ_mk, sweptAngleFunctional_realChainOf,
    sweptAngle_circleLoopSimplex]

end Winding

/-! ### The homology of a point, of the empty space and of the circle -/

section Values

/-- Every chain of a one-point space is a multiple of the constant simplex, the only singular
simplex of its degree. -/
theorem exists_eq_smul_constantSimplex_punit (n : ℕ)
    (c : (TopCat.of PUnit.{u + 1}).RealSingularChain n) :
    ∃ a : ℝ, c = a • (TopCat.of PUnit.{u + 1}).realChainOf
      (constantSimplex (X := TopCat.of PUnit.{u + 1}) PUnit.unit n) := by
  have hσ : ∀ σ : (toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋n⦌,
      σ = ((TopCat.of PUnit.{u + 1}).toSSetObjEquiv (op ⦋n⦌)).symm
        (constantSimplex (X := TopCat.of PUnit.{u + 1}) PUnit.unit n) := fun σ =>
    (Equiv.eq_symm_apply _).2 (ContinuousMap.ext fun _ => rfl)
  refine ⟨c (((TopCat.of PUnit.{u + 1}).toSSetObjEquiv (op ⦋n⦌)).symm
    (constantSimplex (X := TopCat.of PUnit.{u + 1}) PUnit.unit n)), Finsupp.ext fun σ => ?_⟩
  rw [hσ σ]
  simp [realChainOf]

/-- Value. `H₀` of a point is a line: every class is `a [pt]` for exactly one real number
`a`. -/
theorem existsUnique_realSingularHomology_zero_punit
    (α : (TopCat.of PUnit.{u + 1}).RealSingularHomology 0) :
    ∃! a : ℝ, α = RealSingularHomology.mk
      (⟨a • (TopCat.of PUnit.{u + 1}).realChainOf
        (constantSimplex (X := TopCat.of PUnit.{u + 1}) PUnit.unit 0), Submodule.mem_top⟩ :
          (TopCat.of PUnit.{u + 1}).realSingularCycles 0) := by
  obtain ⟨z, rfl⟩ := RealSingularHomology.mk_surjective 0 α
  obtain ⟨a, ha⟩ := exists_eq_smul_constantSimplex_punit 0 z.1
  refine ⟨a, congrArg _ (Subtype.ext ha), fun b hb => ?_⟩
  exact (mk_smul_point_injective (X := TopCat.of PUnit.{u + 1}) PUnit.unit
    ((congrArg _ (Subtype.ext ha)).symm.trans hb)).symm

/-- Value. `H₀` of a point has dimension `1`. For the reduced homology, whose `0`-cycles are
the `0`-chains with coefficients adding up to zero, the dimension would be `0`. -/
theorem finrank_realSingularHomology_zero_punit :
    Module.finrank ℝ ((TopCat.of PUnit.{u + 1}).RealSingularHomology 0) = 1 := by
  let φ : ℝ →ₗ[ℝ] (TopCat.of PUnit.{u + 1}).RealSingularHomology 0 :=
    RealSingularHomology.mk ∘ₗ LinearMap.toSpanSingleton ℝ _
      (⟨(TopCat.of PUnit.{u + 1}).realChainOf
        (constantSimplex (X := TopCat.of PUnit.{u + 1}) PUnit.unit 0), Submodule.mem_top⟩ :
          (TopCat.of PUnit.{u + 1}).realSingularCycles 0)
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => ?_, fun α => ?_⟩
    · exact mk_smul_point_injective (X := TopCat.of PUnit.{u + 1}) PUnit.unit h
    · obtain ⟨a, ha, -⟩ := existsUnique_realSingularHomology_zero_punit α
      exact ⟨a, ha.symm⟩
  rw [← (LinearEquiv.ofBijective φ hφ).finrank_eq, Module.finrank_self]

/-- Value. As a set, `H₀` of a point is in bijection with the real numbers: the number `a` goes
to the class `a [pt]`. -/
theorem nonempty_realSingularHomology_zero_punit_equiv :
    Nonempty ((TopCat.of PUnit.{u + 1}).RealSingularHomology 0 ≃ ℝ) :=
  ⟨(Equiv.ofBijective (fun a : ℝ => RealSingularHomology.mk
      (⟨a • (TopCat.of PUnit.{u + 1}).realChainOf
        (constantSimplex (X := TopCat.of PUnit.{u + 1}) PUnit.unit 0), Submodule.mem_top⟩ :
          (TopCat.of PUnit.{u + 1}).realSingularCycles 0))
    ⟨mk_smul_point_injective (X := TopCat.of PUnit.{u + 1}) PUnit.unit, fun α => by
      obtain ⟨a, ha, -⟩ := existsUnique_realSingularHomology_zero_punit α
      exact ⟨a, ha.symm⟩⟩).symm⟩

/-- Value. `H₁` of a point is zero: every `1`-chain is a multiple of the constant `1`-simplex,
the boundary of the constant `2`-simplex. -/
theorem realSingularHomology_one_punit_eq_zero
    (α : (TopCat.of PUnit.{u + 1}).RealSingularHomology 1) : α = 0 := by
  obtain ⟨z, rfl⟩ := RealSingularHomology.mk_surjective 1 α
  rw [RealSingularHomology.mk_eq_zero_iff]
  obtain ⟨a, ha⟩ := exists_eq_smul_constantSimplex_punit 1 z.1
  refine ⟨a • (TopCat.of PUnit.{u + 1}).realChainOf
    (constantSimplex (X := TopCat.of PUnit.{u + 1}) PUnit.unit 2), ?_⟩
  rw [map_smul, realSingularBoundary_constantSimplex_two, ha]

/-- Value. `H₂` of a point is zero: the constant `2`-simplex is not a cycle, so the only
`2`-cycle is zero. -/
theorem realSingularHomology_two_punit_eq_zero
    (α : (TopCat.of PUnit.{u + 1}).RealSingularHomology 2) : α = 0 := by
  obtain ⟨z, rfl⟩ := RealSingularHomology.mk_surjective 2 α
  obtain ⟨a, ha⟩ := exists_eq_smul_constantSimplex_punit 2 z.1
  have hz : (TopCat.of PUnit.{u + 1}).realSingularBoundary 1 z.1 = 0 := z.2
  rw [ha, map_smul, realSingularBoundary_constantSimplex_two] at hz
  have ha0 : a = 0 := by
    rcases smul_eq_zero.1 hz with h | h
    · exact h
    · exact absurd (Finsupp.single_eq_zero.1 h) one_ne_zero
  have hz0 : z = 0 := Subtype.ext (by rw [ha, ha0, zero_smul]; rfl)
  rw [hz0, map_zero]

/-- Value. As a set, `H₁` of a point has one element only: the constant `1`-simplex is a cycle,
and it is a boundary. -/
theorem subsingleton_realSingularHomology_one_punit :
    Subsingleton ((TopCat.of PUnit.{u + 1}).RealSingularHomology 1) :=
  ⟨fun α β => (realSingularHomology_one_punit_eq_zero α).trans
    (realSingularHomology_one_punit_eq_zero β).symm⟩

/-- Value. As a set, `H₂` of a point has one element only: the constant `2`-simplex is not a
boundary, and it is not a cycle either. -/
theorem subsingleton_realSingularHomology_two_punit :
    Subsingleton ((TopCat.of PUnit.{u + 1}).RealSingularHomology 2) :=
  ⟨fun α β => (realSingularHomology_two_punit_eq_zero α).trans
    (realSingularHomology_two_punit_eq_zero β).symm⟩

/-- Value. The homology of the empty space is zero in every degree. -/
theorem realSingularHomology_pempty_eq_zero (n : ℕ)
    (α : (TopCat.of PEmpty.{u + 1}).RealSingularHomology n) : α = 0 := by
  obtain ⟨z, rfl⟩ := RealSingularHomology.mk_surjective n α
  have hz0 : z = 0 := Subtype.ext (realSingularChain_pempty n z.1)
  rw [hz0, map_zero]

/-- Non-example. The Gromov norm is not a norm on `H₁(S¹; ℝ)`: the class of the loop going once
around the circle is not zero and has Gromov norm `0`. -/
theorem exists_ne_zero_gromovNorm_eq_zero :
    ∃ α : (TopCat.of Circle).RealSingularHomology 1, α ≠ 0 ∧ gromovNorm α = 0 :=
  ⟨_, mk_circleLoop_ne_zero, gromovNorm_circleLoop⟩

/-- Value. As a set, `H₁` of the circle has more than one element: the class of the loop going
once around the circle is not the zero class. -/
theorem not_subsingleton_realSingularHomology_one_circle :
    ¬ Subsingleton ((TopCat.of Circle).RealSingularHomology 1) := fun h =>
  mk_circleLoop_ne_zero (h.elim _ _)

end Values

/-! ### Comparison with Mathlib's singular chain complex and singular homology -/

section Comparison

variable (X : TopCat.{u})

/-- Mathlib's singular chain complex of `X` with coefficients in the real line. -/
abbrev singularChainComplexReal : ChainComplex (ModuleCat.{u} ℝ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj (ModuleCat.of ℝ (ULift.{u} ℝ))).obj X

/-- The real singular `n`-chains are the `n`-chains of Mathlib's singular chain complex with
coefficients in the real line: a chain of Mathlib's complex, an element of a coproduct of copies
of `ℝ` indexed by the singular simplices, is read as the function of its coefficients. -/
def realSingularChainEquiv (n : ℕ) :
    X.singularChainComplexReal.X n ≃ₗ[ℝ] X.RealSingularChain n :=
  singularChainLinearEquivFinsupp ℝ X n

/-- The generator of Mathlib's chains indexed by a singular simplex `σ : Δⁿ → X` is read as the
chain of `σ`. -/
theorem realSingularChainEquiv_singularSimplexChain {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    X.realSingularChainEquiv n (singularSimplexChain ℝ ((X.toSSetObjEquiv (op ⦋n⦌)).symm σ)) =
      X.realChainOf σ :=
  singularChainLinearEquivFinsupp_singularSimplexChain ℝ _

/-- The singular boundary map of real chains is the differential of Mathlib's singular chain
complex. -/
theorem realSingularBoundary_realSingularChainEquiv (n : ℕ)
    (c : X.singularChainComplexReal.X (n + 1)) :
    X.realSingularBoundary n (X.realSingularChainEquiv (n + 1) c) =
      X.realSingularChainEquiv n ((X.singularChainComplexReal.d (n + 1) n).hom c) := by
  have key : (X.realSingularBoundary n).comp (X.realSingularChainEquiv (n + 1)).toLinearMap =
      (X.realSingularChainEquiv n).toLinearMap.comp (X.singularChainComplexReal.d (n + 1) n).hom :=
    singularChain_linearMap_ext ℝ fun σ => by
      have h1 : X.realSingularBoundary n (Finsupp.single σ 1) =
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
            Finsupp.single ((toSSet.obj X).δ i σ) (1 : ℝ) := by
        simp only [realSingularBoundary, Finsupp.linearCombination_single, one_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> simp [hi.neg_one_pow]
      have h2 := congrArg (X.realSingularChainEquiv n) (d_singularSimplexChain ℝ (X := X) σ)
      rw [map_sum] at h2
      have h3 : ∀ i : Fin (n + 2), X.realSingularChainEquiv n ((-1 : ℤ) ^ (i : ℕ) •
          singularSimplexChain ℝ ((toSSet.obj X).δ i σ)) =
          (-1 : ℤ) ^ (i : ℕ) • Finsupp.single ((toSSet.obj X).δ i σ) (1 : ℝ) := fun i =>
        (map_zsmul _ _ _).trans
          (congrArg _ (singularChainLinearEquivFinsupp_singularSimplexChain ℝ _))
      have h4 : X.realSingularChainEquiv (n + 1) (singularSimplexChain ℝ σ) =
          Finsupp.single σ 1 := singularChainLinearEquivFinsupp_singularSimplexChain ℝ σ
      exact (congrArg (X.realSingularBoundary n) h4).trans
        (h1.trans ((Finset.sum_congr rfl fun i _ => (h3 i).symm).trans h2.symm))
  exact LinearMap.congr_fun key c

variable {X} in
/-- The map induced on real singular chains by a continuous map is the chain map of Mathlib's
singular chain complex. -/
theorem pushRealChain_realSingularChainEquiv {Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (c : X.singularChainComplexReal.X n) :
    pushRealChain f n (X.realSingularChainEquiv n c) =
      Y.realSingularChainEquiv n
        (((((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
          (ModuleCat.of ℝ (ULift.{u} ℝ))).map f).f n).hom c) := by
  have key : (pushRealChain f n).comp (X.realSingularChainEquiv n).toLinearMap =
      (Y.realSingularChainEquiv n).toLinearMap.comp
        ((((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
          (ModuleCat.of ℝ (ULift.{u} ℝ))).map f).f n).hom :=
    singularChain_linearMap_ext ℝ fun σ => by
      have h1 : pushRealChain f n (Finsupp.single σ 1) =
          Finsupp.single ((toSSet.map f).app (op ⦋n⦌) σ) 1 := by
        simp only [pushRealChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have h2 := congrArg (Y.realSingularChainEquiv n)
        (map_singularSimplexChain ℝ (X := X) (Y := Y) f.hom σ)
      have h3 : Y.realSingularChainEquiv n
          (singularSimplexChain ℝ ((toSSet.map f).app (op ⦋n⦌) σ)) =
          Finsupp.single ((toSSet.map f).app (op ⦋n⦌) σ) 1 :=
        singularChainLinearEquivFinsupp_singularSimplexChain ℝ _
      have h4 : X.realSingularChainEquiv n (singularSimplexChain ℝ σ) =
          Finsupp.single σ 1 := singularChainLinearEquivFinsupp_singularSimplexChain ℝ σ
      exact (congrArg (pushRealChain f n) h4).trans (h1.trans (h3.symm.trans h2.symm))
  exact LinearMap.congr_fun key c

/-- The boundaries of real singular chains are the boundaries of Mathlib's complex. -/
theorem map_range_d_realSingularChainEquiv (n : ℕ) :
    (LinearMap.range (X.singularChainComplexReal.d (n + 1) n).hom).map
        (X.realSingularChainEquiv n : X.singularChainComplexReal.X n →ₗ[ℝ] _) =
      LinearMap.range (X.realSingularBoundary n) := by
  ext c
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨X.realSingularChainEquiv (n + 1) b, X.realSingularBoundary_realSingularChainEquiv n b⟩
  · rintro ⟨b, rfl⟩
    refine ⟨_, ⟨(X.realSingularChainEquiv (n + 1)).symm b, rfl⟩, ?_⟩
    rw [← X.realSingularBoundary_realSingularChainEquiv n, LinearEquiv.apply_symm_apply]

/-- The real singular cycles of positive degree are the cycles of Mathlib's complex. -/
theorem map_ker_d_realSingularChainEquiv_succ (n : ℕ) :
    (LinearMap.ker (X.singularChainComplexReal.d (n + 1) n).hom).map
        (X.realSingularChainEquiv (n + 1) : X.singularChainComplexReal.X (n + 1) →ₗ[ℝ] _) =
      X.realSingularCycles (n + 1) := by
  ext c
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe, realSingularCycles]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [X.realSingularBoundary_realSingularChainEquiv n, hz, map_zero]
  · intro hc
    refine ⟨(X.realSingularChainEquiv (n + 1)).symm c, ?_, LinearEquiv.apply_symm_apply _ _⟩
    apply (X.realSingularChainEquiv n).injective
    rw [← X.realSingularBoundary_realSingularChainEquiv n, LinearEquiv.apply_symm_apply, hc,
      map_zero]

/-- Every chain of degree `0` is a cycle, in Mathlib's complex as for real singular chains. -/
theorem map_ker_d_realSingularChainEquiv_zero :
    (LinearMap.ker (X.singularChainComplexReal.d 0 0).hom).map
        (X.realSingularChainEquiv 0 : X.singularChainComplexReal.X 0 →ₗ[ℝ] _) =
      X.realSingularCycles 0 := by
  have h : X.singularChainComplexReal.d 0 0 = 0 := X.singularChainComplexReal.shape 0 0 (by simp)
  rw [h]
  change (LinearMap.ker (0 : X.singularChainComplexReal.X 0 →ₗ[ℝ] _)).map _ = ⊤
  rw [LinearMap.ker_zero, Submodule.map_top, LinearMap.range_eq_top]
  exact (X.realSingularChainEquiv 0).surjective

/-- The real singular homology `H_n(X; ℝ)`, the cycles modulo the boundaries, is Mathlib's
singular homology of `X` with coefficients in the real line, the homology in degree `n` of
Mathlib's singular chain complex. -/
def realSingularHomologyEquiv (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj (ModuleCat.of ℝ (ULift.{u} ℝ))).obj X ≃ₗ[ℝ]
      X.RealSingularHomology n :=
  match n with
  | 0 =>
    (X.singularChainComplexReal.homologyIsoSc' 1 0 0 (by simp) (by simp) ≪≫
      (X.singularChainComplexReal.sc' 1 0 0).moduleCatHomologyIso).toLinearEquiv.trans
      (LinearMap.kerQuotRangeEquivMapMkQ (X.singularChainComplexReal.d 1 0).hom
        (X.singularChainComplexReal.d 0 0).hom
        (X.singularChainComplexReal.sc' 1 0 0).moduleCat_zero_apply (X.realSingularChainEquiv 0)
        _ _ X.map_ker_d_realSingularChainEquiv_zero (X.map_range_d_realSingularChainEquiv 0))
  | n + 1 =>
    (X.singularChainComplexReal.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp) ≪≫
      (X.singularChainComplexReal.sc' (n + 2) (n + 1) n).moduleCatHomologyIso).toLinearEquiv.trans
      (LinearMap.kerQuotRangeEquivMapMkQ (X.singularChainComplexReal.d (n + 2) (n + 1)).hom
        (X.singularChainComplexReal.d (n + 1) n).hom
        (X.singularChainComplexReal.sc' (n + 2) (n + 1) n).moduleCat_zero_apply
        (X.realSingularChainEquiv (n + 1)) _ _ (X.map_ker_d_realSingularChainEquiv_succ n)
        (X.map_range_d_realSingularChainEquiv (n + 1)))

/-- Under the identification of Mathlib's singular homology with `H_n(X; ℝ)`, the homology class
of a cycle `z` of Mathlib's complex goes to the class modulo boundaries of `z` read as a real
singular chain. -/
theorem coe_realSingularHomologyEquiv_homologyπ (n : ℕ)
    (z : X.singularChainComplexReal.cycles n) :
    (X.realSingularHomologyEquiv n ((X.singularChainComplexReal.homologyπ n).hom z) :
        X.RealSingularChain n ⧸ LinearMap.range (X.realSingularBoundary n)) =
      (LinearMap.range (X.realSingularBoundary n)).mkQ
        (X.realSingularChainEquiv n ((X.singularChainComplexReal.iCycles n).hom z)) := by
  cases n with
  | zero =>
    obtain ⟨w, hw, hπ⟩ := X.singularChainComplexReal.exists_ker_eq_iCycles_and_homologyπ
      1 0 0 (by simp) (by simp) z
    rw [← hw]
    exact (congrArg (fun q => (LinearMap.kerQuotRangeEquivMapMkQ
      (X.singularChainComplexReal.d 1 0).hom (X.singularChainComplexReal.d 0 0).hom
      (X.singularChainComplexReal.sc' 1 0 0).moduleCat_zero_apply (X.realSingularChainEquiv 0)
      _ _ X.map_ker_d_realSingularChainEquiv_zero (X.map_range_d_realSingularChainEquiv 0)
      q).1) hπ).trans (LinearMap.kerQuotRangeEquivMapMkQ_mk _ _ _ _ _ _ _ _ w)
  | succ n =>
    obtain ⟨w, hw, hπ⟩ := X.singularChainComplexReal.exists_ker_eq_iCycles_and_homologyπ
      (n + 2) (n + 1) n (by simp) (by simp) z
    rw [← hw]
    exact (congrArg (fun q => (LinearMap.kerQuotRangeEquivMapMkQ
      (X.singularChainComplexReal.d (n + 2) (n + 1)).hom
      (X.singularChainComplexReal.d (n + 1) n).hom
      (X.singularChainComplexReal.sc' (n + 2) (n + 1) n).moduleCat_zero_apply
      (X.realSingularChainEquiv (n + 1)) _ _ (X.map_ker_d_realSingularChainEquiv_succ n)
      (X.map_range_d_realSingularChainEquiv (n + 1)) q).1) hπ).trans
      (LinearMap.kerQuotRangeEquivMapMkQ_mk _ _ _ _ _ _ _ _ w)

/-- Value, through Mathlib. The real singular homology of a totally disconnected space vanishes
in positive degrees. -/
theorem subsingleton_realSingularHomology_of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace X] {n : ℕ} (hn : n ≠ 0) : Subsingleton (X.RealSingularHomology n) :=
  haveI := subsingleton_singularHomology_of_totallyDisconnectedSpace
    (ModuleCat.of ℝ (ULift.{u} ℝ)) hn X
  (X.realSingularHomologyEquiv n).symm.toEquiv.subsingleton

/-- Value, through Mathlib. The real singular homology of a contractible space vanishes in
positive degrees, by the homotopy invariance of singular homology. -/
theorem subsingleton_realSingularHomology_of_contractibleSpace [ContractibleSpace X] {n : ℕ}
    (hn : n ≠ 0) : Subsingleton (X.RealSingularHomology n) :=
  haveI := subsingleton_singularHomology_of_contractibleSpace
    (ModuleCat.of ℝ (ULift.{u} ℝ)) hn X
  (X.realSingularHomologyEquiv n).symm.toEquiv.subsingleton

/-- Value, through Mathlib. The real singular homology of the real line vanishes in positive
degrees. -/
theorem subsingleton_realSingularHomology_real {n : ℕ} (hn : n ≠ 0) :
    Subsingleton ((TopCat.of ℝ).RealSingularHomology n) :=
  subsingleton_realSingularHomology_of_contractibleSpace (TopCat.of ℝ) hn

/-- Value, through Mathlib. The real singular homology in degree `0` of a path-connected space is
a line. -/
theorem finrank_realSingularHomology_zero_of_pathConnectedSpace [PathConnectedSpace X] :
    Module.finrank ℝ (X.RealSingularHomology 0) = 1 := by
  rw [← (X.realSingularHomologyEquiv 0).finrank_eq,
    (singularHomologyZeroLinearEquivOfPathConnected (ModuleCat.of ℝ (ULift.{u} ℝ)) X).finrank_eq,
    (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).finrank_eq, Module.finrank_self]

end Comparison

/-! ### Self-maps of degree `d`: the mechanism of the example of the spheres -/

section Degree

variable {X : TopCat.{u}}

/-- The mechanism of the example of the spheres `Sⁿ`, `n ≥ 1` (norm `0`, through self-maps of
degree `2`), in any space and any degree: a class `α` that some self-map `f` multiplies by a real
number `d` with `1 < |d|` has Gromov norm `0`, because `|d| ‖α‖ = ‖f_* α‖ ≤ ‖α‖`. -/
theorem gromovNorm_eq_zero_of_map_eq_smul (f : X ⟶ X) {n : ℕ} (α : X.RealSingularHomology n)
    (d : ℝ) (hd : 1 < |d|) (h : RealSingularHomology.map f n α = d • α) : gromovNorm α = 0 := by
  have h1 := gromovNorm_map_le f α
  rw [h, gromovNorm_smul] at h1
  have h0 := gromovNorm_nonneg α
  nlinarith

/-- The squaring map `z ↦ z²` of the circle. -/
def circleSquare : TopCat.of Circle ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun z => z ^ 2, continuous_pow 2⟩

/-- The squaring map carries the loop winding `k` times around the circle to the loop winding
`2 k` times. -/
theorem circleSquare_comp_circleLoopSimplex (k : ℤ) :
    circleSquare.hom.comp (circleLoopSimplex k) = circleLoopSimplex (2 * k) := by
  refine ContinuousMap.ext fun t => ?_
  show Circle.exp (2 * Real.pi * k * t.1 1) ^ 2 =
    Circle.exp (2 * Real.pi * ((2 * k : ℤ) : ℝ) * t.1 1)
  rw [pow_two, ← Circle.exp_add]
  push_cast
  congr 1
  ring

/-- Example. The squaring map of the circle has degree `2`: it multiplies by `2` the class of
the loop going once around the circle. -/
theorem map_circleSquare_mk_circleLoop :
    RealSingularHomology.map circleSquare 1
        (RealSingularHomology.mk (⟨(TopCat.of Circle).realChainOf (circleLoopSimplex 1),
          circleLoopSimplex_mem_realSingularCycles 1⟩ : (TopCat.of Circle).realSingularCycles 1)) =
      (2 : ℝ) • RealSingularHomology.mk (⟨(TopCat.of Circle).realChainOf (circleLoopSimplex 1),
        circleLoopSimplex_mem_realSingularCycles 1⟩ : (TopCat.of Circle).realSingularCycles 1) := by
  rw [RealSingularHomology.map_mk, ← map_smul, RealSingularHomology.mk_eq_mk_iff]
  show pushRealChain circleSquare 1 ((TopCat.of Circle).realChainOf (circleLoopSimplex 1)) -
      (2 : ℝ) • (TopCat.of Circle).realChainOf (circleLoopSimplex 1) ∈ _
  rw [pushRealChain_realChainOf, circleSquare_comp_circleLoopSimplex]
  have h := Submodule.neg_mem _ (circleLoopSimplex_add_sub_mem_range 1 1)
  have e : (TopCat.of Circle).realChainOf (circleLoopSimplex (2 * 1)) -
      (2 : ℝ) • (TopCat.of Circle).realChainOf (circleLoopSimplex 1) =
      -((TopCat.of Circle).realChainOf (circleLoopSimplex 1) +
        (TopCat.of Circle).realChainOf (circleLoopSimplex 1) -
        (TopCat.of Circle).realChainOf (circleLoopSimplex (1 + 1))) := by
    rw [two_smul]
    norm_num
  rw [e]
  exact h

/-- Example, by the route of the spheres. The class of the loop going once around the circle
`S¹` has Gromov norm `0` because the squaring map, of degree `2`, doubles it. -/
theorem gromovNorm_circleLoop_of_circleSquare :
    gromovNorm (RealSingularHomology.mk (⟨(TopCat.of Circle).realChainOf (circleLoopSimplex 1),
      circleLoopSimplex_mem_realSingularCycles 1⟩ : (TopCat.of Circle).realSingularCycles 1)) =
      0 :=
  gromovNorm_eq_zero_of_map_eq_smul circleSquare _ 2 (by norm_num)
    map_circleSquare_mk_circleLoop

/-- Non-example for the mechanism. No self-map of a space multiplies the class of a point by a
number `d ≠ 1`: the class of a point is never doubled, in keeping with its Gromov norm `1`
(`gromovNorm_smul_point`). -/
theorem map_mk_point_ne_smul (f : X ⟶ X) (x : X) (d : ℝ) (hd : d ≠ 1) :
    RealSingularHomology.map f 0 (RealSingularHomology.mk
        (⟨X.realChainOf (constantSimplex x 0), Submodule.mem_top⟩ : X.realSingularCycles 0)) ≠
      d • RealSingularHomology.mk
        (⟨X.realChainOf (constantSimplex x 0), Submodule.mem_top⟩ : X.realSingularCycles 0) := by
  intro h
  rw [RealSingularHomology.map_mk, ← map_smul] at h
  have h' := realAugmentation_eq_of_mk_eq h
  have e : (pushRealChain f 0) (X.realChainOf (constantSimplex x 0)) =
      X.realChainOf (constantSimplex (f.hom x) 0) := by
    rw [pushRealChain_realChainOf]
    rfl
  change X.realAugmentation (pushRealChain f 0 (X.realChainOf (constantSimplex x 0))) =
    X.realAugmentation (d • X.realChainOf (constantSimplex x 0)) at h'
  rw [e, map_smul, realAugmentation_realChainOf, realAugmentation_realChainOf, smul_eq_mul,
    mul_one] at h'
  exact hd h'.symm

end Degree

/-! ### The spheres -/

section Spheres

variable {X Y : TopCat.{u}}

/-- The identification with Mathlib's singular homology is natural in the space. -/
theorem realSingularHomologyEquiv_map (f : X ⟶ Y) (n : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj X) :
    Y.realSingularHomologyEquiv n ((((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).map f).hom a) =
      RealSingularHomology.map f n (X.realSingularHomologyEquiv n a) := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (X.singularChainComplexReal.homologyπ n)) a
  refine Subtype.ext ?_
  have h1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).map f) n) z
  have h2 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).map f) n) z
  rw [show (((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).map f).hom ((X.singularChainComplexReal.homologyπ n).hom z) =
      (Y.singularChainComplexReal.homologyπ n).hom ((HomologicalComplex.cyclesMap
        (((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
          (ModuleCat.of ℝ (ULift.{u} ℝ))).map f) n).hom z) from h1,
    coe_realSingularHomologyEquiv_homologyπ]
  rw [show (Y.singularChainComplexReal.iCycles n).hom ((HomologicalComplex.cyclesMap
      (((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).map f) n).hom z) =
      ((((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).map f).f n).hom
          ((X.singularChainComplexReal.iCycles n).hom z) from h2,
    ← pushRealChain_realSingularChainEquiv]
  simp [RealSingularHomology.map, coe_realSingularHomologyEquiv_homologyπ]

variable (d : ℕ)

/-- The squaring map of the sphere `S^(d+1)` doubles every class of top degree. -/
theorem map_squareMap_eq_two_smul
    (α : (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).RealSingularHomology
      (d + 1)) :
    RealSingularHomology.map (TopCat.ofHom (SphereSquare.squareMap d)) (d + 1) α = (2 : ℝ) • α := by
  obtain ⟨a, rfl⟩ := (realSingularHomologyEquiv _ (d + 1)).surjective α
  have h := congrArg (fun φ => φ.hom a)
    (SphereSquare.singularHomology_map_squareMap (A := ModuleCat.of ℝ (ULift.{0} ℝ))
      ULift.moduleEquiv d)
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe,
    id_eq] at h
  rw [← realSingularHomologyEquiv_map]
  refine (congrArg (realSingularHomologyEquiv _ (d + 1)) h).trans ?_
  rw [two_zsmul, map_add, two_smul]

/-- Example. The homology of the sphere `S^(d+1)` in degree `d + 1` is a line: it has a fundamental
class. -/
theorem finrank_realSingularHomology_sphere :
    Module.finrank ℝ
      ((TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).RealSingularHomology
        (d + 1)) = 1 := by
  obtain ⟨e⟩ := nonempty_singularHomology_sphere_linearEquiv
    (ModuleCat.of ℝ (ULift.{0} ℝ)) (Nat.succ_ne_zero d)
  rw [← (realSingularHomologyEquiv _ (d + 1)).finrank_eq, e.finrank_eq,
    (ULift.moduleEquiv : ULift.{0} ℝ ≃ₗ[ℝ] ℝ).finrank_eq, Module.finrank_self]

/-- Example (the spheres `Sⁿ`, `n ≥ 1`). Every class of top degree of a sphere, the fundamental
class among them, has Gromov norm `0`, by a self-map of degree `2`. -/
theorem gromovNorm_sphere
    (α : (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).RealSingularHomology
      (d + 1)) :
    gromovNorm α = 0 :=
  gromovNorm_eq_zero_of_map_eq_smul _ α 2 (by norm_num) (map_squareMap_eq_two_smul d α)

/-- Every top-degree cycle of a sphere is homologous to cycles of arbitrarily small norm, and
there is a cycle that is no boundary. -/
theorem exists_mk_ne_zero_gromovNorm_sphere :
    ∃ z : (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).realSingularCycles
        (d + 1),
      RealSingularHomology.mk z ≠ 0 ∧ gromovNorm (RealSingularHomology.mk z) = 0 := by
  by_contra! h
  have hz : ∀ z, RealSingularHomology.mk z =
      (0 : (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).RealSingularHomology
        (d + 1)) := fun z => by
    by_contra hne
    exact h z hne (gromovNorm_sphere d _)
  have : Subsingleton
      ((TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1)).RealSingularHomology
        (d + 1)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨za, rfl⟩ := RealSingularHomology.mk_surjective (d + 1) a
    obtain ⟨zb, rfl⟩ := RealSingularHomology.mk_surjective (d + 1) b
    rw [hz, hz]
  simpa [Module.finrank_zero_of_subsingleton] using finrank_realSingularHomology_sphere d

end Spheres

/-! ### Orienting cycles of a point, of the interval and of the circle -/

section Orienting

variable {X : TopCat.{u}}

/-- A singular simplex never has its image in the empty set, so a chain with simplices in the
empty set is zero. -/
theorem eq_zero_of_mem_chainsIn_empty {n : ℕ} {c : X.RealSingularChain n}
    (h : c ∈ X.chainsIn ∅ n) : c = 0 := by
  rw [chainsIn, Finsupp.mem_supported'] at h
  ext σ
  refine h σ fun hσ => ?_
  exact hσ ⟨stdSimplex.vertex 0, rfl⟩

/-- In a space with one point, the complement of the point is empty. -/
theorem compl_singleton_eq_empty [Subsingleton X] (x : X) : ({x}ᶜ : Set X) = ∅ := by
  ext y
  simp [Subsingleton.elim y x]

/-- Every integral chain of degree `0` has an integral total coefficient. -/
theorem exists_int_realAugmentation {c : X.RealSingularChain 0} (hc : IsIntegralChain c) :
    ∃ k : ℤ, X.realAugmentation c = k := by
  refine ⟨∑ σ ∈ c.support, (hc σ).choose, ?_⟩
  simp only [realAugmentation, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_one,
    Int.cast_sum]
  exact Finset.sum_congr rfl fun σ _ => (hc σ).choose_spec

/-- The chain of a singular simplex is integral. -/
theorem isIntegralChain_realChainOf {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    IsIntegralChain (X.realChainOf σ) := by
  classical
  intro τ
  obtain ⟨τ', rfl⟩ := (X.toSSetObjEquiv (op ⦋n⦌)).symm.surjective τ
  rw [realChainOf_apply]
  exact ⟨if σ = τ' then 1 else 0, by split_ifs <;> simp⟩

/-- Example. The point itself is an orienting cycle of a one-point space in degree `0`: it is
integral, not locally zero and locally primitive. -/
theorem exists_orientingCycle_point [Subsingleton X] (x : X) :
    ∃ F : X.OrientingCycle ∅ 0, F.cycle = X.realChainOf (constantSimplex x 0) := by
  refine ⟨{ cycle := X.realChainOf (constantSimplex x 0), mem_relativeCycles := Submodule.mem_top,
            isIntegral := isIntegralChain_realChainOf _,
            local_ne_zero := fun y _ => ?_, local_primitive := fun y _ => ?_ }, rfl⟩
  · intro h
    rw [compl_singleton_eq_empty] at h
    obtain ⟨_, ⟨b, rfl⟩, e, he, hbe⟩ := Submodule.mem_sup.1 h
    have h1 := congrArg X.realAugmentation hbe
    rw [map_add, realAugmentation_realSingularBoundary, eq_zero_of_mem_chainsIn_empty he,
      map_zero, realAugmentation_realChainOf, add_zero] at h1
    exact zero_ne_one h1
  · intro m hm w e b hw _ _ he heq
    rw [compl_singleton_eq_empty] at he
    obtain ⟨k, hk⟩ := exists_int_realAugmentation hw
    have h1 := congrArg X.realAugmentation heq
    rw [realAugmentation_realChainOf, map_add, map_add, map_zsmul, hk,
      realAugmentation_realSingularBoundary, eq_zero_of_mem_chainsIn_empty he, map_zero,
      add_zero, add_zero, zsmul_eq_mul] at h1
    have h2 : m * k = 1 := by exact_mod_cast h1.symm
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h3 | h3 <;> omega

/-- Non-examples. Twice a point is not locally primitive and the zero chain is locally zero, so
neither is an orienting cycle of a space with a point. -/
theorem orientingCycle_ne_two_smul_point_and_ne_zero (x : X) (F : X.OrientingCycle ∅ 0) :
    F.cycle ≠ (2 : ℤ) • X.realChainOf (constantSimplex x 0) ∧ F.cycle ≠ 0 := by
  refine ⟨fun h => ?_, fun h => F.local_ne_zero x (Set.notMem_empty x) (h ▸ Submodule.zero_mem _)⟩
  refine F.local_primitive x (Set.notMem_empty x) 2 le_rfl
    (X.realChainOf (constantSimplex x 0)) 0 0 (isIntegralChain_realChainOf _)
    (fun _ => ⟨0, by simp⟩) (fun _ => ⟨0, by simp⟩) (Submodule.zero_mem _) ?_
  rw [h, map_zero, add_zero, add_zero]

/-- A one-point space has exactly two orienting cycles, the point and minus the point. -/
theorem orientingCycle_point_eq [Subsingleton X] (x : X) (F : X.OrientingCycle ∅ 0) :
    F.cycle = X.realChainOf (constantSimplex x 0) ∨
      F.cycle = -X.realChainOf (constantSimplex x 0) := by
  classical
  set P := X.realChainOf (constantSimplex x 0)
  obtain ⟨k, hk⟩ := F.isIntegral ((X.toSSetObjEquiv (op ⦋0⦌)).symm (constantSimplex x 0))
  have hc : F.cycle = k • P := by
    ext τ
    obtain ⟨τ', rfl⟩ := (X.toSSetObjEquiv (op ⦋0⦌)).symm.surjective τ
    obtain rfl : τ' = constantSimplex x 0 := ContinuousMap.ext fun t => Subsingleton.elim _ _
    rw [hk, Finsupp.smul_apply, realChainOf_apply, if_pos rfl, zsmul_eq_mul, mul_one]
  have hk0 : k ≠ 0 := fun h => F.local_ne_zero x (Set.notMem_empty x) (by
    rw [hc, h, zero_smul]; exact Submodule.zero_mem _)
  have hP : IsIntegralChain P := isIntegralChain_realChainOf _
  have hz (n : ℕ) : IsIntegralChain (0 : X.RealSingularChain n) := fun _ => ⟨0, by simp⟩
  have hlt : ¬ 2 ≤ |k| := fun h2 => by
    refine F.local_primitive x (Set.notMem_empty x) |k| h2 (k.sign • P) 0 0 (fun σ => ?_)
      (hz _) (hz _) (Submodule.zero_mem _) ?_
    · obtain ⟨j, hj⟩ := hP σ
      exact ⟨k.sign * j, by rw [Finsupp.smul_apply, hj, zsmul_eq_mul]; push_cast; rfl⟩
    · rw [map_zero, add_zero, add_zero, smul_smul, mul_comm, Int.sign_mul_abs, hc]
  rcases lt_or_gt_of_ne hk0 with hn | hn
  · exact Or.inr (by rw [hc, show k = -1 by rw [abs_of_neg hn] at hlt; omega, neg_one_zsmul])
  · exact Or.inl (by rw [hc, show k = 1 by rw [abs_of_pos hn] at hlt; omega, one_zsmul])

/-- The volume of an orienting cycle is at most the norm of the cycle off `A`. -/
theorem simplicialVolume_point_le_one [Subsingleton X] (x : X) (F : X.OrientingCycle ∅ 0)
    (hF : F.cycle = X.realChainOf (constantSimplex x 0)) :
    F.simplicialVolume ≤ 1 := by
  classical
  have hbdd : BddBelow (Set.range fun z : {z : X.relativeCycles ∅ 0 //
      (X.relativeBoundaries ∅ 0).mkQ z = (X.relativeBoundaries ∅ 0).mkQ F.cycle} =>
      X.relativeChainNorm ∅ (Submodule.Quotient.mk (z.1 : X.RealSingularChain 0))) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact l1Norm_nonneg _⟩
  refine (ciInf_le hbdd ⟨⟨F.cycle, Submodule.mem_top⟩, rfl⟩).trans ?_
  show l1Norm ((F.cycle).filter fun σ => ¬Set.range (X.toSSetObjEquiv _ σ) ⊆ ∅) ≤ 1
  rw [Finsupp.filter_eq_self_iff _ _ |>.2 fun σ _ hσ => hσ ⟨stdSimplex.vertex 0, rfl⟩, hF,
    l1Norm_realChainOf]

/-- The value of a linear functional on a chain, from its values on the singular simplices. -/
theorem apply_eq_sum {n : ℕ} (φ : X.RealSingularChain n →ₗ[ℝ] ℝ) (c : X.RealSingularChain n) :
    φ c = c.sum fun σ a => a * φ (X.realChainOf (X.toSSetObjEquiv _ σ)) := by
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => (?_ : φ (Finsupp.single σ (c σ)) = c σ * φ _)
  rw [realChainOf, Equiv.symm_apply_apply, ← smul_eq_mul, ← map_smul, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- A functional that vanishes on the singular simplices in `A` vanishes on the chains of `A`. -/
theorem apply_eq_zero_of_mem_chainsIn {n : ℕ} {A : Set X} {c : X.RealSingularChain n}
    (φ : X.RealSingularChain n →ₗ[ℝ] ℝ) (hc : c ∈ X.chainsIn A n)
    (h : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), Set.range σ ⊆ A → φ (X.realChainOf σ) = 0) :
    φ c = 0 := by
  rw [apply_eq_sum]
  exact Finset.sum_eq_zero fun σ hσ =>
    mul_eq_zero_of_right _ (h _ ((Finsupp.mem_supported _ _).1 hc hσ))

/-- A functional with integral values on the singular simplices has integral values on the
integral chains. -/
theorem exists_int_apply {n : ℕ} {c : X.RealSingularChain n} (hc : IsIntegralChain c)
    (φ : X.RealSingularChain n →ₗ[ℝ] ℝ)
    (h : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), ∃ k : ℤ, φ (X.realChainOf σ) = k) :
    ∃ k : ℤ, φ c = k := by
  choose k hk using h
  choose m hm using hc
  refine ⟨∑ σ ∈ c.support, m σ * k (X.toSSetObjEquiv _ σ), ?_⟩
  simp only [apply_eq_sum φ c, Finsupp.sum, hk, hm, Int.cast_sum, Int.cast_mul]

/-- A criterion. An integral cycle modulo `A` is an orienting cycle if at every point `x` outside
`A` some functional on the chains takes the value `1` on it, is integral on the singular
simplices and vanishes on the boundaries and on the simplices that avoid `x`. -/
theorem exists_orientingCycle_of_functional {n : ℕ} {A : Set X} {c : X.RealSingularChain n}
    (hc : c ∈ X.relativeCycles A n) (hi : IsIntegralChain c)
    (h : ∀ x ∉ A, ∃ φ : X.RealSingularChain n →ₗ[ℝ] ℝ, φ c = 1 ∧
      (∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), ∃ k : ℤ, φ (X.realChainOf σ) = k) ∧
      (∀ b, φ (X.realSingularBoundary n b) = 0) ∧
      ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), Set.range σ ⊆ {x}ᶜ → φ (X.realChainOf σ) = 0) :
    ∃ F : X.OrientingCycle A n, F.cycle = c := by
  refine ⟨{ cycle := c, mem_relativeCycles := hc, isIntegral := hi,
            local_ne_zero := fun x hx hmem => ?_,
            local_primitive := fun x hx m hm w e b hw _ _ he heq => ?_ }, rfl⟩
  · obtain ⟨φ, h1, -, hb, hσ⟩ := h x hx
    obtain ⟨_, ⟨b, rfl⟩, e, he, hbe⟩ := Submodule.mem_sup.1 hmem
    rw [← hbe, map_add, hb, apply_eq_zero_of_mem_chainsIn φ he hσ, add_zero] at h1
    exact zero_ne_one h1
  · obtain ⟨φ, h1, hk, hb, hσ⟩ := h x hx
    obtain ⟨k, hk⟩ := exists_int_apply hw φ hk
    rw [heq, map_add, map_add, map_zsmul, hk, hb, apply_eq_zero_of_mem_chainsIn φ he hσ, add_zero,
      add_zero, zsmul_eq_mul] at h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : m * k = 1) with h3 | h3 <;>
      omega

/-- The chain of a singular simplex with image in `A` is a chain of `A`. -/
theorem realChainOf_mem_chainsIn {n : ℕ} {A : Set X} {σ : C(stdSimplex ℝ (Fin (n + 1)), X)}
    (h : Set.range σ ⊆ A) : X.realChainOf σ ∈ X.chainsIn A n :=
  Finsupp.single_mem_supported ℝ 1 (by rwa [Set.mem_ofPred_eq, Equiv.apply_symm_apply])

/-- The boundary of a singular `1`-simplex `σ` is the point `σ(1)` minus the point `σ(0)`. -/
theorem realSingularBoundary_realChainOf_vertex (σ : C(stdSimplex ℝ (Fin 2), X)) :
    X.realSingularBoundary 0 (X.realChainOf σ) =
      X.realChainOf (constantSimplex (σ (stdSimplex.vertex 1)) 0) -
        X.realChainOf (constantSimplex (σ (stdSimplex.vertex 0)) 0) := by
  have h (i : Fin 2) :
      σ.comp (stdFace i) = constantSimplex (σ (stdSimplex.vertex (i.succAbove 0))) 0 :=
    ContinuousMap.ext fun s => congrArg σ (stdFace_zero_apply i s)
  rw [realSingularBoundary_realChainOf_one, h, h]
  rfl

/-- The boundary of a boundary is zero. -/
theorem realSingularBoundary_realSingularBoundary {n : ℕ} (b : X.RealSingularChain (n + 2)) :
    X.realSingularBoundary n (X.realSingularBoundary (n + 1) b) = 0 :=
  LinearMap.congr_fun (X.realSingularBoundary_comp_realSingularBoundary n) b

/-- The linear functional on the `0`-chains with the values `f x` at the points `x`. -/
def pointFunctional (f : X → ℝ) : X.RealSingularChain 0 →ₗ[ℝ] ℝ :=
  (X.singularBasis 0).constr ℝ fun σ => f (σ default)

/-- The value of the functional on the boundary of a singular `1`-simplex. -/
theorem pointFunctional_realSingularBoundary (f : X → ℝ) (σ : C(stdSimplex ℝ (Fin 2), X)) :
    pointFunctional f (X.realSingularBoundary 0 (X.realChainOf σ)) =
      f (σ (stdSimplex.vertex 1)) - f (σ (stdSimplex.vertex 0)) := by
  rw [realSingularBoundary_realChainOf_vertex, map_sub, pointFunctional, ← singularBasis_apply,
    ← singularBasis_apply, Module.Basis.constr_basis, Module.Basis.constr_basis]
  rfl

/-- Example. The unit interval, run once, is an orienting cycle of the interval modulo its two
end points. -/
theorem exists_orientingCycle_unitInterval :
    ∃ F : (TopCat.of unitInterval).OrientingCycle {0, 1} 1,
      F.cycle = (TopCat.of unitInterval).realChainOf TopManifold.unitIntervalSimplex := by
  classical
  refine exists_orientingCycle_of_functional ?_ (isIntegralChain_realChainOf _) fun x hx =>
    ⟨pointFunctional (fun y => if x < y then 1 else 0) ∘ₗ
      (TopCat.of unitInterval).realSingularBoundary 0, ?_, fun σ => ?_, fun b => ?_, fun σ hσ => ?_⟩
  · rw [relativeCycles, Submodule.mem_comap, realSingularBoundary_realChainOf_vertex,
      TopManifold.unitIntervalSimplex_vertex_one, TopManifold.unitIntervalSimplex_vertex_zero]
    exact Submodule.sub_mem _
      (realChainOf_mem_chainsIn (Set.range_subset_iff.2 fun _ => Or.inr rfl))
      (realChainOf_mem_chainsIn (Set.range_subset_iff.2 fun _ => Or.inl rfl))
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [LinearMap.comp_apply, pointFunctional_realSingularBoundary,
      TopManifold.unitIntervalSimplex_vertex_one, TopManifold.unitIntervalSimplex_vertex_zero,
      if_pos (lt_of_le_of_ne unitInterval.le_one' hx.2), if_neg unitInterval.nonneg'.not_gt,
      sub_zero]
  · rw [LinearMap.comp_apply, pointFunctional_realSingularBoundary]
    exact ⟨(if x < σ (stdSimplex.vertex 1) then 1 else 0) -
      if x < σ (stdSimplex.vertex 0) then 1 else 0, by push_cast; rfl⟩
  · rw [LinearMap.comp_apply, realSingularBoundary_realSingularBoundary, map_zero]
  · have hx (a b : stdSimplex ℝ (Fin 2)) (ha : x < σ a) : x < σ b := lt_of_not_ge fun hb => by
      obtain ⟨t, ht⟩ := (isPreconnected_range σ.continuous).ordConnected.out ⟨b, rfl⟩ ⟨a, rfl⟩
        ⟨hb, ha.le⟩
      exact hσ ⟨t, ht⟩ rfl
    rw [LinearMap.comp_apply, pointFunctional_realSingularBoundary, sub_eq_zero]
    exact if_congr ⟨hx _ _, hx _ _⟩ rfl rfl

/-- Non-example. A contractible space has no orienting cycle of positive degree modulo the empty
set: its cycles are boundaries. The end points of the interval cannot be left out. -/
theorem isEmpty_orientingCycle_of_contractibleSpace [ContractibleSpace X] {n : ℕ} (hn : n ≠ 0) :
    IsEmpty (X.OrientingCycle ∅ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨fun F => ?_⟩
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hF : F.cycle ∈ X.realSingularCycles (n + 1) :=
    (mem_realSingularCycles_succ _).2 (eq_zero_of_mem_chainsIn_empty F.mem_relativeCycles)
  have := subsingleton_realSingularHomology_of_contractibleSpace (X := X) hn
  exact F.local_ne_zero x (Set.notMem_empty x) (Submodule.mem_sup_left
    ((RealSingularHomology.mk_eq_zero_iff ⟨F.cycle, hF⟩).1 (Subsingleton.elim _ _)))

/-- The argument of a point of the circle, cut at the point `x`: the argument of the point turned
so that `x` comes to `-1`. -/
def argFrom (x y : TopCat.of Circle) : ℝ :=
  Complex.arg ((Circle.exp Real.pi * (x : Circle)⁻¹ * (y : Circle) : Circle) : ℂ)

/-- How often a chain of the circle passes the point `x`: the angle that it sweeps minus the
increase of the argument cut at `x`, in full turns. -/
def crossings (x : TopCat.of Circle) : (TopCat.of Circle).RealSingularChain 1 →ₗ[ℝ] ℝ :=
  (2 * Real.pi)⁻¹ • (sweptAngleFunctional -
    pointFunctional (argFrom x) ∘ₗ (TopCat.of Circle).realSingularBoundary 0)

/-- The number of crossings of a singular simplex. -/
theorem crossings_realChainOf (x : TopCat.of Circle)
    (σ : C(stdSimplex ℝ (Fin 2), TopCat.of Circle)) :
    crossings x ((TopCat.of Circle).realChainOf σ) = (2 * Real.pi)⁻¹ * (sweptAngle σ -
      (argFrom x (σ (stdSimplex.vertex 1)) - argFrom x (σ (stdSimplex.vertex 0)))) := by
  rw [crossings, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sweptAngleFunctional_realChainOf, pointFunctional_realSingularBoundary, smul_eq_mul]

/-- A singular simplex crosses a point an integral number of times. -/
theorem exists_int_crossings (x : TopCat.of Circle)
    (σ : C(stdSimplex ℝ (Fin 2), TopCat.of Circle)) :
    ∃ k : ℤ, crossings x ((TopCat.of Circle).realChainOf σ) = k := by
  obtain ⟨F, hF⟩ := exists_circleSimplexLift σ
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (show Circle.exp (F (stdSimplex.vertex 1) -
      F (stdSimplex.vertex 0) - (argFrom x (σ (stdSimplex.vertex 1)) -
        argFrom x (σ (stdSimplex.vertex 0)))) = 1 by
    simp only [Circle.exp_sub, hF, argFrom, Circle.exp_arg]
    exact div_eq_one.2 (mul_div_mul_left_eq_div _ _ _).symm)
  refine ⟨k, ?_⟩
  rw [crossings_realChainOf, sweptAngle_eq σ F hF, hk]
  field_simp

/-- A singular simplex that avoids a point does not cross it. -/
theorem crossings_eq_zero (x : TopCat.of Circle) (σ : C(stdSimplex ℝ (Fin 2), TopCat.of Circle))
    (h : Set.range σ ⊆ {x}ᶜ) : crossings x ((TopCat.of Circle).realChainOf σ) = 0 := by
  have hc : Continuous fun t => argFrom x (σ t) := continuous_iff_continuousAt.2 fun t => by
    refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨fun ht => ?_,
      Circle.coe_ne_zero _⟩)).comp (f := fun t => ((Circle.exp Real.pi * (x : Circle)⁻¹ *
        (σ t : Circle) : Circle) : ℂ)) (by fun_prop)
    have h1 := Circle.exp_arg (Circle.exp Real.pi * (x : Circle)⁻¹ * (σ t : Circle))
    rw [ht, mul_assoc, left_eq_mul, inv_mul_eq_one] at h1
    exact h ⟨t, rfl⟩ h1.symm
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (Circle.exp Real.pi * (x : Circle)⁻¹)⁻¹
  have hlift (t) : Circle.exp (θ + argFrom x (σ t)) = σ t := by
    rw [Circle.exp_add, hθ, argFrom, Circle.exp_arg, inv_mul_cancel_left]
  rw [crossings_realChainOf, sweptAngle_eq σ ⟨fun t => θ + argFrom x (σ t), by fun_prop⟩ hlift,
    ContinuousMap.coe_mk, add_sub_add_left_eq_sub, sub_self, mul_zero]

/-- Boundaries cross no point. -/
theorem crossings_realSingularBoundary (x : TopCat.of Circle)
    (b : (TopCat.of Circle).RealSingularChain 2) :
    crossings x ((TopCat.of Circle).realSingularBoundary 1 b) = 0 := by
  rw [crossings, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    realSingularBoundary_realSingularBoundary, sweptAngleFunctional_realSingularBoundary, map_zero,
    sub_zero, smul_zero]

/-- The loop winding `k` times around the circle crosses every point `k` times. -/
theorem crossings_circleLoopSimplex (x : TopCat.of Circle) (k : ℤ) :
    crossings x ((TopCat.of Circle).realChainOf (circleLoopSimplex k)) = k := by
  rw [crossings, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    realSingularBoundary_circleLoopSimplex, map_zero, sub_zero, sweptAngleFunctional_realChainOf,
    sweptAngle_circleLoopSimplex, smul_eq_mul]
  field_simp

/-- Example. The loop winding once around the circle is an orienting cycle. -/
theorem exists_orientingCycle_circle :
    ∃ F : (TopCat.of Circle).OrientingCycle ∅ 1,
      F.cycle = (TopCat.of Circle).realChainOf (circleLoopSimplex 1) := by
  refine exists_orientingCycle_of_functional ?_ (isIntegralChain_realChainOf _) fun x _ =>
    ⟨crossings x, by rw [crossings_circleLoopSimplex, Int.cast_one], exists_int_crossings x,
      crossings_realSingularBoundary x, crossings_eq_zero x⟩
  rw [relativeCycles, Submodule.mem_comap, realSingularBoundary_circleLoopSimplex]
  exact Submodule.zero_mem _

/-- Non-example. The loop winding twice around the circle is no orienting cycle: up to a boundary
it is twice an integral chain. -/
theorem orientingCycle_ne_circleLoopSimplex_two (F : (TopCat.of Circle).OrientingCycle ∅ 1) :
    F.cycle ≠ (TopCat.of Circle).realChainOf (circleLoopSimplex 2) := by
  intro h
  refine F.local_primitive (1 : Circle) (Set.notMem_empty _) 2 le_rfl
    ((TopCat.of Circle).realChainOf (circleLoopSimplex 1)) 0
    (-(TopCat.of Circle).realChainOf (circleTriangleSimplex 1 1)) (isIntegralChain_realChainOf _)
    (fun σ => ?_) (fun _ => ⟨0, by simp⟩) (Submodule.zero_mem _) ?_
  · obtain ⟨k, hk⟩ := isIntegralChain_realChainOf (circleTriangleSimplex 1 1) σ
    exact ⟨-k, by rw [Finsupp.neg_apply, hk, Int.cast_neg]⟩
  · obtain ⟨h0, h1, h2⟩ := circleTriangleSimplex_comp_stdFace 1 1
    rw [h, map_neg, realSingularBoundary_realChainOf, Fin.sum_univ_three, h0, h1, h2]
    norm_num
    module

/-- Relative to the empty set, the relative cycles, the relative boundaries and the norm are the
cycles, the boundaries and the `ℓ¹`-norm. -/
theorem relative_empty (X : TopCat.{u}) (n : ℕ) :
    X.relativeCycles ∅ n = X.realSingularCycles n ∧
      X.relativeBoundaries ∅ n = LinearMap.range (X.realSingularBoundary n) ∧
      ∀ c : X.RealSingularChain n,
        X.relativeChainNorm ∅ (Submodule.Quotient.mk c) = l1Norm c := by
  classical
  have h (n : ℕ) : X.chainsIn ∅ n = ⊥ := (Submodule.eq_bot_iff _).2 fun _ =>
    eq_zero_of_mem_chainsIn_empty
  refine ⟨?_, by rw [relativeBoundaries, h, sup_bot_eq], fun c => ?_⟩
  · cases n with
    | zero => rfl
    | succ n => rw [relativeCycles, h, Submodule.comap_bot, realSingularCycles]
  · refine congrArg l1Norm ((Finsupp.filter_eq_self_iff _ _).2 fun σ _ hσ => ?_)
    exact hσ ⟨stdSimplex.vertex 0, rfl⟩

/-- The simplicial volume of an orienting cycle modulo the empty set is the Gromov norm of its
homology class. -/
theorem simplicialVolume_eq_gromovNorm {n : ℕ} (F : X.OrientingCycle ∅ n)
    (hF : F.cycle ∈ X.realSingularCycles n) :
    F.simplicialVolume = gromovNorm (RealSingularHomology.mk ⟨F.cycle, hF⟩) := by
  obtain ⟨hz, hb, hn⟩ := X.relative_empty n
  refine Function.Surjective.iInf_congr (fun z => ⟨⟨z.1.1, hz ▸ z.1.2⟩, ?_⟩) (fun z => ?_)
    fun z => (hn _).symm
  · exact (Submodule.Quotient.eq _).2 (hb ▸ (Submodule.Quotient.eq _).1 z.2)
  · exact ⟨⟨⟨z.1.1, hz.symm ▸ z.1.2⟩,
      (Submodule.Quotient.eq _).2 (hb.symm ▸ (Submodule.Quotient.eq _).1 z.2)⟩, rfl⟩

/-- Value. The simplicial volume of the circle is `0`. -/
theorem simplicialVolume_circle (F : (TopCat.of Circle).OrientingCycle ∅ 1)
    (hF : F.cycle = (TopCat.of Circle).realChainOf (circleLoopSimplex 1)) :
    F.simplicialVolume = 0 := by
  rw [simplicialVolume_eq_gromovNorm F (hF ▸ circleLoopSimplex_mem_realSingularCycles 1),
    ← gromovNorm_circleLoop]
  exact congrArg (fun z => gromovNorm (RealSingularHomology.mk z)) (Subtype.ext hF)

/-- The simplicial volume is at most the `ℓ¹`-norm of the cycle. -/
theorem simplicialVolume_le {A : Set X} {n : ℕ} (F : X.OrientingCycle A n) :
    F.simplicialVolume ≤ l1Norm F.cycle := by
  classical
  refine (ciInf_le (f := fun z : {z : X.relativeCycles A n // (X.relativeBoundaries A n).mkQ z =
      (X.relativeBoundaries A n).mkQ F.cycle} =>
    X.relativeChainNorm A (Submodule.Quotient.mk (z.1 : X.RealSingularChain n)))
    ⟨0, by rintro _ ⟨z, rfl⟩; exact l1Norm_nonneg _⟩
    ⟨⟨F.cycle, F.mem_relativeCycles⟩, rfl⟩).trans ?_
  let p σ := Set.range (X.toSSetObjEquiv (op ⦋n⦌) σ) ⊆ A
  have h := l1Norm_add_of_disjoint (F.cycle.filter p) (F.cycle.filter fun σ => ¬ p σ)
    (Finset.disjoint_left.2 fun σ h1 h2 => by simp_all)
  rw [Finsupp.filter_add_filter_not] at h
  exact h ▸ le_add_of_nonneg_left (l1Norm_nonneg _)

/-- A functional on the chains that vanishes on the boundaries and on the simplices in `A`, and is
at most `1` on every simplex, bounds the simplicial volume from below. -/
theorem le_simplicialVolume {A : Set X} {n : ℕ} (F : X.OrientingCycle A n)
    (φ : X.RealSingularChain n →ₗ[ℝ] ℝ) (hb : ∀ b, φ (X.realSingularBoundary n b) = 0)
    (hA : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), Set.range σ ⊆ A → φ (X.realChainOf σ) = 0)
    (h1 : ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), |φ (X.realChainOf σ)| ≤ 1) :
    |φ F.cycle| ≤ F.simplicialVolume := by
  classical
  have : Nonempty {z : X.relativeCycles A n // (X.relativeBoundaries A n).mkQ z =
      (X.relativeBoundaries A n).mkQ F.cycle} := ⟨⟨F.cycle, F.mem_relativeCycles⟩, rfl⟩
  refine le_ciInf fun z => ?_
  obtain ⟨_, ⟨b, rfl⟩, e, he, hbe⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.eq _).1 z.2)
  let c : X.RealSingularChain n := z.1
  let p σ := Set.range (X.toSSetObjEquiv (op ⦋n⦌) σ) ⊆ A
  have hz : φ F.cycle = φ (c.filter fun σ => ¬ p σ) := by
    have h2 := congrArg φ hbe
    rw [map_add, hb, apply_eq_zero_of_mem_chainsIn φ he hA, add_zero, map_sub] at h2
    have h3 : φ (c.filter p) = 0 := apply_eq_zero_of_mem_chainsIn φ (A := A)
      ((Finsupp.mem_supported' _ _).2 fun σ hσ => Finsupp.filter_apply_neg _ _ hσ) hA
    have h4 := congrArg φ (Finsupp.filter_add_filter_not c p)
    rw [map_add, h3, zero_add] at h4
    linarith
  rw [hz, apply_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h1 _)

/-- Value. The simplicial volume of the unit interval modulo its end points is `1`. -/
theorem simplicialVolume_unitInterval (F : (TopCat.of unitInterval).OrientingCycle {0, 1} 1)
    (hF : F.cycle = (TopCat.of unitInterval).realChainOf TopManifold.unitIntervalSimplex) :
    F.simplicialVolume = 1 := by
  refine le_antisymm ((simplicialVolume_le F).trans_eq (hF ▸ l1Norm_realChainOf _)) ?_
  have h := le_simplicialVolume F (pointFunctional (fun y : unitInterval => (y : ℝ)) ∘ₗ
    (TopCat.of unitInterval).realSingularBoundary 0) (fun b => ?_) (fun σ hσ => ?_) fun σ => ?_
  · rwa [hF, LinearMap.comp_apply, pointFunctional_realSingularBoundary,
      TopManifold.unitIntervalSimplex_vertex_one, TopManifold.unitIntervalSimplex_vertex_zero,
      Set.Icc.coe_one, Set.Icc.coe_zero, sub_zero, abs_one] at h
  · rw [LinearMap.comp_apply, realSingularBoundary_realSingularBoundary, map_zero]
  · rw [LinearMap.comp_apply, pointFunctional_realSingularBoundary, sub_eq_zero]
    exact congrArg _ ((Set.toFinite {0, 1}).countable.isTotallyDisconnected _ hσ
      (isPreconnected_range σ.continuous) ⟨_, rfl⟩ ⟨_, rfl⟩)
  · rw [LinearMap.comp_apply, pointFunctional_realSingularBoundary]
    have h (a b : unitInterval) : |(a : ℝ) - b| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [a.2.2, b.2.1], by linarith [b.2.2, a.2.1]⟩
    exact h _ _

end Orienting

/-! ### Relative singular homology and manifolds -/

section Relative

open Set TopManifold

variable {M : Type u} [TopologicalSpace M] {n : ℕ}

/-- The singular simplices of the subspace `univ` of `M` are those of `M`. -/
def simplexUnivEquiv (M : Type u) [TopologicalSpace M] (n : ℕ) :
    (toSSet.obj (TopCat.of (univ : Set M))) _⦋n⦌ ≃ (toSSet.obj (TopCat.of M)) _⦋n⦌ :=
  ((toSSet.mapIso (isoOfHomeo (X := TopCat.of (univ : Set M)) (Y := TopCat.of M)
    (Homeomorph.Set.univ M))).app (op ⦋n⦌)).toEquiv

/-- The chains of the library's relative singular homology of subsets of `M` with real
coefficients, for the subset `univ`, as real singular chains of `M`. -/
def univChainEquiv (M : Type u) [TopologicalSpace M] (n : ℕ) :
    (singularChainComplexB ℝ (univ : Set M)).X n ≃ₗ[ℝ] (TopCat.of M).RealSingularChain n :=
  ((TopCat.of (univ : Set M)).realSingularChainEquiv n).trans
    (Finsupp.domLCongr (simplexUnivEquiv M n))

/-- The identification is induced by the homeomorphism of the subspace `univ` with `M`. -/
theorem univChainEquiv_apply (c : (singularChainComplexB ℝ (univ : Set M)).X n) :
    univChainEquiv M n c = pushRealChain (isoOfHomeo (X := TopCat.of (univ : Set M))
      (Y := TopCat.of M) (Homeomorph.Set.univ M)).hom n
        ((TopCat.of (univ : Set M)).realSingularChainEquiv n c) :=
  (Finsupp.equivMapDomain_eq_mapDomain _ _)

/-- The identification commutes with the boundary maps. -/
theorem realSingularBoundary_univChainEquiv
    (c : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)) :
    (TopCat.of M).realSingularBoundary n (univChainEquiv M (n + 1) c) =
      univChainEquiv M n (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c) := by
  rw [univChainEquiv_apply, univChainEquiv_apply, ← realSingularBoundary_realSingularChainEquiv]
  exact LinearMap.congr_fun (realSingularBoundary_pushRealChain _ n) _

/-- A chain lies in `B` exactly when its class modulo the chains of `B` is zero. -/
theorem univChainEquiv_mem_chainsIn (B : Set M) (c : (singularChainComplexB ℝ (univ : Set M)).X n) :
    univChainEquiv M n c ∈ (TopCat.of M).chainsIn B n ↔
      ((toRelativeChainComplex ℝ univ B (subset_univ _)).f n).hom c = 0 := by
  constructor
  · intro h
    rw [linearMap_singularChain_eq_sum ℝ n]
    refine Finset.sum_eq_zero fun σ hσ => smul_eq_zero_of_right _ ?_
    have hB : range ((TopCat.of M).toSSetObjEquiv _ (simplexUnivEquiv M n σ)) ⊆ B := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 hσ ((congrArg (singularChainLinearEquivFinsupp ℝ _ n c)
        ((simplexUnivEquiv M n).symm_apply_apply σ)).symm.trans
          ((Finsupp.mem_supported' _ _).1 h _ hne))
    rw [← LinearMap.mem_ker, ← range_inclusionChainMap_f]
    exact ⟨singularChainComplexB.ofSimplex ℝ n ⟨fun t => ⟨_, hB ⟨t, rfl⟩⟩, by fun_prop⟩,
      singularChainComplexB.map_ofSimplex ℝ _ _⟩
  · intro h
    rw [← LinearMap.mem_ker, ← range_inclusionChainMap_f] at h
    obtain ⟨b, rfl⟩ := h
    refine (Finsupp.mem_supported' _ _).2 fun σ hσ => ?_
    by_contra hne
    refine hσ ?_
    have := forall_mem_of_mem_support_inclusionChainMap ℝ n univ B (subset_univ _) b
      ((simplexUnivEquiv M n).symm σ) (Finsupp.mem_support_iff.2 hne)
    rintro _ ⟨t, rfl⟩
    exact this t

/-- The relative cycles are the chains that are cycles modulo `B` in the library's relative
singular homology. -/
theorem univChainEquiv_mem_relativeCycles (B : Set M)
    (c : (singularChainComplexB ℝ (univ : Set M)).X n) :
    univChainEquiv M n c ∈ (TopCat.of M).relativeCycles B n ↔
      IsCycleModulo ℝ univ B (subset_univ _) n c := by
  cases n with
  | zero => exact ⟨fun _ => isCycle_zero ℝ _, fun _ => Submodule.mem_top⟩
  | succ n =>
    rw [relativeCycles, Submodule.mem_comap, realSingularBoundary_univChainEquiv,
      univChainEquiv_mem_chainsIn, IsCycleModulo, isCycle_succ_iff]
    exact Eq.congr_left (congrArg (fun f => f.hom c)
      ((toRelativeChainComplex ℝ univ B (subset_univ _)).comm (n + 1) n).symm)

/-- Two cycles modulo `B` differ by a relative boundary exactly when they have the same class in
the library's relative singular homology `H_n(M, B; ℝ)`. -/
theorem univChainEquiv_sub_mem_relativeBoundaries (B : Set M)
    {c c' : (singularChainComplexB ℝ (univ : Set M)).X n}
    (hc : IsCycleModulo ℝ univ B (subset_univ _) n c)
    (hc' : IsCycleModulo ℝ univ B (subset_univ _) n c') :
    univChainEquiv M n c - univChainEquiv M n c' ∈ (TopCat.of M).relativeBoundaries B n ↔
      relativeHomology.ofChain ℝ univ B (subset_univ _) n c =
        relativeHomology.ofChain ℝ univ B (subset_univ _) n c' := by
  constructor
  · intro h
    obtain ⟨_, ⟨b, rfl⟩, e, he, hbe⟩ := Submodule.mem_sup.1 h
    obtain ⟨b, rfl⟩ := (univChainEquiv M (n + 1)).surjective b
    obtain ⟨e, rfl⟩ := (univChainEquiv M n).surjective e
    rw [realSingularBoundary_univChainEquiv, ← map_add, ← map_sub,
      (univChainEquiv M n).injective.eq_iff] at hbe
    rw [← sub_eq_zero]
    refine (cycleClass_sub ℝ n _ _ hc hc').symm.trans ?_
    rw [← map_sub, ← hbe, map_add, (univChainEquiv_mem_chainsIn B e).1 he, add_zero]
    exact (congrArg (fun f => cycleClass ℝ _ n (f.hom b))
      ((toRelativeChainComplex ℝ univ B (subset_univ _)).comm (n + 1) n).symm).trans
        (cycleClass_d ℝ n _)
  · intro h
    obtain ⟨e, b, hbe⟩ := exists_sub_eq_d_add_inclusionChainMap ℝ n univ B (subset_univ _) c c'
      hc hc' h
    rw [← map_sub, hbe, map_add, ← realSingularBoundary_univChainEquiv]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ((univChainEquiv_mem_chainsIn B _).2
      (toRelativeChainComplex_inclusionChainMap_apply ℝ univ B (subset_univ _) n b))

open Classical in
/-- The norm relative to `B` is the sum of the absolute values of the coefficients of the simplices
that do not lie in `B`. -/
theorem relativeChainNorm_mk {X : TopCat.{u}} (B : Set X) (c : X.RealSingularChain n) :
    X.relativeChainNorm B (Submodule.Quotient.mk c) =
      c.sum fun σ a => if range (X.toSSetObjEquiv _ σ) ⊆ B then 0 else |a| := by
  refine (Finsupp.sum_filter_index _ _ _).trans ?_
  rw [Finsupp.support_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun σ _ => ite_not _ _ _

/-- The norm relative to `B` is the library's norm of chains modulo `B`. -/
theorem relativeChainNorm_univChainEquiv (B : Set M)
    (c : (singularChainComplexB ℝ (univ : Set M)).X n) :
    (TopCat.of M).relativeChainNorm B (Submodule.Quotient.mk (univChainEquiv M n c)) =
      AlgebraicTopology.relativeChainNorm univ B n c := by
  classical
  rw [relativeChainNorm_mk]
  refine (Finsupp.sum_equivMapDomain (simplexUnivEquiv M n)
    ((TopCat.of (univ : Set M)).realSingularChainEquiv n c) _).trans ?_
  exact Finset.sum_congr rfl fun σ _ => if_congr range_subset_iff rfl rfl

/-- The norm of a relative class is the library's norm of the class of `H_n(M, B; ℝ)`. -/
theorem relativeGromovNorm_univChainEquiv (B : Set M)
    {c : (singularChainComplexB ℝ (univ : Set M)).X n}
    (hc : IsCycleModulo ℝ univ B (subset_univ _) n c) :
    relativeGromovNorm (⟨_, Submodule.mem_map_of_mem
        ((univChainEquiv_mem_relativeCycles B c).2 hc)⟩ :
      (TopCat.of M).RelativeRealSingularHomology B n) =
      relativeHomology.gromovNorm univ B (subset_univ _) n
        (relativeHomology.ofChain ℝ univ B (subset_univ _) n c) := by
  refine congrArg sInf (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨⟨⟨z, hz⟩, hzc⟩, rfl⟩
    obtain ⟨z, rfl⟩ := (univChainEquiv M n).surjective z
    rw [univChainEquiv_mem_relativeCycles] at hz
    exact ⟨z, hz, (univChainEquiv_sub_mem_relativeBoundaries B hz hc).1
      ((Submodule.Quotient.eq _).1 hzc), (relativeChainNorm_univChainEquiv B z).symm⟩
  · rintro ⟨z, hz, hzc, rfl⟩
    exact ⟨⟨⟨univChainEquiv M n z, (univChainEquiv_mem_relativeCycles B z).2 hz⟩,
      (Submodule.Quotient.eq _).2 ((univChainEquiv_sub_mem_relativeBoundaries B hz hc).2 hzc)⟩,
      relativeChainNorm_univChainEquiv B z⟩

/-- The real singular chain of `M` given by an integral chain. -/
def univRealChain (M : Type u) [TopologicalSpace M] (n : ℕ) :
    (singularChainComplexB ℤ (univ : Set M)).X n →+ (TopCat.of M).RealSingularChain n :=
  (univChainEquiv M n).toLinearMap.toAddMonoidHom.comp
    (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n)

/-- The coefficients of the real chain are those of the integral chain. -/
theorem univRealChain_apply (c₀ : (singularChainComplexB ℤ (univ : Set M)).X n)
    (σ : (toSSet.obj (TopCat.of M)) _⦋n⦌) :
    univRealChain M n c₀ σ =
      singularChainLinearEquivFinsupp ℤ (univ : Set M) n c₀ ((simplexUnivEquiv M n).symm σ) :=
  congrArg (fun f : _ →₀ ℝ => f ((simplexUnivEquiv M n).symm σ))
    ((singularChainLinearEquivFinsupp ℝ (univ : Set M) n).apply_symm_apply _)

/-- The integral chains are the real chains given by the library's integral chains. -/
theorem isIntegralChain_iff (c : (TopCat.of M).RealSingularChain n) :
    IsIntegralChain c ↔ ∃ c₀, univRealChain M n c₀ = c := by
  constructor
  · intro h
    refine ⟨(singularChainLinearEquivFinsupp ℤ (univ : Set M) n).symm
      ((c.equivMapDomain (simplexUnivEquiv M n).symm).mapRange Int.floor Int.floor_zero),
      Finsupp.ext fun σ => ?_⟩
    obtain ⟨k, hk⟩ := h σ
    rw [univRealChain_apply, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply,
      Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply, hk, Int.floor_intCast]
  · rintro ⟨c₀, rfl⟩ σ
    exact ⟨_, univRealChain_apply c₀ σ⟩

/-- An integral chain is a cycle modulo `B` exactly when the real chain is. -/
theorem univRealChain_mem_relativeCycles (B : Set M)
    (c₀ : (singularChainComplexB ℤ (univ : Set M)).X n) :
    univRealChain M n c₀ ∈ (TopCat.of M).relativeCycles B n ↔
      IsCycleModulo ℤ univ B (subset_univ _) n c₀ := by
  refine (univChainEquiv_mem_relativeCycles B _).trans ?_
  cases n with
  | zero => exact ⟨fun _ => isCycle_zero ℤ _, fun _ => isCycle_zero ℝ _⟩
  | succ n =>
    rw [IsCycleModulo, IsCycleModulo, isCycle_succ_iff, isCycle_succ_iff,
      ← relativeChainComplex.changeCoeff_toRelativeChainComplex,
      ← relativeChainComplex.changeCoeff_d]
    exact map_eq_zero_iff _ (relativeChainComplex.changeCoeff_injective _ _
      (RingHom.injective_int _))

/-- An integral chain lies in `B` exactly when the real chain does. -/
theorem univRealChain_mem_chainsIn (B : Set M) (c₀ : (singularChainComplexB ℤ (univ : Set M)).X n) :
    univRealChain M n c₀ ∈ (TopCat.of M).chainsIn B n ↔
      ((toRelativeChainComplex ℤ univ B (subset_univ _)).f n).hom c₀ = 0 := by
  refine (univChainEquiv_mem_chainsIn B _).trans ?_
  rw [← relativeChainComplex.changeCoeff_toRelativeChainComplex]
  exact map_eq_zero_iff _ (relativeChainComplex.changeCoeff_injective _ _ (RingHom.injective_int _))

/-- The real chain of the boundary of an integral chain is the boundary of its real chain. -/
theorem realSingularBoundary_univRealChain
    (c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1)) :
    (TopCat.of M).realSingularBoundary n (univRealChain M (n + 1) c₀) =
      univRealChain M n (((singularChainComplexB ℤ (univ : Set M)).d (n + 1) n).hom c₀) :=
  (realSingularBoundary_univChainEquiv _).trans
    (congrArg _ (singularChainComplexB.changeCoeff_d _ c₀).symm)

/-- Two integral cycles modulo `B` have the same class in `H_n(M, B; ℤ)` exactly when they differ by
the boundary of an integral chain and an integral chain of `B`. -/
theorem ofChain_int_eq_iff (B : Set M) {c₀ c₁ : (singularChainComplexB ℤ (univ : Set M)).X n}
    (h₀ : IsCycleModulo ℤ univ B (subset_univ _) n c₀)
    (h₁ : IsCycleModulo ℤ univ B (subset_univ _) n c₁) :
    relativeHomology.ofChain ℤ univ B (subset_univ _) n c₀ =
        relativeHomology.ofChain ℤ univ B (subset_univ _) n c₁ ↔
      ∃ b e, IsIntegralChain b ∧ IsIntegralChain e ∧ e ∈ (TopCat.of M).chainsIn B n ∧
        univRealChain M n c₀ =
          univRealChain M n c₁ + (TopCat.of M).realSingularBoundary n b + e := by
  constructor
  · intro h
    obtain ⟨b, e, hbe⟩ := exists_sub_eq_d_add_inclusionChainMap ℤ n univ B (subset_univ _) c₀ c₁
      h₀ h₁ h
    refine ⟨univRealChain M _ b, univRealChain M n _, (isIntegralChain_iff _).2 ⟨b, rfl⟩,
      (isIntegralChain_iff _).2 ⟨_, rfl⟩, (univRealChain_mem_chainsIn B _).2
        (toRelativeChainComplex_inclusionChainMap_apply ℤ univ B (subset_univ _) n e), ?_⟩
    rw [realSingularBoundary_univRealChain, ← map_add, ← map_add, add_assoc, ← hbe, add_sub_cancel]
  · rintro ⟨b, e, hb, he, heB, hbe⟩
    obtain ⟨b, rfl⟩ := (isIntegralChain_iff _).1 hb
    obtain ⟨e, rfl⟩ := (isIntegralChain_iff _).1 he
    rw [realSingularBoundary_univRealChain, ← map_add, ← map_add] at hbe
    have hinj : Function.Injective (univRealChain M n) := (univChainEquiv M n).injective.comp
      (singularChainComplexB.changeCoeff_injective _ (RingHom.injective_int _))
    rw [← sub_eq_zero]
    refine (cycleClass_sub ℤ n _ _ h₀ h₁).symm.trans ?_
    rw [← map_sub, hinj hbe, add_assoc, add_sub_cancel_left, map_add,
      (univRealChain_mem_chainsIn B e).1 heB, add_zero]
    exact (congrArg (fun f => cycleClass ℤ _ n (f.hom b))
      ((toRelativeChainComplex ℤ univ B (subset_univ _)).comm (n + 1) n).symm).trans
        (cycleClass_d ℤ n _)

/-- The chains of `B` and the boundaries are relative cycles. -/
theorem relativeBoundaries_le_relativeCycles (B : Set M) (n : ℕ) :
    (TopCat.of M).relativeBoundaries B n ≤ (TopCat.of M).relativeCycles B n := by
  refine sup_le ?_ fun c hc => ?_
  · rintro _ ⟨b, rfl⟩
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      rw [relativeCycles, Submodule.mem_comap]
      have := LinearMap.congr_fun ((TopCat.of M).realSingularBoundary_comp_realSingularBoundary n) b
      rw [LinearMap.comp_apply] at this
      rw [this]
      exact Submodule.zero_mem _
  · obtain ⟨c, rfl⟩ := (univChainEquiv M n).surjective c
    rw [univChainEquiv_mem_relativeCycles, IsCycleModulo, (univChainEquiv_mem_chainsIn B c).1 hc]
    exact IsCycle.zero ℝ n

/-- Multiples of an integral cycle modulo `B` represent the multiples of its class. -/
theorem ofChain_zsmul (B : Set M) (m : ℤ) {c₀ : (singularChainComplexB ℤ (univ : Set M)).X n}
    (h₀ : IsCycleModulo ℤ univ B (subset_univ _) n c₀) :
    IsCycleModulo ℤ univ B (subset_univ _) n (m • c₀) ∧
      relativeHomology.ofChain ℤ univ B (subset_univ _) n (m • c₀) =
        m • relativeHomology.ofChain ℤ univ B (subset_univ _) n c₀ := by
  rw [IsCycleModulo, relativeHomology.ofChain, map_zsmul, ← int_smul_eq_zsmul inferInstance]
  exact ⟨IsCycle.smul ℤ n m h₀, (cycleClass_smul ℤ n m _ h₀).trans (int_smul_eq_zsmul _ _ _)⟩

/-- **The local conditions.** Let `x` lie in the domain of a chart of dimension `n`. An integral
cycle modulo the complement of `x` satisfies the two local conditions of an orienting cycle at `x`
exactly when its class generates `H_n(M, M ∖ {x}; ℤ)`. -/
theorem span_ofChain_eq_top_iff {M : Type} [TopologicalSpace M] [T1Space M] {x : M}
    (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hx : x ∈ Φ.source)
    {c₀ : (singularChainComplexB ℤ (univ : Set M)).X n}
    (h₀ : IsCycleModulo ℤ univ {x}ᶜ (subset_univ _) n c₀) :
    Submodule.span ℤ {relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) n c₀} = ⊤ ↔
      univRealChain M n c₀ ∉ (TopCat.of M).relativeBoundaries {x}ᶜ n ∧
      ∀ m : ℤ, 2 ≤ m → ∀ w e b, IsIntegralChain w → IsIntegralChain b → IsIntegralChain e →
        e ∈ (TopCat.of M).chainsIn {x}ᶜ n →
          univRealChain M n c₀ ≠ m • w + (TopCat.of M).realSingularBoundary n b + e := by
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ Φ hx
    finrank_euclideanSpace_fin
  have hsmul (z : homologyAlong ℤ ({x} : Set M) n) (h : Submodule.span ℤ {z} = ⊤) :
      Function.Bijective fun r : ℤ => r • z := by
    rw [show (fun r : ℤ => r • z) = _ from funext fun r => (int_smul_eq_zsmul _ r z).symm]
    exact (span_singleton_eq_top_iff_bijective_smul hμ z).1 h
  constructor
  · intro h
    have hz := hsmul _ h
    refine ⟨fun hmem => ?_, fun m hm w e b hw hb he heB heq => ?_⟩
    · have hr := (univRealChain_mem_relativeCycles _ c₀).2 h₀
      have hr := (univChainEquiv_mem_relativeCycles _ _).1 hr
      have h0 : IsCycleModulo ℝ univ {x}ᶜ (subset_univ _) n 0 := by
        rw [IsCycleModulo, map_zero]
        exact IsCycle.zero ℝ n
      obtain ⟨m, hm, hm0⟩ := relativeHomology.exists_zsmul_eq_zero_of_ofChain_changeCoeff_eq_zero
        {x}ᶜ n c₀ h₀ hr (((univChainEquiv_sub_mem_relativeBoundaries _ hr h0).1
          (by rwa [map_zero, sub_zero])).trans (by
            rw [relativeHomology.ofChain, map_zero]
            exact cycleClass_zero ℝ n))
      exact hm (hz.1 (hm0.trans (zero_smul ℤ _).symm))
    · have hw' : (m : ℝ) • w ∈ (TopCat.of M).relativeCycles {x}ᶜ n := by
        rw [show (m : ℝ) • w = univRealChain M n c₀ -
          ((TopCat.of M).realSingularBoundary n b + e) by
            rw [heq, Int.cast_smul_eq_zsmul, add_assoc, add_sub_cancel_right]]
        exact Submodule.sub_mem _ ((univRealChain_mem_relativeCycles _ c₀).2 h₀)
          (relativeBoundaries_le_relativeCycles _ n (Submodule.add_mem_sup ⟨_, rfl⟩ heB))
      obtain ⟨w, rfl⟩ := (isIntegralChain_iff _).1 hw
      have hw₀ := (univRealChain_mem_relativeCycles _ w).1
        ((Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 (by omega))).1 hw')
      obtain ⟨hmw, hcl⟩ := ofChain_zsmul _ m hw₀
      obtain ⟨k, hk⟩ := hz.2 (relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) n w)
      have h2 := (ofChain_int_eq_iff _ h₀ hmw).2 ⟨b, e, hb, he, heB, by rw [map_zsmul, heq]⟩
      rw [hcl, ← hk] at h2
      have h3 : (m * k : ℤ) = 1 := hz.1 (by
        show (m * k) • _ = (1 : ℤ) • _
        rw [mul_smul, one_smul]
        exact h2.symm)
      rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h3 | h3 <;> omega
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hw, rfl⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex _ ℤ μ
    obtain ⟨k, hk⟩ := (hsmul _ ((span_singleton_eq_top_iff_bijective_smul hμ _).2 hμ)).2
      (relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) n c₀)
    obtain ⟨hkw, hcl⟩ := ofChain_zsmul _ k hw
    obtain ⟨b, e, hb, he, heB, heq⟩ := (ofChain_int_eq_iff _ h₀ hkw).1 (hk.symm.trans hcl.symm)
    rw [map_zsmul] at heq
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [heq, zero_smul, zero_add] at h1
      exact h1 (Submodule.add_mem_sup ⟨_, rfl⟩ heB)
    have hk2 : ¬ 2 ≤ |k| := fun hk2 => h2 |k| hk2 (univRealChain M n (k.sign • w)) e b
      ((isIntegralChain_iff _).2 ⟨_, rfl⟩) hb he heB
      (by rw [heq, map_zsmul, smul_smul, mul_comm, Int.sign_mul_abs])
    have hu : IsUnit k := Int.isUnit_iff_abs_eq.2 (by
      have := abs_pos.2 hk0
      omega)
    exact (span_singleton_eq_top_iff_exists_units_smul hμ _).2
      ⟨hu.unit, hk.symm.trans (int_smul_eq_zsmul _ _ _).symm⟩

/-- A cycle modulo a subset is a cycle modulo every larger subset. -/
theorem relativeCycles_mono {X : TopCat.{u}} {B B' : Set X} (h : B ⊆ B') (n : ℕ) :
    X.relativeCycles B n ≤ X.relativeCycles B' n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact Submodule.comap_mono (Finsupp.supported_mono fun σ hσ => subset_trans hσ h)

/-- **The source's notion for manifolds.** Let `M` be a compact manifold of dimension `n` with
boundary `∂M`. An integral cycle modulo `∂M` is an orienting cycle exactly when its class in
`H_n(M, ∂M; ℤ)` is the relative fundamental class of `M` for an orientation of the interior. -/
theorem exists_orientingCycle_iff_isRelativeFundamentalClass {M : Type} [TopologicalSpace M]
    [CompactSpace M] (hM : IsTopologicalManifold n M)
    {c₀ : (singularChainComplexB ℤ (univ : Set M)).X n}
    (h₀ : IsCycleModulo ℤ univ (manifoldBoundary n M) (subset_univ _) n c₀) :
    (∃ F : (TopCat.of M).OrientingCycle (manifoldBoundary n M) n,
        F.cycle = univRealChain M n c₀) ↔
      ∃ μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ, IsRelativeFundamentalClass μ
        (relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c₀) := by
  have := hM.t2Space
  have hB : IsClosed (manifoldBoundary n M) := by
    cases n with
    | zero => exact isClosed_empty
    | succ n => exact isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  have hchart (x : M) (hx : x ∉ manifoldBoundary n M) :
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source := by
    refine (hM.2.2 x).resolve_right ?_
    rintro ⟨hn, hΦ⟩
    cases n with
    | zero => exact hn.out rfl
    | succ n => exact hx hΦ
  have hcyc (x : M) (hx : x ∉ manifoldBoundary n M) :
      IsCycleModulo ℤ univ {x}ᶜ (subset_univ _) n c₀ := by
    rw [← univRealChain_mem_relativeCycles] at h₀ ⊢
    exact relativeCycles_mono (subset_compl_singleton_iff.2 hx) n h₀
  have hres (x : ↥(manifoldBoundary n M)ᶜ) :
      (relativeHomology.map ℤ (ContinuousMap.id M) (subset_univ (manifoldBoundary n M))
        (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton_val x) n).hom
          (relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c₀) =
        relativeHomology.ofChain ℤ univ {(x : M)}ᶜ (subset_univ _) n c₀ := by
    refine (relativeHomology.map_cycleClass ℤ _ n _ _ _ _ c₀ h₀).trans ?_
    exact congrArg (fun f => cycleClass ℤ _ n (((toRelativeChainComplex ℤ univ {(x : M)}ᶜ
      (subset_univ _)).f n).hom ((f.f n).hom c₀))) (singularChainMap_id ℤ)
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨μ, hμ⟩ := exists_rOrientation_of_span_map_eq_top hB
      (relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c₀) fun x => by
        obtain ⟨Φ, hΦ⟩ := hchart x x.2
        rw [hres, span_ofChain_eq_top_iff Φ hΦ (hcyc x x.2), ← hF]
        exact ⟨F.local_ne_zero x x.2, F.local_primitive x x.2⟩
    exact ⟨μ, fun x => (hμ x).symm⟩
  · rintro ⟨μ, hμ⟩
    have h (x : M) (hx : x ∉ manifoldBoundary n M) :=
      (span_ofChain_eq_top_iff (hchart x hx).choose (hchart x hx).choose_spec (hcyc x hx)).1 (by
        rw [← hres ⟨x, hx⟩, hμ ⟨x, hx⟩]
        exact LinearMap.span_singleton_apply_eq_top _
          (relativeHomology.bijective_map_val_compl_singleton ℤ hB ⟨x, hx⟩ isClosed_singleton n).2
          (μ.toFun ⟨x, hx⟩).span_eq_top)
    exact ⟨{ cycle := univRealChain M n c₀
             mem_relativeCycles := (univRealChain_mem_relativeCycles _ _).2 h₀
             isIntegral := (isIntegralChain_iff _).2 ⟨c₀, rfl⟩
             local_ne_zero := fun x hx => (h x hx).1
             local_primitive := fun x hx => (h x hx).2 }, rfl⟩

/-- The simplicial volume of an orienting cycle is the norm of its class in `H_n(M, B; ℝ)`. -/
theorem simplicialVolume_eq_gromovNorm_ofChain {B : Set M} (F : (TopCat.of M).OrientingCycle B n)
    {c₀ : (singularChainComplexB ℤ (univ : Set M)).X n} (hF : F.cycle = univRealChain M n c₀) :
    F.simplicialVolume = relativeHomology.gromovNorm univ B (subset_univ _) n
      (relativeHomology.ofChain ℝ univ B (subset_univ _) n
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) n c₀)) := by
  rw [← relativeGromovNorm_univChainEquiv B
    ((univChainEquiv_mem_relativeCycles B _).1 (hF ▸ F.mem_relativeCycles))]
  exact congrArg relativeGromovNorm (Subtype.ext (congrArg (Submodule.mkQ _) hF))

/-- The simplicial volume of a compact manifold `M` for an orientation `μ` is the least simplicial
volume of the orienting cycles that represent the fundamental class of `μ`. -/
theorem simplicialVolume_eq_sInf_orientingCycle {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hM : IsTopologicalManifold n M) (μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ) :
    TopManifold.simplicialVolume μ =
      sInf {r | ∃ c₀ : (singularChainComplexB ℤ (univ : Set M)).X n,
        IsRelativeFundamentalClass μ
          (relativeHomology.ofChain ℤ univ (manifoldBoundary n M) (subset_univ _) n c₀) ∧
        ∃ F : (TopCat.of M).OrientingCycle (manifoldBoundary n M) n,
          F.cycle = univRealChain M n c₀ ∧ F.simplicialVolume = r} := by
  refine congrArg sInf (Set.ext fun r => exists_congr fun c₀ => ⟨?_, ?_⟩)
  · rintro ⟨h₀, hμ, rfl⟩
    obtain ⟨F, hF⟩ := (exists_orientingCycle_iff_isRelativeFundamentalClass hM h₀).2 ⟨μ, hμ⟩
    exact ⟨hμ, F, hF, simplicialVolume_eq_gromovNorm_ofChain F hF⟩
  · rintro ⟨hμ, F, hF, rfl⟩
    exact ⟨(univRealChain_mem_relativeCycles _ _).1 (hF ▸ F.mem_relativeCycles), hμ,
      (simplicialVolume_eq_gromovNorm_ofChain F hF).symm⟩

/-- The orienting cycles of the circle are the integral cycles that wind once around it, in one of
the two directions. -/
theorem crossings_orientingCycle (F : (TopCat.of Circle).OrientingCycle ∅ 1)
    (x : TopCat.of Circle) : crossings x F.cycle = 1 ∨ crossings x F.cycle = -1 := by
  obtain ⟨c, hc⟩ := (isIntegralChain_iff _).1 F.isIntegral
  obtain ⟨w, hw⟩ := (isIntegralChain_iff _).1 (isIntegralChain_realChainOf (circleLoopSimplex 1))
  obtain ⟨G, hG⟩ := exists_orientingCycle_circle
  have hcyc := (univRealChain_mem_relativeCycles {x}ᶜ c).1
    (hc ▸ relativeCycles_mono (Set.empty_subset _) 1 F.mem_relativeCycles)
  have hw' := (univRealChain_mem_relativeCycles {x}ᶜ w).1
    (hw ▸ hG ▸ relativeCycles_mono (Set.empty_subset _) 1 G.mem_relativeCycles)
  have hspan := (span_ofChain_eq_top_iff (chartAt (EuclideanSpace ℝ (Fin 1)) x)
    (mem_chart_source _ x) hcyc).2 (by
      rw [hc]
      exact ⟨F.local_ne_zero x (Set.notMem_empty x), F.local_primitive x (Set.notMem_empty x)⟩)
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 (hspan ▸ Submodule.mem_top :
    relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) 1 w ∈ _)
  obtain ⟨hkc, hcl⟩ := ofChain_zsmul _ k hcyc
  obtain ⟨b, e, -, -, he, heq⟩ := (ofChain_int_eq_iff _ hw' hkc).1
    (hk.symm.trans ((int_smul_eq_zsmul _ _ _).trans hcl.symm))
  obtain ⟨j, hj⟩ := exists_int_apply F.isIntegral (crossings x) (exists_int_crossings x)
  have h := congrArg (crossings x) heq
  rw [hw, crossings_circleLoopSimplex, map_zsmul, hc, map_add, map_add, map_zsmul, hj,
    crossings_realSingularBoundary, apply_eq_zero_of_mem_chainsIn _ he (crossings_eq_zero x),
    add_zero, add_zero, zsmul_eq_mul] at h
  have h1 : k * j = 1 := by exact_mod_cast h.symm
  rw [hj]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm k j ▸ h1) with h | h <;> simp [h]

end Relative

end

end TopCat

namespace Hyperboloid

open scoped Matrix

noncomputable section

/-! ### Uniformizations -/

/-- Example. The sheet uniformizes itself by the identity. -/
theorem exists_uniformization_id (n : ℕ) :
    ∃ U : Uniformization n (TopCat.of (sheet n)), U.cover = ContinuousMap.id _ :=
  ⟨{ cover := ContinuousMap.id _
     isCoveringMap := isCoveringMap_id
     surjective := Function.surjective_id
     exists_deck := fun x y h => ⟨1, id, fun v => by rw [Matrix.one_mulVec],
       fun z => (Matrix.one_mulVec _).symm, h, rfl⟩ }, rfl⟩

/-- The deck transformations of a uniformization move a point to every other point over the same
image and preserve the Lorentz form of any two points. -/
theorem exists_deck_lorentzForm_sub {n : ℕ} {M : TopCat} (U : Uniformization n M) {x y : sheet n}
    (h : U.cover x = U.cover y) : ∃ φ : sheet n → sheet n, φ x = y ∧ U.cover ∘ φ = U.cover ∧
      ∀ z w, lorentzForm n ((φ z : Fin (n + 1) → ℝ) - φ w) =
        lorentzForm n ((z : Fin (n + 1) → ℝ) - w) := by
  obtain ⟨g, φ, hg, hφ, h1, h2⟩ := U.exists_deck x y h
  exact ⟨φ, h1, h2, fun z w => by rw [hφ, hφ, ← Matrix.mulVec_sub, hg]⟩

/-- Non-example. The circle is covered by the hyperbolic line through `v ↦ exp (i v₁)`, but the
deck transformations, the translations of the coordinate `v₁` by multiples of `2π`, are not
isometries, so this covering is no uniformization. -/
theorem uniformization_cover_ne_exp_coordinate (U : Uniformization 1 (TopCat.of Circle)) :
    ¬ ∀ v : sheet 1, U.cover v = Circle.exp ((v : Fin 2 → ℝ) 1) := by
  intro hU
  have hQ : ∀ v : Fin 2 → ℝ, lorentzForm 1 v = -(v 0 * v 0) + v 1 * v 1 := fun v => by
    simp [lorentzForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
  have hmem : ∀ s : ℝ, (![√(1 + s ^ 2), s] : Fin 2 → ℝ) ∈ sheet 1 := fun s => by
    refine ⟨?_, by simpa using Real.sqrt_pos.2 (by positivity)⟩
    rw [hQ]
    simp [Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 + s ^ 2 by positivity)]
    ring
  let p : ℝ → sheet 1 := fun s => ⟨_, hmem s⟩
  have hp : ∀ s, U.cover (p s) = Circle.exp s := fun s => (hU (p s)).trans (by simp [p])
  have hxy : U.cover (p 0) = U.cover (p (2 * Real.pi)) := by
    rw [hp, hp, Circle.exp_zero, Circle.exp_two_pi]
  obtain ⟨g, φ, -, hg, h0, hc⟩ := U.exists_deck _ _ hxy
  let f : ℝ → ℝ := fun s => g 1 0 * √(1 + s ^ 2) + (g 1 1 - 1) * s
  have hφ : ∀ s, (φ (p s) : Fin 2 → ℝ) 1 = f s + s := fun s => by
    rw [hg]
    simp [p, f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hf0 : f 0 = 2 * Real.pi := by
    have h := hφ 0
    rw [h0, add_zero] at h
    simpa [p] using h.symm
  have hint : ∀ s, ∃ k : ℤ, f s = k * (2 * Real.pi) := fun s => by
    have h : Circle.exp (f s + s) = Circle.exp s := by
      rw [← hφ, ← hU, ← hp]
      exact congrFun hc (p s)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    exact ⟨k, by linarith⟩
  have hcont : Continuous f := by fun_prop
  have hconst : ∀ s, f s ≤ 2 * Real.pi := fun s => by
    by_contra hs
    obtain ⟨k, hk⟩ := hint s
    have hk2 : (2 : ℤ) ≤ k := by
      by_contra h
      have : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
      nlinarith [Real.pi_pos]
    have hk3 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    obtain ⟨t, -, ht⟩ : 3 * Real.pi ∈ f '' Set.uIcc 0 s :=
      intermediate_value_uIcc hcont.continuousOn
        (Set.mem_uIcc.2 (.inl ⟨by rw [hf0]; linarith [Real.pi_pos],
          by rw [hk]; nlinarith [Real.pi_pos]⟩))
    obtain ⟨l, hl⟩ := hint t
    have : (2 * l : ℝ) = 3 := by nlinarith [Real.pi_pos, ht, hl]
    have : 2 * l = 3 := by exact_mod_cast this
    omega
  have h1 : g 1 0 = 2 * Real.pi := by simpa [f] using hf0
  have a := hconst 1
  have b := hconst (-1)
  have hsq : 1 < √((1 : ℝ) + 1 ^ 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
  simp only [f, h1, neg_sq] at a b
  nlinarith [Real.pi_pos, hsq]

end

end Hyperboloid
