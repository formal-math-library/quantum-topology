import Canon.AlgebraicTopology.SingularHomology.RealChainComplex
import Canon.AlgebraicTopology.SingularHomology.ChainsOver.Sanity
import Canon.AlgebraicTopology.SingularHomology.GromovNorm.Sanity
import Canon.Lemmas.SingularHomology.ChainModule
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Tests for the real singular chain complex

* The terms and the differential: the singular simplices are a basis in each degree, the
  differential is the singular boundary map, given on a simplex by the alternating sum of its
  faces, and the complex is the complex of singular chains with coefficients in a commutative
  ring, taken at the ring `ℝ`.
* Values: constant simplices, the complexes of a one-point space and of the empty space, the unit
  path of the real line, and the loops of the circle.
* Exactness and homology: the complex of a point is exact in degree `1` and not in degree `0`,
  where its homology is a line; the complex of the circle is not exact in degree `1`, where the
  loop winding `i ≠ 0` times is a cycle and not a boundary.
* Comparison with Mathlib: the complex is isomorphic to Mathlib's singular chain complex with
  coefficients in the real line, the chain of a simplex going to the generator that the simplex
  indexes, and its homology is Mathlib's singular homology with these coefficients.
-/

namespace TopCat

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

/-! ### Terms and differential -/

section Terms

variable (X : TopCat.{u})

/-- The degree-`n` term of the complex is the space of real singular `n`-chains. -/
theorem realSingularChainComplex_X (n : ℕ) :
    X.realSingularChainComplex.X n = ModuleCat.of ℝ (X.RealSingularChain n) :=
  rfl

/-- The degree-`n` term of the complex has a basis indexed by the continuous maps `Δⁿ → X`, the
singular `n`-simplices of `X`. -/
def realSingularChainComplexBasis (n : ℕ) :
    Module.Basis C(stdSimplex ℝ (Fin (n + 1)), X) ℝ (X.realSingularChainComplex.X n) :=
  X.singularBasis n

/-- The basis vector of a singular simplex is the chain with coefficient `1` at that simplex and
`0` at every other one. -/
theorem realSingularChainComplexBasis_apply {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    X.realSingularChainComplexBasis n σ = X.realChainOf σ :=
  X.singularBasis_apply σ

/-- The differential from degree `n + 1` to degree `n` is the singular boundary map. -/
theorem realSingularChainComplex_d (n : ℕ) :
    (X.realSingularChainComplex.d (n + 1) n).hom = X.realSingularBoundary n :=
  congrArg ModuleCat.Hom.hom (ChainComplex.of_d (fun k => ModuleCat.of ℝ (X.RealSingularChain k))
    (fun k => ModuleCat.ofHom (X.realSingularBoundary k)) n)

/-- The differential of a singular simplex `σ : Δⁿ⁺¹ → X` is the alternating sum of its faces:
`dσ = ∑ᵢ (-1)ⁱ σ|[v₀, …, v̂ᵢ, …, vₙ₊₁]`. -/
theorem realSingularChainComplex_d_realChainOf {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    (X.realSingularChainComplex.d (n + 1) n).hom (X.realChainOf σ) =
      ∑ i : Fin (n + 2), ((-1 : ℝ) ^ (i : ℕ)) • X.realChainOf (σ.comp (stdFace i)) := by
  rw [realSingularChainComplex_d]
  exact X.realSingularBoundary_realChainOf σ

/-- The differential of a singular `1`-simplex is its end point minus its starting point. -/
theorem realSingularChainComplex_d_realChainOf_one (σ : C(stdSimplex ℝ (Fin 2), X)) :
    (X.realSingularChainComplex.d 1 0).hom (X.realChainOf σ) =
      X.realChainOf (σ.comp (stdFace 0)) - X.realChainOf (σ.comp (stdFace 1)) := by
  rw [realSingularChainComplex_d]
  exact X.realSingularBoundary_realChainOf_one σ

/-- The differential squares to zero: the boundary of a boundary vanishes. -/
theorem realSingularChainComplex_d_d (n : ℕ) (c : X.realSingularChainComplex.X (n + 2)) :
    (X.realSingularChainComplex.d (n + 1) n).hom
      ((X.realSingularChainComplex.d (n + 2) (n + 1)).hom c) = 0 :=
  congrArg (fun f => f.hom c) (X.realSingularChainComplex.d_comp_d (n + 2) (n + 1) n)

/-- The singular boundary map of real chains is the boundary of the singular chains with
coefficients in a commutative ring, taken at the ring `ℝ`. -/
theorem realSingularBoundary_eq_bd (n : ℕ) :
    X.realSingularBoundary n = ChainsOverSanity.bd ℝ X n := by
  refine Finsupp.lhom_ext fun σ r => ?_
  rw [ChainsOverSanity.bd_single, realSingularBoundary, Finsupp.linearCombination_single,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm]

/-- The real singular chain complex is the complex of singular chains with coefficients in a
commutative ring, taken at the ring `ℝ`: the same terms and the same differentials. -/
theorem realSingularChainComplex_eq_singularChainComplexOver :
    X.realSingularChainComplex = (singularChainComplexOver ℝ).obj X := by
  have hX : X.realSingularChainComplex.X = ((singularChainComplexOver ℝ).obj X).X := rfl
  refine HomologicalComplex.ext hX ?_
  rintro i j rfl
  have hd : X.realSingularChainComplex.d (j + 1) j =
      ((singularChainComplexOver ℝ).obj X).d (j + 1) j :=
    ModuleCat.hom_ext ((X.realSingularChainComplex_d j).trans (X.realSingularBoundary_eq_bd j))
  exact (Category.comp_id _).trans (hd.trans (Category.id_comp _).symm)

end Terms

/-! ### Values -/

section Values

variable (X : TopCat.{u})

/-- Value. Both faces of a constant `1`-simplex are the constant `0`-simplex, so its differential
is zero. -/
theorem realSingularChainComplex_d_constantSimplex_one (x : X) :
    (X.realSingularChainComplex.d 1 0).hom (X.realChainOf (constantSimplex x 1)) = 0 := by
  rw [realSingularChainComplex_d]
  exact (mem_realSingularCycles_succ _).1 (constantSimplex_one_mem_realSingularCycles x)

/-- Value. The three faces of a constant `2`-simplex are the constant `1`-simplex, with signs
`+ - +`: its differential is the constant `1`-simplex. -/
theorem realSingularChainComplex_d_constantSimplex_two (x : X) :
    (X.realSingularChainComplex.d 2 1).hom (X.realChainOf (constantSimplex x 2)) =
      X.realChainOf (constantSimplex x 1) := by
  rw [realSingularChainComplex_d]
  exact X.realSingularBoundary_constantSimplex_two x

/-- Value. The complex of a one-point space is a line in every degree: the constant simplex is
the only singular simplex of its degree. -/
theorem finrank_realSingularChainComplex_punit (n : ℕ) :
    Module.finrank ℝ ((TopCat.of PUnit.{u + 1}).realSingularChainComplex.X n) = 1 :=
  finrank_realSingularChain_punit n

/-- Value. For a one-point space the differential from degree `1` to degree `0` is zero. -/
theorem realSingularChainComplex_punit_d_one_zero :
    (TopCat.of PUnit.{u + 1}).realSingularChainComplex.d 1 0 = 0 := by
  refine ModuleCat.hom_ext ?_
  rw [realSingularChainComplex_d]
  refine LinearMap.ext fun c => ?_
  obtain ⟨a, rfl⟩ := exists_eq_smul_constantSimplex_punit 1 c
  rw [map_smul, (mem_realSingularCycles_succ _).1 (constantSimplex_one_mem_realSingularCycles _),
    smul_zero]
  rfl

/-- Value. For a one-point space the differential from degree `2` to degree `1` is not zero. -/
theorem realSingularChainComplex_punit_d_two_one_ne_zero :
    (TopCat.of PUnit.{u + 1}).realSingularChainComplex.d 2 1 ≠ 0 := fun h => by
  have h1 := realSingularChainComplex_d_constantSimplex_two (TopCat.of PUnit.{u + 1}) PUnit.unit
  rw [h] at h1
  exact one_ne_zero (α := ℝ) (Finsupp.single_eq_zero.1 h1.symm)

/-- Value. The empty space has no singular simplices: every term of its complex is zero. -/
theorem subsingleton_realSingularChainComplex_pempty (n : ℕ) :
    Subsingleton ((TopCat.of PEmpty.{u + 1}).realSingularChainComplex.X n) :=
  ⟨fun c d => (realSingularChain_pempty n c).trans (realSingularChain_pempty n d).symm⟩

/-- Value. In the complex of the real line the differential of the unit path, which runs from
`0` to `1`, is the point `1` minus the point `0`. -/
theorem realSingularChainComplex_d_unitPathSimplex :
    ((TopCat.of ℝ).realSingularChainComplex.d 1 0).hom
        ((TopCat.of ℝ).realChainOf unitPathSimplex) =
      (TopCat.of ℝ).realChainOf (constantSimplex (X := TopCat.of ℝ) (1 : ℝ) 0) -
        (TopCat.of ℝ).realChainOf (constantSimplex (X := TopCat.of ℝ) (0 : ℝ) 0) := by
  rw [realSingularChainComplex_d]
  exact realSingularBoundary_unitPathSimplex

/-- Non-example. The unit path of the real line is not a cycle of the complex. -/
theorem realSingularChainComplex_d_unitPathSimplex_ne_zero :
    ((TopCat.of ℝ).realSingularChainComplex.d 1 0).hom
        ((TopCat.of ℝ).realChainOf unitPathSimplex) ≠ 0 := by
  rw [realSingularChainComplex_d]
  exact realSingularBoundary_unitPathSimplex_ne_zero

/-- Example. The chains `z_i` of the loops `σ_i` winding `i` times around the circle are cycles
of degree `1` of the complex of the circle. -/
theorem realSingularChainComplex_d_circleLoopSimplex (i : ℤ) :
    ((TopCat.of Circle).realSingularChainComplex.d 1 0).hom
        ((TopCat.of Circle).realChainOf (circleLoopSimplex i)) = 0 := by
  rw [realSingularChainComplex_d]
  exact realSingularBoundary_circleLoopSimplex i

/-- Example. The chains `z_i` of the loops of the circle are linearly independent in the
degree-`1` term of the complex of the circle, which is therefore not finite-dimensional. -/
theorem linearIndependent_circleLoopSimplex_realSingularChainComplex :
    LinearIndependent ℝ fun i : ℤ =>
      ((TopCat.of Circle).realChainOf (circleLoopSimplex i) :
        (TopCat.of Circle).realSingularChainComplex.X 1) :=
  linearIndependent_realChainOf_circleLoopSimplex

end Values

/-! ### Exactness and homology -/

section Exactness

variable (X : TopCat.{u})

/-- Value. The complex of a one-point space is exact in degree `1`: every `1`-chain is a multiple
of the constant `1`-simplex, the differential of the constant `2`-simplex. -/
theorem exactAt_one_realSingularChainComplex_punit :
    (TopCat.of PUnit.{u + 1}).realSingularChainComplex.ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro c _
  obtain ⟨a, rfl⟩ := exists_eq_smul_constantSimplex_punit 1 c
  exact ⟨a • (TopCat.of PUnit.{u + 1}).realChainOf
    (constantSimplex (X := TopCat.of PUnit.{u + 1}) PUnit.unit 2),
    (LinearMap.map_smul _ a _).trans (congrArg (a • ·)
      (realSingularChainComplex_d_constantSimplex_two (TopCat.of PUnit.{u + 1}) PUnit.unit))⟩

/-- Non-example. The complex of a non-empty space is not exact in degree `0`: the sum of the
coefficients of a `0`-chain is `1` on a point and `0` on the differential of a `1`-chain. -/
theorem not_exactAt_zero_realSingularChainComplex [Nonempty X] :
    ¬ X.realSingularChainComplex.ExactAt 0 := by
  rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have hzero : (X.realSingularChainComplex.d 0 0).hom (X.realChainOf (constantSimplex x 0)) =
      0 := by
    rw [X.realSingularChainComplex.shape 0 0 (by simp)]
    rfl
  obtain ⟨b, hb⟩ := h (LinearMap.mem_ker.2 hzero)
  have hb' : X.realSingularBoundary 0 b = X.realChainOf (constantSimplex x 0) :=
    (LinearMap.congr_fun (X.realSingularChainComplex_d 0) b).symm.trans hb
  have h0 := realAugmentation_realSingularBoundary b
  rw [hb', realAugmentation_realChainOf] at h0
  exact one_ne_zero h0

/-- Non-example. The complex of the circle is not exact in degree `1`: the chain `z_1` of the
loop going once around the circle is a cycle, and it is not the differential of a `2`-chain,
since it sweeps the angle `2π` while the differential of a `2`-chain sweeps the angle `0`. -/
theorem not_exactAt_one_realSingularChainComplex_circle :
    ¬ (TopCat.of Circle).realSingularChainComplex.ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_ker_sub_range]
  intro h
  obtain ⟨b, hb⟩ := h (LinearMap.mem_ker.2 (realSingularChainComplex_d_circleLoopSimplex 1))
  have hb' : (TopCat.of Circle).realSingularBoundary 1 b =
      (TopCat.of Circle).realChainOf (circleLoopSimplex 1) :=
    (LinearMap.congr_fun ((TopCat.of Circle).realSingularChainComplex_d 1) b).symm.trans hb
  have h0 := sweptAngleFunctional_realSingularBoundary b
  rw [hb', sweptAngleFunctional_realChainOf, sweptAngle_circleLoopSimplex] at h0
  have hpi := Real.pi_pos
  norm_num at h0

/-- Non-example. For `i ≠ 0` the chain `z_i` of the loop winding `i` times around the circle is
not the differential of a `2`-chain: it sweeps the angle `2πi`, and the differential of a
`2`-chain sweeps the angle `0`. -/
theorem realChainOf_circleLoopSimplex_notMem_range_realSingularChainComplex_d {i : ℤ}
    (hi : i ≠ 0) :
    (TopCat.of Circle).realChainOf (circleLoopSimplex i) ∉
      LinearMap.range ((TopCat.of Circle).realSingularChainComplex.d 2 1).hom := by
  rintro ⟨b, hb⟩
  have hb' : (TopCat.of Circle).realSingularBoundary 1 b =
      (TopCat.of Circle).realChainOf (circleLoopSimplex i) :=
    (LinearMap.congr_fun ((TopCat.of Circle).realSingularChainComplex_d 1) b).symm.trans hb
  have h0 := sweptAngleFunctional_realSingularBoundary b
  rw [hb', sweptAngleFunctional_realChainOf, sweptAngle_circleLoopSimplex] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact (mul_pos two_pos Real.pi_pos).ne' h
  · exact Int.cast_ne_zero.2 hi h

/-- Value. The homology in degree `0` of the complex of a one-point space is a line. -/
theorem finrank_homology_zero_realSingularChainComplex_punit :
    Module.finrank ℝ ((TopCat.of PUnit.{u + 1}).realSingularChainComplex.homology 0) = 1 := by
  have e : (TopCat.of PUnit.{u + 1}).realSingularChainComplex.homology 0 ≅
      (TopCat.of PUnit.{u + 1}).realSingularChainComplex.X 0 :=
    ((TopCat.of PUnit.{u + 1}).realSingularChainComplex.isoHomologyπ 1 0 (by simp)
      realSingularChainComplex_punit_d_one_zero).symm ≪≫
      (TopCat.of PUnit.{u + 1}).realSingularChainComplex.iCyclesIso 0 0 (by simp)
        ((TopCat.of PUnit.{u + 1}).realSingularChainComplex.shape 0 0 (by simp))
  rw [e.toLinearEquiv.finrank_eq]
  exact finrank_realSingularChainComplex_punit 0

/-- Value. The homology in degree `1` of the complex of a one-point space is zero. -/
theorem isZero_homology_one_realSingularChainComplex_punit :
    Limits.IsZero ((TopCat.of PUnit.{u + 1}).realSingularChainComplex.homology 1) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ 1).1
    exactAt_one_realSingularChainComplex_punit

/-- Non-example. The homology in degree `1` of the complex of the circle is not zero. -/
theorem not_isZero_homology_one_realSingularChainComplex_circle :
    ¬ Limits.IsZero ((TopCat.of Circle).realSingularChainComplex.homology 1) := fun h =>
  not_exactAt_one_realSingularChainComplex_circle
    ((HomologicalComplex.exactAt_iff_isZero_homology _ 1).2 h)

/-- Value. Every term of the complex of the empty space is zero, so the complex is exact in
every degree. -/
theorem exactAt_realSingularChainComplex_pempty (n : ℕ) :
    (TopCat.of PEmpty.{u + 1}).realSingularChainComplex.ExactAt n :=
  haveI := subsingleton_realSingularChainComplex_pempty.{u} n
  HomologicalComplex.ExactAt.of_isZero (ModuleCat.isZero_of_subsingleton _)

end Exactness

/-! ### Comparison with Mathlib's singular chain complex -/

section Mathlib

variable (X : TopCat.{u})

/-- Under the identification of the chains of Mathlib's singular chain complex with the finitely
supported functions on the singular simplices, the function with the single value `1` at a
simplex corresponds to the generator indexed by that simplex. -/
theorem singularChainLinearEquivFinsupp_symm_single {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) :
    (singularChainLinearEquivFinsupp ℝ X n).symm (Finsupp.single σ 1) =
      singularSimplexChain ℝ σ :=
  (LinearEquiv.symm_apply_eq _).2 (singularChainLinearEquivFinsupp_singularSimplexChain ℝ σ).symm

/-- The singular boundary of the chain of a simplex of the singular simplicial set is the
alternating sum of the chains of its faces. -/
theorem realSingularBoundary_single {n : ℕ} (σ : (toSSet.obj X) _⦋n + 1⦌) :
    X.realSingularBoundary n (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single ((toSSet.obj X).δ i σ) (1 : ℝ) := by
  simp only [realSingularBoundary, Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> simp [hi.neg_one_pow]

/-- The real singular chain complex is Mathlib's singular chain complex of `X` with coefficients
in the real line: in each degree the chains of Mathlib's complex, a coproduct of copies of `ℝ`
indexed by the singular simplices, are identified with the finitely supported real functions on
the singular simplices, and the identifications commute with the differentials. -/
def realSingularChainComplexIso :
    X.realSingularChainComplex ≅
      ((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (singularChainLinearEquivFinsupp ℝ X n).symm.toModuleIso) (by
      rintro i j rfl
      refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_)
      have h1 : (singularChainLinearEquivFinsupp ℝ X j).symm
          (X.realSingularBoundary j (Finsupp.single σ 1)) =
          ∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) •
            singularSimplexChain ℝ ((toSSet.obj X).δ i σ) := by
        rw [X.realSingularBoundary_single σ, map_sum]
        exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans
          (congrArg _ (singularChainLinearEquivFinsupp_symm_single X _))
      have h2 := (congrArg _ (singularChainLinearEquivFinsupp_symm_single X σ)).trans
        (d_singularSimplexChain ℝ (X := X) σ)
      have h3 := congrArg (fun f => (singularChainLinearEquivFinsupp ℝ X j).symm
        (f (Finsupp.single σ 1))) (X.realSingularChainComplex_d j)
      exact h2.trans (h1.symm.trans h3.symm))

/-- The comparison with Mathlib's singular chain complex sends the chain of a singular simplex
`σ : Δⁿ → X` to the generator of Mathlib's chains indexed by `σ`. -/
theorem realSingularChainComplexIso_hom_f_realChainOf {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) :
    (X.realSingularChainComplexIso.hom.f n).hom (X.realChainOf σ) =
      singularSimplexChain ℝ ((X.toSSetObjEquiv (op ⦋n⦌)).symm σ) :=
  singularChainLinearEquivFinsupp_symm_single X _

/-- The homology of the real singular chain complex is Mathlib's singular homology of `X` with
coefficients in the real line. -/
def realSingularChainComplexHomologyIso (n : ℕ) :
    X.realSingularChainComplex.homology n ≅
      ((singularHomologyFunctor (ModuleCat.{u} ℝ) n).obj (ModuleCat.of ℝ (ULift.{u} ℝ))).obj X :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} ℝ) (ComplexShape.down ℕ) n).mapIso
    X.realSingularChainComplexIso

end Mathlib

end

end TopCat
