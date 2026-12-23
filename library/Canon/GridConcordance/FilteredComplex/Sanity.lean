/-
Tests for filtered complexes over the field with two elements.
-/
import Canon.FloerAnalysis.FilteredHomotopy
import Canon.Grid.FilteredModTwo
import Canon.Grid.FilteredQuasiIsoModTwo
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.Filtration.NonzeroLevel
import Canon.Lemmas.GradedModule.Cokernel
import Canon.Lemmas.GradedModule.Internal
import Canon.Lemmas.Grid.Concordance.TopClass
import Canon.Lemmas.Grid.FilteredQuasiIso
import Canon.Lemmas.GridConcordance.Algebra.AdaptedBasis
import Canon.Lemmas.GridConcordance.Algebra.DualHomology
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Algebra.FilteredModel
import Canon.Lemmas.GridConcordance.Algebra.LeastLevel
import Canon.Lemmas.GridConcordance.Algebra.TensorEquivalence
import Canon.Lemmas.GridConcordance.EulerCharacteristic.Model
import Canon.Lemmas.GridConcordance.Algebra.PointComplex
import Canon.Lemmas.GridConcordance.Hat.FiniteModel
import Canon.Lemmas.GridConcordance.Mirror.TildeFiltered
import Canon.Lemmas.GridConcordance.Mirror.WPower
import Canon.Grid.FilteredModTwo.Sanity
import Canon.Lemmas.LinearAlgebra.BasisFiber
import Canon.Models.GridConcordance.IntervalComplex
import Canon.Models.GridConcordance.TrefoilComplex
import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Tests for filtered complexes over the field with two elements

* The models of the trefoil and of the figure eight knot have the Alexander polynomials as Euler
  characteristics; the Euler characteristic multiplies over tensor products and is inverted by
  the dual.
* Gradings, levels and differentials of tensor products and duals are computed; the levels of the
  dual are the annihilators of those of the complex.
* The least level with a class that is not a boundary is `1` for the trefoil, `-1` for its dual
  `2` for its square and `0` for its product with the dual; the trefoil is not filtered homotopy
  equivalent to its dual, and one generator in `(0, 0)` is a unit for the tensor product.
* Filtered homotopy equivalence is an equivalence relation on filtered chain complexes that sees
  gradings, levels and differentials, and holds of no data that fail a law of such a complex;
  forgetting the gradings gives the ungraded relation of the library; it gives filtered
  quasi-isomorphisms and keeps the least level with a class.
* The laws exclude differentials that raise the level, that have another degree or that do not
  square to zero; the filtration increases, is exhaustive and is bounded below.
* Tensor products respect equivalence and are associative; every complex is equivalent to a
  reduced one; the Euler characteristic is that of the homology of the associated graded complex;
  the dual has in degree `-e` the Betti number of the complex in degree `e`.
* A filtered complex is a finitely generated filtered complex over the polynomial ring in no
  variables, and every finite-dimensional graded filtered complex over two elements is one.
* The source's complexes give examples: setting the variables to zero in a free finitely generated
  filtered complex over a polynomial ring gives one; for the grid complex `C⁻(G)` it is the tilde
  complex, and every `Ĉ(G)` of a knot is equivalent to one.  Modulo any power of the ideal of the
  variables one gets a filtered complex on which the variables act.
* Complexes over a polynomial ring that are equivalent in the sense of
  `FloerAnalysis.FilteredHomotopyEquivalent` are so over the constants, also modulo the powers of
  the ideal of the variables; the two relations agree where the variables act by zero.
-/

namespace GridConcordance.TensorDualTest

open LaurentPolynomial

/-- The trefoil's model has the Alexander polynomial `T - 1 + T⁻¹` as Euler characteristic. -/
theorem eulerCharacteristic_trefoil :
    trefoilComplex.eulerCharacteristic = T 1 - 1 + T (-1) := by
  refine (finsum_eq_sum_of_fintype (α := Fin 3) _).trans ?_
  rw [Fin.sum_univ_three]
  simp [Int.negOnePow_def, sub_eq_add_neg]

/-- The figure eight's model has `-T + 3 - T⁻¹`. -/
theorem eulerCharacteristic_figureEight :
    figureEightComplex.eulerCharacteristic = -T 1 + 3 - T (-1) := by
  refine (finsum_eq_sum_of_fintype (α := Fin 5) _).trans ?_
  rw [Fin.sum_univ_five]
  simp [Int.negOnePow_def, T_zero]
  ring

/-- An interval within one level has Euler characteristic `0`. -/
theorem eulerCharacteristic_interval_self (m a : ℤ) :
    (intervalComplex m a a le_rfl).eulerCharacteristic = 0 := by
  refine (finsum_eq_sum_of_fintype (α := Fin 2) _).trans ?_
  rw [Fin.sum_univ_two]
  simp [Int.negOnePow_succ]

/-- An interval from level `a` in grading `1` to level `b` in grading `0` counts `T^b - T^a`. -/
theorem eulerCharacteristic_interval (a b : ℤ) (h : b ≤ a) :
    (intervalComplex 0 a b h).eulerCharacteristic = T b - T a := by
  refine (finsum_eq_sum_of_fintype (α := Fin 2) _).trans ?_
  rw [Fin.sum_univ_two]
  simp [Int.negOnePow_def]
  ring

/-- The Euler characteristic of a tensor product is the product of those of the factors. -/
theorem eulerCharacteristic_tensor (C C' : FilteredComplex) :
    (C.tensor C').eulerCharacteristic = C.eulerCharacteristic * C'.eulerCharacteristic := by
  classical
  have := Fintype.ofFinite C.Generator
  have := Fintype.ofFinite C'.Generator
  refine (finsum_eq_sum_of_fintype (α := C.Generator × C'.Generator) _).trans ?_
  rw [FilteredComplex.eulerCharacteristic, FilteredComplex.eulerCharacteristic,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [FilteredComplex.tensor, Int.negOnePow_add, Units.val_mul, T_add]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The Euler characteristic of the dual is that of the complex with `T` inverted. -/
theorem eulerCharacteristic_dual (C : FilteredComplex) :
    C.dual.eulerCharacteristic = invert C.eulerCharacteristic := by
  classical
  have := Fintype.ofFinite C.Generator
  refine (finsum_eq_sum_of_fintype (α := C.Generator) _).trans ?_
  rw [FilteredComplex.eulerCharacteristic, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [FilteredComplex.dual, map_zsmul, invert_T, Int.negOnePow_neg]

/-- Maslov gradings add over a tensor product. -/
theorem maslov_trefoil_tensor (i j : Fin 3) :
    (trefoilComplex.tensor trefoilComplex).maslov (i, j) = -(i : ℤ) - j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Levels add over a tensor product: the square of the trefoil fills the levels `-2` to `2`. -/
theorem level_trefoil_tensor (i j : Fin 3) :
    (trefoilComplex.tensor trefoilComplex).level (i, j) = 2 - (i : ℤ) - j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The product of members of two levels lies in the level of the sum. -/
theorem single_mem_filtration_tensor {C C' : FilteredComplex} {k l : ℤ} {x : C.Generator}
    {y : C'.Generator} (hx : Finsupp.single x 1 ∈ C.filtration k)
    (hy : Finsupp.single y 1 ∈ C'.filtration l) :
    Finsupp.single ((x, y) : C.Generator × C'.Generator) (1 : ZMod 2) ∈
      (C.tensor C').filtration (k + l) := by
  refine Finsupp.single_mem_supported (R := ZMod 2) 1 ?_
  have hx' : C.level x ≤ k := hx (by simp)
  have hy' : C'.level y ≤ l := hy (by simp)
  exact add_le_add hx' hy'

/-- The differential of a pair is the sum of the differentials in the two places: on the
middle generators of two trefoils both terms occur. -/
theorem d_trefoil_tensor_middle :
    (trefoilComplex.tensor trefoilComplex).d (Finsupp.single ((1, 1) : Fin 3 × Fin 3) 1) =
      Finsupp.single ((2, 1) : Fin 3 × Fin 3) 1 + Finsupp.single ((1, 2) : Fin 3 × Fin 3) 1 := by
  refine (FilteredComplex.tensorD_single trefoilComplex trefoilComplex
    (((1, 1) : Fin 3 × Fin 3))).trans ?_
  simp [trefoilD_single]
  rfl

/-- Exchanging the factors carries the differential, gradings and levels of `C ⊗ C'` to those of
`C' ⊗ C`. -/
theorem tensor_comm (C C' : FilteredComplex) (p : C.Generator × C'.Generator) :
    (C'.tensor C).maslov p.swap = (C.tensor C').maslov p ∧
      (C'.tensor C).level p.swap = (C.tensor C').level p ∧
      Finsupp.mapDomain Prod.swap ((C.tensor C').d (Finsupp.single p 1)) =
        (C'.tensor C).d (Finsupp.single p.swap 1) := by
  refine ⟨add_comm _ _, add_comm _ _, ?_⟩
  refine (congrArg (Finsupp.mapDomain Prod.swap)
    (FilteredComplex.tensorD_single C C' p)).trans ?_
  refine Eq.trans ?_ (FilteredComplex.tensorD_single C' C p.swap).symm
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp]
  exact add_comm _ _

/-- The dual negates gradings and levels. -/
theorem maslov_level_dual_trefoil (i : Fin 3) :
    trefoilComplex.dual.maslov i = (i : ℤ) ∧ trefoilComplex.dual.level i = (i : ℤ) - 1 := by
  fin_cases i <;> exact ⟨rfl, rfl⟩

/-- The differential of the dual has the transposed matrix. -/
theorem d_dual_single_apply (C : FilteredComplex) (x y : C.Generator) :
    (C.dualD (Finsupp.single y 1)) x = C.d (Finsupp.single x 1) y :=
  (C.dualD_apply _ x).trans ((Finsupp.sum_single_index (by simp)).trans (one_mul _))

/-- In the dual of the trefoil's model the arrow points from `2` to `1`. -/
theorem d_dual_trefoil :
    trefoilComplex.dual.d (Finsupp.single (2 : Fin 3) 1) = Finsupp.single (1 : Fin 3) 1 := by
  refine Finsupp.ext fun (i : Fin 3) => ?_
  change _ = (Finsupp.single (1 : Fin 3) (1 : ZMod 2) : Fin 3 →₀ ZMod 2) i
  refine (d_dual_single_apply trefoilComplex i (2 : Fin 3)).trans ?_
  fin_cases i <;> simp [trefoilD_single]

/-- The value of a functional, given by its coefficients on the dual generators, on a chain. -/
noncomputable def pairing {X : Type} (φ v : X →₀ ZMod 2) : ZMod 2 :=
  v.sum fun x a => φ x * a

/-- The differential of the dual is the adjoint of the differential. -/
theorem pairing_dual_d (C : FilteredComplex) (φ v : C.Generator →₀ ZMod 2) :
    pairing (C.dual.d φ) v = pairing φ (C.d v) := by
  change pairing (C.dualD φ) v = pairing φ (C.d v)
  induction v using Finsupp.induction_linear with
  | zero => simp [pairing]
  | add v w hv hw =>
    simp only [pairing, map_add] at hv hw ⊢
    rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add]), hv, hw,
      Finsupp.sum_add_index' (by simp) (by simp [mul_add])]
  | single x a =>
    have := Fintype.ofFinite C.Generator
    simp only [pairing]
    rw [Finsupp.sum_single_index (by simp), C.dualD_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp), ← mul_one a, ← smul_eq_mul (a := a),
      ← Finsupp.smul_single, map_smul, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finsupp.smul_apply, smul_eq_mul, mul_one]
    ring

/-- Level `m` of the dual consists of the functionals that vanish on level `-m - 1`. -/
theorem mem_filtration_dual_iff (C : FilteredComplex) (m : ℤ) (φ : C.Generator →₀ ZMod 2) :
    φ ∈ C.dual.filtration m ↔ ∀ v ∈ C.filtration (-m - 1), pairing φ v = 0 := by
  constructor
  · intro hφ v hv
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : C.level x ≤ -m - 1 := hv hx
    have : φ x = 0 := by
      by_contra h
      have h' : -C.level x ≤ m := hφ (Finsupp.mem_support_iff.2 h)
      omega
    simp [this]
  · intro h x hx
    change -C.level x ≤ m
    by_contra hlt
    refine Finsupp.mem_support_iff.1 hx ?_
    have := h (Finsupp.single x 1)
      (Finsupp.single_mem_supported (R := ZMod 2) 1 (show C.level x ≤ -m - 1 by omega))
    exact (mul_one _).symm.trans ((Finsupp.sum_single_index (h := fun y a => φ y * a)
      (by simp)).symm.trans this)

/-- The dual of the dual is the complex. -/
theorem dual_dual (C : FilteredComplex) :
    C.dual.dual.maslov = C.maslov ∧ C.dual.dual.level = C.level ∧ C.dual.dual.d = C.d := by
  refine ⟨funext fun x => neg_neg _, funext fun x => neg_neg _, ?_⟩
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring (Finsupp.ext fun x => ?_)
  exact (d_dual_single_apply C.dual x y).trans (d_dual_single_apply C y x)

/-- The filtration of a complex increases. -/
theorem monotone_filtration (C : FilteredComplex) : Monotone C.filtration :=
  fun _ _ h => Finsupp.supported_mono fun _ hx => le_trans hx h

/-- The differential of the trefoil's model takes the coefficient of `1` to that of `2`. -/
theorem d_trefoil (v : Fin 3 →₀ ZMod 2) :
    trefoilComplex.d v = Finsupp.single (2 : Fin 3) (v 1) :=
  trefoilD_apply v

/-- The least level of the trefoil's model with a class that is not a boundary is `1`. -/
theorem isLeast_trefoil :
    IsLeast {k | _root_.FilteredComplex.inducedFiltration trefoilComplex.d
      trefoilComplex.filtration k ≠ ⊥} 1 := by
  rw [_root_.FilteredComplex.isLeast_inducedFiltration_ne_bot_iff _ (monotone_filtration _)]
  refine ⟨⟨Finsupp.single (0 : Fin 3) 1, ?_, ?_, ?_⟩, ?_⟩
  · exact Finsupp.single_mem_supported (R := ZMod 2) 1 (show (1 : ℤ) ≤ 1 from le_rfl)
  · exact (trefoilD_single 0).trans rfl
  · rintro ⟨v, hv⟩
    have h := DFunLike.congr_fun ((d_trefoil v).symm.trans hv) (0 : Fin 3)
    simp [trefoilComplex] at h
  · intro (v : Fin 3 →₀ ZMod 2) hv hd
    have h0 : v 0 = 0 := Finsupp.notMem_support_iff.1 fun h => absurd (hv h) (by decide)
    have h1 : v 1 = 0 := by
      simpa using DFunLike.congr_fun ((d_trefoil v).symm.trans hd) (2 : Fin 3)
    refine ⟨Finsupp.single (1 : Fin 3) (v 2), (d_trefoil _).trans (Finsupp.ext fun i => ?_)⟩
    fin_cases i <;> simp [h0, h1]

/-- Evaluation of the tensor differential of two trefoils. -/
theorem d_trefoil_tensor (v : Fin 3 × Fin 3 →₀ ZMod 2) :
    trefoilComplex.tensorD trefoilComplex v =
      Finsupp.single ((2, 0) : Fin 3 × Fin 3) (v (1, 0)) +
        Finsupp.single ((0, 2) : Fin 3 × Fin 3) (v (0, 1)) +
        Finsupp.single ((2, 1) : Fin 3 × Fin 3) (v (1, 1)) +
        Finsupp.single ((1, 2) : Fin 3 × Fin 3) (v (1, 1)) +
        Finsupp.single ((2, 2) : Fin 3 × Fin 3) (v (2, 1) + v (1, 2)) := by
  rw [FilteredComplex.tensorD, Finsupp.linearCombination_apply]
  refine (Finsupp.sum_fintype (α := Fin 3 × Fin 3) v _ (by simp)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  simp [trefoilD_single]
  abel

/-- The square of the trefoil has least level `2`: the least levels add. -/
theorem isLeast_trefoil_tensor :
    IsLeast {k | _root_.FilteredComplex.inducedFiltration
      (trefoilComplex.tensor trefoilComplex).d
      (trefoilComplex.tensor trefoilComplex).filtration k ≠ ⊥} 2 := by
  rw [_root_.FilteredComplex.isLeast_inducedFiltration_ne_bot_iff _ (monotone_filtration _)]
  refine ⟨⟨Finsupp.single ((0, 0) : Fin 3 × Fin 3) 1, ?_, ?_, ?_⟩, ?_⟩
  · exact Finsupp.single_mem_supported (R := ZMod 2) 1 (show (1 : ℤ) + 1 ≤ 2 from le_rfl)
  · change trefoilComplex.tensorD trefoilComplex
      (Finsupp.single (0, 0) 1 : Fin 3 × Fin 3 →₀ ZMod 2) = (0 : Fin 3 × Fin 3 →₀ ZMod 2)
    rw [d_trefoil_tensor]
    simp
  · rintro ⟨(v : Fin 3 × Fin 3 →₀ ZMod 2), hv⟩
    have hv' : trefoilComplex.tensorD trefoilComplex v =
        (Finsupp.single (0, 0) 1 : Fin 3 × Fin 3 →₀ ZMod 2) := hv
    have h := DFunLike.congr_fun ((d_trefoil_tensor v).symm.trans hv') (0, 0)
    simp at h
  · intro (v : Fin 3 × Fin 3 →₀ ZMod 2) hv hd
    have hd' : trefoilComplex.tensorD trefoilComplex v = (0 : Fin 3 × Fin 3 →₀ ZMod 2) := hd
    have hz : v (0, 0) = 0 := Finsupp.notMem_support_iff.1 fun h =>
      absurd (show (1 : ℤ) + 1 ≤ 2 - 1 from hv h) (by decide)
    have e (p : Fin 3 × Fin 3) := DFunLike.congr_fun ((d_trefoil_tensor v).symm.trans hd') p
    have ha : v (1, 0) = 0 := by simpa using e (2, 0)
    have hb : v (0, 1) = 0 := by simpa using e (0, 2)
    have hc : v (1, 1) = 0 := by simpa using e (2, 1)
    have hab : v (1, 2) = v (2, 1) := by
      have h : v (2, 1) + v (1, 2) = 0 := by simpa using e (2, 2)
      exact (sub_eq_zero.1 (by rwa [ZModModule.sub_eq_add])).symm
    refine ⟨(Finsupp.single (1, 0) (v (2, 0)) + Finsupp.single (0, 1) (v (0, 2)) +
      Finsupp.single (1, 1) (v (2, 1)) + Finsupp.single (2, 1) (v (2, 2)) :
        Fin 3 × Fin 3 →₀ ZMod 2), ?_⟩
    refine (d_trefoil_tensor _).trans (Finsupp.ext fun (p : Fin 3 × Fin 3) => ?_)
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> simp [hz, ha, hb, hc, hab]

/-- The dual of the trefoil has least level `-1`. -/
theorem isLeast_dual_trefoil :
    IsLeast {k | _root_.FilteredComplex.inducedFiltration trefoilComplex.dual.d
      trefoilComplex.dual.filtration k ≠ ⊥} (-1) := by
  have hd (v : Fin 3 →₀ ZMod 2) :
      trefoilComplex.dualD v = Finsupp.single (1 : Fin 3) (v 2) := by
    refine Finsupp.ext fun (i : Fin 3) => (trefoilComplex.dualD_apply v i).trans ?_
    refine (Finsupp.sum_fintype (α := Fin 3) v _ (by simp)).trans ?_
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [trefoilD_single]
  rw [_root_.FilteredComplex.isLeast_inducedFiltration_ne_bot_iff _ (monotone_filtration _)]
  refine ⟨⟨Finsupp.single (0 : Fin 3) 1, ?_, ?_, ?_⟩, ?_⟩
  · exact Finsupp.single_mem_supported (R := ZMod 2) 1 (show -(1 : ℤ) ≤ -1 from le_rfl)
  · change trefoilComplex.dualD (Finsupp.single 0 1 : Fin 3 →₀ ZMod 2) = (0 : Fin 3 →₀ ZMod 2)
    rw [hd]
    simp
  · rintro ⟨(v : Fin 3 →₀ ZMod 2), hv⟩
    have hv' : trefoilComplex.dualD v = (Finsupp.single 0 1 : Fin 3 →₀ ZMod 2) := hv
    have h := DFunLike.congr_fun ((hd v).symm.trans hv') (0 : Fin 3)
    simp at h
  · intro (v : Fin 3 →₀ ZMod 2) hv hd'
    refine ⟨0, (map_zero _).trans (Finsupp.ext fun (i : Fin 3) => ?_).symm⟩
    refine (Finsupp.notMem_support_iff (f := v)).1 fun h => ?_
    have hi : -(![1, 0, -1] : Fin 3 → ℤ) i ≤ -1 - 1 := hv h
    revert hi
    fin_cases i <;> decide

/-- The trefoil's model is not filtered homotopy equivalent to its dual. -/
theorem not_equivalent_dual_trefoil : ¬ trefoilComplex.Equivalent trefoilComplex.dual := by
  rintro ⟨-, -, f, g, h, h', -, -, -, -, -, hg, -, -, hf, hgd, -, hfg⟩
  obtain ⟨⟨c, hc, hdc, hnot⟩, -⟩ :=
    (_root_.FilteredComplex.isLeast_inducedFiltration_ne_bot_iff _ (monotone_filtration _) _).1
      isLeast_dual_trefoil
  obtain ⟨-, hl⟩ :=
    (_root_.FilteredComplex.isLeast_inducedFiltration_ne_bot_iff _ (monotone_filtration _) _).1
      isLeast_trefoil
  have hgc : trefoilComplex.d (g c) = 0 := by
    rw [show trefoilComplex.d (g c) = g (trefoilComplex.dual.d c) from
      (LinearMap.congr_fun hgd c).symm, hdc, map_zero]
  obtain ⟨w, hw⟩ := hl (g c) (monotone_filtration _ (by norm_num) (hg _ c hc)) hgc
  refine hnot ⟨f w - h' c, ?_⟩
  have h1 : trefoilComplex.dual.d (h' c) + h' (trefoilComplex.dual.d c) = f (g c) - c :=
    LinearMap.congr_fun hfg c
  rw [hdc, map_zero, add_zero] at h1
  rw [map_sub, h1, ← hw, show f (trefoilComplex.d w) = trefoilComplex.dual.d (f w) from
    LinearMap.congr_fun hf w, sub_sub_cancel]

end GridConcordance.TensorDualTest

namespace GridConcordance

namespace FilteredComplexTest

section Homotopy

variable {R A B C ι : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Preorder ι] {gA : ℤ → Submodule R A} {lA : ι → Submodule R A}
  {dA : A →ₗ[R] A} {gB : ℤ → Submodule R B} {lB : ι → Submodule R B} {dB : B →ₗ[R] B}
  {gC : ℤ → Submodule R C} {lC : ι → Submodule R C} {dC : C →ₗ[R] C}

/-- Filtered chain homotopy equivalence is reflexive on filtered chain complexes, symmetric and
transitive. -/
theorem equivalence_laws :
    (FilteredHomotopyEquivalent.IsComplex gA lA dA →
      FilteredHomotopyEquivalent gA lA dA gA lA dA) ∧
      (FilteredHomotopyEquivalent gA lA dA gB lB dB →
        FilteredHomotopyEquivalent gB lB dB gA lA dA) ∧
      (FilteredHomotopyEquivalent gA lA dA gB lB dB →
        FilteredHomotopyEquivalent gB lB dB gC lC dC →
          FilteredHomotopyEquivalent gA lA dA gC lC dC) :=
  ⟨.refl, .symm, .trans⟩

/-- **Property (the laws).** Data that are equivalent to anything form a filtered chain complex:
the module is the direct sum of its pieces, the levels increase, are everything from some index
on and are graded, and the differential keeps the levels, lowers the degree and squares to
zero. -/
theorem laws_of_equivalent (e : FilteredHomotopyEquivalent gA lA dA gB lB dB) :
    (DirectSum.IsInternal gA ∧ Monotone lA ∧ (∃ s₀, ∀ s, s₀ ≤ s → lA s = ⊤) ∧
      (∀ s, lA s ≤ ⨆ j, lA s ⊓ gA j) ∧ (∀ s, ∀ a ∈ lA s, dA a ∈ lA s) ∧
      (∀ j, ∀ a ∈ gA j, dA a ∈ gA (j - 1)) ∧ ∀ a, dA (dA a) = 0) ∧
    (DirectSum.IsInternal gB ∧ Monotone lB ∧ (∃ s₀, ∀ s, s₀ ≤ s → lB s = ⊤) ∧
      (∀ s, lB s ≤ ⨆ j, lB s ⊓ gB j) ∧ (∀ s, ∀ b ∈ lB s, dB b ∈ lB s) ∧
      (∀ j, ∀ b ∈ gB j, dB b ∈ gB (j - 1)) ∧ ∀ b, dB (dB b) = 0) :=
  ⟨⟨e.1.grade_isInternal, e.1.level_mono, e.1.exists_level_eq_top, e.1.level_le_iSup_inf_grade,
      e.1.d_mem_level, e.1.d_mem_grade, LinearMap.congr_fun e.1.d_comp_d⟩,
    e.2.1.grade_isInternal, e.2.1.level_mono, e.2.1.exists_level_eq_top,
    e.2.1.level_le_iSup_inf_grade, e.2.1.d_mem_level, e.2.1.d_mem_grade,
    LinearMap.congr_fun e.2.1.d_comp_d⟩

/-- The whole module in one degree is a grading. -/
theorem isInternal_single (e₀ : ℤ) :
    DirectSum.IsInternal fun e : ℤ => if e = e₀ then (⊤ : Submodule R A) else ⊥ := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
    (eq_top_iff.2 (le_iSup_of_le e₀ (by simp)))
  rcases eq_or_ne i e₀ with rfl | hi
  · simp +contextual
  · simp [hi]

/-- The zero module is a filtered chain complex. -/
theorem isComplex_zero (L : ℤ → Submodule R PUnit) :
    FilteredHomotopyEquivalent.IsComplex (fun _ => (⊥ : Submodule R PUnit)) L 0 := by
  have h : ∀ S T : Submodule R PUnit, S = T := fun S T => Submodule.ext fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true (zero_mem S) (zero_mem T)
  exact ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (fun i => disjoint_bot_left) (h _ _),
    fun _ _ _ => (h _ _).le, ⟨0, fun _ _ => h _ _⟩, fun _ => (h _ _).le,
    fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, LinearMap.zero_comp _⟩

/-- A filtered chain complex with all levels replaced by the whole module is one. -/
theorem isComplex_top (hA : FilteredHomotopyEquivalent.IsComplex gA lA dA) :
    FilteredHomotopyEquivalent.IsComplex gA (fun _ : ℤ => (⊤ : Submodule R A)) dA :=
  ⟨hA.grade_isInternal, fun _ _ _ => le_rfl, ⟨0, fun _ _ => rfl⟩, fun _ => by
    rw [← hA.grade_isInternal.submodule_iSup_eq_top]
    exact iSup_mono fun e =>
      le_inf (le_iSup gA e) le_rfl,
    fun _ _ _ => trivial, hA.d_mem_grade, hA.d_comp_d⟩

/-- One generator of degree `e₀` and level `m₀` is a filtered chain complex. -/
theorem isComplex_point (e₀ m₀ : ℤ) :
    FilteredHomotopyEquivalent.IsComplex (R := R)
      (fun e : ℤ => if e = e₀ then (⊤ : Submodule R R) else ⊥)
      (fun m : ℤ => if m₀ ≤ m then (⊤ : Submodule R R) else ⊥) 0 := by
  refine ⟨isInternal_single e₀, fun s t h => ?_, ⟨m₀, fun s hs => if_pos hs⟩,
    fun s => le_iSup_of_le e₀ (by simp), fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _,
    LinearMap.zero_comp _⟩
  beta_reduce
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · exact bot_le
  · exact le_rfl

/-- An interval `∂ x = y`, with `y` of degree `0` and level `a`, `x` of degree `1` and level
`b ≥ a`, is a filtered chain complex. -/
theorem isComplex_interval (a b : ℤ) (hab : a ≤ b) :
    FilteredHomotopyEquivalent.IsComplex
      (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule R R) else ⊥)
        (if e = 1 then (⊤ : Submodule R R) else ⊥))
      (fun m : ℤ => Submodule.prod (if a ≤ m then (⊤ : Submodule R R) else ⊥)
        (if b ≤ m then (⊤ : Submodule R R) else ⊥))
      ((LinearMap.inl R R R).comp (LinearMap.snd R R R)) := by
  refine ⟨?_, fun s t h => ?_, ⟨b, fun s hs => ?_⟩, fun s v hv => ?_, fun s v hv => ?_,
    fun e v hv => ?_, LinearMap.ext fun v => by simp [Prod.mk_zero_zero]⟩
  · refine GradedModule.isInternal_of_coe_eq (fun e => ?_) (GradedModule.isInternal_prod
      (GradedModule.isInternal_of_coe_eq
        (ℳ' := fun e : ℤ => (if e = 0 then (⊤ : Submodule R R) else ⊥).toAddSubgroup)
        (fun _ => rfl) (isInternal_single 0))
      (GradedModule.isInternal_of_coe_eq
        (ℳ' := fun e : ℤ => (if e = 1 then (⊤ : Submodule R R) else ⊥).toAddSubgroup)
        (fun _ => rfl) (isInternal_single 1)))
    rfl
  · refine Submodule.prod_mono ?_ ?_ <;> split_ifs <;> first | exact bot_le | exact le_rfl | omega
  · simp [hs, hab.trans hs]
  · rw [Submodule.mem_prod] at hv
    have h : v = (v.1, 0) + (0, v.2) := by simp
    rw [h]
    refine add_mem (Submodule.mem_iSup_of_mem 0 ⟨?_, ?_⟩) (Submodule.mem_iSup_of_mem 1 ⟨?_, ?_⟩)
    · exact Submodule.mem_prod.2 ⟨hv.1, zero_mem _⟩
    · simp
    · exact Submodule.mem_prod.2 ⟨zero_mem _, hv.2⟩
    · simp
  · rw [Submodule.mem_prod] at hv ⊢
    by_cases ha : a ≤ s
    · simp [ha]
    · simp_all [show ¬ b ≤ s from fun hb => ha (hab.trans hb)]
  · rw [Submodule.mem_prod] at hv ⊢
    by_cases he : e = 1
    · simp [he]
    · simp_all

/-- Two complexes with one generator, placed in grading `e₀` and level `m₀`, respectively `e₁` and
`m₁`, are equivalent exactly when gradings and levels agree. -/
theorem point_equivalent_iff [Nontrivial R] (e₀ m₀ e₁ m₁ : ℤ) :
    FilteredHomotopyEquivalent (R := R)
        (fun e : ℤ => if e = e₀ then (⊤ : Submodule R R) else ⊥)
        (fun m : ℤ => if m₀ ≤ m then (⊤ : Submodule R R) else ⊥) 0
        (fun e : ℤ => if e = e₁ then (⊤ : Submodule R R) else ⊥)
        (fun m : ℤ => if m₁ ≤ m then (⊤ : Submodule R R) else ⊥) 0 ↔
      e₀ = e₁ ∧ m₀ = m₁ := by
  constructor
  · rintro ⟨-, -, f, g, h, h', hfg, hgg, -, -, hfl, hgl, -, -, -, -, hgf, hfg'⟩
    have h1 : g (f 1) = 1 := sub_eq_zero.1 (by simpa using (LinearMap.congr_fun hgf 1).symm)
    have h2 : f (g 1) = 1 := sub_eq_zero.1 (by simpa using (LinearMap.congr_fun hfg' 1).symm)
    refine ⟨by_contra fun hne => ?_, le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)⟩
    · have h3 := hfg e₀ 1 (by simp)
      simp only [if_neg hne, Submodule.mem_bot] at h3
      simp [h3] at h1
    · have h3 := hgl m₁ 1 (by simp)
      simp only [if_neg hlt.not_ge, Submodule.mem_bot] at h3
      simp [h3] at h2
    · have h3 := hfl m₀ 1 (by simp)
      simp only [if_neg hlt.not_ge, Submodule.mem_bot] at h3
      simp [h3] at h1
  · rintro ⟨rfl, rfl⟩
    exact .refl (isComplex_point e₀ m₀)

/-- An interval, generators `y` of grading `0` and level `a` and `x` of grading `1` and level `b`
with `∂ x = y`, over any ring, is equivalent to zero exactly when `a = b`: for `a < b` the
homotopy would raise the level, and for `b < a` it is no filtered complex, as the differential
raises the level. -/
theorem interval_equivalent_zero_iff [Nontrivial R] (a b : ℤ) :
    FilteredHomotopyEquivalent
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule R R) else ⊥)
          (if e = 1 then (⊤ : Submodule R R) else ⊥))
        (fun m : ℤ => Submodule.prod (if a ≤ m then (⊤ : Submodule R R) else ⊥)
          (if b ≤ m then (⊤ : Submodule R R) else ⊥))
        ((LinearMap.inl R R R).comp (LinearMap.snd R R R))
        (fun _ => (⊥ : Submodule R PUnit)) (fun _ : ℤ => (⊥ : Submodule R PUnit)) 0 ↔
      a = b := by
  constructor
  · rintro ⟨hI, -, f, g, h, h', -, -, -, -, -, -, hl, -, -, -, hgf, -⟩
    refine le_antisymm (by_contra fun hab => ?_) (by_contra fun hab => ?_)
    · have hd := hI.d_mem_level b (0, 1) (Submodule.mem_prod.2 ⟨zero_mem _, by simp⟩)
      simp [Submodule.mem_prod, if_neg hab] at hd
    have h1 := hl a (1, 0) (by simp)
    simp only [Submodule.mem_prod, if_neg hab, Submodule.mem_bot] at h1
    have h2 := congrArg Prod.fst (LinearMap.congr_fun hgf (1, 0))
    have hg : g = 0 := LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    simp [h1.2, hg, Prod.mk_zero_zero] at h2
  · rintro rfl
    refine ⟨isComplex_interval a a le_rfl, isComplex_zero _, 0, 0,
      -((LinearMap.inr R R R).comp (LinearMap.fst R R R)), 0, fun _ _ _ => zero_mem _,
      fun _ _ _ => zero_mem _, fun e v hv => ?_, fun _ _ _ => zero_mem _,
      fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, fun m v hv => ?_,
      fun _ _ _ => zero_mem _, by simp, by simp, ?_, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
    · rw [Submodule.mem_prod] at hv ⊢
      by_cases he : e = 0
      · simp [he]
      · simp_all
    · rw [Submodule.mem_prod] at hv ⊢
      by_cases hm : a ≤ m
      · simp [hm]
      · simp_all
    · refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp

/-- Zero is equivalent to an interval exactly when the interval is equivalent to zero. -/
theorem zero_equivalent_interval_iff [Nontrivial R] (a b : ℤ) :
    FilteredHomotopyEquivalent (fun _ => (⊥ : Submodule R PUnit))
        (fun _ : ℤ => (⊥ : Submodule R PUnit)) 0
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule R R) else ⊥)
          (if e = 1 then (⊤ : Submodule R R) else ⊥))
        (fun m : ℤ => Submodule.prod (if a ≤ m then (⊤ : Submodule R R) else ⊥)
          (if b ≤ m then (⊤ : Submodule R R) else ⊥))
        ((LinearMap.inl R R R).comp (LinearMap.snd R R R)) ↔
      a = b :=
  ⟨fun h => (interval_equivalent_zero_iff a b).1 h.symm,
    fun h => ((interval_equivalent_zero_iff a b).2 h).symm⟩

/-- Non-examples. A differential that keeps the degree, and one that is not of square zero, give
no complex, so data with either is not even equivalent to itself. -/
theorem not_equivalent_self_of_differential [Nontrivial R] :
    ¬ FilteredHomotopyEquivalent
        (fun e : ℤ => if e = 0 then (⊤ : Submodule R (R × R)) else ⊥)
        (fun _ : ℤ => (⊤ : Submodule R (R × R)))
        ((LinearMap.inl R R R).comp (LinearMap.snd R R R))
        (fun e : ℤ => if e = 0 then (⊤ : Submodule R (R × R)) else ⊥)
        (fun _ : ℤ => (⊤ : Submodule R (R × R)))
        ((LinearMap.inl R R R).comp (LinearMap.snd R R R)) ∧
      ¬ FilteredHomotopyEquivalent (fun e : ℤ => if e = 0 then (⊤ : Submodule R R) else ⊥)
        (fun _ : ℤ => (⊤ : Submodule R R)) LinearMap.id
        (fun e : ℤ => if e = 0 then (⊤ : Submodule R R) else ⊥)
        (fun _ : ℤ => (⊤ : Submodule R R)) LinearMap.id := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [Prod.ext_iff] using h.1.d_mem_grade 0 ((0, 1) : R × R) (by simp)
  · simpa using LinearMap.congr_fun h.1.d_comp_d (1 : R)

/-- Non-examples. A point lying in every degree, one lying in none, levels that decrease and
levels that never exhaust the module give no complex, so none is equivalent to itself. -/
theorem not_equivalent_self_of_grading_or_levels [Nontrivial R] :
    ¬ FilteredHomotopyEquivalent (fun _ => (⊤ : Submodule R R))
        (fun _ : ℤ => (⊤ : Submodule R R)) 0 (fun _ => (⊤ : Submodule R R))
        (fun _ : ℤ => (⊤ : Submodule R R)) 0 ∧
      ¬ FilteredHomotopyEquivalent (fun _ => (⊥ : Submodule R R))
        (fun _ : ℤ => (⊤ : Submodule R R)) 0 (fun _ => (⊥ : Submodule R R))
        (fun _ : ℤ => (⊤ : Submodule R R)) 0 ∧
      ¬ FilteredHomotopyEquivalent (fun e : ℤ => if e = 0 then (⊤ : Submodule R R) else ⊥)
        (fun m : ℤ => if m ≤ 0 then (⊤ : Submodule R R) else ⊥) 0
        (fun e : ℤ => if e = 0 then (⊤ : Submodule R R) else ⊥)
        (fun m : ℤ => if m ≤ 0 then (⊤ : Submodule R R) else ⊥) 0 ∧
      ¬ FilteredHomotopyEquivalent (fun e : ℤ => if e = 0 then (⊤ : Submodule R R) else ⊥)
        (fun _ : ℤ => (⊥ : Submodule R R)) 0
        (fun e : ℤ => if e = 0 then (⊤ : Submodule R R) else ⊥)
        (fun _ : ℤ => (⊥ : Submodule R R)) 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := h.1.grade_isInternal.submodule_iSupIndep.pairwiseDisjoint (zero_ne_one : (0 : ℤ) ≠ 1)
    simp [Function.onFun] at h'
  · have h' := h.1.grade_isInternal.submodule_iSup_eq_top
    simp at h'
  · have h' := h.1.level_mono (show (0 : ℤ) ≤ 1 by omega)
    simp at h'
  · obtain ⟨s₀, hs₀⟩ := h.1.exists_level_eq_top
    simpa using hs₀ s₀ le_rfl

/-- Non-example. A differential of degree `-1` that keeps the levels but is not of square zero,
three generators with `x ↦ y ↦ z`, gives no complex. -/
theorem not_equivalent_self_of_square [Nontrivial R] :
    ¬ FilteredHomotopyEquivalent
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule R R) else ⊥)
          (Submodule.prod (if e = 1 then (⊤ : Submodule R R) else ⊥)
            (if e = 2 then (⊤ : Submodule R R) else ⊥)))
        (fun _ : ℤ => (⊤ : Submodule R (R × R × R)))
        ((LinearMap.inl R R (R × R)).comp ((LinearMap.fst R R R).comp (LinearMap.snd R R (R × R))) +
          (LinearMap.inr R R (R × R)).comp ((LinearMap.inl R R R).comp
            ((LinearMap.snd R R R).comp (LinearMap.snd R R (R × R)))))
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule R R) else ⊥)
          (Submodule.prod (if e = 1 then (⊤ : Submodule R R) else ⊥)
            (if e = 2 then (⊤ : Submodule R R) else ⊥)))
        (fun _ : ℤ => (⊤ : Submodule R (R × R × R)))
        ((LinearMap.inl R R (R × R)).comp ((LinearMap.fst R R R).comp (LinearMap.snd R R (R × R))) +
          (LinearMap.inr R R (R × R)).comp ((LinearMap.inl R R R).comp
            ((LinearMap.snd R R R).comp (LinearMap.snd R R (R × R))))) := fun h => by
  simpa using congrArg Prod.fst (LinearMap.congr_fun h.1.d_comp_d ((0, 0, 1) : R × R × R))

/-- Non-example. Levels that are not graded give no complex: the diagonal of two generators of
different degrees alone in the negative levels. -/
theorem not_equivalent_self_of_inhomogeneous [Nontrivial R] :
    ¬ FilteredHomotopyEquivalent
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule R R) else ⊥)
          (if e = 1 then (⊤ : Submodule R R) else ⊥))
        (fun m : ℤ => if 0 ≤ m then ⊤ else Submodule.span R {((1, 1) : R × R)}) 0
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule R R) else ⊥)
          (if e = 1 then (⊤ : Submodule R R) else ⊥))
        (fun m : ℤ => if 0 ≤ m then ⊤ else Submodule.span R {((1, 1) : R × R)}) 0 := fun h => by
  have h1 := h.1.level_le_iSup_inf_grade (-1)
  simp only [show ¬ (0 : ℤ) ≤ -1 by norm_num, if_false] at h1
  have hbot : ∀ e : ℤ, Submodule.span R {((1, 1) : R × R)} ⊓
      Submodule.prod (if e = 0 then (⊤ : Submodule R R) else ⊥)
        (if e = 1 then (⊤ : Submodule R R) else ⊥) = ⊥ := fun e => by
    rw [eq_bot_iff]
    rintro v ⟨hv, he⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rcases eq_or_ne e 0 with rfl | he0 <;> simp_all [Submodule.mem_prod, Prod.ext_iff]
  simp only [hbot, iSup_bot, le_bot_iff, Submodule.span_singleton_eq_bot] at h1
  simpa using congrArg Prod.fst h1

/-- The maps commute with the differentials: two generators with zero differential are not
equivalent to an interval on two generators of the same gradings. -/
theorem not_equivalent_of_differential [Nontrivial R] :
    ¬ FilteredHomotopyEquivalent
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule R R) else ⊥)
          (if e = 1 then (⊤ : Submodule R R) else ⊥))
        (fun _ : ℤ => (⊤ : Submodule R (R × R))) 0
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule R R) else ⊥)
          (if e = 1 then (⊤ : Submodule R R) else ⊥))
        (fun _ : ℤ => (⊤ : Submodule R (R × R)))
        ((LinearMap.inl R R R).comp (LinearMap.snd R R R)) := by
  rintro ⟨-, -, f, g, h, h', hf, -, -, -, -, -, -, -, hfd, -, hgf, -⟩
  have h1 : (f (0, 1)).2 = 0 := by
    simpa [eq_comm] using congrArg Prod.fst (LinearMap.congr_fun hfd (0, 1))
  have h2 : (f (0, 1)).1 = 0 := by
    simpa [Submodule.mem_prod] using (Submodule.mem_prod.1 (hf 1 (0, 1) (by simp))).1
  have h3 : g (f (0, 1)) = (0, 1) :=
    sub_eq_zero.1 (by simpa using (LinearMap.congr_fun hgf (0, 1)).symm)
  rw [show f (0, 1) = 0 from Prod.ext h2 h1, map_zero] at h3
  exact zero_ne_one (congrArg Prod.snd h3)

/-- Forgetting the gradings, an equivalence is one of filtered differential modules, in the sense
of `FilteredComplex.FilteredHomotopyEquiv`; conversely such an equivalence between filtered chain
complexes by maps of degree `0` and homotopies of degree `1` is an equivalence here. -/
theorem iff_ungraded (lA : ℤ → Submodule R A) (lB : ℤ → Submodule R B) :
    FilteredHomotopyEquivalent gA lA dA gB lB dB ↔
      FilteredHomotopyEquivalent.IsComplex gA lA dA ∧
        FilteredHomotopyEquivalent.IsComplex gB lB dB ∧
        ∃ (f : A →ₗ[R] B) (g : B →ₗ[R] A) (k : A →ₗ[R] A) (k' : B →ₗ[R] B),
          ((∀ e, ∀ a ∈ gA e, f a ∈ gB e) ∧ (∀ e, ∀ b ∈ gB e, g b ∈ gA e) ∧
            (∀ e, ∀ a ∈ gA e, k a ∈ gA (e + 1)) ∧ ∀ e, ∀ b ∈ gB e, k' b ∈ gB (e + 1)) ∧
          f ∘ₗ dA = dB ∘ₗ f ∧ g ∘ₗ dB = dA ∘ₗ g ∧
          g ∘ₗ f = LinearMap.id - dA ∘ₗ k - k ∘ₗ dA ∧
          f ∘ₗ g = LinearMap.id - dB ∘ₗ k' - k' ∘ₗ dB ∧
          (∀ n, ∀ x ∈ lA n, f x ∈ lB n) ∧ (∀ n, ∀ x ∈ lB n, g x ∈ lA n) ∧
          (∀ n, ∀ x ∈ lA n, k x ∈ lA n) ∧ ∀ n, ∀ x ∈ lB n, k' x ∈ lB n := by
  constructor
  · rintro ⟨hA, hB, f, g, h, h', f1, g1, u1, u1', f2, g2, u2, u2', fd, gd, r, r'⟩
    exact ⟨hA, hB, f, g, -h, -h',
      ⟨f1, g1, fun n x hx => neg_mem (u1 n x hx), fun n x hx => neg_mem (u1' n x hx)⟩, fd, gd,
      by rw [LinearMap.comp_neg, LinearMap.neg_comp, sub_neg_eq_add, sub_neg_eq_add, add_assoc, r,
        add_sub_cancel],
      by rw [LinearMap.comp_neg, LinearMap.neg_comp, sub_neg_eq_add, sub_neg_eq_add, add_assoc, r',
        add_sub_cancel],
      f2, g2, fun n x hx => neg_mem (u2 n x hx), fun n x hx => neg_mem (u2' n x hx)⟩
  · rintro ⟨hA, hB, f, g, k, k', ⟨f1, g1, u1, u1'⟩, fd, gd, r, r', f2, g2, u2, u2'⟩
    refine ⟨hA, hB, f, g, -k, -k', f1, g1, fun n x hx => neg_mem (u1 n x hx),
      fun n x hx => neg_mem (u1' n x hx), f2, g2, fun n x hx => neg_mem (u2 n x hx),
      fun n x hx => neg_mem (u2' n x hx), fd, gd, ?_, ?_⟩
    · rw [r, LinearMap.comp_neg, LinearMap.neg_comp]
      abel
    · rw [r', LinearMap.comp_neg, LinearMap.neg_comp]
      abel

/-- An equivalence is one of filtered differential modules. -/
theorem filteredHomotopyEquiv_of_equivalent {lA : ℤ → Submodule R A} {lB : ℤ → Submodule R B}
    (e : FilteredHomotopyEquivalent gA lA dA gB lB dB) :
    _root_.FilteredComplex.FilteredHomotopyEquiv dA lA dB lB :=
  let ⟨_, _, f, g, k, k', _, rest⟩ := (iff_ungraded lA lB).1 e
  ⟨f, g, k, k', rest⟩

/-- Equivalent complexes have non-zero classes in the same levels, so the same least level. -/
theorem leastLevel_eq {lA : ℤ → Submodule R A} {lB : ℤ → Submodule R B}
    (e : FilteredHomotopyEquivalent gA lA dA gB lB dB) (n : ℤ) :
    IsLeast {k : ℤ | _root_.FilteredComplex.inducedFiltration dA lA k ≠ ⊥} n ↔
      IsLeast {k : ℤ | _root_.FilteredComplex.inducedFiltration dB lB k ≠ ⊥} n := by
  exact isLeast_iff_of_filteredHomotopyEquiv (filteredHomotopyEquiv_of_equivalent e) n

end Homotopy

/-- A homotopy has degree `+1`: over two elements the interval `∂ x = y`, with `y` in grading `0`
and `x` in grading `1`, is equivalent to zero. -/
theorem interval_equivalent_zero_two :
    FilteredHomotopyEquivalent
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
          (if e = 1 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥))
        (fun _ : ℤ => (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)))
        ((LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2)).comp
          (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)))
        (fun _ => (⊥ : Submodule (ZMod 2) PUnit.{1}))
        (fun _ : ℤ => (⊤ : Submodule (ZMod 2) PUnit.{1}))
        0 := by
  refine ⟨isComplex_top (isComplex_interval (R := ZMod 2) 0 0 le_rfl), isComplex_zero _, 0, 0,
    -((LinearMap.inr _ _ _).comp (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))), 0,
    fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, fun e v hv => ?_, fun _ _ _ => zero_mem _,
    fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ => trivial, by simp, by simp, ?_, LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  · rw [Submodule.mem_prod] at hv ⊢
    by_cases he : e = 0
    · simp [he]
    · simp_all
  · refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp

/-- The homotopy of the second complex has degree `+1` as well: over two elements zero is equivalent
to the interval. -/
theorem zero_equivalent_interval_two :
    FilteredHomotopyEquivalent
        (fun _ => (⊥ : Submodule (ZMod 2) PUnit.{1}))
        (fun _ : ℤ => (⊤ : Submodule (ZMod 2) PUnit.{1}))
        0
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
          (if e = 1 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥))
        (fun _ : ℤ => (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)))
        ((LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2)).comp
          (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))) :=
  interval_equivalent_zero_two.symm

/-- Both homotopies have degree `+1`: the interval and zero are equivalent in either order. -/
theorem interval_zero_equivalent_both :
    FilteredHomotopyEquivalent
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
          (if e = 1 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥))
        (fun _ : ℤ => (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)))
        ((LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2)).comp
          (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)))
        (fun _ => (⊥ : Submodule (ZMod 2) PUnit.{1}))
        (fun _ : ℤ => (⊤ : Submodule (ZMod 2) PUnit.{1}))
        0 ∧
      FilteredHomotopyEquivalent
        (fun _ => (⊥ : Submodule (ZMod 2) PUnit.{1}))
        (fun _ : ℤ => (⊤ : Submodule (ZMod 2) PUnit.{1}))
        0
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
          (if e = 1 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥))
        (fun _ : ℤ => (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)))
        ((LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2)).comp
          (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))) :=
  ⟨interval_equivalent_zero_two, zero_equivalent_interval_two⟩

/-- An interval whose level `0` vanishes between levels that are the whole module is no complex,
so it is not equivalent to zero, though contracting maps exist. -/
theorem not_equivalent_zero_of_not_monotone :
    ¬ FilteredHomotopyEquivalent
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
          (if e = 1 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥))
        (fun m : ℤ => if m = 0 then ⊥ else (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)))
        ((LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2)).comp
          (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)))
        (fun _ => (⊥ : Submodule (ZMod 2) PUnit.{1}))
        (fun _ : ℤ => (⊤ : Submodule (ZMod 2) PUnit.{1}))
        0 := fun h => by
  simpa using h.1.level_mono (show (-1 : ℤ) ≤ 0 by norm_num)

/-- The maps must keep the grading: over two elements a point of grading `0` is not equivalent to a
point of grading `1`. -/
theorem not_equivalent_point_of_other_grading :
    ¬ FilteredHomotopyEquivalent
        (fun e : ℤ => if e = 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
        (fun m : ℤ => if 0 ≤ m then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥) 0
        (fun e : ℤ => if e = 1 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
        (fun m : ℤ => if 0 ≤ m then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥) 0 :=
  fun e => absurd ((point_equivalent_iff 0 0 1 0).1 e).1 (by decide)

/-- The homotopy must keep the levels: over two elements the interval from level `1` to level `0`
is not equivalent to zero. -/
theorem interval_not_equivalent_zero_two :
    ¬ FilteredHomotopyEquivalent
        (fun e : ℤ => Submodule.prod (if e = 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
          (if e = 1 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥))
        (fun m : ℤ => Submodule.prod (if 0 ≤ m then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
          (if 1 ≤ m then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥))
        ((LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2)).comp
          (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)))
        (fun _ => (⊥ : Submodule (ZMod 2) PUnit.{1}))
        (fun _ : ℤ => (⊥ : Submodule (ZMod 2) PUnit.{1})) 0 :=
  fun e => absurd ((interval_equivalent_zero_iff 0 1).1 e) (by decide)

section PolynomialRing

universe w w' v

variable {σ : Type w} {ι : Type w'} {A B : Type v} [AddCommGroup A]
  [Module (MvPolynomial σ (ZMod 2)) A] [AddCommGroup B] [Module (MvPolynomial σ (ZMod 2)) B]
  {gA : ℤ → Submodule (MvPolynomial σ (ZMod 2)) A}
  {lA : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) A}
  {dA : A →ₗ[MvPolynomial σ (ZMod 2)] A}
  {gB : ℤ → Submodule (MvPolynomial σ (ZMod 2)) B}
  {lB : (ι → ℚ) → Submodule (MvPolynomial σ (ZMod 2)) B}
  {dB : B →ₗ[MvPolynomial σ (ZMod 2)] B}

/-- Over the polynomial ring, with levels indexed by families of rationals, an equivalence gives
filtered quasi-isomorphisms in both directions. -/
theorem exists_quasiIso (e : FilteredHomotopyEquivalent gA lA dA gB lB dB) :
    (∃ φ : A →ₗ[MvPolynomial σ (ZMod 2)] B,
      Grid.IsFilteredQuasiIso (fun j => (gA j).toAddSubgroup) lA dA
        (fun j => (gB j).toAddSubgroup) lB dB φ) ∧
      ∃ ψ : B →ₗ[MvPolynomial σ (ZMod 2)] A,
        Grid.IsFilteredQuasiIso (fun j => (gB j).toAddSubgroup) lB dB
        (fun j => (gA j).toAddSubgroup) lA dA ψ := by
  obtain ⟨-, -, f, g, h, h', f1, g1, -, -, f2, g2, u2, u2', fd, gd, r, r'⟩ := e
  exact ⟨⟨f, Grid.isFilteredQuasiIso_of_homotopyEquiv f g h h' f1 f2 (LinearMap.congr_fun fd) g2
      (LinearMap.congr_fun gd) u2 u2' (LinearMap.congr_fun r) (LinearMap.congr_fun r')⟩,
    ⟨g, Grid.isFilteredQuasiIso_of_homotopyEquiv g f h' h g1 g2 (LinearMap.congr_fun gd) f2
      (LinearMap.congr_fun fd) u2' u2 (LinearMap.congr_fun r') (LinearMap.congr_fun r)⟩⟩

end PolynomialRing

section Complex

open GridConcordance.FilteredComplex (Equivalent)

variable (C : FilteredComplex)

/-- The staircase has three generators, of gradings `0, -1, -2` and levels `1, 0, -1`, and its
differential carries the second to the third and the other two to zero. -/
theorem trefoil_values :
    trefoilComplex.maslov = ![0, -1, -2] ∧ trefoilComplex.level = ![1, 0, -1] ∧
      trefoilComplex.d (Finsupp.single (0 : Fin 3) 1) = 0 ∧
      trefoilComplex.d (Finsupp.single (1 : Fin 3) 1) = Finsupp.single (2 : Fin 3) 1 ∧
      trefoilComplex.d (Finsupp.single (2 : Fin 3) 1) = 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;>
    exact (trefoilD_apply _).trans (by simp)

/-- The differential cannot raise the level: no complex sends a generator to one of higher
level. -/
theorem not_exists_d_raising_level :
    ¬ ∃ (C : FilteredComplex) (x y : C.Generator),
      C.level x < C.level y ∧ C.d (Finsupp.single x 1) = Finsupp.single y 1 := by
  rintro ⟨C, x, y, hlt, hd⟩
  exact absurd (C.level_le_of_mem_support x y (by simp [hd])) hlt.not_ge

/-- The differential lowers the Maslov grading by exactly one. -/
theorem not_exists_d_of_grading :
    ¬ ∃ (C : FilteredComplex) (x y : C.Generator),
      C.maslov y ≠ C.maslov x - 1 ∧ C.d (Finsupp.single x 1) = Finsupp.single y 1 := by
  rintro ⟨C, x, y, hne, hd⟩
  exact hne (C.maslov_of_mem_support x y (by simp [hd]))

/-- The differential squares to zero: no generator is carried in two steps onto a generator. -/
theorem not_exists_two_steps :
    ¬ ∃ (C : FilteredComplex) (x y z : C.Generator),
      C.d (Finsupp.single x 1) = Finsupp.single y 1 ∧
        C.d (Finsupp.single y 1) = Finsupp.single z 1 := by
  rintro ⟨C, x, y, z, hx, hy⟩
  have h := LinearMap.congr_fun C.d_comp_d (Finsupp.single x 1)
  rw [LinearMap.comp_apply, hx, hy] at h
  simp at h

/-- A chain belongs to the level `m` exactly when all its generators have level at most `m`. -/
theorem mem_filtration_iff (m : ℤ) (v : C.Generator →₀ ZMod 2) :
    v ∈ C.filtration m ↔ ∀ x, v x ≠ 0 → C.level x ≤ m := by
  simp [FilteredComplex.filtration, Finsupp.mem_supported, Set.subset_def]

/-- A chain with one generator of level `0`, in a complex on that generator, lies in the level
`0` and in the level `1`, and not in the level `-1`. -/
theorem single_mem_filtration_one_generator :
    ∀ C : FilteredComplex, ∀ x : C.Generator, C.level x = 0 →
      Finsupp.single x 1 ∈ C.filtration 1 ∧ Finsupp.single x 1 ∉ C.filtration (-1) := by
  intro C x hx
  classical
  simp only [mem_filtration_iff]
  refine ⟨fun y hy => ?_, fun h => ?_⟩
  · rw [Finsupp.single_apply] at hy
    split_ifs at hy with e
    · rw [← e, hx]; decide
    · exact absurd rfl hy
  · have := h x (by simp)
    omega

/-- A generator lies in the level equal to its own. -/
theorem single_mem_filtration_self :
    ∀ C : FilteredComplex, ∀ x : C.Generator, Finsupp.single x 1 ∈ C.filtration (C.level x) := by
  intro C x
  classical
  rw [mem_filtration_iff]
  intro y hy
  rw [Finsupp.single_apply] at hy
  split_ifs at hy with e
  · exact e ▸ le_rfl
  · exact absurd rfl hy

/-- A chain has grading `e` exactly when all its generators have grading `e`. -/
theorem mem_grading_iff (e : ℤ) (v : C.Generator →₀ ZMod 2) :
    v ∈ C.grading e ↔ ∀ x, v x ≠ 0 → C.maslov x = e := by
  simp [FilteredComplex.grading, Finsupp.mem_supported, Set.subset_def]

/-- A generator lies in the level `m` exactly when its level is at most `m`. -/
theorem single_mem_filtration_iff (m : ℤ) (x : C.Generator) :
    Finsupp.single x 1 ∈ C.filtration m ↔ C.level x ≤ m := by
  classical
  rw [mem_filtration_iff]
  exact ⟨fun h => h x (by simp), fun h y hy => by
    rw [Finsupp.single_apply] at hy
    split_ifs at hy with e
    · exact e ▸ h
    · exact absurd rfl hy⟩

/-- The filtration increases, is exhaustive and is bounded below. -/
theorem filtration_mono_exhaustive_bounded :
    Monotone C.filtration ∧ (∃ m, C.filtration m = ⊤) ∧ ∃ m, C.filtration m = ⊥ := by
  obtain ⟨b, hb⟩ := (Set.finite_range C.level).bddAbove
  obtain ⟨a, ha⟩ := (Set.finite_range C.level).bddBelow
  refine ⟨fun m m' h v hv => ?_, ⟨b, eq_top_iff.2 fun v _ => ?_⟩,
    ⟨a - 1, eq_bot_iff.2 fun v hv => ?_⟩⟩
  · rw [mem_filtration_iff] at hv ⊢
    exact fun x hx => (hv x hx).trans h
  · rw [mem_filtration_iff]
    exact fun x _ => hb ⟨x, rfl⟩
  · rw [mem_filtration_iff] at hv
    rw [Submodule.mem_bot]
    ext x
    by_contra hx
    have h1 := hv x hx
    have h2 := ha (Set.mem_range_self x)
    omega

/-- Every level is a subcomplex, and the differential has degree `-1`. -/
theorem d_mem (m e : ℤ) :
    (∀ v ∈ C.filtration m, C.d v ∈ C.filtration m) ∧
      ∀ v ∈ C.grading e, C.d v ∈ C.grading (e - 1) :=
  ⟨FilteredComplex.mem_filtration_of_forall C C C.d C.level_le_of_mem_support m,
    fun v hv => sub_eq_add_neg e 1 ▸ FilteredComplex.mem_grading_of_forall C C C.d
      (fun x y hy => (C.maslov_of_mem_support x y hy).trans (sub_eq_add_neg _ _)) e v hv⟩

/-- In the staircase a generator lies in the level `m` exactly when its level is at most `m`, so
the level `0` contains `b` and `c` and not `a`, and the level `-2` is zero. -/
theorem trefoil_filtration :
    Finsupp.single (1 : Fin 3) 1 ∈ trefoilComplex.filtration 0 ∧
      Finsupp.single (2 : Fin 3) 1 ∈ trefoilComplex.filtration 0 ∧
      Finsupp.single (0 : Fin 3) 1 ∉ trefoilComplex.filtration 0 ∧
      Finsupp.single (0 : Fin 3) 1 ∈ trefoilComplex.filtration 1 ∧
      Finsupp.single (1 : Fin 3) 1 ∉ trefoilComplex.filtration (-1) ∧
      trefoilComplex.filtration (-2) = ⊥ := by
  refine ⟨(single_mem_filtration_iff _ 0 _).2 (by decide),
    (single_mem_filtration_iff _ 0 _).2 (by decide),
    fun h => absurd ((single_mem_filtration_iff _ 0 _).1 h) (by decide),
    (single_mem_filtration_iff _ 1 _).2 (by decide),
    fun h => absurd ((single_mem_filtration_iff _ (-1) _).1 h) (by decide),
    eq_bot_iff.2 fun v hv => (Submodule.mem_bot _).2 (Finsupp.ext fun x => by_contra fun hx => ?_)⟩
  have := (mem_filtration_iff _ _ _).1 hv x hx
  fin_cases x <;> simp at this

/-- Forgetting the levels, the staircase is equivalent to one generator of grading `0`. -/
theorem trefoil_equivalent_point_of_constant_level :
    FilteredHomotopyEquivalent trefoilComplex.grading
      (fun _ : ℤ => ⊤) trefoilComplex.d
      (fun e : ℤ => if e = 0 then (⊤ : Submodule (ZMod 2) (ZMod 2)) else ⊥)
      (fun _ : ℤ => ⊤) 0 := by
  refine ⟨isComplex_top trefoilComplex.isComplex, isComplex_top (isComplex_point 0 0),
    Finsupp.lapply (0 : Fin 3), Finsupp.lsingle (0 : Fin 3),
    (Finsupp.lsingle (1 : Fin 3)).comp (Finsupp.lapply (2 : Fin 3)), 0, fun e v hv => ?_,
    fun e r hr => ?_, fun e v hv => ?_, fun _ _ _ => zero_mem _, fun _ _ _ => trivial,
    fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, ?_, ?_, ?_, ?_⟩
  · rw [mem_grading_iff] at hv
    beta_reduce
    split_ifs with he
    · trivial
    · by_contra h
      exact he (by simpa [trefoilComplex, eq_comm] using hv (0 : Fin 3) (by simpa using h))
  · rw [mem_grading_iff]
    intro x hx
    beta_reduce at hr
    split_ifs at hr with he
    · fin_cases x <;> simp_all [trefoilComplex]
    · simp_all
  · rw [mem_grading_iff] at hv ⊢
    intro x hx
    obtain rfl : x = (1 : Fin 3) := by
      by_contra h
      exact hx (Finsupp.single_eq_of_ne h)
    have h2 : v (2 : Fin 3) ≠ 0 := fun h => hx (by simp [h])
    have h3 : (-2 : ℤ) = e := hv (2 : Fin 3) h2
    exact show (-1 : ℤ) = e + 1 by omega
  · exact LinearMap.ext fun v => by simp [trefoilD_apply]
  · exact LinearMap.ext fun r => by simp [trefoilD_apply]
  · refine LinearMap.ext fun v => Finsupp.ext fun x => ?_
    fin_cases x <;> simp [trefoilD_apply, ZModModule.neg_eq_self]
  · exact LinearMap.ext fun r => by simp

/-- Equivalence of complexes is an equivalence relation. -/
theorem equivalent_laws (C' C'' : FilteredComplex) :
    C.Equivalent C ∧ (C.Equivalent C' → C'.Equivalent C) ∧
      (C.Equivalent C' → C'.Equivalent C'' → C.Equivalent C'') :=
  ⟨.refl C, .symm, .trans⟩

/-- The levels matter: the staircase is not equivalent to the same complex with every generator
at level `0`. -/
theorem trefoil_not_equivalent_flat :
    ¬ trefoilComplex.Equivalent { trefoilComplex with
      level := fun _ => 0, level_le_of_mem_support := fun _ _ _ => le_rfl } := by
  intro e
  have h : (1 : ℤ) ≤ 0 := ((leastLevel_eq e 1).1 TensorDualTest.isLeast_trefoil).2 (by
    refine (_root_.FilteredComplex.inducedFiltration_ne_bot_iff _ _ _).2
      ⟨Finsupp.single (0 : Fin 3) 1, ?_, trefoil_values.2.2.1, ?_⟩
    · rw [mem_filtration_iff]
      exact fun _ _ => le_rfl
    · rintro ⟨w, hw⟩
      have := DFunLike.congr_fun ((trefoilD_apply w).symm.trans hw) (0 : Fin 3)
      simp at this)
  omega

/-- The gradings matter: the staircase is not equivalent to the same complex with every grading
raised by one. -/
theorem trefoil_not_equivalent_shifted :
    ¬ trefoilComplex.Equivalent { trefoilComplex with
      maslov := fun x => trefoilComplex.maslov x + 1,
      maslov_of_mem_support := fun x y hy => by
        rw [trefoilComplex.maslov_of_mem_support x y hy]; ring } := by
  rintro ⟨-, -, f, g, h, h', hf, -, -, -, -, -, -, -, hfd, -, hgf, -⟩
  have h1 := (mem_grading_iff _ _ _).1 (hf 0 (Finsupp.single (0 : Fin 3) 1)
    ((mem_grading_iff _ _ _).2 fun x hx => by fin_cases x <;> simp_all))
  have h2 := LinearMap.congr_fun hfd (Finsupp.single (0 : Fin 3) 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, trefoil_values.2.2.1, map_zero] at h2
  have h3 : f (Finsupp.single (0 : Fin 3) 1) (1 : Fin 3) = 0 := by
    simpa using (DFunLike.congr_fun (h2.trans (trefoilD_apply _)) (2 : Fin 3)).symm
  have h4 : f (Finsupp.single (0 : Fin 3) 1) = 0 := by
    refine Finsupp.ext fun x => by_contra fun hx => ?_
    have := h1 x hx
    fin_cases x <;> simp at this
    exact hx h3
  have h5 := DFunLike.congr_fun (LinearMap.congr_fun hgf (Finsupp.single (0 : Fin 3) 1)) (0 : Fin 3)
  simp [h4, trefoilD_apply] at h5

/-- Complexes without differential concentrated in the levels `0` and `1` are not equivalent,
unless the first is zero. -/
theorem not_equivalent_of_levels :
    ∀ C C' : FilteredComplex, ∀ _ : C.Generator, C.d = 0 → (∀ x, C.level x = 0) →
      (∀ y, C'.level y = 1) → ¬ C.Equivalent C' := by
  rintro C C' x hd hl hl' ⟨-, -, f, g, h, h', -, -, -, -, hf, -, -, -, -, -, hgf, -⟩
  have h1 := (mem_filtration_iff _ _ _).1 (hf 0 (Finsupp.single x 1)
    ((single_mem_filtration_iff _ _ _).2 (hl x).le))
  have h2 : f (Finsupp.single x 1) = 0 :=
    Finsupp.ext fun y => by_contra fun hy => by have := h1 y hy; rw [hl' y] at this; omega
  have h3 := DFunLike.congr_fun (LinearMap.congr_fun hgf (Finsupp.single x 1)) x
  simp [hd, h2] at h3

/-- Complexes without differential concentrated in the gradings `0` and `1` are not equivalent,
unless the first is zero. -/
theorem not_equivalent_of_gradings :
    ∀ C C' : FilteredComplex, ∀ _ : C.Generator, C.d = 0 → (∀ x, C.maslov x = 0) →
      (∀ y, C'.maslov y = 1) → ¬ C.Equivalent C' := by
  rintro C C' x hd hl hl' ⟨-, -, f, g, h, h', hf, -, -, -, -, -, -, -, -, -, hgf, -⟩
  have h1 := (mem_grading_iff _ _ _).1 (hf 0 (Finsupp.single x 1)
    ((mem_grading_iff _ _ _).2 fun y _ => hl y))
  have h2 : f (Finsupp.single x 1) = 0 :=
    Finsupp.ext fun y => by_contra fun hy => by have := h1 y hy; rw [hl' y] at this; omega
  have h3 := DFunLike.congr_fun (LinearMap.congr_fun hgf (Finsupp.single x 1)) x
  simp [hd, h2] at h3

end Complex

section Comparison

/-- Every finite-dimensional graded complex with an increasing, exhaustive filtration that is
zero at some level in each degree is isomorphic, gradings, levels and differentials matching, to a
filtered complex on finitely many generators. -/
theorem exists_filteredComplex_of_gradedFiltered {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M] {P F : ℤ → Submodule (ZMod 2) M} {d : M →ₗ[ZMod 2] M}
    (h : GradedFiltered P F d) :
    ∃ (C : FilteredComplex) (e : (C.Generator →₀ ZMod 2) ≃ₗ[ZMod 2] M),
      (∀ v, e (C.d v) = d (e v)) ∧ (∀ j v, e v ∈ P j ↔ v ∈ C.grading j) ∧
        ∀ m v, e v ∈ F m ↔ v ∈ C.filtration m :=
  h.exists_linearEquiv

/-- A filtered complex, with its coefficients read in the polynomial ring in no variables, is a
finitely generated filtered chain complex in the sense of `Grid.IsFilteredComplexModTwo`: the
pieces and the levels are spanned by the generators of the grading, respectively of at most that
level, and the differential is the same on generators. -/
theorem isFilteredComplexModTwo (C : FilteredComplex) :
    Grid.IsFilteredComplexModTwo (σ := Empty) (ι := Unit) (fun i => i.elim)
      (fun e => (Finsupp.supported (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
        {x : C.Generator | C.maslov x = e}).toAddSubgroup)
      (fun s => Finsupp.supported (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2))
        {x : C.Generator | (C.level x : ℚ) ≤ s ()})
      (Finsupp.linearCombination (MvPolynomial Empty (ZMod 2)) fun x =>
        (C.d (Finsupp.single x 1)).mapRange MvPolynomial.C (map_zero _)) := by
  classical
  set D := Finsupp.linearCombination (MvPolynomial Empty (ZMod 2)) fun x =>
    (C.d (Finsupp.single x 1)).mapRange (MvPolynomial.C (σ := Empty)) (map_zero _) with hD
  have hsingle : ∀ x r, D (Finsupp.single x r) =
      r • (C.d (Finsupp.single x 1)).mapRange MvPolynomial.C (map_zero _) := fun x r => by
    rw [hD, Finsupp.linearCombination_single]
  have hmap : ∀ v : C.Generator →₀ ZMod 2, D (v.mapRange MvPolynomial.C (map_zero _)) =
      (C.d v).mapRange MvPolynomial.C (map_zero _) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw =>
      rw [Finsupp.mapRange_add (map_add _), map_add, hv, hw, map_add,
        Finsupp.mapRange_add (map_add _)]
    | single x a =>
      rw [Finsupp.mapRange_single, hsingle]
      conv_rhs => rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
      ext y
      simp [Finsupp.mapRange_apply]
  have hsupp : ∀ (S T : Set C.Generator),
      (∀ x ∈ S, ∀ y ∈ (C.d (Finsupp.single x 1)).support, y ∈ T) →
      ∀ v ∈ Finsupp.supported (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2)) S,
        D v ∈ Finsupp.supported (MvPolynomial Empty (ZMod 2)) (MvPolynomial Empty (ZMod 2)) T := by
    intro S T hST v hv
    rw [hD, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun x hx =>
      Submodule.smul_mem _ _ ((Finsupp.mem_supported _ _).2 ?_)
    exact fun y hy => hST x (hv hx) y (Finsupp.support_mapRange hy)
  refine ⟨⟨fun i => i.elim, ?_, fun a e m hm => ?_, fun i => i.elim, fun s t h => ?_,
    fun i => i.elim, ?_, fun s v hv => ?_, fun s v hv => ?_, fun e v hv => ?_, ?_⟩,
    Module.Finite.finsupp⟩
  · refine GradedModule.isInternal_of_coe_eq (fun e => ?_) <|
      (Finsupp.basisSingleOne (R := MvPolynomial Empty (ZMod 2)) (ι := C.Generator)
        ).isInternal_span_image_fiber C.maslov
    rw [Finsupp.supported_eq_span_single, Finsupp.coe_basisSingleOne]
    rfl
  · exact Submodule.smul_mem _ _ hm
  · exact Finsupp.supported_mono fun x hx => le_trans hx (h ())
  · obtain ⟨b, hb⟩ := (Set.finite_range C.level).bddAbove
    refine ⟨fun _ => b, fun s hs => eq_top_iff.2 fun v _ => ?_⟩
    rw [Finsupp.mem_supported]
    intro x _
    have h1 : (C.level x : ℚ) ≤ b := Int.cast_le.2 (hb ⟨x, rfl⟩)
    exact h1.trans (hs ())
  · rw [← v.sum_single]
    refine AddSubgroup.sum_mem _ fun x hx => AddSubgroup.mem_iSup_of_mem (C.maslov x) ⟨?_, ?_⟩
    · exact Finsupp.single_mem_supported (R := MvPolynomial Empty (ZMod 2)) (v x) (hv hx)
    · exact Finsupp.single_mem_supported (R := MvPolynomial Empty (ZMod 2)) (v x)
        (show x ∈ {y | C.maslov y = C.maslov x} from rfl)
  · refine hsupp {x | (C.level x : ℚ) ≤ s ()} {x | (C.level x : ℚ) ≤ s ()}
      (fun x hx y hy => ?_) v hv
    exact (Int.cast_le (R := ℚ).2 (C.level_le_of_mem_support x y hy)).trans
      (show (C.level x : ℚ) ≤ s () from hx)
  · refine hsupp {x | C.maslov x = e} {x | C.maslov x = e - 1} (fun x hx y hy => ?_) v hv
    exact (C.maslov_of_mem_support x y hy).trans (congrArg (· - 1) hx)
  · refine Finsupp.lhom_ext fun x r => ?_
    rw [LinearMap.comp_apply, hsingle, map_smul, hmap,
      show C.d (C.d (Finsupp.single x 1)) = 0 from LinearMap.congr_fun C.d_comp_d _]
    simp

/-- **Example (the source's complexes).** A filtered chain complex over `F₂[U_i : i ∈ σ]`, free
on finitely many generators with gradings `M` and levels `A`, in which every variable has degree
`-2` and level `-1`, gives with the variables set to zero a filtered complex on the same
generators, whose differential has the constant terms as matrix. -/
theorem exists_filteredComplex_of_free {σ : Type*} {G : Type} [Finite G] (M A : G → ℤ)
    (δ : (G →₀ MvPolynomial σ (ZMod 2)) →ₗ[MvPolynomial σ (ZMod 2)]
      (G →₀ MvPolynomial σ (ZMod 2))) (hδ : δ ∘ₗ δ = 0)
    (hdeg : ∀ x y, ∀ k ∈ (δ (Finsupp.single x 1) y).support,
      M y - 2 * (k.degree : ℤ) = M x - 1 ∧ A y - (k.degree : ℤ) ≤ A x) :
    ∃ (C : FilteredComplex) (e : C.Generator ≃ G), (∀ x, C.maslov x = M (e x)) ∧
      (∀ x, C.level x = A (e x)) ∧ ∀ x y, C.d (Finsupp.single x 1) y =
        MvPolynomial.constantCoeff (δ (Finsupp.single (e x) 1) (e y)) := by
  classical
  let φ : (G →₀ MvPolynomial σ (ZMod 2)) →+ (G →₀ ZMod 2) :=
    Finsupp.mapRange.addMonoidHom MvPolynomial.constantCoeff.toAddMonoidHom
  let D : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) fun x => φ (δ (Finsupp.single x 1))
  have hD : ∀ x, D (Finsupp.single x 1) = φ (δ (Finsupp.single x 1)) := fun x => by
    simp [D]
  have hφ : ∀ v, D (φ v) = φ (δ v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single x r =>
      have h1 : δ (Finsupp.single x r) = r • δ (Finsupp.single x 1) := by
        rw [← map_smul, Finsupp.smul_single', mul_one]
      ext y
      simp [φ, D, h1, Finsupp.linearCombination_single]
  have hc : ∀ x y, y ∈ (D (Finsupp.single x 1)).support →
      M y = M x - 1 ∧ A y ≤ A x := fun x y hy => by
    have h0 : (0 : σ →₀ ℕ) ∈ (δ (Finsupp.single x 1) y).support := by
      rw [Finsupp.mem_support_iff, hD] at hy
      simpa [φ, MvPolynomial.mem_support_iff, MvPolynomial.constantCoeff_eq] using hy
    simpa using hdeg x y 0 h0
  exact ⟨⟨G, inferInstance, M, A, D, Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
      rw [hD, hφ, show δ (δ (Finsupp.single x 1)) = 0 from LinearMap.congr_fun hδ _, map_zero]),
    fun x y hy => (hc x y hy).1, fun x y hy => (hc x y hy).2⟩, Equiv.refl G, fun _ => rfl,
    fun _ => rfl, fun x y => by
      show D (Finsupp.single x 1) y = _
      rw [hD]; rfl⟩

/-- **Example (complexes with variables).** Such a complex over `F₂[U_i : i ∈ σ]`, with finitely
many variables, gives modulo the `n`-th power of the ideal of the variables a filtered complex on
which the variables act: its generators are the monomials `U^m x` with `m` of degree less than `n`,
the map `q` that reads off their coefficients commutes with the differentials, and each variable
`U_i` acts by a map that lowers the grading by two and the level by one. -/
theorem exists_filteredComplex_modulo_power {σ G : Type} [Finite σ] [Finite G] (M A : G → ℤ)
    (δ : (G →₀ MvPolynomial σ (ZMod 2)) →ₗ[MvPolynomial σ (ZMod 2)]
      (G →₀ MvPolynomial σ (ZMod 2))) (hδ : δ ∘ₗ δ = 0)
    (hdeg : ∀ x y, ∀ k ∈ (δ (Finsupp.single x 1) y).support,
      M y - 2 * (k.degree : ℤ) = M x - 1 ∧ A y - (k.degree : ℤ) ≤ A x) (n : ℕ) :
    ∃ (C : FilteredComplex) (e : C.Generator ≃ {p : G × (σ →₀ ℕ) // p.2.degree < n})
      (q : (G →₀ MvPolynomial σ (ZMod 2)) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2))
      (U : σ → (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2)),
      (∀ y, C.maslov y = M (e y).1.1 - 2 * ((e y).1.2.degree : ℤ)) ∧
      (∀ y, C.level y = A (e y).1.1 - ((e y).1.2.degree : ℤ)) ∧
      (∀ v y, q v y = (v (e y).1.1).coeff (e y).1.2) ∧ (∀ v, C.d (q v) = q (δ v)) ∧
      ∀ i, (∀ v, U i (q v) = q (MvPolynomial.X (R := ZMod 2) i • v)) ∧
        ∀ x, ∀ y ∈ (U i (Finsupp.single x 1)).support,
          C.maslov y = C.maslov x - 2 ∧ C.level y = C.level x - 1 := by
  classical
  let S : Set (G × (σ →₀ ℕ)) := {p | p.2.degree < n}
  have hS : Finite S := ((Set.finite_univ (α := G)).prod
    (Finsupp.finite_of_degree_le (σ := σ) n)).subset fun p hp =>
      ⟨trivial, show p.2.degree ≤ n from le_of_lt hp⟩
  let b : Module.Basis (G × (σ →₀ ℕ)) (ZMod 2) (G →₀ MvPolynomial σ (ZMod 2)) :=
    (Finsupp.basis fun _ => MvPolynomial.basisMonomials σ (ZMod 2)).reindex
      (Equiv.sigmaEquivProd G (σ →₀ ℕ))
  have hb (p) : b p = Finsupp.single p.1 (MvPolynomial.monomial p.2 1) := by
    simp [b, Finsupp.coe_basis]
  have hr (v p) : b.repr v p = (v p.1).coeff p.2 := by simp [b]; rfl
  let q : (G →₀ MvPolynomial σ (ZMod 2)) →ₗ[ZMod 2] (S →₀ ZMod 2) :=
    Finsupp.lsubtypeDomain S ∘ₗ b.repr.toLinearMap
  have hq (v) (p : S) : q v p = b.repr v p := rfl
  let s : (S →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ MvPolynomial σ (ZMod 2)) :=
    Finsupp.linearCombination (ZMod 2) fun p => b p
  have hs (p : S) : s (Finsupp.single p 1) = b p := by simp [s]
  have hqb (p : S) : q (b p) = Finsupp.single p 1 := Finsupp.ext fun r => by
    rw [hq, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    simp [Subtype.ext_iff]
  have hT (T : (G →₀ MvPolynomial σ (ZMod 2)) →ₗ[ZMod 2] (G →₀ MvPolynomial σ (ZMod 2)))
      (h : ∀ p r, b.repr (T (b p)) r ≠ 0 → r ∈ S → p ∈ S) : (q ∘ₗ T ∘ₗ s) ∘ₗ q = q ∘ₗ T := by
    refine b.ext fun p => ?_
    simp only [LinearMap.comp_apply]
    by_cases hp : p ∈ S
    · rw [hqb ⟨p, hp⟩, hs]
    · rw [show q (b p) = 0 from Finsupp.ext fun r => ?_, map_zero, map_zero, map_zero]
      · exact Finsupp.ext fun r => by_contra fun h1 => hp (h p r (Ne.symm h1) r.2)
      · rw [hq, b.repr_self, Finsupp.single_eq_of_ne (by rintro rfl; exact hp r.2),
          Finsupp.zero_apply]
  have hδb (p r) (h : b.repr (δ (b p)) r ≠ 0) : p.2.degree ≤ r.2.degree ∧
      M r.1 - 2 * (r.2.degree : ℤ) = M p.1 - 2 * (p.2.degree : ℤ) - 1 ∧
        A r.1 - (r.2.degree : ℤ) ≤ A p.1 - (p.2.degree : ℤ) := by
    rw [hb, show Finsupp.single p.1 (MvPolynomial.monomial p.2 (1 : ZMod 2)) =
        MvPolynomial.monomial p.2 (1 : ZMod 2) • Finsupp.single p.1 1 by simp, map_smul, hr,
      Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_monomial_mul'] at h
    split_ifs at h with hle
    · have h1 := hdeg p.1 r.1 (r.2 - p.2) (MvPolynomial.mem_support_iff.2 (by simpa using h))
      have h2 : r.2.degree = p.2.degree + (r.2 - p.2).degree := by
        rw [← map_add, add_tsub_cancel_of_le hle]
      omega
    · exact absurd rfl h
  have hX (i : σ) (p r) (h : b.repr (MvPolynomial.X (R := ZMod 2) i • b p) r ≠ 0) :
      r = (p.1, Finsupp.single i 1 + p.2) := by
    rw [hb, Finsupp.smul_single, smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
      ← hb (p.1, Finsupp.single i 1 + p.2), b.repr_self] at h
    exact by_contra fun h1 => h (Finsupp.single_eq_of_ne h1)
  have hd := hT (δ.restrictScalars (ZMod 2)) fun p r h h1 => lt_of_le_of_lt (hδb p r h).1 h1
  refine ⟨⟨S, hS, fun p => M p.1.1 - 2 * (p.1.2.degree : ℤ), fun p => A p.1.1 - (p.1.2.degree : ℤ),
    q ∘ₗ δ.restrictScalars (ZMod 2) ∘ₗ s, ?_, fun x y hy => ?_, fun x y hy => ?_⟩, Equiv.refl _, q,
    fun i => q ∘ₗ (LinearMap.lsmul (MvPolynomial σ (ZMod 2)) _
      (MvPolynomial.X i)).restrictScalars (ZMod 2) ∘ₗ s, fun _ => rfl, fun _ => rfl,
    fun v p => hr v p, LinearMap.congr_fun hd, fun i =>
      ⟨LinearMap.congr_fun (hT _ fun p r h h1 => ?_), fun x y hy => ?_⟩⟩
  · rw [← LinearMap.comp_assoc, hd]
    refine LinearMap.ext fun w => (congrArg q (LinearMap.congr_fun hδ (s w))).trans (map_zero q)
  · have h := Finsupp.mem_support_iff.1 hy
    exact (hδb x y (by rw [← hs x]; exact h)).2.1
  · have h := Finsupp.mem_support_iff.1 hy
    exact (hδb x y (by rw [← hs x]; exact h)).2.2
  · obtain rfl := hX i p r h
    have h2 : (Finsupp.single i 1 + p.2).degree < n := h1
    rw [map_add, Finsupp.degree_single] at h2
    exact show p.2.degree < n by omega
  · have h := Finsupp.mem_support_iff.1 hy
    have h1 : (y : G × (σ →₀ ℕ)) = _ := hX i x y (by rw [← hs x]; exact h)
    change M y.1.1 - 2 * (y.1.2.degree : ℤ) = M x.1.1 - 2 * (x.1.2.degree : ℤ) - 2 ∧
      A y.1.1 - (y.1.2.degree : ℤ) = A x.1.1 - (x.1.2.degree : ℤ) - 1
    rw [h1, map_add, Finsupp.degree_single]
    constructor <;> push_cast <;> ring

/-- **Example (the grid complex).** For every grid diagram `G` the grid complex `C⁻(G)` is a
finitely generated filtered complex over `F₂[U_1, …, U_n]`, and with all variables set to zero it
is the filtered complex on the grid states with the Maslov grading and the Alexander level. -/
theorem exists_filteredComplex_gridComplex {n : ℕ} (G : Grid.Diagram n) :
    Grid.IsFilteredComplexModTwo (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
        (fun e => (G.maslovPiece (ZMod 2) e).toAddSubgroup) (G.alexanderFiltration (ZMod 2))
        (G.gridDifferential (ZMod 2) fun _ => 1) ∧
      ∃ (C : FilteredComplex) (e : C.Generator ≃ Equiv.Perm (Fin n)),
        (∀ x, C.maslov x = G.maslov (e x)) ∧ (∀ x, C.level x = G.totalAlexander (e x)) ∧
          ∀ x y, C.d (Finsupp.single x 1) y = MvPolynomial.constantCoeff
            (G.gridDifferential (ZMod 2) (fun _ => 1) (Finsupp.single (e x) 1) (e y)) := by
  classical
  refine ⟨Grid.FilteredModTwoSanity.gridComplex G, tildeComplex G, Equiv.refl _, fun _ => rfl,
    fun _ => rfl, fun (x y : Equiv.Perm (Fin n)) => ?_⟩
  show tildeDifferential G (Finsupp.single x 1) y = MvPolynomial.constantCoeff
    (G.gridDifferential (ZMod 2) (fun _ => 1) (Finsupp.single x 1) y)
  rw [G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide), Grid.Diagram.differential_single,
    tildeDifferential_single, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, map_sum,
    Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r.src = x
  · rw [if_pos hr]
    rcases eq_or_ne r.tgt y with rfl | hy
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_same, ← map_one (MvPolynomial.C (σ := Fin n))]
      by_cases ht : TildeCond G r
      · rw [if_pos ⟨hr, ht⟩]
        simp [Grid.Diagram.chainMonomial, ht _]
      · rw [if_neg fun h => ht h.2]
        obtain ⟨i, hi⟩ := not_forall.1 ht
        rcases r.rect.chain_eq_zero_or_eq_one (i, G.O i) with h | h
        · exact absurd h hi
        · simp [Grid.Diagram.chainMonomial, Finset.prod_eq_zero (Finset.mem_univ i), h]
    · simp [Finsupp.single_eq_of_ne hy.symm]
  · rw [if_neg hr, if_neg fun h => hr h.1]

/-- **Example (the grid complex with its variables).** For every grid diagram `G` and every `k`, the
quotient of the grid complex `C⁻(G)` by the `k`-th power of the ideal of the variables is a filtered
complex on which every variable acts, lowering the grading by two and the level by one. -/
theorem exists_filteredComplex_gridComplex_modulo_power {n : ℕ} (G : Grid.Diagram n) (k : ℕ) :
    ∃ (C : FilteredComplex)
      (e : C.Generator ≃ {p : Equiv.Perm (Fin n) × (Fin n →₀ ℕ) // p.2.degree < k})
      (q : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[ZMod 2]
        (C.Generator →₀ ZMod 2))
      (U : Fin n → (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2)),
      (∀ y, C.maslov y = G.maslov (e y).1.1 - 2 * ((e y).1.2.degree : ℤ)) ∧
      (∀ y, C.level y = G.totalAlexander (e y).1.1 - ((e y).1.2.degree : ℤ)) ∧
      (∀ v y, q v y = (v (e y).1.1).coeff (e y).1.2) ∧
      (∀ v, C.d (q v) = q (G.gridDifferential (ZMod 2) (fun _ => 1) v)) ∧
      ∀ i, (∀ v, U i (q v) = q (MvPolynomial.X (R := ZMod 2) i • v)) ∧
        ∀ x, ∀ y ∈ (U i (Finsupp.single x 1)).support,
          C.maslov y = C.maslov x - 2 ∧ C.level y = C.level x - 1 := by
  obtain ⟨h, -⟩ := Grid.FilteredModTwoSanity.gridComplex G
  refine exists_filteredComplex_modulo_power G.maslov G.totalAlexander _ h.d_comp_d
    (fun x y m hm => ⟨?_, ?_⟩) k
  · have h1 := (Grid.Diagram.mem_maslovPiece_iff G).1 (h.d_mem_grade (G.maslov x)
      (Finsupp.single x 1) (Submodule.subset_span ⟨x, 0, by simp, by simp⟩)) y m hm
    rw [← h1, Finsupp.degree_eq_sum]
    push_cast
    rfl
  · have h1 := (Grid.Diagram.mem_alexanderFiltration_iff G (ZMod 2)).1
      (h.d_mem_level (G.alexander x) (Finsupp.single x 1)
        (Submodule.subset_span ⟨x, 0, by simp, by simp⟩)) y m hm
    have h2 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => h1 c
    have h3 : ∑ c, ∑ i ∈ G.columns c, (m i : ℚ) = m.degree := by
      rw [Finsupp.degree_eq_sum, Nat.cast_sum]
      exact Finset.sum_fiberwise _ _ _
    rw [Finset.sum_sub_distrib, h3, ← G.totalAlexander_cast, ← G.totalAlexander_cast] at h2
    exact_mod_cast h2

/-- **Example (`Ĉ(G)`).** For every grid diagram of a knot and every column, `Ĉ(G)` is filtered
chain homotopy equivalent to a filtered complex. -/
theorem exists_filteredComplex_hat {n : ℕ} {G : Grid.Diagram n}
    {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : G.Presents K) (i : Fin n) :
    ∃ C : FilteredComplex, FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i)
      (hatDifferential G i) C.grading C.filtration C.d :=
  let ⟨C, hC, _⟩ := exists_hatModel hG i
  ⟨C, hC⟩

universe u v v' w w'

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {g : σ → ι → ℚ} {A : Type v}
  {B : Type v'} [AddCommGroup A] [Module k A] [Module (MvPolynomial σ k) A]
  [IsScalarTower k (MvPolynomial σ k) A] [AddCommGroup B] [Module k B]
  [Module (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
  {gA : ℤ → Submodule k A} {lA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
  {dA : A →ₗ[MvPolynomial σ k] A} {gB : ℤ → Submodule k B}
  {lB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}

/-- A filtered chain complex over `k[U_i : i ∈ σ]` is one over the constants `k`. -/
theorem isComplex_of_isFilteredComplex
    (h : Grid.IsFilteredComplex g (fun e => (gA e).toAddSubgroup) lA dA) :
    FilteredHomotopyEquivalent.IsComplex gA (fun s => (lA s).restrictScalars k)
      (dA.restrictScalars k) := by
  refine ⟨GradedModule.isInternal_of_coe_eq (fun _ => rfl) h.grade_isInternal,
    fun s t hst => h.level_mono s t hst,
    h.exists_level_eq_top.imp fun s₀ hs s hss => by simp [hs s hss], fun s v hv => ?_,
    h.d_mem_level, h.d_mem_grade, congrArg (LinearMap.restrictScalars k) h.d_comp_d⟩
  exact (iSup_le fun e => fun x hx => Submodule.mem_iSup_of_mem e hx :
    (⨆ e, (lA s).toAddSubgroup ⊓ (gA e).toAddSubgroup) ≤
      (⨆ e, (lA s).restrictScalars k ⊓ gA e).toAddSubgroup) (h.level_le_iSup_inf_grade s hv)

/-- **The source's relation.** Complexes over `k[U_i : i ∈ σ]` that are filtered chain homotopy
equivalent over that ring are so over the constants `k`. -/
theorem of_floerAnalysis
    (h : FloerAnalysis.FilteredHomotopyEquivalent g (fun e => (gA e).toAddSubgroup) lA dA
      (fun e => (gB e).toAddSubgroup) lB dB) :
    FilteredHomotopyEquivalent gA (fun s => (lA s).restrictScalars k) (dA.restrictScalars k)
      gB (fun s => (lB s).restrictScalars k) (dB.restrictScalars k) := by
  obtain ⟨hA, hB, f, f', H, H', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨isComplex_of_isFilteredComplex hA, isComplex_of_isFilteredComplex hB,
    f.restrictScalars k, f'.restrictScalars k, H.restrictScalars k, H'.restrictScalars k,
    h1, h2, h3, h4, h5, h6, h7, h8, congrArg (LinearMap.restrictScalars k) h9,
    congrArg (LinearMap.restrictScalars k) h10, congrArg (LinearMap.restrictScalars k) h11,
    congrArg (LinearMap.restrictScalars k) h12⟩

/-- Where the variables act by zero a polynomial acts by its constant term. -/
theorem smul_eq_constantCoeff_smul (hA : ∀ i (a : A), (MvPolynomial.X i : MvPolynomial σ k) • a = 0)
    (p : MvPolynomial σ k) (a : A) : p • a = MvPolynomial.constantCoeff p • a := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.constantCoeff_C, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
  | add p q hp hq => rw [add_smul, hp, hq, map_add, add_smul]
  | mul_X p i _ => rw [mul_smul, hA, smul_zero, map_mul, MvPolynomial.constantCoeff_X, mul_zero,
      zero_smul]

/-- Where the variables act by zero the maps linear over the constants are linear over the
polynomial ring. -/
theorem exists_restrictScalars_eq
    (hA : ∀ i (a : A), (MvPolynomial.X i : MvPolynomial σ k) • a = 0)
    (hB : ∀ i (b : B), (MvPolynomial.X i : MvPolynomial σ k) • b = 0) (f : A →ₗ[k] B) :
    ∃ F : A →ₗ[MvPolynomial σ k] B, F.restrictScalars k = f :=
  ⟨{ toFun := f
     map_add' := f.map_add
     map_smul' := fun p a => by
      rw [smul_eq_constantCoeff_smul hA, map_smul, RingHom.id_apply,
        smul_eq_constantCoeff_smul hB] }, rfl⟩

/-- For complexes on which the variables act by zero the laws over the constants and over the
polynomial ring agree. -/
theorem isComplex_iff_isFilteredComplex (hg : ∀ i, 0 ≤ g i)
    (hA : ∀ i (a : A), (MvPolynomial.X i : MvPolynomial σ k) • a = 0) :
    FilteredHomotopyEquivalent.IsComplex gA (fun s => (lA s).restrictScalars k)
        (dA.restrictScalars k) ↔
      Grid.IsFilteredComplex g (fun e => (gA e).toAddSubgroup) lA dA := by
  refine ⟨fun h => ?_, isComplex_of_isFilteredComplex⟩
  refine ⟨hg, GradedModule.isInternal_of_coe_eq (fun _ => rfl) h.1, fun r e m hm => ?_,
    fun i e m _ => ?_, fun s t hst => h.2.1 hst, fun i s m _ => ?_,
    h.2.2.1.imp fun s₀ hs s hss => Submodule.restrictScalars_injective k _ _ (by simp [hs s hss]),
    fun s v hv => ?_, h.2.2.2.2.1, h.2.2.2.2.2.1,
    LinearMap.restrictScalars_injective k h.2.2.2.2.2.2⟩
  · rw [smul_eq_constantCoeff_smul hA]
    exact Submodule.smul_mem _ _ hm
  · rw [hA]
    exact zero_mem _
  · rw [hA]
    exact zero_mem _
  · refine Submodule.iSup_induction' _
      (motive := fun x _ => x ∈ ⨆ e, (lA s).toAddSubgroup ⊓ (gA e).toAddSubgroup)
      (fun e x hx => AddSubgroup.mem_iSup_of_mem e hx) (zero_mem _)
      (fun x y _ _ => add_mem) (h.2.2.2.1 s hv)

/-- **The source's relation, with the variables set to zero.** For complexes over `k[U_i : i ∈ σ]`
on which the variables act by zero, filtered chain homotopy equivalence over that ring is the
relation over the constants `k`. -/
theorem iff_floerAnalysis (hg : ∀ i, 0 ≤ g i)
    (hA : ∀ i (a : A), (MvPolynomial.X i : MvPolynomial σ k) • a = 0)
    (hB : ∀ i (b : B), (MvPolynomial.X i : MvPolynomial σ k) • b = 0) :
    FilteredHomotopyEquivalent gA (fun s => (lA s).restrictScalars k) (dA.restrictScalars k)
        gB (fun s => (lB s).restrictScalars k) (dB.restrictScalars k) ↔
      FloerAnalysis.FilteredHomotopyEquivalent g (fun e => (gA e).toAddSubgroup) lA dA
        (fun e => (gB e).toAddSubgroup) lB dB := by
  refine ⟨?_, of_floerAnalysis⟩
  rintro ⟨h, h', f, f', H, H', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨f, rfl⟩ := exists_restrictScalars_eq hA hB f
  obtain ⟨f', rfl⟩ := exists_restrictScalars_eq hB hA f'
  obtain ⟨H, rfl⟩ := exists_restrictScalars_eq hA hA H
  obtain ⟨H', rfl⟩ := exists_restrictScalars_eq hB hB H'
  exact ⟨(isComplex_iff_isFilteredComplex hg hA).1 h, (isComplex_iff_isFilteredComplex hg hB).1 h',
    f, f', H, H', h1, h2, h3, h4, h5, h6, h7, h8, LinearMap.restrictScalars_injective k h9,
    LinearMap.restrictScalars_injective k h10, LinearMap.restrictScalars_injective k h11,
    LinearMap.restrictScalars_injective k h12⟩

omit [Module k A] [IsScalarTower k (MvPolynomial σ k) A] in
open GradedModule in
/-- The homogeneous components of a member of `(U)^n A` lie in `(U)^n A`, for `(U)` the ideal
generated by the variables. -/
theorem component_mem_smul_top {grade : ℤ → AddSubgroup A}
    (h : Grid.IsFilteredComplex g grade lA dA)
    {I : Ideal (MvPolynomial σ k)} (hI : I = Ideal.span (Set.range MvPolynomial.X)) (n : ℕ) (e : ℤ)
    (x : A) (hx : x ∈ (I ^ n • ⊤ : Submodule (MvPolynomial σ k) A)) :
    component h.grade_isInternal e x ∈ (I ^ n • ⊤ : Submodule (MvPolynomial σ k) A) := by
  have hc (i : σ) (e : ℤ) (m : A) :
      component h.grade_isInternal e ((MvPolynomial.X i : MvPolynomial σ k) • m) =
        (MvPolynomial.X i : MvPolynomial σ k) • component h.grade_isInternal (e + 2) m := by
    obtain ⟨s, hs⟩ := exists_sum_component h.grade_isInternal m
    rw [← hs]
    simp only [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := component_mem h.grade_isInternal j m
    rcases eq_or_ne j (e + 2) with rfl | hne
    · rw [component_of_mem _ hj, component_of_mem]
      simpa using h.X_smul_mem_grade i _ _ hj
    · rw [component_of_mem_ne _ hj hne, smul_zero,
        component_of_mem_ne _ (h.X_smul_mem_grade i _ _ hj) (by omega)]
  induction n generalizing e x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Submodule.mul_smul] at hx ⊢
    refine Submodule.smul_induction_on hx (fun r hr m hm => ?_) fun x y hx hy => ?_
    · rw [hI] at hr
      induction hr using Submodule.span_induction generalizing m with
      | mem r hr =>
        obtain ⟨i, rfl⟩ := hr
        rw [hc]
        exact Submodule.smul_mem_smul (hI ▸ Submodule.subset_span ⟨i, rfl⟩) (ih _ _ hm)
      | zero => simp
      | add r r' _ _ h1 h2 => rw [add_smul, map_add]; exact add_mem (h1 m hm) (h2 m hm)
      | smul c r _ h1 =>
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact h1 _ (Submodule.smul_mem _ _ hm)
    · rw [map_add]
      exact add_mem hx hy

omit [Module k A] [IsScalarTower k (MvPolynomial σ k) A] in
/-- A filtered complex modulo a power of the ideal of the variables is a filtered complex. -/
theorem isFilteredComplex_quotient {grade : ℤ → AddSubgroup A}
    (h : Grid.IsFilteredComplex g grade lA dA)
    {I : Ideal (MvPolynomial σ k)} (hI : I = Ideal.span (Set.range MvPolynomial.X)) (n : ℕ) :
    Grid.IsFilteredComplex g
      (fun e => (grade e).map (Submodule.mkQ (I ^ n • ⊤ : Submodule _ A)).toAddMonoidHom)
      (fun s => (lA s).map (Submodule.mkQ (I ^ n • ⊤ : Submodule _ A)))
      (dA.reduceModIdeal (I ^ n)) where
  weight_nonneg := h.weight_nonneg
  grade_isInternal := GradedModule.isInternal_quotientDeg h.grade_isInternal _
    fun e x => component_mem_smul_top h hI n e x
  C_smul_mem_grade a e := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨_, h.C_smul_mem_grade a e m hm, rfl⟩
  X_smul_mem_grade i e := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨_, h.X_smul_mem_grade i e m hm, rfl⟩
  level_mono s t hst := Submodule.map_mono (h.level_mono s t hst)
  X_smul_mem_level i s := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨_, h.X_smul_mem_level i s m hm, rfl⟩
  exists_level_eq_top := h.exists_level_eq_top.imp fun s₀ hs s hss => by
    rw [hs s hss, Submodule.map_top, Submodule.range_mkQ]
  level_le_iSup_inf_grade s := by
    rintro _ ⟨m, hm, rfl⟩
    refine AddSubgroup.iSup_induction (fun e => (lA s).toAddSubgroup ⊓ grade e)
      (C := fun x => Submodule.mkQ (I ^ n • ⊤ : Submodule _ A) x ∈ _)
      (h.level_le_iSup_inf_grade s hm) (fun e x hx => ?_) ?_ fun x y hx hy => ?_
    · exact AddSubgroup.mem_iSup_of_mem e ⟨⟨x, hx.1, rfl⟩, x, hx.2, rfl⟩
    · rw [map_zero]
      exact zero_mem _
    · rw [map_add]
      exact add_mem hx hy
  d_mem_level s := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨_, h.d_mem_level s m hm, rfl⟩
  d_mem_grade e := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨_, h.d_mem_grade e m hm, rfl⟩
  d_comp_d := Submodule.linearMap_qext _ <| LinearMap.ext fun x =>
    congrArg (Submodule.mkQ _) (LinearMap.congr_fun h.d_comp_d x)

/-- **The source's relation, modulo the variables.** Complexes over `k[U_i : i ∈ σ]` that are
filtered chain homotopy equivalent over that ring are so over `k` modulo every power of the ideal
of the variables; for the first power the variables are set to zero. -/
theorem quotient_of_floerAnalysis
    (h : FloerAnalysis.FilteredHomotopyEquivalent g (fun e => (gA e).toAddSubgroup) lA dA
      (fun e => (gB e).toAddSubgroup) lB dB)
    {I : Ideal (MvPolynomial σ k)} (hI : I = Ideal.span (Set.range MvPolynomial.X)) (n : ℕ) :
    FilteredHomotopyEquivalent
      (fun e => (gA e).map ((Submodule.mkQ (I ^ n • ⊤ : Submodule _ A)).restrictScalars k))
      (fun s => ((lA s).map (Submodule.mkQ _)).restrictScalars k)
      ((dA.reduceModIdeal (I ^ n)).restrictScalars k)
      (fun e => (gB e).map ((Submodule.mkQ (I ^ n • ⊤ : Submodule _ B)).restrictScalars k))
      (fun s => ((lB s).map (Submodule.mkQ _)).restrictScalars k)
      ((dB.reduceModIdeal (I ^ n)).restrictScalars k) := by
  obtain ⟨hA, hB, f, f', H, H', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨isComplex_of_isFilteredComplex (isFilteredComplex_quotient hA hI n),
    isComplex_of_isFilteredComplex (isFilteredComplex_quotient hB hI n),
    (f.reduceModIdeal (I ^ n)).restrictScalars k, (f'.reduceModIdeal (I ^ n)).restrictScalars k,
    (H.reduceModIdeal (I ^ n)).restrictScalars k, (H'.reduceModIdeal (I ^ n)).restrictScalars k,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro e _ ⟨a, ha, rfl⟩; exact ⟨_, h1 e a ha, rfl⟩
  · rintro e _ ⟨a, ha, rfl⟩; exact ⟨_, h2 e a ha, rfl⟩
  · rintro e _ ⟨a, ha, rfl⟩; exact ⟨_, h3 e a ha, rfl⟩
  · rintro e _ ⟨a, ha, rfl⟩; exact ⟨_, h4 e a ha, rfl⟩
  · rintro e _ ⟨a, ha, rfl⟩; exact ⟨_, h5 e a ha, rfl⟩
  · rintro e _ ⟨a, ha, rfl⟩; exact ⟨_, h6 e a ha, rfl⟩
  · rintro e _ ⟨a, ha, rfl⟩; exact ⟨_, h7 e a ha, rfl⟩
  · rintro e _ ⟨a, ha, rfl⟩; exact ⟨_, h8 e a ha, rfl⟩
  all_goals
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  · exact congrArg (Submodule.mkQ _) (LinearMap.congr_fun h9 x)
  · exact congrArg (Submodule.mkQ _) (LinearMap.congr_fun h10 x)
  · exact congrArg (Submodule.mkQ _) (LinearMap.congr_fun h11 x)
  · exact congrArg (Submodule.mkQ _) (LinearMap.congr_fun h12 x)

end Comparison

end FilteredComplexTest

end GridConcordance

namespace GridConcordance.TensorDualTest

/-- The interval within one level is equivalent to the complex without generators, though the two
are not isomorphic. -/
theorem interval_self_equivalent_empty (m a : ℤ) :
    ∃ Z : FilteredComplex, IsEmpty Z.Generator ∧ (intervalComplex m a a le_rfl).Equivalent Z := by
  let Z : FilteredComplex :=
    { Generator := Empty
      finite_generator := inferInstance
      maslov := Empty.elim
      level := Empty.elim
      d := 0
      d_comp_d := by simp
      maslov_of_mem_support := fun x => x.elim
      level_le_of_mem_support := fun x => x.elim }
  refine ⟨Z, (inferInstance : IsEmpty Empty), ?_⟩
  refine ⟨(intervalComplex m a a le_rfl).isComplex, Z.isComplex, 0, 0,
    (Finsupp.lsingle (0 : Fin 2)).comp (Finsupp.lapply (1 : Fin 2)), 0,
    fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, fun e v hv x hx => ?_,
    fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _,
    fun s v hv x hx => ?_, fun _ _ _ => zero_mem _, by simp, by simp, ?_, ?_⟩
  · obtain rfl : x = (0 : Fin 2) := by simpa using Finsupp.support_single_subset hx
    have h1 : v (1 : Fin 2) ≠ 0 := fun h => by simp [h] at hx
    have he : m = e := @hv (1 : Fin 2) (Finsupp.mem_support_iff.2 h1)
    exact show m + 1 = e + 1 by rw [he]
  · obtain rfl : x = (0 : Fin 2) := by simpa using Finsupp.support_single_subset hx
    have h1 : v (1 : Fin 2) ≠ 0 := fun h => by simp [h] at hx
    exact @hv (1 : Fin 2) (Finsupp.mem_support_iff.2 h1)
  · refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
    fin_cases i <;> simp [intervalD_single, ZModModule.neg_eq_self]
  · exact LinearMap.ext fun v => Subsingleton.elim (α := Empty →₀ ZMod 2) _ _

/-- Equivalent complexes have the same Euler characteristic. -/
theorem eulerCharacteristic_eq_of_equivalent {C C' : FilteredComplex} (h : C.Equivalent C') :
    C.eulerCharacteristic = C'.eulerCharacteristic := by
  have hd : ∀ m, ∀ x ∈ C.grading m, C.d x ∈ C.grading (m - 1) := fun m =>
    (FilteredComplexTest.d_mem C 0 m).2
  exact (gradedEulerChar_pieceHomology_eq_eulerCharacteristic hd
    (FilteredComplex.Equivalent.refl C)).symm.trans
    (gradedEulerChar_pieceHomology_eq_eulerCharacteristic hd h)

/-- The complex with one generator in grading and level `0` is a unit for the tensor product. -/
theorem tensor_point_equivalent (C : FilteredComplex) :
    (C.tensor (FilteredComplex.point 0 0)).Equivalent C := by
  refine FilteredComplex.Equivalent.of_generatorEquiv (Equiv.prodUnique C.Generator Unit)
    (fun x => (add_zero _).symm) (fun x => (add_zero _).symm) fun x => ?_
  refine (congrArg (Finsupp.mapDomain (Equiv.prodUnique C.Generator Unit))
    (FilteredComplex.tensorD_single C (FilteredComplex.point 0 0) x)).trans ?_
  simp only [LinearMap.zero_apply, map_zero, add_zero, Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_id

/-- Tensoring with one generator in grading `M` and level `A` shifts both. -/
theorem eulerCharacteristic_tensor_point (C : FilteredComplex) (M A : ℤ) :
    (C.tensor (FilteredComplex.point M A)).eulerCharacteristic =
      C.eulerCharacteristic * ((M.negOnePow : ℤ) • LaurentPolynomial.T A) := by
  rw [eulerCharacteristic_tensor]
  refine congrArg (C.eulerCharacteristic * ·) ((finsum_eq_sum_of_fintype (α := Unit) _).trans ?_)
  simp

/-- The factor with generators in `(0, 0)` and `(-1, -1)`, one for each further pair of
basepoints, multiplies the Euler characteristic by `1 - T⁻¹`. -/
theorem eulerCharacteristic_tensor_wPower_one (C : FilteredComplex) :
    (C.tensor (wPower 1)).eulerCharacteristic =
      C.eulerCharacteristic * (1 - LaurentPolynomial.T (-1)) := by
  rw [eulerCharacteristic_tensor]
  refine congrArg (C.eulerCharacteristic * ·)
    ((finsum_eq_sum_of_fintype (α := Fin 1 → Bool) _).trans ?_)
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
  simp [wPower, lowCount, Int.negOnePow_def, sub_eq_add_neg, add_comm]

/-- The differential of the product of the trefoil and its dual, on pairs of indices. -/
noncomputable def trefoilDualD :
    (Fin 3 × Fin 3 →₀ ZMod 2) →ₗ[ZMod 2] (Fin 3 × Fin 3 →₀ ZMod 2) :=
  trefoilComplex.tensorD trefoilComplex.dual

/-- The differential of the product of the trefoil and its dual. -/
theorem d_trefoil_tensor_dual (v : Fin 3 × Fin 3 →₀ ZMod 2) :
    trefoilDualD v =
      (Finsupp.single (2, 0) (v (1, 0)) + Finsupp.single (0, 1) (v (0, 2)) +
        Finsupp.single (1, 1) (v (1, 2)) + Finsupp.single (2, 1) (v (1, 1) + v (2, 2)) +
        Finsupp.single (2, 2) (v (1, 2)) : Fin 3 × Fin 3 →₀ ZMod 2) := by
  have hd (k i : Fin 3) :
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun y : Fin 3 => (k, y))
          (trefoilComplex.dualD (Finsupp.single i 1)) =
        if i = 2 then Finsupp.single (k, 1) 1 else 0 := by
    have e : trefoilComplex.dualD (Finsupp.single i 1) =
        (if i = 2 then Finsupp.single 1 1 else 0 : Fin 3 →₀ ZMod 2) := by
      refine Finsupp.ext fun (j : Fin 3) => (d_dual_single_apply trefoilComplex j i).trans ?_
      change _ = (if i = 2 then Finsupp.single 1 1 else 0 : Fin 3 →₀ ZMod 2) j
      fin_cases i <;> fin_cases j <;> simp [trefoilD_single]
    rw [e]
    split_ifs <;> simp
  have key (k i : Fin 3) : trefoilDualD (Finsupp.single (k, i) 1) =
      Finsupp.mapDomain (fun x : Fin 3 => (x, i)) (trefoilD (Finsupp.single k 1)) +
        if i = 2 then Finsupp.single (k, 1) 1 else 0 :=
    (FilteredComplex.tensorD_single trefoilComplex trefoilComplex.dual (k, i)).trans
      (congrArg (_ + ·) (hd k i))
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, hv, hw]
    simp only [Finsupp.add_apply, Finsupp.single_add]
    abel
  | single p r =>
    obtain ⟨k, i⟩ := p
    rw [← mul_one r, ← smul_eq_mul (a := r), ← Finsupp.smul_single, map_smul, key]
    fin_cases k <;> fin_cases i <;>
      simp [trefoilD_single, Finsupp.smul_single, smul_add, add_comm]

/-- The product of the trefoil and its dual has least level `0`, as for a slice knot. -/
theorem isLeast_trefoil_tensor_dual :
    IsLeast {k | _root_.FilteredComplex.inducedFiltration
      (trefoilComplex.tensor trefoilComplex.dual).d
      (trefoilComplex.tensor trefoilComplex.dual).filtration k ≠ ⊥} 0 := by
  rw [_root_.FilteredComplex.isLeast_inducedFiltration_ne_bot_iff _ (monotone_filtration _)]
  refine ⟨⟨(Finsupp.single (0, 0) 1 : Fin 3 × Fin 3 →₀ ZMod 2), ?_, ?_, ?_⟩, ?_⟩
  · exact Finsupp.single_mem_supported (R := ZMod 2) 1 (show (1 : ℤ) + -1 ≤ 0 from le_rfl)
  · change trefoilDualD (Finsupp.single (0, 0) 1 : Fin 3 × Fin 3 →₀ ZMod 2) =
      (0 : Fin 3 × Fin 3 →₀ ZMod 2)
    rw [d_trefoil_tensor_dual]
    simp
  · rintro ⟨(v : Fin 3 × Fin 3 →₀ ZMod 2), hv⟩
    have hv' : trefoilDualD v =
        (Finsupp.single (0, 0) 1 : Fin 3 × Fin 3 →₀ ZMod 2) := hv
    have h := DFunLike.congr_fun ((d_trefoil_tensor_dual v).symm.trans hv') (0, 0)
    simp at h
  · intro (v : Fin 3 × Fin 3 →₀ ZMod 2) hv hd
    have hd' : trefoilDualD v = (0 : Fin 3 × Fin 3 →₀ ZMod 2) := hd
    have hz (p : Fin 3 × Fin 3)
        (hp : 0 ≤ (![1, 0, -1] : Fin 3 → ℤ) p.1 + -(![1, 0, -1] : Fin 3 → ℤ) p.2) : v p = 0 :=
      Finsupp.notMem_support_iff.1 fun h => absurd
        (show (![1, 0, -1] : Fin 3 → ℤ) p.1 + -(![1, 0, -1] : Fin 3 → ℤ) p.2 ≤ 0 - 1 from hv h)
        (by omega)
    have ha : v (1, 0) = 0 := by
      simpa using DFunLike.congr_fun ((d_trefoil_tensor_dual v).symm.trans hd') (2, 0)
    refine ⟨(Finsupp.single (1, 0) (v (2, 0)) + Finsupp.single (1, 1) (v (2, 1)) :
      Fin 3 × Fin 3 →₀ ZMod 2), (d_trefoil_tensor_dual _).trans
      (Finsupp.ext fun (p : Fin 3 × Fin 3) => ?_)⟩
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> simp [ha, hz (0, 0) (by decide), hz (0, 1) (by decide),
      hz (0, 2) (by decide), hz (1, 1) (by decide), hz (1, 2) (by decide), hz (2, 2) (by decide)]

/-- The differential has rank at most half the number of generators, boundaries being cycles. -/
theorem two_mul_finrank_range_le (C : FilteredComplex) :
    2 * Module.finrank (ZMod 2) (LinearMap.range C.d) ≤ Nat.card C.Generator := by
  have := Fact.mk Nat.prime_two
  have := Fintype.ofFinite C.Generator
  have h := C.d.finrank_range_add_finrank_ker
  have hle := Submodule.finrank_mono (LinearMap.range_le_ker_iff.2 C.d_comp_d)
  rw [Module.finrank_finsupp_self, Fintype.card_eq_nat_card] at h
  omega

/-- Tensor products of equivalent complexes are equivalent. -/
theorem tensor_congr {C C' D D' : FilteredComplex} (h : C.Equivalent C') (h' : D.Equivalent D') :
    (C.tensor D).Equivalent (C'.tensor D') := by
  have e := filteredHomotopyEquivalent_tensor_complex (dgA := C.maslov) (lA := C.level)
    (dgB := D.maslov) (lB := D.level) h h'
  rw [tensorBoundary_eq_tensorD] at e
  exact e

/-- The tensor product is associative. -/
theorem tensor_assoc (C C' C'' : FilteredComplex) :
    ((C.tensor C').tensor C'').Equivalent (C.tensor (C'.tensor C'')) := by
  refine FilteredComplex.Equivalent.of_generatorEquiv
    (Equiv.prodAssoc C.Generator C'.Generator C''.Generator)
    (fun x => (add_assoc _ _ _).symm) (fun x => (add_assoc _ _ _).symm) ?_
  rintro ⟨⟨x, y⟩, z⟩
  refine (congrArg _ ((FilteredComplex.tensorD_single (C.tensor C') C'' ((x, y), z)).trans
    (congrArg (fun t : C.Generator × C'.Generator →₀ ZMod 2 =>
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun q : C.Generator × C'.Generator => (q, z)) t + _)
      (FilteredComplex.tensorD_single C C' (x, y))))).trans ?_
  refine Eq.trans ?_ ((FilteredComplex.tensorD_single C (C'.tensor C'') (x, (y, z))).trans
    (congrArg (fun t : C'.Generator × C''.Generator →₀ ZMod 2 => _ +
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun q : C'.Generator × C''.Generator => (x, q)) t)
      (FilteredComplex.tensorD_single C' C'' (y, z)))).symm
  change Finsupp.mapDomain (Equiv.prodAssoc C.Generator C'.Generator C''.Generator)
      (Finsupp.mapDomain (fun q : C.Generator × C'.Generator => (q, z))
        (Finsupp.mapDomain (fun a : C.Generator => (a, y)) (C.d (Finsupp.single x 1)) +
          Finsupp.mapDomain (fun b : C'.Generator => (x, b)) (C'.d (Finsupp.single y 1))) +
        Finsupp.mapDomain (fun c : C''.Generator => ((x, y), c)) (C''.d (Finsupp.single z 1))) =
    Finsupp.mapDomain (fun a : C.Generator => (a, (y, z))) (C.d (Finsupp.single x 1)) +
      Finsupp.mapDomain (fun q : C'.Generator × C''.Generator => (x, q))
        (Finsupp.mapDomain (fun b : C'.Generator => (b, z)) (C'.d (Finsupp.single y 1)) +
          Finsupp.mapDomain (fun c : C''.Generator => (y, c)) (C''.d (Finsupp.single z 1)))
  simp only [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp]
  exact add_assoc _ _ _

/-- Every complex is equivalent to one whose differential strictly lowers the level. -/
theorem exists_reduced (C : FilteredComplex) :
    ∃ C' : FilteredComplex, C.Equivalent C' ∧
      ∀ x, ∀ y ∈ (C'.d (Finsupp.single x 1)).support, C'.level y < C'.level x :=
  C.exists_reduced_equivalent

/-- The Euler characteristic is the signed sum of the dimensions of the homology of the
associated graded complex, in each degree and level. -/
theorem eulerCharacteristic_eq_gradedEulerChar (C : FilteredComplex) :
    C.eulerCharacteristic = Module.gradedEulerChar (ZMod 2)
      (fun m a : ℤ => GradedPieceHomology C.grading C.filtration C.d m a) :=
  (gradedEulerChar_pieceHomology_eq_eulerCharacteristic
    (fun m => (FilteredComplexTest.d_mem C 0 m).2) (FilteredComplex.Equivalent.refl C)).symm

/-- The dimension of the homology in degree `e`: cycles minus boundaries. -/
noncomputable def betti (C : FilteredComplex) (e : ℤ) : ℤ :=
  Module.finrank (ZMod 2) ↥(LinearMap.ker C.d ⊓ C.grading e) -
    Module.finrank (ZMod 2) ↥((C.grading (e + 1)).map C.d)

/-- The dimension of the homology of the dual in degree `-e` is that of the complex in degree
`e`. -/
theorem betti_dual (C : FilteredComplex) (e : ℤ) : betti C.dual (-e) = betti C e := by
  classical
  have := Fact.mk Nat.prime_two
  have := Fintype.ofFinite C.Generator
  let deg : C.Generator → ℤ := fun x => -C.maslov x
  have rk (g : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2))
      (w : C.Generator → ℤ) (j : ℤ) :
      (Finsupp.supported (ZMod 2) (ZMod 2) {x | w x = j}).map g =
        LinearMap.range (g ∘ₗ degreeProjection w j) := by
    rw [LinearMap.range_comp, range_degreeProjection]
  have nullity (g : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2))
      (S : Submodule (ZMod 2) (C.Generator →₀ ZMod 2)) :
      Module.finrank (ZMod 2) ↥(LinearMap.ker g ⊓ S) + Module.finrank (ZMod 2) ↥(S.map g) =
        Module.finrank (ZMod 2) ↥S := by
    have h := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) (V := S) (g ∘ₗ S.subtype)
    rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
      (Submodule.equivMapOfInjective _ S.injective_subtype _).finrank_eq,
      Submodule.map_comap_subtype] at h
    rw [inf_comm, add_comm]
    exact h
  have hset (j : ℤ) : {x | deg x = -j} = {x | C.maslov x = j} := Set.ext fun x => by
    change -C.maslov x = -j ↔ C.maslov x = j
    omega
  have hdual (j : ℤ) :
      Module.finrank (ZMod 2) ↥((Finsupp.supported (ZMod 2) (ZMod 2)
        {x | deg x = -j + 1}).map C.dualD) =
      Module.finrank (ZMod 2) ↥((Finsupp.supported (ZMod 2) (ZMod 2)
        {x | C.maslov x = j}).map C.d) := by
    rw [rk, rk, ← finrank_range_transposeMap (C.d ∘ₗ degreeProjection C.maslov j)]
    refine congrArg (fun g => Module.finrank (ZMod 2) (LinearMap.range g)) ?_
    refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring (Finsupp.ext fun x => ?_)
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [transposeMap_single_apply, degreeProjection_single, LinearMap.comp_apply,
      degreeProjection_single]
    have hd := d_dual_single_apply C x y
    by_cases h : C.d (Finsupp.single x 1) y = 0
    · split_ifs <;> simp_all
    · have hm := C.maslov_of_mem_support x y (Finsupp.mem_support_iff.2 h)
      have hy : deg y = -C.maslov y := rfl
      split_ifs <;> first
        | exact hd
        | omega
        | simp
  have n1 := nullity C.d (Finsupp.supported (ZMod 2) (ZMod 2) {x | C.maslov x = e})
  have n2 := nullity C.dualD (Finsupp.supported (ZMod 2) (ZMod 2) {x | deg x = -e})
  have d1 := hdual e
  have d2 := hdual (e + 1)
  rw [show -(e + 1) + 1 = -e by ring, hset] at d2
  rw [hset] at n2
  change (Module.finrank (ZMod 2) ↥(LinearMap.ker C.dualD ⊓
      Finsupp.supported (ZMod 2) (ZMod 2) {x | deg x = -e}) : ℤ) -
      Module.finrank (ZMod 2) ↥((Finsupp.supported (ZMod 2) (ZMod 2)
        {x | deg x = -e + 1}).map C.dualD) =
    (Module.finrank (ZMod 2) ↥(LinearMap.ker C.d ⊓
      Finsupp.supported (ZMod 2) (ZMod 2) {x | C.maslov x = e}) : ℤ) -
      Module.finrank (ZMod 2) ↥((Finsupp.supported (ZMod 2) (ZMod 2)
        {x | C.maslov x = e + 1}).map C.d)
  rw [hset]
  omega

end GridConcordance.TensorDualTest
