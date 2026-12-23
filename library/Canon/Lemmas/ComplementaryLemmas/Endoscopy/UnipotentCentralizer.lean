import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Topology.Instances.Matrix

/-!
# The centraliser of a unipotent matrix in `GL₂(ℂ)`

The centraliser of the matrix `u` with rows `(1, 1)`, `(0, 1)` in `GL₂(ℂ)` is connected and
commutative, so it is the identity component of the centraliser of one of its central elements. It
is not the dual group of a reductive group, since `u` is not semisimple.
-/

open Matrix

noncomputable section

namespace ComplementaryLemmas.UnipotentCentralizer

/-- The unipotent matrix `u` with rows `(1, 1)` and `(0, 1)`. -/
def u : GL (Fin 2) ℂ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- A matrix commutes with `u` exactly when its rows are `(a, b)` and `(0, a)`. -/
theorem mem_centralizer_iff (g : GL (Fin 2) ℂ) :
    g ∈ Subgroup.centralizer {u} ↔ g.1 1 0 = 0 ∧ g.1 0 0 = g.1 1 1 := by
  rw [Subgroup.mem_centralizer_singleton_iff, Units.ext_iff, Units.val_mul, Units.val_mul]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [u, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    exact ⟨h00, by linear_combination h01⟩
  · rintro ⟨h1, h2⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, add_comm]

/-- The centraliser of `u` is commutative. -/
theorem mul_comm_of_mem {g h : GL (Fin 2) ℂ} (hg : g ∈ Subgroup.centralizer {u})
    (hh : h ∈ Subgroup.centralizer {u}) : g * h = h * g := by
  obtain ⟨g1, g2⟩ := (mem_centralizer_iff g).1 hg
  obtain ⟨h1, h2⟩ := (mem_centralizer_iff h).1 hh
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, g1, g2, h1, h2] <;> ring

/-- The centraliser of `u` is connected. -/
theorem isPreconnected_centralizer :
    IsPreconnected (Subgroup.centralizer {u} : Set (GL (Fin 2) ℂ)) := by
  let f : ℂ × ℂ → GL (Fin 2) ℂ := fun x =>
    ⟨!![Complex.exp x.1, x.2; 0, Complex.exp x.1],
      !![Complex.exp (-x.1), -(Complex.exp (-x.1) * x.2 * Complex.exp (-x.1));
        0, Complex.exp (-x.1)],
      by
        have h : Complex.exp x.1 * Complex.exp (-x.1) = 1 := by rw [← Complex.exp_add]; simp
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]
        linear_combination (-x.2 * Complex.exp (-x.1)) * h,
      by
        have h : Complex.exp (-x.1) * Complex.exp x.1 = 1 := by rw [← Complex.exp_add]; simp
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h]
        linear_combination (-Complex.exp (-x.1) * x.2) * h⟩
  have hf : Continuous f := by
    refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
    · fin_cases i <;> fin_cases j
      exacts [Complex.continuous_exp.comp continuous_fst, continuous_snd, continuous_const,
        Complex.continuous_exp.comp continuous_fst]
    · have he : Continuous fun x : ℂ × ℂ => Complex.exp (-x.1) :=
        Complex.continuous_exp.comp continuous_fst.neg
      fin_cases i <;> fin_cases j
      exacts [he, ((he.mul continuous_snd).mul he).neg, continuous_const, he]
  have h := (convex_univ (𝕜 := ℝ) (E := ℂ × ℂ)).isPreconnected.image f hf.continuousOn
  convert h using 1
  ext g
  rw [SetLike.mem_coe, mem_centralizer_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : g.1 1 1 ≠ 0 := by
      intro h0
      have := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
      rw [Matrix.det_fin_two, h1, h0] at this
      simp at this
    refine ⟨(Complex.log (g.1 1 1), g.1 0 1), trivial, Units.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, h1, h2, Complex.exp_log h0]
  · rintro ⟨x, -, rfl⟩
    exact ⟨rfl, rfl⟩

/-- The centraliser of `u` is its own identity component. -/
theorem connectedComponentIn_centralizer :
    connectedComponentIn (Subgroup.centralizer {u} : Set (GL (Fin 2) ℂ)) 1 =
      Subgroup.centralizer {u} :=
  isPreconnected_centralizer.connectedComponentIn (one_mem _)

/-- The matrix `u` is not semisimple. -/
theorem not_isSemisimple : ¬ Module.End.IsSemisimple (Matrix.toLin' u.1) := by
  intro h
  have hs := Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : ℂ)).2 h
  have he : Matrix.toLin' u.1 - algebraMap ℂ (Module.End ℂ (Fin 2 → ℂ)) 1 =
      Matrix.toLin' !![0, 1; 0, 0] := by
    rw [map_one, Module.End.one_eq_id, ← Matrix.toLin'_one, ← map_sub]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u]
  rw [he] at hs
  have hn : IsNilpotent (Matrix.toLin' !![(0 : ℂ), 1; 0, 0]) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, LinearEquiv.map_eq_zero_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h0 := Module.End.eq_zero_of_isNilpotent_isSemisimple hn hs
  exact one_ne_zero (α := ℂ) (congrFun (congrFun ((LinearEquiv.map_eq_zero_iff _).1 h0) 0) 1)

end ComplementaryLemmas.UnipotentCentralizer
