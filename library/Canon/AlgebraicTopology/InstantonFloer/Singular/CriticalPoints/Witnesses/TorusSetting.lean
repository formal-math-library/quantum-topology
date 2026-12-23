/-
The gauge theory of the trivial bundle on the flat three-torus with the empty link.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.CriticalPoints
import Canon.Lemmas.InstantonFloer.TorusSingularPair

/-!
# The flat three-torus as a setting for singular gauge theory

* `InstantonFloer.torusSetting`: the setting of the product bundle on the torus with the empty
  link, with the flat metric, the coordinate frame, the section `1` and the trivial connection.
-/

open scoped Manifold ContDiff Quaternion
open Set MulOpposite
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer

theorem adMatrix_zero : adMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adMatrix]

theorem adMatrix_zero_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (q v : V) :
    adMatrix 0 = (1 : SO3).1.transpose * (Matrix.of ((0 : V → V →L[ℝ] Fin 3 → Fin 3 → ℝ) q v) *
      (1 : SO3).1 + Matrix.of (fderiv ℝ (fun (_ : V) i j => (1 : SO3).1 i j) q v)) := by
  rw [adMatrix_zero, fderiv_fun_const]
  ext a b
  simp

theorem isSmoothConnectionIn_torusSection (y : FlatTorus 3) :
    IsSmoothConnectionIn (T := torusTrivialData.bundle.E) (id : FlatTorus 3 → FlatTorus 3)
      Manifold.FlatTorus.torusFrame torusSection (fun _ _ => 0) (torusChart y)
      (fun q => torusSection (torusChart y q)) :=
  ⟨fun _ => 1, 0, contDiff_const, fun q x hx => ⟨contDiffAt_const,
    by rw [show x = torusChart y q from hx.symm, op_one, one_smul],
    fun _ v _ => adMatrix_zero_eq q v⟩⟩

/-- The trivial connection on the flat torus. -/
def torusSetting : SingularGaugeSetting torusPair torusTrivialData where
  M := FlatTorus 3
  incl := id
  cycle := ∅
  incl_spec := ⟨⟨Topology.IsOpenEmbedding.id, contMDiff_id, fun x => by
    rw [mfderiv_id]; exact Function.bijective_id⟩, by
      rw [range_id, show torusPair.link = ∅ from rfl]
      simp⟩
  subset_curves := ⟨0, fun i => i.elim0, fun i => i.elim0, empty_subset _⟩
  trivialization := torusSection
  continuous_trivialization := continuous_torusSection
  proj_trivialization := proj_torusSection
  metric := torusMetric
  metric_symm _ _ v w := real_inner_comm (F := EuclideanSpace ℝ (Fin 3)) w v
  metric_pos _ _ v hv := real_inner_self_pos (F := EuclideanSpace ℝ (Fin 3)).2 hv
  frame := Manifold.FlatTorus.torusFrame
  isFrame := Manifold.FlatTorus.isLocalFrameOn_torusFrame
  metric_frame x i j := by
    rw [mfderiv_id]
    show inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = _
    simp [EuclideanSpace.inner_single_left]
  frame_positive x := by
    have h : (Matrix.of fun j i : Fin 3 =>
        (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) (id : FlatTorus 3 → _) x
          (Manifold.FlatTorus.torusFrame i x)) j) = 1 := by
      ext j i
      rw [mfderiv_id]
      show (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) j = _
      simp [Matrix.one_apply]
    exact lt_of_lt_of_eq zero_lt_one (by
      rw [show torusPair.orientation.sign (id x) = 1 from rfl]
      erw [h]
      simp)
  base _ _ := 0
  contMDiff_base _ := contMDiff_const
  re_base _ _ := rfl
  smooth_off_link y _ :=
    ⟨torusChart y, ⟨isOpenEmbedding_torusChart y, contMDiff_torusChart y,
      bijective_mfderiv_torusChart y⟩, torusChart_zero y, fun q h => h,
      contDiff_pullbackForm_torusMetric y, fun q => torusSection (torusChart y q),
      continuous_torusSection.comp (contMDiff_torusChart y).continuous,
      fun q => proj_torusSection (torusChart y q), isSmoothConnectionIn_torusSection y⟩
  smooth_along_link y hy := (Set.notMem_empty y hy).elim

end InstantonFloer

end
