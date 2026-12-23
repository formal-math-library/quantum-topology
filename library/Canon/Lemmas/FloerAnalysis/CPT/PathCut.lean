/-
Cutting a path at a time and inserting a short path there.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Subpath

/-!
# Cutting a path

A path is, up to homotopy, the composite of its part before a time followed by a path to another
point, and of the reverse of that path followed by the part after the time.  Both composites can be
parametrised so that they agree with the path on their sides of the time.
-/

open Set unitInterval

namespace FloerAnalysis.CPT

/-- The piecewise linear map of `[0, 1]` that fixes the ends and sends `a` to `1 / 2`. -/
noncomputable def cutParam (a : I) (t : ℝ) : ℝ :=
  min 1 (max 0 (if t ≤ a then t / (2 * a) else 1 / 2 + (t - a) / (2 * (1 - a))))

/-- The piecewise linear map, as a map of the unit interval. -/
noncomputable def cutMap (a : I) (t : I) : I :=
  ⟨cutParam a t, le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

variable {a : I} (h0 : 0 < (a : ℝ)) (h1 : (a : ℝ) < 1)

include h0 h1

/-- Before `a` the map is `t / (2 a)`, at most `1 / 2`. -/
theorem coe_cutMap_of_le {t : I} (ht : (t : ℝ) ≤ a) :
    (cutMap a t : ℝ) = t / (2 * a) ∧ (cutMap a t : ℝ) ≤ 1 / 2 := by
  have h : (t : ℝ) / (2 * a) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h' : 0 ≤ (t : ℝ) / (2 * a) := div_nonneg t.2.1 (by positivity)
  have e : (cutMap a t : ℝ) = t / (2 * a) := by
    simp only [cutMap, cutParam, if_pos ht]
    rw [max_eq_right h', min_eq_right (by linarith)]
  exact ⟨e, e ▸ h⟩

/-- After `a` the map is `1 / 2 + (t - a) / (2 (1 - a))`, more than `1 / 2`. -/
theorem coe_cutMap_of_lt {t : I} (ht : (a : ℝ) < t) :
    (cutMap a t : ℝ) = 1 / 2 + (t - a) / (2 * (1 - a)) ∧ 1 / 2 < (cutMap a t : ℝ) := by
  have h2 : 0 < 2 * (1 - (a : ℝ)) := by linarith
  have h : ((t : ℝ) - a) / (2 * (1 - a)) ≤ 1 / 2 := by
    rw [div_le_iff₀ h2]
    linarith [t.2.2]
  have h' : 0 < ((t : ℝ) - a) / (2 * (1 - a)) := div_pos (by linarith) h2
  have e : (cutMap a t : ℝ) = 1 / 2 + (t - a) / (2 * (1 - a)) := by
    simp only [cutMap, cutParam, if_neg ht.not_ge]
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
  exact ⟨e, by rw [e]; linarith⟩

omit h1 in
/-- The piecewise linear map is continuous. -/
theorem continuous_cutMap : Continuous (cutMap a) := by
  refine Continuous.subtype_mk (continuous_const.min (continuous_const.max ?_)) _
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
    fun t ht => ?_
  rw [ht]
  field_simp
  simp

/-- The map fixes `0`. -/
theorem cutMap_zero : cutMap a 0 = 0 :=
  Subtype.ext (by simpa using (coe_cutMap_of_le h0 h1 (t := 0) h0.le).1)

/-- The map fixes `1`. -/
theorem cutMap_one : cutMap a 1 = 1 := by
  refine Subtype.ext ((coe_cutMap_of_lt h0 h1 (t := 1) h1).1.trans ?_)
  have : (1 - (a : ℝ)) ≠ 0 := by linarith
  simp only [Icc.coe_one]
  field_simp
  ring

variable {Y : Type*} [TopologicalSpace Y] {x y z : Y}

/-- **Cutting a path.**  A path `γ` and a path `c` from `γ a` give paths `L` and `R` whose
composite is homotopic to `γ`, such that `L` is `γ` before `a` and runs in `c` after it, and `R`
runs in `c` before `a` and is `γ` after it. -/
theorem exists_cut (γ : Path x y) (c : Path (γ a) z) :
    ∃ (L : Path x z) (R : Path z y), γ.Homotopic (L.trans R) ∧
      (∀ t : I, (t : ℝ) ≤ a → L t = γ t) ∧ (∀ t : I, (a : ℝ) ≤ t → L t ∈ range c) ∧
      (∀ t : I, (t : ℝ) ≤ a → R t ∈ range c) ∧ ∀ t : I, (a : ℝ) ≤ t → R t = γ t := by
  have hφ := continuous_cutMap h0
  set γ₀ : Path x (γ a) := (γ.subpath 0 a).cast γ.source.symm rfl with hγ₀
  set γ₁ : Path (γ a) y := (γ.subpath a 1).cast rfl γ.target.symm with hγ₁
  refine ⟨(γ₀.trans c).reparam _ hφ (cutMap_zero h0 h1) (cutMap_one h0 h1),
    (c.symm.trans γ₁).reparam _ hφ (cutMap_zero h0 h1) (cutMap_one h0 h1), ?_, ?_, ?_, ?_, ?_⟩
  · have hsplit : (γ₀.trans γ₁).Homotopic γ := by
      refine ⟨{ toFun := Path.Homotopy.subpathTransSubpath γ 0 a 1
                continuous_toFun := (Path.Homotopy.subpathTransSubpath γ 0 a 1).continuous
                map_zero_left := fun t => ?_
                map_one_left := fun t => ?_
                prop' := fun r t ht => ?_ }⟩
      · rw [ContinuousMap.HomotopyWith.apply_zero]
        simp [hγ₀, hγ₁, Path.trans_apply]
      · simp [γ.subpath_zero_one]
      · have := (Path.Homotopy.subpathTransSubpath γ 0 a 1).prop' r t ht
        refine this.trans ?_
        simp [hγ₀, hγ₁, Path.trans_apply]
    refine hsplit.symm.trans (Path.Homotopic.trans ?_ (Path.Homotopic.hcomp
      ⟨Path.Homotopy.reparam _ _ hφ (cutMap_zero h0 h1) (cutMap_one h0 h1)⟩
      ⟨Path.Homotopy.reparam _ _ hφ (cutMap_zero h0 h1) (cutMap_one h0 h1)⟩))
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk c), Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  · intro t ht
    obtain ⟨e, hle⟩ := coe_cutMap_of_le h0 h1 ht
    rw [Path.coe_reparam, Function.comp_apply, Path.trans_apply, dif_pos hle]
    refine congrArg γ (Subtype.ext ?_)
    simp only [Icc.convexComb, Icc.coe_zero, e]
    field_simp
    ring
  · intro t ht
    rw [Path.coe_reparam, Function.comp_apply, Path.trans_apply]
    rcases ht.eq_or_lt with he | hlt
    · obtain ⟨e, hle⟩ := coe_cutMap_of_le h0 h1 he.ge
      rw [dif_pos hle]
      refine ⟨0, c.source.trans (γ₀.target.symm.trans (congrArg γ₀ (Subtype.ext ?_)))⟩
      simp only [Icc.coe_one, e, ← he]
      field_simp
    · rw [dif_neg (coe_cutMap_of_lt h0 h1 hlt).2.not_ge]
      exact mem_range_self _
  · intro t ht
    rw [Path.coe_reparam, Function.comp_apply, Path.trans_apply,
      dif_pos (coe_cutMap_of_le h0 h1 ht).2, ← Path.symm_range]
    exact mem_range_self _
  · intro t ht
    rw [Path.coe_reparam, Function.comp_apply, Path.trans_apply]
    rcases ht.eq_or_lt with he | hlt
    · obtain ⟨e, hle⟩ := coe_cutMap_of_le h0 h1 he.ge
      rw [dif_pos hle]
      refine Eq.trans (congrArg c.symm (Subtype.ext ?_ : _ = (1 : I)))
        (c.symm.target.trans (congrArg γ (Subtype.ext he)))
      simp only [Icc.coe_one, e, ← he]
      field_simp
    · obtain ⟨e, hgt⟩ := coe_cutMap_of_lt h0 h1 hlt
      rw [dif_neg hgt.not_ge]
      refine congrArg γ (Subtype.ext ?_)
      have : (1 - (a : ℝ)) ≠ 0 := by linarith
      simp only [Icc.convexComb, Icc.coe_one, e]
      field_simp
      ring

end FloerAnalysis.CPT
