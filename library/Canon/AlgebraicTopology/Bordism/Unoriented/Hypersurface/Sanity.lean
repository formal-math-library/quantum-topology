import Canon.AlgebraicTopology.Bordism.Unoriented.Hypersurface

open scoped Manifold ContDiff LinearAlgebra.Projectivization

noncomputable section

namespace HypersurfaceChecks

open FinRealProjectiveSpace UnorientedCobordismRing

/-- `([1 : 1 : 0], [1 : −1]) ∈ H_{2,1}`: `1·1 + 1·(−1) = 0`. -/
theorem mem_H21_mixed :
    ((Projectivization.mk ℝ (WithLp.toLp 2 ![1, 1, 0] : EuclideanSpace ℝ (Fin 3))
        (fun h0 => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0),
      Projectivization.mk ℝ (WithLp.toLp 2 ![1, -1] : EuclideanSpace ℝ (Fin 2))
        (fun h0 => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0)) :
        FinRealProjectiveSpace 2 × FinRealProjectiveSpace 1) ∈
      hypersurface 2 1 Nat.one_lt_two := by
  rw [mk_mem_hypersurface]
  simp [Fin.sum_univ_two]

/-- `([0 : 0 : 1], [1 : 0]) ∈ H_{2,1}`: the equation reads only `x₀, x₁` (`m = 1`), not the last
coordinate `x₂`. -/
theorem mem_H21_last :
    ((Projectivization.mk ℝ (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))
        (fun h0 => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0),
      Projectivization.mk ℝ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
        (fun h0 => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0)) :
        FinRealProjectiveSpace 2 × FinRealProjectiveSpace 1) ∈
      hypersurface 2 1 Nat.one_lt_two := by
  rw [mk_mem_hypersurface]
  simp [Fin.sum_univ_two]

/-- A non-example: `([1 : 0 : 0], [1 : 0]) ∉ H_{2,1}`: `1·1 + 0·0 ≠ 0`. -/
theorem not_mem_H21 :
    ((Projectivization.mk ℝ (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))
        (fun h0 => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0),
      Projectivization.mk ℝ (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
        (fun h0 => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0)) :
        FinRealProjectiveSpace 2 × FinRealProjectiveSpace 1) ∉
      hypersurface 2 1 Nat.one_lt_two := by
  rw [mk_mem_hypersurface]
  simp [Fin.sum_univ_two]

/-- The ratio `x₁ / x₀` of `[2 : 6 : 0]` is `3`, and `x₀ / x₁` is `1/3`: the ratio is read on the
line, whatever representative. -/
theorem ratio_two_six :
    ratio 0 1 (Projectivization.mk ℝ (WithLp.toLp 2 ![2, 6, 0] : EuclideanSpace ℝ (Fin 3))
        (fun h0 => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0) :
          FinRealProjectiveSpace 2) = 3 ∧
      ratio 1 0 (Projectivization.mk ℝ (WithLp.toLp 2 ![1, 3, 0] : EuclideanSpace ℝ (Fin 3))
        (fun h0 => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0) :
          FinRealProjectiveSpace 2) = 1 / 3 := by
  rw [ratio_mk, ratio_mk]
  constructor <;> norm_num

/-- A non-index: `(l, k) = (1, 1)` is no chart of `H_{2,1}` (`l = k`: the equation could not be
solved for `x_k` with `x_l = 1` fixed). -/
theorem not_chartIndex_one_one :
    ¬ ((1 : Fin 3) ≠ Fin.castLE (Nat.succ_le_succ Nat.one_lt_two.le) (1 : Fin 2)) := by
  decide

/-- The chart `(l, k) = (0, 1)` of `H_{2,1}`: `0 ≠ 1` as indices of `x`. -/
def c01 : ChartIndex (n := 2) (m := 1) Nat.one_lt_two :=
  ⟨((0 : Fin 3), (1 : Fin 2)), by decide⟩

/-- The chart `(0, 1)` has `2 + 1 − 1 = 2` coordinates, enumerated by `coordEquiv`. -/
theorem card_coordIndex_c01 : Fintype.card (CoordIndex c01) = 2 :=
  (Fintype.card_congr (coordEquiv c01)).trans (Fintype.card_fin _)

/-- In the chart `(0, 1)` of `H_{2,1}`: `x = (1, x₁, a)`, `y = (b, 1)` with `a`, `b` the two
coordinates, and the equation is solved by `x₁ = −b` (`= −x₀y₀`): sign and index checked. -/
theorem xLift_c01 (z : EuclideanSpace ℝ (Fin (2 + 1 - 1))) :
    xLift c01 z 0 = 1 ∧ yLift c01 z 1 = 1 ∧
      xLift c01 z 1 = -z (coordEquiv c01 (Sum.inr ⟨0, by decide⟩)) ∧
      xLift c01 z 2 = z (coordEquiv c01 (Sum.inl ⟨2, by decide⟩)) ∧
      yLift c01 z 0 = z (coordEquiv c01 (Sum.inr ⟨0, by decide⟩)) := by
  refine ⟨xLift_apply_self c01 z, yLift_apply_self c01 z, ?_, ?_, ?_⟩
  · simp [xLift, xFree, yLift, c01, Fin.sum_univ_two]
  · simp [xLift, xFree, c01]
  · simp [yLift, c01]

/-- The point of the chart `(0, 1)` at `z = 0` is `([1 : 0 : 0], [0 : 1])`, and it lies in the
chart's domain. -/
theorem chartInv_c01_zero :
    (chartInv c01 0).1 =
        (Projectivization.mk ℝ (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))
          (fun h0 => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0),
        Projectivization.mk ℝ (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))
          (fun h0 => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0)) ∧
      chartInv c01 0 ∈ chartSource c01 := by
  refine ⟨?_, (chart c01).map_target (Set.mem_univ _)⟩
  refine Prod.ext ?_ ?_
  · show Projectivization.mk ℝ (xLift c01 0) _ = _
    congr 1
    ext i
    fin_cases i <;> simp [xLift, xFree, yLift, c01, Fin.sum_univ_two]
  · show Projectivization.mk ℝ (yLift c01 0) _ = _
    congr 1
    ext j
    fin_cases j <;> simp [yLift, c01]

/-- The chart `(0, 1)` and its inverse: the coordinates of the point at `z` are `z`, for a
concrete `z ≠ 0`. -/
theorem chart_c01_symm :
    chart c01 ((chart c01).symm (WithLp.toLp 2 ![2, -3])) = WithLp.toLp 2 ![2, -3] :=
  (chart c01).right_inv (Set.mem_univ _)

/-- Every point of `H_{2,1}` lies in a chart domain; here the point `([1 : 1 : 0], [1 : −1])`. -/
theorem exists_chart_mixed :
    ∃ c : ChartIndex (n := 2) (m := 1) Nat.one_lt_two, (⟨_, mem_H21_mixed⟩ :
      hypersurface 2 1 Nat.one_lt_two) ∈ chartSource c :=
  exists_mem_chartSource _

/-- `H_{2,1}` is a smooth manifold modelled on `ℝ^{2 + 1 − 1}`, found by instance search, and that
model has dimension `2` (not `2 + 1`). -/
example : IsManifold (𝓡 (2 + 1 - 1)) ∞ (hypersurface 2 1 Nat.one_lt_two) ∧
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1 - 1))) = 2 :=
  ⟨inferInstance, by simp⟩

/-- `H_{2,1}` is compact and Hausdorff. -/
example : CompactSpace (hypersurface 2 1 Nat.one_lt_two) ∧
    T2Space (hypersurface 2 1 Nat.one_lt_two) :=
  ⟨inferInstance, inferInstance⟩

/-- `H_{2,1}` is compact as a subset of `RP² × RP¹`. -/
theorem isCompact_H21 : IsCompact (hypersurface 2 1 Nat.one_lt_two) :=
  isCompact_hypersurface _

/-- `H_{2,1}`, the closed manifold over a point, is not empty. -/
theorem nonempty_H21 : Nonempty (hypersurfaceSingularManifold 2 1 Nat.one_lt_two).M :=
  ⟨⟨_, mem_H21_mixed⟩⟩

/-- The homeomorphism to the library's `realHypersurface` sends `([1 : 1 : 0], [1 : −1])` to a
point of `realHypersurface 2 1`, whose first coordinate is the line of `(1, 1, 0)`. -/
theorem homeomorphRealHypersurface_mixed :
    ((homeomorphRealHypersurface (n := 2) (m := 1) Nat.one_lt_two ⟨_, mem_H21_mixed⟩).1.1 :
      ℙ ℝ (Fin 3 → ℝ)) = Projectivization.mk ℝ (![1, 1, 0] : Fin 3 → ℝ)
        (fun h0 => by simpa using congrArg (fun v : Fin 3 → ℝ => v 0) h0) := by
  rfl

/-- The library's set `realHypersurface 2 1` is not empty: the homeomorphism carries the point
`([1 : 1 : 0], [1 : −1])` of `H_{2,1}` into it (its equation moved along `homeomorphPi`). -/
theorem realHypersurface_nonempty :
    (Projectivization.realHypersurface 2 1 Nat.one_lt_two).Nonempty :=
  ⟨_, (homeomorphRealHypersurface Nat.one_lt_two ⟨_, mem_H21_mixed⟩).2⟩

/-- `v₂(6) = 1`, so `5 = 2¹(2·1 + 1) − 1 = 2²·1 + 2¹ − 1`: `p = 1`, `q = 1`. -/
theorem padicValNat_six : padicValNat 2 (5 + 1) = 1 := by
  rw [show 5 + 1 = 2 * 3 from rfl, padicValNat.mul (by norm_num) (by norm_num), padicValNat.self
    (by norm_num), padicValNat.eq_zero_of_not_dvd (by norm_num)]

/-- `u₅ = [H_{4,2}]`: May's `H_{2^{p+1}q, 2^p}` at `p = q = 1`. -/
theorem generatorClass_five : generatorClass 5 = hypersurfaceClass 4 2 (by norm_num : 2 < 4) := by
  have hp := padicValNat_six
  unfold generatorClass
  rw [if_neg (by decide)]
  have hq : 0 < (5 + 1) / 2 ^ (padicValNat 2 (5 + 1) + 1) := by rw [hp]; norm_num
  rw [dif_pos hq]
  congr 1 <;> rw [hp] <;> norm_num

/-- `u₅` lies in degree `5` (the dimension `4 + 2 − 1` of `H_{4,2}`). -/
theorem generatorClass_five_mem : generatorClass 5 ∈
    Set.range (UnorientedCobordismGroup.toRing.{0} 5) :=
  generatorClass_mem_range_toRing 5

/-- `5 = 2²·1 + 2¹ − 1`, from `p = v₂(6)`, `q = ⌊6 / 2^{p+1}⌋`. -/
theorem two_pow_five :
    2 ^ (padicValNat 2 (5 + 1) + 1) * ((5 + 1) / 2 ^ (padicValNat 2 (5 + 1) + 1)) +
      2 ^ padicValNat 2 (5 + 1) = 5 + 1 :=
  two_pow_succ_mul_add_two_pow 5

/-- The tie in odd degree at `i = 5`: `u₅` is the class of a closed manifold homeomorphic to the
library's `unorientedGenerator 5` (`H_{4,2}`). -/
theorem generatorClass_five_tie :
    ∃ (s : SingularManifold.{0} PUnit.{1} ∞
        (𝓡 (2 ^ (padicValNat 2 (5 + 1) + 1) * ((5 + 1) / 2 ^ (padicValNat 2 (5 + 1) + 1)) +
          2 ^ padicValNat 2 (5 + 1) - 1))) (_ : T2Space s.M),
      generatorClass 5 = UnorientedCobordismRing.mk s ∧
        Nonempty (s.M ≃ₜ unorientedGenerator 5) :=
  exists_homeomorph_unorientedGenerator_of_odd (by decide) (by rw [padicValNat_six]; norm_num)

/-- The tie in even degree: `u₂ = [RP²]` (`evenGeneratorClass 1`). -/
theorem generatorClass_two : generatorClass 2 = realProjectiveClass 2 :=
  generatorClass_two_mul 1

/-- Degenerate (degrees `2^r − 1`, no generator): `u₁ = 0` and `u₃ = 0`. -/
theorem generatorClass_one_three : generatorClass 1 = 0 ∧ generatorClass 3 = 0 := by
  have h1 : padicValNat 2 (1 + 1) = 1 := padicValNat.self Nat.one_lt_two
  have h3 : padicValNat 2 (3 + 1) = 2 := by
    rw [show 3 + 1 = 2 ^ 2 from rfl, padicValNat.prime_pow]
  constructor
  · unfold generatorClass
    rw [if_neg (by decide), dif_neg (by rw [h1]; norm_num)]
  · unfold generatorClass
    rw [if_neg (by decide), dif_neg (by rw [h3]; norm_num)]

end HypersurfaceChecks
