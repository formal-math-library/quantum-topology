import Canon.Lemmas.SharedLemmasB.ToricConifold

/-!
# The toric charts of the resolved conifold are open

The chart of a triangle of the unit square reaches the points of the resolved conifold whose line is
not one exceptional line.  On this open set its coordinates are continuous functions.

## Main results

* `Checks.ResolvedConifold.isOpenEmbedding_toricPoint`: the charts are open embeddings.
-/

noncomputable section

open ConifoldTransition SharedLemmasB StatementNotions.HolomorphicVolumeForm Topology

namespace Checks.ResolvedConifold

/-- The chart of a triangle, with values in the resolved conifold. -/
def toricPoint (σ : Fin 2) (x : Fin 3 → ℂ) : resolvedConifold :=
  ⟨toricChart σ x, iUnion_range_toricChart ▸ Set.mem_iUnion.2 ⟨σ, x, rfl⟩⟩

/-- One plus the third coordinate of the unit vector of a line for the first triangle, one minus
this coordinate for the second one: it vanishes at the exceptional line. -/
def height (σ : Fin 2) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : ℝ :=
  if σ = 0 then 1 + x.1 2 else 1 - x.1 2

/-- The coordinates of a point in the chart of a triangle. -/
def toricCoordinates (σ : Fin 2) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : Fin 3 → ℂ :=
  ![(x.1 0 + (if σ = 0 then 1 else -1) * x.1 1 * Complex.I) / height σ x, x.2 σ σ, x.2 σ (σ + 1)]

/-- One plus a square of an absolute value does not vanish. -/
theorem one_add_normSq_ne_zero (u : ℂ) : 1 + Complex.normSq u ≠ 0 :=
  (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg u)).ne'

/-- The unit vector of the line of a chart in terms of the first coordinate. -/
theorem columnLine_axisVector (σ : Fin 2) (u : ℂ) :
    (columnLine fun i _ => axisVector σ u i) = ![2 * u.re / (1 + Complex.normSq u),
      (if σ = 0 then 1 else -1) * (2 * u.im / (1 + Complex.normSq u)),
      (if σ = 0 then 1 else -1) * ((1 - Complex.normSq u) / (1 + Complex.normSq u))] := by
  have h := one_add_normSq_ne_zero u
  have h' : Complex.normSq u + 1 ≠ 0 := by rwa [add_comm]
  funext i
  fin_cases σ <;> fin_cases i <;> simp [columnLine, axisVector, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- The height of a point of a chart in terms of the first coordinate. -/
theorem height_toricChart (σ : Fin 2) (x : Fin 3 → ℂ) :
    height σ (toricChart σ x) = 2 / (1 + Complex.normSq (x 0)) := by
  have h := one_add_normSq_ne_zero (x 0)
  rw [height, toricChart, columnLine_axisVector]
  fin_cases σ <;> simp <;> field_simp <;> ring

/-- The coordinates of the point with given coordinates. -/
theorem toricCoordinates_toricChart (σ : Fin 2) (x : Fin 3 → ℂ) :
    toricCoordinates σ (toricChart σ x) = x := by
  have h : (1 : ℂ) + Complex.normSq (x 0) ≠ 0 := by exact_mod_cast one_add_normSq_ne_zero (x 0)
  have hre : ((x 0).re : ℂ) + (x 0).im * Complex.I = x 0 := Complex.re_add_im _
  funext i
  rw [toricCoordinates, height_toricChart]
  fin_cases i
  · simp only [toricChart, columnLine_axisVector]
    fin_cases σ <;> simp <;> field_simp <;> linear_combination hre
  · fin_cases σ <;> simp [toricChart, axisVector]
  · fin_cases σ <;> simp [toricChart, axisVector]

/-- The heights for the two triangles add up to two. -/
theorem height_add_height {σ τ : Fin 2} (h : σ ≠ τ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    height σ x + height τ x = 2 := by
  fin_cases σ <;> fin_cases τ <;> simp [height] at h ⊢ <;> ring

/-- The chart of a triangle reaches the points where its height does not vanish. -/
theorem exists_toricChart_eq {σ : Fin 2} {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold) (h : height σ x ≠ 0) : ∃ y, toricChart σ y = x := by
  rw [← iUnion_range_toricChart] at hx
  obtain ⟨τ, y, rfl⟩ := Set.mem_iUnion.1 hx
  by_cases hστ : σ = τ
  · exact ⟨y, by rw [hστ]⟩
  have hy : y 0 ≠ 0 := fun hy => h (by
    have h1 := height_add_height hστ (toricChart τ y)
    rw [height_toricChart τ, hy] at h1
    simpa using h1)
  refine ⟨![(y 0)⁻¹, y 0 * y 2, y 0 * y 1], ?_⟩
  fin_cases σ <;> fin_cases τ
  · exact absurd rfl hστ
  · exact (toricChart_zero_eq_one_iff _ _).2 ⟨by simp [hy], by simp [hy], by simp [hy]⟩
  · exact ((toricChart_zero_eq_one_iff _ _).2 ⟨by simp [hy], by simp, by simp⟩).symm
  · exact absurd rfl hστ

/-- The charts are continuous. -/
theorem continuous_toricChart (σ : Fin 2) : Continuous (toricChart σ) := by
  obtain ⟨e, e', L, h, -, hL⟩ := exists_toricChart_eq_chart σ
  rw [hL]
  exact (contDiff_chart h).continuous.comp L.continuous

/-- **The charts are open embeddings** in the resolved conifold. -/
theorem isOpenEmbedding_toricPoint (σ : Fin 2) : IsOpenEmbedding (toricPoint σ) := by
  refine .of_continuous_injective_isOpenMap ((continuous_toricChart σ).subtype_mk _)
    (fun x y h => injective_toricChart σ (congrArg Subtype.val h)) fun U hU => ?_
  have hh : Continuous fun x : resolvedConifold => height σ x := by
    unfold height
    split_ifs <;> fun_prop
  have ho : IsOpen {x : resolvedConifold | height σ x ≠ 0} := isOpen_ne_fun hh continuous_const
  have hc : ContinuousOn (fun x : resolvedConifold => toricCoordinates σ x)
      {x : resolvedConifold | height σ x ≠ 0} := by
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · refine ContinuousOn.div ?_ (Complex.continuous_ofReal.comp hh).continuousOn fun x hx => ?_
      · refine Continuous.continuousOn ?_
        fun_prop
      · exact_mod_cast hx
    · exact Continuous.continuousOn (f := fun x : resolvedConifold => x.1.2 σ σ) (by fun_prop)
    · exact Continuous.continuousOn (f := fun x : resolvedConifold => x.1.2 σ (σ + 1))
        (by fun_prop)
  convert hc.isOpen_inter_preimage ho hU using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · show height σ (toricChart σ y) ≠ 0
      rw [height_toricChart]
      exact div_ne_zero two_ne_zero (one_add_normSq_ne_zero _)
    · show toricCoordinates σ (toricChart σ y) ∈ U
      rwa [toricCoordinates_toricChart]
  · rintro ⟨hx, hxU⟩
    obtain ⟨y, hy⟩ := exists_toricChart_eq x.2 hx
    refine ⟨y, ?_, Subtype.ext hy⟩
    have h1 : toricCoordinates σ x ∈ U := hxU
    rwa [← hy, toricCoordinates_toricChart] at h1

end Checks.ResolvedConifold
