import Canon.CobordismSingularities.Proofs.Excision.Slices

/-!
# Frames of configurations

A configuration is determined by its strata: a point with the stand-in of a value lies in a part
exactly when the folded point lies in the strata with that value.  At a point in the orthant of
the double of the stratum `j` the frame of the value is a linear map of `ℝ^(n-j)` onto the
tangent space without kernel.

## Main definitions

* `CobordismSingularities.Excision.frameMap j v`: the linear map of `ℝ^(n-j)` to the frame of `v`.

## Main results

* `CobordismSingularities.Excision.IsConfigPart.part_eq_of_strata_eq`: the strata determine a part.
* `CobordismSingularities.Excision.IsConfigPart.range_frameMap`: frames are bases.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n k} {m m' : ℕ} {K K' : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}
  {τ : StructuredFamily (fieldStructure (configType X)) m' K' a} {γ : Fin m'}

/-- The linear map of `ℝ^(n-j)` that takes the basis to the first `n - j` vectors of a value. -/
def frameMap (j : ℕ) (v : ConfigValue X) : EuclideanSpace ℝ (Fin (n - j)) →L[ℝ] Ambient n :=
  ∑ d : Fin (n - j), (EuclideanSpace.proj d : _ →L[ℝ] ℝ).smulRight
    (v.2 (d.castLE (Nat.sub_le _ _)))

/-- The frame map takes a vector to the combination of the first `n - j` vectors of the value. -/
theorem frameMap_apply (j : ℕ) (v : ConfigValue X) (w : EuclideanSpace ℝ (Fin (n - j))) :
    frameMap j v w = ∑ d : Fin (n - j), w d • v.2 (d.castLE (Nat.sub_le _ _)) := by
  simp [frameMap]

/-- The frame map takes the `d`-th basis vector to the `d`-th vector of the value. -/
theorem frameMap_single (j : ℕ) (v : ConfigValue X) (d : Fin (n - j)) :
    frameMap j v (EuclideanSpace.single d (1 : ℝ)) = v.2 (d.castLE (Nat.sub_le _ _)) := by
  simp [frameMap_apply]

/-! ### Strata -/

/-- A point with the stand-in of a value lies in the part with this value if the folded point
lies in the strata with it. -/
theorem IsConfigPart.exists_mem_of_strata (h : IsConfigPart σ β) {y : ℕ → ℝ} {t : Fin n → ℝ}
    {s : Canon.TopologicalSimplex a.len} {v : ConfigValue X} (hy : IsStandIn n (codim v) y)
    (hz : ((((foldedCoord y v, t), s) : Point n a.len), v) ∈ strata σ β) :
    ∃ hp : ((y, t), s) ∈ σ.family.part β,
      value σ ⟨_, σ.family.mem_total_of_mem_part hp⟩ = v := by
  obtain ⟨p, hp, hz⟩ := hz
  obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 hz
  obtain ⟨h₂, rfl⟩ := Prod.ext_iff.1 h₁
  obtain ⟨h₃, rfl⟩ := Prod.ext_iff.1 h₂
  exact h.invariant ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp y hy h₃

/-- The points of a part are those over the strata with a stand-in of their value. -/
theorem IsConfigPart.mem_part_iff (h : IsConfigPart σ β) (p : Point n a.len) :
    p ∈ σ.family.part β ↔ ∃ v : ConfigValue X, IsStandIn n (codim v) p.1.1 ∧
      (((foldedCoord p.1.1 v, p.1.2), p.2), v) ∈ strata σ β :=
  ⟨fun hp ↦ ⟨_, h.standIn ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp, p, hp, rfl⟩,
    fun ⟨_, hy, hz⟩ ↦ (h.exists_mem_of_strata hy hz).1⟩

/-- **The strata determine a part.** -/
theorem IsConfigPart.part_eq_of_strata_eq (hσ : IsConfigPart σ β) (hτ : IsConfigPart τ γ)
    (hs : strata σ β = strata τ γ) : σ.family.part β = τ.family.part γ :=
  Set.ext fun p ↦ by rw [hσ.mem_part_iff, hτ.mem_part_iff, hs]

/-- **The strata determine the values.** -/
theorem IsConfigPart.value_eq_of_strata_eq (hσ : IsConfigPart σ β) (hτ : IsConfigPart τ γ)
    (hs : strata σ β = strata τ γ) {p : Point n a.len} (hp : p ∈ σ.family.part β)
    (hp' : p ∈ τ.family.part γ) :
    value τ ⟨p, τ.family.mem_total_of_mem_part hp'⟩ =
      value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩ :=
  (hτ.exists_mem_of_strata (hσ.standIn ⟨p, σ.family.mem_total_of_mem_part hp⟩ hp)
    (hs ▸ ⟨p, hp, rfl⟩)).2

/-! ### Frames of doubles -/

variable {j : ℕ}

/-- **In the orthant the frame is a basis of the tangent space of the double.** -/
theorem IsConfigPart.range_frameMap (h : IsConfigPart σ β) (hj : j ≤ n) {p : Point n a.len}
    (hp : p ∈ doublePart σ β j) (hpos : ∀ q < k - j, 0 ≤ p.1.1 q) :
    Function.Injective (frameMap j (doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩)) ∧
      LinearMap.range
          (frameMap j (doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩)).toLinearMap =
        verticalTangent (doublePart σ β j) p := by
  obtain ⟨hli, hspan⟩ := h.span_frame hj hp hpos
  set v := doubleValue σ j ⟨p, σ.family.mem_total_of_mem_part hp⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ ?_, le_antisymm ?_ ?_⟩
  · rw [frameMap_apply] at hw
    exact PiLp.ext (Fintype.linearIndependent_iff.1 hli _ hw)
  · rintro _ ⟨w, rfl⟩
    rw [← hspan, ContinuousLinearMap.coe_coe, frameMap_apply]
    exact Submodule.sum_mem _ fun d _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self d))
  · rw [← hspan, Submodule.span_le]
    rintro _ ⟨d, rfl⟩
    exact ⟨EuclideanSpace.single d (1 : ℝ), frameMap_single j v d⟩

end CobordismSingularities.Excision
