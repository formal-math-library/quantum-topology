import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The collar of `M × ℝᵃ` in `M × ℝᵃ⁺¹`

For a manifold `M`, possibly with corners, the map `((x, v), t) ↦ (x, (t, v))` from
`(M × ℝᵃ) × (-1, 1)` to `M × ℝᵃ⁺¹` is an open smooth embedding.

## Main results

* `ComplementaryLemmas.ProductCollar.isSmoothEmbedding_collar`: the map is a smooth embedding.
* `ComplementaryLemmas.ProductCollar.range_collar`: its image is the set of the points whose first
  coordinate lies in `(-1, 1)`.
-/

open Set Topology Manifold TopologicalSpace
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.ProductCollar

variable {a b : ℕ}

/-- The open interval `(-1, 1)`. -/
abbrev interval : Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩

/-- The vector of `ℝᵃ⁺¹` with first coordinate `t` and further coordinates `v`. -/
def cons (h : b = a + 1) (p : EuclideanSpace ℝ (Fin a) × ℝ) : EuclideanSpace ℝ (Fin b) :=
  WithLp.toLp 2 fun j => if hj : (j : ℕ) = 0 then p.2 else p.1 ⟨j - 1, by omega⟩

/-- The first coordinate. -/
theorem cons_zero (h : b = a + 1) (p : EuclideanSpace ℝ (Fin a) × ℝ) {j : Fin b}
    (hj : (j : ℕ) = 0) : cons h p j = p.2 := dif_pos hj

/-- The further coordinates. -/
theorem cons_succ (h : b = a + 1) (p : EuclideanSpace ℝ (Fin a) × ℝ) {j : Fin b}
    (hj : (j : ℕ) ≠ 0) : cons h p j = p.1 ⟨j - 1, by omega⟩ := dif_neg hj

/-- `ℝᵃ⁺¹` as the product of `ℝᵃ` and the line of the first coordinate. -/
def consEquiv (h : b = a + 1) :
    (EuclideanSpace ℝ (Fin a) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin b) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := cons h
      invFun := fun w => (WithLp.toLp 2 fun j => w ⟨j + 1, by omega⟩, w ⟨0, by omega⟩)
      map_add' := fun p q => by
        ext j
        by_cases hj : (j : ℕ) = 0
        · simp [cons_zero h _ hj]
        · simp [cons_succ h _ hj]
      map_smul' := fun r p => by
        ext j
        by_cases hj : (j : ℕ) = 0
        · simp [cons_zero h _ hj]
        · simp [cons_succ h _ hj]
      left_inv := fun p => by
        refine Prod.ext ?_ (cons_zero h p (j := ⟨0, by omega⟩) rfl)
        ext j
        exact cons_succ h p (j := ⟨j + 1, by omega⟩) (Nat.succ_ne_zero _)
      right_inv := fun w => by
        ext j
        by_cases hj : (j : ℕ) = 0
        · rw [cons_zero h _ hj]
          exact congrArg w (Fin.ext hj.symm)
        · rw [cons_succ h _ hj]
          exact congrArg w (Fin.ext (Nat.succ_pred_eq_of_ne_zero hj)) }

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The collar `((x, v), t) ↦ (x, (t, v))` of `M × ℝᵃ` in `M × ℝᵃ⁺¹`. -/
def collar (M : Type*) (h : b = a + 1) (p : (M × EuclideanSpace ℝ (Fin a)) × interval) :
    M × EuclideanSpace ℝ (Fin b) := (p.1.1, cons h (p.1.2, p.2))

/-- The collar is an embedding. -/
theorem isEmbedding_collar (h : b = a + 1) : IsEmbedding (collar M h) := by
  have h1 : IsEmbedding (Prod.map id (consEquiv h) :
      M × (EuclideanSpace ℝ (Fin a) × ℝ) → M × EuclideanSpace ℝ (Fin b)) :=
    IsEmbedding.id.prodMap (consEquiv h).toHomeomorph.isEmbedding
  have h2 : IsEmbedding (Prod.map id (Subtype.val : interval → ℝ) :
      (M × EuclideanSpace ℝ (Fin a)) × interval → (M × EuclideanSpace ℝ (Fin a)) × ℝ) :=
    IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  exact h1.comp ((Homeomorph.prodAssoc _ _ _).isEmbedding.comp h2)

/-- The collar is a smooth embedding. -/
theorem isSmoothEmbedding_collar [IsManifold I ∞ M] (h : b = a + 1) :
    IsSmoothEmbedding ((I.prod (𝓡 a)).prod 𝓘(ℝ)) (I.prod (𝓡 b)) ∞ (collar M h) := by
  refine ⟨⟨PUnit, inferInstance, inferInstance, fun p => ?_⟩, isEmbedding_collar h⟩
  refine IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique ℝ _ _).trans ((ContinuousLinearEquiv.prodAssoc ℝ _ _ _).trans
      ((ContinuousLinearEquiv.refl ℝ _).prodCongr (consEquiv h))))
    (chartAt _ p) (chartAt _ (collar M h p)) (mem_chart_source _ p) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
    (fun q hq => ⟨hq.1.1, mem_univ _⟩) ?_
  intro u hu
  rw [OpenPartialHomeomorph.extend_target_eq_image_source] at hu
  obtain ⟨y, hy, rfl⟩ := hu
  rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hy]
  rfl

omit [TopologicalSpace M] in
/-- The image of the collar: the first coordinate lies in `(-1, 1)`. -/
theorem range_collar (h : b = a + 1) :
    range (collar M h) = {p | p.2 ⟨0, by omega⟩ ∈ Ioo (-1 : ℝ) 1} := by
  refine Subset.antisymm (range_subset_iff.2 fun p => ?_) fun p hp => ?_
  · show cons h (p.1.2, (p.2 : ℝ)) ⟨0, by omega⟩ ∈ Ioo (-1 : ℝ) 1
    rw [cons_zero h _ rfl]
    exact p.2.2
  · exact ⟨((p.1, ((consEquiv h).symm p.2).1), ⟨_, hp⟩),
      Prod.ext rfl ((consEquiv h).apply_symm_apply p.2)⟩

/-- The image of the collar is open. -/
theorem isOpen_range_collar (h : b = a + 1) : IsOpen (range (collar M h)) := by
  rw [range_collar]
  exact isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ _).comp continuous_snd)

end ComplementaryLemmas.ProductCollar
