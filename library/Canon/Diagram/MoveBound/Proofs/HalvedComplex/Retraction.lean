/-
The halved complex as a retract of a complex off a subcomplex.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.JoinManifold

/-!
# The halved complex is a retract

A point of a complex off a subcomplex has, in the subdivision, a weight less than one on the
subcomplex.  Where this weight exceeds one half it is scaled to one half, in the same simplex.
This retracts the complement of the subcomplex onto the halved complex; for the join of two cycles
and the arcs of a grid diagram, the join off the arcs onto the exterior.

## Main results

* `LowDimensionalTopology.exists_retraction_halved`.
* `LowDimensionalTopology.GridJoin.exists_retraction_exterior`.
-/

open Canon Finset

namespace LowDimensionalTopology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J L : Finset (Finset ι)}

/-- A point of the subdivision lies in the subcomplex exactly when its weight there is one. -/
theorem subdivisionMap_mem_faceSpace_iff (hne : ∀ σ ∈ J, σ.Nonempty)
    (hdown : ∀ σ ∈ J, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ J) (hL : ∀ σ ∈ L, ∀ τ ∈ J, τ ⊆ σ → τ ∈ L)
    {y : Fin J.card → ℝ} (hy : y ∈ geometricRealization (subdivisionComplex J)) :
    subdivisionMap J y ∈ faceSpace L ↔ weightOn J L y = 1 := by
  classical
  obtain ⟨⟨h0, h1⟩, hc⟩ := mem_realization_subdivision.1 hy
  have hterm : ∀ j, 0 ≤ y j / ((subdivisionFace J j).card : ℝ) := fun j =>
    div_nonneg (h0 j) (Nat.cast_nonneg _)
  have hsupp : ∀ j, y j ≠ 0 → ∀ i ∈ subdivisionFace J j, subdivisionMap J y i ≠ 0 :=
    fun j hj i hi h => hj <| by
      have := (sum_eq_zero_iff_of_nonneg fun k _ => hterm k).1 h j (by simp [hi])
      simpa [(hne _ (subdivisionFace_mem j)).card_pos.ne'] using this
  have hone : weightOn J L y = 1 ↔ ∀ j, y j ≠ 0 → subdivisionFace J j ∈ L := by
    rw [← h1, weightOn, ← sum_filter_add_sum_filter_not univ (fun j => subdivisionFace J j ∈ L),
      left_eq_add, sum_eq_zero_iff_of_nonneg fun j _ => h0 j]
    simp only [mem_filter, mem_univ, true_and, not_imp_comm]
  rw [hone]
  refine ⟨fun ⟨_, σ, hσ, hx⟩ j hj =>
    hL σ hσ _ (subdivisionFace_mem j) fun i hi => hx i (hsupp j hj i hi), fun h => ?_⟩
  obtain ⟨j, hj, hmax⟩ := ({j | y j ≠ 0} : Finset (Fin J.card)).exists_max_image
    (fun j => (subdivisionFace J j).card) (nonempty_iff_ne_empty.2 fun he => by
      rw [filter_eq_empty_iff] at he
      exact zero_ne_one ((sum_eq_zero fun j _ => by simpa using he (mem_univ j)).symm.trans h1))
  simp only [mem_filter, mem_univ, true_and] at hj hmax
  refine ⟨((bijOn_subdivisionMap hne hdown).mapsTo hy).1, _, h j hj, fun i hi => ?_⟩
  obtain ⟨k, hk, hk'⟩ := exists_ne_zero_of_sum_ne_zero hi
  have hk0 : y k ≠ 0 := fun e => hk' (by rw [e, zero_div])
  exact ((hc.total ⟨k, hk0, rfl⟩ ⟨j, hj, rfl⟩).elim id fun hle =>
    (eq_of_subset_of_card_le hle (hmax k hk0)).ge) (mem_filter.1 hk).2

/-- **The halved complex is a retract of the complex off the subcomplex.** -/
theorem exists_retraction_halved (hne : ∀ σ ∈ J, σ.Nonempty)
    (hdown : ∀ σ ∈ J, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ J) (hLJ : L ⊆ J)
    (hL : ∀ σ ∈ L, ∀ τ ∈ J, τ ⊆ σ → τ ∈ L) :
    ∃ (i : C(geometricRealization (halvedComplex J L), ↥(faceSpace J \ faceSpace L)))
      (r : C(↥(faceSpace J \ faceSpace L), geometricRealization (halvedComplex J L))),
      r.comp i = ContinuousMap.id _ := by
  classical
  set φ := subdivisionHomeo (J := J) hne hdown
  set ψ := halvedHomeo (J := J) (L := L) hne hLJ hL
  let y : ↥(faceSpace J \ faceSpace L) → Fin J.card → ℝ :=
    fun x => (φ.symm ⟨x.1, x.2.1⟩).1
  have hy : Continuous y := continuous_subtype_val.comp
    (φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hw : Continuous (weightOn J L) := by unfold weightOn; fun_prop
  have hyK : ∀ x, y x ∈ geometricRealization (subdivisionComplex J) := fun x => (φ.symm _).2
  have hlt : ∀ x, weightOn J L (y x) < 1 := fun x => by
    obtain ⟨⟨h0, h1⟩, -⟩ := mem_realization_subdivision.1 (hyK x)
    refine lt_of_le_of_ne (h1 ▸ sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => h0 j)
      fun h => x.2.2 ?_
    have := (subdivisionMap_mem_faceSpace_iff hne hdown hL (hyK x)).2 h
    have e : (φ (φ.symm ⟨x.1, x.2.1⟩)).1 = x.1 := by rw [φ.apply_symm_apply]
    exact e ▸ this
  let a : ℝ → ℝ := fun w => 1 / max 1 (2 * w)
  let z : ↥(faceSpace J \ faceSpace L) → Fin J.card → ℝ := fun x j =>
    y x j * if subdivisionFace J j ∈ L then a (weightOn J L (y x))
      else (1 - a (weightOn J L (y x)) * weightOn J L (y x)) / (1 - weightOn J L (y x))
  have ha : Continuous fun x => a (weightOn J L (y x)) :=
    continuous_const.div (continuous_const.max (continuous_const.mul (hw.comp hy)))
      fun x => (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hz : Continuous z := continuous_pi fun j => by
    refine ((continuous_apply j).comp hy).mul ?_
    split_ifs
    · exact ha
    · exact (continuous_const.sub (ha.mul (hw.comp hy))).div (continuous_const.sub (hw.comp hy))
        fun x => (sub_pos.2 (hlt x)).ne'
  have haw : ∀ x, a (weightOn J L (y x)) * weightOn J L (y x) ≤ 1 / 2 ∧
      0 ≤ a (weightOn J L (y x)) ∧
      0 ≤ (1 - a (weightOn J L (y x)) * weightOn J L (y x)) / (1 - weightOn J L (y x)) := by
    intro x
    have hpos : (0 : ℝ) < max 1 (2 * weightOn J L (y x)) := zero_lt_one.trans_le (le_max_left _ _)
    have hle : a (weightOn J L (y x)) * weightOn J L (y x) ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
      have := le_max_right 1 (2 * weightOn J L (y x))
      linarith
    exact ⟨hle, (div_nonneg zero_le_one hpos.le),
      div_nonneg (by linarith) (sub_nonneg.2 (hlt x).le)⟩
  have hsum : ∀ x, weightOn J L (z x) = a (weightOn J L (y x)) * weightOn J L (y x) := fun x => by
    rw [mul_comm]
    conv_rhs => arg 1; rw [weightOn]
    rw [weightOn, sum_mul]
    exact sum_congr rfl fun j hj => by simp only [z, if_pos (mem_filter.1 hj).2]
  have hzK : ∀ x, z x ∈ {y ∈ geometricRealization (subdivisionComplex J) |
      weightOn J L y ≤ 1 / 2} := fun x => by
    obtain ⟨⟨h0, h1⟩, hc⟩ := mem_realization_subdivision.1 (hyK x)
    refine ⟨mem_realization_subdivision.2 ⟨⟨fun j => mul_nonneg (h0 j) ?_, ?_⟩,
      hc.mono (Set.image_mono fun j hj => left_ne_zero_of_mul hj)⟩, hsum x ▸ (haw x).1⟩
    · split_ifs
      exacts [(haw x).2.1, (haw x).2.2]
    · rw [← sum_filter_add_sum_filter_not univ (fun j => subdivisionFace J j ∈ L)] at h1 ⊢
      rw [show (∑ j with subdivisionFace J j ∈ L, z x j) = _ from hsum x,
        sum_congr rfl fun j hj => show z x j = y x j *
          ((1 - a (weightOn J L (y x)) * weightOn J L (y x)) / (1 - weightOn J L (y x))) by
          simp only [z, if_neg (mem_filter.1 hj).2],
        ← sum_mul, show (∑ j with subdivisionFace J j ∉ L, y x j) = 1 - weightOn J L (y x) by
          rw [weightOn]; linarith,
        mul_div_cancel₀ _ (sub_pos.2 (hlt x)).ne', add_sub_cancel]
  have hin : ∀ p : geometricRealization (halvedComplex J L),
      (φ ⟨(ψ p).1, (ψ p).2.1⟩).1 ∈ faceSpace J \ faceSpace L := fun p =>
    ⟨(φ _).2, fun h => by
      have := (subdivisionMap_mem_faceSpace_iff hne hdown hL (ψ p).2.1).1 h
      linarith [(ψ p).2.2]⟩
  refine ⟨⟨fun p => ⟨_, hin p⟩, Continuous.subtype_mk (continuous_subtype_val.comp
      (φ.continuous.comp ((continuous_subtype_val.comp ψ.continuous).subtype_mk _))) _⟩,
    ⟨fun x => ψ.symm ⟨z x, hzK x⟩, ψ.symm.continuous.comp (hz.subtype_mk _)⟩, ?_⟩
  ext1 p
  refine ψ.symm_apply_eq.2 (Subtype.ext (funext fun j => ?_))
  have hyp : y ⟨_, hin p⟩ = (ψ p).1 :=
    congrArg Subtype.val (φ.symm_apply_apply ⟨(ψ p).1, (ψ p).2.1⟩)
  have hone : a (weightOn J L (ψ p).1) = 1 := by
    simp only [a]
    rw [max_eq_left (by linarith [(ψ p).2.2]), div_one]
  change z ⟨_, hin p⟩ j = _
  simp only [z, hyp, hone, one_mul]
  split_ifs
  · exact mul_one _
  · rw [div_self (by linarith [(ψ p).2.2]), mul_one]
    rfl

namespace GridJoin

variable {n : ℕ} [NeZero n]

/-- **The exterior is a retract of the join off the arcs.** -/
theorem exists_retraction_exterior (G : Grid.Diagram n) :
    ∃ (i : C((exterior G).geometricComplex.space,
        ↥(faceSpace (joinFaces n) \ faceSpace (arcFaces G))))
      (r : C(↥(faceSpace (joinFaces n) \ faceSpace (arcFaces G)),
        (exterior G).geometricComplex.space)),
      r.comp i = ContinuousMap.id _ := by
  rw [Triangulation.space_geometricComplex]
  exact exists_retraction_halved (fun _ h => (mem_joinFaces.1 h).1) joinFaces_down
    (arcFaces_subset G) fun _ hσ _ => arcFaces_down hσ

end GridJoin

end LowDimensionalTopology
