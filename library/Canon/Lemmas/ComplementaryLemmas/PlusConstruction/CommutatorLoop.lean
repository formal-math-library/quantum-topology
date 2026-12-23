/-
Commutators of loops, and their action on families of loops.
-/
import Canon.Lemmas.Topology.LoopObstruction

/-!
# Commutators of loops

The commutator `α β α⁻¹ β⁻¹` of two loops runs through the boundary of a square: at each time one
of the two loops stands at the base point, and the commutator follows the other one
(`ComplementaryLemmas.commutatorLoop_eq_fst`, `ComplementaryLemmas.commutatorLoop_eq_snd`).

As a map of loop spaces the commutator is trivial on loops at the constant loop, so its effect on
paths that end at the constant loops does not depend on the paths
(`ComplementaryLemmas.commutatorMap_homotopic`).
-/

open scoped unitInterval
open Set

namespace ComplementaryLemmas

variable {X : Type*} [TopologicalSpace X] {z : X}

/-- The commutator of two loops. -/
noncomputable def commutatorLoop (α β : Path z z) : Path z z :=
  (α.trans β).trans (α.symm.trans β.symm)

/-- The commutator of loops as a continuous map of loop spaces. -/
noncomputable def commutatorMap (z : X) : C(Path z z × Path z z, Path z z) where
  toFun p := commutatorLoop p.1 p.2
  continuous_toFun := Path.continuous_trans.comp (Path.continuous_trans.prodMk
    (Path.continuous_trans.comp ((Path.continuous_symm.comp continuous_fst).prodMk
      (Path.continuous_symm.comp continuous_snd))))

/-- The first coordinate of the way round the boundary of the unit square. -/
noncomputable def roundFst (s : I) : I :=
  projIcc 0 1 zero_le_one (min (4 * (s : ℝ)) (3 - 4 * s))

/-- The second coordinate of the way round the boundary of the unit square. -/
noncomputable def roundSnd (s : I) : I :=
  projIcc 0 1 zero_le_one (min (4 * (s : ℝ) - 1) (4 - 4 * s))

/-- The first coordinate is continuous. -/
theorem continuous_roundFst : Continuous roundFst :=
  continuous_projIcc.comp (by fun_prop)

/-- The second coordinate is continuous. -/
theorem continuous_roundSnd : Continuous roundSnd :=
  continuous_projIcc.comp (by fun_prop)

/-- The value of the commutator in the four quarters of the interval. -/
theorem commutatorLoop_apply (α β : Path z z) (s : I) :
    commutatorLoop α β s = if (s : ℝ) ≤ 1 / 4 then α.extend (4 * s) else
      if (s : ℝ) ≤ 1 / 2 then β.extend (4 * s - 1) else
        if (s : ℝ) ≤ 3 / 4 then α.extend (3 - 4 * s) else β.extend (4 - 4 * s) := by
  rw [← (commutatorLoop α β).extend_extends', commutatorLoop]
  split_ifs with h1 h2 h3
  · rw [Path.extend_trans_of_le_half _ _ (by linarith),
      Path.extend_trans_of_le_half _ _ (by linarith)]
    ring_nf
  · rw [Path.extend_trans_of_le_half _ _ h2, Path.extend_trans_of_half_le _ _ (by linarith)]
    ring_nf
  · rw [Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_trans_of_le_half _ _ (by linarith), Path.extend_symm_apply]
    ring_nf
  · rw [Path.extend_trans_of_half_le _ _ (by linarith),
      Path.extend_trans_of_half_le _ _ (by linarith), Path.extend_symm_apply]
    ring_nf

/-- A loop at a projected time. -/
theorem path_projIcc (α : Path z z) (t : ℝ) : α (projIcc 0 1 zero_le_one t) = α.extend t := rfl

/-- While the second coordinate stands at an end, the commutator follows the first loop. -/
theorem commutatorLoop_eq_fst (α β : Path z z) {s : I} (h : roundSnd s = 0 ∨ roundSnd s = 1) :
    commutatorLoop α β s = α (roundFst s) := by
  have h0 := s.2.1
  rw [roundSnd, projIcc_eq_zero, projIcc_eq_one, min_le_iff,
    le_min_iff] at h
  rw [commutatorLoop_apply, roundFst, path_projIcc]
  split_ifs with h1 h2 h3
  · rw [min_eq_left (by linarith)]
  · have hs : (s : ℝ) = 1 / 2 := by
      rcases h with (h | h) | h <;> linarith
    rw [hs, Path.extend_of_one_le _ (by norm_num), Path.extend_of_one_le _ (by norm_num)]
  · rw [min_eq_right (by linarith)]
  · have hs : (s : ℝ) = 1 := by
      have := s.2.2
      rcases h with (h | h) | h <;> linarith
    rw [hs, Path.extend_of_le_zero _ (by norm_num), Path.extend_of_le_zero _ (by norm_num)]

/-- While the first coordinate stands at an end, the commutator follows the second loop. -/
theorem commutatorLoop_eq_snd (α β : Path z z) {s : I} (h : roundFst s = 0 ∨ roundFst s = 1) :
    commutatorLoop α β s = β (roundSnd s) := by
  have h0 := s.2.1
  rw [roundFst, projIcc_eq_zero, projIcc_eq_one, min_le_iff,
    le_min_iff] at h
  rw [commutatorLoop_apply, roundSnd, path_projIcc]
  split_ifs with h1 h2 h3
  · rw [Path.extend_of_le_zero _ ((min_le_left _ _).trans (by linarith))]
    rcases h with (h | h) | h
    · exact Path.extend_of_le_zero _ h
    · linarith
    · exact Path.extend_of_one_le _ h.1
  · rw [min_eq_left (by linarith)]
  · rw [Path.extend_of_one_le β (le_min (by linarith) (by linarith))]
    rcases h with (h | h) | h
    · linarith
    · exact Path.extend_of_le_zero _ h
    · exact Path.extend_of_one_le _ h.2
  · rw [min_eq_right (by linarith)]

/-- At each time one of the two coordinates stands at an end. -/
theorem roundFst_or_roundSnd (s : I) :
    (roundSnd s = 0 ∨ roundSnd s = 1) ∨ (roundFst s = 0 ∨ roundFst s = 1) := by
  rw [roundSnd, roundFst, projIcc_eq_zero, projIcc_eq_one,
    projIcc_eq_zero, projIcc_eq_one, min_le_iff, le_min_iff, min_le_iff,
    le_min_iff]
  rcases le_total (s : ℝ) (1 / 4) with h1 | h1
  · exact .inl (.inl (.inl (by linarith)))
  rcases le_total (s : ℝ) (1 / 2) with h2 | h2
  · exact .inr (.inr ⟨by linarith, by linarith⟩)
  rcases le_total (s : ℝ) (3 / 4) with h3 | h3
  · exact .inl (.inr ⟨by linarith, by linarith⟩)
  · exact .inr (.inl (.inr (by linarith)))

/-- The way round starts and ends at the corner. -/
theorem roundFst_ends : roundFst 0 = 0 ∧ roundFst 1 = 0 := by
  rw [roundFst, roundFst, projIcc_eq_zero, projIcc_eq_zero]
  norm_num

/-- The way round starts and ends at the corner. -/
theorem roundSnd_ends : roundSnd 0 = 0 ∧ roundSnd 1 = 0 := by
  rw [roundSnd, roundSnd, projIcc_eq_zero, projIcc_eq_zero]
  norm_num

/-- The commutator with the constant loop runs along the first loop and back. -/
theorem commutatorLoop_refl_right (α : Path z z) (s : I) :
    commutatorLoop α (Path.refl z) s = α (roundFst s) := by
  rcases roundFst_or_roundSnd s with h | h
  · exact commutatorLoop_eq_fst _ _ h
  · rw [commutatorLoop_eq_snd _ _ h]
    rcases h with h | h <;> rw [h] <;> simp

/-- The commutator with the constant loop runs along the second loop and back. -/
theorem commutatorLoop_refl_left (β : Path z z) (s : I) :
    commutatorLoop (Path.refl z) β s = β (roundSnd s) := by
  rcases roundFst_or_roundSnd s with h | h
  · rw [commutatorLoop_eq_fst _ _ h]
    rcases h with h | h <;> rw [h] <;> simp
  · exact commutatorLoop_eq_snd _ _ h

/-- The commutator of constant loops is constant. -/
theorem commutatorLoop_refl_refl : commutatorLoop (Path.refl z) (Path.refl z) = Path.refl z := by
  simp [commutatorLoop]

/-- A loop run along a path of times from `0` to `0` shrinks to the constant loop, continuously in
the loop. -/
theorem homotopicRel_const_of_reparam {τ : I → I} (hτ : Continuous τ) (h0 : τ 0 = 0)
    (h1 : τ 1 = 0) (f : C(Path z z, Path z z)) (hf : ∀ α s, f α s = α (τ s)) :
    f.HomotopicRel (ContinuousMap.const _ (Path.refl z)) {Path.refl z} := by
  let K : I × Path z z → Path z z := fun p =>
    { toFun := fun s => p.2 (min (unitInterval.symm p.1) (τ s))
      continuous_toFun := p.2.continuous.comp (continuous_const.min hτ)
      source' := by rw [h0, min_eq_right unitInterval.nonneg', p.2.source]
      target' := by rw [h1, min_eq_right unitInterval.nonneg', p.2.source] }
  have hK : Continuous K := by
    refine Path.continuous_uncurry_iff.1 ?_
    exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).min
        (hτ.comp continuous_snd)))
  refine ⟨⟨⟨⟨K, hK⟩, fun α => ?_, fun α => ?_⟩, ?_⟩⟩
  · ext s
    change α (min (unitInterval.symm 0) (τ s)) = f α s
    rw [hf, unitInterval.symm_zero, min_eq_right unitInterval.le_one']
  · ext s
    change α (min (unitInterval.symm 1) (τ s)) = z
    rw [unitInterval.symm_one, min_eq_left unitInterval.nonneg', α.source]
  · rintro t α rfl
    ext s
    exact (hf (Path.refl z) s).symm

/-- A map that is homotopic to a constant map relative to a point is trivial on the loops there. -/
theorem map_quotient_eq_refl {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W] {e : Y}
    {d : W} (f : C(Y, W)) (hf : f.HomotopicRel (ContinuousMap.const _ d) {e})
    (p : Path.Homotopic.Quotient e e) :
    p.map f = Path.Homotopic.Quotient.refl (f e) := by
  induction p using Path.Homotopic.Quotient.ind with | _ p => ?_
  obtain ⟨H⟩ := hf
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.eq]
  have hd : f e = d := H.fst_eq_snd (mem_singleton e)
  refine ⟨⟨⟨⟨fun q => H (q.1, p q.2), by fun_prop⟩, fun t => by simp, fun t => by simp [hd]⟩, ?_⟩⟩
  rintro s t ht
  simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · simpa using H.eq_fst s (show p 0 ∈ ({e} : Set Y) by simp)
  · simpa using H.eq_fst s (show p 1 ∈ ({e} : Set Y) by simp)

/-- Commutators of loops at the constant loop are trivial. -/
theorem map_commutatorMap_prod (δ ε : Path.Homotopic.Quotient (Path.refl z) (Path.refl z)) :
    (Path.Homotopic.prod δ ε).map (commutatorMap z) =
      Path.Homotopic.Quotient.refl (commutatorMap z (Path.refl z, Path.refl z)) := by
  have hL : (Path.Homotopic.prod δ (.refl (Path.refl z))).map (commutatorMap z) = .refl _ := by
    refine Eq.trans ?_ (map_quotient_eq_refl ((commutatorMap z).comp
      ((ContinuousMap.id _).prodMk (.const _ (Path.refl z)))) (homotopicRel_const_of_reparam
        continuous_roundFst roundFst_ends.1 roundFst_ends.2 _ commutatorLoop_refl_right) δ)
    induction δ using Path.Homotopic.Quotient.ind with | _ p => ?_
    rfl
  have hR : (Path.Homotopic.prod (.refl (Path.refl z)) ε).map (commutatorMap z) = .refl _ := by
    refine Eq.trans ?_ (map_quotient_eq_refl ((commutatorMap z).comp
      ((ContinuousMap.const _ (Path.refl z)).prodMk (.id _))) (homotopicRel_const_of_reparam
        continuous_roundSnd roundSnd_ends.1 roundSnd_ends.2 _ commutatorLoop_refl_left) ε)
    induction ε using Path.Homotopic.Quotient.ind with | _ p => ?_
    rfl
  have h : Path.Homotopic.prod δ ε = (Path.Homotopic.prod δ (.refl (Path.refl z))).trans
      (Path.Homotopic.prod (.refl (Path.refl z)) ε) := by
    rw [Path.Homotopic.comp_prod_eq_prod_comp, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.refl_trans]
  rw [h, Path.Homotopic.Quotient.map_trans', hL, hR, Path.Homotopic.Quotient.trans_refl]

/-- **The commutator forgets the paths.**  The commutators along two pairs of paths from given
loops to the constant loop are homotopic paths of loops. -/
theorem commutatorMap_homotopic {α β : Path z z} (N N' : Path α (Path.refl z))
    (M M' : Path β (Path.refl z)) :
    ((N.prod M).map (commutatorMap z).continuous).Homotopic
      ((N'.prod M').map (commutatorMap z).continuous) := by
  have h : ∀ {γ : Path z z} (K K' : Path γ (Path.refl z)), Path.Homotopic.Quotient.mk K' =
      (Path.Homotopic.Quotient.mk K).trans
        ((Path.Homotopic.Quotient.mk K).symm.trans (.mk K')) := fun K K' => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.prod_lift, ← Path.Homotopic.prod_lift, h N N', h M M',
    ← Path.Homotopic.comp_prod_eq_prod_comp, Path.Homotopic.Quotient.map_trans',
    map_commutatorMap_prod, Path.Homotopic.Quotient.trans_refl]

end ComplementaryLemmas
