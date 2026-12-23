/-
Montesinos' move in a standard slice.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.AxisCoord
import Canon.Lemmas.BranchedCover.ThreeFold.ModelLocal
import Canon.Lemmas.BranchedCover.ThreeFold.MoveModel

/-!
# Montesinos' move

Over a standard slice the covering may be replaced by the moved standard covering without changing
the space: the new map is again a three-fold model, over the branch set in which the two strands
of the slice are exchanged, and a slice with a disjoint slab stays standard.

## Main definitions

* `BranchedCover.slabChart θ δ`: the axis coordinates on a slab.
* `BranchedCover.moveSet hη K θ δ`: the new branch set.

## Main results

* `BranchedCover.IsStandardSlice.exists_move`: the move.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace BranchedCover

/-- The slabs are open. -/
theorem isOpen_segmentSlab (θ δ : ℝ) : IsOpen (segmentSlab θ δ) :=
  Metric.isOpen_thickening.prod isOpen_Ioo

/-- A slab in the axis coordinates lies in one strip of the angle. -/
theorem segmentSlab_subset_source {θ δ : ℝ} (hδ : δ < Real.pi) :
    segmentSlab θ δ ⊆ (axisCoords θ).source :=
  fun q hq => ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩

/-- The axis coordinates are injective on a slab. -/
theorem injOn_axisPoint_segmentSlab {θ δ : ℝ} (hδ : δ < Real.pi) :
    InjOn axisPoint (segmentSlab θ δ) :=
  (axisCoords θ).toPartialEquiv.injOn.mono (segmentSlab_subset_source hδ)

/-- The axis coordinates on a slab. -/
def slabChart {θ δ : ℝ} (hδ : δ < Real.pi) :
    OpenPartialHomeomorph (ℂ × ℝ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((injOn_axisPoint_segmentSlab (θ := θ) hδ).toPartialEquiv axisPoint (segmentSlab θ δ))
    continuous_axisPoint.continuousOn
    (isLocalDiffeomorph_axisPoint.isLocalHomeomorph.isOpenMap.domRestrict (isOpen_segmentSlab θ δ))
    (isOpen_segmentSlab θ δ)

/-- The chart of a slab is the axis coordinates. -/
theorem slabChart_apply {θ δ : ℝ} (hδ : δ < Real.pi) (q : ℂ × ℝ) :
    slabChart (θ := θ) hδ q = axisPoint q := rfl

/-- The source of the chart of a slab. -/
theorem slabChart_source {θ δ : ℝ} (hδ : δ < Real.pi) :
    (slabChart (θ := θ) hδ).source = segmentSlab θ δ := rfl

/-- The target of the chart of a slab. -/
theorem slabChart_target {θ δ : ℝ} (hδ : δ < Real.pi) :
    (slabChart (θ := θ) hδ).target = axisPoint '' segmentSlab θ δ := rfl

/-- A point of the slab is on the branch circles when its first coordinate is `± 2`. -/
theorem axisPoint_mem_cubicBranch_iff (q : ℂ × ℝ) :
    axisPoint q ∈ cubicBranch ↔ q.1 ∈ ({2, -2} : Set ℂ) := by
  constructor
  · rintro (⟨φ, h⟩ | ⟨φ, h⟩) <;> obtain ⟨h1, -⟩ := axisPoint_eq_iff.1 h
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm
  · obtain ⟨z, φ⟩ := q
    rintro (rfl | rfl)
    · exact Or.inl ⟨φ, rfl⟩
    · exact Or.inr ⟨φ, rfl⟩

variable {η : ℝ} (hη : 0 < η)

/-- The branch set after the move: unchanged outside the core, the moved lines inside. -/
def moveSet (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (θ δ : ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (K \ axisPoint '' moveCore η θ δ) ∪
    axisPoint '' {q ∈ moveCore η θ δ | ((moveHomeo hη 3 θ δ).symm q).1 ∈ ({2, -2} : Set ℂ)}

variable {M : Type*} [TopologicalSpace M] {p : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {θ δ : ℝ}
  (hηδ : 2 * (Real.exp η - 1) < δ)

include hηδ in
/-- In the slab the moved branch set is the pair of moved lines. -/
theorem axisPoint_mem_moveSet_iff (hs : IsStandardSlice p K θ δ) {q : ℂ × ℝ}
    (hq : q ∈ segmentSlab θ δ) :
    axisPoint q ∈ moveSet hη K θ δ ↔
      ((moveHomeo hη 3 θ δ).symm q).1 ∈ ({2, -2} : Set ℂ) := by
  have hinj := injOn_axisPoint_segmentSlab (θ := θ) hs.lt_pi
  have hsub := moveCore_subset_segmentSlab (θ := θ) hη hs.pos hηδ
  have hK : axisPoint q ∈ K ↔ q.1 ∈ ({2, -2} : Set ℂ) := by
    rw [← axisPoint_mem_cubicBranch_iff]
    constructor <;> intro h
    · exact (hs.branch.subset ⟨h, mem_image_of_mem _ hq⟩).1
    · exact (hs.branch.superset ⟨h, mem_image_of_mem _ hq⟩).1
  by_cases hc : q ∈ moveCore η θ δ
  · constructor
    · rintro (⟨-, h⟩ | ⟨u, ⟨hu, h⟩, he⟩)
      · exact absurd (mem_image_of_mem _ hc) h
      · rwa [← hinj (hsub hu) hq he]
    · exact fun h => Or.inr ⟨q, ⟨hc, h⟩, rfl⟩
  · rw [moveHomeo_symm_mem_iff hη hs.pos ⟨1, by norm_num⟩ hc, ← hK]
    constructor
    · rintro (⟨h, -⟩ | ⟨u, ⟨hu, -⟩, he⟩)
      · exact h
      · exact absurd (hinj (hsub hu) hq he ▸ hu) hc
    · refine fun h => Or.inl ⟨h, ?_⟩
      rintro ⟨u, hu, he⟩
      exact hc (hinj (hsub hu) hq he ▸ hu)

/-- Off the core the moved branch set is the old one. -/
theorem mem_moveSet_iff_of_notMem {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ axisPoint '' moveCore η θ δ) :
    y ∈ moveSet hη K θ δ ↔ y ∈ K := by
  refine ⟨?_, fun h => Or.inl ⟨h, hy⟩⟩
  rintro (⟨h, -⟩ | ⟨u, ⟨hu, -⟩, rfl⟩)
  · exact h
  · exact absurd (mem_image_of_mem _ hu) hy

include hηδ in
/-- **Montesinos' move.**  The branch set of a model may be moved in a standard slice, and
standard slices with disjoint slabs stay standard. -/
theorem IsStandardSlice.exists_move [T2Space M] (hp : IsThreeFoldModel p K)
    (hs : IsStandardSlice p K θ δ) :
    ∃ p' : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsThreeFoldModel p' (moveSet hη K θ δ) ∧
      ∀ θ' δ', IsStandardSlice p K θ' δ' →
        Disjoint (axisPoint '' segmentSlab θ δ) (axisPoint '' segmentSlab θ' δ') →
          IsStandardSlice p' (moveSet hη K θ δ) θ' δ' := by
  classical
  have hη' : 0 < η / 3 := by linarith
  have hcubic : Continuous fun q : ℂ × ℝ => (cubic q.1, q.2) := by unfold cubic; fun_prop
  set Q : Set (ℂ × ℝ) := (fun q : ℂ × ℝ => (cubic q.1, q.2)) ⁻¹' segmentSlab θ δ
  obtain ⟨j, hj, hjr, hjp⟩ : ∃ j : Q → M, IsOpenEmbedding j ∧
      range j = p ⁻¹' (axisPoint '' segmentSlab θ δ) ∧
      ∀ q : Q, p (j q) = axisPoint (cubic q.1.1, q.1.2) := hs.exists_param
  have hQ : IsOpen Q := (isOpen_segmentSlab θ δ).preimage hcubic
  have h2Q : ((2 : ℂ), θ) ∈ Q := by
    refine mem_prod.2 ⟨?_, by constructor <;> linarith [hs.pos]⟩
    refine Metric.self_subset_thickening hs.pos _ ⟨2, by norm_num, ?_⟩
    norm_num [cubic]
  have : Nonempty Q := ⟨⟨_, h2Q⟩⟩
  -- the parametrisation of the preimage of the slab
  set J : OpenPartialHomeomorph (ℂ × ℝ) M :=
    (TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe ⟨Q, hQ⟩ this).symm.trans
      (hj.toOpenPartialHomeomorph j)
  have hJs : J.source = Q := by
    ext q
    simp [J]
  have hJa : ∀ u : Q, J u.1 = j u := fun u => by
    show j _ = j u
    exact congrArg j ((TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe ⟨Q, hQ⟩ this).left_inv
      (by simp))
  have hJt : J.target = p ⁻¹' (axisPoint '' segmentSlab θ δ) := by
    rw [← hjr, ← J.image_source_eq_target, hJs]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, (hJa ⟨q, hq⟩).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u.1, u.2, hJa u⟩
  have hJp : ∀ q ∈ Q, p (J q) = axisPoint (cubicLevel q) := fun q hq => by
    rw [hJa ⟨q, hq⟩, hjp]
    rfl
  set T := slabChart (θ := θ) hs.lt_pi
  have hinj := injOn_axisPoint_segmentSlab (θ := θ) hs.lt_pi
  have hsub := moveCore_subset_segmentSlab (θ := θ) hη hs.pos hηδ
  set AR := axisPoint '' moveCore η θ δ
  have hAR : IsClosed AR := ((isCompact_moveCore η θ δ).image continuous_axisPoint).isClosed
  have hARs : AR ⊆ axisPoint '' segmentSlab θ δ := image_mono hsub
  -- the homeomorphisms keep the slab and its preimage
  set G := moveHomeo hη' 1 θ δ
  set F := moveHomeo hη 3 θ δ
  have hFs : ∀ q, F q ∈ segmentSlab θ δ ↔ q ∈ segmentSlab θ δ :=
    moveHomeo_mem_segmentSlab_iff hη 3 hηδ
  have hGQ : ∀ q, G q ∈ Q ↔ q ∈ Q := by
    intro q
    show cubicLevel (G q) ∈ segmentSlab θ δ ↔ cubicLevel q ∈ segmentSlab θ δ
    by_cases hq : q.1 ∈ focalDisc (η / 3)
    · exact and_congr_left' (iff_of_true
        (focalDisc_subset_thickening hη.le hηδ ((cubic_mem_focalDisc_iff hη.le _).2
          ((moveHomeo_fst_mem_iff hη' 1 q).2 hq)))
        (focalDisc_subset_thickening hη.le hηδ ((cubic_mem_focalDisc_iff hη.le _).2 hq)))
    · rw [show G q = q from moveHomeo_of_notMem hη' 1 hq]
  set p' : M → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun x =>
    if p x ∈ AR then axisPoint (moveMap hη θ δ (J.symm x)) else p x
    with hp'
  have hp'J : ∀ q ∈ Q, p' (J q) = axisPoint (moveMap hη θ δ q) := by
    intro q hq
    simp only [hp', hJp q hq]
    split_ifs with h
    · rw [J.left_inv (hJs ▸ hq)]
    · rw [moveMap_eq_cubic hη hs.pos fun hc => h (mem_image_of_mem _ hc)]
  have hmapQ : ∀ q ∈ Q, moveMap hη θ δ q ∈ segmentSlab θ δ := fun q hq => by
    refine (hFs _).2 ((hGQ (G.symm q)).1 ?_)
    rwa [G.apply_symm_apply]
  have hpre : ∀ x, p' x ∈ AR ↔ p x ∈ AR := by
    intro x
    by_cases h : p x ∈ AR
    · have hxt : x ∈ J.target := by rw [hJt]; exact hARs h
      have hqQ : J.symm x ∈ Q := hJs ▸ J.map_target hxt
      refine iff_of_true ?_ h
      rw [← J.right_inv hxt, hp'J _ hqQ]
      refine mem_image_of_mem _ ?_
      by_contra hne
      obtain ⟨u, hu, hue⟩ := h
      rw [← J.right_inv hxt, hJp _ hqQ] at hue
      have he := hinj (hsub hu) hqQ hue
      subst he
      have hφ : (cubicLevel (J.symm x)).2 ∈ Icc (θ - δ / 2) (θ + δ / 2) := hu.2
      refine hne ⟨(moveHomeo_fst_mem_iff hη 3 _).2 ((cubic_mem_focalDisc_iff hη.le _).2 ?_), hφ⟩
      rw [moveHomeo_symm_apply]
      exact (moveHomeo_fst_mem_iff hη' (-1) _).2 ((cubic_mem_focalDisc_iff hη.le _).1 hu.1)
    · simp only [hp', if_neg h]
  have hpreS : ∀ x, p' x ∈ axisPoint '' segmentSlab θ δ ↔ p x ∈ axisPoint '' segmentSlab θ δ := by
    intro x
    by_cases h : p x ∈ AR
    · exact iff_of_true (hARs ((hpre x).2 h)) (hARs h)
    · simp only [hp', if_neg h]
  refine ⟨p', hp.of_locally_conj fun y => ?_, fun θ' δ' hs' hdis => ?_⟩
  · by_cases hy : y ∈ axisPoint '' segmentSlab θ δ
    · set g := (T.symm.trans F.toOpenPartialHomeomorph).trans T
      set e := (J.symm.trans G.toOpenPartialHomeomorph).trans J
      have hTt : T.target = axisPoint '' segmentSlab θ δ := slabChart_target _
      have hTs : T.source = segmentSlab θ δ := slabChart_source _
      have hgs : g.source = axisPoint '' segmentSlab θ δ := by
        ext z
        simp only [g, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_preimage, mem_univ,
          and_true, OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
          comp_apply, hTt]
        exact and_iff_left_of_imp fun hz => (hFs _).2 (T.map_target (hTt.symm ▸ hz))
      have hgt : g.target = axisPoint '' segmentSlab θ δ := by
        ext z
        simp only [g, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
          Homeomorph.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage, mem_univ,
          true_and, hTt]
        exact and_iff_left_of_imp fun hz => (hFs _).1
          (by simpa [hTs] using T.map_target (hTt.symm ▸ hz))
      have hes : e.source = p ⁻¹' g.source := by
        ext x
        simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
          Homeomorph.toOpenPartialHomeomorph_source, mem_inter_iff, mem_preimage, mem_univ,
          and_true, OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
          comp_apply, hJt, hgs, hJs]
        exact and_iff_left_of_imp fun hx => (hGQ _).2 (hJs ▸ J.map_target (hJt.symm ▸ hx))
      have het : e.target = p' ⁻¹' g.target := by
        ext x
        simp only [e, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
          Homeomorph.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage, mem_univ,
          true_and, hJt, hgt, hJs, hpreS]
        exact and_iff_left_of_imp fun hx => (hGQ _).1
          (by simpa using hJs ▸ J.map_target (hJt.symm ▸ hx))
      refine ⟨e, g, hgt ▸ hy, hes, het, fun x hx => ?_, fun z hz => ?_⟩
      · rw [hes, hgs] at hx
        have hxt : x ∈ J.target := by rw [hJt]; exact hx
        have hqQ : J.symm x ∈ Q := hJs ▸ J.map_target hxt
        show p' (J (G (J.symm x))) = T (F (T.symm (p x)))
        rw [hp'J _ ((hGQ _).2 hqQ), slabChart_apply, moveMap, G.symm_apply_apply]
        have h1 : p x = T (cubicLevel (J.symm x)) := by
          rw [slabChart_apply, ← hJp _ hqQ, J.right_inv hxt]
        rw [h1, T.left_inv (show cubicLevel (J.symm x) ∈ T.source from hqQ)]
      · rw [hgs] at hz
        obtain ⟨u, hu, rfl⟩ := hz
        show T (F (T.symm (T u))) ∈ _ ↔ _
        rw [T.left_inv hu, slabChart_apply, axisPoint_mem_moveSet_iff hη hηδ hs ((hFs _).2 hu),
          F.symm_apply_apply, ← axisPoint_mem_cubicBranch_iff]
        constructor <;> intro h
        · exact (hs.branch.superset ⟨h, mem_image_of_mem _ hu⟩).1
        · exact (hs.branch.subset ⟨h, mem_image_of_mem _ hu⟩).1
    · refine ⟨OpenPartialHomeomorph.ofSet (p ⁻¹' ARᶜ) (hAR.isOpen_compl.preimage hp.continuous),
        OpenPartialHomeomorph.ofSet ARᶜ hAR.isOpen_compl, fun h => hy (hARs h), rfl, ?_,
        fun x hx => ?_, fun z hz => mem_moveSet_iff_of_notMem hη hz⟩
      · ext x
        exact (not_congr (hpre x)).symm
      · exact if_neg hx
  · have hd : ∀ x, p x ∈ axisPoint '' segmentSlab θ' δ' → p' x = p x := fun x hx =>
      if_neg fun h => (disjoint_left.1 hdis (hARs h)) hx
    have hpre' : p' ⁻¹' (axisPoint '' segmentSlab θ' δ') =
        p ⁻¹' (axisPoint '' segmentSlab θ' δ') := by
      ext x
      refine ⟨fun h => ?_, fun h => by rw [mem_preimage, hd x h]; exact h⟩
      by_contra hne
      by_cases hx : p x ∈ AR
      · exact disjoint_left.1 hdis (hARs ((hpre x).2 hx)) h
      · simp only [mem_preimage, hp', if_neg hx] at h
        exact hne h
    obtain ⟨j', hj', hjr', hjp'⟩ := hs'.exists_param
    refine ⟨hs'.pos, hs'.lt_pi, ?_, j', hj', hjr'.trans hpre'.symm, fun q => ?_⟩
    · rw [← hs'.branch]
      ext z
      exact and_congr_left fun hz =>
        mem_moveSet_iff_of_notMem hη fun h => disjoint_left.1 hdis (hARs h) hz
    · rw [hd (j' q) (hjr'.subset (mem_range_self q)), hjp']

end BranchedCover
