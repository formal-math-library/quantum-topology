/-
Loops through slabs which cut a body into a simply connected piece.
-/
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabComplement
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.CutCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Loops through slabs

When what is left outside disjoint open slabs in a body is simply connected, the loops which go
out in it to a face of one slab, straight through the slab and back in it generate the group of
the body.  Parts of the body which keep with each point its way to the nearer face are simply
connected as well.

## Main results

* `FarTopology.InstantonClosed.Casson.isSimplyConnected_levels`:
  the body less some levels of the slabs.
* `FarTopology.InstantonClosed.Casson.exists_coreLoops`: the generating loops.
-/

noncomputable section

open Set Function Topology Metric
open scoped unitInterval

namespace FarTopology.InstantonClosed.Casson

open Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}

/-- The domain of a slab. -/
abbrev SlabDom : Type :=
  closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1

/-- The nearer face of a level beside the level `c`. -/
def sideLevel (c s : ℝ) : ℝ :=
  if s < c then -1 else 1

/-- The nearer face is continuous away from the level. -/
theorem continuousOn_sideLevel (c : ℝ) : ContinuousOn (sideLevel c) {s | s ≠ c} := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_gt_of_ne hs with h | h
  · exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.2
      ⟨Iio c, Iio_mem_nhds h, fun x hx => (if_pos hx).symm⟩)
  · exact continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.2
      ⟨Ioi c, Ioi_mem_nhds h, fun x hx => (if_neg (not_lt.2 (le_of_lt hx))).symm⟩)

/-- The points of `U` whose levels in the slabs lie in `J`. -/
def levelPart (e : Fin m → SlabDom → X) (U : Set X) (J : Set ℝ) : Set X :=
  {x ∈ U | ∀ i w, e i w = x → (w.2 : ℝ) ∈ J}

omit [TopologicalSpace X] [T2Space X] in
/-- A point of the body outside all slabs is in the complement. -/
theorem mem_slabComplement_of_notMem {e : Fin m → SlabDom → X} {U : Set X} {x : X} (hx : x ∈ U)
    (h' : ∀ i w, e i w ≠ x) : x ∈ slabComplement e U :=
  ⟨hx, fun hm => by
    obtain ⟨i, w, -, hw⟩ := mem_iUnion.1 hm
    exact h' i w hw⟩

variable {e : Fin m → SlabDom → X} {U F : Set X} (h : SlabsInBody e U F)
include h

omit [T2Space X] in
/-- A point of the complement of the open slabs has levels `-1` or `1` only. -/
theorem abs_level_eq_one {x : X} (hx : x ∈ slabComplement e U) {i : Fin m} {w : SlabDom}
    (hw : e i w = x) : |(w.2 : ℝ)| = 1 := by
  obtain ⟨b, hb⟩ := (slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint).1
    (hw ▸ hx)
  rw [hb, abs_faceLevel]

/-- **The body less some levels is simply connected**, if each level left keeps its way to the
nearer face. -/
theorem isSimplyConnected_levels (hK : IsSimplyConnected (slabComplement e U)) {J : Set ℝ} {c : ℝ}
    (hc : c ∈ Ioo (-1 : ℝ) 1) (hcJ : c ∉ J)
    (hJ : ∀ s ∈ J, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * s + t * sideLevel c s ∈ J)
    (hface : (-1 : ℝ) ∈ J ∧ (1 : ℝ) ∈ J) : IsSimplyConnected (levelPart e U J) := by
  classical
  set W := levelPart e U J
  have hKW : slabComplement e U ⊆ W := fun x hx => ⟨hx.1, fun i w hw => by
    rcases abs_eq (zero_le_one' ℝ) |>.1 (abs_level_eq_one h hx hw) with e' | e' <;> rw [e']
    exacts [hface.2, hface.1]⟩
  have hmove : ∀ (w : SlabDom) (t : I), (w.2 : ℝ) ∈ J →
      (1 - (t : ℝ)) * w.2 + t * sideLevel c w.2 ∈ Icc (-1 : ℝ) 1 := fun w t _ => by
    have h1 : sideLevel c w.2 ∈ Icc (-1 : ℝ) 1 := by
      unfold sideLevel; split <;> norm_num
    exact convex_Icc (-1 : ℝ) 1 w.2.2 h1 (by linarith [t.2.2]) t.2.1 (by ring)
  let slide : Fin m → SlabDom → I → X := fun i w t =>
    if hw : (w.2 : ℝ) ∈ J then e i (w.1, ⟨_, hmove w t hw⟩) else e i w
  let push : I × W → X := fun a =>
    if hx : ∃ p : Fin m × SlabDom, e p.1 p.2 = (a.2 : X) then slide hx.choose.1 hx.choose.2 a.1
    else (a.2 : X)
  have hpush : ∀ (a : I × W) i w, e i w = (a.2 : X) → push a = slide i w a.1 := fun a i w hw => by
    have hx : ∃ p : Fin m × SlabDom, e p.1 p.2 = (a.2 : X) := ⟨(i, w), hw⟩
    simp only [push, dif_pos hx]
    obtain ⟨e1, e2⟩ := slab_apply_eq h.isEmbedding h.disjoint (hx.choose_spec.trans hw.symm)
    rw [e1, e2]
  have hfix : ∀ (a : I × W), (a.2 : X) ∈ slabComplement e U → push a = a.2 := fun a ha => by
    by_cases hx : ∃ p : Fin m × SlabDom, e p.1 p.2 = (a.2 : X)
    · obtain ⟨⟨i, w⟩, hw⟩ := hx
      rw [hpush a i w hw, ← hw]
      simp only [slide, dif_pos (a.2.2.2 i w hw)]
      have hs : sideLevel c w.2 = w.2 := by
        rcases abs_eq (zero_le_one' ℝ) |>.1 (abs_level_eq_one h ha hw) with e' | e'
        · simp only at e'
          rw [e', sideLevel, if_neg (not_lt.2 hc.2.le)]
        · simp only at e'
          rw [e', sideLevel, if_pos hc.1]
      congr
      rw [hs]; ring
    · simp only [push, dif_neg hx]
  have hcont : Continuous push := by
    have hK' : IsClosed (slabComplement e U) := h.isCompact_slabComplement.isClosed
    refine LocallyFinite.continuous (f := fun o : Option (Fin m) =>
      (fun a : I × W => (a.2 : X)) ⁻¹' o.elim (slabComplement e U) (fun i => range (e i)))
      (locallyFinite_of_finite _) (eq_univ_of_forall fun a => ?_) (fun o => ?_) fun o => ?_
    · by_cases hx : ∃ p : Fin m × SlabDom, e p.1 p.2 = (a.2 : X)
      · obtain ⟨⟨i, w⟩, hw⟩ := hx
        exact mem_iUnion.2 ⟨some i, w, hw⟩
      · exact mem_iUnion.2 ⟨none, mem_slabComplement_of_notMem a.2.2.1 fun i w hw =>
          hx ⟨(i, w), hw⟩⟩
    · refine IsClosed.preimage (by fun_prop) ?_
      cases o with
      | none => exact hK'
      | some i => exact (isCompact_range (h.isEmbedding i).continuous).isClosed
    · cases o with
      | none =>
        exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun a ha =>
          hfix a ha
      | some i =>
        rw [continuousOn_iff_continuous_domRestrict]
        set S := (fun a : I × W => (a.2 : X)) ⁻¹' range (e i)
        let w : S → SlabDom := fun a => (h.isEmbedding i).toHomeomorph.symm ⟨_, a.2⟩
        have hw : ∀ a : S, e i (w a) = (a.1.2 : X) := fun a =>
          congrArg Subtype.val ((h.isEmbedding i).toHomeomorph.apply_symm_apply ⟨_, a.2⟩)
        have hwc : Continuous w := (h.isEmbedding i).toHomeomorph.symm.continuous.comp
          (((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).subtype_mk _)
        have hwJ : ∀ a : S, ((w a).2 : ℝ) ∈ J := fun a => a.1.2.2.2 i _ (hw a)
        have hq : Continuous fun a : S => sideLevel c (w a).2 :=
          (continuousOn_sideLevel c).comp_continuous
            (continuous_subtype_val.comp (continuous_snd.comp hwc)) fun a e' => hcJ (e' ▸ hwJ a)
        refine ((h.isEmbedding i).continuous.comp ((continuous_fst.comp hwc).prodMk
          (((((continuous_const.sub (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val))).mul
            (continuous_subtype_val.comp (continuous_snd.comp hwc))).add
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul hq))
            ).subtype_mk fun a => hmove (w a) a.1.1 (hwJ a)))).congr fun a => ?_
        show _ = push a.1
        rw [hpush a.1 i (w a) (hw a)]
        simp only [slide, dif_pos (hwJ a)]
        rfl
  have hmem : ∀ a, push a ∈ W := fun a => by
    by_cases hx : ∃ p : Fin m × SlabDom, e p.1 p.2 = (a.2 : X)
    · obtain ⟨⟨i, w⟩, hw⟩ := hx
      rw [hpush a i w hw]
      simp only [slide, dif_pos (a.2.2.2 i w hw)]
      refine ⟨h.range_subset i (mem_range_self _), fun j w' hw' => ?_⟩
      obtain ⟨-, rfl⟩ := slab_apply_eq h.isEmbedding h.disjoint hw'
      exact hJ _ (a.2.2.2 i w hw) _ a.1.2
    · simp only [push, dif_neg hx]
      exact a.2.2
  have hend : ∀ x : W, push (1, x) ∈ slabComplement e U := fun x => by
    by_cases hx : ∃ p : Fin m × SlabDom, e p.1 p.2 = (x : X)
    · obtain ⟨⟨i, w⟩, hw⟩ := hx
      rw [hpush (1, x) i w hw]
      simp only [slide, dif_pos (x.2.2 i w hw)]
      refine (slab_mem_slabComplement_iff h.isEmbedding h.range_subset h.disjoint).2
        (exists_eq_faceLevel ?_)
      simp only [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, sideLevel]
      split <;> norm_num
    · simp only [push, dif_neg hx]
      exact mem_slabComplement_of_notMem x.2.1 fun i w hw => hx ⟨(i, w), hw⟩
  have hzero : ∀ x : W, push (0, x) = x := fun x => by
    by_cases hx : ∃ p : Fin m × SlabDom, e p.1 p.2 = (x : X)
    · obtain ⟨⟨i, w⟩, hw⟩ := hx
      rw [hpush (0, x) i w hw, ← hw]
      simp only [slide, dif_pos (x.2.2 i w hw)]
      congr
      simp
    · simp only [push, dif_neg hx]
  let r : C(W, slabComplement e U) :=
    ⟨fun x => ⟨push (1, x), hend x⟩, (hcont.comp (Continuous.prodMk_right 1)).subtype_mk _⟩
  let ι : C(slabComplement e U, W) := ⟨inclusion hKW, continuous_inclusion hKW⟩
  have := hK.simplyConnectedSpace
  have E : ContinuousMap.HomotopyEquiv W (slabComplement e U) :=
    { toFun := r
      invFun := ι
      left_inv := ContinuousMap.Homotopic.symm
        ⟨⟨⟨fun a => ⟨push a, hmem a⟩, hcont.subtype_mk _⟩,
          fun x => Subtype.ext (hzero x), fun x => Subtype.ext rfl⟩⟩
      right_inv := by
        rw [show r.comp ι = ContinuousMap.id _ from ContinuousMap.ext fun x =>
          Subtype.ext (hfix (1, ι x) x.2)] }
  exact E.simplyConnectedSpace

omit [T2Space X] in
/-- A point of the body away from the middle levels. -/
private theorem mem_levelPart_zero {i : Fin m} {w : SlabDom} :
    e i w ∈ levelPart e U {s | s ≠ 0} ↔ (w.2 : ℝ) ≠ 0 := by
  refine ⟨fun hx => hx.2 i w rfl,
    fun hw => ⟨h.range_subset i (mem_range_self _), fun j w' e' => ?_⟩⟩
  obtain ⟨-, rfl⟩ := slab_apply_eq h.isEmbedding h.disjoint e'
  exact hw

/-- **Loops through the slabs generate.**  For each slab a way from the base point to its lower
face and one back from its upper face, both outside the open slabs, and the straight loop through
it generate the group of the body. -/
theorem exists_coreLoops (hK : IsSimplyConnected (slabComplement e U)) (x₀ : ↥U)
    (hx₀ : (x₀ : X) ∈ slabComplement e U) :
    ∃ (lo hi : Fin m → ↥U) (a : ∀ i, Path x₀ (lo i)) (s : ∀ i, Path (lo i) (hi i))
      (b : ∀ i, Path (hi i) x₀),
      (∀ i t, (a i t : X) ∈ slabComplement e U) ∧ (∀ i t, (b i t : X) ∈ slabComplement e U) ∧
      (∀ i (t : I), (s i t : X) = e i (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.1, t.2.2]⟩)) ∧
      Surjective (FreeGroup.lift fun i => FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((a i).trans (s i)).trans (b i)))) := by
  classical
  have := h.isManifold.locallyPathConnectedSpace
  let z₀ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  let face : Bool → Fin m → ↥U := fun b i => ⟨slabFace e (i, b) z₀, h.range_subset i ⟨_, rfl⟩⟩
  have hfaceK : ∀ b i, (face b i : X) ∈ slabComplement e U := fun b i =>
    slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint (i, b) z₀
  set K' : Set ↥U := Subtype.val ⁻¹' slabComplement e U
  have hKsub : slabComplement e U ⊆ U := fun x hx => hx.1
  have hemb : IsEmbedding (Subtype.val : ↥U → X) := IsEmbedding.subtypeVal
  have hsc : ∀ (S : Set X), S ⊆ U → IsSimplyConnected S →
      IsSimplyConnected ((Subtype.val : ↥U → X) ⁻¹' S) := fun S hS hs =>
    hemb.isSimplyConnected_image.1 (by
      rwa [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hS)])
  have hK' : IsSimplyConnected K' := hsc _ hKsub hK
  have hpc := hK'.isPathConnected
  let a : ∀ i, Path x₀ (face false i) := fun i =>
    (hpc.joinedIn x₀ hx₀ _ (hfaceK false i)).somePath
  let b : ∀ i, Path (face true i) x₀ := fun i =>
    (hpc.joinedIn _ (hfaceK true i) x₀ hx₀).somePath
  have ha : ∀ i t, (a i t : X) ∈ slabComplement e U := fun i =>
    (hpc.joinedIn x₀ hx₀ _ (hfaceK false i)).somePath_mem
  have hb : ∀ i t, (b i t : X) ∈ slabComplement e U := fun i =>
    (hpc.joinedIn _ (hfaceK true i) x₀ hx₀).somePath_mem
  let s : ∀ i, Path (face false i) (face true i) := fun i =>
    { toFun := fun t => ⟨e i (z₀, ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.1, t.2.2]⟩),
        h.range_subset i (mem_range_self _)⟩
      continuous_toFun := ((h.isEmbedding i).continuous.comp
        (continuous_const.prodMk (Continuous.subtype_mk (f := fun t : I => 2 * (t : ℝ) - 1)
          (by fun_prop) fun t => by constructor <;> linarith [t.2.1, t.2.2]))).subtype_mk _
      source' := Subtype.ext (by simp [face, slabFace, faceLevel])
      target' := Subtype.ext (by simp [face, slabFace, faceLevel]; norm_num) }
  refine ⟨face false, face true, a, s, b, ha, hb, fun i t => rfl, ?_⟩
  rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure]
  -- the middle levels taken out
  set R : Set ↥U := Subtype.val ⁻¹' levelPart e U {s | s ≠ 0}
  have hR : IsSimplyConnected R := hsc _ (fun x hx => hx.1)
    (isSimplyConnected_levels h hK (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) (by simp)
      (fun v hv t ht e' => by
        simp only [sideLevel] at e'
        rcases lt_or_gt_of_ne hv with h' | h'
        · rw [if_pos h'] at e'
          obtain rfl : t = 0 := by nlinarith [ht.1, ht.2]
          linarith
        · rw [if_neg (not_lt.2 h'.le)] at e'
          obtain rfl : t = 0 := by nlinarith [ht.1, ht.2]
          linarith) (by norm_num))
  have hKR : ∀ x : ↥U, (x : X) ∈ slabComplement e U → x ∈ R := fun x hx => ⟨x.2, fun i w hw e' => by
    have := abs_level_eq_one h hx hw
    rw [show (w.2 : ℝ) = 0 from e'] at this
    norm_num at this⟩
  let N : Option (Fin m) → Set ↥U := fun o => o.elim R fun i => Subtype.val ⁻¹' slabInterior e i
  have hRo : IsOpen R := by
    have he : R = (⋃ i, Subtype.val ⁻¹' (e i '' {w | (w.2 : ℝ) = 0}))ᶜ := by
      ext x
      simp only [R, mem_preimage, levelPart, mem_ofPred_eq, x.2, true_and, mem_compl_iff,
        mem_iUnion, mem_image, not_exists, not_and, ne_eq]
      exact ⟨fun h' i w hw e' => h' i w e' hw, fun h' i w e' hw => h' i w hw e'⟩
    rw [he]
    exact (isClosed_iUnion_of_finite fun i => IsClosed.preimage continuous_subtype_val
      (((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact).image
        (h.isEmbedding i).continuous).isClosed).isOpen_compl
  have hNo : ∀ o, IsOpen (N o) := fun o => by
    cases o with
    | none => exact hRo
    | some i =>
      obtain ⟨O, hO, e'⟩ := h.exists_isOpen_slabInterior i
      show IsOpen (Subtype.val ⁻¹' slabInterior e i)
      rw [e', preimage_inter, show (Subtype.val ⁻¹' U : Set ↥U) = univ from
        eq_univ_of_forall fun x => x.2, inter_univ]
      exact hO.preimage continuous_subtype_val
  have hcov : ∀ x, ∃ o, x ∈ N o := fun x => by
    by_cases hx : x ∈ R
    · exact ⟨none, hx⟩
    · simp only [R, mem_preimage, levelPart, mem_ofPred_eq, x.2, true_and, not_forall] at hx
      obtain ⟨i, w, hw, h'⟩ := hx
      exact ⟨some i, w, by simp [not_not.1 h'], hw⟩
  have hdense : Dense R := fun x => by
    by_cases hx : x ∈ R
    · exact subset_closure hx
    simp only [R, mem_preimage, levelPart, mem_ofPred_eq, x.2, true_and, not_forall] at hx
    obtain ⟨i, w, hw, h'⟩ := hx
    have h0 : (w.2 : ℝ) = 0 := not_not.1 h'
    let f : Icc (-1 : ℝ) 1 → ↥U := fun v => ⟨e i (w.1, v), h.range_subset i (mem_range_self _)⟩
    have hf : Continuous f :=
      ((h.isEmbedding i).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    have hd : (w.2 : Icc (-1 : ℝ) 1) ∈ closure {v : Icc (-1 : ℝ) 1 | (v : ℝ) ≠ 0} := by
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n => ⟨1 / (n + 1), by
        constructor
        · linarith [show (0 : ℝ) ≤ 1 / (n + 1) by positivity]
        · exact (div_le_one (by positivity)).2 (by simp)⟩,
        fun n => (by positivity : (0 : ℝ) < 1 / (n + 1)).ne', ?_⟩
      rw [tendsto_subtype_rng, h0]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have : f w.2 = x := Subtype.ext hw
    rw [← this]
    exact closure_mono (by
      rintro _ ⟨v, hv, rfl⟩
      exact (mem_levelPart_zero h).2 hv) (image_closure_subset_closure_image hf ⟨_, hd, rfl⟩)
  rw [eq_top_iff, ← closure_edgeLoop_eq_top hNo hcov hR.isPathConnected hdense (hKR x₀ hx₀),
    Subgroup.closure_le]
  -- homotopies in the slabs and outside their middle
  have hRhom : ∀ {u v : ↥U} (p q : Path u v), range p ⊆ R → range q ⊆ R →
      Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := fun {u v} p q hp hq => by
    have := hR.simplyConnectedSpace
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
      (X := R) (x := ⟨u, hp ⟨0, p.source⟩⟩) (y := ⟨v, hp ⟨1, p.target⟩⟩)
      ⟨⟨fun t => ⟨p t, hp ⟨t, rfl⟩⟩, p.continuous.subtype_mk _⟩,
        Subtype.ext p.source, Subtype.ext p.target⟩
      ⟨⟨fun t => ⟨q t, hq ⟨t, rfl⟩⟩, q.continuous.subtype_mk _⟩,
        Subtype.ext q.source, Subtype.ext q.target⟩
    exact Path.Homotopic.Quotient.eq.2 ⟨H.map ⟨Subtype.val, continuous_subtype_val⟩⟩
  rintro γ ⟨o, u, v, pa, p, pb, hpa, hp, hpb, rfl⟩
  cases o with
  | none =>
    have hR' : range ((pa.trans p).trans pb) ⊆ R := by
      rw [Path.trans_range, Path.trans_range]
      exact union_subset (union_subset hpa hp) hpb
    rw [hRhom _ (Path.refl x₀) hR' (by
      rw [Path.refl_range]; exact singleton_subset_iff.2 (hKR x₀ hx₀))]
    exact one_mem _
  | some i =>
    let T : Set ↥U := Subtype.val ⁻¹' range (e i)
    have hT : IsSimplyConnected T := by
      refine hsc _ (h.range_subset i) ?_
      rw [← image_univ]
      refine (h.isEmbedding i).isSimplyConnected_image.2 ?_
      have : ContractibleSpace SlabDom := by
        have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
          ⟨0, mem_closedBall_self zero_le_one⟩
        have := (convex_Icc (-1 : ℝ) 1).contractibleSpace (nonempty_Icc.2 (by norm_num))
        infer_instance
      exact (Homeomorph.Set.univ SlabDom).toHomotopyEquiv.simplyConnectedSpace
    have hThom : ∀ {u v : ↥U} (p q : Path u v), range p ⊆ T → range q ⊆ T →
        Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := fun {u v} p q hp hq => by
      have := hT.simplyConnectedSpace
      obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
        (X := T) (x := ⟨u, hp ⟨0, p.source⟩⟩) (y := ⟨v, hp ⟨1, p.target⟩⟩)
        ⟨⟨fun t => ⟨p t, hp ⟨t, rfl⟩⟩, p.continuous.subtype_mk _⟩,
          Subtype.ext p.source, Subtype.ext p.target⟩
        ⟨⟨fun t => ⟨q t, hq ⟨t, rfl⟩⟩, q.continuous.subtype_mk _⟩,
          Subtype.ext q.source, Subtype.ext q.target⟩
      exact Path.Homotopic.Quotient.eq.2 ⟨H.map ⟨Subtype.val, continuous_subtype_val⟩⟩
    have hsR : range (s i) ⊆ T := range_subset_iff.2 fun t => ⟨_, rfl⟩
    have hpT : range p ⊆ T := fun x hx => by
      obtain ⟨w, -, hw⟩ := (hp hx : (x : X) ∈ slabInterior e i)
      exact ⟨w, hw⟩
    -- the way in a half slab to its face
    have half : ∀ x : ↥U, x ∈ T → x ∈ R → ∃ β, ∃ q : Path x (face β i), range q ⊆ T ∩ R := by
      rintro x ⟨w, hw⟩ hxR
      have hw0 : (w.2 : ℝ) ≠ 0 := hxR.2 i w hw
      let ε : Bool := decide (0 < (w.2 : ℝ))
      have hε : 0 < (w.2 : ℝ) * (faceLevel ε : ℝ) := by
        rcases lt_or_gt_of_ne hw0 with h' | h'
        · simp [ε, faceLevel, not_lt.2 h'.le, h']
        · simp [ε, faceLevel, h']
      let q : Path x (face ε i) :=
        { toFun := fun t => ⟨e i (⟨(1 - (t : ℝ)) • (w.1 : EuclideanSpace ℝ (Fin 2)),
              (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).smul_mem_of_zero_mem
                (mem_closedBall_self zero_le_one) w.1.2 ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩,
              ⟨(1 - (t : ℝ)) * w.2 + t * (faceLevel ε : ℝ),
                convex_Icc (-1 : ℝ) 1 w.2.2 (faceLevel ε).2 (by linarith [t.2.2]) t.2.1
                  (by ring)⟩), h.range_subset i (mem_range_self _)⟩
          continuous_toFun := ((h.isEmbedding i).continuous.comp
            ((Continuous.subtype_mk (by fun_prop) _).prodMk
              (Continuous.subtype_mk (by fun_prop) _))).subtype_mk _
          source' := Subtype.ext (by simp [← hw])
          target' := Subtype.ext (by simp [face, slabFace, z₀]) }
      refine ⟨ε, q, range_subset_iff.2 fun t => ⟨⟨_, rfl⟩, (mem_levelPart_zero h).2 fun e' => ?_⟩⟩
      change (1 - (t : ℝ)) * w.2 + t * (faceLevel ε : ℝ) = 0 at e'
      have h' := congrArg (fun r => r * (faceLevel ε : ℝ)) e'
      simp only [add_mul, mul_assoc, faceLevel_mul_self, zero_mul, mul_one] at h'
      nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) hε.le, t.2.1, t.2.2]
    have huT : u ∈ T := hpT ⟨0, p.source⟩
    have hvT : v ∈ T := hpT ⟨1, p.target⟩
    obtain ⟨εu, qu, hqu⟩ := half u huT (hpa ⟨1, pa.target⟩)
    obtain ⟨εv, qv, hqv⟩ := half v hvT (hpb ⟨0, pb.source⟩)
    let way : Bool → ∀ β, Path x₀ (face β i) := fun _ β => match β with
      | false => a i
      | true => (b i).symm
    have hway : ∀ β, range (way β β) ⊆ R := fun β => by
      cases β
      · exact range_subset_iff.2 fun t => hKR _ (ha i t)
      · show range (b i).symm ⊆ R
        rw [Path.symm_range]
        exact range_subset_iff.2 fun t => hKR _ (hb i t)
    let mid : ∀ β β', Path (face β i) (face β' i) := fun β β' => match β, β' with
      | false, true => s i
      | true, false => (s i).symm
      | false, false => Path.refl _
      | true, true => Path.refl _
    have hmid : ∀ β β', range (mid β β') ⊆ T := fun β β' => by
      cases β <;> cases β' <;> simp only [mid, Path.refl_range, Path.symm_range]
      all_goals first
        | exact hsR
        | exact singleton_subset_iff.2 ⟨_, rfl⟩
    have h1 : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk
        ((qu.trans (mid εu εv)).trans qv.symm) := hThom _ _ hpT (by
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      exact union_subset (union_subset (fun x hx => (hqu hx).1) (hmid _ _))
        fun x hx => (hqv hx).1)
    have h2 : Path.Homotopic.Quotient.mk (pa.trans qu) = Path.Homotopic.Quotient.mk (way εu εu) :=
      hRhom _ _ (by
        rw [Path.trans_range]
        exact union_subset hpa fun x hx => (hqu hx).2) (hway _)
    have h3 : Path.Homotopic.Quotient.mk (qv.symm.trans pb) =
        Path.Homotopic.Quotient.mk (way εv εv).symm :=
      hRhom _ _ (by
        rw [Path.trans_range, Path.symm_range]
        exact union_subset (fun x hx => (hqv hx).2) hpb)
        (by rw [Path.symm_range]; exact hway _)
    have key : Path.Homotopic.Quotient.mk ((pa.trans p).trans pb) = Path.Homotopic.Quotient.mk
        (((way εu εu).trans (mid εu εv)).trans (way εv εv).symm) := by
      simp only [Path.Homotopic.Quotient.mk_trans] at h1 h2 h3 ⊢
      rw [h1, ← h2, ← h3]
      simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [key]
    cases εu <;> cases εv <;> simp only [way, mid]
    · rw [hRhom _ (Path.refl x₀) ?_ (by
        rw [Path.refl_range]; exact singleton_subset_iff.2 (hKR x₀ hx₀))]
      · exact one_mem _
      rw [Path.trans_range, Path.trans_range, Path.refl_range, Path.symm_range]
      exact union_subset (union_subset (hway false) (singleton_subset_iff.2 (hKR _ (hfaceK _ _))))
        (hway false)
    · rw [Path.symm_symm]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    · refine (congrArg (· ∈ Subgroup.closure _) ?_).mpr
        (inv_mem (Subgroup.subset_closure ⟨i, rfl⟩))
      set A := Path.Homotopic.Quotient.mk (a i)
      set B := Path.Homotopic.Quotient.mk (b i)
      set S := Path.Homotopic.Quotient.mk (s i)
      have e3 : (A.trans (S.trans B)).symm = B.symm.trans (S.symm.trans A.symm) := by
        simp only [A, B, S, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
          Path.trans_symm]
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
      rw [FundamentalGroup.inv_def]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      exact (congrArg FundamentalGroup.fromPath e3).symm
    · rw [hRhom _ (Path.refl x₀) ?_ (by
        rw [Path.refl_range]; exact singleton_subset_iff.2 (hKR x₀ hx₀))]
      · exact one_mem _
      have hbR : range (b i) ⊆ R := range_subset_iff.2 fun t => hKR _ (hb i t)
      simp only [Path.trans_range, Path.refl_range, Path.symm_range]
      exact union_subset (union_subset hbR (singleton_subset_iff.2 (hKR _ (hfaceK _ _)))) hbR

end FarTopology.InstantonClosed.Casson

end
