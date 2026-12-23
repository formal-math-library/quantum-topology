/-
Two spaces glued along their ends.
-/
import Canon.Lemmas.CassonGordon.Signature.TubePush
import Canon.Lemmas.Manifold.OpenGluingDesc
import Mathlib.Tactic.Linarith

/-!
# Two spaces glued along their ends

An end of a space is an openly embedded cylinder `L × ℝ` whose tails `t ≤ s` are closed and have
complements of compact closure.  Two ends with one base are glued by `(l, t) ~ (l, -t)`; the glued
space is compact and Hausdorff and is cut into the two pieces before the middle level and a seam
around it, which can be slid into the first piece.

## Main definitions and results

* `CassonGordon.IsCylinderEnd`, `CassonGordon.glueEnds`: ends and their gluing.
* `CassonGordon.t2Space_glueEnds`, `CassonGordon.compactSpace_glueEnds`.
* `CassonGordon.coboundariesOn_seam`: exactness before the seam gives exactness on it.
-/

open Set Function Topology Manifold AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace CassonGordon

variable {L A B : Type} [TopologicalSpace L] [TopologicalSpace A] [TopologicalSpace B]

/-- An end: an openly embedded cylinder with closed tails and compact complements of open tails. -/
structure IsCylinderEnd (a : L × ℝ → A) : Prop where
  /-- The cylinder is openly embedded. -/
  isOpenEmbedding : IsOpenEmbedding a
  /-- Its tails are closed. -/
  isClosed_tail : ∀ t, IsClosed (a '' (univ ×ˢ Ici t))
  /-- Off an open tail the space is compact. -/
  isCompact_core : ∀ t, IsCompact (a '' (univ ×ˢ Ioi t))ᶜ

/-- The cylinder turned over. -/
def flipLine (p : L × ℝ) : L × ℝ := (p.1, -p.2)

omit [TopologicalSpace L] in
/-- Turning over twice is the identity. -/
@[simp]
theorem flipLine_flipLine (p : L × ℝ) : flipLine (flipLine p) = p :=
  Prod.ext rfl (neg_neg _)

/-- Turning over is continuous. -/
theorem continuous_flipLine : Continuous (flipLine (L := L)) :=
  continuous_fst.prodMk continuous_snd.neg

variable [Nonempty L] {a : L × ℝ → A} {b : L × ℝ → B}

/-- The gluing of two cylinders by `(l, t) ~ (l, -t)`. -/
def glueEnds (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) : OpenGluing A B :=
  ⟨⟨range a, ha.isOpen_range⟩, ⟨range b, hb.isOpen_range⟩,
    fun x => b (flipLine ((ha.toOpenPartialHomeomorph a).symm x)),
    fun y => a (flipLine ((hb.toOpenPartialHomeomorph b).symm y)),
    fun _ _ => mem_range_self _, fun _ _ => mem_range_self _,
    by
      rintro _ ⟨p, rfl⟩
      simp [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv],
    by
      rintro _ ⟨p, rfl⟩
      simp [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv],
    (hb.continuous.comp continuous_flipLine).comp_continuousOn
      ((ha.toOpenPartialHomeomorph a).continuousOn_symm.mono fun x hx => by simpa using hx),
    (ha.continuous.comp continuous_flipLine).comp_continuousOn
      ((hb.toOpenPartialHomeomorph b).continuousOn_symm.mono fun x hx => by simpa using hx)⟩

variable {ha : IsOpenEmbedding a} {hb : IsOpenEmbedding b}

/-- The gluing map on the cylinder. -/
theorem glueEnds_σ (p : L × ℝ) : (glueEnds ha hb).σ (a p) = b (flipLine p) := by
  simp [glueEnds, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- The two cylinders in the glued space. -/
theorem inl_end (p : L × ℝ) :
    (glueEnds ha hb).inl (a p) = (glueEnds ha hb).inr (b (flipLine p)) :=
  (glueEnds ha hb).inl_eq_inr_iff.2 ⟨mem_range_self p, glueEnds_σ p⟩

/-- The points glued. -/
theorem exists_of_inl_eq_inr {x : A} {y : B}
    (h : (glueEnds ha hb).inl x = (glueEnds ha hb).inr y) :
    ∃ p, a p = x ∧ b (flipLine p) = y := by
  obtain ⟨⟨p, rfl⟩, hp⟩ := (glueEnds ha hb).inl_eq_inr_iff.1 h
  exact ⟨p, rfl, (glueEnds_σ p).symm.trans hp⟩

omit [Nonempty L] in
/-- A point of the cylinder lies in a tail exactly by its time. -/
theorem mem_tail_iff (ha : IsOpenEmbedding a) {p : L × ℝ} {s : Set ℝ} :
    a p ∈ a '' (univ ×ˢ s) ↔ p.2 ∈ s := by
  rw [ha.injective.mem_set_image]
  simp

/-- **The glued space is Hausdorff.** -/
theorem t2Space_glueEnds [T2Space A] [T2Space B] (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (hca : IsClosed (a '' (univ ×ˢ Ici 0))) (hcb : IsClosed (b '' (univ ×ˢ Ici 0))) :
    T2Space (glueEnds ha hb).Space :=
  OpenGluing.t2Space _ fun x y hx hy => by
    refine ⟨(a '' (univ ×ˢ Ici 0))ᶜ, (b '' (univ ×ˢ Ici 0))ᶜ, hca.isOpen_compl, hcb.isOpen_compl,
      fun h => hx (image_subset_range _ _ h), fun h => hy (image_subset_range _ _ h), ?_⟩
    rintro _ hp ⟨p, rfl⟩ hσ
    have hp' : ¬(0 : ℝ) ≤ p.2 := fun h => hp ((mem_tail_iff ha).2 h)
    rw [glueEnds_σ] at hσ
    exact hσ ((mem_tail_iff hb).2 (show (0 : ℝ) ≤ -p.2 by linarith))

/-- **The glued space is compact.** -/
theorem compactSpace_glueEnds (ha : IsCylinderEnd a) (hb : IsCylinderEnd b) :
    CompactSpace (glueEnds ha.isOpenEmbedding hb.isOpenEmbedding).Space := by
  refine OpenGluing.compactSpace _ (ha.isCompact_core 0) (hb.isCompact_core 0) (fun x => ?_)
    fun y => ?_
  · refine or_iff_not_imp_left.2 fun hx => ?_
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := not_notMem.1 hx
    refine ⟨mem_range_self p, fun h => ?_⟩
    rw [glueEnds_σ, mem_tail_iff hb.isOpenEmbedding] at h
    have : (0 : ℝ) < p.2 := hp
    have : (0 : ℝ) < -p.2 := h
    linarith
  · refine or_iff_not_imp_left.2 fun hy => ?_
    obtain ⟨p, ⟨-, hp⟩, rfl⟩ := not_notMem.1 hy
    refine ⟨mem_range_self p, fun h => ?_⟩
    have e : (glueEnds ha.isOpenEmbedding hb.isOpenEmbedding).τ (b p) = a (flipLine p) := by
      simp [glueEnds, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rw [e, mem_tail_iff ha.isOpenEmbedding] at h
    have : (0 : ℝ) < p.2 := hp
    have : (0 : ℝ) < -p.2 := h
    linarith

/-- The piece of the first space before the seam. -/
def firstCore (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) : Set (glueEnds ha hb).Space :=
  (glueEnds ha hb).inl '' (a '' (univ ×ˢ Ici 0))ᶜ

/-- The piece of the second space before the seam, in a given set. -/
def secondCore (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) (S : Set B) :
    Set (glueEnds ha hb).Space :=
  (glueEnds ha hb).inr '' (S \ b '' (univ ×ˢ Ici 0))

/-- The seam. -/
def seam (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) : Set (glueEnds ha hb).Space :=
  (glueEnds ha hb).inl '' (a '' (univ ×ˢ Ioo (-1) 1))

/-- The seam is open. -/
theorem isOpen_seam : IsOpen (seam ha hb) :=
  (glueEnds ha hb).isOpenEmbedding_inl.isOpenMap _
    (ha.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))

/-- The first piece misses the second pieces. -/
theorem disjoint_firstCore_secondCore (S : Set B) :
    Disjoint (firstCore ha hb) (secondCore ha hb S) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, ⟨-, hy⟩, h⟩
  obtain ⟨p, rfl, rfl⟩ := exists_of_inl_eq_inr h.symm
  rw [mem_compl_iff, mem_tail_iff ha, mem_Ici] at hx
  rw [mem_tail_iff hb, mem_Ici] at hy
  have : ¬(0 : ℝ) ≤ -p.2 := hy
  exact absurd (neg_nonneg.2 (le_of_not_ge hx)) this

/-- Disjoint sets give disjoint second pieces. -/
theorem disjoint_secondCore {S T : Set B} (h : Disjoint S T) :
    Disjoint (secondCore ha hb S) (secondCore ha hb T) :=
  (disjoint_image_iff (glueEnds ha hb).inr_injective).2 (h.mono sdiff_subset sdiff_subset)

/-- The pieces and the seam cover. -/
theorem firstCore_union_secondCore_union_seam {ι : Sort*} {S : ι → Set B} (hS : ⋃ i, S i = univ) :
    firstCore ha hb ∪ (⋃ i, secondCore ha hb (S i)) ∪ seam ha hb = univ := by
  refine eq_univ_of_forall fun q => ?_
  obtain ⟨x | y, rfl⟩ := (glueEnds ha hb).surjective_proj q
  · by_cases hx : x ∈ a '' (univ ×ˢ Ici 0)
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hx
      rcases (show (0 : ℝ) ≤ p.2 from hp).eq_or_lt with h | h
      · refine Or.inr ⟨a p, (mem_tail_iff ha).2 ?_, rfl⟩
        rw [← h]
        norm_num
      · obtain ⟨i, hi⟩ : ∃ i, b (flipLine p) ∈ S i := mem_iUnion.1 (hS.ge (mem_univ _))
        refine Or.inl (Or.inr (mem_iUnion.2 ⟨i, b (flipLine p), ⟨hi, ?_⟩, (inl_end p).symm⟩))
        rw [mem_tail_iff hb]
        exact not_le.2 (show -p.2 < 0 by linarith)
    · exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
  · by_cases hy : y ∈ b '' (univ ×ˢ Ici 0)
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hy
      have hp' : (0 : ℝ) ≤ p.2 := hp
      have e : (glueEnds ha hb).inr (b p) = (glueEnds ha hb).inl (a (flipLine p)) := by
        rw [inl_end, flipLine_flipLine]
      rcases lt_or_ge p.2 1 with h | h
      · exact Or.inr ⟨a (flipLine p), (mem_tail_iff ha).2
          ⟨show -1 < -p.2 by linarith, show -p.2 < 1 by linarith⟩, e.symm⟩
      · refine Or.inl (Or.inl ⟨a (flipLine p), ?_, e.symm⟩)
        rw [mem_compl_iff, mem_tail_iff ha]
        exact not_le.2 (show -p.2 < 0 by linarith)
    · obtain ⟨i, hi⟩ : ∃ i, y ∈ S i := mem_iUnion.1 (hS.ge (mem_univ _))
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, y, ⟨hi, hy⟩, rfl⟩))

/-- A weight around the middle level: `1` for `|t| ≤ 2`, `0` for `3 ≤ |t|`. -/
def middleWeight (t : ℝ) : ℝ := max 0 (min 1 (3 - |t|))

omit [Nonempty L] in
/-- The slide of the cylinder by `c` times the weight. -/
theorem continuous_slide [CompactSpace L] [T2Space A] (ha : IsOpenEmbedding a) (c : ℝ) :
    Continuous fun q : I × A => Function.extend a
      (fun p : L × ℝ => a (p.1, p.2 + c * (q.1 : ℝ) * middleWeight p.2)) id q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
  by_cases hx : x ∈ range a
  · obtain ⟨p, rfl⟩ := hx
    have hemb : IsOpenEmbedding (Prod.map id a : I × (L × ℝ) → I × A) :=
      IsOpenEmbedding.id.prodMap ha
    refine (hemb.continuousAt_iff (x := ((s, p) : I × (L × ℝ)))).1 ?_
    simp only [comp_def, Prod.map, id, ha.injective.extend_apply]
    refine (ha.continuous.comp (Continuous.prodMk ?_ ?_)).continuousAt
    · fun_prop
    · unfold middleWeight
      fun_prop
  · have hK : IsClosed (a '' (univ ×ˢ Icc (-3) 3)) :=
      ((isCompact_univ.prod isCompact_Icc).image ha.continuous).isClosed
    refine (continuous_snd.continuousAt).congr ?_
    filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
      (show (s, x) ∈ Prod.snd ⁻¹' (a '' (univ ×ˢ Icc (-3) 3))ᶜ from
        fun h => hx (image_subset_range _ _ h))] with q hq
    by_cases hq' : q.2 ∈ range a
    · obtain ⟨p, hp⟩ := hq'
      have hw : middleWeight p.2 = 0 := by
        have hq2 : q.2 ∉ a '' (univ ×ˢ Icc (-3) 3) := hq
        rw [← hp, mem_tail_iff ha, mem_Icc] at hq2
        refine max_eq_left (min_le_of_right_le ?_)
        rcases not_and_or.1 hq2 with h | h
        · linarith [neg_le_abs p.2]
        · linarith [le_abs_self p.2]
      rw [← hp, ha.injective.extend_apply, hw, mul_zero, add_zero]
    · rw [Function.extend_apply' _ _ _ hq']
      rfl

/-- **Sliding the seam.**  A cocycle that is exact before the seam is exact on it. -/
theorem coboundariesOn_seam [CompactSpace L] [T2Space A] [T2Space B] {k : ℕ}
    {φ : singularCochain (glueEnds ha hb).Space ℚ k}
    (hφ : φ ∈ singularCocyclesB ℚ (glueEnds ha hb).Space ℚ k)
    (hU : φ ∈ coboundariesOn (firstCore ha hb) k) : φ ∈ coboundariesOn (seam ha hb) k := by
  let D := glueEnds ha hb
  let fA : I → A → A := fun s x => Function.extend a
    (fun p : L × ℝ => a (p.1, p.2 + (-2) * (s : ℝ) * middleWeight p.2)) id x
  let fB : I → B → B := fun s y => Function.extend b
    (fun p : L × ℝ => b (p.1, p.2 + 2 * (s : ℝ) * middleWeight p.2)) id y
  let F : I × D.Space → D.Space := fun q =>
    D.desc (fun x => D.inl (fA q.1 x)) (fun y => D.inr (fB q.1 y)) q.2
  have hagree : ∀ s, ∀ x ∈ D.U, D.inl (fA s x) = D.inr (fB s (D.σ x)) := by
    rintro s _ ⟨p, rfl⟩
    simp only [fA, fB, D, glueEnds_σ, ha.injective.extend_apply, hb.injective.extend_apply]
    rw [inl_end]
    refine congrArg (fun r => D.inr (b r)) (Prod.ext rfl ?_)
    simp only [flipLine, middleWeight, abs_neg]
    ring
  have hF : Continuous F := continuous_iff_continuousAt.2 fun ⟨s, q⟩ => by
    obtain ⟨x | y, rfl⟩ := D.surjective_proj q
    · refine ((IsOpenEmbedding.id.prodMap D.isOpenEmbedding_inl).continuousAt_iff
        (x := ((s, x) : I × A))).1 (Continuous.continuousAt ?_)
      exact D.continuous_inl.comp (continuous_slide ha (-2))
    · refine ((IsOpenEmbedding.id.prodMap D.isOpenEmbedding_inr).continuousAt_iff
        (x := ((s, y) : I × B))).1 (Continuous.continuousAt ?_)
      exact (D.continuous_inr.comp (continuous_slide hb 2)).congr fun z =>
        (D.desc_inr (f := fun x => D.inl (fA z.1 x)) (g := fun y => D.inr (fB z.1 y)) (hagree z.1)
          z.2).symm
  have h0 : ∀ q, F (0, q) = q := fun q => by
    obtain ⟨x | y, rfl⟩ := D.surjective_proj q
    · show D.inl (fA 0 x) = D.inl x
      congr 1
      by_cases hx : ∃ p, a p = x
      · obtain ⟨p, rfl⟩ := hx
        simp [fA, ha.injective.extend_apply]
      · exact Function.extend_apply' _ _ _ hx
    · show F (0, D.inr y) = D.inr y
      rw [show F (0, D.inr y) = D.inr (fB 0 y) from D.desc_inr (hagree 0) y]
      congr 1
      by_cases hy : ∃ p, b p = y
      · obtain ⟨p, rfl⟩ := hy
        simp [fB, hb.injective.extend_apply]
      · exact Function.extend_apply' _ _ _ hy
  let h : C(D.Space, D.Space) := ⟨fun q => F (1, q), hF.comp (Continuous.prodMk_right 1)⟩
  have hh : (ContinuousMap.id D.Space).Homotopic h :=
    ⟨{ toContinuousMap := ⟨F, hF⟩, map_zero_left := h0, map_one_left := fun _ => rfl }⟩
  refine mem_coboundariesOn_of_homotopic hφ hU hh.symm ?_
  rintro _ ⟨_, ⟨p, ⟨-, hp⟩, rfl⟩, rfl⟩
  refine ⟨fA 1 (a p), ?_, rfl⟩
  simp only [fA, ha.injective.extend_apply, Set.Icc.coe_one, mul_one, mem_compl_iff,
    mem_tail_iff ha, mem_Ici, not_le]
  have h1 : middleWeight p.2 = 1 := by
    have : |p.2| < 1 := abs_lt.2 ⟨hp.1, hp.2⟩
    rw [middleWeight, min_eq_left (by linarith), max_eq_right zero_le_one]
  rw [h1]
  linarith [hp.2]

end CassonGordon
