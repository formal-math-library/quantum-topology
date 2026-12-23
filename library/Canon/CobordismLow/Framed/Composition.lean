import Canon.CobordismLow.Framed.Bordism
import Canon.Lemmas.CobordismLow.Glue

/-!
# Identities and composites of framed bordisms

The identity of a framed 0-manifold is its sheet with length zero. The composite of two framed
bordisms follows the first up to its length and the translate of the second from there on, so
composition is strictly associative and unital.

## Main definitions

* `CobordismLow.FramedBordism.id`, `CobordismLow.FramedBordism.comp`.
-/

open Set Filter Topology

noncomputable section

namespace CobordismLow

open FramedSurface

namespace FramedSurface

variable {S T : FramedSurface} {L : ℝ}

open scoped Classical in
/-- Two framed surfaces which agree about the time `L`, the first kept up to that time and the
second after it. -/
def glueTime (S T : FramedSurface) (L : ℝ)
    (h : ∃ δ > 0, AgreeOn (afterTime (L - δ) ∩ beforeTime (L + δ)) S T) : FramedSurface :=
  ofLocal {q | q.2.1 ≤ L ∧ q ∈ S.carrier ∨ L < q.2.1 ∧ q ∈ T.carrier}
    (fun q ↦ if q.2.1 ≤ L then S.frame q else T.frame q)
    (fun q hq ↦ by
      split_ifs with hL
      · exact S.frame_eq_zero q fun h' ↦ hq (.inl ⟨hL, h'⟩)
      · exact T.frame_eq_zero q fun h' ↦ hq (.inr ⟨not_le.1 hL, h'⟩))
    (fun q _ ↦ by
      obtain ⟨δ, hδ, hST⟩ := h
      have hc : Continuous fun r : SurfaceSpace ↦ r.2.1 := continuous_fst.comp continuous_snd
      rcases lt_or_ge q.2.1 (L + δ) with hq | hq
      · refine ⟨S, (hc.continuousAt.eventually (eventually_lt_nhds hq)).mono fun r hr ↦ ?_⟩
        rcases le_or_gt r.2.1 L with hr' | hr'
        · simp [hr', hr'.not_gt]
        · obtain ⟨h1, h2⟩ := hST r ⟨show L - δ < r.2.1 by linarith, hr⟩
          simp [hr', hr'.not_ge, h1, h2]
      · refine ⟨T, (hc.continuousAt.eventually
          (eventually_gt_nhds (show L < q.2.1 by linarith))).mono fun r hr ↦ ?_⟩
        simp [hr, hr.not_ge])

variable (h : ∃ δ > 0, AgreeOn (afterTime (L - δ) ∩ beforeTime (L + δ)) S T)

/-- The glued surface is the first one up to the time of gluing. -/
theorem agreeOn_glueTime_of_le : AgreeOn {q | q.2.1 ≤ L} (glueTime S T L h) S :=
  fun q hq ↦ by
    have hq' : q.2.1 ≤ L := hq
    simp [glueTime, ofLocal, hq', hq'.not_gt]

/-- The glued surface is the second one after the time of gluing. -/
theorem agreeOn_glueTime_of_gt : AgreeOn (afterTime L) (glueTime S T L h) T :=
  fun q hq ↦ by
    have hq' : L < q.2.1 := hq
    simp [glueTime, ofLocal, hq', hq'.not_ge]

/-- The glued surface is the first one until a little after the time of gluing and the second
from a little before it. -/
theorem exists_agreeOn_glueTime : ∃ δ > 0,
    AgreeOn (beforeTime (L + δ)) (glueTime S T L h) S ∧
      AgreeOn (afterTime (L - δ)) (glueTime S T L h) T := by
  obtain ⟨δ, hδ, hST⟩ := id h
  refine ⟨δ, hδ, fun q hq ↦ ?_, fun q hq ↦ ?_⟩ <;> rcases le_or_gt q.2.1 L with hL | hL
  · exact agreeOn_glueTime_of_le h q hL
  · exact (((agreeOn_glueTime_of_gt h).mono inter_subset_left).trans
      (hST.symm.mono fun r (hr : r ∈ afterTime L ∩ beforeTime (L + δ)) ↦
        ⟨lt_trans (sub_lt_self L hδ) hr.1, hr.2⟩)) q ⟨hL, hq⟩
  · exact ((agreeOn_glueTime_of_le h).mono inter_subset_left).trans
      (hST.mono fun r hr ↦ ⟨hr.2, lt_of_le_of_lt hr.1 (lt_add_of_pos_right L hδ)⟩) q ⟨hL, hq⟩
  · exact agreeOn_glueTime_of_gt h q hL

end FramedSurface

namespace FramedBordism

variable {W X Y Z : FramedPoints}

/-- The identity of `X`: the sheet of `X`, of length zero. -/
protected def id (X : FramedPoints) : FramedBordism X X where
  length := 0
  toSurface := X.sheet
  length_nonneg := le_rfl
  isHeightInvariant a := X.translate_sheet a 0
  isCompact_slab := by
    have h : X.sheet.carrier ∩ heightTime ⁻¹' ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 0) =
        (fun x : Ambient ↦ ((0 : ℝ), ((0 : ℝ), x))) '' X.carrier := by
      ext ⟨s, t, u⟩
      simp [FramedPoints.sheet, heightTime, le_antisymm_iff (a := t), and_comm, and_assoc]
      grind
    rw [h]
    exact (X.carrier.finite_toSet.image _).isCompact
  exists_collar := ⟨1, one_pos, .refl _ _, .refl _ _⟩

/-- About the length of the first of two composable bordisms, the first and the translate of the
second are both the sheet of the middle 0-manifold. -/
theorem exists_agreeOn (M : FramedBordism X Y) (N : FramedBordism Y Z) :
    ∃ δ > 0, AgreeOn (afterTime (M.length - δ) ∩ beforeTime (M.length + δ))
      M.toSurface (N.toSurface.translate 0 M.length) := by
  obtain ⟨δ, hδ, -, hM⟩ := M.exists_collar
  obtain ⟨δ', hδ', hN, -⟩ := N.exists_collar
  refine ⟨min δ δ', lt_min hδ hδ', (hM.mono fun q hq ↦ ?_).trans
    (Y.translate_sheet 0 M.length ▸ (hN.translate 0 M.length).symm.mono fun q hq ↦ ?_)⟩
  · have : M.length - min δ δ' < q.2.1 := hq.1
    show M.length - δ < q.2.1
    linarith [min_le_left δ δ']
  · have : q.2.1 < M.length + min δ δ' := hq.2
    show q.2.1 - M.length < δ'
    linarith [min_le_right δ δ']

/-- The surface of a composite of two framed bordisms. -/
def compSurface (M : FramedBordism X Y) (N : FramedBordism Y Z) : FramedSurface :=
  glueTime M.toSurface (N.toSurface.translate 0 M.length) M.length (M.exists_agreeOn N)

variable (M : FramedBordism X Y) (N : FramedBordism Y Z)

/-- The surface of a composite is invariant under translations in height. -/
theorem isHeightInvariant_compSurface : (M.compSurface N).IsHeightInvariant :=
  fun a ↦ eq_of_agreeOn_univ fun q _ ↦ by
    rw [mem_translate, frame_translate, sub_zero]
    rcases le_or_gt q.2.1 M.length with h | h
    · have h1 := agreeOn_glueTime_of_le (M.exists_agreeOn N) q h
      have h2 := agreeOn_glueTime_of_le (M.exists_agreeOn N) (q.1 - a, q.2) h
      exact ⟨h2.1.trans ((M.isHeightInvariant.mem_iff _ q).symm.trans h1.1.symm),
        h2.2.trans ((M.isHeightInvariant.frame_eq _ q).symm.trans h1.2.symm)⟩
    · have h1 := agreeOn_glueTime_of_gt (M.exists_agreeOn N) q h
      have h2 := agreeOn_glueTime_of_gt (M.exists_agreeOn N) (q.1 - a, q.2) h
      have hN := N.isHeightInvariant.translate M.length
      exact ⟨h2.1.trans ((hN.mem_iff _ q).symm.trans h1.1.symm),
        h2.2.trans ((hN.frame_eq _ q).symm.trans h1.2.symm)⟩

/-- The surface of a composite is compact over the sum of the lengths. -/
theorem isCompact_compSurface_slab : IsCompact ((M.compSurface N).carrier ∩
    heightTime ⁻¹' ({(0 : ℝ)} ×ˢ Icc 0 (M.length + N.length))) := by
  obtain ⟨δ, hδ, hM, hN⟩ := exists_agreeOn_glueTime (M.exists_agreeOn N)
  have key : (M.compSurface N).carrier ∩
        heightTime ⁻¹' ({(0 : ℝ)} ×ˢ Icc 0 (M.length + N.length)) =
      (M.toSurface.carrier ∩ heightTime ⁻¹' ({(0 : ℝ)} ×ˢ Icc 0 M.length)) ∪
        (fun q : SurfaceSpace ↦ q + (0, (M.length, 0))) ''
          (N.toSurface.carrier ∩ heightTime ⁻¹' ({(0 : ℝ)} ×ˢ Icc 0 N.length)) := by
    ext q
    constructor
    · rintro ⟨hq, hs, h0, h1⟩
      rcases le_or_gt q.2.1 M.length with h | h
      · exact .inl ⟨(agreeOn_glueTime_of_le (M.exists_agreeOn N) q h).1.1 hq, hs, h0, h⟩
      · refine .inr ⟨q - (0, (M.length, 0)),
          ⟨(agreeOn_glueTime_of_gt (M.exists_agreeOn N) q h).1.1 hq, ?_⟩, sub_add_cancel q _⟩
        simp [heightTime] at hs h1 ⊢
        exact ⟨hs, by linarith, by linarith⟩
    · rintro (⟨hq, hs, h0, h1⟩ | ⟨r, ⟨hr, hs, h0, h1⟩, rfl⟩)
      · exact ⟨(agreeOn_glueTime_of_le (M.exists_agreeOn N) q h1).1.2 hq, hs, h0,
          h1.trans (le_add_of_nonneg_right N.length_nonneg)⟩
      · refine ⟨(hN _ ?_).1.2 ?_, ?_⟩
        · simp [afterTime, heightTime] at h0 ⊢
          linarith
        · simpa [translate] using hr
        · simp [heightTime] at hs h0 h1 ⊢
          exact ⟨hs, by linarith [M.length_nonneg], by linarith⟩
  rw [key]
  exact M.isCompact_slab.union (N.isCompact_slab.image (continuous_id.add continuous_const))

/-- The surface of a composite is the sheet of the source near the start and the sheet of the
target near the sum of the lengths. -/
theorem exists_collar_compSurface : ∃ δ > 0,
    AgreeOn (beforeTime δ) (M.compSurface N) X.sheet ∧
      AgreeOn (afterTime (M.length + N.length - δ)) (M.compSurface N) Z.sheet := by
  obtain ⟨δ₁, hδ₁, hX, -⟩ := M.exists_collar
  obtain ⟨δ₂, hδ₂, -, hZ⟩ := N.exists_collar
  obtain ⟨δ, hδ, hM, hN⟩ := exists_agreeOn_glueTime (M.exists_agreeOn N)
  refine ⟨min δ₁ (min δ₂ δ), lt_min hδ₁ (lt_min hδ₂ hδ),
    (hM.mono fun q hq ↦ ?_).trans (hX.mono fun q hq ↦ ?_),
    (hN.mono fun q hq ↦ ?_).trans
      (Z.translate_sheet 0 M.length ▸ (hZ.translate 0 M.length).mono fun q hq ↦ ?_)⟩ <;>
    simp [afterTime, beforeTime] at hq ⊢ <;>
    linarith [M.length_nonneg, N.length_nonneg, min_le_left δ₁ (min δ₂ δ),
      min_le_right δ₁ (min δ₂ δ), min_le_left δ₂ δ, min_le_right δ₂ δ]

/-- The composite of two framed bordisms, in the order of Mathlib: `M` up to its length, with its
framing, and then `N` moved in time by the length of `M`, with its framing. The two are glued
along the sheet of the middle 0-manifold, which both are near the time of gluing.

See more: pstragowski-dualizable-objects-bicategories p.60
Convention: bordisms are glued along product collars and their lengths add, the second being moved in time by the length of the first, so that no choice of collar enters. -/
def comp : FramedBordism X Z where
  length := M.length + N.length
  toSurface := M.compSurface N
  length_nonneg := add_nonneg M.length_nonneg N.length_nonneg
  isHeightInvariant := M.isHeightInvariant_compSurface N
  isCompact_slab := M.isCompact_compSurface_slab N
  exists_collar := M.exists_collar_compSurface N

/-- An identity 1-morphism has length zero. -/
@[simp]
theorem length_id (X : FramedPoints) : (FramedBordism.id X).length = 0 := rfl

/-- The surface of an identity 1-morphism is the sheet of its framed points. -/
@[simp]
theorem toSurface_id (X : FramedPoints) : (FramedBordism.id X).toSurface = X.sheet := rfl

/-- The length of a composite is the sum of the two lengths. -/
@[simp]
theorem length_comp : (M.comp N).length = M.length + N.length := rfl

/-- A composite is its first factor up to the length of that factor. -/
theorem agreeOn_comp_of_le :
    AgreeOn {q | q.2.1 ≤ M.length} (M.comp N).toSurface M.toSurface :=
  agreeOn_glueTime_of_le (M.exists_agreeOn N)

/-- A composite is the translate of its second factor after the length of the first. -/
theorem agreeOn_comp_of_gt :
    AgreeOn (afterTime M.length) (M.comp N).toSurface (N.toSurface.translate 0 M.length) :=
  agreeOn_glueTime_of_gt (M.exists_agreeOn N)

/-- A composite is its first factor until a little after the length of that factor and the
translate of its second factor from a little before. -/
theorem exists_agreeOn_comp : ∃ δ > 0,
    AgreeOn (beforeTime (M.length + δ)) (M.comp N).toSurface M.toSurface ∧
      AgreeOn (afterTime (M.length - δ)) (M.comp N).toSurface
        (N.toSurface.translate 0 M.length) :=
  exists_agreeOn_glueTime (M.exists_agreeOn N)

/-- The identity is a left unit of composition, strictly. -/
theorem id_comp (M : FramedBordism X Y) : (FramedBordism.id X).comp M = M := by
  refine FramedBordism.ext (zero_add _) (eq_of_agreeOn_univ fun q _ ↦ ?_)
  rcases le_or_gt q.2.1 0 with h | h
  · obtain ⟨δ, hδ, hX, -⟩ := M.exists_collar
    refine ((agreeOn_comp_of_le (FramedBordism.id X) M).trans ?_) q h
    exact hX.symm.mono fun r (hr : r.2.1 ≤ 0) ↦ lt_of_le_of_lt hr hδ
  · simpa using agreeOn_comp_of_gt (FramedBordism.id X) M q h

/-- The identity is a right unit of composition, strictly. -/
theorem comp_id (M : FramedBordism X Y) : M.comp (FramedBordism.id Y) = M := by
  refine FramedBordism.ext (add_zero _) (eq_of_agreeOn_univ fun q _ ↦ ?_)
  rcases le_or_gt q.2.1 M.length with h | h
  · exact agreeOn_comp_of_le M _ q h
  · obtain ⟨δ, hδ, -, hY⟩ := M.exists_collar
    refine ((agreeOn_comp_of_gt M _).trans ?_) q h
    rw [toSurface_id, Y.translate_sheet]
    exact hY.symm.mono fun r hr ↦ lt_trans (sub_lt_self _ hδ) hr

/-- Composition is strictly associative. -/
theorem comp_assoc (M : FramedBordism W X) (N : FramedBordism X Y) (P : FramedBordism Y Z) :
    (M.comp N).comp P = M.comp (N.comp P) := by
  refine FramedBordism.ext (add_assoc _ _ _) (eq_of_agreeOn_univ fun q _ ↦ ?_)
  have hMN : (M.comp N).length = M.length + N.length := rfl
  have ht : (q - ((0 : ℝ), (M.length, (0 : Ambient)))).2.1 = q.2.1 - M.length := rfl
  rcases le_or_gt q.2.1 M.length with h | h
  · have h1 := agreeOn_comp_of_le (M.comp N) P q
      (show q.2.1 ≤ (M.comp N).length by linarith [N.length_nonneg])
    have h2 := agreeOn_comp_of_le M N q h
    have h3 := agreeOn_comp_of_le M (N.comp P) q h
    exact ⟨h1.1.trans (h2.1.trans h3.1.symm), h1.2.trans (h2.2.trans h3.2.symm)⟩
  · have h3 := agreeOn_comp_of_gt M (N.comp P) q h
    rcases le_or_gt (q.2.1 - M.length) N.length with h' | h'
    · have h1 := agreeOn_comp_of_le (M.comp N) P q
        (show q.2.1 ≤ (M.comp N).length by linarith)
      have h2 := agreeOn_comp_of_gt M N q h
      have h4 := (agreeOn_comp_of_le N P).translate 0 M.length q (ht.trans_le h')
      exact ⟨h1.1.trans (h2.1.trans (h4.1.symm.trans h3.1.symm)),
        h1.2.trans (h2.2.trans (h4.2.symm.trans h3.2.symm))⟩
    · have h1 := agreeOn_comp_of_gt (M.comp N) P q
        (show (M.comp N).length < q.2.1 by linarith)
      have h4 := (agreeOn_comp_of_gt N P).translate 0 M.length q (h'.trans_eq ht.symm)
      rw [translate_translate, zero_add, add_comm, ← hMN] at h4
      exact ⟨h1.1.trans (h4.1.symm.trans h3.1.symm), h1.2.trans (h4.2.symm.trans h3.2.symm)⟩

end FramedBordism

end CobordismLow
