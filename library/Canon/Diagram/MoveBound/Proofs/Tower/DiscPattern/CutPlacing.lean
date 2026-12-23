/-
The complex of tetrahedra cut along a flat pattern, placed in the cut space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutCorners

/-!
# The cut complex in the cut space

A pattern on the complex of cells of labelled tetrahedra has on every edge the points of flat
discs, and each arc joins two points of one disc. The complex cut along it is placed in what the
open bands about the flat discs leave: segments run between band ends on old edges and the two
sides of an arc run in faces along the band. Its cells are the cells of the positions.

## Main results

* `LowDimensionalTopology.Tower.isPlaced_cutPos`: the cut complex is placed.
* `LowDimensionalTopology.Tower.placedSpace_cutPos`: its polyhedron is the cut space.
* `LowDimensionalTopology.Tower.facet_cutPos_beside`, `LowDimensionalTopology.Tower.facet_cutPos_old`: where the new
  lakes and the old regions are.

This file contains auxiliary lemmas only.
-/

open Set Equiv NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Retriangulate
  NormalSurfaces.Knottedness
open Simplicial (EdgeDart edgeDartEquiv far apex)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern}

variable (hx : IsLabelledNumbers V x)
  (hcount : ∀ d : Fin h.simplicialComplex.size, P.count d + 1 = dartGaps x d)
  (harc : ∀ p : PatternedComplex.Point P.count, ∃ (k : Fin 7) (j : ℕ),
    j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
    ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
      (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
        ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)

include hx hcount in
/-- **Every corner of a cell is a tail.** -/
theorem exists_cutDart (p : Σ t, Position x t) (j : CutCorner (fullCuts p.2)) :
    ∃ u : P.CutDart, cutCell x u = p ∧ cutBary x u = cutPoint (fullCuts p.2) j := by
  obtain ⟨t, p⟩ := p
  have hy := cutPoint_mem_cutBody j
  suffices hu : ∃ u : P.CutDart, cutTet u = t ∧ cutBary x u = cutPoint (fullCuts p) j by
    obtain ⟨u, rfl, hb⟩ := hu
    refine ⟨u, ?_, hb⟩
    simp only [cutCell]
    rw [positionOf_eq (p := p) (by rw [hb]; exact hy)]
  rcases j with ⟨a, ha⟩ | ⟨⟨q, a, b⟩, ha, hb, hq⟩
  · obtain ⟨b, hba⟩ := exists_ne a
    obtain ⟨z, hz₁, -⟩ := exists_edgeDart a b hba.symm
    refine ⟨.seg ⟨(dartEquiv h).symm (t, z), 0⟩, by simp [cutTet, cutStep], ?_⟩
    simp [cutBary, cutStep, dartPoint_zero, cutPoint, hz₁]
  have hab : a ≠ b := by rintro rfl; linarith
  set s : ℝ := -fullCuts p q a / (fullCuts p q b - fullCuts p q a) with hs
  have hsp : cutPoint (fullCuts p) (.inr ⟨(q, a, b), ha, hb, hq⟩) = edgePoint a b s := by
    have hd : fullCuts p q b - fullCuts p q a ≠ 0 := by linarith
    show edgeZero (fullCuts p q) a b = _
    simp only [edgeZero, edgePoint, hs]
    congr 2
    field_simp
    ring
  rw [hsp] at hy ⊢
  obtain ⟨z, rfl, rfl⟩ := exists_edgeDart a b hab
  set d : Fin h.simplicialComplex.size := (dartEquiv h).symm (t, z) with hd
  have hed : dartEquiv h d = (t, z) := (dartEquiv h).apply_symm_apply _
  let y : stdSimplex ℝ (Fin 4) := ⟨edgePoint z.1 (far z) s,
    fun c => hy.2 (.inl c), sum_edgePoint s⟩
  have hz : cutForm (fullCuts p) (.inr q) (edgePoint z.1 (far z) s) = 0 := by
    rw [← hsp]
    exact (cutForm_cutPoint _ _).1 (by simp [cutSides])
  have hclosed := mem_flatBand_of_fullCuts (y := y) hz
  have hopen : y ∉ flatBand x t {r | |r| < 1 / 4} :=
    notMem_flatBand_of_mem_cutBody (p := p) (cutBody_fullCuts p ▸ hy)
  rw [mem_flatBand_edgePoint hx.numbers hab (R := {r | |r| ≤ 1 / 4})
    (fun r hr => by simpa using hr)
    (fun r hr => lt_of_le_of_lt (show |r| ≤ 1 / 4 from hr) (by norm_num)) (y := y) rfl] at hclosed
  rw [mem_flatBand_edgePoint hx.numbers hab (R := {r | |r| < 1 / 4})
    (fun r hr => by simpa using hr)
    (fun r hr => lt_trans (show |r| < 1 / 4 from hr) (by norm_num)) (y := y) rfl] at hopen
  obtain ⟨i, hi, hle⟩ := hclosed
  have hge : 1 / 4 ≤ |s * edgeGaps x t z.1 (far z) - (i + 1)| :=
    not_lt.1 fun hlt => hopen ⟨i, hi, hlt⟩
  have hg : dartGaps x d = edgeGaps x t z.1 (far z) := by
    rw [dartGaps, show dartEquiv h d = (t, z) from hed]
  have hN : (0 : ℝ) < edgeGaps x t z.1 (far z) := Nat.cast_pos.2 (edgeGaps_pos hab)
  have hc := hcount d
  rcases (abs_eq (by norm_num)).1 (le_antisymm hle hge) with hr | hr
  · refine ⟨.seg ⟨d, ⟨i + 1, by omega⟩⟩, congrArg Prod.fst hed, ?_⟩
    simp only [cutBary, cutStep, Nat.succ_ne_zero, if_false, dartPoint, hg,
      show dartEquiv h d = (t, z) from hed]
    congr 1
    field_simp
    push_cast
    linarith
  · refine ⟨.along ⟨d, ⟨i, by omega⟩⟩, congrArg Prod.fst hed, ?_⟩
    simp only [cutBary, cutStep, dartPoint, hg, show dartEquiv h d = (t, z) from hed]
    congr 1
    field_simp
    push_cast
    linarith

omit hcount harc in
include hx in
/-- A point with all weights positive is in one tetrahedron. -/
theorem eq_of_placeMap_pos {t t' : Fin n} {y y' : Fin 4 → ℝ}
    (he : placeMap V t y = placeMap V t' y') (hy : ∀ b, 0 < y b) : t = t' := by
  choose f hf _ using fun b => exists_label_of_ne_zero hx.label_injective he (hy b).ne'
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.1 fun b c e =>
    hx.label_injective t (by rw [← hf b, ← hf c, e])
  refine hx.eq_of_range_eq t t' (Subset.antisymm (range_subset_iff.2 fun b => ⟨f b, hf b⟩)
    (range_subset_iff.2 fun c => ?_))
  obtain ⟨b, rfl⟩ := hbij.2 c
  exact ⟨b, (hf b).symm⟩

omit hx hcount harc in
/-- Off the new lakes the side is the face of the old dart. -/
theorem cutDartSide_of_ne_beside {u : P.CutDart} (hu : ∀ p, u ≠ .beside p) :
    cutDartSide x u = .inl (apex (dartEquiv h (P.origin u)).2) := by
  rcases u with y | p | p
  · rfl
  · rfl
  · exact absurd rfl (hu p)

omit hcount harc in
include hx in
/-- A point inside a face that is in another tetrahedron is inside a face of that one. -/
theorem exists_matched_face {t t' : Fin n} (hne : t' ≠ t) {a : Fin 4} {y y' : Fin 4 → ℝ}
    (he : placeMap V t y = placeMap V t' y') (ha : y a = 0) (hy : ∀ b, b ≠ a → 0 < y b) :
    ∃ a', Stage.Matched V (t, a) (t', a') ∧ y' a' = 0 ∧ ∀ b', b' ≠ a' → 0 < y' b' := by
  have hsub : Stage.faceSet V (t, a) ⊆ Finset.univ.image (V t') := fun w hw => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨b', hb', -⟩ := exists_label_of_ne_zero hx.label_injective he
      (hy b (Finset.ne_of_mem_erase hb)).ne'
    exact Finset.mem_image.2 ⟨b', Finset.mem_univ _, hb'⟩
  have hcard : ∀ q : Fin n × Fin 4, (Stage.faceSet V q).card = 3 := fun q => by
    rw [Stage.faceSet, Finset.card_image_of_injective _ (hx.label_injective _),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  obtain ⟨a', ha'⟩ : ∃ a', V t' a' ∉ Stage.faceSet V (t, a) := by
    by_contra hcon
    push Not at hcon
    have := Finset.card_le_card (s := Finset.univ.image (V t')) (t := Stage.faceSet V (t, a))
      fun w hw => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hw
        exact hcon b
    rw [Finset.card_image_of_injective _ (hx.label_injective _), hcard] at this
    simp at this
  have hface : Stage.faceSet V (t, a) = Stage.faceSet V (t', a') := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [hcard, hcard])
    obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 (hsub hw)
    exact Finset.mem_image.2
      ⟨b', Finset.mem_erase.2 ⟨fun e => ha' (by simp only at e; subst e; exact hw),
        Finset.mem_univ _⟩, rfl⟩
  refine ⟨a', ⟨hne, hface.symm⟩, ?_, fun b' hb' => ?_⟩
  · rw [← placeMap_apply_label hx.label_injective t' y' a', ← he]
    by_cases hex : ∃ b, V t b = V t' a'
    · obtain ⟨b, hb⟩ := hex
      rw [← hb, placeMap_apply_label hx.label_injective]
      rcases eq_or_ne b a with rfl | hba
      · exact ha
      · exact absurd (Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨hba, Finset.mem_univ _⟩, hb⟩) ha'
    · push Not at hex
      exact placeMap_apply_of_notMem _ _ hex
  · have hmem : V t' b' ∈ Stage.faceSet V (t, a) := hface ▸
      Finset.mem_image.2 ⟨b', Finset.mem_erase.2 ⟨hb', Finset.mem_univ _⟩, rfl⟩
    obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 hmem
    have := congrFun he (V t' b')
    rw [placeMap_apply_label hx.label_injective] at this
    rw [← this, ← hbe, placeMap_apply_label hx.label_injective]
    exact hy b (Finset.ne_of_mem_erase hb)

omit hx hcount harc in
/-- The kind of the face of a dart is glued when it is matched. -/
theorem kind_of_matched {d : Fin h.simplicialComplex.size} {q : Fin n × Fin 4}
    (e : Stage.Matched V ((dartEquiv h d).1, apex (dartEquiv h d).2) q) :
    h.simplicialComplex.kind d = .glued :=
  (Simplicial.glueFun_of_matched h e).1

include hx hcount harc in
/-- **An inner point of a side is in the glued side alone.** -/
theorem cutDartSide_meet (u : P.CutDart) (p' : Σ t, Position x t) {y y' : Fin 4 → ℝ}
    (hy : y ∈ cutBody (fullCuts (cutCell x u).2)) (hy' : y' ∈ cutBody (fullCuts p'.2))
    (he : placeMap V (cutCell x u).1 y = placeMap V p'.1 y')
    (honly : ∀ i, cutForm (fullCuts (cutCell x u).2) i y = 0 ↔ i = cutDartSide x u) :
    p' = cutCell x u ∨ P.cutKind u = .glued ∧ p' = cutCell x (P.cutGlue u) ∧
      ∀ i, cutForm (fullCuts p'.2) i y' = 0 → i = cutDartSide x (P.cutGlue u) := by
  obtain ⟨t', pp'⟩ := p'
  change placeMap V (cutTet u) y = placeMap V t' y' at he
  by_cases ht : t' = cutTet u
  · subst ht
    left
    have := placeMap_injective hx.label_injective _ he
    subst this
    simp only [cutCell]
    exact congrArg (Sigma.mk _) (position_unique hy' hy)
  right
  have hys : ∀ b, 0 ≤ y b := fun b => hy.2 (.inl b)
  obtain ⟨a, ha⟩ : ∃ a, y a = 0 := by
    by_contra hcon
    push Not at hcon
    exact ht (eq_of_placeMap_pos hx he fun b => (hys b).lt_of_ne' (hcon b)).symm
  have hsa := (honly (.inl a)).1 ha
  have hu : ∀ p, u ≠ .beside p := fun p e => by subst e; simp [cutDartSide] at hsa
  rw [cutDartSide_of_ne_beside hu, Sum.inl.injEq] at hsa
  subst hsa
  have hpos : ∀ b, b ≠ apex (dartEquiv h (P.origin u)).2 → 0 < y b := fun b hb =>
    (hys b).lt_of_ne' fun h0 => hb (by
      have := (honly (.inl b)).1 h0
      rwa [cutDartSide_of_ne_beside hu, Sum.inl.injEq] at this)
  obtain ⟨a', hm, ha', hpos'⟩ := exists_matched_face hx ht he ha hpos
  obtain ⟨-, -, h3, h4⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  have hband : (⟨y', mem_stdSimplex_of_mem_cutBody hy'⟩ : stdSimplex ℝ (Fin 4)) ∉
      flatBand x t' {r | |r| ≤ 1 / 4} := fun hb => by
    rw [hx.mem_flatBand_iff h3 h4 (t := cutTet u) (u := t')
      (y := ⟨y, mem_stdSimplex_of_mem_cutBody hy⟩) he] at hb
    obtain ⟨q, hq⟩ := exists_fullCuts_of_mem_flatBand hy hb
    have := (honly _).1 hq
    rw [cutDartSide_of_ne_beside hu] at this
    exact Sum.inr_ne_inl this
  have hm' : Stage.Matched V ((dartEquiv h (P.origin u)).1, apex (dartEquiv h (P.origin u)).2)
      (t', a') := by
    rw [← cutTet_eq]
    exact hm
  have hk : P.cutKind u = .glued := by
    have := kind_of_matched hm'
    rcases u with w | w | w
    · exact this
    · exact this
    · exact absurd rfl (hu w)
  obtain ⟨d, hd, hg⟩ := P.origin_cutGlue hk
  obtain ⟨hd₁, hd₂⟩ := eq_of_sameRegion_simplicial hd
  obtain ⟨q, hq, hq₁, hq₂, -⟩ :=
    exists_matched_glue ((h.simplicialComplex.kind_eq_of_sameRegion hd).trans (kind_of_matched hm'))
  rw [hd₁, hd₂] at hq
  obtain rfl : q = (t', a') := h.matched_unique _ _ _ hq hm'
  have hgu : ∀ p, P.cutGlue u ≠ .beside p := fun p e => by
    have := congrArg (P.cutKind) e
    rw [P.cutKind_cutGlue, hk] at this
    cases this
  have htg : cutTet (P.cutGlue u) = t' := by rw [cutTet_eq, hg, hq₁]
  refine ⟨hk, ?_, fun i hi => ?_⟩
  · have hb₁ := cutBary_mem_cell hx hcount harc (P.cutFlip u)
    rw [cutCell_flip hx hcount harc] at hb₁
    have hglue := placeMap_cutGlue (x := x) hcount u hk
    rw [htg] at hglue
    have hpos₁ : positionOf x t' (cutBary x (P.cutGlue u)) = pp' := by
      refine (positionOf_eq_of_segment (y := ⟨y', mem_stdSimplex_of_mem_cutBody hy'⟩)
        (z := ⟨_, cutBary_mem hcount (P.cutGlue u)⟩) fun w r hr hw => ?_).trans (positionOf_eq hy')
      have hmid : (1 - r) • y + r • cutBary x (P.cutFlip u) ∈
          cutBody (positionCuts (cutCell x u).2) := by
        rw [← cutBody_fullCuts]
        refine ⟨?_, fun i => ?_⟩
        · exact sumOne_line_mem _ hy.1 _ hb₁.1 r
        · rw [isAffineForm_cutForm]
          exact add_nonneg (mul_nonneg (by linarith [hr.2]) (hy.2 i))
            (mul_nonneg hr.1 (hb₁.2 i))
      refine hx.notMem_flatBand_of_mem_cell (t := cutTet u) (u := t')
        (y := ⟨_, mem_stdSimplex_of_mem_cutBody hmid⟩) hmid ?_
      show placeMap V (cutTet u) ((1 - r) • y + r • cutBary x (P.cutFlip u)) =
        placeMap V t' (w : Fin 4 → ℝ)
      rw [hw, map_add, map_add, map_smul, map_smul, map_smul, map_smul, he]
      exact congrArg (_ + r • ·) hglue.symm
    subst htg
    simp only [cutCell]
    exact congrArg (Sigma.mk _) hpos₁.symm
  · rw [cutDartSide_of_ne_beside hgu, hg, hq₂]
    rcases i with b | q
    · exact congrArg Sum.inl (by_contra fun hb => (hpos' b hb).ne' hi)
    · exact absurd
        (mem_flatBand_of_fullCuts (y := ⟨y', mem_stdSimplex_of_mem_cutBody hy'⟩) hi) hband

omit hx hcount harc in
/-- The operations of the cut complex in cut darts. -/
theorem cutEquiv_symm_apply (d : Fin (h.simplicialComplex.cut P).size) :
    (PatternedComplex.cutEquiv P).symm ((h.simplicialComplex.cut P).rot d) =
        P.cutNext (P.cutFlip ((PatternedComplex.cutEquiv P).symm d)) ∧
      (PatternedComplex.cutEquiv P).symm ((h.simplicialComplex.cut P).flip d) =
        P.cutFlip ((PatternedComplex.cutEquiv P).symm d) ∧
      (PatternedComplex.cutEquiv P).symm ((h.simplicialComplex.cut P).next d) =
        P.cutNext ((PatternedComplex.cutEquiv P).symm d) ∧
      (PatternedComplex.cutEquiv P).symm ((h.simplicialComplex.cut P).glue d) =
        P.cutGlue ((PatternedComplex.cutEquiv P).symm d) ∧
      (h.simplicialComplex.cut P).kind d = P.cutKind ((PatternedComplex.cutEquiv P).symm d) := by
  obtain ⟨u, rfl⟩ := (PatternedComplex.cutEquiv P).surjective d
  simp only [Equiv.symm_apply_apply, PatternedComplex.cut_rot, PatternedComplex.cut_flip,
    PatternedComplex.cut_next, PatternedComplex.cut_glue, PatternedComplex.cut_kind, and_self]

include hx hcount harc in
/-- **The darts of the cut complex are the corners with sides of the cells of the positions.** -/
theorem isCornerDarts_cut :
    IsCornerDarts (h.simplicialComplex.cut P) (fun p : Σ t, Position x t => fullCuts p.2)
      (fun p => placeMap V p.1) (fun d => cutCell x ((PatternedComplex.cutEquiv P).symm d))
      (fun d => cutBary x ((PatternedComplex.cutEquiv P).symm d))
      (fun d => cutDartSide x ((PatternedComplex.cutEquiv P).symm d)) where
  separated p := isSeparatedCuts_fullCuts hx.numbers p.2
  injective p := placeMap_injective hx.label_injective p.1
  exists_corner d := exists_cutCorner hx hcount harc _
  cellOf_flip d := by
    rw [(cutEquiv_symm_apply d).2.1]
    exact cutCell_flip hx hcount harc _
  cellOf_rot d := by
    rw [(cutEquiv_symm_apply d).1]
    exact cutCell_rot hcount _
  corner_rot d := by
    rw [(cutEquiv_symm_apply d).1]
    exact (cutBary_rot hcount _).1
  side_next d := by
    rw [(cutEquiv_symm_apply d).2.2.1]
    exact cutDartSide_next hx hcount harc _
  side_flip_ne d := by
    rw [(cutEquiv_symm_apply d).2.1]
    exact cutDartSide_flip_ne _
  corner_flip_ne d := by
    rw [(cutEquiv_symm_apply d).2.1]
    exact cutBary_flip_ne hcount _
  eq_of d d' hc hb hs := (PatternedComplex.cutEquiv P).symm.injective
    (cutDart_ext hcount (congrArg Sigma.fst hc).symm hb.symm hs.symm).symm
  exists_dart p j := by
    obtain ⟨u, hu, hb⟩ := exists_cutDart hx hcount p j
    exact ⟨PatternedComplex.cutEquiv P u,
      ((congrArg (cutCell x) ((PatternedComplex.cutEquiv P).symm_apply_apply u))).trans hu,
      ((congrArg (cutBary x) ((PatternedComplex.cutEquiv P).symm_apply_apply u))).trans hb⟩
  glue_flip d hd := by
    obtain ⟨-, hf, -, hg, hk⟩ := cutEquiv_symm_apply d
    rw [hf, hg]
    exact placeMap_cutGlue hcount _ (hk ▸ hd)
  cell_meet p p' y y' hy hy' he hpos := by
    obtain ⟨t, p⟩ := p
    obtain ⟨t', p'⟩ := p'
    obtain rfl := eq_of_placeMap_pos hx he fun b => hpos (.inl b)
    rw [← placeMap_injective hx.label_injective _ he] at hy'
    exact congrArg _ (position_unique hy hy')
  side_meet d p' y y' hy hy' he honly := by
    obtain ⟨-, -, -, hg, hk⟩ := cutEquiv_symm_apply d
    rw [hg, hk]
    exact cutDartSide_meet hx hcount harc _ p' hy hy' he honly

include hx hcount harc in
/-- **The complex cut along a flat pattern is placed.** -/
theorem isPlaced_cutPos : IsPlaced (h.simplicialComplex.cut P) (cutPos x P) :=
  (isCornerDarts_cut hx hcount harc).isPlaced

include hx hcount harc in
/-- **The polyhedron of the cut complex is the cut space.** -/
theorem placedSpace_cutPos :
    placedSpace (h.simplicialComplex.cut P) (cutPos x P) = cutComplement V x := by
  rw [← IsLabelledNumbers.iUnion_cell]
  refine (isCornerDarts_cut hx hcount harc).placedSpace_eq.trans (iUnion_congr fun p => ?_)
  rw [cutBody_fullCuts]
  rfl

include hx hcount harc in
/-- **A new lake is on the edge of a band.** -/
theorem facet_cutPos_beside (p : PatternedComplex.Point P.count) :
    facet (h.simplicialComplex.cut P) (cutPos x P) (PatternedComplex.cutEquiv P (.beside p)) ⊆
      (fun y : stdSimplex ℝ (Fin 4) => placeMap V (dartEquiv h p.1).1 y) ''
        flatBand x (dartEquiv h p.1).1 {r | |r| = 1 / 4} := by
  refine ((isCornerDarts_cut hx hcount harc).facet_eq _).trans_subset ?_
  rw [(PatternedComplex.cutEquiv P).symm_apply_apply (.beside p)]
  rintro _ ⟨y, ⟨hy, hz⟩, rfl⟩
  obtain ⟨q, hq, -⟩ := cutDartSide_beside hx hcount harc p
  rw [hq] at hz
  have hclosed := mem_flatBand_of_fullCuts (y := ⟨y, mem_stdSimplex_of_mem_cutBody hy⟩) hz
  rw [cutBody_fullCuts] at hy
  have hopen := notMem_flatBand_of_mem_cutBody (y := ⟨y, mem_stdSimplex_of_mem_cutBody hy⟩) hy
  have ht : cutTet (.beside p : P.CutDart) = (dartEquiv h p.1).1 :=
    cutTet_eq (.beside p : P.CutDart)
  obtain ⟨k, j, hj, hr⟩ := hclosed
  have heq : (⟨y, mem_stdSimplex_of_mem_cutBody hy⟩ : stdSimplex ℝ (Fin 4)) ∈
      flatBand x (cutTet (.beside p : P.CutDart)) {r | |r| = 1 / 4} :=
    ⟨k, j, hj, le_antisymm hr (not_lt.1 fun hlt => hopen ⟨k, j, hj, hlt⟩)⟩
  rw [ht] at heq
  exact ⟨_, heq, by rw [← ht]; rfl⟩

include hx hcount harc in
/-- **An old region is in the face of its old dart.** -/
theorem facet_cutPos_old {u : P.CutDart} (hu : ∀ p, u ≠ .beside p) :
    facet (h.simplicialComplex.cut P) (cutPos x P) (PatternedComplex.cutEquiv P u) ⊆
      (fun y => placeMap V (dartEquiv h (P.origin u)).1 y) ''
        {y | y ∈ stdSimplex ℝ (Fin 4) ∧ y (apex (dartEquiv h (P.origin u)).2) = 0} := by
  refine ((isCornerDarts_cut hx hcount harc).facet_eq _).trans_subset ?_
  rw [(PatternedComplex.cutEquiv P).symm_apply_apply u]
  rintro _ ⟨y, ⟨hy, hz⟩, rfl⟩
  rw [cutDartSide_of_ne_beside hu] at hz
  exact ⟨y, ⟨mem_stdSimplex_of_mem_cutBody hy, hz⟩, by rw [← cutTet_eq]; rfl⟩

end LowDimensionalTopology.Tower
