/-
Absorbing the discrepancy of two topological collars by an isotopy.
-/
import Canon.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Topology.UnitInterval

/-!
# Homeomorphisms which are made to agree with collars

Let `c` and `d` be collars of a compact space `F` in compact Hausdorff spaces `X` and `Y`, that is,
open embeddings of `[0, ∞) × F`.  A homeomorphism `g : X ≃ₜ Y` which carries `c (0, y)` to
`d (0, y)` is isotopic, relative to these points, to one which carries `c (t, y)` to `d (t, y)` for
all small `t`: push `g` inwards by a width `r` along the two collars and put the identity of the
collars into the room so made.

## Main results

* `BordismPresentation.Model.exists_isotopy_eq_collar`: the isotopy.
-/

open Set Function Topology Manifold
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Model

/-- The half-line as a manifold with boundary. -/
private abbrev H1 : Type := EuclideanHalfSpace 1

section CollarMap

variable {X F : Type*}

/-- The self-map of `X` which moves the point `c (t, y)` to `c (φ t, y)` and fixes the points
outside the collar `c`. -/
def collarMap (c : H1 × F → X) (φ : ℝ → ℝ) (x : X) : X := by
  classical
  exact if h : x ∈ range c then c (halfLineMk (φ (halfLineCoord h.choose.1)), h.choose.2) else x

/-- The map along a collar on the points of the collar. -/
theorem collarMap_apply {c : H1 × F → X} (hc : Injective c) (φ : ℝ → ℝ) (p : H1 × F) :
    collarMap c φ (c p) = c (halfLineMk (φ (halfLineCoord p.1)), p.2) := by
  have h : c p ∈ range c := mem_range_self p
  rw [collarMap, dif_pos h, show h.choose = p from hc h.choose_spec]

/-- The map along a collar fixes the points outside it. -/
theorem collarMap_of_notMem {c : H1 × F → X} (φ : ℝ → ℝ) {x : X} (hx : x ∉ range c) :
    collarMap c φ x = x := by
  rw [collarMap, dif_neg hx]

/-- A family of maps along a collar, each fixing the points of depth at least one, is continuous. -/
theorem continuous_collarMap [TopologicalSpace X] [TopologicalSpace F] [T2Space X] [CompactSpace F]
    {c : H1 × F → X}
    (hc : IsOpenEmbedding c) {Z : Type*} [TopologicalSpace Z] {φ : Z → ℝ → ℝ}
    (hφ : Continuous fun q : Z × ℝ => φ q.1 q.2) (hone : ∀ z t, 1 ≤ t → φ z t = t) :
    Continuous fun q : Z × X => collarMap c (φ q.1) q.2 := by
  have hK : IsCompact (c '' ((halfLineMk '' Icc 0 1) ×ˢ (univ : Set F))) :=
    ((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image hc.continuous
  have hO : IsOpen (c '' {p | halfLineCoord p.1 < 1}) :=
    hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
  have hcover : (univ : Set (Z × X)) = univ ×ˢ (c '' ((halfLineMk '' Icc 0 1) ×ˢ (univ : Set F))) ∪
      univ ×ˢ (c '' {p | halfLineCoord p.1 < 1})ᶜ := by
    refine (eq_univ_of_forall fun q => ?_).symm
    by_cases h : q.2 ∈ c '' {p | halfLineCoord p.1 < 1}
    · obtain ⟨p, hp, hpq⟩ := h
      exact Or.inl ⟨trivial, p, ⟨⟨halfLineCoord p.1, ⟨halfLineCoord_nonneg _, hp.le⟩,
        halfLineMk_coord _⟩, trivial⟩, hpq⟩
    · exact Or.inr ⟨trivial, h⟩
  rw [← continuousOn_univ, hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hK.isClosed)
    (isClosed_univ.prod hO.isClosed_compl)
  · have hsub : (univ : Set Z) ×ˢ (c '' ((halfLineMk '' Icc 0 1) ×ˢ (univ : Set F))) ⊆
        univ ×ˢ range c := prod_mono_right (image_subset_range _ _)
    refine ContinuousOn.mono ?_ hsub
    rw [continuousOn_iff_continuous_domRestrict]
    have hinv : Continuous fun q : ((univ : Set Z) ×ˢ range c : Set (Z × X)) =>
        hc.isEmbedding.toHomeomorph.symm ⟨q.1.2, q.2.2⟩ :=
      hc.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have h : Continuous fun q : ((univ : Set Z) ×ˢ range c : Set (Z × X)) =>
        c (halfLineMk (φ q.1.1
          (halfLineCoord (hc.isEmbedding.toHomeomorph.symm ⟨q.1.2, q.2.2⟩).1)),
          (hc.isEmbedding.toHomeomorph.symm ⟨q.1.2, q.2.2⟩).2) :=
      hc.continuous.comp (((continuous_halfLineMk.comp (hφ.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_halfLineCoord.comp (continuous_fst.comp hinv))))).prodMk
        (continuous_snd.comp hinv)))
    refine h.congr fun q => ?_
    obtain ⟨p, hp⟩ := q.2.2
    have e : hc.isEmbedding.toHomeomorph.symm ⟨q.1.2, q.2.2⟩ = p :=
      hc.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext hp.symm)
    show c _ = collarMap c (φ q.1.1) q.1.2
    rw [e, ← hp, collarMap_apply hc.injective]
  · refine continuousOn_snd.congr fun q hq => ?_
    by_cases h : q.2 ∈ range c
    · obtain ⟨p, hp⟩ := h
      have hp1 : 1 ≤ halfLineCoord p.1 := not_lt.1 fun h1 => hq.2 ⟨p, h1, hp⟩
      rw [← hp, collarMap_apply hc.injective, hone _ _ hp1, halfLineMk_coord]
    · exact collarMap_of_notMem _ h

end CollarMap

/-- The inward push of the half line by the width `r`: affine on `[0, 1]`, onto `[r, 1]`. -/
def pushCoord (r t : ℝ) : ℝ := t + r * max (1 - t) 0

/-- The inverse of the inward push, clamped at `0`. -/
def pullCoord (r t : ℝ) : ℝ := if t ≤ 1 then max ((t - r) / (1 - r)) 0 else t

/-- The outward pull is continuous in a continuous width below `1` and in the coordinate. -/
theorem continuous_pullCoord {Z : Type*} [TopologicalSpace Z] {r : Z → ℝ} (hr : Continuous r)
    (hr1 : ∀ z, r z < 1) : Continuous fun q : Z × ℝ => pullCoord (r q.1) q.2 := by
  refine Continuous.if_le ?_ continuous_snd continuous_snd continuous_const fun q hq => ?_
  · exact Continuous.max (((continuous_snd.sub (hr.comp continuous_fst)).div₀
      (continuous_const.sub (hr.comp continuous_fst)) fun q => (sub_pos.2 (hr1 q.1)).ne'))
      continuous_const
  · rw [hq, div_self (sub_pos.2 (hr1 q.1)).ne', max_eq_left zero_le_one]

/-- The pull undoes the push on the half line. -/
theorem pullCoord_pushCoord {r t : ℝ} (hr1 : r < 1) (ht : 0 ≤ t) :
    pullCoord r (pushCoord r t) = t := by
  rcases le_total t 1 with h | h
  · rw [pushCoord, max_eq_left (by linarith), pullCoord, if_pos (by nlinarith)]
    rw [max_eq_left (div_nonneg (by nlinarith) (by linarith)), div_eq_iff (by linarith)]
    ring
  · rw [pushCoord, max_eq_right (by linarith), mul_zero, add_zero, pullCoord]
    split_ifs with h'
    · obtain rfl : t = 1 := le_antisymm h' h
      rw [div_self (by linarith), max_eq_left zero_le_one]
    · rfl

/-- The push undoes the pull from the width `r` on. -/
theorem pushCoord_pullCoord {r t : ℝ} (hr1 : r < 1) (ht : r ≤ t) :
    pushCoord r (pullCoord r t) = t := by
  unfold pullCoord
  split_ifs with h
  · rw [max_eq_left (div_nonneg (by linarith) (by linarith)), pushCoord]
    rw [max_eq_left (sub_nonneg.2 ((div_le_one (by linarith)).2 (by linarith)))]
    have : (1 - r) ≠ 0 := by linarith
    field_simp
    ring
  · rw [pushCoord, max_eq_right (by linarith), mul_zero, add_zero]

/-- The push lands at coordinates at least the width. -/
theorem le_pushCoord {r t : ℝ} (hr1 : r < 1) (ht : 0 ≤ t) : r ≤ pushCoord r t := by
  rcases le_total t 1 with h | h
  · rw [pushCoord, max_eq_left (by linarith)]; nlinarith
  · rw [pushCoord, max_eq_right (by linarith)]; linarith

/-- The pull of a non-negative coordinate is non-negative. -/
theorem pullCoord_nonneg {r t : ℝ} (ht : 0 ≤ t) : 0 ≤ pullCoord r t := by
  unfold pullCoord
  split_ifs
  exacts [le_max_right _ _, ht]

/-- The pull sends the band up to the width to `0`. -/
theorem pullCoord_of_le {r t : ℝ} (hr1 : r < 1) (h : t ≤ r) : pullCoord r t = 0 := by
  rw [pullCoord, if_pos (h.trans hr1.le),
    max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]

variable {X Y F : Type*}

/-- The map pushed inwards by the width `r` along the collars `c` and `d`, with the identity of the
collars in the room so made. -/
def absorbMap (c : H1 × F → X) (d : H1 × F → Y) (g : X → Y) (r : ℝ) (x : X) : Y := by
  classical
  exact if h : ∃ p : H1 × F, halfLineCoord p.1 < r ∧ c p = x then d h.choose
    else collarMap d (pushCoord r) (g (collarMap c (pullCoord r) x))

/-- Below the width, absorbing a collar gives the new collar. -/
theorem absorbMap_apply_of_lt {c : H1 × F → X} (hc : Injective c) (d : H1 × F → Y) (g : X → Y)
    {r : ℝ} (p : H1 × F) (hp : halfLineCoord p.1 < r) : absorbMap c d g r (c p) = d p := by
  have h : ∃ q : H1 × F, halfLineCoord q.1 < r ∧ c q = c p := ⟨p, hp, rfl⟩
  rw [absorbMap, dif_pos h, show h.choose = p from hc h.choose_spec.2]

/-- Off the band below the width, absorbing conjugates by pull and push. -/
theorem absorbMap_apply_of_notMem {c : H1 × F → X} (d : H1 × F → Y) (g : X → Y) {r : ℝ} {x : X}
    (hx : x ∉ c '' {p | halfLineCoord p.1 < r}) :
    absorbMap c d g r x = collarMap d (pushCoord r) (g (collarMap c (pullCoord r) x)) := by
  rw [absorbMap, dif_neg fun h => hx ⟨_, h.choose_spec.1, h.choose_spec.2⟩]

/-- At a point of the collar `c` of depth at most `r` the absorbed map is the collar `d`. -/
theorem absorbMap_apply_of_le {c : H1 × F → X} {d : H1 × F → Y} (hc : Injective c)
    (hd : Injective d) {g : X → Y} (h0 : ∀ y, g (c (halfLineMk 0, y)) = d (halfLineMk 0, y))
    {r : ℝ} (hr1 : r < 1) (p : H1 × F) (hp : halfLineCoord p.1 ≤ r) :
    absorbMap c d g r (c p) = d p := by
  rcases hp.lt_or_eq with h | h
  · exact absorbMap_apply_of_lt hc d g p h
  · rw [absorbMap_apply_of_notMem d g fun ⟨q, hq, hqp⟩ => by
      rw [hc hqp] at hq; exact hq.ne h]
    rw [collarMap_apply hc, pullCoord_of_le hr1 h.le, h0, collarMap_apply hd,
      halfLineCoord_mk_of_nonneg le_rfl, pushCoord, max_eq_left (by linarith), sub_zero, mul_one,
      zero_add, ← h, halfLineMk_coord]

/-- The absorbed map of the inverse is a left inverse of the absorbed map. -/
theorem absorbMap_leftInverse {c : H1 × F → X} {d : H1 × F → Y} (hc : Injective c)
    (hd : Injective d) (g : X ≃ Y) (h0 : ∀ y, g (c (halfLineMk 0, y)) = d (halfLineMk 0, y))
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x : X) :
    absorbMap d c g.symm r (absorbMap c d g r x) = x := by
  have h0' : ∀ y, g.symm (d (halfLineMk 0, y)) = c (halfLineMk 0, y) := fun y =>
    g.symm_apply_eq.2 (h0 y).symm
  by_cases hx : x ∈ c '' {p | halfLineCoord p.1 ≤ r}
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [absorbMap_apply_of_le hc hd h0 hr1 p hp, absorbMap_apply_of_le hd hc h0' hr1 p hp]
  have hx' : x ∉ c '' {p | halfLineCoord p.1 < r} := fun ⟨p, hp, h⟩ =>
    hx ⟨p, le_of_lt (show halfLineCoord p.1 < r from hp), h⟩
  rw [absorbMap_apply_of_notMem d g hx']
  set z := g (collarMap c (pullCoord r) x) with hz
  have hz' : collarMap d (pushCoord r) z ∉ d '' {p | halfLineCoord p.1 < r} := by
    rintro ⟨q, hq, hqz⟩
    by_cases hzr : z ∈ range d
    · obtain ⟨p, hp⟩ := hzr
      rw [← hp, collarMap_apply hd] at hqz
      rw [hd hqz] at hq
      have := le_pushCoord hr1 (halfLineCoord_nonneg p.1)
      simp only [mem_ofPred_eq, halfLineCoord_mk_of_nonneg (hr.trans this)] at hq
      exact absurd hq (not_lt.2 this)
    · rw [collarMap_of_notMem _ hzr] at hqz
      exact hzr ⟨q, hqz⟩
  rw [absorbMap_apply_of_notMem c g.symm hz']
  have hpull : collarMap d (pullCoord r) (collarMap d (pushCoord r) z) = z := by
    by_cases hzr : z ∈ range d
    · obtain ⟨p, hp⟩ := hzr
      rw [← hp, collarMap_apply hd, collarMap_apply hd, halfLineCoord_mk_of_nonneg
        (hr.trans (le_pushCoord hr1 (halfLineCoord_nonneg p.1))),
        pullCoord_pushCoord hr1 (halfLineCoord_nonneg p.1), halfLineMk_coord]
    · rw [collarMap_of_notMem _ hzr, collarMap_of_notMem _ hzr]
  rw [hpull, hz, g.symm_apply_apply]
  by_cases hxr : x ∈ range c
  · obtain ⟨p, hp⟩ := hxr
    have hpr : r ≤ halfLineCoord p.1 := not_lt.1 fun h => hx' ⟨p, h, hp⟩
    rw [← hp, collarMap_apply hc, collarMap_apply hc,
      halfLineCoord_mk_of_nonneg (pullCoord_nonneg (halfLineCoord_nonneg p.1)),
      pushCoord_pullCoord hr1 hpr, halfLineMk_coord]
  · rw [collarMap_of_notMem _ hxr, collarMap_of_notMem _ hxr]

/-- The absorbed maps form a continuous family. -/
theorem continuous_absorbMap [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    [CompactSpace F] [T2Space X] [T2Space Y] {c : H1 × F → X}
    {d : H1 × F → Y} (hc : IsOpenEmbedding c) (hd : IsOpenEmbedding d) {g : X → Y}
    (hg : Continuous g) (h0 : ∀ y, g (c (halfLineMk 0, y)) = d (halfLineMk 0, y)) {r : I → ℝ}
    (hr : Continuous r) (hr1 : ∀ s, r s < 1) :
    Continuous fun q : I × X => absorbMap c d g (r q.1) q.2 := by
  have hopen : IsOpen ((fun q : I × H1 × F => (q.1, c q.2)) '' {q | halfLineCoord q.2.1 < r q.1}) :=
    (IsOpenMap.id.prodMap hc.isOpenMap) _
      (isOpen_lt (continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd))
        (hr.comp continuous_fst))
  have hA : IsCompact ((fun q : I × H1 × F => (q.1, c q.2)) ''
      {q | halfLineCoord q.2.1 ≤ r q.1}) := by
    refine IsCompact.image ?_ (continuous_fst.prodMk (hc.continuous.comp continuous_snd))
    refine ((isCompact_univ (X := I)).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image continuous_halfLineMk |>.prod
        (isCompact_univ (X := F)))).of_isClosed_subset
      (isClosed_le (continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd))
        (hr.comp continuous_fst)) fun q hq => ?_
    exact ⟨trivial, ⟨halfLineCoord q.2.1, ⟨halfLineCoord_nonneg _,
      (show halfLineCoord q.2.1 ≤ r q.1 from hq).trans (hr1 q.1).le⟩, halfLineMk_coord _⟩, trivial⟩
  have hcover : (univ : Set (I × X)) = (fun q : I × H1 × F => (q.1, c q.2)) ''
      {q | halfLineCoord q.2.1 ≤ r q.1} ∪
      ((fun q : I × H1 × F => (q.1, c q.2)) '' {q | halfLineCoord q.2.1 < r q.1})ᶜ := by
    refine (eq_univ_of_forall fun q => ?_).symm
    by_cases h : q ∈ (fun q : I × H1 × F => (q.1, c q.2)) '' {q | halfLineCoord q.2.1 < r q.1}
    · obtain ⟨p, hp, hpq⟩ := h
      exact Or.inl ⟨p, le_of_lt (show halfLineCoord p.2.1 < r p.1 from hp), hpq⟩
    · exact Or.inr h
  rw [← continuousOn_univ, hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA.isClosed hopen.isClosed_compl
  · have hsub : (fun q : I × H1 × F => (q.1, c q.2)) '' {q | halfLineCoord q.2.1 ≤ r q.1} ⊆
        univ ×ˢ range c := by
      rintro _ ⟨q, -, rfl⟩; exact ⟨trivial, mem_range_self _⟩
    have h : Continuous fun q : ((univ : Set I) ×ˢ range c : Set (I × X)) =>
        d (hc.isEmbedding.toHomeomorph.symm ⟨q.1.2, q.2.2⟩) :=
      hd.continuous.comp (hc.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    rw [continuousOn_iff_continuous_domRestrict]
    refine (h.comp (continuous_inclusion hsub)).congr fun q => ?_
    obtain ⟨⟨s, p⟩, hp, hpq⟩ := q.2
    show d (hc.isEmbedding.toHomeomorph.symm ⟨q.1.2, _⟩) = absorbMap c d g (r q.1.1) q.1.2
    rw [hc.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext (congrArg Prod.snd hpq).symm :
      (⟨q.1.2, (hsub q.2).2⟩ : range c) = hc.isEmbedding.toHomeomorph p), ← hpq,
      absorbMap_apply_of_le hc.injective hd.injective h0 (hr1 s) p hp]
  · have hpush : Continuous fun q : I × Y => collarMap d (pushCoord (r q.1)) q.2 :=
      continuous_collarMap (φ := fun s => pushCoord (r s)) hd
        (continuous_snd.add ((hr.comp continuous_fst).mul
          ((continuous_const.sub continuous_snd).max continuous_const)))
        fun s t ht => by simp [pushCoord, max_eq_right (show 1 - t ≤ 0 by linarith)]
    have hpull : Continuous fun q : I × X => collarMap c (pullCoord (r q.1)) q.2 :=
      continuous_collarMap (φ := fun s => pullCoord (r s)) hc (continuous_pullCoord hr hr1)
        fun s t ht => by
        rcases ht.lt_or_eq with h | h
        · rw [pullCoord, if_neg (by linarith)]
        · rw [pullCoord, if_pos h.ge, ← h, div_self (by linarith [hr1 s]),
            max_eq_left zero_le_one]
    refine (hpush.comp (continuous_fst.prodMk (hg.comp hpull))).continuousOn.congr fun q hq => ?_
    exact absorbMap_apply_of_notMem d g fun ⟨p, hp, h⟩ =>
      hq ⟨(q.1, p), hp, Prod.ext rfl h⟩

/-- Pushing by the width zero moves nothing. -/
theorem collarMap_pushCoord_zero {c : H1 × F → X} (hc : Injective c) (x : X) :
    collarMap c (pushCoord 0) x = x := by
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    rw [collarMap_apply hc, pushCoord, zero_mul, add_zero, halfLineMk_coord]
  · exact collarMap_of_notMem _ hx

/-- Pulling by the width zero moves nothing. -/
theorem collarMap_pullCoord_zero {c : H1 × F → X} (hc : Injective c) (x : X) :
    collarMap c (pullCoord 0) x = x := by
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    rw [collarMap_apply hc, pullCoord]
    simp [halfLineCoord_nonneg, halfLineMk_coord]
  · exact collarMap_of_notMem _ hx

/-- **Absorbing a collar.**  A homeomorphism which carries the end of the collar `c` to that of
the collar `d` is isotopic, with the end kept, to one which carries `c` to `d` near the end. -/
theorem exists_isotopy_eq_collar [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    [CompactSpace F] [T2Space X] [T2Space Y] {c : H1 × F → X}
    {d : H1 × F → Y} (hc : IsOpenEmbedding c) (hd : IsOpenEmbedding d) (g : X ≃ₜ Y)
    (h0 : ∀ y, g (c (halfLineMk 0, y)) = d (halfLineMk 0, y)) :
    ∃ G : I → X → Y, Continuous (fun q : I × X => G q.1 q.2) ∧ (∀ s, Bijective (G s)) ∧
      (∀ x, G 0 x = g x) ∧ (∀ s y, G s (c (halfLineMk 0, y)) = d (halfLineMk 0, y)) ∧
      ∀ p : H1 × F, halfLineCoord p.1 ≤ 1 / 2 → G 1 (c p) = d p := by
  have hr0 : ∀ s : I, (0 : ℝ) ≤ (s : ℝ) / 2 := fun s => by linarith [s.2.1]
  have hr1 : ∀ s : I, (s : ℝ) / 2 < 1 := fun s => by linarith [s.2.2]
  have h0' : ∀ y, g.symm (d (halfLineMk 0, y)) = c (halfLineMk 0, y) := fun y =>
    g.symm_apply_eq.2 (h0 y).symm
  refine ⟨fun s => absorbMap c d g ((s : ℝ) / 2),
    continuous_absorbMap hc hd g.continuous h0 (continuous_subtype_val.div_const 2) hr1,
    fun s => bijective_iff_has_inverse.2 ⟨absorbMap d c g.symm ((s : ℝ) / 2),
      absorbMap_leftInverse hc.injective hd.injective g.toEquiv h0 (hr0 s) (hr1 s),
      absorbMap_leftInverse hd.injective hc.injective g.toEquiv.symm h0' (hr0 s) (hr1 s)⟩,
    fun x => ?_, fun s y => absorbMap_apply_of_le hc.injective hd.injective h0 (hr1 s) _
      (by simp [hr0 s]),
    fun p hp => absorbMap_apply_of_le hc.injective hd.injective h0 (hr1 1) p
      (by simpa using hp)⟩
  show absorbMap c d g (((0 : I) : ℝ) / 2) x = g x
  rw [absorbMap_apply_of_notMem d g fun ⟨p, hp, _⟩ => by
    simp only [mem_ofPred_eq, Icc.coe_zero, zero_div] at hp
    exact absurd hp (not_lt.2 (halfLineCoord_nonneg _))]
  rw [Icc.coe_zero, zero_div, collarMap_pullCoord_zero hc.injective,
    collarMap_pushCoord_zero hd.injective]

end BordismPresentation.Model
