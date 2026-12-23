/-
Collars of standard handlebodies read on the whole line in space.
-/
import Canon.Bridge.Proofs.Manifold.IntervalOrientation
import Canon.Bridge.Proofs.GilmerMasbaum.LineOrientation
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPair
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction

/-!
# A collar of a standard handlebody as a band in space

A collar `c` of the standard handlebody of genus `g` with an oriented surface as reversed boundary
is read on `ℝ × S` through the decreasing heights `Canon.StandardPair.height`: the coordinate
grows inwards.  The core at depth `a` is the compact part of the handlebody at depth at least `a`.
The depth of a point of space, cut to `[a, b]`, is a continuous function which is `s` at the
points `(s, x)` of the band.

## Main definitions

* `GilmerMasbaum.lineCollar`: the collar as a map of `ℝ × S` into space.
* `GilmerMasbaum.collarCore`, `GilmerMasbaum.openCore`: the parts at depth `≥ a` and `> a`.
* `GilmerMasbaum.collarDepth`: the depth cut to `[a, b]`.

## Main results

* `GilmerMasbaum.preserves_lineCollar`: the band has the orientation of space.
* `GilmerMasbaum.continuous_collarDepth`: the depth is continuous.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion openUnitInterval IsBoundaryCollar standardHandlebodyOrientation)
open Canon.StandardPair (height height_le_iff height_lt_iff height_injective contMDiff_height)

variable {g : ℕ} {S : BordismB.ClosedOrientedManifold 2}

/-- The collar as a band in space, the depth first. -/
def lineCollar (c : S.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g])
    (q : ℝ × S.carrier) : EuclideanSpace ℝ (Fin 3) :=
  c (q.2, height q.1)

/-- The part of the handlebody at depth at least `a`. -/
def collarCore (c : S.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g])
    (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Subtype.val '' (c '' (univ ×ˢ Ioi (height a)))ᶜ

/-- The part of the handlebody at depth more than `a`. -/
def openCore (c : S.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g])
    (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Subtype.val '' (c '' (univ ×ˢ Ici (height a)))ᶜ

/-- Every height is the height of a depth. -/
theorem exists_height_eq (t : openUnitInterval) : ∃ s : ℝ, height s = t := by
  obtain ⟨s, hs⟩ : (t : ℝ) ∈ range Real.sigmoid := by rw [Real.range_sigmoid]; exact t.2
  exact ⟨-s, Subtype.ext (by simp [height, hs])⟩

variable {c : S.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g]}
  (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation S.toOther.reverse.orientation)
    (standardHandlebodyOrientation [g]) c)

include hc in
/-- The band is injective. -/
theorem injective_lineCollar : Injective (lineCollar c) := fun _ _ h => by
  have h' := Prod.mk.inj (hc.injective (Subtype.val_injective h))
  exact Prod.ext (height_injective h'.2) h'.1

include hc in
/-- The band is smooth. -/
theorem contMDiff_lineCollar :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (lineCollar c) :=
  contMDiff_subtype_val.comp (hc.contMDiff.comp
    (contMDiff_snd.prodMk (contMDiff_height.comp contMDiff_fst)))

include hc in
/-- The band, surface first, has the orientation of space. -/
theorem preservesOrientationAt_lineCollar_swap (q : S.carrier × ℝ) :
    Canon.PreservesOrientationAt (S.toOther.orientation.prod Canon.ManifoldOrientation.real)
      (Canon.standardOrientation 3) (lineCollar c ∘ Prod.swap) q := by
  have hh : Canon.PreservesOrientationAt
      (S.toOther.reverse.orientation.prod Canon.ManifoldOrientation.real)
      (-Canon.Skein.thickeningOrientation S.toOther.reverse.orientation) (Prod.map id height) q :=
      by
    rw [Canon.Skein.thickeningOrientation, Canon.ManifoldOrientation.neg_prod_right]
    exact (Canon.isOrientationPreserving_id S.toOther.reverse.orientation).prodMap
      Canon.StandardPair.isOrientationReversing_height
      mdifferentiable_id (contMDiff_height.mdifferentiable (by simp)) q
  have hv : Canon.PreservesOrientationAt
      (-Canon.Skein.thickeningOrientation S.toOther.reverse.orientation)
      (-Canon.standardOrientation 3) (Subtype.val ∘ c) (Prod.map id height q) :=
    Canon.PreservesOrientationAt.comp
      (Canon.preservesOrientationAt_neg_neg_iff.2
        (Canon.isOrientationPreserving_standardHandlebodyOrientation (genera := [g]) _))
      (Canon.preservesOrientationAt_neg_neg_iff.2 (hc.isOrientationPreserving _))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))
  have h := hv.comp hh
    ((contMDiff_subtype_val.comp hc.contMDiff).mdifferentiableAt (n := ∞) (by simp))
    (mdifferentiableAt_id.prodMap (contMDiff_height.mdifferentiableAt (by simp)))
  rw [show S.toOther.reverse.orientation.prod Canon.ManifoldOrientation.real =
      -(S.toOther.orientation.prod Canon.ManifoldOrientation.real) from
        Canon.ManifoldOrientation.ext (funext fun _ => Canon.prodOrientation_neg_left _ _)] at h
  exact Canon.preservesOrientationAt_neg_neg_iff.1 h

include hc in
/-- The band has the orientation of space. -/
theorem preserves_lineCollar :
    (Manifold.lineOrientation.prod S.orientation).Preserves (Manifold.Orientation.euclidean 3)
      (lineCollar c) := by
  have h : (S.orientation.prod Manifold.lineOrientation).Preserves
      (Manifold.Orientation.euclidean 3) (lineCollar c ∘ Prod.swap) := by
    refine (Manifold.Orientation.preserves_toOther_iff _ _ _).1 fun q => ?_
    rw [Manifold.Orientation.toOther_prod, toOther_lineOrientation,
      Manifold.Orientation.toOther_euclidean]
    exact preservesOrientationAt_lineCollar_swap hc q
  intro p
  exact Manifold.Orientation.PreservesAt.comp (g := lineCollar c ∘ Prod.swap) (f := Prod.swap)
    (h p.swap) (Manifold.lineOrientation.preserves_prod_swap_of_even S.orientation (by simp) p)
    (((contMDiff_lineCollar hc).comp
      (contMDiff_snd.prodMk contMDiff_fst)).mdifferentiableAt (by simp))
    ((contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp))

include hc in
/-- The band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_lineCollar :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (lineCollar c) := by
  have h : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (lineCollar c ∘ Prod.swap) :=
    Canon.isLocalDiffeomorph_of_bijective_mfderiv
      ((contMDiff_lineCollar hc).comp (contMDiff_snd.prodMk contMDiff_fst))
      fun q => (preservesOrientationAt_lineCollar_swap hc q).bijective
  exact fun q => ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ S.carrier ∞).isLocalDiffeomorph q).comp
    _ _ (h _)

include hc in
/-- The cores are compact. -/
theorem isCompact_collarCore (a : ℝ) : IsCompact (collarCore c a) :=
  (hc.isCompact_compl _).image continuous_subtype_val

/-- The open core lies in the core. -/
theorem openCore_subset_collarCore (a : ℝ) : openCore c a ⊆ collarCore c a :=
  image_mono (compl_subset_compl.2 (image_mono (prod_mono_right Ioi_subset_Ici_self)))

/-- The cores decrease. -/
theorem collarCore_anti {a b : ℝ} (h : a ≤ b) : collarCore c b ⊆ collarCore c a :=
  image_mono (compl_subset_compl.2 (image_mono (prod_mono_right
    (Ioi_subset_Ioi (height_le_iff.2 h)))))

include hc in
/-- A point of the band is in the core at depth `a` exactly when its depth is at least `a`. -/
theorem lineCollar_mem_collarCore_iff {a : ℝ} {q : ℝ × S.carrier} :
    lineCollar c q ∈ collarCore c a ↔ a ≤ q.1 := by
  rw [collarCore, lineCollar, Subtype.val_injective.mem_set_image, mem_compl_iff,
    hc.injective.mem_set_image]
  simp [height_le_iff]

include hc in
/-- A point of the band is in the open core at depth `a` exactly when its depth exceeds `a`. -/
theorem lineCollar_mem_openCore_iff {a : ℝ} {q : ℝ × S.carrier} :
    lineCollar c q ∈ openCore c a ↔ a < q.1 := by
  rw [openCore, lineCollar, Subtype.val_injective.mem_set_image, mem_compl_iff,
    hc.injective.mem_set_image]
  simp [height_lt_iff]

/-- A point of the core which is not in the open core at a greater depth is on the band. -/
theorem exists_lineCollar_eq {a b : ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (ha : v ∈ collarCore c a) (hb : v ∉ openCore c b) :
    ∃ q : ℝ × S.carrier, lineCollar c q = v := by
  obtain ⟨z, -, rfl⟩ := ha
  by_contra h
  refine hb ⟨z, fun hz => ?_, rfl⟩
  obtain ⟨⟨x, t⟩, -, rfl⟩ := hz
  obtain ⟨s, rfl⟩ := exists_height_eq t
  exact h ⟨(s, x), rfl⟩

include hc in
/-- The open cores are open. -/
theorem isOpen_openCore (a : ℝ) : IsOpen (openCore c a) :=
  (standardHandlebodyUnion [g]).isOpen.isOpenMap_subtype_val _
    (hc.isClosed_image_Ici _).isOpen_compl

include hc in
/-- A core is the deeper open core with a closed band. -/
theorem collarCore_eq_union {a b : ℝ} (h : a ≤ b) :
    collarCore c a = collarCore c b ∪ lineCollar c '' (Icc a b ×ˢ univ) := by
  refine Subset.antisymm (fun v hv => ?_) (union_subset (collarCore_anti h) ?_)
  · by_cases hb : v ∈ collarCore c b
    · exact Or.inl hb
    · obtain ⟨q, rfl⟩ := exists_lineCollar_eq hv fun h' => hb (openCore_subset_collarCore b h')
      rw [lineCollar_mem_collarCore_iff hc] at hv hb
      exact Or.inr ⟨q, ⟨⟨hv, (not_le.1 hb).le⟩, mem_univ _⟩, rfl⟩
  · rintro _ ⟨q, ⟨⟨hq, -⟩, -⟩, rfl⟩
    exact (lineCollar_mem_collarCore_iff hc).2 hq

variable (c) in
open Classical in
/-- The depth of a point of space, cut to `[a, b]`. -/
def collarDepth (a b : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if h : v ∈ lineCollar c '' (Icc a b ×ˢ univ) then h.choose.1
  else if v ∈ collarCore c b then b else a

include hc in
/-- The depth of a point of the band. -/
theorem collarDepth_lineCollar {a b : ℝ} {q : ℝ × S.carrier} (hq : q.1 ∈ Icc a b) :
    collarDepth c a b (lineCollar c q) = q.1 := by
  classical
  have h : lineCollar c q ∈ lineCollar c '' (Icc a b ×ˢ univ) := mem_image_of_mem _ ⟨hq, trivial⟩
  rw [collarDepth, dif_pos h, injective_lineCollar hc h.choose_spec.2]

include hc in
/-- The depth is `b` in the deeper core. -/
theorem collarDepth_of_mem {a b : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ collarCore c b) :
    collarDepth c a b v = b := by
  classical
  by_cases h : v ∈ lineCollar c '' (Icc a b ×ˢ univ)
  · obtain ⟨q, ⟨hq, -⟩, rfl⟩ := h
    rw [collarDepth_lineCollar hc hq]
    exact le_antisymm hq.2 ((lineCollar_mem_collarCore_iff hc).1 hv)
  · rw [collarDepth, dif_neg h, if_pos hv]

include hc in
/-- The depth is `a` off the open core. -/
theorem collarDepth_of_notMem {a b : ℝ} (hab : a ≤ b) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∉ openCore c a) : collarDepth c a b v = a := by
  classical
  by_cases h : v ∈ lineCollar c '' (Icc a b ×ˢ univ)
  · obtain ⟨q, ⟨hq, -⟩, rfl⟩ := h
    rw [collarDepth_lineCollar hc hq]
    rw [lineCollar_mem_openCore_iff hc, not_lt] at hv
    exact le_antisymm hv hq.1
  · rw [collarDepth, dif_neg h, if_neg fun hb => ?_]
    refine h ?_
    obtain ⟨q, rfl⟩ := exists_lineCollar_eq hb hv
    rw [lineCollar_mem_openCore_iff hc, not_lt] at hv
    rw [lineCollar_mem_collarCore_iff hc] at hb
    exact mem_image_of_mem _ ⟨⟨hab.trans hb, hv.trans hab⟩, trivial⟩

include hc in
/-- The depth is continuous. -/
theorem continuous_collarDepth {a b : ℝ} (hab : a ≤ b) : Continuous (collarDepth c a b) := by
  have hcov : univ ⊆ (collarCore c b ∪ (openCore c a)ᶜ) ∪ lineCollar c '' (Icc a b ×ˢ univ) :=
    fun v _ => by
      by_cases ha : v ∈ openCore c a
      · have := openCore_subset_collarCore a ha
        rw [collarCore_eq_union hc hab] at this
        exact this.imp Or.inl id
      · exact Or.inl (Or.inr ha)
  have hK : IsCompact (Icc a b ×ˢ (univ : Set S.carrier)) := isCompact_Icc.prod isCompact_univ
  have h1 : ContinuousOn (collarDepth c a b) (collarCore c b) :=
    continuousOn_const.congr fun v hv => collarDepth_of_mem hc hv
  have h2 : ContinuousOn (collarDepth c a b) (openCore c a)ᶜ :=
    continuousOn_const.congr fun v hv => collarDepth_of_notMem hc hab hv
  have h3 : ContinuousOn (collarDepth c a b) (lineCollar c '' (Icc a b ×ˢ univ)) := by
    have hclosed : ∀ C : Set ℝ, IsClosed C →
        IsClosed (lineCollar c '' ((Icc a b ×ˢ univ) ∩ Prod.fst ⁻¹' C)) := fun C hC =>
      ((hK.inter_right (hC.preimage continuous_fst)).image
        (contMDiff_lineCollar hc).continuous).isClosed
    rw [continuousOn_iff_isClosed]
    refine fun C hC => ⟨_, hclosed C hC, ?_⟩
    ext v
    constructor
    · rintro ⟨hv, q, hq, rfl⟩
      exact ⟨⟨q, ⟨hq, by simpa [collarDepth_lineCollar hc hq.1] using hv⟩, rfl⟩, q, hq, rfl⟩
    · rintro ⟨⟨q, ⟨hq, hqC⟩, rfl⟩, -⟩
      exact ⟨by simpa [collarDepth_lineCollar hc hq.1] using hqC, q, hq, rfl⟩
  have hb := (isCompact_collarCore hc b).isClosed
  have ha := (isOpen_openCore hc a).isClosed_compl
  have h := ((h1.union_of_isClosed h2 hb ha).union_of_isClosed h3 (hb.union ha)
    (hK.image (contMDiff_lineCollar hc).continuous).isClosed).mono hcov
  exact continuousOn_univ.1 h

/-- The open cores decrease. -/
theorem openCore_anti {a b : ℝ} (h : a ≤ b) : openCore c b ⊆ openCore c a :=
  image_mono (compl_subset_compl.2 (image_mono (prod_mono_right
    (Ici_subset_Ici.2 (height_le_iff.2 h)))))

include hc in
/-- A depth strictly inside the window is at most the depth exactly off the open core. -/
theorem collarDepth_le_iff {a b s : ℝ} (has : a ≤ s) (hsb : s < b)
    {v : EuclideanSpace ℝ (Fin 3)} : collarDepth c a b v ≤ s ↔ v ∉ openCore c s := by
  by_cases ha : v ∈ openCore c a
  · by_cases hb : v ∈ collarCore c b
    · rw [collarDepth_of_mem hc hb]
      refine iff_of_false (not_le.2 hsb) fun h => h ?_
      by_contra hs
      obtain ⟨q, rfl⟩ := exists_lineCollar_eq hb fun hb' => hs (openCore_anti hsb.le hb')
      rw [lineCollar_mem_openCore_iff hc, not_lt] at hs
      rw [lineCollar_mem_collarCore_iff hc] at hb
      exact absurd (hb.trans hs) (not_le.2 hsb)
    · obtain ⟨q, rfl⟩ := exists_lineCollar_eq (openCore_subset_collarCore a ha)
        fun h => hb (openCore_subset_collarCore b h)
      rw [lineCollar_mem_openCore_iff hc] at ha ⊢
      rw [lineCollar_mem_collarCore_iff hc, not_le] at hb
      rw [collarDepth_lineCollar hc ⟨ha.le, hb.le⟩, not_lt]
  · rw [collarDepth_of_notMem hc (has.trans hsb.le) ha]
    exact iff_of_true has fun h => ha (openCore_anti has h)

include hc in
/-- A depth strictly inside the window is at least the depth exactly in the core. -/
theorem le_collarDepth_iff {a b s : ℝ} (has : a < s) (hsb : s ≤ b)
    {v : EuclideanSpace ℝ (Fin 3)} : s ≤ collarDepth c a b v ↔ v ∈ collarCore c s := by
  by_cases hb : v ∈ collarCore c b
  · rw [collarDepth_of_mem hc hb]
    exact iff_of_true hsb (collarCore_anti hsb hb)
  · by_cases ha : v ∈ openCore c a
    · obtain ⟨q, rfl⟩ := exists_lineCollar_eq (openCore_subset_collarCore a ha)
        fun h => hb (openCore_subset_collarCore b h)
      rw [lineCollar_mem_openCore_iff hc] at ha
      rw [lineCollar_mem_collarCore_iff hc, not_le] at hb
      rw [collarDepth_lineCollar hc ⟨ha.le, hb.le⟩, lineCollar_mem_collarCore_iff hc]
    · rw [collarDepth_of_notMem hc (has.le.trans hsb) ha]
      refine iff_of_false (not_le.2 has) fun hs => ha ?_
      by_contra ha'
      obtain ⟨q, rfl⟩ := exists_lineCollar_eq hs ha'
      rw [lineCollar_mem_openCore_iff hc, not_lt] at ha'
      rw [lineCollar_mem_collarCore_iff hc] at hs
      exact absurd (hs.trans ha') (not_le.2 has)

end GilmerMasbaum

end
