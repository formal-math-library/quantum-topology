/-
The collar of the target of a fold.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Bordism.GluingDesc
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.BordismPresentation.Model.FoldExists.TopSide
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.OpensAgree
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# The collar of the target of a fold

In a carrier of a fold of `S` the two half collars fit together along the middle of the upper
edge of the square over `N` to a collar of `BordismB.glue S S.reverse`.

## Main definitions

* `BordismPresentation.Fold.targetCollar`: the collar of the target.

## Main results

* `isLocalDiffeomorph_targetCollar`, `injective_targetCollar`, `reverses_targetCollar`.
* `targetCollar_glueInCollar`, `targetCollar_glueOutCollar`: the corners with the two sides.
* `disjoint_range_source_targetCollar`: it avoids the collar of the source.
* `in_mem_image_targetCollar_zero`, `out_mem_image_targetCollar_zero`,
  `core_mem_image_targetCollar_zero`: the target face covers the upper edges of the squares and
  the ends of the middle piece.
* `isCarrier_fold`: the glued space `FoldSpace S` is such a carrier.
-/

open Set Filter Topology Function BordismB
open Manifold (halfLineMk halfLineCoord)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Fold

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N} {W : Type}
  (kIn : foldInEnd M → W) (kCore : foldCore S → W) (kOut : foldOutEnd N → W)

/-- The collar of the target: on the two halves of `glue S S.reverse` the half collars. -/
def targetCollar (p : EuclideanHalfSpace 1 × (BordismB.glue S S.reverse).carrier) : W :=
  (isGluing_glueL_glueR S S.reverse).desc
    (fun x => topMap kIn kCore kOut isTopSide_left (p.1, x))
    (fun x => topMap kIn kCore kOut isTopSide_right (p.1, (x : S.carrier))) p.2

variable {kIn kCore kOut}

/-- A point of the bicollar of the middle of the upper edge is in the piece over `N`. -/
theorem endTop_seamPoint_mem (t : EuclideanHalfSpace 1) {p : ℝ × N.carrier}
    (hp : |Real.arctan p.1| < Real.pi / 4) :
    endTop N (t, seamPoint p) ∈ foldOutEnd N := by
  show bendRadius (squarePos (endTop N (t, seamPoint p))) < 1 / 4
  rw [bendRadius_endTop_seamPoint, div_lt_iff₀ Real.pi_pos]
  linarith

variable [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W]
  (hk : IsCarrier S kIn kCore kOut)
include hk

/-- The two half collars agree on the seam. -/
theorem topMap_seam (t : EuclideanHalfSpace 1) (y : N.carrier) :
    topMap kIn kCore kOut isTopSide_left (t, S.outCollar (halfLineMk 0, y)) =
      topMap kIn kCore kOut isTopSide_right
        (t, ((S.reverse.inCollar (halfLineMk 0, y)) : S.carrier)) := by
  have h0 : halfLineCoord (halfLineMk 0) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hlt : Real.arctan (halfLineCoord ((halfLineMk 0, y) : EuclideanHalfSpace 1 × N.carrier).1) <
      Real.pi / 4 := by
    show Real.arctan (halfLineCoord (halfLineMk 0)) < _
    rw [h0, Real.arctan_zero]
    linarith [Real.pi_pos]
  show _ = topMap kIn kCore kOut isTopSide_right (t, S.outCollar (halfLineMk 0, y))
  rw [topMap_outCollar hk isTopSide_left t hlt, topMap_outCollar hk isTopSide_right t hlt]
  refine congrArg kOut (Subtype.ext ?_)
  simp [h0]

omit hk [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W] in
/-- The target collar on the first half. -/
theorem targetCollar_glueL (t : EuclideanHalfSpace 1) (x : S.carrier) :
    targetCollar kIn kCore kOut (t, glueL S S.reverse x) =
      topMap kIn kCore kOut isTopSide_left (t, x) := by
  unfold targetCollar
  exact (isGluing_glueL_glueR S S.reverse).desc_left _ _ x

/-- The target collar on the second half. -/
theorem targetCollar_glueR (t : EuclideanHalfSpace 1) (x : S.reverse.carrier) :
    targetCollar kIn kCore kOut (t, glueR S S.reverse x) =
      topMap kIn kCore kOut isTopSide_right (t, (x : S.carrier)) := by
  unfold targetCollar
  exact (isGluing_glueL_glueR S S.reverse).desc_right (topMap_seam hk t) x

/-- The target collar along the bicollar is the slab over the middle of the upper edge. -/
theorem targetCollar_bicollar (t : EuclideanHalfSpace 1) {p : ℝ × N.carrier}
    (hp : |Real.arctan p.1| < Real.pi / 4) :
    targetCollar kIn kCore kOut
        (t, bicollar S S.reverse (glueL S S.reverse) (glueR S S.reverse) p) =
      kOut ⟨endTop N (t, seamPoint p), endTop_seamPoint_mem t hp⟩ := by
  unfold bicollar
  split_ifs with h
  · have h0 : halfLineCoord (halfLineMk (-p.1)) = -p.1 :=
      Manifold.halfLineCoord_mk_of_nonneg (by linarith)
    rw [targetCollar_glueL, topMap_outCollar hk isTopSide_left t
      (q := (halfLineMk (-p.1), p.2))
      (show Real.arctan (halfLineCoord (halfLineMk (-p.1))) < _ by
        rw [h0, Real.arctan_neg]; linarith [(abs_lt.1 hp).1])]
    exact congrArg kOut (Subtype.ext (by simp [h0]))
  · have h0 : halfLineCoord (halfLineMk p.1) = p.1 :=
      Manifold.halfLineCoord_mk_of_nonneg (by linarith)
    rw [targetCollar_glueR hk]
    show topMap kIn kCore kOut isTopSide_right (t, S.outCollar (halfLineMk p.1, p.2)) = _
    rw [topMap_outCollar hk isTopSide_right t (q := (halfLineMk p.1, p.2))
      (show Real.arctan (halfLineCoord (halfLineMk p.1)) < _ by
        rw [h0]; linarith [(abs_lt.1 hp).2])]
    exact congrArg kOut (Subtype.ext (by simp [h0]))

omit hk [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W] in
/-- A point of the target is on one half away from the outgoing cap, or in the middle of the
bicollar. -/
theorem glue_cases_caps (x : (BordismB.glue S S.reverse).carrier) :
    (∃ w, w ∉ outCap S ∧ x = glueL S S.reverse w) ∨
      (∃ w : S.reverse.carrier, (w : S.carrier) ∉ outCap S ∧ x = glueR S S.reverse w) ∨
        ∃ p, |Real.arctan p.1| ≤ Real.pi / 16 ∧
          x = bicollar S S.reverse (glueL S S.reverse) (glueR S S.reverse) p := by
  rcases glue_cases S S.reverse x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases h : w ∈ outCap S
    · obtain ⟨q, hq, rfl⟩ := h
      have h0 := Manifold.halfLineCoord_nonneg q.1
      refine Or.inr (Or.inr ⟨(-halfLineCoord q.1, q.2), ?_, ?_⟩)
      · rw [Real.arctan_neg, abs_neg, abs_of_nonneg (Real.arctan_nonneg.2 h0)]
        exact hq
      · rw [bicollar, if_pos (by linarith)]
        simp [Manifold.halfLineMk_coord]
    · exact Or.inl ⟨w, h, rfl⟩
  · by_cases h : (w : S.carrier) ∈ outCap S
    · obtain ⟨q, hq, rfl⟩ := h
      have h0 := Manifold.halfLineCoord_nonneg q.1
      refine Or.inr (Or.inr ⟨(halfLineCoord q.1, q.2), ?_, ?_⟩)
      · rw [abs_of_nonneg (Real.arctan_nonneg.2 h0)]
        exact hq
      · rcases h0.eq_or_lt with h1 | h1
        · rw [bicollar, if_pos (by linarith), ← h1, neg_zero]
          have hq0 : q = (halfLineMk 0, q.2) :=
            Prod.ext (by rw [h1, Manifold.halfLineMk_coord]) rfl
          rw [hq0]
          exact ((isGluing_glueL_glueR S S.reverse).seam q.2).symm
        · rw [bicollar, if_neg (by linarith)]
          simp only [Manifold.halfLineMk_coord]
          rfl
    · exact Or.inr (Or.inl ⟨w, h, rfl⟩)

omit hk [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W] in
/-- The outgoing boundary lies in the outgoing cap. -/
theorem outCollar_zero_subset_outCap : S.outCollar '' {p | p.1.1 0 = 0} ⊆ outCap S := by
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨q, ?_, rfl⟩
  show Real.arctan (halfLineCoord q.1) ≤ _
  rw [show halfLineCoord q.1 = 0 from hq, Real.arctan_zero]
  linarith [Real.pi_pos]

/-- The target collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_targetCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (targetCollar kIn kCore kOut) := by
  rintro ⟨t, x⟩
  have hg := isGluing_glueL_glueR S S.reverse
  have hid := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t
  rcases glue_cases_caps x with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨p, hp, rfl⟩
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map id (glueL S S.reverse)) (w := (t, w))
      (IsLocalDiffeomorphAt.prodMap hid
        (hg.isLocalDiffeomorphAt_left w fun h => hw (outCollar_zero_subset_outCap h)))
      (isLocalDiffeomorphAt_topMap hk isTopSide_left hw)
      (Eventually.of_forall fun u => targetCollar_glueL u.1 u.2)
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map id (glueR S S.reverse)) (w := (t, w))
      (IsLocalDiffeomorphAt.prodMap hid
        (hg.isLocalDiffeomorphAt_right w fun h => hw (outCollar_zero_subset_outCap h)))
      (isLocalDiffeomorphAt_topMap hk isTopSide_right hw)
      (Eventually.of_forall fun u => targetCollar_glueR hk u.1 u.2)
  · have hp' : |Real.arctan p.1| < Real.pi / 4 := by linarith [Real.pi_pos]
    obtain ⟨K, hK, hKd⟩ := exists_extension_of_opens hk.isLocalDiffeomorph_out
      ⟨_, endTop_seamPoint_mem t hp'⟩
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map id (bicollar S S.reverse (glueL S S.reverse) (glueR S S.reverse)))
      (w := (t, p)) (j' := K ∘ (endTop N ∘ Prod.map id seamPoint))
      (IsLocalDiffeomorphAt.prodMap hid (isLocalDiffeomorphAt_bicollar_glue S S.reverse p)) ?_ ?_
    · exact IsLocalDiffeomorphAt.comp _ W
        (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.prodMap hid
          (isLocalDiffeomorph_seamPoint p)) (isLocalDiffeomorph_endTop N _))
        (hKd ⟨_, endTop_seamPoint_mem t hp'⟩)
    · have hopen : IsOpen {z : EuclideanHalfSpace 1 × (ℝ × N.carrier) |
          |Real.arctan z.2.1| < Real.pi / 4} :=
        isOpen_lt ((Real.continuous_arctan.comp (continuous_fst.comp continuous_snd)).abs)
          continuous_const
      filter_upwards [hopen.mem_nhds hp'] with z hz
      exact (targetCollar_bicollar hk z.1 hz).trans
        (hK ⟨_, endTop_seamPoint_mem z.1 hz⟩).symm

/-- The target collar is injective. -/
theorem injective_targetCollar : Injective (targetCollar kIn kCore kOut) := by
  have hg := isGluing_glueL_glueR S S.reverse
  have key : ∀ (t t' : EuclideanHalfSpace 1) (w w' : S.carrier),
      topMap kIn kCore kOut isTopSide_left (t, w) = topMap kIn kCore kOut isTopSide_right (t', w') →
      t = t' ∧ glueL S S.reverse w = glueR S S.reverse w' := by
    intro t t' w w' h
    rcases topMap_eq_topMap hk isTopSide_left isTopSide_right h with
      ⟨-, q, q', -, -, he⟩ | ⟨ht, q, q', hw, hw', he⟩ | he
    · exact absurd (mem_range_self q')
        (disjoint_left.1 (BordismB.cylinder M).disjoint_range ⟨q, he⟩)
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injective_seamPoint he)
      have h₁' : -halfLineCoord q.1 = halfLineCoord q'.1 := h₁
      have hq : q = (halfLineMk 0, q.2) := Prod.ext (by
        rw [show (0 : ℝ) = halfLineCoord q.1 by
          linarith [Manifold.halfLineCoord_nonneg q.1, Manifold.halfLineCoord_nonneg q'.1],
          Manifold.halfLineMk_coord]) rfl
      have hq' : q' = (halfLineMk 0, q.2) := Prod.ext (by
        rw [show (0 : ℝ) = halfLineCoord q'.1 by
          linarith [Manifold.halfLineCoord_nonneg q.1, Manifold.halfLineCoord_nonneg q'.1],
          Manifold.halfLineMk_coord]) h₂.symm
      refine ⟨ht, ?_⟩
      rw [show w = S.outCollar q from hw, show w' = S.outCollar q' from hw', hq, hq']
      exact hg.seam q.2
    · have h₁ := congrArg (fun z : Icc (0 : ℝ) 1 × S.carrier => (z.1 : ℝ)) he
      simp only [highSlab_fst t w w] at h₁
      linarith [lowSlab_fst_lt (t, w), lowSlab_fst_lt (t', w')]
  rintro ⟨t, x⟩ ⟨t', x'⟩ h
  rcases glue_cases S S.reverse x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
    rcases glue_cases S S.reverse x' with ⟨w', rfl⟩ | ⟨w', rfl⟩
  · rw [targetCollar_glueL, targetCollar_glueL] at h
    cases injective_topMap hk isTopSide_left h
    rfl
  · rw [targetCollar_glueL, targetCollar_glueR hk] at h
    obtain ⟨rfl, h'⟩ := key _ _ _ _ h
    rw [h']
  · rw [targetCollar_glueR hk, targetCollar_glueL] at h
    obtain ⟨rfl, h'⟩ := key _ _ _ _ h.symm
    rw [h']
  · rw [targetCollar_glueR hk, targetCollar_glueR hk] at h
    cases injective_topMap hk isTopSide_right h
    rfl

/-- The corner with the incoming side. -/
theorem targetCollar_glueInCollar {s t : EuclideanHalfSpace 1} (x : M.carrier)
    (hs : s.1 0 < 1 / 32) (ht : t.1 0 < 1 / 32) :
    targetCollar kIn kCore kOut (s, (BordismB.glue S S.reverse).inCollar (t, x)) =
      kIn ⟨endLeft M (t, (BordismB.cylinder M).outCollar (s, x)), endLeft_mem_foldInEnd _⟩ := by
  show targetCollar kIn kCore kOut (s, glueL S S.reverse (S.inCollar (t, x))) = _
  have hq : collarProfile (halfLineCoord t) < 7 / 16 :=
    ((collarProfile_le_self (Manifold.halfLineCoord_nonneg t)).trans_lt ht).trans (by norm_num)
  rw [targetCollar_glueL, topMap_inCollar hk isTopSide_left s (q := (t, x)) hq]
  exact congrArg kIn (Subtype.ext (endTop_inCollar M x hs ht))

/-- The corner with the outgoing side. -/
theorem targetCollar_glueOutCollar {s t : EuclideanHalfSpace 1} (x : M.carrier)
    (hs : s.1 0 < 1 / 32) (ht : t.1 0 < 1 / 32) :
    targetCollar kIn kCore kOut (s, (BordismB.glue S S.reverse).outCollar (t, x)) =
      kIn ⟨endRight M (t, (BordismB.cylinder M).outCollar (s, x)), endRight_mem_foldInEnd _⟩ := by
  show targetCollar kIn kCore kOut (s, glueR S S.reverse (S.reverse.outCollar (t, x))) = _
  have hq : collarProfile (halfLineCoord t) < 7 / 16 :=
    ((collarProfile_le_self (Manifold.halfLineCoord_nonneg t)).trans_lt ht).trans (by norm_num)
  rw [targetCollar_glueR hk]
  show topMap kIn kCore kOut isTopSide_right (s, S.inCollar (t, x)) = _
  rw [topMap_inCollar hk isTopSide_right s (q := (t, x)) hq]
  exact congrArg kIn (Subtype.ext (endTop_outCollar M x hs ht))

omit hk in
/-- A half collar avoids the collar of the source. -/
theorem topMap_ne_source (hk : IsCarrier S kIn kCore kOut)
    {slab : EuclideanHalfSpace 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier}
    {e : EuclideanHalfSpace 1 × M.carrier → (BordismB.cylinder M).carrier}
    {g : EuclideanHalfSpace 1 × N.carrier → (BordismB.cylinder N).carrier}
    (hs : IsTopSide S slab e g) (p : EuclideanHalfSpace 1 × S.carrier)
    (p' : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) :
    topMap kIn kCore kOut hs p ≠ kIn ⟨endSource M p', endSource_mem_foldInEnd p'⟩ := by
  intro h
  obtain ⟨t, x⟩ := p
  rcases em (x ∈ inCap S ∪ outCap S) with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | hx
  · rw [topMap_inCollar hk hs t (lt_of_le_of_lt hq (by norm_num))] at h
    exact disjoint_left.1 (disjoint_range_endSource_endTop M) ⟨p', rfl⟩
      ⟨(t, e q), congrArg Subtype.val (hk.injective_in h)⟩
  · rw [topMap_outCollar hk hs t (lt_of_le_of_lt hq (by linarith [Real.pi_pos]))] at h
    exact hk.in_ne_out _ _ h.symm
  · rw [topMap_of_notMem hs (p := (t, x)) hx, eq_comm, hk.in_eq_core_iff] at h
    have hlt : bendRadius (squarePos (endSource M p')) < 1 / 4 := h.1.2
    linarith [quarter_le_bendRadius_endSource p']

/-- The target collar avoids the collar of the source. -/
theorem disjoint_range_source_targetCollar :
    Disjoint (range fun p => kIn ⟨endSource M p, endSource_mem_foldInEnd p⟩)
      (range (targetCollar kIn kCore kOut)) := by
  rw [disjoint_left]
  rintro _ ⟨p', rfl⟩ ⟨⟨t, x⟩, h⟩
  rcases glue_cases S S.reverse x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [targetCollar_glueL] at h
    exact topMap_ne_source hk _ _ _ h
  · rw [targetCollar_glueR hk] at h
    exact topMap_ne_source hk _ _ _ h

omit hk in
/-- A point of the edge `v = 1` is the value of the collar of that edge at depth zero. -/
theorem endTop_zero {X : ClosedOrientedManifold m}
    {a : Icc (0 : ℝ) 1 × (BordismB.cylinder X).carrier}
    (ha : (a.1 : ℝ) = 1) : endTop X (halfLineMk 0, a.2) = a := by
  rw [endTop, Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
  exact Prod.ext (Subtype.ext
    (((cylinderOutCollar_fst_eq_one_iff _).2
      (by simp [halfLineMk, halfLineCoord])).trans ha.symm)) rfl

omit hk in
/-- The depth of the boundary point of the half line is `0`. -/
theorem halfLineMk_zero_val : (halfLineMk 0).1 0 = (0 : ℝ) :=
  Manifold.halfLineCoord_mk_of_nonneg le_rfl

/-- The upper edge of the square over `M` lies in the target face. -/
theorem in_mem_image_targetCollar_zero (a : foldInEnd M) (hv : (a.1.1 : ℝ) = 1) :
    kIn a ∈ targetCollar kIn kCore kOut '' {p | p.1.1 0 = 0} := by
  obtain ⟨a, ha⟩ := a
  change (a.1 : ℝ) = 1 at hv
  have hr : 1 / 16 < bendRadius (squarePos a) := ha
  have hR : bendRadius (squarePos a) = |((cylinderDiffeomorph M a.2).1 : ℝ) - 1 / 2| :=
    bendRadius_of_le (show 7 / 8 ≤ (a.1 : ℝ) by rw [hv]; norm_num)
  rcases lt_trichotomy ((cylinderDiffeomorph M a.2).1 : ℝ) (1 / 2) with hw | hw | hw
  · have hin : cylinderDiffeomorph M a.2 ∈ range (cylinderInCollar M.carrier) := by
      rw [range_cylinderInCollar]; exact hw
    obtain ⟨q, hq'⟩ := hin
    have he : (BordismB.cylinder M).inCollar q = a.2 := (cylinderDiffeomorph M).injective hq'
    have heq : endTop M (halfLineMk 0, (BordismB.cylinder M).inCollar q) = a := by
      rw [he, endTop_zero hv]
    have hq : collarProfile (halfLineCoord q.1) < 7 / 16 := by
      have h := bendRadius_endTop_inCollar (halfLineMk 0) q
      rw [heq] at h
      linarith
    refine ⟨(halfLineMk 0, glueL S S.reverse (S.inCollar q)), halfLineMk_zero_val, ?_⟩
    rw [targetCollar_glueL, topMap_inCollar hk isTopSide_left _ hq]
    exact congrArg kIn (Subtype.ext heq)
  · rw [hR, hw, sub_self, abs_zero] at hr
    norm_num at hr
  · have hin : cylinderDiffeomorph M a.2 ∈ range (cylinderOutCollar M.carrier) := by
      rw [range_cylinderOutCollar]; exact hw
    obtain ⟨q, hq'⟩ := hin
    have he : (BordismB.cylinder M).outCollar q = a.2 := (cylinderDiffeomorph M).injective hq'
    have heq : endTop M (halfLineMk 0, (BordismB.cylinder M).outCollar q) = a := by
      rw [he, endTop_zero hv]
    have hq : collarProfile (halfLineCoord q.1) < 7 / 16 := by
      have h := bendRadius_endTop_outCollar (halfLineMk 0) q
      rw [heq] at h
      linarith
    refine ⟨(halfLineMk 0, glueR S S.reverse (S.reverse.outCollar q)), halfLineMk_zero_val, ?_⟩
    exact ((targetCollar_glueR hk _ _).trans (topMap_inCollar hk isTopSide_right _ hq)).trans
      (congrArg kIn (Subtype.ext heq))

/-- The upper edge of the square over `N` lies in the target face. -/
theorem out_mem_image_targetCollar_zero (a : foldOutEnd N) (hv : (a.1.1 : ℝ) = 1) :
    kOut a ∈ targetCollar kIn kCore kOut '' {p | p.1.1 0 = 0} := by
  obtain ⟨a, ha⟩ := a
  change (a.1 : ℝ) = 1 at hv
  have hπ := Real.pi_pos
  have hw := quarter_lt_of_bendRadius_lt (show bendRadius (squarePos a) < 1 / 4 from ha)
  obtain ⟨w, hwdef⟩ : ∃ w, w = (squarePos a).2 := ⟨_, rfl⟩
  rw [← hwdef] at hw
  obtain ⟨r, harc⟩ : ∃ r, Real.arctan r = Real.pi * (w - 1 / 2) :=
    ⟨_, Real.arctan_tan (by nlinarith [hw.1]) (by nlinarith [hw.2])⟩
  have hp : |Real.arctan r| < Real.pi / 4 := by
    rw [harc, abs_lt]
    constructor <;> nlinarith [hw.1, hw.2]
  have he : seamPoint (r, (cylinderDiffeomorph N a.2).2) = a.2 := by
    apply (cylinderDiffeomorph N).injective
    obtain ⟨h₁, h₂⟩ := cylinderDiffeomorph_seamPoint (r, (cylinderDiffeomorph N a.2).2)
    refine Prod.ext (Subtype.ext (h₁.trans ?_)) h₂
    show 1 / 2 + Real.arctan r / Real.pi = ((cylinderDiffeomorph N a.2).1 : ℝ)
    rw [harc, mul_div_cancel_left₀ _ hπ.ne', show ((cylinderDiffeomorph N a.2).1 : ℝ) = w from
      hwdef.symm]
    ring
  refine ⟨(halfLineMk 0, bicollar S S.reverse (glueL S S.reverse) (glueR S S.reverse)
    (r, (cylinderDiffeomorph N a.2).2)), halfLineMk_zero_val, ?_⟩
  refine (targetCollar_bicollar hk (halfLineMk 0)
    (p := (r, (cylinderDiffeomorph N a.2).2)) hp).trans
    (congrArg kOut (Subtype.ext ?_))
  show endTop N (halfLineMk 0, seamPoint (r, (cylinderDiffeomorph N a.2).2)) = a
  rw [he, endTop_zero hv]

/-- The two ends of the middle piece lie in the target face. -/
theorem core_mem_image_targetCollar_zero (b : foldCore S)
    (hv : (b.1.1 : ℝ) = 0 ∨ (b.1.1 : ℝ) = 1) :
    kCore b ∈ targetCollar kIn kCore kOut '' {p | p.1.1 0 = 0} := by
  obtain ⟨b, hb⟩ := b
  change (b.1 : ℝ) = 0 ∨ (b.1 : ℝ) = 1 at hv
  have hb' : b.2 ∉ inCap S ∪ outCap S := hb
  rcases hv with hv | hv
  · refine ⟨(halfLineMk 0, glueR S S.reverse (show S.reverse.carrier from b.2)),
      halfLineMk_zero_val, (targetCollar_glueR hk _ _).trans
        ((topMap_of_notMem isTopSide_right (p := (halfLineMk 0, b.2)) hb').trans
          (congrArg kCore (Subtype.ext ?_)))⟩
    show lowSlab S.carrier (halfLineMk 0, b.2) = b
    rw [lowSlab, Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
    exact Prod.ext (Subtype.ext
      (((cylinderInCollar_fst_eq_zero_iff (halfLineMk 0, b.2)).2
        halfLineMk_zero_val).trans hv.symm)) rfl
  · refine ⟨(halfLineMk 0, glueL S S.reverse b.2), halfLineMk_zero_val,
      (targetCollar_glueL _ _).trans
        ((topMap_of_notMem isTopSide_left (p := (halfLineMk 0, b.2)) hb').trans
          (congrArg kCore (Subtype.ext ?_)))⟩
    show highSlab S.carrier (halfLineMk 0, b.2) = b
    rw [highSlab, Manifold.shrunkCollar_of_lt (by norm_num) (by simp [halfLineMk])]
    exact Prod.ext (Subtype.ext
      (((cylinderOutCollar_fst_eq_one_iff (halfLineMk 0, b.2)).2
        halfLineMk_zero_val).trans hv.symm)) rfl

/-- The target collar reverses orientation, for an orientation which the map of the middle piece
preserves. -/
theorem reverses_targetCollar [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ W]
    {o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W}
    (ho : (((Manifold.Orientation.icc 0 1).prod S.orientation).restrictOpens
      (foldCore S)).Preserves o kCore) :
    (BordismB.halfLine.prod (BordismB.glue S S.reverse).orientation).Reverses o
      (targetCollar kIn kCore kOut) := by
  have hg := isGluing_glueL_glueR S S.reverse
  have hc := isLocalDiffeomorph_targetCollar hk
  rintro ⟨t, x⟩
  have hid := (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph t
  have hidp := Manifold.Orientation.preservesAt_id BordismB.halfLine t
  -- at the points over the middle piece
  have slabCase : ∀ {slab : EuclideanHalfSpace 1 × S.carrier → Icc (0 : ℝ) 1 × S.carrier}
      {e : EuclideanHalfSpace 1 × M.carrier → (BordismB.cylinder M).carrier}
      {g : EuclideanHalfSpace 1 × N.carrier → (BordismB.cylinder N).carrier}
      (hs : IsTopSide S slab e g) {oS : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1)))
        (EuclideanHalfSpace 1 × S.carrier)}
      (hslab : oS.Preserves (-(Manifold.Orientation.icc 0 1).prod S.orientation) slab)
      (w : S.carrier), w ∉ inCap S ∪ outCap S →
      oS.PreservesAt (-o) (topMap kIn kCore kOut hs) (t, w) := by
    intro slab e g hs oS hslab w hw
    have hmem : slab (t, w) ∈ foldCore S := fun h => hw (by simpa [hs.slab_snd] using h)
    obtain ⟨K, hK, hKd⟩ := exists_extension_of_opens hk.isLocalDiffeomorph_core ⟨_, hmem⟩
    have hKp : (-(Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt (-o) K
        (slab (t, w)) := by
      rw [Manifold.Orientation.preservesAt_neg_neg_iff]
      refine Manifold.Orientation.PreservesAt.of_comp_right (w := (⟨_, hmem⟩ : foldCore S))
        (Manifold.Orientation.restrictOpens_preserves _ (foldCore S) _) ?_
        ((hKd ⟨_, hmem⟩).mdifferentiableAt (by simp))
        ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) (foldCore S) _).mdifferentiableAt
          (by simp))
      rw [show K ∘ Subtype.val = kCore from funext hK]
      exact ho _
    refine (hKp.comp (hslab (t, w)) ((hKd ⟨_, hmem⟩).mdifferentiableAt (by simp))
      ((hs.isLocalDiffeomorph_slab _).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [(((isClosed_inCap S).union (isClosed_outCap S)).isOpen_compl.preimage
      continuous_snd).mem_nhds (show (t, w).2 ∈ (inCap S ∪ outCap S)ᶜ from hw)] with z hz
    exact (hK ⟨_, fun h => hz (hs.slab_snd z ▸ h)⟩).trans (topMap_of_notMem hs hz).symm
  have hL : ∀ w, w ∉ inCap S ∪ outCap S →
      (BordismB.halfLine.prod (BordismB.glue S S.reverse).orientation).PreservesAt (-o)
        (targetCollar kIn kCore kOut) (t, glueL S S.reverse w) := by
    intro w hw
    have hw' : w ∉ S.outCollar '' {p | p.1.1 0 = 0} :=
      fun h => hw (Or.inr (outCollar_zero_subset_outCap h))
    refine Manifold.Orientation.PreservesAt.of_comp_right
      (j := Prod.map id (glueL S S.reverse)) (w := (t, w))
      (hidp.prodMap (hg.preservesAt_left w hw') (hid.mdifferentiableAt (by simp))
        ((hg.isLocalDiffeomorphAt_left w hw').mdifferentiableAt (by simp))) ?_
      ((hc _).mdifferentiableAt (by simp))
      ((IsLocalDiffeomorphAt.prodMap hid
        (hg.isLocalDiffeomorphAt_left w hw')).mdifferentiableAt (by simp))
    rw [show targetCollar kIn kCore kOut ∘ Prod.map id (glueL S S.reverse) =
      topMap kIn kCore kOut isTopSide_left from funext fun u => targetCollar_glueL u.1 u.2]
    exact slabCase isTopSide_left
      (Manifold.Orientation.Preserves.shrunkCollar isLocalDiffeomorph_cylinderOutCollar
        (reverses_cylinderOutCollar S.orientation) (by norm_num)) w hw
  have hR : ∀ w : S.reverse.carrier, (w : S.carrier) ∉ inCap S ∪ outCap S →
      (BordismB.halfLine.prod (BordismB.glue S S.reverse).orientation).PreservesAt (-o)
        (targetCollar kIn kCore kOut) (t, glueR S S.reverse w) := by
    intro w hw
    have hw' : w ∉ S.reverse.inCollar '' {p | p.1.1 0 = 0} :=
      fun h => hw (Or.inr (outCollar_zero_subset_outCap h))
    refine Manifold.Orientation.PreservesAt.of_comp_right
      (j := Prod.map id (glueR S S.reverse)) (w := (t, w))
      (hidp.prodMap (hg.preservesAt_right w hw') (hid.mdifferentiableAt (by simp))
        ((hg.isLocalDiffeomorphAt_right w hw').mdifferentiableAt (by simp))) ?_
      ((hc _).mdifferentiableAt (by simp))
      ((IsLocalDiffeomorphAt.prodMap hid
        (hg.isLocalDiffeomorphAt_right w hw')).mdifferentiableAt (by simp))
    rw [show targetCollar kIn kCore kOut ∘ Prod.map id (glueR S S.reverse) =
      topMap kIn kCore kOut isTopSide_right from funext fun u => targetCollar_glueR hk u.1 u.2]
    refine slabCase isTopSide_right ?_ w hw
    show (BordismB.halfLine.prod (-S.orientation)).Preserves _ _
    rw [Manifold.Orientation.prod_neg]
    exact Manifold.Orientation.preserves_neg_neg_iff.2
      (Manifold.Orientation.Preserves.shrunkCollar isLocalDiffeomorph_cylinderInCollar
        (preserves_cylinderInCollar S.orientation) (by norm_num))
  -- along collar lines the sign is constant
  have spread : ∀ {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
      (γ : X → (BordismB.glue S S.reverse).carrier), Continuous γ → ∀ x₀ x₁,
      (BordismB.halfLine.prod (BordismB.glue S S.reverse).orientation).PreservesAt (-o)
        (targetCollar kIn kCore kOut) (t, γ x₀) →
      (BordismB.halfLine.prod (BordismB.glue S S.reverse).orientation).PreservesAt (-o)
        (targetCollar kIn kCore kOut) (t, γ x₁) := by
    intro X _ _ γ hγ x₀ x₁ h
    exact h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_range (continuous_const.prodMk hγ)) (fun q _ => hc q)
      (mem_range_self x₀) (mem_range_self x₁)
  have : PreconnectedSpace (EuclideanHalfSpace 1) := ⟨by
    convert Manifold.isPreconnected_setOf_lt_halfLineCoord (-1) using 1
    exact (eq_univ_of_forall fun z => lt_of_lt_of_le (by norm_num)
      (Manifold.halfLineCoord_nonneg z)).symm⟩
  have h1 : 1 / 4 < collarProfile (halfLineCoord (halfLineMk 1)) := by
    rw [Manifold.halfLineCoord_mk_of_nonneg zero_le_one, collarProfile]
    norm_num
  rcases glue_cases_caps x with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨p, -, rfl⟩
  · by_cases hi : w ∈ inCap S
    · obtain ⟨q, -, rfl⟩ := hi
      exact spread (fun z => glueL S S.reverse (S.inCollar (z, q.2)))
        (hg.continuous_left.comp (S.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
          (Continuous.prodMk_left q.2))) (halfLineMk 1) q.1
        (hL _ (notMem_caps_inCollar (q := (halfLineMk 1, q.2)) h1))
    · exact hL w fun h => h.elim hi hw
  · by_cases hi : (w : S.carrier) ∈ inCap S
    · obtain ⟨q, -, rfl⟩ := hi
      exact spread (fun z => glueR S S.reverse (S.inCollar (z, q.2) : S.reverse.carrier))
        (hg.continuous_right.comp (S.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
          (Continuous.prodMk_left q.2))) (halfLineMk 1) q.1
        (hR _ (notMem_caps_inCollar (q := (halfLineMk 1, q.2)) h1))
    · exact hR w fun h => h.elim hi hw
  · refine spread (fun r => bicollar S S.reverse (glueL S S.reverse) (glueR S S.reverse) (r, p.2))
      (continuous_iff_continuousAt.2 fun r =>
        ContinuousAt.comp (g := bicollar S S.reverse (glueL S S.reverse) (glueR S S.reverse))
          (f := fun r : ℝ => (r, p.2))
          ((isLocalDiffeomorphAt_bicollar_glue S S.reverse (r, p.2)).contMDiffAt.continuousAt)
          (Continuous.prodMk_left p.2).continuousAt) (-1) p.1 ?_
    show (BordismB.halfLine.prod (BordismB.glue S S.reverse).orientation).PreservesAt (-o)
      (targetCollar kIn kCore kOut)
      (t, bicollar S S.reverse (glueL S S.reverse) (glueR S S.reverse) (-1, p.2))
    rw [bicollar, if_pos (by norm_num)]
    refine hL _ (notMem_caps_outCollar ?_)
    show Real.pi / 16 < Real.arctan (halfLineCoord (halfLineMk (- -1)))
    rw [neg_neg, Manifold.halfLineCoord_mk_of_nonneg zero_le_one, Real.arctan_one]
    linarith [Real.pi_pos]

omit hk [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) W] in
/-- The glued space of the pieces is a carrier. -/
theorem isCarrier_fold (S : BordismB M N) [Nonempty (M.carrier ⊕ N.carrier)] :
    IsCarrier S (foldIn S) (foldMid S) (foldOut S) where
  isLocalDiffeomorph_in := isLocalDiffeomorph_foldIn S
  isLocalDiffeomorph_core := isLocalDiffeomorph_foldMid S
  isLocalDiffeomorph_out := isLocalDiffeomorph_foldOut S
  injective_in := (isOpenEmbedding_foldIn S).injective
  injective_core := (isOpenEmbedding_foldMid S).injective
  injective_out := (isOpenEmbedding_foldOut S).injective
  in_eq_core_iff a b := by
    rw [eq_comm, foldMid_eq_foldIn_iff, eq_comm (a := b.1)]
  out_eq_core_iff a b := by
    rw [eq_comm, foldMid_eq_foldOut_iff, eq_comm (a := b.1)]
  in_ne_out := foldIn_ne_foldOut S

end BordismPresentation.Fold
