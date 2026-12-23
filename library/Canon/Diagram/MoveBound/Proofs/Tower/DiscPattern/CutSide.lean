/-
The new lakes of a placed cut complex on one side of the surface.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutPlacing
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation

/-!
# One side of the cut

The cells of the cut space meet in faces, so each facet is met by another in one of its faces:
a facet less any other facets is convex, and two facets that meet have a common corner.  When the
side of a point is read from the labels of its edge, the new lakes on the two sides are disjoint.

## Main results

* `LowDimensionalTopology.Tower.convex_facet_diff`: a facet less other facets is convex.
* `LowDimensionalTopology.Tower.eq_side_of_facet_inter`: new lakes that meet are on one side.

This file contains auxiliary lemmas only.
-/

open Set Equiv NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Retriangulate
  NormalSurfaces.Knottedness
open Simplicial (far)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern} (hx : IsLabelledNumbers V x)
  (hcount : ∀ d : Fin h.simplicialComplex.size, P.count d + 1 = dartGaps x d)
  (harc : ∀ p : PatternedComplex.Point P.count, ∃ (k : Fin 7) (j : ℕ),
    j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
    ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
      (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
        ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)

/-- A form that is nowhere negative on a segment and zero inside vanishes at both ends. -/
theorem eq_zero_of_combination {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr₀ : 0 < r) (hr₁ : r < 1)
    (h : (1 - r) * a + r * b = 0) : a = 0 ∧ b = 0 := by
  constructor <;> nlinarith

include hx in
/-- A cell that contains an inner point of a segment of another contains the segment. -/
theorem mem_cell_of_inner {p q : Σ t, Position x t} {a b y : Fin 4 → ℝ}
    (ha : a ∈ cutBody (fullCuts p.2)) (hb : b ∈ cutBody (fullCuts p.2)) {r : ℝ} (hr₀ : 0 < r)
    (hr₁ : r < 1) (hy : y ∈ cutBody (fullCuts q.2))
    (he : placeMap V q.1 y = placeMap V p.1 ((1 - r) • a + r • b)) :
    (∃ a' ∈ cutBody (fullCuts q.2), placeMap V q.1 a' = placeMap V p.1 a) ∧
      ∃ b' ∈ cutBody (fullCuts q.2), placeMap V q.1 b' = placeMap V p.1 b := by
  classical
  simp only [cutBody_fullCuts] at *
  have hm : (1 - r) • a + r • b ∈ cutBody (positionCuts p.2) := by
    refine ⟨sumOne_line_mem _ ha.1 _ hb.1 r, fun i => ?_⟩
    rw [isAffineForm_cutForm]
    exact add_nonneg (mul_nonneg (by linarith) (ha.2 i)) (mul_nonneg hr₀.le (hb.2 i))
  obtain ⟨S, hS⟩ := hx.isCellFamily.meet p q
    ⟨placeMap V p.1 ((1 - r) • a + r • b), ⟨_, hm, rfl⟩, ⟨y, hy, he⟩⟩
  have hz := hS.subset ⟨⟨_, hm, rfl⟩, ⟨y, hy, he⟩⟩
  obtain ⟨w, ⟨-, hw⟩, hwe⟩ := hz
  obtain rfl := placeMap_injective hx.label_injective p.1 hwe
  have key : ∀ i ∈ S, cutForm (positionCuts p.2) i a = 0 ∧ cutForm (positionCuts p.2) i b = 0 :=
    fun i hi => eq_zero_of_combination (ha.2 i) (hb.2 i) hr₀ hr₁
      ((isAffineForm_cutForm _ i a b r).symm.trans (hw i hi))
  exact ⟨(hS.superset ⟨a, ⟨ha, fun i hi => (key i hi).1⟩, rfl⟩).2,
    (hS.superset ⟨b, ⟨hb, fun i hi => (key i hi).2⟩, rfl⟩).2⟩

include hx hcount harc in
/-- **Facets are met in faces.** A facet that contains an inner point of a segment in another
contains the segment. -/
theorem mem_facet_of_inner {d e : Fin (h.simplicialComplex.cut P).size} {a b : Fin N → ℝ}
    (ha : a ∈ facet (h.simplicialComplex.cut P) (cutPos x P) d)
    (hb : b ∈ facet (h.simplicialComplex.cut P) (cutPos x P) d) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hz : (1 - r) • a + r • b ∈ facet (h.simplicialComplex.cut P) (cutPos x P) e) :
    a ∈ facet (h.simplicialComplex.cut P) (cutPos x P) e ∧
      b ∈ facet (h.simplicialComplex.cut P) (cutPos x P) e := by
  have H := isCornerDarts_cut hx hcount harc
  have hf : ∀ d, facet (h.simplicialComplex.cut P) (cutPos x P) d = _ := H.facet_eq
  rw [hf] at ha hb hz
  rw [hf]
  obtain ⟨a, ⟨ha, -⟩, rfl⟩ := ha
  obtain ⟨b, ⟨hb, -⟩, rfl⟩ := hb
  obtain ⟨y, ⟨hy, hy0⟩, he⟩ := hz
  rw [← map_smul, ← map_smul, ← map_add] at he
  obtain ⟨⟨a', ha', hae⟩, b', hb', hbe⟩ := mem_cell_of_inner hx ha hb hr₀ hr₁ hy he
  have hy' : y = (1 - r) • a' + r • b' :=
    placeMap_injective hx.label_injective _ (he.trans (by simp only [map_add, map_smul, hae, hbe]))
  rw [hy', isAffineForm_cutForm] at hy0
  obtain ⟨za, zb⟩ := eq_zero_of_combination (ha'.2 _) (hb'.2 _) hr₀ hr₁ hy0
  exact ⟨⟨a', ⟨ha', za⟩, hae⟩, ⟨b', ⟨hb', zb⟩, hbe⟩⟩

include hx hcount harc in
/-- **A facet less other facets is convex.** -/
theorem convex_facet_diff (d : Fin (h.simplicialComplex.cut P).size)
    (T : Set (Fin (h.simplicialComplex.cut P).size)) :
    Convex ℝ (facet (h.simplicialComplex.cut P) (cutPos x P) d \
      ⋃ e ∈ T, facet (h.simplicialComplex.cut P) (cutPos x P) e) := by
  refine convex_iff_forall_pos.2 fun a ha b hb u r hu hr hur => ⟨?_, fun hz => ?_⟩
  · exact convex_convexHull ℝ _ ha.1 hb.1 hu.le hr.le hur
  · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    obtain rfl : u = 1 - r := by linarith
    exact ha.2 (mem_iUnion₂.2
      ⟨e, he, (mem_facet_of_inner hx hcount harc ha.1 hb.1 hr (by linarith) hze).1⟩)

include hx hcount harc in
/-- **Facets that meet have a common corner.** -/
theorem exists_common_corner {d e : Fin (h.simplicialComplex.cut P).size}
    (hne : (facet (h.simplicialComplex.cut P) (cutPos x P) d ∩
      facet (h.simplicialComplex.cut P) (cutPos x P) e).Nonempty) :
    ∃ d', (h.simplicialComplex.cut P).SameRegion d d' ∧
      cutPos x P d' ∈ facet (h.simplicialComplex.cut P) (cutPos x P) e := by
  classical
  have H := isCornerDarts_cut hx hcount harc
  have hf : ∀ d, facet (h.simplicialComplex.cut P) (cutPos x P) d = _ := H.facet_eq
  obtain ⟨z, hzd, hze⟩ := hne
  rw [hf] at hzd
  obtain ⟨y, ⟨hy, hy0⟩, rfl⟩ := hzd
  set K := cutCell x ((PatternedComplex.cutEquiv P).symm d) with hK
  obtain ⟨j, hj, -⟩ := (isSeparatedCuts_fullCuts hx.numbers K.2).exists_corner_isMaxOn
    (f := fun _ => 0) (fun _ _ _ => by simp) hy
    (S := {i | cutForm (fullCuts K.2) i y = 0}) fun i hi => hi
  set v := cutPoint (fullCuts K.2) j with hv
  have hvT : ∀ i, cutForm (fullCuts K.2) i y = 0 → cutForm (fullCuts K.2) i v = 0 :=
    fun i hi => (cutForm_cutPoint j i).1 (hj i hi)
  obtain ⟨d', hd', hdv⟩ : v ∈ (fun u => cutBary x ((PatternedComplex.cutEquiv P).symm u)) ''
      {u | (h.simplicialComplex.cut P).SameRegion d u} := by
    rw [H.image_corner_face]
    exact ⟨j, fun i hi => by rw [mem_singleton_iff.1 hi]; exact hj _ hy0, rfl⟩
  refine ⟨d', hd', ?_⟩
  have hpos : cutPos x P d' = placeMap V K.1 v := by
    show placeMap V (cutCell x ((PatternedComplex.cutEquiv P).symm d')).1 _ = _
    rw [(H.eq_of_sameRegion hd').1, hK, ← hdv]
  rw [hpos]
  by_cases hyv : y = v
  · exact hyv ▸ hze
  have hyv1 : ∑ c, (y - v) c = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    rw [show ∑ c, y c = 1 from hy.1, show ∑ c, v c = 1 from cutPoint_mem j, sub_self]
  obtain ⟨r, hr, hw⟩ := exists_step hy hyv1 fun i hi => by
    rw [← formMap_apply, map_sub, formMap_apply, formMap_apply, hi, hvT i hi, sub_self]
  have hw0 : cutForm (fullCuts K.2) (cutDartSide x ((PatternedComplex.cutEquiv P).symm d))
      (y + r • (y - v)) = 0 := by
    rw [← formMap_apply, map_add, map_smul, map_sub, formMap_apply, formMap_apply, hy0,
      hvT _ hy0]
    simp
  have hwd : placeMap V K.1 (y + r • (y - v)) ∈
      facet (h.simplicialComplex.cut P) (cutPos x P) d := by
    rw [hf]; exact ⟨_, ⟨hw, hw0⟩, rfl⟩
  have hvd : placeMap V K.1 v ∈ facet (h.simplicialComplex.cut P) (cutPos x P) d := by
    rw [hf]; exact ⟨_, ⟨cutPoint_mem_cutBody j, hvT _ hy0⟩, rfl⟩
  refine (mem_facet_of_inner hx hcount harc hvd hwd (r := 1 / (1 + r)) (by positivity) ?_ ?_).1
  · rw [div_lt_one (by positivity)]; linarith
  · have e' : (1 - 1 / (1 + r)) • placeMap V K.1 v +
        (1 / (1 + r)) • placeMap V K.1 (y + r • (y - v)) = placeMap V K.1 y := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      funext c
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [e']
    exact hze

include hx in
/-- Points of edges that are equal in the space have the same labels. -/
theorem label_eq_of_placeMap_eq {t t' : Fin n} {a b a' b' : Fin 4} {s s' : ℝ} (hab : a ≠ b)
    (hab' : a' ≠ b') (hs₀ : 0 < s) (hs₁ : s < 1)
    (he : placeMap V t (edgePoint a b s) = placeMap V t' (edgePoint a' b' s')) :
    V t a = V t' a' ∧ V t b = V t' b' ∧ s = s' ∨
      V t a = V t' b' ∧ V t b = V t' a' ∧ s' = 1 - s := by
  rw [placeMap_edgePoint, placeMap_edgePoint] at he
  have hne := hx.label_injective t |>.ne hab
  have hne' := hx.label_injective t' |>.ne hab'
  have ha := congrFun he (V t a)
  have hb := congrFun he (V t b)
  simp only [Pi.add_apply, Pi.single_apply, if_pos, if_neg hne, if_neg hne.symm, add_zero,
    zero_add] at ha hb
  by_cases h₁ : V t a = V t' a'
  · rw [if_pos h₁, if_neg (h₁ ▸ hne'), add_zero] at ha
    by_cases h₂ : V t b = V t' b'
    · exact Or.inl ⟨h₁, h₂, by linarith⟩
    · rw [if_neg (h₁ ▸ hne.symm), if_neg h₂] at hb
      linarith
  · rw [if_neg h₁, zero_add] at ha
    by_cases h₂ : V t a = V t' b'
    · rw [if_pos h₂] at ha
      by_cases h₃ : V t b = V t' a'
      · exact Or.inr ⟨h₂, h₃, by linarith⟩
      · rw [if_neg h₃, if_neg (h₂ ▸ hne.symm)] at hb
        linarith
    · rw [if_neg h₂] at ha
      linarith

include hx in
/-- Equal places on two edges have the same labels and quarters, or opposite ones. -/
theorem labels_of_placeMap_eq {d d' : Fin h.simplicialComplex.size} {m m' : ℕ} (hm₀ : 0 < m)
    (hm₁ : m < 4 * dartGaps x d)
    (he : placeMap V (dartEquiv h d).1 (dartPoint x d m) =
      placeMap V (dartEquiv h d').1 (dartPoint x d' m')) :
    V (dartEquiv h d).1 (dartEquiv h d).2.1 = V (dartEquiv h d').1 (dartEquiv h d').2.1 ∧
        V (dartEquiv h d).1 (far (dartEquiv h d).2) =
          V (dartEquiv h d').1 (far (dartEquiv h d').2) ∧ m = m' ∨
      V (dartEquiv h d).1 (dartEquiv h d).2.1 = V (dartEquiv h d').1 (far (dartEquiv h d').2) ∧
        V (dartEquiv h d).1 (far (dartEquiv h d).2) =
          V (dartEquiv h d').1 (dartEquiv h d').2.1 ∧ m + m' = 4 * dartGaps x d := by
  have hN : (0 : ℝ) < dartGaps x d := Nat.cast_pos.2 (dartGaps_pos d)
  rcases label_eq_of_placeMap_eq hx (Simplicial.ends_ne _).1 (Simplicial.ends_ne _).1
      (s := (m : ℝ) / (4 * dartGaps x d)) (by positivity)
      ((div_lt_one (by positivity)).2 (by exact_mod_cast hm₁)) he with
    ⟨la, lb, ls⟩ | ⟨la, lb, ls⟩
  · have hg : dartGaps x d' = dartGaps x d := hx.edgeGaps_eq _ _ _ _ _ _ la.symm lb.symm
    rw [hg, div_left_inj' (by positivity)] at ls
    exact .inl ⟨la, lb, by exact_mod_cast ls⟩
  · have hg : dartGaps x d' = dartGaps x d :=
      ((hx.edgeGaps_eq _ _ _ _ _ _ la lb).trans (edgeGaps_comm _ _ _)).symm
    rw [hg] at ls
    field_simp at ls
    have : (m : ℝ) + m' = (4 * dartGaps x d : ℕ) := by
      push_cast
      linarith
    exact .inr ⟨la, lb, by exact_mod_cast this⟩

include hx hcount harc in
/-- **A corner in another facet is a corner of that facet.** -/
theorem exists_tail_eq {d e : Fin (h.simplicialComplex.cut P).size}
    (hde : cutPos x P d ∈ facet (h.simplicialComplex.cut P) (cutPos x P) e) :
    ∃ e', (h.simplicialComplex.cut P).SameRegion e e' ∧ cutPos x P e' = cutPos x P d := by
  have H := isCornerDarts_cut hx hcount harc
  have hf : ∀ d, facet (h.simplicialComplex.cut P) (cutPos x P) d = _ := H.facet_eq
  have hde' := hde
  rw [hf] at hde'
  obtain ⟨y, ⟨hy, hy0⟩, hye⟩ := hde'
  set K := cutCell x ((PatternedComplex.cutEquiv P).symm e) with hK
  obtain ⟨j, hj⟩ :=
      (isSeparatedCuts_fullCuts hx.numbers K.2).exists_eq_cutPoint hy fun v hv hz => by
    obtain ⟨r, hr, hw⟩ := exists_step hy hv fun i hi => (hz i hi).ge
    have hneg : ∀ i, cutForm (fullCuts K.2) i (-v) = -cutForm (fullCuts K.2) i v := fun i => by
      rw [← formMap_apply, map_neg, formMap_apply]
    obtain ⟨r', hr', hw'⟩ := exists_step (d := -v) hy (by simp [hv]) fun i hi => by
      rw [hneg, hz i hi, neg_zero]
    set m := min r r' with hm
    have hm0 : 0 < m := lt_min hr hr'
    have hside : ∀ c : ℝ, cutForm (fullCuts K.2)
        (cutDartSide x ((PatternedComplex.cutEquiv P).symm e)) (y + c • v) = 0 := fun c => by
      rw [← formMap_apply, map_add, map_smul, formMap_apply, formMap_apply, hy0, hz _ hy0]
      simp
    have hmem : ∀ c : ℝ, -m ≤ c → c ≤ m →
        placeMap V K.1 (y + c • v) ∈ facet (h.simplicialComplex.cut P) (cutPos x P) e := by
      intro c hc hc'
      rw [hf]
      refine ⟨_, ⟨⟨?_, fun i => ?_⟩, hside c⟩, rfl⟩
      · show ∑ b, (y + c • v) b = 1
        rw [← sumMap_apply, map_add, map_smul, sumMap_apply, sumMap_apply, hv,
          show ∑ b, y b = 1 from hy.1, smul_zero, add_zero]
      · have h₁ := hw.2 i
        have h₂ := hw'.2 i
        rw [← formMap_apply] at h₁ h₂ ⊢
        simp only [map_add, map_smul, map_neg, smul_eq_mul] at h₁ h₂ ⊢
        nlinarith [min_le_left r r', min_le_right r r', hy.2 i, formMap_apply (fullCuts K.2) i y]
    have hmid : (1 - 1 / 2 : ℝ) • placeMap V K.1 (y + m • v) +
        (1 / 2 : ℝ) • placeMap V K.1 (y + (-m) • v) = cutPos x P d := by
      rw [← hye, ← map_smul, ← map_smul, ← map_add]
      exact congrArg _ (by module)
    obtain ⟨ha, hb⟩ := mem_facet_of_inner hx hcount harc (e := d) (hmem m (by linarith) le_rfl)
      (hmem (-m) le_rfl (by linarith)) (r := 1 / 2) (by norm_num) (by norm_num) (by
        rw [hmid]
        exact subset_convexHull ℝ _ ⟨d, Perm.SameCycle.refl _ _, rfl⟩)
    rw [hf] at ha hb
    obtain ⟨a, ⟨ha, -⟩, hae⟩ := ha
    obtain ⟨b, ⟨hb, -⟩, hbe⟩ := hb
    obtain ⟨jd, hjd, -⟩ := H.exists_corner d
    have hab : (1 - 1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = cutPoint _ jd := by
      refine placeMap_injective hx.label_injective
        (cutCell x ((PatternedComplex.cutEquiv P).symm d)).1 ?_
      rw [hjd, map_add, map_smul, map_smul, hae, hbe]
      exact hmid
    have hzero := fun i (hi : i ∈ cutSides _ jd) => eq_zero_of_combination (ha.2 i) (hb.2 i)
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      ((isAffineForm_cutForm _ i a b _).symm.trans (hab ▸ (cutForm_cutPoint jd i).1 hi))
    have hav := eq_cutPoint_of_cutSides jd ha.1 fun i hi => (hzero i hi).1
    have e1 : placeMap V K.1 (y + m • v) = placeMap V K.1 y := by
      rw [← hae, hav, hjd, hye]
      rfl
    have e2 := placeMap_injective hx.label_injective _ e1
    rw [add_eq_left, smul_eq_zero] at e2
    exact e2.resolve_left hm0.ne'
  obtain ⟨e', he', hev⟩ : y ∈ (fun u => cutBary x ((PatternedComplex.cutEquiv P).symm u)) ''
      {u | (h.simplicialComplex.cut P).SameRegion e u} := by
    rw [H.image_corner_face]
    exact ⟨j, fun i hi => by_contra fun hn => ((cutForm_cutPoint j i).2 hn).ne'
      (by rw [hj, mem_singleton_iff.1 hi]; exact hy0), hj⟩
  refine ⟨e', he', ?_⟩
  show placeMap V (cutCell x ((PatternedComplex.cutEquiv P).symm e')).1 _ = _
  rw [(H.eq_of_sameRegion he').1, ← hye, ← hev]

omit hx hcount harc in
/-- The region of a new lake has darts of new lakes alone. -/
theorem beside_of_sameRegion {p : PatternedComplex.Point P.count} {u : P.CutDart}
    (hu : (h.simplicialComplex.cut P).SameRegion (PatternedComplex.cutEquiv P (.beside p))
      (PatternedComplex.cutEquiv P u)) :
    ∃ q, u = .beside q := by
  suffices H : ∀ d,
      (h.simplicialComplex.cut P).SameRegion (PatternedComplex.cutEquiv P (.beside p)) d →
      ∃ q, d = PatternedComplex.cutEquiv P (.beside q) by
    obtain ⟨q, hq⟩ := H _ hu
    exact ⟨q, (PatternedComplex.cutEquiv P).injective hq⟩
  intro d hd
  obtain ⟨k, rfl⟩ := hd.exists_nat_pow_eq
  induction k with
  | zero => exact ⟨p, rfl⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih ⟨k, by simp⟩
    refine ⟨P.arc (P.flipPoint q), ?_⟩
    rw [pow_succ', Perm.mul_apply, hq, PatternedComplex.cut_next]
    rfl

variable {s : PatternedComplex.Point P.count → Bool}
  (hlabel : ∀ p q : PatternedComplex.Point P.count,
    V (dartEquiv h p.1).1 (dartEquiv h p.1).2.1 = V (dartEquiv h q.1).1 (dartEquiv h q.1).2.1 →
    V (dartEquiv h p.1).1 (far (dartEquiv h p.1).2) =
      V (dartEquiv h q.1).1 (far (dartEquiv h q.1).2) →
    p.2.1 = q.2.1 → s p = s q)

omit hx hcount harc hlabel in
/-- Along the rim of a new lake the side stays. -/
theorem exists_beside_of_sameRegion (hs : P.IsCoorientation s) {p : PatternedComplex.Point P.count}
    {d : Fin (h.simplicialComplex.cut P).size}
    (hd : (h.simplicialComplex.cut P).SameRegion (PatternedComplex.cutEquiv P (.beside p)) d) :
    ∃ q, d = PatternedComplex.cutEquiv P (.beside q) ∧ s q = s p := by
  obtain ⟨k, rfl⟩ := hd.exists_nat_pow_eq
  induction k with
  | zero => exact ⟨p, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨q, hq, hqs⟩ := ih ⟨k, by simp⟩
    refine ⟨P.arc (P.flipPoint q), ?_, by rw [hs.arc, hs.flip, Bool.not_not, hqs]⟩
    rw [pow_succ', Perm.mul_apply, hq, PatternedComplex.cut_next]
    rfl

include hx hcount harc hlabel in
/-- **New lakes that meet are on one side.** -/
theorem eq_side_of_facet_inter (hs : P.IsCoorientation s) {p q : PatternedComplex.Point P.count}
    (hne : (facet (h.simplicialComplex.cut P) (cutPos x P)
        (PatternedComplex.cutEquiv P (.beside p)) ∩
      facet (h.simplicialComplex.cut P) (cutPos x P)
        (PatternedComplex.cutEquiv P (.beside q))).Nonempty) : s p = s q := by
  obtain ⟨d, hd, hde⟩ := exists_common_corner hx hcount harc hne
  obtain ⟨p', rfl, hp'⟩ := exists_beside_of_sameRegion hs hd
  obtain ⟨e, he, hpos⟩ := exists_tail_eq hx hcount harc hde
  obtain ⟨q', rfl, hq'⟩ := exists_beside_of_sameRegion hs he
  simp only [cutPos, Equiv.symm_apply_apply, cutBary, cutStep, dartPoint, cutTet] at hpos
  set p₁ := P.arc p'
  set q₁ := P.arc q'
  have := p₁.2.2
  have := hcount p₁.1
  have := q₁.2.2
  have := hcount q₁.1
  rcases labels_of_placeMap_eq hx (d := q₁.1) (m := 4 * q₁.2.1 + 5) (by omega) (by omega)
      hpos with ⟨la, lb, lm⟩ | ⟨-, -, lm⟩
  · have := hlabel q₁ p₁ la lb (by omega)
    rw [hs.arc, hs.arc, hp', hq'] at this
    simpa using this.symm
  · omega

end LowDimensionalTopology.Tower
