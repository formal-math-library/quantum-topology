/-
The class of an annular surgery of a parallel surface in a slab.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Shift
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Basic
import Canon.Manifold3.Hierarchy.Proofs.Bounded.SlabLift

/-!
# The class of an annular surgery

When near the band the open set between the new annuli is the side beyond the surface, a map to
the circle with a lift off a parallel surface has one off the surgered surface.

## Main results

* `Canon.CutFrame.levelHomeomorph`: the surface and its parallels.
* `Canon.CutFrame.exists_lift_compl_surgered`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Filter Function Topology unitInterval
open scoped Manifold ContDiff

namespace Canon.CutFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M} (D : CutFrame S)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The points of a level, by their feet. -/
theorem isEmbedding_slab_level (t : Ioo (-3 : ℝ) 3) : IsEmbedding fun s : S => D.slab (s, t) :=
  D.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft t)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The points of a level are those over the surface. -/
theorem range_slab_level (t : Ioo (-3 : ℝ) 3) :
    range (fun s : S => D.slab (s, t)) = D.levelSurface t := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨(s, t), rfl, rfl⟩
  · rintro ⟨⟨s, t'⟩, ht, rfl⟩
    obtain rfl : t' = t := Subtype.ext ht
    exact ⟨s, rfl⟩

/-- The surface is homeomorphic to each of its levels. -/
def levelHomeomorph {r : ℝ} (hr : |r| < 3) : S ≃ₜ D.levelSurface r :=
  (D.isEmbedding_slab_level ⟨r, abs_lt.1 hr⟩).toHomeomorph.trans
    (Homeomorph.setCongr (D.range_slab_level _))

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the surface goes to the point of the level over it. -/
theorem levelHomeomorph_apply {r : ℝ} (hr : |r| < 3) (s : S) :
    (D.levelHomeomorph hr s : M) = D.slab (s, ⟨r, abs_lt.1 hr⟩) := rfl

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- **The class.** If near the band the open set between the new annuli is the side beyond the
parallel surface, a map to the circle with a lift off that surface has one off the surgered
surface. -/
theorem exists_lift_compl_surgered [T2Space M] [CompactSpace M] {r : ℝ} (hr0 : r ≠ 0)
    (hr : |r| < 3) (hcl : IsClosed (D.levelSurface r))
    (A : Manifold3.AnnularSlab (D.levelSurface r)) {W : Set M} (hW : IsOpen W)
    (hbandW : A.band (3 / 4) ⊆ W)
    (hside : ∀ z ∈ W, 0 < r * D.level z ∧
      (z ∈ A.map '' {p | p.2.1 ≠ 1 ∧ |(p.2.2 : ℝ)| < A.height (p.1, p.2.1)} ↔ |r| < |D.level z|))
    (f : C(M, Circle)) {θ : M → ℝ} (hθ : ContinuousOn θ (D.levelSurface r)ᶜ)
    (hθf : ∀ x ∉ D.levelSurface r, Circle.exp (θ x) = f x) :
    ∃ θ' : M → ℝ, ContinuousOn θ' A.surgeredᶜ ∧ ∀ x ∉ A.surgered, Circle.exp (θ' x) = f x := by
  classical
  -- the band, open in the surface
  let B := Circle × Ioo (-(3 / 4) : ℝ) (3 / 4)
  have hconn : PreconnectedSpace B := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have : PreconnectedSpace (Ioo (-(3 / 4) : ℝ) (3 / 4)) :=
      Subtype.preconnectedSpace isPreconnected_Ioo
    infer_instance
  let j : Ioo (-(3 / 4) : ℝ) (3 / 4) → Ioo (-1 : ℝ) 1 := fun t =>
    ⟨t, by linarith [t.2.1], by linarith [t.2.2]⟩
  let bm : B → D.levelSurface r := fun b => ⟨A.map (b.1, 1, j b.2), (A.mem_iff _).2 rfl⟩
  have hbm : IsOpenEmbedding bm := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 (A.isEmbedding.comp ?_), ?_⟩
    · have hj : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.1 IsEmbedding.subtypeVal
      exact IsEmbedding.id.prodMap ((isEmbedding_prodMkRight (1 : I)).comp hj)
    · convert A.isOpen_band (3 / 4) using 1
      ext x
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨(b.1, 1, j b.2), ⟨rfl, abs_lt.2 b.2.2⟩, rfl⟩
      · rintro ⟨⟨u, s, t⟩, ⟨hs : s = 1, ht⟩, hx⟩
        subst hs
        exact ⟨(u, ⟨t, abs_lt.1 ht⟩), Subtype.ext hx⟩
  let base : B → S := (D.levelHomeomorph hr).symm ∘ bm
  have hbase : IsOpenEmbedding base := (D.levelHomeomorph hr).symm.isOpenEmbedding.comp hbm
  have hfoot : ∀ b, D.slab (base b, ⟨r, abs_lt.1 hr⟩) = (bm b : M) := fun b => by
    rw [← D.levelHomeomorph_apply hr, show base b = (D.levelHomeomorph hr).symm (bm b) from rfl,
      Homeomorph.apply_symm_apply]
  -- the width of a neighbourhood of the band inside `W`
  set κ := min (|r| / 2) ((3 - |r|) / 2) with hκ'
  have hκ : 0 < κ := lt_min (half_pos (abs_pos.2 hr0)) (half_pos (sub_pos.2 hr))
  have hκ1 : κ ≤ |r| / 2 := min_le_left _ _
  have hκ2 : κ ≤ (3 - |r|) / 2 := min_le_right _ _
  let C : Set (B × ℝ) := {q | κ ≤ |q.2| ∨ ∀ h : r + q.2 ∈ Ioo (-3 : ℝ) 3,
    D.slab (base q.1, ⟨r + q.2, h⟩) ∉ W}
  have hopen : IsOpen Cᶜ := by
    let T : Set (B × ℝ) := {q | |q.2| < κ}
    have hT : IsOpen T := isOpen_lt (by fun_prop) continuous_const
    have hT3 : ∀ q ∈ T, r + q.2 ∈ Ioo (-3 : ℝ) 3 := fun q (hq : |q.2| < κ) => by
      have h1 := abs_add_le r q.2
      have h2 := abs_le.1 (le_refl |r + q.2|)
      constructor <;> linarith
    let g : T → M := fun q => D.slab (base q.1.1, ⟨r + q.1.2, hT3 _ q.2⟩)
    have hg : Continuous g :=
      D.isOpenEmbedding.continuous.comp ((hbase.continuous.comp (by fun_prop)).prodMk
        (Continuous.subtype_mk (by fun_prop) _))
    convert hT.isOpenMap_subtype_val _ (hW.preimage hg) using 1
    ext q
    simp only [C, mem_compl_iff, mem_ofPred_eq, not_or, not_le, not_forall, not_not, mem_image,
      mem_preimage]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨⟨q, h1⟩, h2, rfl⟩,
      fun ⟨⟨q', hq'⟩, h2, he⟩ => he ▸ ⟨hq', hT3 _ hq', h2⟩⟩
  have hC : ∀ b : B, (b, κ) ∈ C := fun b => .inl (le_abs_self κ)
  let w : B → ℝ := fun b => Metric.infDist (b, (0 : ℝ)) C
  have hwc : Continuous w := (Metric.continuous_infDist_pt C).comp (by fun_prop)
  have hCc : IsClosed C := isOpen_compl_iff.1 hopen
  have hwpos : ∀ b, 0 < w b := fun b => (hCc.notMem_iff_infDist_pos ⟨_, hC b⟩).1 (by
    simp only [C, mem_ofPred_eq, abs_zero, not_or, not_le, not_forall, not_not]
    refine ⟨hκ, by rw [add_zero]; exact abs_lt.1 hr, ?_⟩
    simp only [add_zero]
    rw [hfoot]
    exact hbandW ⟨(b.1, 1, j b.2), ⟨rfl, abs_lt.2 b.2.2⟩, rfl⟩)
  have hwC : ∀ b t, |t| < w b → |t| < κ ∧
      ∀ h : r + t ∈ Ioo (-3 : ℝ) 3, D.slab (base b, ⟨r + t, h⟩) ∈ W := fun b t ht => by
    have h : (b, t) ∉ C := fun h => by
      have := Metric.infDist_le_dist_of_mem (x := (b, (0 : ℝ))) h
      rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg,
        max_eq_right (abs_nonneg t)] at this
      linarith
    simp only [C, mem_ofPred_eq, not_or, not_le, not_forall, not_not] at h
    obtain ⟨h1, h', h2⟩ := h
    exact ⟨h1, fun _ => h2⟩
  -- the slab over the band, positive beyond the surface
  let sgn : ℝ := if 0 < r then 1 else -1
  have hsgn : sgn * sgn = 1 ∧ sgn * r = |r| := by
    simp only [sgn]
    split_ifs with h
    · exact ⟨one_mul 1, by rw [abs_of_pos h, one_mul]⟩
    · exact ⟨by norm_num, by rw [abs_of_nonpos (not_lt.1 h)]; ring⟩
  have hsgn0 : sgn ≠ 0 := fun h => by simp [h] at hsgn
  have habs : |sgn| = 1 := by
    simp only [sgn]
    split_ifs <;> norm_num
  have hlt : ∀ (b : B) (t : Ioo (-1 : ℝ) 1), |sgn * w b * t| < w b := fun b t => by
    rw [abs_mul, abs_mul, habs, one_mul, abs_of_pos (hwpos b)]
    exact mul_lt_of_lt_one_right (hwpos b) (abs_lt.2 t.2)
  have h3 : ∀ (b : B) (t : Ioo (-1 : ℝ) 1), r + sgn * w b * t ∈ Ioo (-3 : ℝ) 3 := fun b t => by
    have h1 := (hwC b _ (hlt b t)).1
    have h2 := abs_le.1 ((abs_add_le r (sgn * w b * t)))
    constructor <;> linarith
  let σ' : B × Ioo (-1 : ℝ) 1 → B × Ioo (-3 : ℝ) 3 := fun p =>
    (p.1, ⟨r + sgn * w p.1 * p.2, h3 p.1 p.2⟩)
  have hne : ∀ b, sgn * w b ≠ 0 := fun b => mul_ne_zero hsgn0 (hwpos b).ne'
  have hσ' : IsOpenEmbedding σ' := by
    let Φ : B × ℝ ≃ₜ B × ℝ :=
      { toFun := fun p => (p.1, r + sgn * w p.1 * p.2)
        invFun := fun p => (p.1, (p.2 - r) / (sgn * w p.1))
        left_inv := fun p => Prod.ext rfl (by simp [mul_div_cancel_left₀ _ (hne p.1)])
        right_inv := fun p => Prod.ext rfl (by simp [mul_div_cancel₀ _ (hne p.1)])
        continuous_toFun := continuous_fst.prodMk (continuous_const.add
          ((continuous_const.mul (hwc.comp continuous_fst)).mul continuous_snd))
        continuous_invFun := continuous_fst.prodMk ((continuous_snd.sub continuous_const).div
          (continuous_const.mul (hwc.comp continuous_fst)) fun p => hne p.1) }
    refine IsOpenEmbedding.of_comp _ (IsOpenEmbedding.id.prodMap
      isOpen_Ioo.isOpenEmbedding_subtypeVal) ?_
    exact Φ.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  let e : B × Ioo (-1 : ℝ) 1 → M := D.slab ∘ Prod.map base id ∘ σ'
  have he : IsOpenEmbedding e :=
    D.isOpenEmbedding.comp ((hbase.prodMap IsOpenEmbedding.id).comp hσ')
  have hlev : ∀ p, D.level (e p) = r + sgn * w p.1 * p.2 := fun p => D.level_slab _
  have h0 : ∀ p, e p ∈ D.levelSurface r ↔ (p.2 : ℝ) = 0 := fun p => by
    rw [D.mem_levelSurface_iff, and_iff_right (show e p ∈ range D.slab from mem_range_self _), hlev,
      add_eq_left,
      mul_eq_zero, or_iff_right (hne p.1)]
  set Ω : Set M := A.map '' {p | p.2.1 ≠ 1 ∧ |(p.2.2 : ℝ)| < A.height (p.1, p.2.1)}
  have hinner : IsOpen {p : Circle × I × Ioo (-1 : ℝ) 1 |
      |(p.2.2 : ℝ)| < A.height (p.1, p.2.1)} :=
    isOpen_lt (by fun_prop) (A.continuous_height.comp (by fun_prop))
  have hΩ : IsOpen Ω := by
    obtain ⟨V, hV, hVe⟩ := A.isEmbedding.isOpen_iff.1 hinner
    convert A.isOpen_image.inter hV using 1
    ext x
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨p, h1, rfl⟩, hVe.ge h2⟩
    · rintro ⟨⟨p, h1, rfl⟩, hx⟩
      exact ⟨p, ⟨h1, hVe.le hx⟩, rfl⟩
  -- the union with the two surfaces is closed, as it contains the edge of the slab
  set K : Set M := A.map '' {p | |(p.2.2 : ℝ)| ≤ A.height (p.1, p.2.1)}
  have hK : IsClosed K := by
    let cl : Circle × I × Icc (-(3 / 4) : ℝ) (3 / 4) → Circle × I × Ioo (-1 : ℝ) 1 := fun p =>
      (p.1, p.2.1, ⟨p.2.2, by linarith [p.2.2.2.1], by linarith [p.2.2.2.2]⟩)
    have hclc : Continuous cl := by fun_prop
    have hcpt : IsCompact (range cl) := isCompact_range hclc
    have hsub : {p : Circle × I × Ioo (-1 : ℝ) 1 | |(p.2.2 : ℝ)| ≤ A.height (p.1, p.2.1)} ⊆
        range cl := fun p (hp : |(p.2.2 : ℝ)| ≤ _) =>
      ⟨(p.1, p.2.1, ⟨p.2.2, abs_le.1 (hp.trans (A.height_mem _).2)⟩), rfl⟩
    exact ((hcpt.of_isClosed_subset (isClosed_le (by fun_prop)
      (A.continuous_height.comp (by fun_prop))) hsub).image A.isEmbedding.continuous).isClosed
  have hTc := A.isClosed_surgered hcl
  have hun : D.levelSurface r ∪ A.surgered ∪ Ω = D.levelSurface r ∪ A.surgered ∪ K := by
    refine Subset.antisymm (union_subset_union_right _ (image_mono fun p hp => le_of_lt hp.2))
      (union_subset subset_union_left ?_)
    rintro _ ⟨⟨u, s, t⟩, ht, rfl⟩
    by_cases hs : s = 1
    · exact .inl (.inl ((A.mem_iff _).2 hs))
    rcases (show |(t : ℝ)| ≤ A.height (u, s) from ht).lt_or_eq with ht | ht
    · exact .inr ⟨_, ⟨hs, ht⟩, rfl⟩
    · refine .inl (.inr (.inr ⟨(decide (0 ≤ (t : ℝ)), u, s), congrArg A.map (Prod.ext rfl
        (Prod.ext rfl (Subtype.ext ?_)))⟩))
      show (bif decide (0 ≤ (t : ℝ)) then A.height (u, s) else -A.height (u, s)) = (t : ℝ)
      rw [← ht]
      rcases le_or_gt 0 (t : ℝ) with h | h
      · simp [h, abs_of_nonneg h]
      · simp [h.not_ge, abs_of_neg h]
  refine NormalSurfaces.Haken.Hierarchy.exists_lift_compl_of_slab f hcl hθ hθf he h0 ?_ hΩ
    (disjoint_left.2 ?_) ?_ fun p hp => ?_
  · rintro x ⟨hx, hxT⟩
    obtain ⟨⟨u, s, t⟩, ⟨hs : s = 1, ht⟩, rfl⟩ : x ∈ A.band (3 / 4) :=
      by_contra fun h => hxT (.inl ⟨hx, h⟩)
    subst hs
    let b : B := (u, ⟨t, abs_lt.1 ht⟩)
    refine ⟨(b, ⟨0, by norm_num⟩), ?_⟩
    show D.slab (base b, ⟨r + sgn * w b * 0, _⟩) = A.map (u, 1, t)
    simp only [mul_zero, add_zero]
    exact hfoot b
  · rintro _ ⟨p, ⟨hp, -⟩, rfl⟩ h
    exact hp ((A.mem_iff p).1 h)
  · rw [sdiff_eq, ← compl_union, hun]
    exact ((hcl.union hTc).union hK).isOpen_compl
  · have hz : e p ∈ W := (hwC p.1 _ (hlt p.1 p.2)).2 _
    obtain ⟨h1, h2⟩ := hside _ hz
    rw [h2, hlev]
    have hk : |r + sgn * w p.1 * p.2| = |r| + w p.1 * p.2 := by
      have hb := (hwC p.1 _ (hlt p.1 p.2)).1
      rw [abs_mul, abs_mul, habs, one_mul, ← abs_mul, abs_lt] at hb
      have heq : sgn * (r + sgn * w p.1 * p.2) = |r| + w p.1 * p.2 := by
        linear_combination hsgn.2 + (w p.1 * (p.2 : ℝ)) * hsgn.1
      calc |r + sgn * w p.1 * p.2| = |sgn * (r + sgn * w p.1 * p.2)| := by
            rw [abs_mul, habs, one_mul]
        _ = |r| + w p.1 * p.2 := by rw [heq, abs_of_pos (by linarith)]
    rw [hk, lt_add_iff_pos_right, mul_pos_iff_of_pos_left (hwpos p.1)]

end Canon.CutFrame

end
