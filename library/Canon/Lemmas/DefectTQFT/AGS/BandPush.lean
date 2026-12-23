import Canon.Lemmas.DefectTQFT.AGS.BandLoops
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Paths and pushes in an annulus without a point

An open annulus `Φ : Circle × ℝ → M` in a Hausdorff space lets one push `M` along the heights by
any function of the height that vanishes outside a compact interval.  Paths of the annulus less
`Φ (1, 1)` are given by their lifts to the plane; two lifts in the strip `[0, 2π] × ℝ` with the
same ends are joined by the straight homotopy unless they meet a common side of the strip at
different points.

## Main definitions

* `DefectTQFT.AGS.bandPush`: the push.
* `DefectTQFT.AGS.bandPlane`: the map of the punctured plane to the punctured surface.

## Main results

* `DefectTQFT.AGS.continuous_bandPush`
* `DefectTQFT.AGS.homotopic_bandPlane_of_strip`
* `DefectTQFT.AGS.exists_map_eq_of_homotopy`: a homotopy that retracts a set onto another carries
  its loops into the group of the other, up to one change of base point.
-/

open Function Set Topology
open scoped unitInterval Real

noncomputable section

namespace DefectTQFT.AGS

variable {M : Type*} [TopologicalSpace M] {Φ : Circle × ℝ → M}

/-- The push of a space along the heights of an annulus in it, by `s` times `φ`. -/
def bandPush (Φ : Circle × ℝ → M) (φ : ℝ → ℝ) (s : ℝ) : M → M :=
  Function.extend Φ (fun p => Φ (p.1, p.2 + s * φ p.2)) id

omit [TopologicalSpace M] in
/-- The push in the annulus. -/
theorem bandPush_apply (hi : Injective Φ) (φ : ℝ → ℝ) (s : ℝ) (p : Circle × ℝ) :
    bandPush Φ φ s (Φ p) = Φ (p.1, p.2 + s * φ p.2) :=
  hi.extend_apply _ _ p

omit [TopologicalSpace M] in
/-- Outside the annulus the push is the identity. -/
theorem bandPush_of_notMem (φ : ℝ → ℝ) (s : ℝ) {x : M} (hx : x ∉ range Φ) :
    bandPush Φ φ s x = x :=
  Function.extend_apply' _ _ _ hx

omit [TopologicalSpace M] in
/-- At time zero the push is the identity. -/
theorem bandPush_zero (hi : Injective Φ) (φ : ℝ → ℝ) (x : M) : bandPush Φ φ 0 x = x := by
  by_cases hx : x ∈ range Φ
  · obtain ⟨p, rfl⟩ := hx
    simp [bandPush_apply hi]
  · exact bandPush_of_notMem φ 0 hx

/-- The push is continuous if the function of the height vanishes outside a compact interval. -/
theorem continuous_bandPush [T2Space M] (hΦ : IsOpenEmbedding Φ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {a b : ℝ} (h0 : ∀ t, t ∉ Icc a b → φ t = 0) :
    Continuous fun p : ℝ × M => bandPush Φ φ p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
  by_cases hx : x ∈ range Φ
  · obtain ⟨q, rfl⟩ := hx
    have he : IsOpenEmbedding (Prod.map id Φ : ℝ × (Circle × ℝ) → ℝ × M) :=
      IsOpenEmbedding.id.prodMap hΦ
    refine (he.continuousAt_iff (x := (s, q))).1 ?_
    refine Continuous.continuousAt ?_
    have : ((fun p : ℝ × M => bandPush Φ φ p.1 p.2) ∘ Prod.map id Φ) =
        fun p : ℝ × (Circle × ℝ) => Φ (p.2.1, p.2.2 + p.1 * φ p.2.2) :=
      funext fun p => bandPush_apply hΦ.injective φ p.1 p.2
    rw [this]
    exact hΦ.continuous.comp (by fun_prop)
  · have hK : IsClosed (Φ '' (univ ×ˢ Icc a b)) :=
      ((isCompact_univ.prod isCompact_Icc).image hΦ.continuous).isClosed
    refine continuous_snd.continuousAt.congr ?_
    filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
      fun h => hx (image_subset_range _ _ h)] with p hp
    by_cases h : p.2 ∈ range Φ
    · obtain ⟨q, hq⟩ := h
      have hq' : q.2 ∉ Icc a b := fun h => hp ⟨q, ⟨trivial, h⟩, hq⟩
      simp [← hq, bandPush_apply hΦ.injective, h0 _ hq']
    · exact (bandPush_of_notMem φ p.1 h).symm

/-! ### Lifts to the plane -/

/-- A point of the plane over `(1, 1)`. -/
def IsOverPuncture (u : ℝ × ℝ) : Prop := ((Circle.exp u.1, u.2) : Circle × ℝ) = (1, 1)

/-- In the strip `[0, 2π] × ℝ` the points over `(1, 1)` lie on the sides. -/
theorem IsOverPuncture.fst_eq {u : ℝ × ℝ} (h : IsOverPuncture u) (hu : u.1 ∈ Icc 0 (2 * π)) :
    u.1 = 0 ∨ u.1 = 2 * π := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst h : Circle.exp u.1 = 1)
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have h0 : (0 : ℤ) ≤ m := by
    by_contra hneg
    have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    nlinarith [hu.1]
  have h1 : m ≤ 1 := by
    by_contra hbig
    have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : (2 : ℤ) ≤ m)
    nlinarith [hu.2]
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp [hm]

/-- Two points of the strip whose segment meets a point over `(1, 1)` away from its ends lie on
one side. -/
theorem fst_eq_of_isOverPuncture {u v : ℝ × ℝ} (hu : u.1 ∈ Icc 0 (2 * π))
    (hv : v.1 ∈ Icc 0 (2 * π)) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (h : IsOverPuncture ((1 - s) • u + s • v)) :
    (u.1 = 0 ∧ v.1 = 0) ∨ (u.1 = 2 * π ∧ v.1 = 2 * π) := by
  have hs' : 0 < 1 - s := sub_pos.2 hs.2
  have hx : ((1 - s) • u + s • v).1 = (1 - s) * u.1 + s * v.1 := rfl
  have hmem : ((1 - s) • u + s • v).1 ∈ Icc 0 (2 * π) := by
    rw [hx]
    constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2, hs.1]
  rcases h.fst_eq hmem with h0 | h1
  · rw [hx] at h0
    left
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg hs'.le hu.1)
      (mul_nonneg hs.1.le hv.1)).1 h0
    exact ⟨(mul_eq_zero.1 h₁).resolve_left hs'.ne', (mul_eq_zero.1 h₂).resolve_left hs.1.ne'⟩
  · rw [hx] at h1
    right
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg hs'.le (sub_nonneg.2 hu.2))
      (mul_nonneg hs.1.le (sub_nonneg.2 hv.2))).1 (by linarith)
    exact ⟨(sub_eq_zero.1 ((mul_eq_zero.1 h₁).resolve_left hs'.ne')).symm,
      (sub_eq_zero.1 ((mul_eq_zero.1 h₂).resolve_left hs.1.ne')).symm⟩

variable (hc : Continuous Φ) (hi : Injective Φ)

/-- The plane less the points over `(1, 1)`, mapped to the punctured space. -/
def bandPlane : C({u : ℝ × ℝ // ¬ IsOverPuncture u}, ↥({Φ (1, 1)}ᶜ : Set M)) where
  toFun u := ⟨Φ (Circle.exp u.1.1, u.1.2), fun h => u.2 (hi h)⟩
  continuous_toFun := by fun_prop

include hc hi in
/-- Two paths with lifts to the strip, the lifts having equal ends and equal values whenever
they are on one side of the strip together, are homotopic in the punctured space. -/
theorem homotopic_bandPlane_of_strip {x y : ↥({Φ (1, 1)}ᶜ : Set M)} {p q : Path x y} {u v : ℝ × ℝ}
    (P Q : Path u v) (hp : ∀ t, (p t : M) = Φ (Circle.exp (P t).1, (P t).2))
    (hq : ∀ t, (q t : M) = Φ (Circle.exp (Q t).1, (Q t).2))
    (hP : ∀ t, (P t).1 ∈ Icc 0 (2 * π)) (hQ : ∀ t, (Q t).1 ∈ Icc 0 (2 * π))
    (hside : ∀ t, ((P t).1 = 0 ∧ (Q t).1 = 0) ∨ ((P t).1 = 2 * π ∧ (Q t).1 = 2 * π) →
      P t = Q t) : p.Homotopic q := by
  have hPo : ∀ t, ¬ IsOverPuncture (P t) := fun t h =>
    (p t).2 ((hp t).trans (congrArg Φ h))
  have hQo : ∀ t, ¬ IsOverPuncture (Q t) := fun t h =>
    (q t).2 ((hq t).trans (congrArg Φ h))
  have hmem : ∀ s t : I, ¬ IsOverPuncture ((1 - (s : ℝ)) • P t + (s : ℝ) • Q t) := by
    intro s t h
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · exact hPo t (by simpa [← h0] using h)
    rcases eq_or_lt_of_le s.2.2 with h1 | h1
    · exact hQo t (by simpa [h1] using h)
    · have e := hside t (fst_eq_of_isOverPuncture (hP t) (hQ t) ⟨h0, h1⟩ h)
      exact hPo t (by simpa [← e, ← add_smul] using h)
  have hu : ¬ IsOverPuncture u := by simpa using hPo 0
  have hv : ¬ IsOverPuncture v := by simpa using hPo 1
  refine Path.Homotopic.of_forall_eq (p' := (P.subtypeMk hPo).map (bandPlane hc hi).continuous)
    (q' := (Q.subtypeMk hQo).map (bandPlane hc hi).continuous)
    (fun t => Subtype.ext ((hp t).trans rfl)) (fun t => Subtype.ext ((hq t).trans rfl)) ?_
  refine Path.Homotopic.map ⟨{
    toFun := fun st => (⟨_, hmem st.1 st.2⟩ : {u : ℝ × ℝ // ¬ IsOverPuncture u})
    continuous_toFun := by fun_prop
    map_zero_left := fun t => Subtype.ext (by simp; rfl)
    map_one_left := fun t => Subtype.ext (by simp; rfl)
    prop' := ?_ }⟩ (bandPlane hc hi)
  rintro s t (rfl | rfl) <;> refine Subtype.ext ?_ <;>
    simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap,
      Path.source, Path.target, ← add_smul, sub_add_cancel, one_smul]

omit [TopologicalSpace M] in
/-- Composites of lifts lift composites. -/
theorem trans_apply_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b c : X}
    {u v w : Y} (f : X → M) (F : Y → M) {p : Path a b} {q : Path b c} {P : Path u v}
    {Q : Path v w} (hp : ∀ t, f (p t) = F (P t)) (hq : ∀ t, f (q t) = F (Q t)) (t : I) :
    f ((p.trans q) t) = F ((P.trans Q) t) := by
  simp only [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

/-! ### Retractions -/

/-- If the inclusion `f` of a set is homotopic to a map through `j`, every class of the image of
`f` at a point is, after one change of base point, in the image of `j`. -/
theorem exists_map_eq_of_homotopy {S Z Y : Type*} [TopologicalSpace S] [TopologicalSpace Z]
    [TopologicalSpace Y] {f : C(S, Y)} {j : C(Z, Y)} {r : C(S, Z)} (H : f.Homotopy (j.comp r))
    {z : Z} {s : S} (p : Path z (r s)) (g : FundamentalGroup S s) :
    ∃ g' : FundamentalGroup Z z, FundamentalGroup.map f s g =
      FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((p.map j.continuous).trans (H.evalAt s).symm) (FundamentalGroup.map j z g') := by
  obtain ⟨g', hg'⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).surjective
    (FundamentalGroup.map r s g)
  refine ⟨g', ?_⟩
  have h := FundamentalGroup.map_eq_mulEquivOfPath_evalAt H s g
  rw [FundamentalGroup.map_comp_apply, ← hg',
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath] at h
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  exact ((congrArg _ h).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply _ _)).symm

end DefectTQFT.AGS
