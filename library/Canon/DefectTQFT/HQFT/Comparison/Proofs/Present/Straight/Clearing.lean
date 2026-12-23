/-
Clearing a slab about boxes of finitely many curves.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.BoxesBall
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Moved
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Clearing a slab about boxes

Boxes stand side by side along the first axis, with the same sections, and a compact set misses
them and a line parallel to that axis inside the section.  A diffeomorphism of space of compact
support, which rests near the boxes, pushes the set out of a slab about them: backwards it squeezes
the slab onto thin tubes about the line, away from the boxes, and onto thin neighbourhoods of the
boxes.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_notMem_image_curves`: a line off finitely many curves.
* `FieldTheoryResults.SurgeryHQFT.exists_slab_clearing`: the diffeomorphism.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Finitely many continuously differentiable compact curves leave a point free in every nonempty
open subset of the plane. -/
theorem exists_notMem_image_curves {κ : Type*} [Finite κ] {f : κ → ℝ → ℝ × ℝ} {a b : κ → ℝ}
    (hf : ∀ j, ContDiffOn ℝ 1 (f j) (Icc (a j) (b j))) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hne : V.Nonempty) : ∃ y ∈ V, ∀ j, y ∉ f j '' Icc (a j) (b j) := by
  have hd : ∀ j, Dense (f j '' Icc (a j) (b j))ᶜ := fun j =>
    (hf j).dense_compl_image_of_dimH_lt_finrank (convex_Icc _ _) Subset.rfl <|
      (dimH_mono (subset_univ _)).trans_lt <| by
        rw [Real.dimH_univ, show Module.finrank ℝ (ℝ × ℝ) = 2 by simp]
        norm_num
  obtain ⟨y, hyV, hy⟩ := (dense_iInter_of_isOpen (fun j =>
    ((isCompact_Icc.image_of_continuousOn (hf j).continuousOn).isClosed.isOpen_compl)) hd
      ).inter_open_nonempty V hV hne
  exact ⟨y, hyV, fun j => mem_iInter.1 hy j⟩

/-- An increasing smooth function of the line which rests on an interval about `0` and grows
slowly outside a slightly wider one. -/
theorem exists_clearingClamp {a a' ε : ℝ} (ha : 0 ≤ a) (haa' : a < a') (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ (∀ v, 0 < deriv A v) ∧ (∀ v, |v| ≤ a → A v = v) ∧
      ∀ v, |A v| ≤ a' + ε * |v| := by
  obtain ⟨φ, hφ, hφd, hφl, hφr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le haa'
    (f₀ := id) (f₁ := fun t => a' + ε * (t - a')) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) contDiff_id.contDiffOn (by fun_prop) (fun t _ => by simp)
    (fun t _ => by simpa using hε) fun t ht => by
      show t ≤ a' + ε * (t - a')
      nlinarith [ht.2]
  have hm : StrictMono φ := strictMono_of_deriv_pos hφd
  have hbound : ∀ u, 0 ≤ u → 0 ≤ φ u ∧ φ u ≤ a' + ε * u := fun u hu => by
    refine ⟨(hφl 0 ha).ge.trans (hm.monotone hu), ?_⟩
    rcases le_total a' u with h | h
    · rw [hφr u h]
      nlinarith
    · refine (hm.monotone h).trans ?_
      rw [hφr a' le_rfl, sub_self, mul_zero, add_zero]
      nlinarith
  refine ⟨fun v => φ (-φ (-v)), hφ.comp (hφ.comp contDiff_neg).neg, fun v => ?_, fun v hv => ?_,
    fun v => ?_⟩
  · have h1 := ((hφ.differentiable (by simp) (-v)).hasDerivAt.comp v (hasDerivAt_neg v)).neg
    have h2 : HasDerivAt (fun v => φ (-φ (-v))) _ v :=
      (hφ.differentiable (by simp) (-φ (-v))).hasDerivAt.comp v h1
    rw [h2.deriv]
    have := hφd (-v)
    have := hφd (-φ (-v))
    simp only [mul_neg, mul_one, neg_neg]
    positivity
  · obtain ⟨h1, h2⟩ := abs_le.1 hv
    show φ (-φ (-v)) = v
    rw [hφl (-v) (by linarith), id, neg_neg, hφl v h2, id]
  · show |φ (-φ (-v))| ≤ a' + ε * |v|
    rcases le_total 0 v with h | h
    · rw [hφl (-v) (by linarith), id, neg_neg, abs_of_nonneg h, abs_of_nonneg (hbound v h).1]
      exact (hbound v h).2
    · obtain ⟨h1, h2⟩ := hbound (-v) (neg_nonneg.2 h)
      rw [hφl (-φ (-v)) (by linarith), id, abs_neg, abs_of_nonneg h1, abs_of_nonpos h]
      exact h2

/-- A weight along the line which is `1` near finitely many intervals and `0` away from them. -/
theorem exists_footprintWeight {ι : Type*} [Finite ι] (lo hi : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ s, 0 ≤ w s ∧ w s ≤ 1) ∧
      (∀ c, ∀ s ∈ Icc (lo c - δ / 2) (hi c + δ / 2), w s = 1) ∧
      ∀ s, w s ≠ 0 → ∃ c, s ∈ Icc (lo c - δ) (hi c + δ) := by
  classical
  cases nonempty_fintype ι
  set β : ι → ℝ → ℝ := fun c s =>
    MonotoneInterpolation.switch (lo c - δ) (lo c - δ / 2) s *
      (1 - MonotoneInterpolation.switch (hi c + δ / 2) (hi c + δ) s)
  have hβ0 : ∀ c s, 0 ≤ β c s ∧ β c s ≤ 1 := fun c s =>
    ⟨mul_nonneg (MonotoneInterpolation.switch_nonneg ..)
      (sub_nonneg.2 (MonotoneInterpolation.switch_le_one ..)),
      mul_le_one₀ (MonotoneInterpolation.switch_le_one ..)
        (sub_nonneg.2 (MonotoneInterpolation.switch_le_one ..))
        (sub_le_self _ (MonotoneInterpolation.switch_nonneg ..))⟩
  refine ⟨fun s => 1 - ∏ c, (1 - β c s), ?_, fun s => ?_, fun c s hs => ?_, fun s hs => ?_⟩
  · exact contDiff_const.sub (contDiff_prod fun c _ => contDiff_const.sub
      ((MonotoneInterpolation.contDiff_switch _ _).mul
        (contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _))))
  · exact ⟨sub_nonneg.2 (Finset.prod_le_one (fun c _ => sub_nonneg.2 (hβ0 c s).2)
      fun c _ => sub_le_self _ (hβ0 c s).1),
      sub_le_self _ (Finset.prod_nonneg fun c _ => sub_nonneg.2 (hβ0 c s).2)⟩
  · have h1 : β c s = 1 := by
      simp [β, MonotoneInterpolation.switch_of_ge (show lo c - δ < lo c - δ / 2 by linarith) hs.1,
        MonotoneInterpolation.switch_of_le (show hi c + δ / 2 < hi c + δ by linarith) hs.2]
    show 1 - ∏ d, (1 - β d s) = 1
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (by rw [h1, sub_self]), sub_zero]
  · by_contra hne
    simp only [not_exists, mem_Icc, not_and_or, not_le] at hne
    refine hs (sub_eq_zero.2 (Finset.prod_eq_one fun c _ => ?_).symm)
    rcases hne c with h | h
    · simp [β, MonotoneInterpolation.switch_of_le (show lo c - δ < lo c - δ / 2 by linarith) h.le]
    · simp [β, MonotoneInterpolation.switch_of_ge (show hi c + δ / 2 < hi c + δ by linarith) h.le]

/-- The squeeze of space towards the line through `(·, y)` outside the weight, and towards the
boxes across the third axis inside it. -/
def clearingMap (w A : ℝ → ℝ) (ε : ℝ) (y : ℝ × ℝ) (x : E3) : E3 :=
  !₂[x 0, w (x 0) * x 1 + (1 - w (x 0)) * (y.1 + ε * x 1),
    w (x 0) * A (x 2) + (1 - w (x 0)) * (y.2 + ε * x 2)]

/-- The squeeze is an embedding of space with positive Jacobian. -/
theorem clearingMap_facts {w A : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw01 : ∀ s, 0 ≤ w s ∧ w s ≤ 1)
    (hA : ContDiff ℝ ∞ A) (hA' : ∀ v, 0 < deriv A v) {ε : ℝ} (hε : 0 < ε) (y : ℝ × ℝ) :
    ContDiff ℝ ∞ (clearingMap w A ε y) ∧ Injective (clearingMap w A ε y) ∧
      ∀ x, 0 < (fderiv ℝ (clearingMap w A ε y) x).det := by
  have hpos : ∀ {a : ℝ}, 0 < a → ∀ s, 0 < w s * a + (1 - w s) * ε := fun {a} ha s => by
    rcases (hw01 s).1.eq_or_lt with e | e
    · rw [← e]
      simpa using hε
    · nlinarith [(hw01 s).2, mul_pos e ha]
  have hc : ∀ s v, HasDerivAt (fun v => w s * A v + (1 - w s) * (y.2 + ε * v))
      (w s * deriv A v + (1 - w s) * ε) v := fun s v => by
    simpa using ((hA.differentiable (by simp) v).hasDerivAt.const_mul (w s)).fun_add
      ((((hasDerivAt_id v).const_mul ε).const_add y.2).const_mul (1 - w s))
  have hsm : ContDiff ℝ ∞ (clearingMap w A ε y) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [clearingMap] <;> fun_prop
  refine ⟨hsm, fun p q e => ?_, fun x => ?_⟩
  · have e₀ : p 0 = q 0 := by simpa [clearingMap] using congrArg (fun z : E3 => z 0) e
    have e₁ := congrArg (fun z : E3 => z 1) e
    have e₂ := congrArg (fun z : E3 => z 2) e
    simp [clearingMap, e₀] at e₁ e₂
    have f₁ : p 1 = q 1 := by
      have := hpos one_pos (q 0)
      nlinarith
    have f₂ : p 2 = q 2 := (strictMono_of_deriv_pos fun v => by
      rw [(hc (q 0) v).deriv]
      exact hpos (hA' v) (q 0)).injective e₂
    ext i
    fin_cases i <;> assumption
  set L := fderiv ℝ (clearingMap w A ε y) x
  have hline : ∀ (j i : Fin 3) (d : ℝ),
      HasDerivAt (fun t : ℝ => clearingMap w A ε y (x + t • EuclideanSpace.single j (1 : ℝ)) i) d 0
        → L (EuclideanSpace.single j (1 : ℝ)) i = d := fun j i d h => by
    have h' : HasDerivAt
        (fun t : ℝ => clearingMap w A ε y (x + t • EuclideanSpace.single j (1 : ℝ)) i)
        (L (EuclideanSpace.single j (1 : ℝ)) i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
        ((hsm.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _)
    exact h'.unique h
  have h00 : L (EuclideanSpace.single 0 (1 : ℝ)) 0 = 1 := hline 0 0 1 (by
    simpa [clearingMap] using (hasDerivAt_id (0 : ℝ)).const_add (x 0))
  have h10 : L (EuclideanSpace.single 1 (1 : ℝ)) 0 = 0 := hline 1 0 0 (by
    simpa [clearingMap] using hasDerivAt_const (0 : ℝ) (x 0))
  have h20 : L (EuclideanSpace.single 2 (1 : ℝ)) 0 = 0 := hline 2 0 0 (by
    simpa [clearingMap] using hasDerivAt_const (0 : ℝ) (x 0))
  have h21 : L (EuclideanSpace.single 2 (1 : ℝ)) 1 = 0 := hline 2 1 0 (by
    simpa [clearingMap] using
      hasDerivAt_const (0 : ℝ) (w (x 0) * x 1 + (1 - w (x 0)) * (y.1 + ε * x 1)))
  have h11 : L (EuclideanSpace.single 1 (1 : ℝ)) 1 = w (x 0) * 1 + (1 - w (x 0)) * ε :=
    hline 1 1 _ (by
    simpa [clearingMap] using
      (((hasDerivAt_id (0 : ℝ)).const_add (x 1)).const_mul (w (x 0))).fun_add
      (((((hasDerivAt_id (0 : ℝ)).const_add (x 1)).const_mul ε).const_add y.1).const_mul
        (1 - w (x 0))))
  have h22 : L (EuclideanSpace.single 2 (1 : ℝ)) 2 =
      w (x 0) * deriv A (x 2) + (1 - w (x 0)) * ε := hline 2 2 _ (by
    have h := (hc (x 0) (x 2 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 2))
    simpa [clearingMap, comp_def] using h)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, h00, h10, h20, h21, h11, h22]
  have := mul_pos (hpos one_pos (x 0)) (hpos (hA' (x 2)) (x 0))
  linarith

/-- **Clearing a slab.**  A compact set that misses boxes side by side and a line through their
sections is pushed off a slab about them by a diffeomorphism of compact support that rests near
the boxes and, backwards, keeps the first coordinate in the slab, and the second one at the
boxes. -/
theorem exists_slab_clearing {ι : Type*} [Finite ι] (lo hi : ι → ℝ) {b h : ℝ} (hb : 0 ≤ b)
    (hh : 0 ≤ h) {K : Set E3} (hK : IsCompact K)
    (hKbox : ∀ c, ∀ x ∈ K, x 0 ∈ Icc (lo c) (hi c) → |x 1| ≤ b → h < |x 2|) {y : ℝ × ℝ}
    (hy₁ : |y.1| ≤ b) (hy₂ : |y.2| ≤ h) (hyK : ∀ x ∈ K, (x 1, x 2) ≠ y) (A B H : ℝ) :
    ∃ δ > 0, ∃ (ψ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (Kψ : Set E3), IsCompact Kψ ∧
      (∀ x, x ∉ Kψ → ψ x = x) ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) ψ ∧
      (∃ N : Set E3, IsOpen N ∧
        (∀ c x, x 0 ∈ Icc (lo c) (hi c) → |x 1| ≤ b → |x 2| ≤ h → x ∈ N) ∧ EqOn ψ id N) ∧
      ∀ p : E3, p 0 ∈ Icc A B → |p 1| ≤ b + δ → |p 2| ≤ H →
        ψ.symm p ∉ K ∧ ψ.symm p 0 = p 0 ∧
          ∀ c, p 0 ∈ Icc (lo c) (hi c) → ψ.symm p 1 = p 1 := by
  -- the room about the line and about the boxes
  obtain ⟨r, hr, hrK⟩ := hK.exists_forall_le' (f := fun x : E3 => max |x 1 - y.1| |x 2 - y.2|)
    (by fun_prop) (a := 0) fun x hx => by
      rcases not_and_or.1 (fun h => hyK x hx (Prod.ext h.1 h.2)) with h | h
      · exact lt_max_of_lt_left (abs_pos.2 (sub_ne_zero.2 h))
      · exact lt_max_of_lt_right (abs_pos.2 (sub_ne_zero.2 h))
  have hroom : ∀ c, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, x 0 ∈ Icc (lo c - δ) (hi c + δ) →
      |x 1| ≤ b + δ → h + δ < |x 2| := fun c => by
    obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (f := fun x : E3 =>
      max (max (lo c - x 0) (x 0 - hi c)) (max (|x 1| - b) (|x 2| - h))) (by fun_prop) (a := 0)
      fun x hx => by
        by_contra hle
        simp only [not_lt, max_le_iff, sub_nonpos] at hle
        exact absurd (hKbox c x hx ⟨hle.1.1, hle.1.2⟩ hle.2.1) hle.2.2.not_gt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hm)] with δ hδ x hx h₀ h₁
    by_contra hle
    have := hmK x hx
    simp only [le_max_iff] at this
    rcases this with (h' | h') | h' | h' <;> linarith [h₀.1, h₀.2]
  obtain ⟨δ, hroom, hδ : 0 < δ⟩ :=
    ((eventually_all.2 hroom).and self_mem_nhdsWithin).exists
  set s := b + δ + |H| + 1
  have hs : 0 < s := by positivity
  set ε := min 1 (min δ r / (4 * s))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hεs : ε * (4 * s) ≤ min δ r := by
    have := min_le_right 1 (min δ r / (4 * s))
    rwa [le_div_iff₀ (by positivity)] at this
  have hsmall : ∀ v, |v| ≤ b + δ ∨ |v| ≤ H → ε * |v| ≤ δ / 4 ∧ ε * |v| < r := fun v hv => by
    have hvs : |v| ≤ s := by
      rcases hv with hv | hv
      · linarith [abs_nonneg H]
      · linarith [le_abs_self H]
    have := mul_le_mul_of_nonneg_left hvs hε.le
    have := min_le_left δ r
    have := min_le_right δ r
    have := mul_pos hε hs
    constructor <;> linarith
  -- the squeeze and the ball where it is copied
  obtain ⟨w, hw, hw01, hw1, hw0⟩ := exists_footprintWeight lo hi hδ
  obtain ⟨Φ, hΦ, hΦd, hΦid, hΦle⟩ := exists_clearingClamp (a := h + δ / 2) (a' := h + 3 * δ / 4)
    (by linarith) (by linarith) hε (min_le_left _ _)
  set G := clearingMap w Φ ε y
  obtain ⟨hG, hGi, hGd⟩ := clearingMap_facts hw hw01 hΦ hΦd hε y
  set S : Set E3 := (⋃ c, {x : E3 | ∀ i, x i ∈ Icc (![lo c - δ, -(b + δ), -(h + δ)] i)
      (![hi c + δ, b + δ, h + δ] i)}) ∪
    {x : E3 | ∀ i, x i ∈ Icc (![A, -(b + δ), -H] i) (![B, b + δ, H] i)}
  obtain ⟨R, hR⟩ := ((isCompact_iUnion fun c => FurtherProofs.SurgeryHQFT.isCompact_box _ _).union
    (FurtherProofs.SurgeryHQFT.isCompact_box _ _) : IsCompact S).isBounded.subset_closedBall 0
  obtain ⟨D, KD, hKD, hDK, hDo, hDG⟩ := exists_compactlySupported_eqOn hG hGi hGd R
  refine ⟨δ, hδ, D.symm, KD, hKD, fun x hx => ?_, ?_, ⟨{x | ∃ c, (lo c - δ / 2 < x 0 ∧
    x 0 < hi c + δ / 2) ∧ |x 1| < b + δ ∧ |x 2| < h + δ / 2}, ?_, fun c x h₀ h₁ h₂ =>
      ⟨c, ⟨by linarith [h₀.1], by linarith [h₀.2]⟩, by linarith, by linarith⟩,
    fun x hx => ?_⟩, fun p h₀ h₁ h₂ => ?_⟩
  · nth_rewrite 1 [← hDK x hx]
    exact D.symm_apply_apply x
  · exact hDo.of_inverse D.apply_symm_apply (D.contMDiff.mdifferentiable (by simp))
      (D.symm.contMDiff.mdifferentiable (by simp))
  · rw [ofPred_exists]
    have hp : ∀ i : Fin 3, Continuous fun x : E3 => x i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact isOpen_iUnion fun c => ((isOpen_lt continuous_const (hp 0)).inter
      (isOpen_lt (hp 0) continuous_const)).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter (isOpen_lt (hp 2).abs continuous_const))
  · obtain ⟨c, ⟨h₀, h₀'⟩, h₁, h₂⟩ := hx
    have hxS : x ∈ S := Or.inl (mem_iUnion.2 ⟨c, fun i => by
      have k₁ := abs_lt.1 h₁
      have k₂ := abs_lt.1 h₂
      fin_cases i <;> simp <;> constructor <;> linarith⟩)
    have hGx : G x = x := by
      ext i
      fin_cases i <;> simp [G, clearingMap, hw1 c (x 0) ⟨h₀.le, h₀'.le⟩, hΦid (x 2) h₂.le]
    show D.symm x = x
    nth_rewrite 1 [← hGx, ← show D x = G x from hDG (hR hxS)]
    exact D.symm_apply_apply x
  have hpS : p ∈ S := Or.inr fun i => by
    have k₁ := abs_le.1 h₁
    have k₂ := abs_le.1 h₂
    fin_cases i <;> simp <;> constructor <;> linarith [h₀.1, h₀.2]
  rw [show D.symm.symm p = G p from hDG (hR hpS)]
  have g₀ : G p 0 = p 0 := by simp [G, clearingMap]
  have g₁ : G p 1 = w (p 0) * p 1 + (1 - w (p 0)) * (y.1 + ε * p 1) := by simp [G, clearingMap]
  have g₂ : G p 2 = w (p 0) * Φ (p 2) + (1 - w (p 0)) * (y.2 + ε * p 2) := by simp [G, clearingMap]
  refine ⟨fun hpK => ?_, g₀, fun c hc => by
    rw [g₁, hw1 c (p 0) ⟨by linarith [hc.1], by linarith [hc.2]⟩]
    ring⟩
  obtain ⟨a₁, b₁⟩ := hsmall (p 1) (Or.inl h₁)
  obtain ⟨a₂, b₂⟩ := hsmall (p 2) (Or.inr h₂)
  rw [← abs_of_pos hε, ← abs_mul] at a₁ b₁ a₂ b₂
  by_cases hw' : w (p 0) = 0
  · have := hrK _ hpK
    rw [g₁, g₂, hw'] at this
    simp only [zero_mul, sub_zero, one_mul, zero_add, add_sub_cancel_left, le_max_iff] at this
    rcases this with h' | h' <;> linarith
  obtain ⟨c, hc⟩ := hw0 _ hw'
  obtain ⟨hw₀, hw₁⟩ := hw01 (p 0)
  have key : ∀ {u v M : ℝ}, |u| ≤ M → |v| ≤ M →
      |w (p 0) * u + (1 - w (p 0)) * v| ≤ M := fun {u v M} hu hv => by
    obtain ⟨u₀, u₁⟩ := abs_le.1 hu
    obtain ⟨v₀, v₁⟩ := abs_le.1 hv
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have k₁ : |G p 1| ≤ b + δ := by
    rw [g₁]
    exact key h₁ ((abs_add_le _ _).trans (by linarith))
  have k₂ : |G p 2| ≤ h + δ := by
    rw [g₂]
    refine key ((hΦle _).trans ?_) ((abs_add_le _ _).trans (by linarith))
    rw [abs_mul, abs_of_pos hε] at a₂
    linarith
  exact absurd (hroom c _ hpK (g₀.symm ▸ hc) k₁) k₂.not_gt

end FieldTheoryResults.SurgeryHQFT

end
