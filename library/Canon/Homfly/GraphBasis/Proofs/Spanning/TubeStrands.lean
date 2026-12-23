/-
A tube with a free band made to hold one straight strand.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Crossings
import Canon.Homfly.GraphBasis.Proofs.Spanning.Fusion
import Canon.Homfly.GraphBasis.Proofs.Spanning.Stretch
import Canon.Homfly.GraphBasis.Proofs.Spanning.Tubes

/-!
# One straight strand in a tube

If the coupons of a shown figure leave a band of a tube free, then the figure crosses a level of
the band in straight strands.  Where these are replaced by one strand it can be stretched over the
middle of the tube.

## Main definitions

* `SkeinStructure.GraphBasis.scaleMap`: a thinner column at given heights.

## Main results

* `SkeinStructure.GraphBasis.IsShown.exists_strands`: the strands, and the stretch of one strand.
* `SkeinStructure.GraphBasis.mem_closure_straight`: one strand in every tube of a family.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter Function
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- The column of half width `r / 2` about the axis, with the heights moved by `z ↦ c + e * z`. -/
def scaleMap (r c e : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + r * (p.1 - 1 / 2), 1 / 2 + r * (p.2.1 - 1 / 2), c + e * p.2.2)

/-- The scaling is smooth. -/
theorem contDiff_scaleMap (r c e : ℝ) : ContDiff ℝ ∞ (scaleMap r c e) := by
  unfold scaleMap
  fun_prop

/-- The differential of the scaling. -/
theorem fderiv_scaleMap (r c e : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (scaleMap r c e) p v = (r * v.1, r * v.2.1, e * v.2.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_snd
  have h : HasFDerivAt (scaleMap r c e) _ p :=
    ((((hasFDerivAt_fst (p := p)).sub_const (1 / 2 : ℝ)).const_mul r).const_add (1 / 2)).prodMk
      ((((h1.fst.sub_const (1 / 2 : ℝ)).const_mul r).const_add (1 / 2)).prodMk
        ((h1.snd.const_mul e).const_add c))
  rw [h.fderiv]
  simp

/-- A scaling that does not degenerate is injective. -/
theorem scaleMap_injective {r e : ℝ} (hr : r ≠ 0) (he : e ≠ 0) (c : ℝ) :
    Function.Injective (scaleMap r c e) := fun p q h => by
  simp only [scaleMap, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, hr, he, or_false,
    sub_left_inj] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

/-- A scaled point is near the axis. -/
theorem abs_scaleMap_sub_le {r : ℝ} (hr : 0 ≤ r) (c e : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : (p.1, p.2.1) ∈ unitSquare) :
    |(scaleMap r c e p).1 - 1 / 2| ≤ r / 2 ∧ |(scaleMap r c e p).2.1 - 1 / 2| ≤ r / 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  simp only [scaleMap, add_sub_cancel_left, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- A scaled chart is a chart. -/
theorem scaleMap_chart {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) (hinj : InjOn Ψ U)
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0))
      (fderiv ℝ Ψ p (0, 0, 1))) {r e : ℝ} (hr : 0 < r) (he : 0 < e) (c : ℝ) :
    IsOpen (scaleMap r c e ⁻¹' U) ∧
      ContDiffOn ℝ ∞ (Ψ ∘ scaleMap r c e) (scaleMap r c e ⁻¹' U) ∧
      InjOn (Ψ ∘ scaleMap r c e) (scaleMap r c e ⁻¹' U) ∧
      (∀ p ∈ scaleMap r c e ⁻¹' U, ∀ v, fderiv ℝ (Ψ ∘ scaleMap r c e) p v =
        fderiv ℝ Ψ (scaleMap r c e p) (r * v.1, r * v.2.1, e * v.2.2)) ∧
      ∀ p ∈ scaleMap r c e ⁻¹' U, 0 < det3 (fderiv ℝ (Ψ ∘ scaleMap r c e) p (1, 0, 0))
        (fderiv ℝ (Ψ ∘ scaleMap r c e) p (0, 1, 0))
        (fderiv ℝ (Ψ ∘ scaleMap r c e) p (0, 0, 1)) := by
  have hd : ∀ p ∈ scaleMap r c e ⁻¹' U, ∀ v, fderiv ℝ (Ψ ∘ scaleMap r c e) p v =
      fderiv ℝ Ψ (scaleMap r c e p) (r * v.1, r * v.2.1, e * v.2.2) := fun p hp v => by
    rw [fderiv_comp p ((hΨ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
      ((contDiff_scaleMap r c e).differentiable (by simp) p), ContinuousLinearMap.coe_comp,
      Function.comp_apply, fderiv_scaleMap]
  refine ⟨hU.preimage (contDiff_scaleMap r c e).continuous,
    hΨ.comp (contDiff_scaleMap r c e).contDiffOn fun p hp => hp,
    hinj.comp (scaleMap_injective hr.ne' he.ne' c).injOn fun p hp => hp, hd, fun p hp => ?_⟩
  simp only [hd p hp]
  rw [det3_map]
  refine mul_pos (hdet _ hp) ?_
  simp [det3]
  positivity

/-- The differential of a stretch in a chart. -/
theorem fderiv_stretch_apply {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U W : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) {φ : SpaceDiffeo} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hW : IsOpen W)
    (hWU : W ⊆ U) (hφ : ∀ p ∈ W, φ (Ψ p) = Ψ (p.1, p.2.1, g p.2.2)) {q : ℝ × ℝ × ℝ} (hq : q ∈ W)
    (hgq : (q.1, q.2.1, g q.2.2) ∈ U) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ φ (Ψ q) (fderiv ℝ Ψ q v) =
      fderiv ℝ Ψ (q.1, q.2.1, g q.2.2) (v.1, v.2.1, deriv g q.2.2 * v.2.2) := by
  have hd1 := ((φ.contMDiff.contDiff.differentiable (by simp)) (Ψ q)).hasFDerivAt.comp q
    ((hΨ.contDiffAt (hU.mem_nhds (hWU hq))).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) q :=
    hasFDerivAt_snd
  have hd2 := ((hΨ.contDiffAt (hU.mem_nhds hgq)).differentiableAt (by simp)).hasFDerivAt.comp q
    ((hasFDerivAt_fst (p := q)).prodMk (h2.fst.prodMk
      (((hg.differentiable (by simp) q.2.2).hasDerivAt).comp_hasFDerivAt q h2.snd)))
  have hev := hd2.congr_of_eventuallyEq (f₁ := ⇑φ ∘ Ψ) (eventually_of_mem (hW.mem_nhds hq) hφ)
  have := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v) (hd1.unique hev)
  simpa [mul_comm] using this

/-- The open square is the square of half width `1 / 2` about its centre. -/
theorem mem_openSquare_iff_abs {x y : ℝ} :
    (x, y) ∈ openSquare ↔ |x - 1 / 2| < 1 / 2 ∧ |y - 1 / 2| < 1 / 2 := by
  rw [abs_lt, abs_lt]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
    fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩

/-- A point near the axis is over the open square. -/
theorem mem_openSquare_of_abs {x y r : ℝ} (hr : r < 1 / 2) (h : |x - 1 / 2| ≤ r ∧ |y - 1 / 2| ≤ r) :
    (x, y) ∈ openSquare := by
  simp only [abs_le] at h
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2]⟩

variable {C : Type u} [Category.{v} C] {G : Figure C} {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {E O U : Set (ℝ × ℝ × ℝ)}

/-- The heights of the middle of a tube. -/
def midHeights : Set ℝ :=
  Icc (3 / 8) (5 / 8)

/-- The middle is in the column. -/
theorem overSquare_midHeights_subset : overSquare midHeights ⊆ column :=
  overSquare_mono (Icc_subset_Icc (by norm_num) (by norm_num))

/-- **The fused strand stretched over the middle of a tube.** -/
private theorem isStraightOver_stretch (hK : IsChartInto E column U K) {ρ c e : ℝ} (hρ : 0 < ρ)
    (he : 0 < e) (hsc : ∀ p ∈ column, scaleMap (2 * ρ) c e p ∈ column) {rest Δ : Figure C}
    {col : C} (hΔ : IsFusedStrand col Δ) (hrest : Avoids rest (K ∘ scaleMap (2 * ρ) c e))
    (hnear : ∀ x, ((∃ z ∈ rest.1, z.1 = x) ∨ ∃ w ∈ rest.2, ∃ q, w.1 q = x) → ∀ p ∈ column,
      x = K p → |p.1 - 1 / 2| ≤ ρ ∧ |p.2.1 - 1 / 2| ≤ ρ)
    {g : ℝ → ℝ} (hgc : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    (hga : g (c + 2 / 5 * e) = 3 / 8) (hgb : g (c + 3 / 5 * e) = 5 / 8)
    (hgI : ∀ t ∈ Icc (-1 : ℝ) 2, g t ∈ Icc (-1 : ℝ) 2) {φ : SpaceDiffeo}
    (hφc : IsSupportedIn φ (K '' column)) {W : Set (ℝ × ℝ × ℝ)} (hWo : IsOpen W) (hWU : W ⊆ U)
    (hρW : {p ∈ U | |p.1 - 1 / 2| ≤ ρ ∧ |p.2.1 - 1 / 2| ≤ ρ} ⊆ W)
    (hφW : ∀ p ∈ W, φ (K p) = K (p.1, p.2.1, g p.2.2)) :
    IsStraightOver K midHeights (some col) ((rest ⊔ Δ.map (K ∘ scaleMap (2 * ρ) c e)).map φ) := by
  obtain ⟨hU, hsub, hcd, hinj, -, hdet⟩ := hK
  obtain ⟨-, -, hKi, hKdv, -⟩ :=
    scaleMap_chart hU hcd hinj hdet (r := 2 * ρ) (by positivity) he c
  have hr0 : (0 : ℝ) < 2 * ρ := by positivity
  set K' := K ∘ scaleMap (2 * ρ) c e with hK'
  set G₂ := rest ⊔ Δ.map K'
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  have hseen : ∀ x, ((∃ z ∈ G₂.1, z.1 = x) ∨ ∃ w ∈ G₂.2, ∃ q, w.1 q = x) →
      ∀ p ∈ overSquare midHeights, φ x = K p → ∃ q ∈ column, x = K q ∧ q ∈ W ∧
        p = (q.1, q.2.1, g q.2.2) ∧ ∃ p₀ ∈ column, q = scaleMap (2 * ρ) c e p₀ ∧
          p₀.2.2 ∈ Icc (2 / 5 : ℝ) (3 / 5) := by
    intro x hx p hp e'
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ column, x = K q := by
      obtain ⟨q, hq, e''⟩ := hφc.apply_mem_iff.1
        (e' ▸ mem_image_of_mem K (overSquare_midHeights_subset hp))
      exact ⟨q, hq, e''.symm⟩
    have hqρ : |q.1 - 1 / 2| ≤ ρ ∧ |q.2.1 - 1 / 2| ≤ ρ := by
      rcases hx with ⟨z, hz | ⟨z₀, hz₀, rfl⟩, e''⟩ | ⟨w, hw | ⟨w₀, hw₀, rfl⟩, o, e''⟩
      · exact hnear _ (Or.inl ⟨z, hz, e''⟩) q hq rfl
      · have hp₀ := columnSlab_subset_column (hΔ.inColumn.1 _ hz₀)
        obtain rfl : scaleMap (2 * ρ) c e z₀.1 = q := hinj (hsub (hsc _ hp₀)) (hsub hq) e''
        simpa using abs_scaleMap_sub_le hr0.le c e hp₀.1
      · exact hnear _ (Or.inr ⟨w, hw, o, e''⟩) q hq rfl
      · have hp₀ := hΔ.inColumn.2 _ hw₀ o
        obtain rfl : scaleMap (2 * ρ) c e (w₀.1 o) = q := hinj (hsub (hsc _ hp₀)) (hsub hq) e''
        simpa using abs_scaleMap_sub_le hr0.le c e hp₀.1
    have hqW : q ∈ W := hρW ⟨hsub hq, hqρ⟩
    have hpq : p = (q.1, q.2.1, g q.2.2) := by
      rw [hφW q hqW] at e'
      have hgq : (q.1, q.2.1, g q.2.2) ∈ column := ⟨hq.1, hgI _ hq.2⟩
      exact (hinj (hsub hgq) (hsub (overSquare_midHeights_subset hp)) e').symm
    subst hpq
    obtain ⟨h1, h2⟩ := hp.2
    simp only at h1 h2
    rw [← hga, hgm.le_iff_le] at h1
    rw [← hgb, hgm.le_iff_le] at h2
    refine ⟨q, hq, rfl, hqW, rfl, ((q.1 - 1 / 2) / (2 * ρ) + 1 / 2,
      (q.2.1 - 1 / 2) / (2 * ρ) + 1 / 2, (q.2.2 - c) / e), ?_, ?_, ?_⟩
    · obtain ⟨u1, u2⟩ := abs_le.1 hqρ.1
      obtain ⟨u3, u4⟩ := abs_le.1 hqρ.2
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
        rw [← sub_nonneg] <;> field_simp <;> nlinarith
    · simp only [scaleMap]
      field_simp
      ring_nf
    · exact ⟨(le_div_iff₀ he).2 (by linarith), (div_le_iff₀ he).2 (by linarith)⟩
  have hd : ∀ q ∈ W, (q.1, q.2.1, g q.2.2) ∈ U → ∀ v, fderiv ℝ φ (K q) (fderiv ℝ K q v) =
      fderiv ℝ K (q.1, q.2.1, g q.2.2) (v.1, v.2.1, deriv g q.2.2 * v.2.2) :=
    fun q hq hgq v => fderiv_stretch_apply hU hcd hgc hWo hWU hφW hq hgq v
  have hsc' : ∀ t : ℝ, scaleMap (2 * ρ) c e ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) =
      (1 / 2, 1 / 2, c + e * t) := fun t => by simp [scaleMap]
  refine ⟨?_, ?_⟩
  · rintro z ⟨p, hp, e'⟩
    constructor
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨q, hq, hx, hqW, rfl, p₀, hp₀, rfl, hp₀z⟩ :=
        hseen z₀.1 (Or.inl ⟨z₀, hz₀, rfl⟩) p hp e'.symm
      have hp₀s : p₀ ∈ columnSlab := ⟨hp₀.1, by linarith [hp₀z.1], by linarith [hp₀z.2]⟩
      rcases hz₀ with hz₀ | ⟨δ₀, hδ, rfl⟩
      · exact absurd ⟨p₀, hp₀s, hx.symm⟩ (hrest.1 _ hz₀)
      obtain rfl : δ₀.1 = p₀ := hKi (hsub (hsc _ (columnSlab_subset_column (hΔ.inColumn.1 _ hδ))))
        (hsub (hsc _ hp₀)) hx
      obtain ⟨t, ht, x, hx0, y, hy, κ, rfl⟩ := mem_rowLines_of.1
        ((hΔ.middle _).1 ⟨hδ, by linarith [hp₀z.1], by linarith [hp₀z.2]⟩)
      refine ⟨col, rfl, g (c + e * t), ⟨hp.2.1, hp.2.2⟩,
        deriv g (c + e * t) * (e * x), by have := hg' (c + e * t); positivity, 2 * ρ * y,
        by positivity, deriv g (c + e * t) * (e * κ), ?_⟩
      have hgU' : ((1 / 2, 1 / 2, g (c + e * t)) : ℝ × ℝ × ℝ) ∈ U := by
        simpa only [hsc'] using hsub (overSquare_midHeights_subset hp)
      simp only [hsc'] at hqW
      simp only [hKdv ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) (hsub (hsc _ hp₀))]
      simp only [push, hK', Function.comp_apply, hsc', hφW _ hqW, hd _ hqW hgU', mul_zero]
    · rintro ⟨_, ⟨⟩, t', ht', x, hx0, y, hy, κ, rfl⟩
      obtain ⟨τ, hτ, rfl⟩ : t' ∈ g '' Icc (c + 2 / 5 * e) (c + 3 / 5 * e) :=
        intermediate_value_Icc (by linarith) hgc.continuous.continuousOn
          (by rw [hga, hgb]; exact ht')
      obtain ⟨t, rfl⟩ : ∃ t, τ = c + e * t := ⟨(τ - c) / e, by field_simp; ring⟩
      have ht : t ∈ Ioo (3 / 8 : ℝ) (5 / 8) := ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
      have hsq : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare :=
        ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
      have hp₀ : ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ) ∈ column :=
        ⟨hsq, by linarith [ht.1], by linarith [ht.2]⟩
      have hp : ((1 / 2, 1 / 2, g (c + e * t)) : ℝ × ℝ × ℝ) ∈ overSquare midHeights := ⟨hsq, ht'⟩
      have hW' : ((1 / 2, 1 / 2, c + e * t) : ℝ × ℝ × ℝ) ∈ W :=
        hρW ⟨hsc' t ▸ hsub (hsc _ hp₀), by simp [hρ.le], by simp [hρ.le]⟩
      have hD := hg' (c + e * t)
      refine ⟨_, Or.inr ⟨_, ((hΔ.middle _).2 (mem_rowLines_of.2 ⟨t, ht,
          x / (deriv g (c + e * t) * e), by positivity, y / (2 * ρ), by positivity,
          κ / (deriv g (c + e * t) * e), rfl⟩)).1, rfl⟩, ?_⟩
      simp only [hKdv _ (hsub (hsc _ hp₀))]
      simp only [push, hK', Function.comp_apply, hsc', hφW _ hW',
        hd _ hW' (hsub (overSquare_midHeights_subset hp)), Prod.mk.injEq, and_true, true_and,
        mul_zero]
      refine ⟨?_, ?_⟩ <;> congr 1 <;> field_simp
  · rintro _ ⟨w, hw, rfl⟩ o ⟨p, hp, e'⟩
    obtain ⟨q, hq, hx, hqW, rfl, p₀, hp₀, rfl, hp₀z⟩ :=
      hseen (w.1 o) (Or.inr ⟨w, hw, o, rfl⟩) p hp e'.symm
    rcases hw with hw | ⟨w₀, hw₀, rfl⟩
    · exact hrest.2 w hw o ⟨p₀, hp₀, hx.symm⟩
    · obtain rfl : w₀.1 o = p₀ := hKi (hsub (hsc _ (hΔ.inColumn.2 _ hw₀ o)))
        (hsub (hsc _ hp₀)) hx
      exact hΔ.coupons w₀ hw₀ o ⟨by linarith [hp₀z.1], by linarith [hp₀z.2]⟩

variable [MonoidalCategory C] [RightRigidCategory C] {S₀ S : DecoratedSurface C}
  {M : DecoratedCobordism S₀ S} {s : ℝ}

/-- **Strands in a tube with a free band.**  Let a shown figure lie in a set that meets a tube in a
square about its axis, and let its coupons leave a band of the tube free.  Then it can be moved so
that it consists of straight strands in a column in the tube, and where these are replaced by one
strand, this strand can be stretched over the middle of the tube. -/
theorem IsShown.exists_strands (hG : IsShown M G) (hGO : PointsIn G O)
    (hK : IsChartInto (drawingSpace M) column U K) (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hmem : ∀ p ∈ column, K p ∈ O ↔ |p.1 - 1 / 2| < s ∧ |p.2.1 - 1 / 2| < s)
    (hfree : LeavesBand K G) :
    ∃ (φ φ' : SpaceDiffeo) (X : FreeMonoidalCategory (C × Bool)) (K' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      (U' : Set (ℝ × ℝ × ℝ)) (rest : Figure C), IsSupportedIn φ (K '' column ∩ O) ∧
        IsSupportedIn φ' (K '' column ∩ O) ∧ IsChartInto (drawingSpace M) column U' K' ∧
        MapsTo K' column (K '' column ∩ O) ∧ Avoids rest K' ∧
        G.map φ = rest ⊔ (columnFigure (RibbonDiagramB.id X)).map K' ∧
        ∀ c Δ, IsFusedStrand c Δ →
          IsStraightOver K midHeights (some c) ((rest ⊔ Δ.map K').map φ') := by
  obtain ⟨lo, hi, hlo, hlohi, hhi, hband⟩ := hfree
  obtain ⟨hU, hsub, hcd, hinj, hmaps, hdet⟩ := id hK
  obtain ⟨ρ, hρ, hρs, hρ₁, hρ₂⟩ := hG.exists_radius hGO hK hs fun p hp => (hmem p hp).1
  have hr0 : (0 : ℝ) < 2 * ρ := by positivity
  have hscale : ∀ {c e : ℝ}, 0 < e → Icc (c - e) (c + 2 * e) ⊆ Icc (-1 : ℝ) 2 →
      (∀ p ∈ column, scaleMap (2 * ρ) c e p ∈ column) ∧
        ∀ p ∈ column, K (scaleMap (2 * ρ) c e p) ∈ O := fun {c e} he hsubI => by
    have h' : ∀ p ∈ column, scaleMap (2 * ρ) c e p ∈ column ∧
        |(scaleMap (2 * ρ) c e p).1 - 1 / 2| < s ∧
          |(scaleMap (2 * ρ) c e p).2.1 - 1 / 2| < s := fun p hp => by
      obtain ⟨a1, a2⟩ := abs_scaleMap_sub_le hr0.le c e hp.1
      have h := mem_openSquare_of_abs (r := 2 * ρ / 2) (by linarith) ⟨a1, a2⟩
      exact ⟨⟨⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩,
        hsubI ⟨by simp only [scaleMap]; nlinarith [hp.2.1],
          by simp only [scaleMap]; nlinarith [hp.2.2]⟩⟩, by linarith, by linarith⟩
    exact ⟨fun p hp => (h' p hp).1, fun p hp => (hmem _ (h' p hp).1).2 (h' p hp).2⟩
  -- straight crossings in the free band
  set c₁ := lo + (hi - lo) / 3 with hc₁
  set e₁ := (hi - lo) / 3 with he₁
  have he₁0 : 0 < e₁ := by rw [he₁]; linarith
  obtain ⟨hs₁, hs₁O⟩ := hscale (c := c₁) he₁0 fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hK₁o, hK₁c, hK₁i, -, hK₁d⟩ := scaleMap_chart hU hcd hinj hdet hr0 he₁0 c₁
  obtain ⟨φ₁, X, a₀, b₀, rest, hφ₁, hb₀, hab₀, hG₁, hrest₁, hrest₂⟩ :=
    exists_straight_crossings hG hK₁o
      (fun p hp => hsub (hs₁ p hp)) hK₁c hK₁i (fun p hp => hmaps hp) hK₁d
      (fun z hz p hp e => by
        obtain ⟨h, h'⟩ := hρ₁ z hz _ (hs₁ p hp) e
        simp only [scaleMap, add_sub_cancel_left, abs_lt] at h h'
        exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩)
      (fun w hw q ⟨p, hp, e⟩ => hband w hw q ⟨_, ⟨(hs₁ p hp).1,
        by simp only [scaleMap, hc₁, he₁]; nlinarith [hp.2.1],
        by simp only [scaleMap, hc₁, he₁]; nlinarith [hp.2.2]⟩, e⟩)
  set c := c₁ + e₁ * a₀ with hc
  set e := e₁ * b₀ with he
  have he0 : 0 < e := by rw [he]; positivity
  have hlow : lo < c - e ∧ c + 2 * e < hi := by
    have h1 := hab₀ (left_mem_Icc.2 (by linarith))
    have h2 := hab₀ (right_mem_Icc.2 (by linarith))
    refine ⟨?_, ?_⟩ <;> simp only [hc, he, hc₁, he₁]
    · nlinarith [h1.1]
    · nlinarith [h2.2]
  obtain ⟨hsc, hscO⟩ := hscale (c := c) he0 fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hKo, hKc, hKi, -, hKd⟩ := scaleMap_chart hU hcd hinj hdet hr0 he0 c
  have hKeq : ((K ∘ scaleMap (2 * ρ) c₁ e₁) ∘ fun p : ℝ × ℝ × ℝ =>
      (p.1, p.2.1, a₀ + b₀ * p.2.2)) = K ∘ scaleMap (2 * ρ) c e := by
    funext p
    simp only [Function.comp_apply, scaleMap, hc, he]
    congr 2
    ring_nf
  simp only [hKeq] at hG₁ hrest₁ hrest₂
  -- supports and radii
  have hsupp₁ : (K ∘ scaleMap (2 * ρ) c₁ e₁) '' squareSlab (1 / 2) (3 / 2) ⊆
      K '' {p | p ∈ column ∧ |p.1 - 1 / 2| ≤ ρ ∧ |p.2.1 - 1 / 2| ≤ ρ} ∩ O := by
    rintro _ ⟨p, hp, rfl⟩
    have hp' : p ∈ column := ⟨⟨Ioo_subset_Icc_self hp.1.1, Ioo_subset_Icc_self hp.1.2⟩,
      by linarith [hp.2.1], by linarith [hp.2.2]⟩
    refine ⟨⟨_, ⟨hs₁ p hp', ?_⟩, rfl⟩, hs₁O p hp'⟩
    simpa using abs_scaleMap_sub_le hr0.le c₁ e₁ hp'.1
  have hnear : ∀ x, (∃ z ∈ (G.map φ₁).1, z.1 = x) ∨ (∃ w ∈ (G.map φ₁).2, ∃ q, w.1 q = x) →
      ∀ p ∈ column, x = K p → |p.1 - 1 / 2| ≤ ρ ∧ |p.2.1 - 1 / 2| ≤ ρ := by
    intro x hx p hp e'
    obtain ⟨y, hy, rfl⟩ : ∃ y, ((∃ z ∈ G.1, z.1 = y) ∨ ∃ w ∈ G.2, ∃ q, w.1 q = y) ∧
        φ₁ y = x := by
      rcases hx with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, q, rfl⟩
      exacts [⟨_, Or.inl ⟨z, hz, rfl⟩, rfl⟩, ⟨_, Or.inr ⟨w, hw, q, rfl⟩, rfl⟩]
    by_cases hy' : y ∈ (K ∘ scaleMap (2 * ρ) c₁ e₁) '' squareSlab (1 / 2) (3 / 2)
    · obtain ⟨p', hp', e''⟩ := (hsupp₁ (hφ₁.apply_mem_iff.2 hy')).1
      obtain rfl : p' = p := hinj (hsub hp'.1) (hsub hp) (e''.trans e')
      exact hp'.2
    · rw [hφ₁.apply_eq hy'] at e'
      rcases hy with ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩
      · exact ⟨(hρ₁ z hz p hp e').1.le, (hρ₁ z hz p hp e').2.le⟩
      · exact ⟨(hρ₂ w hw q p hp e').1.le, (hρ₂ w hw q p hp e').2.le⟩
  -- the stretch
  obtain ⟨g, φ₂, hgc, hg', hga, hgb, ⟨lo', hi', hlo', hhi', hgfix⟩, hφ₂, W, hWo, hWU, hρW, hφ₂W⟩ :=
    exists_stretch_column hU hcd hinj hdet (lo := -1) (hi := 2) (a := c + 2 / 5 * e)
      (b := c + 3 / 5 * e) (a' := 3 / 8) (b' := 5 / 8) (r₀ := ρ) (r := (ρ + s) / 2)
      (by linarith [hlow.1]) (by linarith) (by linarith [hlow.2]) (by norm_num) (by norm_num)
      (by norm_num) hρ.le (by linarith)
      (fun p hp => hsub (by
        obtain ⟨u1, u2⟩ := abs_le.1 hp.1
        obtain ⟨u3, u4⟩ := abs_le.1 hp.2.1
        exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hp.2.2⟩))
  have hsupp₂ : K '' {p | |p.1 - 1 / 2| < (ρ + s) / 2 ∧
      |p.2.1 - 1 / 2| < (ρ + s) / 2 ∧ p.2.2 ∈ Ioo (-1 : ℝ) 2} ⊆ K '' column ∩ O := by
    rintro _ ⟨p, hp, rfl⟩
    have h := mem_openSquare_of_abs (r := (ρ + s) / 2) (by linarith) ⟨hp.1.le, hp.2.1.le⟩
    have hp' : p ∈ column :=
      ⟨⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩, Ioo_subset_Icc_self hp.2.2⟩
    exact ⟨mem_image_of_mem _ hp', (hmem p hp').2 ⟨by linarith [hp.1], by linarith [hp.2.1]⟩⟩
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  have hgI : ∀ t ∈ Icc (-1 : ℝ) 2, g t ∈ Icc (-1 : ℝ) 2 := fun t ht =>
    ⟨(hgfix (-1) fun h => absurd h.1 (not_le.2 hlo')).symm.le.trans (hgm.monotone ht.1),
      (hgm.monotone ht.2).trans (hgfix 2 fun h => absurd h.2 (not_le.2 hhi')).le⟩
  have hrestG : rest ≤ G.map φ₁ := hG₁ ▸ le_sup_left
  exact ⟨φ₁, φ₂, X, _, _, rest, hφ₁.mono (hsupp₁.trans (inter_subset_inter_left _
      (image_mono fun p hp => hp.1))), hφ₂.mono hsupp₂,
    ⟨hKo, fun p hp => hsub (hsc p hp), hKc, hKi, fun p hp => hmaps hp, hKd⟩,
    fun p hp => ⟨mem_image_of_mem K (hsc p hp), hscO p hp⟩, ⟨hrest₁, hrest₂⟩, hG₁, fun j Δ hΔ =>
    isStraightOver_stretch hK hρ he0 hsc hΔ ⟨hrest₁, hrest₂⟩
      (fun x hx p hp e' => hnear x (hx.imp (fun ⟨z, hz, h⟩ => ⟨z, hrestG.1 hz, h⟩)
        fun ⟨w, hw, h⟩ => ⟨w, hrestG.2 hw, h⟩) p hp e')
      hgc hg' hga hgb hgI (hφ₂.mono (hsupp₂.trans inter_subset_left)) hWo hWU hρW hφ₂W⟩

/-- **One straight strand in every tube.**  Let `f` be a function of shown figures that is the same
after supported moves and lies in the closure of its values after straight strands in a column are
replaced by one strand of a colour in `P`.  Let a shown figure lie in a set that meets disjoint
tubes in squares about their axes, and let its coupons leave a band of every tube free.  Then its
value lies in the closure of those of figures that are one straight strand of a colour in `P` in the
middle of every tube and are not changed elsewhere. -/
theorem mem_closure_straight {N : Type*} {f : Figure C → N}
    (hf : ∀ {G g}, IsShown M G → IsSupportedIn g (drawingSpace M) → f (G.map g) = f G)
    (cl : ClosureOperator (Set N)) {P : Set C}
    (hfuse : ∀ (X : FreeMonoidalCategory (C × Bool)) {U K rest},
      IsChartInto (drawingSpace M) column U K → Avoids rest K →
      IsShown M (rest ⊔ (columnFigure (RibbonDiagramB.id X)).map K) →
      f (rest ⊔ (columnFigure (RibbonDiagramB.id X)).map K) ∈ cl
        {y | ∃ Δ, (∃ c ∈ P, IsFusedStrand c Δ) ∧ IsShown M (rest ⊔ Δ.map K) ∧
          y = f (rest ⊔ Δ.map K)})
    {ι : Type*} [Finite ι] {K : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : ι → Set (ℝ × ℝ × ℝ)}
    (hK : ∀ i, IsChartInto (drawingSpace M) column (U i) (K i))
    (hdisj : Pairwise fun i j => Disjoint (K i '' column) (K j '' column))
    (hOM : O ⊆ drawingSpace M) (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (hmem : ∀ i, ∀ p ∈ column, K i p ∈ O ↔ |p.1 - 1 / 2| < s ∧ |p.2.1 - 1 / 2| < s)
    (hG : IsShown M G) (hGO : PointsIn G O) (hfree : ∀ i, LeavesBand (K i) G) :
    f G ∈ cl {y | ∃ G', IsShown M G' ∧ PointsIn G' O ∧ AgreeOff (⋃ i, K i '' column) G G' ∧
      (∀ i, ∃ c ∈ P, IsStraightOver (K i) midHeights (some c) G') ∧ y = f G'} := by
  classical
  cases nonempty_fintype ι
  suffices H : ∀ (s : Finset ι) (H : Figure C), IsShown M H → PointsIn H O →
      AgreeOff (⋃ i, K i '' column) G H → (∀ i ∈ s, LeavesBand (K i) H) →
      (∀ i ∉ s, ∃ c ∈ P, IsStraightOver (K i) midHeights (some c) H) →
      f H ∈ cl {y | ∃ G', IsShown M G' ∧ PointsIn G' O ∧ AgreeOff (⋃ i, K i '' column) G G' ∧
        (∀ i, ∃ c ∈ P, IsStraightOver (K i) midHeights (some c) G') ∧ y = f G'} from
    H Finset.univ G hG hGO (.refl _ _) (fun i _ => hfree i) fun i hi =>
      absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun H hH hHO ha _ hst =>
      cl.le_closure _ ⟨H, hH, hHO, ha, fun i => hst i (Finset.notMem_empty i), rfl⟩
  | @insert b s hbs ih =>
    intro H hH hHO ha hc hst
    obtain ⟨φ, φ', X, K', U', rest, hφ, hφ', hK', hK'm, hrest, e, hstr⟩ :=
      hH.exists_strands hHO (hK b) hs hs' (hmem b) (hc b (Finset.mem_insert_self b s))
    have hsh := hH.map (hφ.mono (inter_subset_right.trans hOM))
    have ha₁ := agreeOff_map H (hφ.mono inter_subset_left)
    have hO₁ := hHO.map (hφ.mono inter_subset_right)
    rw [← hf hH (hφ.mono (inter_subset_right.trans hOM))]
    rw [e] at hsh ha₁ hO₁ ⊢
    refine cl.closure_min ?_ (cl.isClosed_closure _) (hfuse X hK' hrest hsh)
    rintro _ ⟨Δ, ⟨c, hcP, hΔ⟩, hsh₂, rfl⟩
    have hΔ' : PointsIn (Δ.map K') (K b '' column ∩ O) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact hK'm (columnSlab_subset_column (hΔ.inColumn.1 z hz))
      · rintro _ ⟨w, hw, rfl⟩ q
        exact hK'm (hΔ.inColumn.2 w hw q)
    have hb : AgreeOff (K b '' column) H ((rest ⊔ Δ.map K').map φ') := by
      refine (ha₁.trans (agreeOff_sup rest ?_
        ⟨fun z hz => (hΔ'.1 z hz).1, fun w hw q => (hΔ'.2 w hw q).1⟩)).trans
        (agreeOff_map _ (hφ'.mono inter_subset_left))
      rintro _ ⟨z, hz, rfl⟩
      exact (hK'm (columnSlab_subset_column hz.2)).1
    rw [← hf hsh₂ (hφ'.mono (inter_subset_right.trans hOM))]
    refine ih _ (hsh₂.map (hφ'.mono (inter_subset_right.trans hOM)))
      (PointsIn.map ⟨fun z hz => hz.elim (fun h => hO₁.1 z (Or.inl h)) fun h => (hΔ'.1 z h).2,
        fun w hw q => hw.elim (fun h => hO₁.2 w (Or.inl h) q) fun h => (hΔ'.2 w h q).2⟩
        (hφ'.mono inter_subset_right))
      (ha.trans (hb.mono (subset_iUnion (fun i => K i '' column) b)))
      (fun i h => (hc i (Finset.mem_insert_of_mem h)).of_agreeOff hb
        (hdisj (ne_of_mem_of_not_mem h hbs).symm)) fun i h => ?_
    by_cases hib : i = b
    · exact hib ▸ ⟨c, hcP, hstr c Δ hΔ⟩
    · obtain ⟨c', hc', h'⟩ := hst i (by simp [hib, h])
      exact ⟨c', hc', h'.of_agreeOff hb ((hdisj (Ne.symm hib)).mono_right
        (image_mono overSquare_midHeights_subset))⟩

end SkeinStructure.GraphBasis

end
