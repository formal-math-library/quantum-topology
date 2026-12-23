/-
The direction of the normal coordinate on the circle of a triangle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.AngleSense.Section
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SectorFrame
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.StarShrink
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.TriangleTori.HalfAngle
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.SettingRow
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.ChartOrientation
import Canon.Other.Proofs.Lemmas.Topology.CircleInjective

/-!
# The direction round a triangle

In a frame at a corner the normal coordinate is affine on every simplex at the triangle and
vanishes on it, so its direction identifies the fibre of the triangle with the circle.  In a
simplex at the triangle it turns positively toward the last vertex exactly when the listing of the
first three turns positively in the frame, the simplex listed positively: the chart is positive.

## Main definitions

* `Canon.ShadowRow.cornerDirection`: the direction.

## Main results

* `Canon.ShadowRow.IsSetting.bijOn_cornerDirection`: it identifies the fibre with the circle;
* `Canon.ShadowRow.IsSetting.strictMonoOn_direction_iff`: the sense of its turning.
-/

open Set Metric Filter Topology Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines HandleCalculus HandleCalculus.LineField
open Geometry.SimplicialComplex.Orientation (standardVolume)
open scoped ComplexConjugate

noncomputable section

namespace Canon.ShadowRow

variable {E : Type}

/-- The direction of the normal coordinate at a corner, where this is not zero. -/
def cornerDirection (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (G : (Fin 4 → ℝ) → E) (x : E) : Circle :=
  Circle.exp (cornerNormal A G x).arg

/-- The direction is the coordinate divided by its length. -/
theorem coe_cornerDirection {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {G : (Fin 4 → ℝ) → E} {x : E}
    (h : cornerNormal A G x ≠ 0) :
    (cornerDirection A G x : ℂ) = ((‖cornerNormal A G x‖)⁻¹ : ℝ) • cornerNormal A G x := by
  set w := cornerNormal A G x
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
  rw [cornerDirection, Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv,
    eq_inv_mul_iff_mul_eq₀ hn]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- The volume of a triangle of the sheet and two points beside it. -/
theorem det_sheetRows (a b c d e : ℂ) (w w' : ℂ) :
    Matrix.det !![1, a.re, a.im, 0, (0 : ℝ); 1, b.re, b.im, 0, 0; 1, c.re, c.im, 0, 0;
      1, d.re, d.im, w.re, w.im; 1, e.re, e.im, w'.re, w'.im] =
      sheetTurn a b c * (conj w * w').im := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ]
  simp only [Matrix.det_succ_row_zero (n := 3)]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, sheetTurn, Complex.mul_im]
  ring

/-- The turn between two scaled points of a segment. -/
theorem im_conj_mul_segment (m m' c c' : ℝ) (z w : ℂ) :
    (conj (m • ((1 / 2 - c) • z + c • w)) * (m' • ((1 / 2 - c') • z + c' • w))).im =
      m * m' * (1 / 2) * (c' - c) * (conj z * w).im := by
  simp [Complex.mul_im, Complex.mul_re]
  ring

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v : E} {p : Fin 3 → E}

/-- On the fibre the normal coordinate is not zero. -/
theorem IsSetting.cornerNormal_ne_zero (h : IsSetting oW X T K g)
    (hA : IsCornerFrame X (g v) κ A p) (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p)
    {z : E} (hz : z ∈ levelFibre K X (Finset.univ.image p)) : cornerNormal A (g v) z ≠ 0 :=
  (h.openStarDiff_spec hA hp hv (levelPiece_subset_openStarDiff h.fullSet_eq
    (by convert hp.2) hz.1)).2

/-- On the fibre the direction is continuous. -/
theorem IsSetting.continuousOn_cornerDirection (h : IsSetting oW X T K g)
    (hA : IsCornerFrame X (g v) κ A p) (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p) :
    ContinuousOn (cornerDirection A (g v)) (levelFibre K X (Finset.univ.image p)) := by
  set t := Finset.univ.image p
  have ht : t ∈ (restrict K X).faces := by convert hp.2
  have hsub : levelFibre K X t ⊆ g v '' Icc (-1) 1 := fun z hz =>
    (h.openStarDiff_spec hA hp hv (levelPiece_subset_openStarDiff h.fullSet_eq ht hz.1)).1
  have hvX : v ∈ X := by
    obtain ⟨i, rfl⟩ := hv
    exact ht.2 (by simp [t])
  have hn : ContinuousOn (cornerNormal A (g v)) (levelFibre K X t) :=
    ((continuous_snd.comp sheetCoord.toLinearMap.continuous_of_finiteDimensional).congr
      fun q => rfl).comp_continuousOn ((h.continuousOn_cornerCoord hvX A).mono hsub)
  refine (Topology.IsInducing.continuousOn_iff (g := ((↑) : Circle → ℂ))
    Topology.IsInducing.subtypeVal).2 ?_
  exact (((hn.norm.inv₀ fun z hz => norm_ne_zero_iff.2 (h.cornerNormal_ne_zero hA hp hv hz)).smul
    hn)).congr fun z hz => coe_cornerDirection (h.cornerNormal_ne_zero hA hp hv hz)

/-- **One point in each direction.** -/
theorem IsSetting.injOn_cornerDirection (h : IsSetting oW X T K g)
    (hA : IsCornerFrame X (g v) κ A p) (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p) :
    InjOn (cornerDirection A (g v)) (levelFibre K X (Finset.univ.image p)) := by
  classical
  intro z hz z' hz' e
  set t := Finset.univ.image p with htdef
  have ht : t ∈ (restrict K X).faces := by convert hp.2
  have htc : t.card = 3 := by
    rw [htdef, Finset.card_image_of_injective _ hp.1]
    rfl
  have hvt : v ∈ t := by simpa [t] using hv
  have hvX : v ∈ X := ht.2 hvt
  obtain ⟨r, hr, hzr⟩ := mem_space_iff.1 hz.1.1.1
  obtain ⟨r', hr', hzr'⟩ := mem_space_iff.1 hz'.1.1.1
  have htr := subset_carrier_of_mem_levelPiece hr hzr hz.1
  have htr' := subset_carrier_of_mem_levelPiece hr' hzr' hz'.1
  have hn := h.cornerNormal_ne_zero hA hp hv hz
  have hn' := h.cornerNormal_ne_zero hA hp hv hz'
  set N := cornerNormal A (g v)
  set l : ℝ := ‖N z‖ / ‖N z'‖
  have hl : 0 < l := div_pos (norm_pos_iff.2 hn) (norm_pos_iff.2 hn')
  have hNl : N z = l • N z' := by
    have h1 := congrArg Subtype.val e
    rw [coe_cornerDirection hn, coe_cornerDirection hn'] at h1
    have h2 : ‖N z‖ • (‖N z‖⁻¹ • N z) = ‖N z‖ • (‖N z'‖⁻¹ • N z') :=
      congrArg (fun w : ℂ => ‖N z‖ • w) h1
    rw [smul_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hn), one_smul] at h2
    exact h2
  set P : E → ℂ := fun x => LineField.planeCoord (cornerCoord A (g v) x)
  set b : E := (3 : ℝ)⁻¹ • p 0 + (3 : ℝ)⁻¹ • p 1 + (3 : ℝ)⁻¹ • p 2
  obtain ⟨hbm, hbP⟩ := h.planeCoord_listed hp hv A (l := (3 : ℝ)⁻¹) (m := (3 : ℝ)⁻¹)
    (n := (3 : ℝ)⁻¹) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- a translate of a point toward `z` is one toward `z'`
  set R : ℝ → ℂ := fun ε => (1 - ε)⁻¹ • ((1 - ε * l) • P b + (ε * l) • P z' - ε • P z)
  have hR : Tendsto R (𝓝 0) (𝓝 (P b)) := by
    have : ContinuousAt R 0 := by
      refine ((continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)).smul ?_
      fun_prop
    simpa [R] using this.tendsto
  have hev := hR.eventually (hbP ▸ eventually_exists_weights hA.turn_pos.ne'
    (w₀ := (3 : ℝ)⁻¹) (w₁ := (3 : ℝ)⁻¹) (w₂ := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))
  obtain ⟨ε, hεw, hε1, hεl⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos)).and
      (eventually_mem_set.2 (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / l by positivity))))).exists
  obtain ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, hx1, hxe⟩ := hεw
  obtain ⟨hcm, hcP⟩ := h.planeCoord_listed hp hv A hx₀.le hx₁.le hx₂.le hx1
  set c := x₀ • p 0 + x₁ • p 1 + x₂ • p 2
  have hcoe : (t : Set E) = range p := by simp [t]
  have hPc : P c = R ε := by rw [hxe]; exact hcP
  have hεl' : ε * l < 1 := by
    have := hεl.2
    rwa [lt_div_iff₀ hl] at this
  set y := (1 - ε) • c + ε • z
  set y' := (1 - ε * l) • b + (ε * l) • z'
  have hcoord : ∀ {s : Finset E}, s ∈ K.faces → t ⊆ s → ∀ {x z₁ : E}, x ∈ convexHull ℝ (range p) →
      z₁ ∈ convexHull ℝ (s : Set E) → ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 →
      (1 - τ) • x + τ • z₁ ∈ convexHull ℝ (s : Set E) ∧
      sheetCoord (cornerCoord A (g v) ((1 - τ) • x + τ • z₁)) =
        ((1 - τ) • P x + τ • P z₁, τ • N z₁) := by
    intro s hs hts x z₁ hx hz₁ τ hτ
    have hxs : x ∈ convexHull ℝ (s : Set E) :=
      convexHull_mono (Finset.coe_subset.2 hts) (hcoe ▸ hx)
    refine ⟨convex_convexHull ℝ _ hxs hz₁ (by linarith [hτ.2]) hτ.1 (by ring), ?_⟩
    have hl' := h.cornerCoord_lineMap hvX A hs (h.convexHull_subset_image hvX hs
      (subset_convexHull ℝ _ (Finset.coe_subset.2 hts hvt))) hxs hz₁ hτ
    rw [AffineMap.lineMap_apply_module] at hl'
    rw [hl', map_add, map_smul, map_sub]
    have hxN : sheetCoord (cornerCoord A (g v) x) = (P x, 0) := by
      have := hA.inSheet x hx
      exact Prod.ext rfl (Complex.ext this.1 this.2.1)
    rw [hxN, show sheetCoord (cornerCoord A (g v) z₁) = (P z₁, N z₁) from rfl]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub] <;> module
  have hεI : ε ∈ Icc (0 : ℝ) 1 := ⟨hε1.1.le, hε1.2.le⟩
  have hεlI : ε * l ∈ Icc (0 : ℝ) 1 := ⟨(mul_pos hε1.1 hl).le, hεl'.le⟩
  obtain ⟨hyr, hyC⟩ := hcoord hr htr hcm hzr hεI
  obtain ⟨hyr', hyC'⟩ := hcoord hr' htr' hbm hzr' hεlI
  have hyy : y = y' := by
    refine hA.frame.injOn_cornerCoord
      (h.convexHull_subset_image hvX hr (subset_convexHull ℝ _ (htr hvt)) hyr)
      (h.convexHull_subset_image hvX hr' (subset_convexHull ℝ _ (htr' hvt)) hyr')
      (sheetCoord.injective ?_)
    rw [hyC, hyC', hPc]
    refine Prod.ext ?_ (by simp [hNl, mul_assoc])
    simp only [R, smul_smul, mul_inv_cancel₀ (show (1 - ε) ≠ 0 by linarith [hε1.2]), one_smul]
    abel
  -- so the weights off the triangle are proportional
  have hbary : ∀ {s : Finset E}, s ∈ K.faces → t ⊆ s → ∀ {x z₁ : E},
      x ∈ convexHull ℝ (t : Set E) → z₁ ∈ convexHull ℝ (s : Set E) → ∀ {τ : ℝ},
      τ ∈ Icc (0 : ℝ) 1 → ∀ u, u ∉ t →
        bary K u ((1 - τ) • x + τ • z₁) = τ * bary K u z₁ := by
    intro s hs hts x z₁ hx hz₁ τ hτ u hu
    have hxs := convexHull_mono (Finset.coe_subset.2 hts) hx
    obtain ⟨h0, h0', h1, hxe⟩ := bary_spec hs hxs
    obtain ⟨k0, k0', k1, hze⟩ := bary_spec hs hz₁
    have hux : bary K u x = 0 := (bary_spec ht.1 hx).2.1 u hu
    have hsum : ∑ e ∈ s, ((1 - τ) * bary K e x + τ * bary K e z₁) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, k1]
      ring
    have he : (1 - τ) • x + τ • z₁ = ∑ e ∈ s, ((1 - τ) * bary K e x + τ * bary K e z₁) • e := by
      simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hxe, hze]
    rw [he, bary_eq hs (fun e _ => add_nonneg (mul_nonneg (sub_nonneg.2 hτ.2) (h0 e))
      (mul_nonneg hτ.1 (k0 e))) hsum]
    split_ifs with hus
    · rw [hux, mul_zero, zero_add]
    · rw [k0' u hus, mul_zero]
  have hscale : ∀ u, u ∉ t → bary K u z = l * bary K u z' := fun u hu => by
    have h1 := hbary hr htr (hcoe ▸ hcm) hzr hεI u hu
    have h2 := hbary hr' htr' (hcoe ▸ hbm) hzr' hεlI u hu
    rw [show (1 - ε) • c + ε • z = y from rfl, hyy,
      show y' = (1 - ε * l) • b + (ε * l) • z' from rfl, h2, mul_assoc] at h1
    exact (mul_left_cancel₀ hε1.1.ne' h1).symm
  have hfib : ∀ {x : E}, x ∈ levelFibre K X t → ∀ {s}, s ∈ K.faces → x ∈ convexHull ℝ (s : Set E) →
      (∀ u ∈ t, bary K u x = 1 / 6) ∧ ∀ {S}, s ⊆ S → t ⊆ S →
        ∑ u ∈ S \ t, bary K u x = 1 / 2 ∧ ∑ u ∈ S, bary K u x • u = x := by
    intro x hx s hs hxs
    obtain ⟨h0, h0', h1, hxe⟩ := bary_spec hs hxs
    have hts := subset_carrier_of_mem_levelPiece hs hxs hx.1
    have hf : s.filter (· ∈ X) = t := by
      refine (Finset.eq_of_subset_of_card_le (fun u hu => Finset.mem_filter.2
        ⟨hts hu, ht.2 hu⟩) ?_).symm
      rw [htc]
      exact h.card_le _ ⟨K.down_closed hs (Finset.filter_subset _ _) ⟨v, Finset.mem_filter.2
        ⟨hts hvt, hvX⟩⟩, fun u hu => (Finset.mem_filter.1 hu).2⟩
    have hhalf : ∑ u ∈ t, bary K u x = 1 / 2 := by
      have := hx.1.1.2
      rwa [weightIn_eq_sum hs hxs, hf] at this
    refine ⟨fun u hu => ?_, fun {S} hsS htS => ?_⟩
    · rw [Finset.sum_congr rfl fun w hw => hx.2 w hw u hu, Finset.sum_const, htc, nsmul_eq_mul]
        at hhalf
      push_cast at hhalf
      linarith
    · have e1 : ∑ u ∈ S, bary K u x = 1 := by
        rw [← Finset.sum_subset hsS fun u _ hu => h0' u hu, h1]
      refine ⟨?_, ?_⟩
      · rw [← Finset.sum_sdiff htS, hhalf] at e1
        linarith
      · rw [← Finset.sum_subset hsS fun u _ hu => by rw [h0' u hu, zero_smul], hxe]
  obtain ⟨hzt, hzS⟩ := hfib hz hr hzr
  obtain ⟨hzt', hzS'⟩ := hfib hz' hr' hzr'
  obtain ⟨hs1, hze⟩ := hzS (S := r ∪ r') Finset.subset_union_left
    (htr.trans Finset.subset_union_left)
  obtain ⟨hs1', hze'⟩ := hzS' (S := r ∪ r') Finset.subset_union_right
    (htr.trans Finset.subset_union_left)
  have hl1 : l = 1 := by
    rw [Finset.sum_congr rfl fun u hu => hscale u (Finset.mem_sdiff.1 hu).2, ← Finset.mul_sum,
      hs1'] at hs1
    linarith
  rw [← hze, ← hze']
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ t
  · rw [hzt u hu, hzt' u hu]
  · rw [hscale u hu, hl1, one_mul]

/-- **The direction identifies the fibre with the circle.** -/
theorem IsSetting.bijOn_cornerDirection [FiniteDimensional ℝ E] (h : IsSetting oW X T K g)
    (hA : IsCornerFrame X (g v) κ A p) (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p) :
    BijOn (cornerDirection A (g v)) (levelFibre K X (Finset.univ.image p)) univ := by
  set t := Finset.univ.image p
  have ht : t ∈ (restrict K X).faces := by convert hp.2
  have hvt : v ∈ t := by simpa [t] using hv
  obtain ⟨θ, hθc, hθb, -, -⟩ := (h.isVertexCut ((restrict K X).down_closed ht
    (Finset.singleton_subset_iff.2 hvt) (Finset.singleton_nonempty v))).exists_halfAngle
      (t := t) ⟨ht, hvt, by simp [t, Finset.card_image_of_injective _ hp.1]⟩
  have hcpt : IsCompact (levelFibre K X t) := by
    exact isCompact_levelFibre h.isManifold.1 ht.2 ⟨v, hvt⟩ h.card_le
  let inv := invFunOn θ (levelFibre K X t)
  have hinv : Continuous inv := by
    rw [← continuousOn_univ, ← hθb.image_eq]
    exact Canon.continuousOn_invFunOn hcpt hθc hθb.injOn
  have hmem : ∀ x, inv x ∈ levelFibre K X t := fun x =>
    hθb.surjOn.mapsTo_invFunOn (mem_univ x)
  refine ⟨mapsTo_univ _ _, h.injOn_cornerDirection hA hp hv, fun x _ => ?_⟩
  obtain ⟨y, hy⟩ := surjective_of_injective_circle
    ((h.continuousOn_cornerDirection hA hp hv).comp_continuous hinv hmem)
    (fun a b e => by
      have := h.injOn_cornerDirection hA hp hv (hmem a) (hmem b) e
      rw [← hθb.surjOn.rightInvOn_invFunOn (mem_univ a),
        ← hθb.surjOn.rightInvOn_invFunOn (mem_univ b)]
      exact congrArg θ this) x
  exact ⟨inv y, hmem y, hy⟩

variable {k : Fin 5 → E}

/-- **The sense of the turning.**  Along the segment of the fibre in a positively listed simplex
a continuous angle of the direction rises exactly when the first three vertices turn positively. -/
theorem IsSetting.strictMonoOn_direction_iff [FiniteDimensional ℝ E] (h : IsSetting oW X T K g)
    (hA : IsCornerFrame X (g v) κ A p) (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p)
    (hk : Injective k) (hσ : Finset.univ.image k ∈ K.faces) (hX : ∀ i, k i ∈ X ↔ (i : ℕ) < 3)
    (hpk : Finset.univ.image p = {k 0, k 1, k 2}) {c₀ : ℝ} (hvol : oW.HasSignedVolume k c₀)
    (hc₀ : 0 < c₀) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioo 0 (1 / 2)))
    (hexp : ∀ c ∈ Ioo (0 : ℝ) (1 / 2),
      Circle.exp (φ c) = cornerDirection A (g v) (sectionFibre k c)) :
    StrictMonoOn φ (Ioo 0 (1 / 2)) ↔
      0 < sheetTurn (LineField.planeCoord (cornerCoord A (g v) (k 0)))
        (LineField.planeCoord (cornerCoord A (g v) (k 1)))
        (LineField.planeCoord (cornerCoord A (g v) (k 2))) := by
  classical
  set σ := Finset.univ.image k
  set D := sheetTurn (LineField.planeCoord (cornerCoord A (g v) (k 0)))
    (LineField.planeCoord (cornerCoord A (g v) (k 1)))
    (LineField.planeCoord (cornerCoord A (g v) (k 2)))
  set t := Finset.univ.image p
  have ht : t ∈ (restrict K X).faces := by convert hp.2
  have hsubσ : t ⊆ σ := by
    rw [hpk]
    simp [σ, Finset.insert_subset_iff]
  have hvt : v ∈ t := by simpa [t] using hv
  have hvX : v ∈ X := ht.2 hvt
  have hks : ∀ i, k i ∈ convexHull ℝ (σ : Set E) := fun i => subset_convexHull ℝ _ (by simp [σ])
  have himg := h.convexHull_subset_image hvX hσ (subset_convexHull ℝ _ (hsubσ hvt))
  obtain ⟨a, ha⟩ := h.exists_affine v hvX σ hσ himg
  set q : Fin 5 → Fin 4 → ℝ := fun i => LineField.cubeCoord (g v) (k i)
  have hq : ∀ i, q i ∈ Icc (-1) 1 ∧ g v (q i) = k i := fun i =>
    IsSetting.cubeCoord_spec (himg (hks i))
  have haff : ∀ w ∈ _root_.stdSimplex ℝ (Fin 5),
      g v (∑ i, w i • q i) = ∑ i, w i • g v (q i) := fun w hw => by
    have hm : ∑ i, w i • k i ∈ convexHull ℝ (σ : Set E) :=
      (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => hks i
    have e : ∑ i, w i • q i = LineField.cubeCoord (g v) (∑ i, w i • k i) := by
      rw [show LineField.cubeCoord (g v) (∑ i, w i • k i) = a (∑ i, w i • k i) from ha hm,
        ← Finset.affineCombination_eq_linear_combination _ _ _ hw.2,
        ← Finset.affineCombination_eq_linear_combination _ k _ hw.2,
        Finset.map_affineCombination _ _ _ hw.2]
      refine congrArg (fun f => Finset.affineCombination ℝ Finset.univ f w) (funext fun i => ?_)
      exact ha (hks i)
    rw [e, (IsSetting.cubeCoord_spec (himg hm)).2]
    simp only [(hq _).2]
  have hne : standardVolume q ≠ 0 := by
    refine standardVolume_ne_zero ?_
    have hi : AffineIndependent ℝ k :=
      hvol.ne_zero_iff.1 hc₀.ne'
    refine affineIndependent_map hi (Set.InjOn.mono (s₂ := convexHull ℝ (σ : Set E))
      (convexHull_min (range_subset_iff.2 hks) (convex_convexHull ℝ _))
      fun x hx y hy e => ?_) fun w hw => ?_
    · exact (IsSetting.cubeCoord_spec (himg hx)).2.symm.trans
        ((congrArg (g v) e).trans (IsSetting.cubeCoord_spec (himg hy)).2)
    · have hm : ∑ i, w i • k i ∈ convexHull ℝ (σ : Set E) :=
        (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => hks i
      show LineField.cubeCoord (g v) _ = ∑ i, w i • LineField.cubeCoord (g v) (k i)
      rw [show LineField.cubeCoord (g v) (∑ i, w i • k i) = a (∑ i, w i • k i) from ha hm,
        ← Finset.affineCombination_eq_linear_combination _ _ _ hw.2,
        Finset.map_affineCombination _ _ _ hw.2,
        Finset.affineCombination_eq_linear_combination _ _ _ hw.2]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Function.comp_apply,
          show a (k i) = LineField.cubeCoord (g v) (k i) from (ha (hks i)).symm]
  set Z : E → ℂ := cornerNormal A (g v)
  have hZ0 : ∀ i : Fin 5, (i : ℕ) < 3 → Z (k i) = 0 := fun i hi => by
    have hm : k i ∈ convexHull ℝ (range p) := subset_convexHull ℝ _ (by
      have : k i ∈ t := by rw [hpk]; fin_cases i <;> simp at hi <;> simp
      simpa [t] using this)
    have := hA.inSheet _ hm
    exact Complex.ext this.1 this.2.1
  have hvolA : standardVolume (fun i => A (q i)) = D * (conj (Z (k 3)) * Z (k 4)).im := by
    rw [standardVolume, ← det_sheetRows _ _ _ (LineField.planeCoord (cornerCoord A (g v) (k 3)))
      (LineField.planeCoord (cornerCoord A (g v) (k 4)))]
    congr 1
    ext i l
    have h0 : ∀ i : Fin 5, (i : ℕ) < 3 → A (LineField.cubeCoord (g v) (k i)) 2 = 0 ∧
        A (LineField.cubeCoord (g v) (k i)) 3 = 0 := fun i hi =>
      ⟨congrArg Complex.re (hZ0 i hi), congrArg Complex.im (hZ0 i hi)⟩
    obtain ⟨a2, a3⟩ := h0 0 (by decide)
    obtain ⟨b2, b3⟩ := h0 1 (by decide)
    obtain ⟨c2, c3⟩ := h0 2 (by decide)
    fin_cases i <;> fin_cases l <;>
      (simp [q, cornerCoord, LineField.planeCoord, Z, cornerNormal, normalCoord]
       try first | rfl | assumption)
  have hpos : 0 < standardVolume q := by
    have h1 := (h.isPositiveCube v hvX).2.2 q c₀ (fun i => (hq i).1) haff
      (by simpa only [(hq _).2] using hvol)
    exact (nonneg_of_mul_nonneg_left h1 hc₀).lt_of_ne' hne
  have hDK : 0 < D * (conj (Z (k 3)) * Z (k 4)).im := by
    rw [← hvolA, show (fun i => A (q i)) = fun i => A.toAffineMap (q i) from rfl,
      standardVolume_affineMap]
    exact mul_pos hA.frame.det_pos hpos
  -- the coordinate along the segment
  obtain ⟨b, hb, hb0⟩ := h.exists_affine_cornerNormal hA hp hv hσ hsubσ
  have hseg : ∀ c ∈ Icc (0 : ℝ) (1 / 2),
      Z (sectionFibre k c) = (1 / 2 - c) • Z (k 3) + c • Z (k 4) := by
    rintro c ⟨h0, h1⟩
    set w := sectionWeight (!₂[1 / 3, 1 / 3, c] : EuclideanSpace ℝ (Fin 3))
    have hw : ∀ i, 0 ≤ w i := fun i => by
      fin_cases i <;> simp [w, sectionWeight] <;> linarith
    have hm := (bary_sectionPoint (u := !₂[1 / 3, 1 / 3, c]) hk hσ hw).1
    show cornerNormal A (g v) (sectionFibre k c) = _
    rw [sectionFibre, hb hm, sectionPoint_eq,
      ← Finset.affineCombination_eq_linear_combination _ _ _ (sum_sectionWeight _),
      Finset.map_affineCombination _ _ _ (sum_sectionWeight _),
      Finset.affineCombination_eq_linear_combination _ _ _ (sum_sectionWeight _)]
    simp only [Function.comp_apply, ← hb (hks _)]
    simp [Fin.sum_univ_five, show cornerNormal A (g v) = Z from rfl, hZ0, sectionWeight]
  have hturn : ∀ c ∈ Ioo (0 : ℝ) (1 / 2), ∀ c' ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ m : ℝ, 0 < m ∧ Real.sin (φ c' - φ c) = m * (c' - c) * (conj (Z (k 3)) * Z (k 4)).im := by
    intro c hc c' hc'
    have hn : ∀ d ∈ Ioo (0 : ℝ) (1 / 2), Z (sectionFibre k d) ≠ 0 := fun d hd =>
      h.cornerNormal_ne_zero hA hp hv (show sectionFibre k d ∈ levelFibre K X t by
        rw [hpk]; exact sectionFibre_mem hk hσ hX (Ioo_subset_Icc_self hd))
    refine ⟨(‖Z (sectionFibre k c)‖)⁻¹ * (‖Z (sectionFibre k c')‖)⁻¹ * (1 / 2), ?_, ?_⟩
    · exact mul_pos (mul_pos (inv_pos.2 (norm_pos_iff.2 (hn c hc)))
        (inv_pos.2 (norm_pos_iff.2 (hn c' hc')))) one_half_pos
    · have e : Real.sin (φ c' - φ c) =
          (conj (Circle.exp (φ c) : ℂ) * Circle.exp (φ c')).im := by
        rw [Circle.coe_exp, Circle.coe_exp, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.exp_ofReal_mul_I_im, Real.sin_sub]
        ring
      rw [e, hexp c hc, hexp c' hc', coe_cornerDirection (hn c hc), coe_cornerDirection (hn c' hc'),
        show cornerNormal A (g v) = Z from rfl, hseg c (Ioo_subset_Icc_self hc),
        hseg c' (Ioo_subset_Icc_self hc')]
      exact im_conj_mul_segment _ _ _ _ _ _
  have hinj : InjOn φ (Ioo 0 (1 / 2)) := fun c hc c' hc' e => by
    obtain ⟨m, hm, hs⟩ := hturn c hc c' hc'
    rw [e, sub_self, Real.sin_zero] at hs
    have hK : (conj (Z (k 3)) * Z (k 4)).im ≠ 0 := fun h0 => by simp [h0] at hDK
    rcases mul_eq_zero.1 hs.symm with h | h
    · exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hm.ne')).symm
    · exact absurd h hK
  -- two close points
  have h14 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.1 (hφ (1 / 4) h14) 1 one_pos
  set c' : ℝ := 1 / 4 + min (δ / 2) (1 / 8) with hc'e
  have hlt : 1 / 4 < c' := by
    have : (0 : ℝ) < min (δ / 2) (1 / 8) := by positivity
    linarith [hc'e]
  have hc' : c' ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨by linarith, by linarith [hc'e, min_le_right (δ / 2) (1 / 8 : ℝ)]⟩
  have hd : |φ c' - φ (1 / 4)| < 1 := hball hc' (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith [hc'e, min_le_left (δ / 2) (1 / 8 : ℝ)])
  obtain ⟨m, hm, hs⟩ := hturn _ h14 c' hc'
  have hiff : φ (1 / 4) < φ c' ↔ 0 < (conj (Z (k 3)) * Z (k 4)).im := by
    have hmc : 0 < m * (c' - 1 / 4) := mul_pos hm (sub_pos.2 hlt)
    constructor
    · intro hlt'
      refine pos_of_mul_pos_right (hs ▸ ?_) hmc.le
      exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hlt')
        (by linarith [abs_lt.1 hd, Real.two_le_pi])
    · intro hK
      by_contra hn
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2 (not_lt.1 hn))
        (by linarith [abs_lt.1 hd, Real.two_le_pi])
      nlinarith [mul_pos hmc hK]
  rcases hφ.strictMonoOn_of_injOn_Ioo (by norm_num) hinj with hm' | hm'
  · refine iff_of_true hm' (pos_of_mul_pos_left hDK (hiff.1 (hm' h14 hc' hlt)).le)
  · refine iff_of_false (fun hh => (hm' h14 hc' hlt).not_gt (hh h14 hc' hlt)) fun hD => ?_
    exact (hm' h14 hc' hlt).not_gt (hiff.2 (pos_of_mul_pos_right hDK hD.le))

end Canon.ShadowRow

end
