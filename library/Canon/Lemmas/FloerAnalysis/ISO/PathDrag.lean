/-
Dragging a point along a path by diffeomorphisms supported in an open set.
-/
import Canon.Lemmas.Manifold.ChartHomotopy
import Canon.Lemmas.Manifold.ChartExtension
import Canon.Lemmas.Analysis.BumpTranslation
import Canon.Lemmas.Analysis.SmoothReparam
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Subpath

/-!
# Dragging along paths with support

On a finite-dimensional manifold without boundary a path in an open set `W` is, up to homotopy,
the track of its start under a smooth family of diffeomorphisms which begins at the identity and
fixes every point outside `W`.  The inverse diffeomorphisms also form a smooth family.

## Main results

* `FloerAnalysis.Isotopy.exists_drag`: the statement above.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace FloerAnalysis.Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of diffeomorphisms from the identity, with smooth family of inverses, fixed
outside `W`, that drags the start of the path `γ` along a path homotopic to it. -/
structure Drag (W : Set M) {x y : M} (γ : Path x y) where
  /-- The family. -/
  map : ℝ → M ≃ₘ⟮I, I⟯ M
  contMDiff_map : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => map p.1 p.2
  contMDiff_symm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => (map p.1).symm p.2
  map_zero : ∀ z, map 0 z = z
  map_of_notMem : ∀ t, ∀ z ∉ W, map t z = z
  /-- The track of the start. -/
  track : Path x y
  track_eq : ∀ t : unitInterval, track t = map t x
  homotopic : track.Homotopic γ

variable {I} {W : Set M} {x y z : M}

/-- The inverse maps fix the points outside the support. -/
theorem Drag.symm_of_notMem {γ : Path x y} (F : Drag I W γ) (t : ℝ) {w : M} (hw : w ∉ W) :
    (F.map t).symm w = w := by
  conv_lhs => rw [← F.map_of_notMem t w hw]
  exact (F.map t).toEquiv.symm_apply_apply w

/-- At the time one the start is at the end of the path. -/
theorem Drag.map_one {γ : Path x y} (F : Drag I W γ) : F.map 1 x = y := by
  have := F.track_eq 1
  rw [F.track.target] at this
  simpa using this.symm

/-- A path homotopic to a dragged one is dragged. -/
def Drag.congr {γ γ' : Path x y} (F : Drag I W γ) (h : γ.Homotopic γ') : Drag I W γ' :=
  { F with homotopic := F.homotopic.trans h }

/-- Two drags, one after the other. -/
theorem Drag.trans {p : Path x y} {q : Path y z} (F : Drag I W p) (L : Drag I W q) :
    Nonempty (Drag I W (p.trans q)) := by
  have h01 : (0 : ℝ) < 1 / 2 := by norm_num
  have h12 : (1 / 2 : ℝ) < 1 := by norm_num
  set s₁ : ℝ → ℝ := SmoothReparam.step 0 (1 / 2) with hs₁
  set s₂ : ℝ → ℝ := SmoothReparam.step (1 / 2) 1 with hs₂
  have hs₁c : ContDiff ℝ ∞ s₁ := SmoothReparam.contDiff_step _ _
  have hs₂c : ContDiff ℝ ∞ s₂ := SmoothReparam.contDiff_step _ _
  have h₁₀ : s₁ 0 = 0 := SmoothReparam.step_of_le h01 le_rfl
  have h₂₀ : s₂ 0 = 0 := SmoothReparam.step_of_le h12 h01.le
  have h₁₁ : s₁ 1 = 1 := SmoothReparam.step_of_ge h01 h12.le
  have h₂₁ : s₂ 1 = 1 := SmoothReparam.step_of_ge h12 le_rfl
  let ρ : unitInterval → unitInterval := fun t => ⟨(s₁ t + s₂ t) / 2, by
    have a1 := SmoothReparam.step_nonneg 0 (1 / 2) (t : ℝ)
    have a2 := SmoothReparam.step_le_one 0 (1 / 2) (t : ℝ)
    have a3 := SmoothReparam.step_nonneg (1 / 2) 1 (t : ℝ)
    have a4 := SmoothReparam.step_le_one (1 / 2) 1 (t : ℝ)
    constructor <;> simp only [hs₁, hs₂] <;> linarith⟩
  have hρc : Continuous ρ := by
    apply Continuous.subtype_mk
    exact ((hs₁c.continuous.comp continuous_subtype_val).add
      (hs₂c.continuous.comp continuous_subtype_val)).div_const 2
  have hρ0 : ρ 0 = 0 := by ext; simp [ρ, h₁₀, h₂₀]
  have hρ1 : ρ 1 = 1 := by ext; simp [ρ, h₁₁, h₂₁]
  have hS₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × M => s₁ w.1) :=
    hs₁c.contMDiff.comp contMDiff_fst
  have hS₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × M => s₂ w.1) :=
    hs₂c.contMDiff.comp contMDiff_fst
  refine ⟨{
    map := fun t => (F.map (s₁ t)).trans (L.map (s₂ t))
    contMDiff_map := L.contMDiff_map.comp
      (hS₂.prodMk (F.contMDiff_map.comp (hS₁.prodMk contMDiff_snd)))
    contMDiff_symm := F.contMDiff_symm.comp
      (hS₁.prodMk (L.contMDiff_symm.comp (hS₂.prodMk contMDiff_snd)))
    map_zero := fun w => by
      show L.map (s₂ 0) (F.map (s₁ 0) w) = w
      rw [h₁₀, h₂₀, F.map_zero, L.map_zero]
    map_of_notMem := fun t w hw => by
      show L.map (s₂ t) (F.map (s₁ t) w) = w
      rw [F.map_of_notMem _ w hw, L.map_of_notMem _ w hw]
    track := (F.track.trans L.track).reparam ρ hρc hρ0 hρ1
    track_eq := fun t => ?_
    homotopic := ?_ }⟩
  · show (F.track.trans L.track) (ρ t) = L.map (s₂ t) (F.map (s₁ t) x)
    rw [Path.trans_apply]
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · have e2 : s₂ t = 0 := SmoothReparam.step_of_le h12 ht
      have hle : ((ρ t : unitInterval) : ℝ) ≤ 1 / 2 := by
        show (s₁ t + s₂ t) / 2 ≤ 1 / 2
        have a2 := SmoothReparam.step_le_one 0 (1 / 2) (t : ℝ)
        rw [e2]
        simp only [hs₁]
        linarith
      rw [dif_pos hle, F.track_eq, e2, L.map_zero]
      show F.map (2 * ((s₁ t + s₂ t) / 2)) x = F.map (s₁ t) x
      rw [show (2 : ℝ) * ((s₁ t + s₂ t) / 2) = s₁ t by rw [e2]; ring]
    · have e1 : s₁ t = 1 := SmoothReparam.step_of_ge h01 ht
      rw [e1, F.map_one]
      split_ifs with hle
      · have e2 : s₂ t = 0 := by
          have hle' : (s₁ t + s₂ t) / 2 ≤ 1 / 2 := hle
          have a3 := SmoothReparam.step_nonneg (1 / 2) 1 (t : ℝ)
          rw [e1] at hle'
          simp only [hs₂] at hle' ⊢
          linarith
        rw [F.track_eq, e2, L.map_zero]
        show F.map (2 * ((s₁ t + s₂ t) / 2)) x = y
        rw [show (2 : ℝ) * ((s₁ t + s₂ t) / 2) = 1 by rw [e1, e2]; ring, F.map_one]
      · rw [L.track_eq]
        show L.map (2 * ((s₁ t + s₂ t) / 2) - 1) y = L.map (s₂ t) y
        rw [show (2 : ℝ) * ((s₁ t + s₂ t) / 2) - 1 = s₂ t by rw [e1]; ring]
  · exact (Path.Homotopic.trans
      ⟨(Path.Homotopy.reparam (F.track.trans L.track) ρ hρc hρ0 hρ1).symm⟩
      (F.homotopic.hcomp L.homotopic))

/-- The constant path is dragged by the identity. -/
def Drag.refl (W : Set M) (x : M) : Drag I W (Path.refl x) where
  map := fun _ => Diffeomorph.refl I M ∞
  contMDiff_map := contMDiff_snd
  contMDiff_symm := contMDiff_snd
  map_zero _ := rfl
  map_of_notMem _ _ _ := rfl
  track := Path.refl x
  track_eq _ := rfl
  homotopic := Path.Homotopic.refl _

variable [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- Pushes supported in `W` along all small vectors of the chart at `a`. -/
theorem exists_pushFamily (hW : IsOpen W) {a : M} (ha : a ∈ W) :
    ∃ (ε : ℝ) (Φ : E → M ≃ₘ⟮I, I⟯ M), 0 < ε ∧
      ContMDiff (𝓘(ℝ, E).prod I) I ∞ (fun p : E × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, E).prod I) I ∞ (fun p : E × M => (Φ p.1).symm p.2) ∧
      (∀ v, ∀ w ∉ W, Φ v w = w) ∧
      (∀ v, ‖v‖ ≤ ε → Φ v a = (extChartAt I a).symm (extChartAt I a a + v)) ∧
      closedBall (extChartAt I a a) ε ⊆ (extChartAt I a).target := by
  have hai : I.IsInteriorPoint a := BoundarylessManifold.isInteriorPoint
  set φ := extChartAt I a with hφ
  set c := φ a with hc
  have hnhds : φ.target ∈ 𝓝 c := by
    have h1 : φ.target ∈ 𝓝[range I] c := extChartAt_target_mem_nhdsWithin a
    have h2 : range I ∈ 𝓝 c := range_mem_nhds_isInteriorPoint hai
    rwa [nhdsWithin_eq_nhds.2 h2] at h1
  have hpre : φ.symm ⁻¹' W ∈ 𝓝 c := extChartAt_preimage_mem_nhds (hW.mem_nhds ha)
  obtain ⟨R, hR, hRsub⟩ :=
    nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hnhds hpre)
  obtain ⟨ε₀, T, hε₀, hTs, hTs', hTid, hTtr, -⟩ :=
    BumpTranslation.exists_family c (r := R / 2) (by positivity)
  set ε := min ε₀ (R / 2) with hεdef
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  set K : Set E := closedBall c R with hK
  have hKt : K ⊆ φ.target := fun v hv => (hRsub hv).1
  have hidK : ∀ v w, w ∉ K → T v w = w := fun v w hw => hTid v w fun h =>
    hw (ball_subset_closedBall (by rwa [show 2 * (R / 2) = R by ring] at h))
  have hidK' : ∀ v w, w ∉ K → (T v).symm w = w := fun v w hw => by
    rw [Homeomorph.symm_apply_eq]
    exact (hidK v w hw).symm
  have hmapK : ∀ v w, w ∈ K → T v w ∈ K := fun v w hw => by
    by_contra h
    have h2 := (T v).injective (hidK v _ h)
    rw [h2] at h
    exact h hw
  have hmapK' : ∀ v w, w ∈ K → (T v).symm w ∈ K := fun v w hw => by
    by_contra h
    have h1 := hidK v _ h
    rw [Homeomorph.apply_symm_apply] at h1
    rw [← h1] at h
    exact h hw
  have hG : ContMDiff (𝓘(ℝ, E).prod I) I ∞
      (fun p : E × M => Manifold.chartExtend I a K (fun w => T p.1 w) p.2) :=
    Manifold.contMDiff_chartExtend (isCompact_closedBall _ _) hKt hTs hidK hmapK
  have hG' : ContMDiff (𝓘(ℝ, E).prod I) I ∞
      (fun p : E × M => Manifold.chartExtend I a K (fun w => (T p.1).symm w) p.2) :=
    Manifold.contMDiff_chartExtend (isCompact_closedBall _ _) hKt hTs' hidK' hmapK'
  let Φ : E → M ≃ₘ⟮I, I⟯ M := fun v =>
    { toFun := Manifold.chartExtend I a K (fun w => T v w)
      invFun := Manifold.chartExtend I a K (fun w => (T v).symm w)
      left_inv := Manifold.chartExtend_chartExtend hKt (hmapK v) (T v).symm_apply_apply
      right_inv := Manifold.chartExtend_chartExtend hKt (hmapK' v) (T v).apply_symm_apply
      contMDiff_toFun := hG.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hG'.comp (contMDiff_const.prodMk contMDiff_id) }
  have hΦW : ∀ v, ∀ w ∉ W, Φ v w = w := fun v w hw =>
    Manifold.chartExtend_of_notMem (by rintro ⟨u, hu, rfl⟩; exact hw (hRsub hu).2)
  have hΦa : ∀ v, ‖v‖ ≤ ε → Φ v a = φ.symm (c + v) := fun v hv => by
    show Manifold.chartExtend I a K (fun w => T v w) a = _
    rw [Manifold.chartExtend_of_mem_source (hidK v) (mem_extChartAt_source a)]
    show φ.symm (T v c) = _
    rw [hTtr v (hv.trans (min_le_left _ _)) c (mem_closedBall_self (by positivity))]
  exact ⟨ε, Φ, hε, hG, hG', hΦW, hΦa, fun v hv =>
    hKt (closedBall_subset_closedBall ((min_le_right _ _).trans (by linarith)) hv)⟩

/-- Short paths are dragged. -/
theorem exists_drag_local (hW : IsOpen W) {a : M} (ha : a ∈ W) :
    ∃ V ∈ 𝓝 a, IsOpen V ∧ ∀ (x y : M) (q : Path x y), (∀ t, q t ∈ V) →
      Nonempty (Drag I W q) := by
  obtain ⟨ε, Φ, hε, hG, hG', hΦW, hΦa, hεt⟩ := exists_pushFamily (I := I) hW ha
  set φ := extChartAt I a with hφ
  set c := φ a with hc
  refine ⟨φ.source ∩ φ ⁻¹' ball c ε, ?_, isOpen_extChartAt_preimage' a isOpen_ball,
    fun x y q hq => ?_⟩
  · exact (isOpen_extChartAt_preimage' a isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source a, mem_ball_self hε⟩
  have hx := hq 0
  rw [q.source] at hx
  have hy := hq 1
  rw [q.target] at hy
  set vx : E := φ x - c with hvx
  set vy : E := φ y - c with hvy
  have hnorm : ∀ u : M, u ∈ φ.source ∩ φ ⁻¹' ball c ε → ‖φ u - c‖ ≤ ε := fun u hu => by
    rw [← dist_eq_norm]
    exact (mem_ball.1 hu.2).le
  have hΦvx : Φ vx a = x := by
    rw [hΦa vx (hnorm x hx), hvx, add_sub_cancel, φ.left_inv hx.1]
  have hΦvy : Φ vy a = y := by
    rw [hΦa vy (hnorm y hy), hvy, add_sub_cancel, φ.left_inv hy.1]
  let w : ℝ → E := fun t => vx + SmoothReparam.step 0 1 t • (vy - vx)
  have hwc : ContDiff ℝ ∞ w :=
    contDiff_const.add ((SmoothReparam.contDiff_step 0 1).smul contDiff_const)
  have hwle : ∀ t, ‖w t‖ ≤ ε := fun t => by
    have e : w t = (1 - SmoothReparam.step 0 1 t) • vx + SmoothReparam.step 0 1 t • vy := by
      simp only [w]
      module
    refine mem_closedBall_zero_iff.1 ?_
    rw [e]
    exact convex_closedBall (0 : E) ε (mem_closedBall_zero_iff.2 (hnorm x hx))
      (mem_closedBall_zero_iff.2 (hnorm y hy)) (sub_nonneg.2 (SmoothReparam.step_le_one 0 1 t))
      (SmoothReparam.step_nonneg 0 1 t) (by ring)
  have hw0 : w 0 = vx := by simp [w, SmoothReparam.step_of_le zero_lt_one le_rfl]
  have hw1 : w 1 = vy := by simp [w, SmoothReparam.step_of_ge zero_lt_one le_rfl]
  have hwS : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => w p.1) :=
    hwc.contMDiff.comp contMDiff_fst
  let F : ℝ → M ≃ₘ⟮I, I⟯ M := fun t => (Φ vx).symm.trans (Φ (w t))
  have hFx : ∀ t, F t x = φ.symm (c + w t) := fun t => by
    show Φ (w t) ((Φ vx).symm x) = _
    rw [show (Φ vx).symm x = a from (Φ vx).toEquiv.symm_apply_eq.2 hΦvx.symm,
      hΦa _ (hwle t)]
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => F p.1 p.2 :=
    hG.comp (f := fun p : ℝ × M => (w p.1, (Φ vx).symm p.2))
      (hwS.prodMk ((Φ vx).symm.contMDiff.comp contMDiff_snd))
  have hFs' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => (F p.1).symm p.2 :=
    (Φ vx).contMDiff.comp (f := fun p : ℝ × M => (Φ (w p.1)).symm p.2)
      (hG'.comp (f := fun p : ℝ × M => (w p.1, p.2)) (hwS.prodMk contMDiff_snd))
  have hpc : Continuous fun t : unitInterval => F (t : ℝ) x :=
    hFs.continuous.comp (f := fun t : unitInterval => ((t : ℝ), x))
      (continuous_subtype_val.prodMk continuous_const)
  have hF0x : F 0 x = x := by
    rw [hFx, hw0, hvx, add_sub_cancel, φ.left_inv hx.1]
  have hF1x : F 1 x = y := by
    rw [hFx, hw1, hvy, add_sub_cancel, φ.left_inv hy.1]
  obtain ⟨p, hp⟩ : ∃ p : Path x y, ∀ t : unitInterval, p t = F (t : ℝ) x :=
    ⟨⟨⟨fun t => F (t : ℝ) x, hpc⟩, by simpa using hF0x, by simpa using hF1x⟩, fun t => rfl⟩
  refine ⟨{
    map := F
    contMDiff_map := hFs
    contMDiff_symm := hFs'
    map_zero := fun u => ?_
    map_of_notMem := fun t u hu => ?_
    track := p
    track_eq := hp
    homotopic := ?_ }⟩
  · show Φ (w 0) ((Φ vx).symm u) = u
    rw [hw0]
    exact (Φ vx).toEquiv.apply_symm_apply u
  · show Φ (w t) ((Φ vx).symm u) = u
    rw [show (Φ vx).symm u = u from (Φ vx).toEquiv.symm_apply_eq.2 (hΦW vx u hu).symm]
    exact hΦW _ u hu
  · apply Path.homotopic_of_extChartAt_mem_convex a (convex_closedBall c ε) hεt
    · intro t
      rw [hp t, hFx]
      have hmem : c + w t ∈ closedBall c ε := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hwle t
      exact ⟨φ.map_target (hεt hmem), by rw [φ.right_inv (hεt hmem)]; exact hmem⟩
    · intro t
      exact ⟨(hq t).1, ball_subset_closedBall (hq t).2⟩

/-- **Dragging a point along a path in an open set.**  Every path in an open set `W` is, up to
homotopy, the track of its start under a smooth family of diffeomorphisms that begins at the
identity and fixes the points outside `W`. -/
theorem exists_drag (hW : IsOpen W) {x y : M} (q : Path x y) (hq : ∀ t, q t ∈ W) :
    Nonempty (Drag I W q) := by
  choose V hVn hVo hloc using fun s : unitInterval => exists_drag_local (I := I) hW (hq s)
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, htc⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun s => q ⁻¹' V s)
      (fun s => (hVo s).preimage q.continuous)
      (fun s _ => mem_iUnion.2 ⟨s, show q s ∈ V s from mem_of_mem_nhds (hVn s)⟩)
  have key : ∀ k, Nonempty (Drag I W (q.subpath 0 (t k))) := by
    intro k
    induction k with
    | zero =>
      rw [ht0, Path.subpath_self]
      exact ⟨Drag.refl W _⟩
    | succ k ih =>
      obtain ⟨F⟩ := ih
      obtain ⟨a, ha⟩ := htc k
      have hsub : ∀ s, q.subpath (t k) (t (k + 1)) s ∈ V a := fun s => by
        have h1 : Set.Icc.convexComb (t k) (t (k + 1)) s ∈ Set.uIcc (t k) (t (k + 1)) := by
          rw [← Path.range_subpathAux]
          exact mem_range_self s
        rw [Set.uIcc_of_le (htm (Nat.le_succ k))] at h1
        exact ha h1
      obtain ⟨L⟩ := hloc a _ _ (q.subpath (t k) (t (k + 1))) hsub
      obtain ⟨K⟩ := F.trans L
      exact ⟨K.congr ⟨Path.Homotopy.subpathTransSubpath q 0 (t k) (t (k + 1))⟩⟩
  obtain ⟨F⟩ := key n
  have htn : t n = 1 := hn n le_rfl
  have hy : y = q (t n) := by rw [htn]; exact q.target.symm
  refine ⟨{
    map := F.map
    contMDiff_map := F.contMDiff_map
    contMDiff_symm := F.contMDiff_symm
    map_zero := F.map_zero
    map_of_notMem := F.map_of_notMem
    track := F.track.cast q.source.symm hy
    track_eq := fun s => ?_
    homotopic := ?_ }⟩
  · rw [Path.cast_coe, F.track_eq]
    exact congrArg (F.map s) q.source
  · refine (F.homotopic.pathCast q.source.symm hy).trans ?_
    have e : (q.subpath 0 (t n)).cast q.source.symm hy = q := by
      ext s
      simp [Path.subpath, htn]
    rw [e]

end FloerAnalysis.Isotopy
