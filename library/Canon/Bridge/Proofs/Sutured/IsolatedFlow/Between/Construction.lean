/-
The data between the edges exist.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.TubeField
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Basic
import Canon.Lemmas.Manifold.RegularLevelTube.Fields
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# The data between the edges exist

A tube about a sheet, a flow along the sheet and a sign that is constant across the sheet next to
the rim and exact there give data between the edges whose base field is in the tube the spread of
the field of the sheet plus half the field across.  Elsewhere next to the edge the condition on the
base field prescribes its rate along the gauge times the height, so local solutions blend to a
global one.

## Main definitions

* `Canon.Sutured.SheetTube.narrow`, `Canon.Sutured.SheetFlow.ofMap`

## Main results

* `Canon.Sutured.SheetFlow.exists_betweenData`
-/

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A tube read for a map with the same angle and the same values on the side, with a smaller
width. -/
def SheetTube.narrow {h : N → ℝ} {φ ψ : N → ℂ} (T : SheetTube h φ) {w : ℝ} (hw0 : 0 < w)
    (hw : w ≤ T.width) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ) (hside : ∀ x, 0 ≤ h x → ψ x = φ x)
    (harg : ∀ x, (ψ x).arg = (φ x).arg)
    (hslit : ∀ x, φ x ∈ Complex.slitPlane → ψ x ∈ Complex.slitPlane) : SheetTube h ψ where
  field := T.field
  flow := T.flow
  domain := T.domain
  width := w
  depth := T.depth
  contMDiff_field := T.contMDiff_field
  isFlow := T.isFlow
  isOpen_domain := T.isOpen_domain
  width_pos := hw0
  width_lt_one := hw.trans_lt T.width_lt_one
  depth_pos := T.depth_pos
  contMDiff_height := T.contMDiff_height
  contMDiff_map := hψ
  norm_eq_one x hx := by rw [hside x hx]; exact T.norm_eq_one x hx
  mem_slitPlane x hx := hslit x (T.mem_slitPlane x hx)
  rate_angle x hx := by simp only [harg]; exact T.rate_angle x hx
  rate_height := T.rate_height
  segment x hx h1 t ht := T.segment x hx (hside x hx ▸ h1) t (ht.trans hw)
  cover y hy ha := by
    simp only [harg] at ha ⊢
    obtain ⟨h1, h2, h3⟩ := T.cover y hy (ha.trans hw)
    exact ⟨h1, h2, (hside _ h2).trans h3⟩

namespace SheetFlow

variable {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {φ ψ : N → ℂ}

/-- A flow along a sheet read for a map with the same values on the side and the same differential
of the imaginary part on the sheet. -/
def ofMap (G : SheetFlow o h s φ) (hside : ∀ x, 0 ≤ h x → ψ x = φ x)
    (him : ∀ x, 0 ≤ h x → φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x) : SheetFlow o h s ψ where
  field := G.field
  height := G.height
  size := G.size
  saddle := G.saddle
  chart := G.chart
  contMDiff_field := G.contMDiff_field
  contMDiff_height := G.contMDiff_height
  tangent x hx h1 := by
    rw [hside x hx] at h1
    rw [rateAlong, him x hx h1]
    exact G.tangent x hx h1
  rate_rim := by
    obtain ⟨c, hc, hr⟩ := G.rate_rim
    exact ⟨c, hc, fun x hx h1 => hr x hx (hside x hx.ge ▸ h1)⟩
  rate_sign x hx h1 := G.rate_sign x hx (hside x hx.ge ▸ h1)
  height_rim x hx h1 := G.height_rim x hx (hside x hx.ge ▸ h1)
  increases x hx h1 := G.increases x hx (hside x hx ▸ h1)
  injective := G.injective
  saddle_mem z := by
    rw [hside _ (G.saddle_mem z).1.le]
    exact G.saddle_mem z
  chart_mem := G.chart_mem
  chart_positive := G.chart_positive
  chart_sheet z q hq := by
    rw [hside q (G.chart_sheet z q hq).1.le]
    exact G.chart_sheet z q hq
  chart_field z q hq h1 := G.chart_field z q hq (hside q (G.chart_sheet z q hq).1.le ▸ h1)
  no_connection z z' q hq h1 := by
    obtain ⟨⟨c, -, hpos, hc0, -⟩, -⟩ := id hq
    exact G.no_connection z z' q hq (hside q (hc0 ▸ (hpos 0 self_mem_Iic)).le ▸ h1)

/-- The open sheet off the separatrices is the same for both maps. -/
theorem regular_ofMap (G : SheetFlow o h s φ) (hside : ∀ x, 0 ≤ h x → ψ x = φ x)
    (him : ∀ x, 0 ≤ h x → φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x) :
    (G.ofMap hside him).regular = G.regular := by
  ext x
  exact and_congr_left' (and_congr_right fun hx => by rw [hside x hx.le])

/-- The vanishing pattern is the same for both maps. -/
theorem HasVanishingPattern.ofMap {G : SheetFlow o h s φ} (hG : G.HasVanishingPattern)
    (hside : ∀ x, 0 ≤ h x → ψ x = φ x)
    (him : ∀ x, 0 ≤ h x → φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x) :
    (G.ofMap hside him).HasVanishingPattern := by
  have e := G.regular_ofMap hside him
  intro d k hd hd0 hk
  obtain ⟨h1, h2, h3⟩ := hd
  rw [e] at h1 h2 h3 hd0 ⊢
  exact hG d k ⟨h1, fun q hq h1q => h2 q hq ((hside q hq.ge).trans h1q), h3⟩ hd0 hk

end SheetFlow

/-- A map to the plane of norm one on a closed set is changed by a positive factor to one that is
smooth and of norm one near that set. -/
theorem exists_unit_map [T2Space N] [CompactSpace N] {φ : N → ℂ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {K : Set N} (hK : IsClosed K)
    (hn : ∀ x ∈ K, ‖φ x‖ = 1) :
    ∃ g : N → ℝ, (∀ x, 0 < g x) ∧ (∀ x ∈ K, g x = 1) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ‖(g y : ℂ) * φ y‖ = 1 := by
  set V := {x | φ x ≠ 0}
  have hV : IsOpen V := isOpen_ne.preimage hφ.continuous
  have hKV : ∀ x ∈ K, φ x ≠ 0 := fun x hx h0 => by simpa [h0] using hn x hx
  obtain ⟨a, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hV.isClosed_compl hK (disjoint_left.2 fun x hx hxK => hx (hKV x hxK))
  obtain ⟨O, hO, hVO, hO0⟩ := eventually_nhdsSet_iff_exists.1 h0
  refine ⟨fun y => 1 + a y * (‖φ y‖⁻¹ - 1), fun x => ?_, fun x hx => by simp [hn x hx],
    fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨hx0, hx1⟩ := h01 x
    by_cases hxV : x ∈ V
    · have hi : 0 < ‖φ x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hxV)
      rcases hx1.eq_or_lt with e | e
      · simp only [e]; linarith
      · nlinarith [mul_nonneg hx0 hi.le]
    · simp [hO0 x (hVO hxV)]
  · by_cases hxV : x ∈ V
    · exact contMDiffAt_const.add ((a.contMDiff x).mul
        ((((contDiffAt_norm ℝ hxV).inv (norm_ne_zero_iff.2 hxV)).contMDiffAt.comp x
          (hφ x)).sub contMDiffAt_const))
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds (hVO hxV)] with y hy
      simp [hO0 y hy]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 h1 x hx, hV.mem_nhds (hKV x hx)] with y hy hyV
    rw [hy, one_mul, add_sub_cancel, norm_mul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hyV)]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] in
/-- For a point of the circle the angle is small exactly where the real part is large. -/
theorem abs_arg_le_iff {φ : N → ℂ} {x : N} (hn : ‖φ x‖ = 1) {w : ℝ} (hw : w ∈ Icc 0 Real.pi) :
    |(φ x).arg| ≤ w ↔ Real.cos w ≤ (φ x).re := by
  have hne : φ x ≠ 0 := fun h0 => by simp [h0] at hn
  have hre : (φ x).re = Real.cos |(φ x).arg| := by
    rw [Real.cos_abs, Complex.cos_arg hne, hn, div_one]
  rw [hre, Real.strictAntiOn_cos.le_iff_ge hw ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩]

/-- A point where two functions have independent differentials, or one a differential that is not
zero, has near it a field with prescribed rates. -/
private theorem exists_local_field {j : ℕ} {f : Fin j → N → ℝ}
    (hf : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f l)) {x : N}
    (hreg : ∀ w : Fin j → ℝ, ∃ v : EuclideanSpace ℝ (Fin 3),
      ∀ l, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f l) x v = w l)
    {c : Fin j → N → ℝ} (hc : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c l)) :
    ∃ U ∈ 𝓝 x, ∃ Z : N → EuclideanSpace ℝ (Fin 3),
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ y ∈ U, ∀ l, rateAlong Z (f l) y = c l y := by
  obtain ⟨U, hU, hZ⟩ := Manifold.exists_local_fields_mfderiv_eq_single hf hreg
  choose Z hZs hZ1 using hZ
  refine ⟨U, hU, fun y => ∑ i, c i y • (show EuclideanSpace ℝ (Fin 3) from Z i y),
    ContMDiffOn.sum_section fun i _ => (hc i).contMDiffOn.smul_section (hZs i), fun y hy l => ?_⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f l) y
  show L (∑ i, c i y • (show EuclideanSpace ℝ (Fin 3) from Z i y)) = c l y
  rw [map_sum, Finset.sum_eq_single l]
  · rw [map_smul, show L (Z l y) = (Pi.single l 1 : Fin j → ℝ) l from hZ1 l y hy l,
      Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro i _ hi
    rw [map_smul, show L (Z i y) = (Pi.single i 1 : Fin j → ℝ) l from hZ1 i y hy l,
      Pi.single_eq_of_ne (Ne.symm hi), smul_zero]
  · exact fun hl => (hl (Finset.mem_univ l)).elim

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- On a compact set, near its part of height zero an open set holds all points of small height. -/
private theorem exists_height_le_subset {h : N → ℝ} (hh : Continuous h) {K O : Set N}
    (hK : IsCompact K) (hO : IsOpen O) (h0 : ∀ x ∈ K, 0 ≤ h x)
    (hKO : ∀ x ∈ K, h x = 0 → x ∈ O) : ∃ η > 0, ∀ x ∈ K, h x ≤ η → x ∈ O := by
  rcases (K \ O).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx _ => by_contra fun hxO => he.le ⟨hx, hxO⟩⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (hK.diff hO).exists_isMinOn hne hh.continuousOn
  have hp : 0 < h x₀ := (h0 x₀ hx₀.1).lt_of_ne fun e => hx₀.2 (hKO x₀ hx₀.1 e.symm)
  refine ⟨h x₀ / 2, half_pos hp, fun x hx hle => by_contra fun hxO => ?_⟩
  have : h x₀ ≤ h x := hmin ⟨hx, hxO⟩
  linarith

omit [IsManifold (𝓡 3) ∞ N] in
/-- The rate of `(2 - 2 re ψ) h`. -/
private theorem rateAlong_edge_fn {h : N → ℝ} {ψ : N → ℂ} {x : N}
    (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x) (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ψ x)
    (X : N → EuclideanSpace ℝ (Fin 3)) :
    rateAlong X (fun y => (2 + -2 * (ψ y).re) * h y) x =
      (2 - 2 * (ψ x).re) * rateAlong X h x - 2 * h x * rateAlong X (fun y => (ψ y).re) x := by
  have hre : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).re) x :=
    MDifferentiableAt.comp x Complex.reCLM.differentiableAt.mdifferentiableAt hψ
  have hc : ∀ c : ℝ, rateAlong X (fun _ : N => c) x = 0 := fun c => by
    rw [rateAlong, mfderiv_const]; rfl
  rw [rateAlong_mul _ (u := fun y => 2 + -2 * (ψ y).re)
      (mdifferentiableAt_const.add (mdifferentiableAt_const.mul hre)) hh,
    rateAlong_add _ (u := fun _ => (2 : ℝ)) (v := fun y => -2 * (ψ y).re) mdifferentiableAt_const
      (mdifferentiableAt_const.mul hre),
    rateAlong_mul _ mdifferentiableAt_const hre, hc, hc]
  ring

omit [IsManifold (𝓡 3) ∞ N] in
/-- A map of norm one near a point moves along the circle. -/
private theorem rateAlong_re_eq {ψ : N → ℂ} {x : N}
    (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ψ x) (hn : ∀ᶠ y in 𝓝 x, ‖ψ y‖ = 1)
    (X : N → EuclideanSpace ℝ (Fin 3)) :
    rateAlong X (fun y => (ψ y).re) x = -(turnRate X ψ x * (ψ x).im) := by
  have hr : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).re) x :=
    MDifferentiableAt.comp x Complex.reCLM.differentiableAt.mdifferentiableAt hψ
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x :=
    MDifferentiableAt.comp x Complex.imCLM.differentiableAt.mdifferentiableAt hψ
  have e : (fun y => (ψ y).re * (ψ y).re + (ψ y).im * (ψ y).im) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hn] with y hy
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hy, one_pow]
  have hd : rateAlong X (fun y => (ψ y).re * (ψ y).re + (ψ y).im * (ψ y).im) x = 0 := by
    rw [rateAlong, e.mfderiv_eq, mfderiv_const]
    rfl
  rw [rateAlong_add X (u := fun y => (ψ y).re * (ψ y).re) (v := fun y => (ψ y).im * (ψ y).im)
    (hr.mul hr) (hi.mul hi), rateAlong_mul X hr hr, rateAlong_mul X hi hi] at hd
  have h1 := e.self_of_nhds
  simp only at h1
  rw [turnRate]
  linear_combination (ψ x).re / 2 * hd - rateAlong X (fun y => (ψ y).re) x * h1

namespace SheetFlow

variable [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}
  {φ : N → ℂ}

/-- **Data between the edges exist**, for a sign that is transverse to the edge, constant across
the tube next to the rim and exact there; up to a positive factor on the sheet map, which is one
on the side. -/
theorem exists_betweenData (G : SheetFlow o h s φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (htr : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
    (T : SheetTube h φ)
    (hinv : ∀ᶠ y in 𝓝ˢ {x | h x = 0 ∧ φ x = 1}, rateAlong T.field s y = 0)
    (hexact : ∀ᶠ y in 𝓝ˢ {x | h x = 0 ∧ φ x = 1},
      φ y = 1 → rateAlong G.field h y = -(s y)) :
    ∃ (ψ : N → ℂ) (hside : ∀ x, 0 ≤ h x → ψ x = φ x)
      (him : ∀ x, 0 ≤ h x → φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x)
      (T' : SheetTube h ψ) (B : BetweenData h s ψ),
      (∀ x, (ψ x).arg = (φ x).arg) ∧ T'.field = T.field ∧ T'.flow = T.flow ∧
        T'.width ≤ T.width ∧ B.IsProduct T' (G.ofMap hside him).field ∧
        B.zone = Real.cos T'.width ∧
        ∀ y, 0 ≤ h y → |(ψ y).arg| ≤ T'.width → B.sheetHeight y = G.height (T'.foot y) := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := T.contMDiff_height
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ := T.contMDiff_map
  have hhc := hh.continuous
  have hK : IsClosed {x | 0 ≤ h x} := isClosed_le continuous_const hhc
  -- the map of norm one
  have hφim : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ
  obtain ⟨g, hg0, hg1, hgs, hgn⟩ := exists_unit_map hφ hK T.norm_eq_one
  set ψ : N → ℂ := fun y => (g y : ℂ) * φ y with hψdef
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := by
    have := hgs.smul hφ
    rwa [show g • φ = ψ from funext fun y => Complex.real_smul] at this
  have hside : ∀ x, 0 ≤ h x → ψ x = φ x := fun x hx => by simp [hψdef, hg1 x hx]
  have harg : ∀ x, (ψ x).arg = (φ x).arg := fun x => Complex.arg_real_mul _ (hg0 x)
  have hslit : ∀ x, φ x ∈ Complex.slitPlane → ψ x ∈ Complex.slitPlane := fun x hx => by
    rw [Complex.mem_slitPlane_iff_arg] at hx ⊢
    exact ⟨harg x ▸ hx.1, mul_ne_zero (Complex.ofReal_ne_zero.2 (hg0 x).ne') hx.2⟩
  have him : ∀ x, 0 ≤ h x → φ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x := fun x hx h1 => by
    have e : (fun y => (ψ y).im) = fun y => g y * (φ y).im := funext fun y => by simp [hψdef]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [e]
    refine (rateAlong_mul (fun _ => v) ((hgs x).mdifferentiableAt (by simp))
      ((hφim x).mdifferentiableAt (by simp))).trans ?_
    rw [hg1 x hx, h1]
    show 1 * rateAlong (fun _ => v) (fun y => (φ y).im) x +
      (1 : ℂ).im * rateAlong (fun _ => v) g x = rateAlong (fun _ => v) (fun y => (φ y).im) x
    rw [Complex.one_im]
    ring
  have hψd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ψ x := fun x =>
    (hψ x).mdifferentiableAt (by simp)
  have hψn : ∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, ‖ψ y‖ = 1 := hgn
  -- next to the rim
  obtain ⟨O₁, hO₁, hRO₁, hO₁1⟩ := eventually_nhdsSet_iff_exists.1 hinv
  obtain ⟨O₂, hO₂, hRO₂, hO₂1⟩ := eventually_nhdsSet_iff_exists.1 hexact
  have hrimD : ∀ x ∈ {x | h x = 0 ∧ φ x = 1}, x ∈ T.domain := fun x hx => by
    simpa [T.isFlow.map_zero] using (T.segment x hx.1.ge hx.2 0 (by simpa using T.width_pos.le)).1
  have hsheetc : IsClosed {x | 0 ≤ h x ∧ φ x = 1} :=
    hK.inter (isClosed_eq hφ.continuous continuous_const)
  obtain ⟨η₀, hη₀, hη₀O⟩ := exists_height_le_subset hhc hsheetc.isCompact
    ((hO₁.inter hO₂).inter T.isOpen_domain) (fun x hx => hx.1)
    fun x hx h0 => ⟨⟨hRO₁ ⟨h0, hx.2⟩, hRO₂ ⟨h0, hx.2⟩⟩, hrimD x ⟨h0, hx.2⟩⟩
  set η := min η₀ (T.depth / 2) with hηdef
  have hη : 0 < η := lt_min hη₀ (half_pos T.depth_pos)
  have hηd : η < T.depth := (min_le_right _ _).trans_lt (half_lt_self T.depth_pos)
  set K := {x | 0 ≤ h x ∧ φ x = 1} ∩ {x | h x ≤ η} with hKdef
  set D₁ := T.domain ∩ {y | |h y| < T.depth}
  have hD₁ : IsOpen D₁ := T.isOpen_domain.inter (isOpen_lt hhc.abs continuous_const)
  obtain ⟨w₀, hw₀, hw₀W⟩ := exists_pos_orbit_mem T.isFlow
    (hsheetc.inter (isClosed_le hhc continuous_const) : IsClosed K).isCompact
    (W := univ ×ˢ (O₁ ∩ D₁)) (isOpen_univ.prod (hO₁.inter hD₁)) fun x hx => by
      obtain ⟨⟨h1, -⟩, h3⟩ := hη₀O x hx.1 (le_trans hx.2 (min_le_left _ _))
      refine ⟨mem_univ _, h1, h3, ?_⟩
      show |h x| < T.depth
      rw [abs_of_nonneg hx.1.1]
      exact lt_of_le_of_lt hx.2 hηd
  set w₁ := min w₀ T.width with hw₁def
  have hw₁ : 0 < w₁ := lt_min hw₀ T.width_pos
  set T₁ := T.narrow (ψ := ψ) hw₁ (min_le_right _ _) hψ hside harg hslit
  -- the field of the sheet spread and half the field across
  set G' := G.ofMap hside him
  set X := G.field
  have htan : ∀ x, 0 ≤ h x → ψ x = 1 → rateAlong X (fun y => (ψ y).im) x = 0 := G'.tangent
  set E : N → EuclideanSpace ℝ (Fin 3) :=
    fun y => T₁.spread X y + (1 / 2 : ℝ) • T₁.field y with hEdef
  have hErate : ∀ u y, rateAlong E u y =
      rateAlong (T₁.spread X) u y + 1 / 2 * rateAlong T.field u y := fun u y =>
    rateAlong_add_smul_right (T₁.spread X) T₁.field (fun _ => 1 / 2) u y
  have hEs : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun y => (⟨y, E y⟩ : TangentBundle (𝓡 3) N)) T.domain :=
    (T₁.contMDiffOn_spread G.contMDiff_field).add_section
      (contMDiffOn_const.smul_section T₁.contMDiff_field.contMDiffOn)
  have hturn : ∀ y, 0 ≤ h y → |(ψ y).arg| ≤ w₁ →
      turnRate T.field ψ y = 1 ∧ turnRate E ψ y = 1 / 2 := fun y hy ha => by
    have hyD : y ∈ T₁.domain := (T₁.cover y hy ha).1
    have hsl := T₁.mem_slitPlane y hyD
    have hn := (hψn y hy).self_of_nhds
    rw [← rateAlong_arg_eq_turnRate (hψd y) hsl hn, ← rateAlong_arg_eq_turnRate (hψd y) hsl hn,
      hErate, T₁.rateAlong_arg_spread hy ha htan]
    refine ⟨T₁.rate_angle y hyD, ?_⟩
    rw [show rateAlong T.field (fun z => (ψ z).arg) y = 1 from T₁.rate_angle y hyD]
    ring
  have horb : ∀ y, 0 ≤ h y → h y < η → |(ψ y).arg| ≤ w₁ →
      T₁.foot y ∈ K ∧ h y = h (T₁.foot y) ∧ s y = s (T₁.foot y) ∧
        ∀ r ∈ uIcc 0 (ψ y).arg, T.flow r (T₁.foot y) ∈ O₁ ∩ D₁ := fun y hy hyη ha => by
    obtain ⟨hx, hx1, hfl⟩ := T₁.foot_spec hy ha
    have hhx : h y = h (T₁.foot y) := by
      have := (T₁.segment _ hx hx1 _ ha).2.2
      rw [hfl] at this
      exact this (lt_trans hyη hηd)
    have hxK : T₁.foot y ∈ K := ⟨⟨hx, hside _ hx ▸ hx1⟩, show h _ ≤ η by rw [← hhx]; exact hyη.le⟩
    have hseg : ∀ r ∈ uIcc 0 (ψ y).arg, T.flow r (T₁.foot y) ∈ O₁ ∩ D₁ := fun r hr => by
      refine (hw₀W _ hxK r ?_).2
      have hle := abs_le.1 (ha.trans (min_le_left w₀ T.width))
      rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨hxK, hhx, ?_, hseg⟩
    have := T.apply_flow_eq hs hO₁ hO₁1 fun r hr => (hseg r hr).1
    exact (congrArg s hfl).symm.trans this
  have hedge : ∀ y, 0 ≤ h y → h y < η → |(ψ y).arg| ≤ w₁ →
      rateAlong T.field h y = 0 ∧ rateAlong T.field s y = 0 ∧ rateAlong E h y = -(s y) ∧
        rateAlong E s y = rateAlong X s (T₁.foot y) := fun y hy hyη ha => by
    obtain ⟨hxK, -, hsx, hseg⟩ := horb y hy hyη ha
    obtain ⟨hx, hx1, hfl⟩ := T₁.foot_spec hy ha
    have hy' : y ∈ O₁ ∩ D₁ := by
      have := hseg _ right_mem_uIcc
      rwa [show T.flow (ψ y).arg (T₁.foot y) = y from hfl] at this
    have hv0 := T.rate_height y hy'.2.1 hy'.2.2
    have hs0 := hO₁1 y hy'.1
    have key : ∀ {u : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ {W : Set N}, IsOpen W →
        (∀ z ∈ W, rateAlong T.field u z = 0) →
        (∀ r ∈ uIcc 0 (ψ y).arg, T.flow r (T₁.foot y) ∈ W) →
        rateAlong (T₁.spread X) u y = rateAlong X u (T₁.foot y) := fun hu W hW h0 hWm => by
      have := T₁.rateAlong_spread hW hu.contMDiffOn h0 X hx hx1 ha hWm
      rwa [hfl] at this
    refine ⟨hv0, hs0, ?_, ?_⟩
    · rw [hErate, hv0, mul_zero, add_zero, key hh hD₁ (fun z hz => T.rate_height z hz.1 hz.2)
        fun r hr => (hseg r hr).2, hsx]
      exact hO₂1 _ (hη₀O _ hxK.1 (hxK.2.trans (min_le_left _ _))).1.2 hxK.1.2
    · rw [hErate, hs0, mul_zero, add_zero, key hs hO₁ hO₁1 fun r hr => (hseg r hr).1]
  -- the equation next to the edge
  set F : N → ℝ := fun y => (2 + -2 * (ψ y).re) * h y with hFdef
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).re :=
    Complex.reCLM.contDiff.contMDiff.comp hψ
  have him' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hψ
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F :=
    (contMDiff_const.add (contMDiff_const.mul hre)).mul hh
  set rhs : N → ℝ := fun y => -((2 - 2 * (ψ y).re) * s y) + h y * (ψ y).im with hrhsdef
  have hrhs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ rhs :=
    ((contMDiff_const.sub (contMDiff_const.mul hre)).mul hs).neg.add (hh.mul him')
  have hFrate : ∀ (Z : N → EuclideanSpace ℝ (Fin 3)) y, 0 ≤ h y → rateAlong Z F y =
      (2 - 2 * (ψ y).re) * rateAlong Z h y + 2 * h y * (ψ y).im * turnRate Z ψ y := fun Z y hy => by
    rw [hFdef, rateAlong_edge_fn ((hh y).mdifferentiableAt (by simp)) (hψd y),
      rateAlong_re_eq (hψd y) (hψn y hy)]
    ring
  have hEF : ∀ y, 0 ≤ h y → h y < η → |(ψ y).arg| ≤ w₁ → rateAlong E F y = rhs y :=
    fun y hy hyη ha => by
      rw [hFrate E y hy, (hedge y hy hyη ha).2.2.1, (hturn y hy ha).2]
      simp only [hrhsdef]
      ring
  have hEsign : ∀ y, h y = 0 → s y = 0 → |(ψ y).arg| ≤ w₁ → 0 < rateAlong E s y :=
    fun y hy hsy ha => by
      obtain ⟨hxK, hhx, hsx, -⟩ := horb y hy.ge (hy.trans_lt hη) ha
      rw [(hedge y hy.ge (hy.trans_lt hη) ha).2.2.2]
      exact G.rate_sign _ (hhx.symm.trans hy) hxK.1.2 (hsx.symm.trans hsy)
  -- the width and the depth
  set w := w₁ / 2 with hwdef
  have hwI : w ∈ Icc 0 Real.pi := by
    constructor <;>
      linarith [min_le_right w₀ T.width, T.width_lt_one, Real.two_le_pi, hw₁def]
  set c := Real.cos w with hcdef
  have hzone : ∀ y, 0 ≤ h y → (|(ψ y).arg| ≤ w ↔ c ≤ (ψ y).re) := fun y hy =>
    abs_arg_le_iff (hψn y hy).self_of_nhds hwI
  set A := {y | 0 ≤ h y ∧ c ≤ (ψ y).re} with hAdef
  have hA : IsClosed A := hK.inter (isClosed_le continuous_const hre.continuous)
  set R := interior {x | ∃ U ∈ 𝓝 x, ∃ Z : N → EuclideanSpace ℝ (Fin 3),
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ y ∈ U, rateAlong Z F y = rhs y} with hRdef
  have hc1 : c < 1 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hwI.2
    (half_pos hw₁) |>.trans_eq Real.cos_zero
  have hdF : ∀ x, h x = 0 → ∀ v : EuclideanSpace ℝ (Fin 3), rateAlong (fun _ => v) F x =
      (2 - 2 * (ψ x).re) * rateAlong (fun _ => v) h x := fun x hx v => by
    rw [hFrate _ x hx.ge, hx]; ring
  have hreg1 : ∀ x, h x = 0 → (ψ x).re < 1 → ∀ a : ℝ, ∃ v : EuclideanSpace ℝ (Fin 3),
      rateAlong (fun _ => v) F x = a := fun x hx hlt a => by
    obtain ⟨v, hv⟩ := LinearMap.surjective (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x).toLinearMap)
      (fun e => hreg x hx (ContinuousLinearMap.coe_injective e))
      (a / (2 - 2 * (ψ x).re))
    refine ⟨v, ?_⟩
    rw [hdF x hx, show rateAlong (fun _ => v) h x = a / (2 - 2 * (ψ x).re) from hv]
    exact mul_div_cancel₀ _ (by linarith)
  have hR : ∀ x ∈ {x | 0 ≤ h x ∧ (ψ x).re ≤ c}, h x = 0 → x ∈ R := fun x hx h0 => by
    obtain ⟨U, hU, Z, hZ, hZ1⟩ := exists_local_field (f := ![F]) (c := ![rhs])
      (fun l => by fin_cases l; exact hF)
      (fun v => (hreg1 x h0 (hx.2.trans_lt hc1) (v 0)).imp fun u hu l => by fin_cases l; exact hu)
      (fun l => by fin_cases l; exact hrhs)
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (interior_mem_nhds.2 hU) fun y hy => ?_)
    exact ⟨interior U, isOpen_interior.mem_nhds hy, Z, hZ.mono interior_subset,
      fun z hz => hZ1 z (interior_subset hz) 0⟩
  obtain ⟨η₁, hη₁, hη₁R⟩ := exists_height_le_subset hhc
    (hK.inter (isClosed_le hre.continuous continuous_const)).isCompact isOpen_interior
    (fun x hx => hx.1) hR
  set d := min η₁ (η / 2) with hddef
  have hd : 0 < d := lt_min hη₁ (half_pos hη)
  have hdη : d < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  -- the base field
  set t : N → Set (EuclideanSpace ℝ (Fin 3)) := fun y => {v |
    (y ∈ A → v = E y) ∧
    (0 ≤ h y → h y ≤ d → rateAlong (fun _ => v) F y = rhs y) ∧
    (h y = 0 → s y = 0 → 0 < rateAlong (fun _ => v) s y)} with htdef
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y v₁ hv₁ v₂ hv₂ a b ha hb hab
    have hlin : ∀ u, rateAlong (fun _ => a • v₁ + b • v₂) u y =
        a * rateAlong (fun _ => v₁) u y + b * rateAlong (fun _ => v₂) u y := fun u => by
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y
      show L (a • v₁ + b • v₂) = a * L v₁ + b * L v₂
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine ⟨fun hy => ?_, fun hy hyd => ?_, fun hy hsy => ?_⟩
    · rw [hv₁.1 hy, hv₂.1 hy, ← add_smul, hab, one_smul]
    · refine (hlin F).trans ?_
      rw [hv₁.2.1 hy hyd, hv₂.2.1 hy hyd, ← add_mul, hab, one_mul]
    · refine lt_of_lt_of_eq ?_ (hlin s).symm
      have h₁ := hv₁.2.2 hy hsy
      have h₂ := hv₂.2.2 hy hsy
      nlinarith [min_le_left (rateAlong (fun _ => v₁) s y) (rateAlong (fun _ => v₂) s y),
        min_le_right (rateAlong (fun _ => v₁) s y) (rateAlong (fun _ => v₂) s y), lt_min h₁ h₂]
  have hloc : ∀ x₀ : N, ∃ U ∈ 𝓝 x₀, ∃ Z : N → EuclideanSpace ℝ (Fin 3),
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ y ∈ U, Z y ∈ t y := by
    intro x₀
    by_cases hA₀ : x₀ ∈ A
    · have ha₀ : |(ψ x₀).arg| ≤ w := (hzone x₀ hA₀.1).2 hA₀.2
      have hx₀D : x₀ ∈ T.domain := (T₁.cover x₀ hA₀.1 (ha₀.trans (half_lt_self hw₁).le)).1
      refine ⟨T.domain ∩ {y | |(ψ y).arg| < w₁}, ?_, E, hEs.mono inter_subset_left,
        fun y hy => ⟨fun _ => rfl, fun h0 hyd => hEF y h0 (hyd.trans_lt hdη) hy.2.le,
          fun h0 hsy => hEsign y h0 hsy hy.2.le⟩⟩
      exact inter_mem (T.isOpen_domain.mem_nhds hx₀D)
        (((T₁.contMDiffOn_arg.contMDiffAt (T.isOpen_domain.mem_nhds hx₀D)).continuousAt.abs
          ).eventually_lt_const (ha₀.trans_lt (half_lt_self hw₁)))
    by_cases hd₀ : 0 ≤ h x₀ ∧ h x₀ ≤ d
    · have hlt : (ψ x₀).re < c := not_le.1 fun hle => hA₀ ⟨hd₀.1, hle⟩
      by_cases h0 : h x₀ = 0 ∧ s x₀ = 0
      · obtain ⟨U, hU, Z, hZ, hZ1⟩ := exists_local_field (f := ![F, s])
          (c := ![rhs, fun _ => 1]) (fun l => by fin_cases l; exacts [hF, hs])
          (fun v => by
            obtain ⟨u, hu⟩ := htr x₀ h0.1 h0.2 ((v 0 / (2 - 2 * (ψ x₀).re) : ℝ), (v 1 : ℝ))
            obtain ⟨hu1, hu2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply
              ((hh x₀).mdifferentiableAt (by simp)) ((hs x₀).mdifferentiableAt (by simp))
              u).symm.trans hu)
            refine ⟨u, fun l => ?_⟩
            fin_cases l
            · set u' : EuclideanSpace ℝ (Fin 3) := u
              show rateAlong (fun _ => u') F x₀ = v 0
              rw [hdF x₀ h0.1, show rateAlong (fun _ => u') h x₀ = v 0 / (2 - 2 * (ψ x₀).re)
                from hu1]
              exact mul_div_cancel₀ _ (by linarith)
            · exact hu2)
          (fun l => by fin_cases l; exacts [hrhs, contMDiff_const])
        exact ⟨U ∩ Aᶜ, inter_mem hU (hA.isOpen_compl.mem_nhds hA₀), Z, hZ.mono inter_subset_left,
          fun y hy => ⟨fun hyA => (hy.2 hyA).elim, fun _ _ => hZ1 y hy.1 0,
            fun _ _ => (hZ1 y hy.1 1).trans_gt one_pos⟩⟩
      · obtain ⟨U, hU, Z, hZ, hZ1⟩ := interior_subset
          (hη₁R x₀ ⟨hd₀.1, hlt.le⟩ (hd₀.2.trans (min_le_left _ _)))
        exact ⟨U ∩ Aᶜ ∩ {y | h y = 0 ∧ s y = 0}ᶜ, inter_mem (inter_mem hU
          (hA.isOpen_compl.mem_nhds hA₀)) (((isClosed_eq hhc continuous_const).inter
            (isClosed_eq hs.continuous continuous_const)).isOpen_compl.mem_nhds h0), Z,
          hZ.mono (inter_subset_left.trans inter_subset_left),
          fun y hy => ⟨fun hyA => (hy.1.2 hyA).elim, fun _ _ => hZ1 y hy.1.1,
            fun h1 h2 => (hy.2 ⟨h1, h2⟩).elim⟩⟩
    · refine ⟨Aᶜ ∩ {y | 0 ≤ h y ∧ h y ≤ d}ᶜ, inter_mem (hA.isOpen_compl.mem_nhds hA₀)
        ((hK.inter (isClosed_le hhc continuous_const)).isOpen_compl.mem_nhds hd₀), fun _ => 0,
        (contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) (M := N))).contMDiffOn,
        fun y hy => ⟨fun hyA => (hy.1 hyA).elim, fun h1 h2 => (hy.2 ⟨h1, h2⟩).elim,
          fun h1 _ => (hy.2 ⟨h1.ge, h1.trans_le hd.le⟩).elim⟩⟩
  obtain ⟨Y₀, hY₀⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3)
    (TangentSpace (𝓡 3)) (n := ⊤) (fun y => t y) ht hloc
  set Y : N → EuclideanSpace ℝ (Fin 3) := fun y => Y₀ y with hYdef
  have hY : ∀ y, Y y ∈ t y := hY₀
  -- the height of the sheet
  set U₁ := T.domain
  have hAU : A ⊆ U₁ := fun y hy =>
    (T₁.cover y hy.1 (((hzone y hy.1).2 hy.2).trans (half_lt_self hw₁).le)).1
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    T.isOpen_domain.isClosed_compl hA (disjoint_left.2 fun y hy hyA => hy (hAU hyA))
  obtain ⟨O, hO, hUO, hO0⟩ := eventually_nhdsSet_iff_exists.1 hχ0
  set gS : N → ℝ := fun y => χ y * G.height (T₁.foot y) with hgSdef
  have hfoot : ∀ y ∈ T.domain, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G.height (T₁.foot y) :=
    fun y _ => (G.contMDiff_height _).mdifferentiableAt (by simp)
  have hgS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ gS := fun y => by
    by_cases hy : y ∈ T.domain
    · exact (χ.contMDiff y).mul ((G.contMDiff_height _).comp y
        (T₁.contMDiffOn_foot.contMDiffAt (T.isOpen_domain.mem_nhds hy)))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds (hUO hy)] with z hz
      simp [hgSdef, hO0 z hz]
  have hgSev : ∀ y ∈ A, gS =ᶠ[𝓝 y] fun z => G.height (T₁.foot z) := fun y hy => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 y hy] with z hz
    simp [hgSdef, hz]
  have hbase : ∀ y ∈ A, Y y = E y := fun y hy => (hY y).1 hy
  have hzoneA : ∀ {y}, 0 ≤ h y → c ≤ (ψ y).re → y ∈ A ∧ |(ψ y).arg| ≤ w₁ := fun hy hz =>
    ⟨⟨hy, hz⟩, ((hzone _ hy).2 hz).trans (half_lt_self hw₁).le⟩
  have hbr : ∀ (u : N → ℝ) y, y ∈ A → rateAlong Y u y = rateAlong E u y :=
    fun u y hy => by rw [rateAlong, rateAlong, hbase y hy]
  have hGF : ∀ y, 0 ≤ h y → c ≤ (ψ y).re →
      rateAlong Y gS y = rateAlong X G.height (T₁.foot y) := fun y hy hz => by
    obtain ⟨hyA, ha⟩ := hzoneA hy hz
    rw [hbr _ y hyA, rateAlong, (hgSev y hyA).mfderiv_eq]
    show rateAlong E (fun z => G.height (T₁.foot z)) y = _
    rw [hErate, T₁.rateAlong_comp_foot_spread hy ha (hfoot y (hAU hyA)) htan]
    show _ + 1 / 2 * rateAlong T₁.field (fun z => G.height (T₁.foot z)) y = _
    rw [T₁.rateAlong_comp_foot_field (hAU hyA) (hfoot y (hAU hyA)), mul_zero, add_zero]
  refine ⟨ψ, hside, him, T₁.narrow (half_pos hw₁) (half_lt_self hw₁).le hψ (fun _ _ => rfl)
    (fun _ => rfl) (fun _ hx => hx),
    { base := Y
      across := T.field
      sheetHeight := gS
      zone := c
      depth := d
      zone_mem := ⟨?_, hc1⟩
      depth_pos := hd
      contMDiff_base := Y₀.contMDiff
      contMDiff_across := T.contMDiff_field
      contMDiff_sheetHeight := hgS
      contMDiff_height := hh
      contMDiff_sign := hs
      contMDiff_map := hψ
      norm_eq_one := hψn
      turn_base := fun y hy hz => by
        obtain ⟨hyA, ha⟩ := hzoneA hy hz
        rw [turnRate, hbr _ y hyA, hbr _ y hyA]
        exact (hturn y hy ha).2
      turn_across := fun y hy hz => (hturn y hy (hzoneA hy hz).2).1
      edge_across := fun y hy hyd hz =>
        have := hedge y hy (hyd.trans hdη) (hzoneA hy hz).2
        ⟨this.1, this.2.1⟩
      edge_base := fun y hy hyd hz => by
        rw [hbr _ y (hzoneA hy hz).1]
        exact (hedge y hy (hyd.trans hdη) (hzoneA hy hz).2).2.2.1
      edge_base_mul := fun y hy hyd => by
        have h1 := ((hY y).2.1 hy hyd.le)
        rw [show rateAlong (fun _ => Y y) F y = rateAlong Y F y from rfl,
          hFrate _ y hy] at h1
        simp only [hrhsdef] at h1
        linear_combination h1
      sign_base := fun y hy hsy => (hY y).2.2 hy hsy
      sheetHeight_across := fun y hy hz => by
        obtain ⟨hyA, -⟩ := hzoneA hy hz
        rw [rateAlong, (hgSev y hyA).mfderiv_eq]
        exact T₁.rateAlong_comp_foot_field (hAU hyA) (hfoot y (hAU hyA))
      sheetHeight_base := fun y hy hz => by
        obtain ⟨hx, hx1, -⟩ := T₁.foot_spec hy (hzoneA hy hz).2
        rw [hGF y hy hz]
        by_cases hsad : T₁.foot y ∈ range G.saddle
        · obtain ⟨z, hz'⟩ := hsad
          rw [← hz']
          show 0 ≤ rateAlong X G.height (G.saddle z)
          let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G.height (G.saddle z)
          show 0 ≤ L (G.field (G.saddle z))
          rw [(G.saddle_mem z).2.2, map_zero]
        · exact (G.increases _ hx (hside _ hx ▸ hx1) hsad).le
      sheetHeight_edge := fun y hy hz => by
        obtain ⟨hyA, ha⟩ := hzoneA hy.ge hz
        obtain ⟨hxK, hhx, hsx, -⟩ := horb y hy.ge (hy.trans_lt hη) ha
        have hx0 : h (T₁.foot y) = 0 := hhx.symm.trans hy
        refine ⟨?_, fun hsy => ?_⟩
        · rw [hGF y hy.ge hz]
          refine G.increases _ hx0.ge hxK.1.2 ?_
          rintro ⟨z, hz'⟩
          exact (G.saddle_mem z).1.ne' (hz' ▸ hx0)
        · rw [(hgSev y hyA).self_of_nhds]
          exact (G.height_rim _ hx0 hxK.1.2).2.2 (hsx.symm.trans hsy) },
    harg, rfl, rfl, ?_,
    ⟨rfl, fun y hy ha => hbase y ⟨hy, (hzone y hy).1 ha⟩, htan⟩, rfl, fun y hy ha => ?_⟩
  · have : Real.cos 1 < c := Real.cos_lt_cos_of_nonneg_of_le_pi hwI.1 (by linarith [Real.two_le_pi])
      (by linarith [min_le_right w₀ T.width, T.width_lt_one, hwdef, hw₁def])
    linarith [Real.one_sub_sq_div_two_le_cos (x := (1 : ℝ))]
  · exact (half_lt_self hw₁).le.trans (min_le_right _ _)
  · exact (hgSev y ⟨hy, (hzone y hy).1 ha⟩).self_of_nhds

end SheetFlow

end Canon.Sutured

end
