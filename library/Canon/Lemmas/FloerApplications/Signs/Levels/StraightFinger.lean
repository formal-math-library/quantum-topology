/-
Lemmas only: sided fingers whose two circles cross as the axes of holomorphic coordinates.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.BP.SidedFinger
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularChart

/-!
# Straight crossings of a sided finger

The two round circles about `± 1 / 2` meet at two points.  Near each of them a smooth coordinate
of the plane makes them the axes, and a diffeomorphism of the surface supported near the image of
the point carries that coordinate to a holomorphic one.  A sided finger followed by these two
diffeomorphisms is again one, with the same end, and its two circles cross as the axes of
holomorphic coordinates.  This is the position in which a constant point glued to a disc keeps
regularity and signs.

## Main definitions

* `FarFloer.Signs.HasStraightCrossings`: the position.

## Main results

* `FarFloer.Signs.exists_straight_sidedFinger`: sided fingers in this position.
-/

open Set Function Metric Filter Topology FloerAnalysis FloerAnalysis.BP FloerAnalysis.Stab
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- At each common point of the two sets a holomorphic coordinate makes them the axes. -/
def HasStraightCrossings {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (A B : Set S) :
    Prop :=
  ∀ c ∈ A ∩ B, ∃ φ : OpenPartialHomeomorph S ℂ, IsCrossingCoord φ univ A B c

/-- The height above zero of a common point of the two round circles. -/
def crossHeight : ℝ :=
  √(3 / 4)

/-- The common point of the two round circles on the side `s = ± 1`. -/
def crossPoint (s : ℝ) : ℂ :=
  ⟨0, s * crossHeight⟩

/-- The inverse of the coordinate about `crossPoint s` in which the two round circles are the
axes. -/
def axesInverse (s : ℝ) (Z : ℂ) : ℂ :=
  ⟨(Z.im + s * Z.re) / 2,
    s * √(3 / 4 + (Z.im - s * Z.re) / 2 - ((Z.im + s * Z.re) / 2) ^ 2)⟩

/-- Where the inverse of the coordinate is smooth. -/
def axesDomain (s : ℝ) : Set ℂ :=
  {Z | 0 < 3 / 4 + (Z.im - s * Z.re) / 2 - ((Z.im + s * Z.re) / 2) ^ 2}

variable {s : ℝ}

/-- The centre of the coordinate. -/
theorem axesInverse_zero : axesInverse s 0 = crossPoint s := by
  simp [axesInverse, crossPoint, crossHeight]

/-- The powers of the distances to `∓ 1 / 2`, less one, are the coordinates. -/
theorem normSq_axesInverse (hs : s = 1 ∨ s = -1) {Z : ℂ} (hZ : Z ∈ axesDomain s) :
    Complex.normSq (axesInverse s Z + 1 / 2) = Z.im + 1 ∧
      Complex.normSq (axesInverse s Z - 1 / 2) = -(s * Z.re) + 1 := by
  have hsq := Real.sq_sqrt (le_of_lt (show (0 : ℝ) < _ from hZ))
  have h2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  simp only [Complex.normSq_apply, axesInverse, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
  constructor <;> nlinarith [hsq, h2]

/-- The coordinate is injective. -/
theorem injOn_axesInverse (hs : s = 1 ∨ s = -1) : InjOn (axesInverse s) (axesDomain s) := by
  intro Z hZ Z' hZ' h
  obtain ⟨h1, h2⟩ := normSq_axesInverse hs hZ
  obtain ⟨h1', h2'⟩ := normSq_axesInverse hs hZ'
  rw [h] at h1 h2
  refine Complex.ext ?_ (by linarith)
  rcases hs with rfl | rfl <;> linarith

/-- The domain is open. -/
theorem isOpen_axesDomain : IsOpen (axesDomain s) :=
  isOpen_lt continuous_const (by fun_prop)

/-- The inverse of the coordinate is smooth. -/
theorem contDiffOn_axesInverse : ContDiffOn ℝ ∞ (axesInverse s) (axesDomain s) := by
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hv : ContDiff ℝ ∞ fun Z : ℂ =>
      3 / 4 + (Z.im - s * Z.re) / 2 - ((Z.im + s * Z.re) / 2) ^ 2 := by fun_prop
  have hy : ContDiffOn ℝ ∞ (fun Z : ℂ =>
      s * √(3 / 4 + (Z.im - s * Z.re) / 2 - ((Z.im + s * Z.re) / 2) ^ 2)) (axesDomain s) :=
    contDiffOn_const.mul (hv.contDiffOn.sqrt fun Z hZ => (show (0 : ℝ) < _ from hZ).ne')
  have hx : ContDiff ℝ ∞ fun Z : ℂ => (Z.im + s * Z.re) / 2 := by fun_prop
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hx.contDiffOn.prodMk hy)

/-- The coordinate preserves orientation at its centre. -/
theorem det_fderiv_axesInverse_pos (hs : s = 1 ∨ s = -1) :
    0 < (fderiv ℝ (axesInverse s) 0).det := by
  have h1 : HasFDerivAt (fun Z : ℂ => (Z.im + s * Z.re) / 2)
      ((2 : ℝ)⁻¹ • (Complex.imCLM + s • Complex.reCLM)) 0 := by
    simpa [div_eq_inv_mul] using
      ((Complex.imCLM + s • Complex.reCLM).hasFDerivAt (x := (0 : ℂ))).const_mul (2 : ℝ)⁻¹
  have h2 : HasFDerivAt (fun Z : ℂ =>
      3 / 4 + (Z.im - s * Z.re) / 2 - ((Z.im + s * Z.re) / 2) ^ 2)
      ((2 : ℝ)⁻¹ • (Complex.imCLM - s • Complex.reCLM)) 0 := by
    have ha : HasFDerivAt (fun Z : ℂ => 3 / 4 + (Z.im - s * Z.re) / 2)
        ((2 : ℝ)⁻¹ • (Complex.imCLM - s • Complex.reCLM)) 0 := by
      simpa [div_eq_inv_mul] using
        (((Complex.imCLM - s • Complex.reCLM).hasFDerivAt (x := (0 : ℂ))).const_mul
          (2 : ℝ)⁻¹).const_add (3 / 4 : ℝ)
    refine ((ha.sub (h1.pow 2)).congr_fderiv ?_)
    ext v
    simp
  have h3 := (h2.sqrt (by norm_num)).const_mul s
  have h4 : HasFDerivAt (axesInverse s) _ 0 :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp (0 : ℂ) (h1.prodMk h3)
  rw [h4.fderiv, det_eq_im_conj_mul]
  have hpos : (0 : ℝ) < √4 := by positivity
  rcases hs with rfl | rfl <;>
    simp [Complex.equivRealProdCLM_symm_apply] <;> field_simp <;> nlinarith [hpos]

/-- The two common points of the round circles. -/
theorem eq_crossPoint_of_mem_spheres {w : ℂ} (h₁ : w ∈ sphere (-(1 / 2) : ℂ) 1)
    (h₂ : w ∈ sphere (1 / 2 : ℂ) 1) : w = crossPoint 1 ∨ w = crossPoint (-1) := by
  rw [mem_sphere, dist_eq_norm] at h₁ h₂
  have e₁ : Complex.normSq (w + 1 / 2) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ← sub_neg_eq_add, h₁, one_pow]
  have e₂ : Complex.normSq (w - 1 / 2) = 1 := by
    rw [Complex.normSq_eq_norm_sq, h₂, one_pow]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im] at e₁ e₂
  have hx : w.re = 0 := by nlinarith
  have hy : w.im ^ 2 = crossHeight ^ 2 := by
    rw [crossHeight, Real.sq_sqrt (by norm_num)]
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with e | e
  · exact Or.inl (Complex.ext hx (by simpa [crossPoint] using e))
  · exact Or.inr (Complex.ext hx (by simpa [crossPoint] using e))

variable {D : PointedDiagram}

/-- **A holomorphic coordinate at one crossing.**  A diffeomorphism supported in a neighbourhood
of the image of `crossPoint s` carries the two circles of a disc there to the axes of a
holomorphic coordinate. -/
theorem exists_diffeomorph_axes (hs : s = 1 ∨ s = -1) {φ : ℂ → D.Surface} {O : Set ℂ}
    (hφ : IsDisc φ O) (hcO : crossPoint s ∈ O) {W : Set D.Surface} (hW : IsOpen W)
    (hcW : φ (crossPoint s) ∈ W) :
    ∃ (Ψ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (κ : OpenPartialHomeomorph D.Surface ℂ)
      (N : Set ℂ),
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x : ℂ →L[ℝ] ℂ).det) ∧ (∀ x ∉ W, Ψ x = x) ∧
      IsOpen N ∧ (0 : ℂ) ∈ N ∧ N ⊆ axesDomain s ∧ (∀ Z ∈ N, axesInverse s Z ∈ O) ∧
      N ⊆ κ.target ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω κ κ.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω κ.symm κ.target ∧
      ∀ Z ∈ N, Ψ (φ (axesInverse s Z)) = κ.symm Z := by
  set p := φ (crossPoint s)
  set e := chartAt ℂ p
  let κ : OpenPartialHomeomorph D.Surface ℂ := e.transHomeomorph (Homeomorph.addRight (-(e p)))
  have hκ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω κ κ.source :=
    (contMDiff_id.add contMDiff_const).comp_contMDiffOn
      ((contMDiffOn_chart (I := 𝓘(ℂ)) (x := p)).mono fun x hx => hx)
  have hκ' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω κ.symm κ.target :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (x := p)).comp
      (contMDiff_id.add contMDiff_const).contMDiffOn fun Z hZ => hZ
  have hp : p ∈ κ.source := mem_chart_source ℂ p
  have h0 : κ p = 0 := by simp [κ, e]
  have h0t : (0 : ℂ) ∈ κ.target := h0 ▸ κ.map_source hp
  have hκp : κ.symm 0 = p := h0 ▸ κ.left_inv hp
  -- the holomorphic disc
  have hd₁ : IsDisc κ.symm κ.target :=
    { isOpen := κ.open_target
      contMDiffOn := fun z hz =>
        (show ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω κ.symm κ.target z from
          ⟨(hκ' z hz).1, (hκ' z hz).2.restrict_scalars ℝ⟩).of_le le_top
      injOn := κ.symm.injOn
      det_pos := fun z hz => det_mfderiv_pos_of_complex
        ((hκ'.contMDiffAt (κ.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
        ((OpenPartialHomeomorph.MDifferentiable.symm
          ⟨hκ.mdifferentiableOn (by simp), hκ'.mdifferentiableOn (by simp)⟩).mfderiv_injective hz) }
  -- the disc in which the circles are axes
  have hsm := contDiffOn_axesInverse (s := s)
  have h0d : (0 : ℂ) ∈ axesDomain s := by simp [axesDomain]
  obtain ⟨N₀, hN₀, hN₀o, h0N₀⟩ := _root_.mem_nhds_iff.1 <| inter_mem (inter_mem
    (isOpen_axesDomain.mem_nhds h0d)
    ((hsm.continuousOn.isOpen_inter_preimage isOpen_axesDomain hφ.isOpen).mem_nhds
      ⟨h0d, by rw [mem_preimage, axesInverse_zero]; exact hcO⟩))
    ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (hsm.continuousOn_fderiv_of_isOpen isOpen_axesDomain (by simp))).continuousAt
      (isOpen_axesDomain.mem_nhds h0d) |>.eventually_mem
      (isOpen_Ioi.mem_nhds (det_fderiv_axesInverse_pos hs)))
  have hsub : N₀ ⊆ axesDomain s := fun Z hZ => (hN₀ hZ).1.1
  have hmd : ∀ Z ∈ N₀, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (axesInverse s) Z := fun Z hZ =>
    ((hsm.contDiffAt (isOpen_axesDomain.mem_nhds (hsub hZ))).contMDiffAt).mdifferentiableAt
      (by simp)
  have hd₀ : IsDisc (φ ∘ axesInverse s) N₀ :=
    { isOpen := hN₀o
      contMDiffOn := hφ.contMDiffOn.comp (hsm.contMDiffOn.mono hsub) fun Z hZ => (hN₀ hZ).1.2.2
      injOn := hφ.injOn.comp ((injOn_axesInverse hs).mono hsub) fun Z hZ => (hN₀ hZ).1.2.2
      det_pos := fun Z hZ => det_mfderiv_comp_pos (hmd Z hZ)
        (hφ.mdifferentiableAt (hN₀ hZ).1.2.2)
        (by rw [mfderiv_eq_fderiv]; exact (hN₀ hZ).2) (hφ.det_pos _ (hN₀ hZ).1.2.2) }
  obtain ⟨Ψ, hΨd, hΨfix, hev⟩ := exists_diffeomorph_eventuallyEq_disc hd₀ hd₁ h0N₀ h0t
    (by rw [comp_apply, axesInverse_zero, hκp]) hW (by rwa [hκp])
  obtain ⟨N, hN, hNo, h0N⟩ := _root_.mem_nhds_iff.1
    (inter_mem (inter_mem (hN₀o.mem_nhds h0N₀) (κ.open_target.mem_nhds h0t)) hev)
  exact ⟨Ψ, κ, N, hΨd, hΨfix, hNo, h0N, fun Z hZ => hsub (hN hZ).1.1,
    fun Z hZ => (hN₀ (hN hZ).1.1).1.2.2, fun Z hZ => (hN hZ).1.2, hκ, hκ', fun Z hZ => (hN hZ).2⟩

/-- **A crossing coordinate.**  Where a disc agrees in the axes with the inverse of a holomorphic
coordinate, its two circles cross as the axes of that coordinate. -/
theorem exists_isCrossingCoord_of_axes (hs : s = 1 ∨ s = -1) {φ : ℂ → D.Surface} {O : Set ℂ}
    (hφ : InjOn φ O) (hO : sphere (-(1 / 2) : ℂ) 1 ∪ sphere (1 / 2 : ℂ) 1 ⊆ O)
    {κ : OpenPartialHomeomorph D.Surface ℂ} {N : Set ℂ} (hN : IsOpen N) (h0 : (0 : ℂ) ∈ N)
    (hNd : N ⊆ axesDomain s) (hNO : ∀ Z ∈ N, axesInverse s Z ∈ O) (hNκ : N ⊆ κ.target)
    (hκ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω κ κ.source) (hκ' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω κ.symm κ.target)
    (heq : ∀ Z ∈ N, φ (axesInverse s Z) = κ.symm Z) :
    ∃ ξ : OpenPartialHomeomorph D.Surface ℂ,
      IsCrossingCoord ξ univ (range (discCircle φ (-(1 / 2)))) (range (discCircle φ (1 / 2)))
        (φ (crossPoint s)) := by
  have hopen : IsOpen (κ.source ∩ κ ⁻¹' N) :=
    κ.continuousOn.isOpen_inter_preimage κ.open_source hN
  have hkey : ∀ (c : ℂ) (hc : sphere c 1 ⊆ O), ∀ x ∈ κ.source ∩ κ ⁻¹' N,
      (x ∈ range (discCircle φ c) ↔ Complex.normSq (axesInverse s (κ x) - c) = 1) := by
    rintro c hc x ⟨hx, hxN⟩
    rw [range_discCircle, show x = φ (axesInverse s (κ x)) by rw [heq _ hxN, κ.left_inv hx],
      hφ.mem_image_iff hc (hNO _ hxN), show κ (φ (axesInverse s (κ x))) = κ x by
        rw [heq _ hxN, κ.right_inv (hNκ hxN)], mem_sphere, dist_eq_norm,
      Complex.normSq_eq_norm_sq]
    exact ⟨fun h => by rw [h, one_pow], fun h =>
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h⟩
  refine ⟨κ.restrOpen _ hopen,
    { mem_source := ?_
      apply_self := ?_
      source_subset := subset_univ _
      contMDiffOn := hκ.mono fun x hx => hx.1
      contMDiffOn_symm := hκ'.mono fun x hx => hx.1
      mem_left_iff := fun x hx => ?_
      mem_right_iff := fun x hx => ?_ }⟩
  · rw [← axesInverse_zero, heq 0 h0]
    exact ⟨κ.map_target (hNκ h0), ⟨κ.map_target (hNκ h0),
      show κ (κ.symm 0) ∈ N by rwa [κ.right_inv (hNκ h0)]⟩⟩
  · rw [← axesInverse_zero, heq 0 h0]
    exact κ.right_inv (hNκ h0)
  · obtain ⟨h1, -⟩ := normSq_axesInverse hs (hNd hx.2.2)
    rw [hkey _ (subset_union_left.trans hO) x hx.2, sub_neg_eq_add, h1]
    show _ ↔ (κ x).im = 0
    exact ⟨fun h => by linarith, fun h => by rw [h, zero_add]⟩
  · obtain ⟨-, h2⟩ := normSq_axesInverse hs (hNd hx.2.2)
    rw [hkey _ (subset_union_right.trans hO) x hx.2, h2]
    show _ ↔ (κ x).re = 0
    rcases hs with rfl | rfl <;> exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Straight sided fingers.**  Every sided finger may be changed near the common points of its
two circles to one with the same end whose circles cross as axes of holomorphic coordinates. -/
theorem exists_straight_sidedFinger {R : Set D.Surface} {φ : ℂ → D.Surface} {C : Finset ℝ}
    {j : Fin D.k} (h : IsSidedFinger D R φ C j) :
    ∃ φ', IsSidedFinger D R φ' C j ∧ φ' 1 = φ 1 ∧
      HasStraightCrossings (range (discCircle φ' (-(1 / 2))))
        (range (discCircle φ' (1 / 2))) := by
  have hh : 1 / 2 < crossHeight ∧ crossHeight < 1 := by
    constructor
    · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    · rw [crossHeight, Real.sqrt_lt' one_pos]
      norm_num
  have hbox : IsOpen sidedBox := isOpen_Ioo.reProdIm isOpen_Ioo
  have hball : ∀ t : ℝ, t = 1 ∨ t = -1 → ∀ w ∈ ball (crossPoint t) (1 / 4),
      w ∈ sidedBox ∧ -(1 / 4) < w.re ∧ w.re < 1 / 4 ∧ w.im ≠ 0 ∧ w.im ≠ -4 ∧ 0 < t * w.im := by
    intro t ht w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hw)
    simp only [Complex.sub_re, Complex.sub_im, crossPoint, sub_zero] at h1 h2
    rcases ht with rfl | rfl
    all_goals
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h1.1, h1.2, fun e => ?_, fun e => ?_, ?_⟩ <;>
        linarith [hh.1, hh.2, h1.1, h1.2, h2.1, h2.2]
  have hcb : ∀ t : ℝ, t = 1 ∨ t = -1 → crossPoint t ∈ ball (crossPoint t) (1 / 4 : ℝ) :=
    fun t _ => mem_ball_self (by norm_num)
  have hWo : ∀ t : ℝ, t = 1 ∨ t = -1 → IsOpen (φ '' ball (crossPoint t) (1 / 4)) := fun t ht =>
    h.isDisc.isOpen_image isOpen_ball fun w hw => (hball t ht w hw).1
  have hdisj : Disjoint (φ '' ball (crossPoint 1) (1 / 4)) (φ '' ball (crossPoint (-1)) (1 / 4)) :=
    disjoint_left.2 fun x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩ => by
      obtain ⟨hao, -, -, -, -, ha'⟩ := hball 1 (Or.inl rfl) a ha
      obtain ⟨hbo, -, -, -, -, hb'⟩ := hball (-1) (Or.inr rfl) b hb
      obtain rfl := h.isDisc.injOn hao hbo (hax.trans hbx.symm)
      linarith
  obtain ⟨Ψ₁, κ₁, N₁, hd₁, hfix₁, hN₁, h0₁, hNd₁, hNO₁, hNκ₁, hκ₁, hκ₁', heq₁⟩ :=
    exists_diffeomorph_axes (Or.inl rfl) (h.isDisc.mono isOpen_ball fun w hw =>
      (hball 1 (Or.inl rfl) w hw).1) (hcb 1 (Or.inl rfl)) (hWo 1 (Or.inl rfl))
      (mem_image_of_mem φ (hcb 1 (Or.inl rfl)))
  obtain ⟨Ψ₂, κ₂, N₂, hd₂, hfix₂, hN₂, h0₂, hNd₂, hNO₂, hNκ₂, hκ₂, hκ₂', heq₂⟩ :=
    exists_diffeomorph_axes (Or.inr rfl) (h.isDisc.mono isOpen_ball fun w hw =>
      (hball (-1) (Or.inr rfl) w hw).1) (hcb (-1) (Or.inr rfl)) (hWo (-1) (Or.inr rfl))
      (mem_image_of_mem φ (hcb (-1) (Or.inr rfl)))
  set Ψ := Ψ₁.trans Ψ₂
  set W := φ '' ball (crossPoint 1) (1 / 4) ∪ φ '' ball (crossPoint (-1)) (1 / 4)
  have hfix : ∀ x ∉ W, Ψ x = x := fun x hx => by
    show Ψ₂ (Ψ₁ x) = x
    rw [hfix₁ x fun h => hx (Or.inl h), hfix₂ x fun h => hx (Or.inr h)]
  have hWW : ∀ x ∈ W, Ψ x ∈ W := fun x hx => by
    by_contra hne
    exact hne ((Ψ.injective (hfix _ hne)).symm ▸ hx)
  have hWbox : ∀ x ∈ W, ∃ w ∈ sidedBox, w.re < 9 / 10 ∧ w.im ≠ 0 ∧ w.im ≠ -4 ∧ φ w = x := by
    rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · obtain ⟨h1, -, h2, h3, h4, -⟩ := hball 1 (Or.inl rfl) w hw
      exact ⟨w, h1, by linarith, h3, h4, rfl⟩
    · obtain ⟨h1, -, h2, h3, h4, -⟩ := hball (-1) (Or.inr rfl) w hw
      exact ⟨w, h1, by linarith, h3, h4, rfl⟩
  have hWlow : ∀ x ∈ W, x ∉ ⋃ i, range (D.lower i) := fun x hx hl => by
    obtain ⟨w, hw, hre, -, -, rfl⟩ := hWbox x hx
    linarith [h.lt _ ((h.mem_lower w hw).1 hl)]
  have hWup : ∀ x ∈ W, x ∉ ⋃ i, range (D.upper i) := fun x hx hu => by
    obtain ⟨w, hw, -, -, him, rfl⟩ := hWbox x hx
    exact him (h.mem_upper w hw hu)
  have hiff : ∀ {T : Set D.Surface}, (∀ x ∈ W, x ∉ T) → ∀ z, Ψ (φ z) ∈ T ↔ φ z ∈ T :=
    fun hT z => by
      by_cases hz : φ z ∈ W
      · exact ⟨fun h => absurd h (hT _ (hWW _ hz)), fun h => absurd h (hT _ hz)⟩
      · rw [hfix _ hz]
  have hline : ∀ x : ℝ, x ∈ Ioo (-(11 / 5) : ℝ) 3 → Ψ (φ x) = φ x := fun x hx => hfix _ fun hW => by
    obtain ⟨w, hw, -, him, -, hwx⟩ := hWbox _ hW
    obtain rfl := h.isDisc.injOn hw ⟨hx, by simp⟩ hwx
    exact him (Complex.ofReal_im x)
  have hcell : ∀ x : ℝ, x ∈ Ioo (-(11 / 5) : ℝ) 3 →
      cellRegion D (Ψ ∘ φ) x = cellRegion D φ x := fun x hx => by
    rw [cellRegion, cellRegion, comp_apply, hline x hx]
  have hmid : ∀ x : ℝ, (∃ c ∈ C, c < x) → (∃ c ∈ C, x < c) → x ∈ Ioo (-(11 / 5) : ℝ) 3 :=
    fun x ⟨c, hc, hcx⟩ ⟨c', hc', hxc⟩ => ⟨by linarith [h.lt c hc],
      by linarith [h.lt_three_halves c' hc']⟩
  have hdet : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x : ℂ →L[ℝ] ℂ).det := fun x =>
    det_mfderiv_comp_pos (f := Ψ₁) (g := Ψ₂) (Ψ₁.contMDiff.mdifferentiable (by simp) x)
      (Ψ₂.contMDiff.mdifferentiable (by simp) _) (hd₁ x) (hd₂ _)
  have hsph : sphere (-(1 / 2) : ℂ) 1 ∪ sphere (1 / 2 : ℂ) 1 ⊆ sidedBox := fun w hw =>
    fingerBox_subset (closedBall_subset_fingerBox (by
      rcases hw with hw | hw
      exacts [(ball_half_subset (c := -(1 / 2)) (by simp)).2.1 hw,
        (ball_half_subset (c := 1 / 2) (by simp)).2.1 hw]))
  have hinj : InjOn (Ψ ∘ φ) sidedBox := Ψ.injective.comp_injOn h.isDisc.injOn
  refine ⟨Ψ ∘ φ, ⟨h.finite, ⟨hbox, Ψ.contMDiff.comp_contMDiffOn h.isDisc.contMDiffOn, hinj,
      fun z hz => det_mfderiv_comp_pos (h.isDisc.mdifferentiableAt hz)
        (Ψ.contMDiff.mdifferentiable (by simp) _) (h.isDisc.det_pos z hz) (hdet _)⟩,
      ?_, fun z hz => (hiff hWlow z).trans (h.mem_lower z hz),
      fun z hz hu => h.mem_upper z hz ((hiff hWup z).1 hu),
      fun hC z hz hi => ?_, h.lt, h.lt_three_halves, h.one_notMem, ?_, fun x hx hl hr => ?_,
      fun hC => ?_, fun x hx y hy => ?_⟩, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hb
    refine disjoint_left.1 h.avoids ⟨z, hz, rfl⟩ ((hiff (fun x hx hR => ?_) z).1 hb)
    obtain ⟨w, hw, -, -, -, rfl⟩ := hWbox x hx
    exact disjoint_left.1 h.avoids ⟨w, hw, rfl⟩ hR
  · exact (hiff hWup z).2 (h.line hC z hz hi)
  · rw [hcell 0 ⟨by norm_num, by norm_num⟩]
    exact h.start
  · rw [hcell x (hmid x hl hr)]
    exact h.square x hx hl hr
  · rw [hcell 2 ⟨by norm_num, by norm_num⟩]
    exact h.last hC
  · rw [hcell x hx, hcell y hy]
    exact h.separated x hx y hy
  · simpa using hline 1 ⟨by norm_num, by norm_num⟩
  · intro p hp
    rw [range_discCircle, range_discCircle] at hp
    obtain ⟨⟨a, ha, rfl⟩, b, hb, hba⟩ := hp
    obtain rfl := hinj (hsph (Or.inr hb)) (hsph (Or.inl ha)) hba
    rcases eq_crossPoint_of_mem_spheres ha hb with rfl | rfl
    · refine exists_isCrossingCoord_of_axes (Or.inl rfl) hinj hsph hN₁ h0₁ hNd₁
        (fun Z hZ => (hball 1 (Or.inl rfl) _ (hNO₁ Z hZ)).1) hNκ₁ hκ₁ hκ₁' fun Z hZ => ?_
      show Ψ₂ (Ψ₁ (φ (axesInverse 1 Z))) = _
      rw [heq₁ Z hZ]
      refine hfix₂ _ fun hmem => disjoint_right.1 hdisj hmem ?_
      rw [← heq₁ Z hZ]
      by_contra hne
      exact hne ((Ψ₁.injective (hfix₁ _ hne)).symm ▸ mem_image_of_mem φ (hNO₁ Z hZ))
    · refine exists_isCrossingCoord_of_axes (Or.inr rfl) hinj hsph hN₂ h0₂ hNd₂
        (fun Z hZ => (hball (-1) (Or.inr rfl) _ (hNO₂ Z hZ)).1) hNκ₂ hκ₂ hκ₂' fun Z hZ => ?_
      show Ψ₂ (Ψ₁ (φ (axesInverse (-1) Z))) = _
      rw [hfix₁ _ (disjoint_right.1 hdisj (mem_image_of_mem φ (hNO₂ Z hZ))), heq₂ Z hZ]

end FarFloer.Signs

end
