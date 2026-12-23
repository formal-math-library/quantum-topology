/-
Normal automorphisms along the edge of a Whitney disc extend after a boundary twist.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.TwistModel
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Push
import Canon.Lemmas.Topology.ContinuousLog
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The winding of a normal automorphism along the edge

A smooth family of orientation preserving automorphisms of the fibre along the edge of the Whitney
disc has a winding number.  After it is composed along the upper edge with the turns of a
boundary twist by minus this number, it extends over the whole disc.

## Main results

* `DiscEmbedding.exists_normalExtension_of_log`: the extension from a logarithm;
  `DiscEmbedding.exists_normalExtension`: the extension.
-/

open Set Filter Function Metric HandleCalculus.Wall
open scoped Manifold ContDiff Topology ComplexConjugate Classical

noncomputable section

namespace DiscEmbedding

/-- The turns of the fibre near the edge which undo the twist along the upper edge. -/
def edgeTurn (j : ℤ) (x : ℂ) : ℂ :=
  if x.im < 1 / 2 then 1 else Complex.exp (twistAngle j x.re * Complex.I)

/-- The turns do not vanish. -/
theorem edgeTurn_ne_zero (j : ℤ) (x : ℂ) : edgeTurn j x ≠ 0 := by
  rw [edgeTurn]
  split_ifs <;> simp [Complex.exp_ne_zero]

/-- Outside the band there is no turn. -/
theorem edgeTurn_eq_one {j : ℤ} {x : ℂ} (hx : 1 / 4 ≤ |x.re| ∨ x.im < 1 / 2) :
    edgeTurn j x = 1 := by
  rw [edgeTurn]
  split_ifs with h
  · rfl
  · obtain ⟨k, hk⟩ := exists_twistAngle_eq (j := j) (hx.resolve_right h)
    rw [hk, show (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k

/-- The open set on which the turns are smooth. -/
def edgeTurnDomain : Set ℂ := {x | 1 / 4 < |x.re| ∨ x.im < 1 / 2 ∨ 1 / 2 < x.im}

/-- It is open. -/
theorem isOpen_edgeTurnDomain : IsOpen edgeTurnDomain :=
  (isOpen_lt continuous_const Complex.continuous_re.abs).union
    ((isOpen_lt Complex.continuous_im continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_im))

/-- It holds the edge. -/
theorem whitneyEdge_subset_edgeTurnDomain : whitneyEdge ⊆ edgeTurnDomain := by
  rintro x ⟨-, h | h⟩
  · exact Or.inr (Or.inl (by rw [h]; norm_num))
  · by_cases hs : 1 / 4 < |x.re|
    · exact Or.inl hs
    · have := not_lt.1 hs
      exact Or.inr (Or.inr (by rw [h]; nlinarith [sq_abs x.re, abs_nonneg x.re]))

/-- The angle of the twist is smooth. -/
theorem contDiff_twistAngle (j : ℤ) : ContDiff ℝ ∞ (twistAngle j) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

/-- The turns are smooth there. -/
theorem contDiffAt_edgeTurn (j : ℤ) {x : ℂ} (hx : x ∈ edgeTurnDomain) :
    ContDiffAt ℝ ∞ (edgeTurn j) x := by
  have h1 : ∀ {y : ℂ}, ContDiffAt ℝ ∞ (fun z : ℂ => Complex.exp (twistAngle j z.re * Complex.I)) y :=
    fun {y} => ((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_twistAngle j).comp Complex.reCLM.contDiff)).mul contDiff_const)).contDiffAt
  rcases hx with hx | hx | hx
  · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re.abs).mem_nhds hx] with y hy
    exact edgeTurn_eq_one (Or.inl (le_of_lt hy))
  · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hx] with y hy
    exact if_pos hy
  · refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hx] with y hy
    exact if_neg (not_lt.2 (le_of_lt hy))

/-- The edge as a point of one of its two arcs. -/
private theorem edge_cases {x : ℂ} (hx : x ∈ whitneyEdge) :
    x.re ∈ Icc (-1 : ℝ) 1 ∧ (x.im = 0 ∨ x.im = 1 - x.re ^ 2) := by
  obtain ⟨⟨h0, h1⟩, h⟩ := hx
  exact ⟨⟨by nlinarith, by nlinarith⟩, h⟩

/-- Along an arc a map without zeros has a continuous logarithm with a given start. -/
private theorem exists_arcLog {c : ℂ → ℂ} {V : Set ℂ} (hc : ContinuousOn c V) (h0 : ∀ x ∈ V, c x ≠ 0)
    {γ : ℝ → ℂ} (hγ : Continuous γ) (hγV : ∀ s ∈ Icc (-1 : ℝ) 1, γ s ∈ V) {u : ℂ}
    (hu : Complex.exp u = c (γ (-1))) :
    ∃ L : ℝ → ℂ, Continuous L ∧ L (-1) = u ∧ (∀ s, 1 ≤ s → L s = L 1) ∧
      (∀ s, s ≤ -1 → L s = u) ∧ ∀ s ∈ Icc (-1 : ℝ) 1, Complex.exp (L s) = c (γ s) := by
  have hm : ∀ t : unitInterval, 2 * (t : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hcont : Continuous fun t : unitInterval => c (γ (2 * (t : ℝ) - 1)) :=
    hc.comp_continuous (hγ.comp (by fun_prop)) fun t => hγV _ (hm t)
  obtain ⟨U, hU, hexp, hU0⟩ := Complex.exists_continuous_log_path hcont
    (fun t => h0 _ (hγV _ (hm t))) (u := u) (by simpa using hu)
  refine ⟨fun s => U (projIcc 0 1 zero_le_one ((s + 1) / 2)),
    hU.comp (continuous_projIcc.comp (by fun_prop)), ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · simp [hU0]
  · simp [projIcc_of_right_le zero_le_one (show (1 : ℝ) ≤ (s + 1) / 2 by linarith)]
  · simp [projIcc_of_le_left zero_le_one (show (s + 1) / 2 ≤ (0 : ℝ) by linarith), hU0]
  · have h : (s + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    show Complex.exp (U _) = c (γ s)
    rw [hexp, projIcc_of_mem zero_le_one h]
    congr 2
    show 2 * ((s + 1) / 2) - 1 = s
    ring

/-- A map without zeros near the edge has, after the turns of some twist along the upper edge, a
continuous logarithm along the edge. -/
private theorem exists_edgeLog {c : ℂ → ℂ} {V : Set ℂ} (hV : whitneyEdge ⊆ V)
    (hc : ContinuousOn c V) (h0 : ∀ x ∈ V, c x ≠ 0) :
    ∃ (j : ℤ) (L : ℂ → ℂ), Continuous L ∧
      ∀ x ∈ whitneyEdge, Complex.exp (L x) = c x * edgeTurn j x := by
  set γb : ℝ → ℂ := fun s => ⟨s, 0⟩ with hγb
  set γt : ℝ → ℂ := fun s => ⟨s, 1 - s ^ 2⟩ with hγt
  have hcont : ∀ f : ℝ → ℝ, Continuous f → Continuous fun s : ℝ => (⟨s, f s⟩ : ℂ) := fun f hf =>
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hf)
  have hb : ∀ s ∈ Icc (-1 : ℝ) 1, γb s ∈ V := fun s hs =>
    hV (whitneyEdge_eq ▸ Or.inl ⟨s, hs, rfl⟩)
  have ht : ∀ s ∈ Icc (-1 : ℝ) 1, γt s ∈ V := fun s hs =>
    hV (whitneyEdge_eq ▸ Or.inr ⟨s, hs, rfl⟩)
  have hm1 : γb (-1) = γt (-1) := Complex.ext rfl (by simp [hγb, hγt])
  have hp1 : γb 1 = γt 1 := Complex.ext rfl (by simp [hγb, hγt])
  set u := Complex.log (c (γb (-1)))
  have hu : Complex.exp u = c (γb (-1)) := Complex.exp_log (h0 _ (hb _ ⟨le_rfl, by norm_num⟩))
  obtain ⟨Lb, hLb, hLb0, hLb1, hLb2, hLbe⟩ := exists_arcLog hc h0 (hcont _ continuous_const) hb hu
  obtain ⟨Lt, hLt, hLt0, hLt1, hLt2, hLte⟩ := exists_arcLog hc h0
    (hcont (fun s => 1 - s ^ 2) (by fun_prop)) ht (u := u) (by rw [hu, hm1])
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hLte 1 ⟨by norm_num, le_rfl⟩).trans ((congrArg c hp1.symm).trans
      (hLbe 1 ⟨by norm_num, le_rfl⟩).symm))
  set D : ℝ → ℂ := fun s => Lt s + twistAngle (-m) s * Complex.I - Lb s with hD
  have hDc : Continuous D :=
    (hLt.add ((Complex.continuous_ofReal.comp (contDiff_twistAngle _).continuous).mul
      continuous_const)).sub hLb
  have hDend : ∀ s, 1 ≤ |s| → D s = 0 := fun s hs => by
    rcases le_abs'.1 hs with h | h
    · have h0' : twistAngle (-m) s = 0 := by
        rw [twistAngle, Real.smoothTransition.zero_of_nonpos
          (show 2 * s + 1 / 2 ≤ 0 by linarith), mul_zero]
      simp [hD, hLb2 s h, hLt2 s h, h0']
    · have h1' : twistAngle (-m) s = 2 * Real.pi * ((-m : ℤ) : ℝ) := by
        rw [twistAngle, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s + 1 / 2 by linarith),
          mul_one]
      simp only [hD, hLb1 s h, hLt1 s h, h1', hm]
      push_cast
      ring
  set κ : ℂ → ℝ := fun x => max 0 (min 1 (x.im / (1 - x.re ^ 2))) with hκ
  have hκle : ∀ x, |κ x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [le_max_left (0 : ℝ) (min 1 (x.im / (1 - x.re ^ 2)))],
      max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨-m, fun x => Lb x.re + κ x • D x.re, ?_, fun x hx => ?_⟩
  · refine (hLb.comp Complex.continuous_re).add (continuous_iff_continuousAt.2 fun x => ?_)
    by_cases h : 1 ≤ |x.re|
    · have hzero : κ x • D x.re = 0 := by simp [hDend _ h]
      show Tendsto (fun y => κ y • D y.re) (𝓝 x) (𝓝 (κ x • D x.re))
      rw [hzero]
      refine squeeze_zero_norm (fun y => ?_) ((hDc.comp Complex.continuous_re).norm.tendsto' x 0
        (by simp [hDend _ h]))
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hκle y)
    · have hne : 1 - x.re ^ 2 ≠ 0 := by
        have := not_le.1 h
        nlinarith [sq_abs x.re, abs_nonneg x.re]
      show ContinuousAt (fun y => κ y • D y.re) x
      refine ContinuousAt.smul (f := κ) (g := fun y => D y.re) ?_
        (hDc.comp Complex.continuous_re).continuousAt
      exact continuousAt_const.max (continuousAt_const.min
        (Complex.continuous_im.continuousAt.div (by fun_prop) hne))
  · obtain ⟨hre, him | him⟩ := edge_cases hx
    · have hx' : x = γb x.re := Complex.ext rfl him
      have h1 : edgeTurn (-m) x = 1 := edgeTurn_eq_one (Or.inr (by rw [him]; norm_num))
      simp only [hκ, him, zero_div, min_eq_right zero_le_one, max_self, zero_smul, add_zero,
        hLbe _ hre, h1, mul_one]
      exact congrArg c hx'.symm
    · have hx' : x = γt x.re := Complex.ext rfl him
      have hsum : Lb x.re + κ x • D x.re = Lt x.re + twistAngle (-m) x.re * Complex.I := by
        by_cases h : 1 ≤ |x.re|
        · rw [hDend _ h, smul_zero, add_zero]
          have := hDend _ h
          simp only [hD, sub_eq_zero] at this
          exact this.symm
        · have hne : 1 - x.re ^ 2 ≠ 0 := by
            have := not_le.1 h
            nlinarith [sq_abs x.re, abs_nonneg x.re]
          simp only [hκ, him, div_self hne, min_self, max_eq_right zero_le_one, one_smul, hD]
          ring
      show Complex.exp (Lb x.re + κ x • D x.re) = _
      rw [hsum, Complex.exp_add, hLte _ hre]
      refine congrArg₂ (· * ·) (congrArg c hx'.symm) ?_
      rw [edgeTurn]
      split_ifs with h
      · have h4 : 1 / 4 ≤ |x.re| := by
          rw [him] at h
          nlinarith [sq_abs x.re, abs_nonneg x.re]
        obtain ⟨k, hk⟩ := exists_twistAngle_eq (j := -m) h4
        rw [hk, show (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      · rfl

/-- A map between real-linear planes with positive determinant, divided by its value at `1`, is
convexly joined to the identity by automorphisms. -/
private theorem eq_zero_of_convex {A : ℂ →L[ℝ] ℂ} (hA : 0 < (conj (A 1) * A Complex.I).im)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u : ℂ}
    (hu : (1 - t) • u + t • ((A 1)⁻¹ * A u) = 0) : u = 0 := by
  have hc : A 1 ≠ 0 := fun h => by simp [h] at hA
  set T := (A 1)⁻¹ * A Complex.I with hT
  have hTim : 0 < T.im := by
    have h : T = (Complex.normSq (A 1))⁻¹ • (conj (A 1) * A Complex.I) := by
      rw [hT, Complex.inv_def, Complex.real_smul]; push_cast; ring
    rw [h, Complex.smul_im]
    exact mul_pos (inv_pos.2 (Complex.normSq_pos.2 hc)) hA
  have hu' : u = u.re • (1 : ℂ) + u.im • Complex.I := by
    simp
  have hAu : (A 1)⁻¹ * A u = u.re • (1 : ℂ) + u.im • T := by
    conv_lhs => rw [hu', map_add, map_smul, map_smul]
    rw [mul_add, mul_smul_comm, mul_smul_comm, inv_mul_cancel₀ hc]
  rw [hAu] at hu
  have him := congrArg Complex.im hu
  have hre := congrArg Complex.re hu
  simp only [Complex.add_im, Complex.smul_im, Complex.one_im, Complex.zero_im, smul_eq_mul,
    Complex.add_re, Complex.smul_re, Complex.one_re, Complex.zero_re] at him hre
  have hpos : 0 < (1 - t) + t * T.im := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; simp
    · nlinarith [ht.2, mul_pos h hTim]
  have hb : u.im = 0 := by
    have : u.im * ((1 - t) + t * T.im) = 0 := by linear_combination him
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have ha : u.re = 0 := by rw [hb] at hre; linear_combination hre
  exact Complex.ext ha hb

/-- A smooth family of automorphisms with positive determinant near a compact set, turned by `w`
so that its value at `1` has a continuous logarithm on the set, extends over the plane. -/
theorem exists_normalExtension_of_log {S : Set ℂ} (hS : IsCompact S) {w : ℂ → ℂ} {Vw : Set ℂ}
    (hVw : IsOpen Vw) (hSw : S ⊆ Vw) (hws : ∀ x ∈ Vw, ContDiffAt ℝ ∞ w x)
    (hw0 : ∀ x ∈ Vw, w x ≠ 0) {A : ℂ → ℂ →L[ℝ] ℂ} {V : Set ℂ} (hV : IsOpen V) (hVe : S ⊆ V)
    (hA : ContDiffOn ℝ ∞ A V) (hpos : ∀ x ∈ V, 0 < (conj (A x 1) * A x Complex.I).im)
    {L₀ : ℂ → ℂ} (hL₀ : Continuous L₀) (hexp : ∀ x ∈ S, Complex.exp (L₀ x) = A x 1 * w x) :
    ∃ B : ℂ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ B ∧ (∀ x, Injective (B x)) ∧
      ∀ᶠ x in 𝓝ˢ S, ∀ v, B x v = A x (w x * v) := by
  set c : ℂ → ℂ := fun x => A x 1
  have hc0 : ∀ x ∈ V, c x ≠ 0 := fun x hx h => by
    have := hpos x hx
    simp only [c] at h
    simp [h] at this
  have hcs : ∀ x ∈ V, ContDiffAt ℝ ∞ c x := fun x hx =>
    (hA.contDiffAt (hV.mem_nhds hx)).clm_apply contDiffAt_const
  obtain ⟨L₁, hL₁, hclose, -⟩ := hL₀.exists_contDiff_approx (⊤ : ℕ∞) continuous_const
    (fun _ => show (0 : ℝ) < 1 by norm_num)
  set V' : Set ℂ := V ∩ Vw ∩
    {x | 0 < (c x * w x * Complex.exp (-L₁ x)).re} with hV'
  have hV'o : IsOpen V' := by
    refine (ContinuousOn.isOpen_inter_preimage (f := fun x =>
      (c x * w x * Complex.exp (-L₁ x)).re) (fun x hx => ?_) (hV.inter hVw)
      isOpen_Ioi)
    exact (Complex.continuous_re.continuousAt.comp (((hcs x hx.1).continuousAt.mul
      (hws x hx.2).continuousAt).mul
        (Complex.continuous_exp.comp hL₁.continuous.neg).continuousAt)).continuousWithinAt
  have hV'e : S ⊆ V' := fun x hx => by
    refine ⟨⟨hVe hx, hSw hx⟩, ?_⟩
    show 0 < (c x * w x * Complex.exp (-L₁ x)).re
    rw [← hexp x hx, ← Complex.exp_add, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h1 : |(L₀ x + -L₁ x).im| < 1 := by
      refine (Complex.abs_im_le_norm _).trans_lt ?_
      rw [← sub_eq_add_neg, ← dist_eq_norm, dist_comm]
      exact hclose x
    constructor <;> linarith [abs_lt.1 h1, Real.two_le_pi]
  set L : ℂ → ℂ := fun x => L₁ x + Complex.log (c x * w x * Complex.exp (-L₁ x))
  have hLe : ∀ x ∈ V', Complex.exp (L x) = c x * w x := fun x hx => by
    have hne : c x * w x * Complex.exp (-L₁ x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hc0 x hx.1.1) (hw0 x hx.1.2)) (Complex.exp_ne_zero _)
    rw [Complex.exp_add, Complex.exp_log hne, mul_comm, mul_assoc, ← Complex.exp_add]
    simp
  have hLs : ∀ x ∈ V', ContDiffAt ℝ ∞ L x := fun x hx => by
    refine hL₁.contDiffAt.add ?_
    exact ((Complex.contDiffAt_log (n := ∞) (Complex.mem_slitPlane_iff.2 (Or.inl hx.2))).restrict_scalars
      ℝ).comp x (((hcs x hx.1.1).mul (hws x hx.1.2)).mul
        ((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).comp hL₁.neg).contDiffAt)
  -- the cutoff
  obtain ⟨K, hK, heK, hKV⟩ := exists_compact_between hS hV'o hV'e
  obtain ⟨K', hK', hKK', hK'V⟩ := exists_compact_between hK hV'o hKV
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℂ) isOpen_interior.isClosed_compl hK.isClosed
    (disjoint_left.2 fun x h h' => h (hKK' h'))
  set B : ℂ → ℂ →L[ℝ] ℂ := fun x => if x ∈ K' then
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (χ x • L x))).comp
        ((1 - χ x) • ContinuousLinearMap.id ℝ ℂ + χ x •
          (ContinuousLinearMap.mul ℝ ℂ (c x * w x)⁻¹).comp
            ((A x).comp (ContinuousLinearMap.mul ℝ ℂ (w x))))
    else ContinuousLinearMap.id ℝ ℂ
  have hout : ∀ x ∉ interior K', χ x = 0 := fun x hx => hχ0 hx
  have hBout : ∀ x ∉ interior K', B x = ContinuousLinearMap.id ℝ ℂ := fun x hx => by
    simp only [B]
    split_ifs
    · ext v
      simp [hout x hx]
    · rfl
  have hBin : ∀ x ∈ K', ∀ v, B x v = Complex.exp (χ x • L x) *
      ((1 - χ x) • v + χ x • ((c x * w x)⁻¹ * A x (w x * v))) := fun x hx v => by
    simp only [B, if_pos hx]
    simp
    ring
  refine ⟨B, contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, ?_⟩
  · by_cases hx : x ∈ K'
    · have hxV := hK'V hx
      have hmul := (ContinuousLinearMap.mul ℝ ℂ).contDiff (n := (∞ : WithTop ℕ∞))
      have hχs : ContDiffAt ℝ ∞ χ x := χ.contMDiff.contDiff.contDiffAt
      have hform : ContDiffAt ℝ ∞ (fun y =>
          (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (χ y • L y))).comp
            ((1 - χ y) • ContinuousLinearMap.id ℝ ℂ + χ y •
              (ContinuousLinearMap.mul ℝ ℂ (c y * w y)⁻¹).comp
                ((A y).comp (ContinuousLinearMap.mul ℝ ℂ (w y))))) x :=
        (hmul.contDiffAt.comp x ((Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)).contDiffAt.comp x
          (hχs.smul (hLs x hxV)))).clm_comp
          (((contDiffAt_const.sub hχs).smul contDiffAt_const).add (hχs.smul
            ((hmul.contDiffAt.comp x (((hcs x hxV.1.1).mul (hws x hxV.1.2)).inv
              (mul_ne_zero (hc0 x hxV.1.1) (hw0 x hxV.1.2)))).clm_comp
              ((hA.contDiffAt (hV.mem_nhds hxV.1.1)).clm_comp
                (hmul.contDiffAt.comp x (hws x hxV.1.2))))))
      refine hform.congr_of_eventuallyEq ?_
      filter_upwards [hV'o.mem_nhds hxV] with y hy
      by_cases hyK : y ∈ K'
      · simp only [B, if_pos hyK]
      · ext v
        simp [B, hyK, hout y fun h => hyK (interior_subset h)]
    · refine (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact if_neg hy
  · rw [injective_iff_map_eq_zero]
    intro v hv
    by_cases hx : x ∈ K'
    · rw [hBin x hx] at hv
      have h1 := (mul_eq_zero.1 hv).resolve_left (Complex.exp_ne_zero _)
      have h2 : (1 - χ x) • (w x * v) + χ x • ((A x 1)⁻¹ * A x (w x * v)) = 0 := by
        have h3 := congrArg (w x * ·) h1
        simp only [mul_zero, mul_add, mul_smul_comm] at h3
        refine Eq.trans ?_ h3
        congr 2
        show (c x)⁻¹ * A x (w x * v) = w x * ((c x * w x)⁻¹ * A x (w x * v))
        have := hw0 x (hK'V hx).1.2
        have := hc0 x (hK'V hx).1.1
        field_simp
      exact (mul_eq_zero.1 (eq_zero_of_convex (hpos x (hK'V hx).1.1)
        (hχI x) h2)).resolve_left (hw0 x (hK'V hx).1.2)
    · rwa [hBout x fun h => hx (interior_subset h), ContinuousLinearMap.id_apply] at hv
  · refine eventually_of_mem (isOpen_interior.mem_nhdsSet.2 heK) fun x hx v => ?_
    have hxK : x ∈ K := interior_subset hx
    have hxK' : x ∈ K' := interior_subset (hKK' hxK)
    rw [hBin x hxK', hχ1 hxK, Pi.one_apply, sub_self, zero_smul, zero_add, one_smul, one_smul,
      hLe x (hK'V hxK'), ← mul_assoc, mul_inv_cancel₀
        (mul_ne_zero (hc0 x (hK'V hxK').1.1) (hw0 x (hK'V hxK').1.2)), one_mul]

/-- **The extension.** A smooth family of orientation preserving automorphisms of the fibre near
the edge extends over the plane after it is composed with the turns of some boundary twist. -/
theorem exists_normalExtension {A : ℂ → ℂ →L[ℝ] ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hVe : whitneyEdge ⊆ V) (hA : ContDiffOn ℝ ∞ A V)
    (hpos : ∀ x ∈ V, 0 < (conj (A x 1) * A x Complex.I).im) :
    ∃ (j : ℤ) (B : ℂ → ℂ →L[ℝ] ℂ), ContDiff ℝ ∞ B ∧ (∀ x, Injective (B x)) ∧
      ∀ᶠ x in 𝓝ˢ whitneyEdge, ∀ v, B x v = A x (edgeTurn j x * v) := by
  have hc0 : ∀ x ∈ V, A x 1 ≠ 0 := fun x hx h => by
    have := hpos x hx
    simp [h] at this
  obtain ⟨j, L₀, hL₀, hexp⟩ := exists_edgeLog hVe
    ((hA.clm_apply contDiffOn_const).continuousOn) hc0
  exact ⟨j, exists_normalExtension_of_log isCompact_whitneyEdge isOpen_edgeTurnDomain
    whitneyEdge_subset_edgeTurnDomain (fun x hx => contDiffAt_edgeTurn j hx)
    (fun x _ => edgeTurn_ne_zero j x) hV hVe hA hpos hL₀ hexp⟩

end DiscEmbedding
