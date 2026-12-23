/-
Lines through the hole of the far end of an edge, made into loops around the near end.
-/
import Canon.Lemmas.Clasper.RootedSlab.FamilyIsotopy
import Canon.Lemmas.Clasper.TreeSurgery.Carry
import Canon.Lemmas.Clasper.TreeSurgery.Regions

/-!
# Loops of the lines at the far end of an edge

The vertical lines over the points `21/5 + 2 + (X - 4)/100`, `3 ≤ X ≤ 7/2`, run through the hole
of the far end of the standard edge next to its core.  An isotopy supported in the tube of that
core, away from both cores, bends them so that the surgery on the edge carries them to nested
loops in the plane of the coordinates around the near core, each with half a circle about that
core.

## Main definitions and results

* `Clasper.RootedSlab.loopFoot`, `loopRadius`, `loopGraph`, `loopPoint`: the lines and the loops.
* `Clasper.RootedSlab.exists_loopIsotopy`: the isotopy.
-/

open Set Function
open scoped Manifold ContDiff Topology
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one monotone_step)

noncomputable section

namespace Clasper.RootedSlab

open TreeSurgery

/-- The foot of the line numbered `X`. -/
def loopFoot (X : ℝ) : ℂ := ((21 / 5 + 2 + (X - 4) / 100 : ℝ) : ℂ)

/-- The radius of the half circle in the loop numbered `X`. -/
def loopRadius (X : ℝ) : ℝ := 1 / 50 - (X - 3) / 100

/-- The cut-off of the part of the loop on the circle. -/
def loopBlend (X y : ℝ) : ℝ := 1 - step ((39 / 40) ^ 2) ((79 / 80) ^ 2) (y ^ 2 / loopRadius X ^ 2)

/-- The bent line before the slide, in the middle. -/
def loopInner (X y : ℝ) : ℝ :=
  (1 - loopBlend X y) * (22 / 5 + (X - 3) / 10) +
    loopBlend X y * (4 - √(loopRadius X ^ 2 - y ^ 2))

/-- The cut-off of the bent part of a line. -/
def loopOpen (y : ℝ) : ℝ := 1 - step ((461 / 10000) ^ 2) ((495 / 10000) ^ 2) (y ^ 2)

/-- The bent line before the slide, as a graph over the transverse coordinate. -/
def loopGraph (X y : ℝ) : ℝ := (1 - loopOpen y) * X + loopOpen y * loopInner X y

/-- The point of the loop numbered `X` at the transverse coordinate `y`. -/
def loopPoint (X y : ℝ) : ℂ := ⟨slideRe (loopGraph X y) y, y⟩

/-- The cut-off on the circle takes values in the unit interval. -/
theorem loopBlend_mem (X y : ℝ) : 0 ≤ loopBlend X y ∧ loopBlend X y ≤ 1 :=
  ⟨sub_nonneg.2 (step_le_one _ _ _), sub_le_self _ (step_nonneg _ _ _)⟩

/-- The cut-off of the bent part takes values in the unit interval. -/
theorem loopOpen_mem (y : ℝ) : 0 ≤ loopOpen y ∧ loopOpen y ≤ 1 :=
  ⟨sub_nonneg.2 (step_le_one _ _ _), sub_le_self _ (step_nonneg _ _ _)⟩

/-- Beyond `495/10000` the lines are not bent. -/
theorem loopGraph_of_ge (X : ℝ) {y : ℝ} (h : 495 / 10000 ≤ |y|) : loopGraph X y = X := by
  have h2 : (495 / 10000 : ℝ) ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (by norm_num) h 2
  rw [loopGraph, loopOpen, step_of_ge (by norm_num) h2]
  ring

/-- The radii are between `7/500` and `21/1000`. -/
theorem loopRadius_bounds {X : ℝ} (hX : X ∈ Icc (29 / 10 : ℝ) (18 / 5)) :
    7 / 500 ≤ loopRadius X ∧ loopRadius X ≤ 21 / 1000 := by
  unfold loopRadius
  constructor <;> linarith [hX.1, hX.2]

/-- Where the cut-off on the circle is not zero the transverse coordinate is less than the
radius. -/
theorem abs_lt_of_loopBlend {X y : ℝ} (hr : 0 < loopRadius X) (h : loopBlend X y ≠ 0) :
    |y| < 79 / 80 * loopRadius X := by
  by_contra hc
  refine h ?_
  have h2 : (79 / 80 : ℝ) ^ 2 ≤ y ^ 2 / loopRadius X ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← mul_pow, ← sq_abs y]
    exact pow_le_pow_left₀ (by positivity) (not_lt.1 hc) 2
  rw [loopBlend, step_of_ge (by norm_num) h2, sub_self]

/-- The bent lines stay between `79/20` and `223/50` before the slide, in the middle. -/
theorem loopInner_bounds {X : ℝ} (hX : X ∈ Icc (29 / 10 : ℝ) (18 / 5)) (y : ℝ) :
    79 / 20 ≤ loopInner X y ∧ loopInner X y ≤ 223 / 50 := by
  obtain ⟨b, b'⟩ := loopBlend_mem X y
  obtain ⟨r, r'⟩ := loopRadius_bounds hX
  have s := Real.sqrt_nonneg (loopRadius X ^ 2 - y ^ 2)
  have s' : √(loopRadius X ^ 2 - y ^ 2) ≤ loopRadius X :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  unfold loopInner
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show 79 / 20 ≤ 22 / 5 + (X - 3) / 10 by linarith [hX.1])
      (sub_nonneg.2 b'), mul_le_mul_of_nonneg_left
        (show 79 / 20 ≤ 4 - √(loopRadius X ^ 2 - y ^ 2) by linarith) b]
  · nlinarith [mul_le_mul_of_nonneg_left (show 22 / 5 + (X - 3) / 10 ≤ 223 / 50 by linarith [hX.2])
      (sub_nonneg.2 b'), mul_le_mul_of_nonneg_left
        (show 4 - √(loopRadius X ^ 2 - y ^ 2) ≤ 223 / 50 by linarith) b]

/-- At a fixed transverse coordinate the bent lines move to the right with the number at a rate
of at least `1/100`. -/
theorem loopGraph_strongMono {X X' : ℝ} (hX : X ∈ Icc (29 / 10 : ℝ) (18 / 5))
    (hX' : X' ∈ Icc (29 / 10 : ℝ) (18 / 5)) (hle : X ≤ X') (y : ℝ) :
    1 / 100 * (X' - X) ≤ loopGraph X' y - loopGraph X y := by
  obtain ⟨r, r'⟩ := loopRadius_bounds hX
  obtain ⟨q, q'⟩ := loopRadius_bounds hX'
  have hrq : loopRadius X' ≤ loopRadius X := by unfold loopRadius; linarith
  obtain ⟨b, b'⟩ := loopBlend_mem X y
  obtain ⟨c, c'⟩ := loopBlend_mem X' y
  have hcb : loopBlend X' y ≤ loopBlend X y := by
    unfold loopBlend
    have : y ^ 2 / loopRadius X ^ 2 ≤ y ^ 2 / loopRadius X' ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity)
        (pow_le_pow_left₀ (by linarith) hrq 2)
    linarith [monotone_step (show ((39 / 40 : ℝ)) ^ 2 < (79 / 80) ^ 2 by norm_num) this]
  set s := √(loopRadius X ^ 2 - y ^ 2)
  set s' := √(loopRadius X' ^ 2 - y ^ 2) with hs'
  have hinner : 1 / 100 * (X' - X) ≤ loopInner X' y - loopInner X y := by
    have e : loopInner X' y - loopInner X y = (1 - loopBlend X' y) * ((X' - X) / 10) +
        loopBlend X' y * (s - s') +
        (loopBlend X y - loopBlend X' y) * (22 / 5 + (X - 3) / 10 - (4 - s)) := by
      simp only [loopInner, s, hs']
      ring
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have h3 : 0 ≤ (loopBlend X y - loopBlend X' y) * (22 / 5 + (X - 3) / 10 - (4 - s)) :=
      mul_nonneg (sub_nonneg.2 hcb) (by linarith [hX.1])
    have h2 : loopBlend X' y * ((X' - X) / 100) ≤ loopBlend X' y * (s - s') := by
      by_cases h : loopBlend X' y = 0
      · simp [h]
      refine mul_le_mul_of_nonneg_left ?_ c
      have hy := abs_lt.1 (abs_lt_of_loopBlend (by linarith) h)
      have e1 : s ^ 2 = loopRadius X ^ 2 - y ^ 2 := Real.sq_sqrt (by nlinarith)
      have e2 : s' ^ 2 = loopRadius X' ^ 2 - y ^ 2 := Real.sq_sqrt (by nlinarith)
      have h4 : 0 < s' := Real.sqrt_pos.2 (by nlinarith)
      have hsr : s ≤ loopRadius X :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
      have hsr' : s' ≤ loopRadius X' :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
      have hss : s' ≤ s := Real.sqrt_le_sqrt (by nlinarith)
      have hd : (X' - X) / 100 = loopRadius X - loopRadius X' := by unfold loopRadius; ring
      rw [hd]
      nlinarith
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left (show (X' - X) / 100 ≤ (X' - X) / 10 by linarith)
      (sub_nonneg.2 c')]
  obtain ⟨o, o'⟩ := loopOpen_mem y
  unfold loopGraph
  nlinarith [mul_le_mul_of_nonneg_left hinner o,
    mul_le_mul_of_nonneg_left (show 1 / 100 * (X' - X) ≤ X' - X by linarith) (sub_nonneg.2 o')]

/-- Where the radius is positive the bent lines depend smoothly on both parameters. -/
theorem contDiffAt_loopGraph {p : ℝ × ℝ} (hr : 0 < loopRadius p.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => loopGraph p.1 p.2) p := by
  have hy : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2) p := contDiffAt_snd
  have hR : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => loopRadius p.1) p := by
    unfold loopRadius
    fun_prop
  have hq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2 ^ 2 / loopRadius p.1 ^ 2) p :=
    (hy.pow 2).div (hR.pow 2) (pow_ne_zero _ hr.ne')
  have hB : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => loopBlend p.1 p.2) p :=
    contDiffAt_const.sub ((contDiff_step _ _).contDiffAt.comp p hq)
  have hprod : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => loopBlend p.1 p.2 *
      (4 - √(loopRadius p.1 ^ 2 - p.2 ^ 2))) p := by
    by_cases h : p.2 ^ 2 < loopRadius p.1 ^ 2
    · exact hB.mul (contDiffAt_const.sub (((hR.pow 2).sub (hy.pow 2)).sqrt (sub_pos.2 h).ne'))
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      have h1 : (79 / 80 : ℝ) ^ 2 < p.2 ^ 2 / loopRadius p.1 ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith [not_lt.1 h, pow_pos hr 2]
      filter_upwards [hq.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h1)] with z hz
      rw [loopBlend, step_of_ge (by norm_num) (le_of_lt hz), sub_self, zero_mul]
  have hO : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => loopOpen p.2) p :=
    contDiffAt_const.sub ((contDiff_step _ _).contDiffAt.comp p (hy.pow 2))
  unfold loopGraph loopInner
  exact ((contDiffAt_const.sub hO).mul contDiffAt_fst).add (hO.mul
    (((contDiffAt_const.sub hB).mul (by fun_prop)).add hprod))

/-- The motion of the points of the plane that bends the lines, at the time `v`. -/
def loopMotion (v : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re + Real.smoothTransition v * (loopGraph z.re z.im - z.re), z.im⟩

/-- A smooth map with a smooth left inverse has an injective differential. -/
theorem injective_fderiv_of_leftInverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → F} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (h : LeftInverse g f)
    (x : F) : Injective (fderiv ℝ f x) := by
  refine LeftInverse.injective (g := fderiv ℝ g (f x)) fun w => ?_
  have := congrArg (fun L : F →L[ℝ] F => L w)
    (((hg _).hasFDerivAt.comp x (hf x).hasFDerivAt).unique
      (show HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ F) x from h.id ▸ hasFDerivAt_id x))
  simpa using this

/-- **The planar bending.**  An isotopy of the plane supported in a compact part of a thin
rectangle, off the point `4`, takes each vertical line numbered between `3` and `7/2` to its bent
line. -/
theorem exists_planeBend :
    ∃ φ : SupportedIsotopy 𝓘(ℝ, ℂ) ℂ,
      φ.support ⊆ {z : ℂ | 5 / 2 < z.re ∧ z.re < 26 / 5 ∧ |z.im| < 4999 / 100000} \ {4} ∧
      ∀ X ∈ Icc (3 : ℝ) (7 / 2), ∀ y, φ.toFun 1 ⟨X, y⟩ = ⟨loopGraph X y, y⟩ := by
  set O : Set ℂ := Complex.re ⁻¹' Ioo (29 / 10) (18 / 5)
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_re
  have hrad : ∀ z ∈ O, 0 < loopRadius z.re := fun z hz =>
    lt_of_lt_of_le (by norm_num) (loopRadius_bounds (Ioo_subset_Icc_self hz)).1
  set W : Set (ℝ × ℂ) := univ ×ˢ O
  have hW : IsOpen W := isOpen_univ.prod hO
  have hre : ∀ p ∈ W, ContDiffAt ℝ ∞ (fun p : ℝ × ℂ =>
      p.2.re + Real.smoothTransition p.1 * (loopGraph p.2.re p.2.im - p.2.re)) p := by
    intro p hp
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => p.2.re) p :=
      (Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => p.2.im) p :=
      (Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => loopGraph p.2.re p.2.im) p :=
      ContDiffAt.comp p (g := fun q : ℝ × ℝ => loopGraph q.1 q.2)
        (f := fun p : ℝ × ℂ => (p.2.re, p.2.im)) (contDiffAt_loopGraph (hrad _ hp.2))
        (h1.prodMk h2)
    exact h1.add ((Real.smoothTransition.contDiff.contDiffAt.comp p contDiffAt_fst).mul
      (h3.sub h1))
  have hκ : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => loopMotion p.1 p.2) W := by
    intro p hp
    have e : (fun p : ℝ × ℂ => loopMotion p.1 p.2) = fun p =>
        Complex.equivRealProdCLM.symm (p.2.re +
          Real.smoothTransition p.1 * (loopGraph p.2.re p.2.im - p.2.re), p.2.im) := by
      funext q
      exact (Complex.ext (by simp [loopMotion]) (by simp [loopMotion]))
    rw [e]
    exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp p ((hre p hp).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt)).contDiffWithinAt
  have hmono : ∀ v y : ℝ, ∀ a ∈ Ioo (29 / 10 : ℝ) (18 / 5), ∀ b ∈ Ioo (29 / 10 : ℝ) (18 / 5),
      a ≤ b → 1 / 100 * (b - a) ≤ (b + Real.smoothTransition v * (loopGraph b y - b)) -
        (a + Real.smoothTransition v * (loopGraph a y - a)) := fun v y a ha b hb hab => by
    have h := loopGraph_strongMono (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab y
    nlinarith [mul_le_mul_of_nonneg_left h (Real.smoothTransition.nonneg v),
      mul_le_mul_of_nonneg_left (show 1 / 100 * (b - a) ≤ b - a by linarith)
        (sub_nonneg.2 (Real.smoothTransition.le_one v))]
  have hinj : InjOn (fun p : ℝ × ℂ => (p.1, loopMotion p.1 p.2)) W := by
    rintro ⟨v, z⟩ ⟨-, hz⟩ ⟨v', z'⟩ ⟨-, hz'⟩ he
    obtain ⟨rfl, he⟩ := Prod.mk_inj.1 he
    change loopMotion v z = loopMotion v z' at he
    have h1 := congrArg Complex.im he
    have h2 := congrArg Complex.re he
    simp only [loopMotion] at h1 h2
    rw [h1] at h2
    refine Prod.ext rfl (Complex.ext ?_ h1)
    rcases le_total z.re z'.re with hle | hle
    · linarith [hmono v z'.im z.re hz z'.re hz' hle]
    · linarith [hmono v z'.im z'.re hz' z.re hz hle]
  have hder : ∀ p ∈ W,
      Bijective (fderiv ℝ (fun p : ℝ × ℂ => (p.1, loopMotion p.1 p.2)) p) := by
    intro p hp
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℂ => loopMotion p.1 p.2) p :=
      ((hκ p hp).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)
    rw [(hasFDerivAt_fst.prodMk hd.hasFDerivAt).fderiv]
    set D := fderiv ℝ (fun p : ℝ × ℂ => loopMotion p.1 p.2) p
    have him : ∀ w, (D w).im = w.2.im := fun w => by
      have h1 := Complex.imCLM.hasFDerivAt.comp p hd.hasFDerivAt
      have e : (⇑Complex.imCLM ∘ fun q : ℝ × ℂ => loopMotion q.1 q.2) = fun q => q.2.im := rfl
      rw [e] at h1
      have h2 : HasFDerivAt (fun q : ℝ × ℂ => q.2.im)
          (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
        Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd
      exact congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L w) (h1.unique h2)
    have hone : 1 / 100 ≤ (D (0, 1)).re := by
      set c : ℝ → ℝ × ℂ := fun x => (p.1, ⟨x, p.2.im⟩)
      have hcp : c p.2.re = p := Prod.ext rfl (Complex.ext rfl rfl)
      have hc : HasDerivAt c ((0 : ℝ), (1 : ℂ)) p.2.re := by
        refine (hasDerivAt_const _ p.1).prodMk ?_
        refine (((hasDerivAt_id' p.2.re).ofReal_comp).add_const
          ((p.2.im : ℂ) * Complex.I)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun x => ?_)
        exact Complex.ext (by simp) (by simp)
      have hg : HasDerivAt (fun x => x + Real.smoothTransition p.1 * (loopGraph x p.2.im - x))
          (D (0, 1)).re p.2.re :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2.re
          (hd.hasFDerivAt.comp_hasDerivAt_of_eq p.2.re hc hcp.symm)
      have hsub := hg.sub ((hasDerivAt_id' p.2.re).const_mul (1 / 100 : ℝ))
      have hm : MonotoneOn (fun x => x + Real.smoothTransition p.1 * (loopGraph x p.2.im - x) -
          1 / 100 * x) (Ioo (29 / 10 : ℝ) (18 / 5)) := fun a ha b hb hab => by
        linarith [hmono p.1 p.2.im a ha b hb hab]
      have h0 := hm.derivWithin_nonneg (x := p.2.re)
      rw [derivWithin_of_isOpen isOpen_Ioo hp.2, hsub.deriv (f := fun x =>
        x + Real.smoothTransition p.1 * (loopGraph x p.2.im - x) - 1 / 100 * x)] at h0
      linarith
    have hker : Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod D) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      obtain ⟨h1, h2⟩ : w.1 = 0 ∧ D w = 0 := by simpa using hw
      have h3 : w.2.im = 0 := by rw [← him w, h2]; rfl
      have h4 : w = w.2.re • ((0 : ℝ), (1 : ℂ)) :=
        Prod.ext (by simp [h1]) (Complex.ext (by simp) (by simp [h3]))
      rw [h4, map_smul] at h2
      have h5 := congrArg Complex.re h2
      simp only [Complex.smul_re, smul_eq_mul, Complex.zero_re, mul_eq_zero] at h5
      exact Prod.ext h1 (Complex.ext (h5.resolve_right (by linarith)) h3)
    exact ⟨hker, (LinearMap.injective_iff_surjective
      (f := ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod D).toLinearMap)).1 hker⟩
  set A : Set ℂ := Icc (3 : ℝ) (7 / 2) ×ℂ Icc (-(498 / 10000) : ℝ) (498 / 10000)
  have hAO : A ⊆ O := fun z hz => ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  set V : Set ℂ := {z : ℂ | 5 / 2 < z.re ∧ z.re < 26 / 5 ∧ |z.im| < 4999 / 100000} \ {4}
  have hV : IsOpen V :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const))).sdiff isClosed_singleton
  have hAV : ∀ v ∈ Icc (0 : ℝ) 1, ∀ z ∈ A, loopMotion v z ∈ V := by
    intro v _ z hz
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz
    have hX : z.re ∈ Icc (29 / 10 : ℝ) (18 / 5) := ⟨by linarith, by linarith⟩
    obtain ⟨i1, i2⟩ := loopInner_bounds hX z.im
    obtain ⟨o, o'⟩ := loopOpen_mem z.im
    have s := Real.smoothTransition.nonneg v
    have s' := Real.smoothTransition.le_one v
    have g1 : z.re ≤ loopGraph z.re z.im := by unfold loopGraph; nlinarith
    have g2 : loopGraph z.re z.im ≤ 223 / 50 := by unfold loopGraph; nlinarith
    refine ⟨⟨?_, ?_, abs_lt.2 ⟨?_, ?_⟩⟩, ?_⟩
    · show 5 / 2 < z.re + _
      nlinarith
    · show z.re + _ < 26 / 5
      nlinarith
    · show -(4999 / 100000) < z.im
      linarith
    · show z.im < 4999 / 100000
      linarith
    · intro he
      have h4 : z.im = 0 := congrArg Complex.im he
      have h5 : z.re + Real.smoothTransition v * (loopGraph z.re z.im - z.re) = 4 :=
        congrArg Complex.re he
      have hg : loopGraph z.re z.im = 4 - loopRadius z.re := by
        obtain ⟨r, -⟩ := loopRadius_bounds hX
        rw [loopGraph, loopInner, loopOpen, loopBlend, h4,
          step_of_le (by norm_num) (by norm_num), step_of_le (by norm_num) (by norm_num)]
        rw [show loopRadius z.re ^ 2 - (0 : ℝ) ^ 2 = loopRadius z.re ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
        ring
      rw [hg] at h5
      nlinarith [(loopRadius_bounds hX).1]
  have hA : IsCompact A := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨φ, hφV, -, hφfix, hφ⟩ := SupportedIsotopy.exists_carryOn (κ := loopMotion) hO hW
    subset_rfl hκ hinj hder zero_le_one hA (fun p hp => ⟨mem_univ _, hAO hp.2⟩)
    isClosed_empty hV (fun _ _ _ _ h => h.elim) hAV
  refine ⟨φ, hφV, fun X hX y => ?_⟩
  by_cases hy : |y| ≤ 498 / 10000
  · have h := hφ ⟨X, y⟩ ⟨hX, abs_le.1 hy⟩
    simpa [loopMotion, Real.smoothTransition.zero, Real.smoothTransition.one] using h
  · have hg : loopGraph X y = X := loopGraph_of_ge X (by linarith [not_le.1 hy])
    rw [hg]
    refine hφfix 1 _ fun v _ => ⟨⟨mem_univ _, show (X : ℝ) ∈ Ioo (29 / 10 : ℝ) (18 / 5) from
      ⟨by linarith [hX.1], by linarith [hX.2]⟩⟩, ?_⟩
    exact Complex.ext (by simp [loopMotion, hg]) rfl

/-- A point of the coordinates around the near core in the bridge, next to the far core, at the
angle zero. -/
theorem claspXi_loop {X y : ℝ} (hX : 5 / 2 ≤ X) (hX' : X < 26 / 5) (hy : |y| < 1 / 20) :
    ((0 : ℝ), (⟨X, y⟩ : ℂ)) ∈ claspDom ∧
      claspXi (0, ⟨X, y⟩) = stdFlip false (stdTube (Real.pi, (⟨(X - 4) / 5, y / 5⟩ : ℂ))) := by
  have hreg : (⟨X, y⟩ : ℂ) ∈ claspRegion :=
    Or.inr ⟨show -(19 / 20 : ℝ) < X by linarith, show X < 53 / 10 by linarith, hy⟩
  have hne : (⟨X, y⟩ : ℂ) ≠ 0 := fun h => by
    have h' : X = 0 := congrArg Complex.re h
    linarith
  have hn : 21 / 20 ≤ ‖(⟨X, y⟩ : ℂ)‖ :=
    le_trans (by linarith : (21 / 20 : ℝ) ≤ X) (Complex.re_le_norm ⟨X, y⟩)
  have hs := mem_claspSector_of_le_norm (p := ((0 : ℝ), (⟨X, y⟩ : ℂ))) hreg hn
  refine ⟨⟨hne, hreg⟩, ?_⟩
  rw [claspXi_eq_bridge hs, claspBridge_eq_flip hs hX, add_zero]
  congr 3
  exact Complex.ext (by simp) (by simp)

/-- The point of the line numbered `X` at the transverse coordinate `y`. -/
theorem claspXi_foot {X y : ℝ} (hX : X ∈ Icc (3 : ℝ) (7 / 2)) (hy : |y| < 1 / 20) :
    claspXi (0, ⟨X, y⟩) = (-(y / 100), loopFoot X) := by
  rw [(claspXi_loop (by linarith [hX.1]) (by linarith [hX.2]) hy).2, stdFlip_false_apply]
  obtain ⟨a, b, c⟩ := stdTube_coords Real.pi (⟨(X - 4) / 5, y / 5⟩ : ℂ)
  have h3 : Real.sin (3 * Real.pi) = 0 := by
    rw [show (3 : ℝ) * Real.pi = ((3 : ℕ) : ℝ) * Real.pi by norm_num, Real.sin_nat_mul_pi]
  refine prod_complex_ext ?_ ?_ ?_
  · rw [a, h3]
    ring
  · simp only [Complex.sub_re, b, Real.cos_pi, loopFoot, Complex.ofReal_re]
    norm_num
    ring
  · simp [c, Real.sin_pi, loopFoot]

/-- A point of the coordinates which lies on the line numbered `X` is a point of the rectangle at
the angle zero. -/
theorem eq_of_claspXi_foot {X h : ℝ} (hX : X ∈ Icc (3 : ℝ) (7 / 2)) {p : ℝ × ℂ}
    (hp : p ∈ claspDom) (he : claspXi p = (h, loopFoot X)) :
    p.2.re = X ∧ |p.2.im| < 1 / 20 ∧ h = -(p.2.im / 100) ∧
      ∃ n : ℤ, p.1 = n * (2 * Real.pi) := by
  have hfoot : (loopFoot X).re = 21 / 5 + 2 + (X - 4) / 100 := by simp [loopFoot]
  by_cases hn : ‖p.2‖ < 21 / 20
  · exfalso
    rw [claspXi_eq_polar hn] at he
    have hm := tubeRegion_bounds (stdTube_mem_tubeRegion (Complex.arg p.2)
      (w := (‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I)))
      (by rw [norm_claspPolar_arg]; exact hn.le))
    rw [show stdTube (Complex.arg p.2, (‖p.2‖ : ℂ) * Complex.exp (-((p.1 : ℂ) * Complex.I))) =
      (h, loopFoot X) from he] at hm
    have hre := (Complex.re_le_norm (loopFoot X - 1)).trans hm.2.2
    rw [Complex.sub_re, Complex.one_re, hfoot] at hre
    linarith [hX.1]
  have hs := mem_claspSector_of_le_norm hp.2 (not_lt.1 hn)
  rw [claspXi_eq_bridge hs] at he
  have h52 : 5 / 2 ≤ p.2.re := by
    by_contra hc
    have hd := claspEarly_mem_disc hs
    have e : (claspEarly p).2.im = 21 / 5 + 2 + (X - 4) / 100 := by
      rw [← hfoot, ← claspLate_snd_re]
      exact congrArg (fun q : ℝ × ℂ => q.2.re) he
    rw [e] at hd
    unfold claspLen at hd
    nlinarith [hX.1, hs.1, sq_nonneg ((claspEarly p).2.re + claspIndex p / 40)]
  have hrect : p.2.re < 53 / 10 ∧ |p.2.im| < 1 / 20 := by
    rcases hp.2 with h' | ⟨-, h2, h3⟩
    · exact absurd h' hn
    · exact ⟨h2, h3⟩
  obtain ⟨y1, y2⟩ := abs_lt.1 hrect.2
  rw [claspBridge_eq_flip hs h52] at he
  have h20 : |20 * h| ≤ 7 := by
    have e1 : (stdTube (Real.pi + p.1, (p.2 - 4) / 5)).1 = h := by
      have := congrArg Prod.fst he
      simpa [stdFlip_false_apply] using this
    obtain ⟨a, -, -⟩ := stdTube_coords (Real.pi + p.1) ((p.2 - 4) / 5)
    have him : ((p.2 - 4) / 5).im = p.2.im / 5 := by simp
    rw [a, him] at e1
    obtain ⟨s1, s2⟩ := abs_le.1 (Real.abs_sin_le_one (3 * (Real.pi + p.1)))
    rw [abs_le]
    constructor <;> linarith
  -- compare with the point at the angle `π`
  set w : ℂ := ⟨(X - 4) / 5, -20 * h⟩ with hw
  have hline : stdFlip false (stdTube (Real.pi, w)) = (h, loopFoot X) := by
    obtain ⟨a, b, c⟩ := stdTube_coords Real.pi w
    have h3 : Real.sin (3 * Real.pi) = 0 := by
      rw [show (3 : ℝ) * Real.pi = ((3 : ℕ) : ℝ) * Real.pi by norm_num, Real.sin_nat_mul_pi]
    rw [stdFlip_false_apply]
    refine prod_complex_ext ?_ ?_ ?_
    · rw [a, h3]
      simp [hw]
      ring
    · rw [Complex.sub_re, b, Real.cos_pi, hfoot]
      simp [hw]
      ring
    · simp [c, Real.sin_pi, loopFoot]
  have e := LeftInverse.injective stdFlip_false_involutive (he.trans hline.symm)
  have hwre : -40 < w.re := by simp [hw]; linarith [hX.1]
  have hre5 : -40 < ((p.2 - 4) / 5).re := by simp; linarith
  obtain ⟨e1, m, e2⟩ := exists_int_of_stdTube_eq hre5 hwre e
  have e3 := congrArg Complex.re e1
  have e4 := congrArg Complex.im e1
  simp [hw] at e3 e4
  refine ⟨by linarith, hrect.2, by linarith, -m, ?_⟩
  push_cast
  linarith

/-- **The bending of the lines.**  An isotopy supported in the tube of the far core, off both
cores, bends the lines numbered between `3` and `7/2` so that the surgery on the edge carries
their middle parts to the loops and leaves the rest in place. -/
theorem exists_loopIsotopy :
    ∃ P : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      P.support ⊆ stdFlip false '' tubeRegion ∧ Disjoint P.support claspCores ∧
      (∀ p ∈ P.support, claspSurgery p ∈ tubeRegion ∨ 2 < (claspSurgery p).2.re) ∧
      ∀ X ∈ Icc (3 : ℝ) (7 / 2), ∀ h : ℝ,
        (|h| < 1 / 2000 → claspSurgery (P.toFun 1 (h, loopFoot X)) =
          claspXi (0, loopPoint X (-(100 * h)))) ∧
        (1 / 2000 ≤ |h| → claspSurgery (P.toFun 1 (h, loopFoot X)) = (h, loopFoot X)) := by
  obtain ⟨φ, hφV, hφ⟩ := exists_planeBend
  -- spread over the angles next to zero
  set c : ℝ → ℝ := fun s => step (-1) (-(1 / 2)) s * (1 - step (1 / 2) 1 s) with hc
  set S : Set (ℝ × ℂ) := Icc (-1 : ℝ) 1 ×ˢ φ.support with hS
  have hcs : ContDiff ℝ ∞ c :=
    (contDiff_step _ _).mul (contDiff_const.sub (contDiff_step _ _))
  have hφs : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ.toFun p.1 p.2 := by
    have := φ.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact contMDiff_iff_contDiff.1 this
  have hφi : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ.invFun p.1 p.2 := by
    have := φ.contMDiff_invFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact contMDiff_iff_contDiff.1 this
  set κ : ℝ → ℝ × ℂ → ℝ × ℂ :=
    fun t p => (p.1, φ.toFun (Real.smoothTransition t * c p.1) p.2) with hκ
  have hκs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => κ q.1 q.2 :=
    contDiff_snd.fst.prodMk (hφs.comp (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hcs.comp contDiff_snd.fst)).prodMk contDiff_snd.snd))
  have hκi : ∀ t, ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      (p.1, φ.invFun (Real.smoothTransition t * c p.1) p.2) := fun t =>
    contDiff_fst.prodMk (hφi.comp ((contDiff_const.mul (hcs.comp contDiff_fst)).prodMk
      contDiff_snd))
  have hleft : ∀ t, LeftInverse
      (fun p : ℝ × ℂ => (p.1, φ.invFun (Real.smoothTransition t * c p.1) p.2)) (κ t) :=
    fun t p => Prod.ext rfl (φ.left_inv _ _)
  obtain ⟨Φ, hΦS, hΦ⟩ := SupportedIsotopy.exists_ofFamily hκs
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod φ.isCompact_support)
    (fun p => by simp [hκ, Real.smoothTransition.zero, φ.map_zero])
    (fun t p hp => by
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · rw [mem_Icc, not_and_or, not_le, not_le] at hp
        have : c p.1 = 0 := by
          rcases hp with hp | hp
          · simp only [hc]
            rw [step_of_le (show (-1 : ℝ) < -(1 / 2) by norm_num) hp.le, zero_mul]
          · simp only [hc]
            rw [step_of_ge (show (1 / 2 : ℝ) < 1 by norm_num) hp.le, sub_self, mul_zero]
        simp [hκ, this, φ.map_zero]
      · simp [hκ, φ.fixed _ _ hp])
    (fun t => (hleft t).injective) fun t => injective_fderiv_of_leftInverse
      ((hκs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      ((hκi t).differentiable (by simp)) (hleft t)
  -- read in space
  set O : Set (ℝ × ℂ) := Ioo (-2 : ℝ) 2 ×ˢ
    {z : ℂ | 5 / 2 < z.re ∧ z.re < 26 / 5 ∧ |z.im| < 1 / 20} with hO
  have hOd : O ⊆ claspDom := fun p hp => by
    have h := (claspXi_loop (X := p.2.re) (y := p.2.im) hp.2.1.le hp.2.2.1 hp.2.2.2).1
    exact ⟨h.1, h.2⟩
  have hOopen : IsOpen O := isOpen_Ioo.prod
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const)))
  have hSO : Φ.support ⊆ O := by
    rw [hΦS]
    rintro p ⟨h1, h2⟩
    obtain ⟨⟨v1, v2, v3⟩, -⟩ := hφV h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, v1, v2, v3.trans (by norm_num)⟩
  have hinj : InjOn claspXi O := by
    intro p hp q hq he
    obtain ⟨e, n, hn⟩ := claspXi_inj (hOd hp) (hOd hq) he
    refine Prod.ext ?_ e
    have hπ := Real.pi_gt_three
    obtain ⟨⟨a1, a2⟩, -⟩ := hp
    obtain ⟨⟨b1, b2⟩, -⟩ := hq
    have hn0 : n = 0 := by
      by_contra hn0
      rcases lt_or_gt_of_ne hn0 with h | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        nlinarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    simp [hn0] at hn
    exact hn.symm
  obtain ⟨P, hPs, hP, -⟩ := Φ.exists_push (I := 𝓘(ℝ, ℝ × ℂ)) (j := claspXi) hOopen
    (fun p _ => BoundarylessManifold.isInteriorPoint)
    (fun p hp => ((smoothPosAt_claspXi (hOd hp)).1.contDiffWithinAt).contMDiffWithinAt) hinj
    (fun p hp => by
      rw [mfderiv_eq_fderiv]
      set L := fderiv ℝ claspXi p with hL
      have hdet : L.toLinearMap.det ≠ 0 := (smoothPosAt_claspXi (hOd hp)).2.ne'
      exact ((L.toLinearMap.equivOfDetNeZero hdet)).bijective)
    hSO
  have htube : P.support ⊆ stdFlip false '' tubeRegion := by
    rw [hPs]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, v1, v2, v3⟩ := hSO hp
    have hn : 21 / 20 ≤ ‖p.2‖ := le_trans (by linarith) (Complex.re_le_norm p.2)
    rw [claspXi_eq_bridge (mem_claspSector_of_le_norm (hOd (hSO hp)).2 hn),
      claspBridge_eq_flip (mem_claspSector_of_le_norm (hOd (hSO hp)).2 hn) v1.le]
    refine mem_image_of_mem _ (stdTube_mem_tubeRegion _ ?_)
    obtain ⟨v4, v5⟩ := abs_lt.1 v3
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 : |((p.2 - 4) / 5).re| ≤ 1 / 2 := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    have e2 : |((p.2 - 4) / 5).im| ≤ 1 / 2 := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    linarith
  refine ⟨P, htube, ?_, ?_, fun X hX h => ⟨fun hh => ?_, fun hh => ?_⟩⟩
  · rw [hPs, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    rw [hΦS] at hp
    exact claspXi_not_mem_cores (hOd (hSO (hΦS ▸ hp))) (hφV hp.2).2
  · rw [hPs]
    rintro _ ⟨p, hp, rfl⟩
    rw [hΦS] at hp
    have hd : claspSlide p ∈ claspDom :=
      claspSlide_mem_claspDom (hOd (hSO (hΦS ▸ hp))).2 (hφV hp.2).2
    rw [claspSurgery_claspXi (hOd (hSO (hΦS ▸ hp)))]
    by_cases hn : ‖(claspSlide p).2‖ < 21 / 20
    · rw [claspXi_eq_polar hn]
      exact Or.inl (stdTube_mem_tubeRegion _ (by rw [norm_claspPolar_arg]; exact hn.le))
    · have hs := mem_claspSector_of_le_norm hd.2 (not_lt.1 hn)
      rw [claspXi_eq_bridge hs]
      exact Or.inr (two_lt_claspBridge_snd_re hs)
  · have hy : |(-(100 * h))| < 1 / 20 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      linarith
    have hd := (claspXi_loop (X := X) (by linarith [hX.1]) (by linarith [hX.2]) hy).1
    have hpt : (h, loopFoot X) = claspXi (0, ⟨X, -(100 * h)⟩) := by
      rw [claspXi_foot hX hy]
      exact Prod.ext (by ring) rfl
    have hmem : ((0 : ℝ), (⟨X, -(100 * h)⟩ : ℂ)) ∈ O :=
      ⟨by norm_num, show 5 / 2 < X by linarith [hX.1], show X < 26 / 5 by linarith [hX.2], hy⟩
    have e : Φ.toFun 1 (0, ⟨X, -(100 * h)⟩) = (0, ⟨loopGraph X (-(100 * h)), -(100 * h)⟩) := by
      rw [hΦ]
      simp only [hκ, hc]
      rw [step_of_ge (show (-1 : ℝ) < -(1 / 2) by norm_num) (by norm_num : (-(1 / 2) : ℝ) ≤ 0),
        step_of_le (show (1 / 2 : ℝ) < 1 by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.smoothTransition.one, sub_zero, mul_one, mul_one, hφ X hX]
    have hX' : X ∈ Icc (29 / 10 : ℝ) (18 / 5) := ⟨by linarith [hX.1], by linarith [hX.2]⟩
    obtain ⟨i1, i2⟩ := loopInner_bounds hX' (-(100 * h))
    obtain ⟨o, o'⟩ := loopOpen_mem (-(100 * h))
    have hd' : ((0 : ℝ), (⟨loopGraph X (-(100 * h)), -(100 * h)⟩ : ℂ)) ∈ claspDom :=
      (claspXi_loop (by unfold loopGraph; nlinarith [hX.1, hX.2])
        (by unfold loopGraph; nlinarith [hX.1, hX.2]) hy).1
    rw [hpt, hP 1 _ hmem, e, claspSurgery_claspXi hd']
    exact congrArg claspXi (prod_complex_ext rfl (by simp [claspSlide_snd_re, loopPoint])
      (by simp [loopPoint]))
  · have hout : ¬ ∃ p ∈ claspDom, claspXi p = (h, loopFoot X) := by
      rintro ⟨p, hp, he⟩
      obtain ⟨-, h2, h3, -⟩ := eq_of_claspXi_foot hX hp he
      rw [h3, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)] at hh
      linarith
    have hfix : P.toFun 1 (h, loopFoot X) = (h, loopFoot X) := by
      refine P.fixed 1 _ fun hm => hout ?_
      rw [hPs] at hm
      obtain ⟨p, hp, he⟩ := hm
      exact ⟨p, hOd (hSO hp), he⟩
    rw [hfix, claspSurgery_of_not_mem hout]

end Clasper.RootedSlab
