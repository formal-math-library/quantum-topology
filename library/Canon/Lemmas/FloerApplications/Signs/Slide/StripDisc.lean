/-
The strip between two small graphs in straightened round coordinates as a disc of the plane.
-/
import Canon.Lemmas.FloerAnalysis.HS.RoundBand
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea
import Canon.Lemmas.Manifold.SmoothRoot

/-!
# The strip between two graphs

In round coordinates `(θ, y)` the straightened coordinates `(s, v)` have `θ = σ (s, v)` and
`y = η₀ v`.  Between two small graphs, one above the other, every `s` and every `t` determine the
point at which `y` is the mixture of the two heights with weights `1 - t` and `t`.  With `x = -s`
these points make a disc on which the graphs are the horizontals at `0` and `1` and the
straightened radii the verticals.

## Main results

* `FarFloer.Signs.exists_stripDisc`: the disc.
-/

open Set Function Filter Topology Complex FloerAnalysis FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

variable {k R δ η₀ β τ M : ℝ} {σ : ℝ × ℝ → ℝ} {f₀ f₁ : ℝ → ℝ}

/-- The radius increases regularly with the height. -/
theorem deriv_roundRadius_pos (hR : 0 < R) (hδ : 0 < δ) (y : ℝ) :
    0 < deriv (roundRadius R δ) y := by
  refine lt_of_le_of_ne ((strictMono_roundRadius hR hδ).monotone.deriv_nonneg) fun h0 => ?_
  have hρ : DifferentiableAt ℝ (roundRadius R δ) y := by
    refine (differentiableAt_id.const_mul δ).add (DifferentiableAt.sqrt ?_ (by positivity))
    fun_prop
  have h1 : HasDerivAt (fun u : ℝ => roundPoint (0 : ℝ) R δ (0, u)) 0 y := by
    have := ((hρ.hasDerivAt.congr_deriv h0.symm).ofReal_comp.mul_const
      (Complex.exp ((0 : ℝ) * I))).const_add ((0 : ℝ) : ℂ)
    simpa [roundPoint] using this
  have h2 : HasDerivAt (fun u : ℝ => roundPoint (0 : ℝ) R δ (0, u))
      (fderiv ℝ (roundPoint (0 : ℝ) R δ) (0, y) (0, 1)) y :=
    ((contDiff_roundPoint hR).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y))
  exact absurd ((bijective_fderiv_roundPoint hR hδ (0, y)).1
    ((h2.unique h1).trans (map_zero _).symm)) (by simp)

/-- The derivative of the round coordinates. -/
theorem fderiv_roundPoint_apply (hR : 0 < R) (p v : ℝ × ℝ) :
    fderiv ℝ (roundPoint k R δ) p v = Complex.exp (p.1 * I) *
      (((deriv (roundRadius R δ) p.2 * v.2 : ℝ) : ℂ) +
        ((roundRadius R δ p.2 * v.1 : ℝ) : ℂ) * I) := by
  have hρ : DifferentiableAt ℝ (roundRadius R δ) p.2 := by
    refine (differentiableAt_id.const_mul δ).add (DifferentiableAt.sqrt ?_ (by positivity))
    fun_prop
  have h1 : HasDerivAt (fun u : ℝ => p.1 + u * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have h2 : HasDerivAt (fun u : ℝ => p.2 + u * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
  have hd : HasDerivAt (fun u : ℝ => roundPoint k R δ (p.1 + u * v.1, p.2 + u * v.2))
      (fderiv ℝ (roundPoint k R δ) p v) 0 :=
    (((contDiff_roundPoint hR).differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt_of_eq
      0 (h1.prodMk h2) (by simp)
  have hρ' : HasDerivAt (fun u : ℝ => roundRadius R δ (p.2 + u * v.2))
      (deriv (roundRadius R δ) p.2 * v.2) 0 :=
    hρ.hasDerivAt.comp_of_eq 0 h2 (by simp)
  have hE : HasDerivAt (fun u : ℝ => Complex.exp ((p.1 + u * v.1 : ℝ) * I))
      (Complex.exp (p.1 * I) * (v.1 * I)) 0 := by
    simpa using (h1.ofReal_comp.mul_const I).cexp
  refine hd.unique ((((hρ'.ofReal_comp).mul hE).const_add (k : ℂ)).congr_deriv ?_)
  push_cast
  simp only [zero_mul, add_zero]
  ring

/-- A mixture of two small numbers is small. -/
theorem abs_mix_lt {a b t : ℝ} (ha : |a| < τ) (hb : |b| < τ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
    |(1 - t) * a + t * b| < 4 * τ := by
  have h1 : |1 - t| ≤ 2 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 : |t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg t, abs_nonneg (1 - t)]

/-- **The strip between two graphs is a disc.**  Its point at `x + t * I` is the one of the
straightened coordinates `(-x, v)` at which the height is the mixture at `t`, which determines
it. -/
theorem exists_stripDisc (hR : 0 < R) (hδ : 0 < δ) (hη : 0 < η₀) (hσ : ContDiff ℝ ∞ σ)
    (hσs : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < fderiv ℝ σ p (1, 0))
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    (hf₀ : ∀ θ, |f₀ θ| < τ ∧ |deriv f₀ θ| < τ) (hf₁ : ∀ θ, |f₁ θ| < τ ∧ |deriv f₁ θ| < τ)
    (hlt : ∀ θ, f₀ θ < f₁ θ)
    (hM : ∀ s ∈ Ioo (-β) β, ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), |fderiv ℝ σ (s, v) (0, 1)| ≤ M)
    (hτ : 16 * τ * (M + 1) ≤ η₀)
    (hπ : ∀ s ∈ Ioo (-β) β, ∀ v : ℝ, |η₀ * v| < 4 * τ → |σ (s, v)| < π) :
    ∃ Q : ℂ → ℂ, BP.IsDisc Q (Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2) ∧
      ∀ z ∈ Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2,
        (∃ v : ℝ, |η₀ * v| < 4 * τ ∧ |v| < 1 / 2 ∧
          η₀ * v = (1 - z.im) * f₀ (σ (-z.re, v)) + z.im * f₁ (σ (-z.re, v)) ∧
          Q z = roundPoint k R δ (σ (-z.re, v), η₀ * v)) ∧
        ∀ v : ℝ, |v| < 1 / 2 →
          η₀ * v = (1 - z.im) * f₀ (σ (-z.re, v)) + z.im * f₁ (σ (-z.re, v)) →
          Q z = roundPoint k R δ (σ (-z.re, v), η₀ * v) := by
  have hτ0 : 0 < τ := (abs_nonneg _).trans_lt (hf₀ 0).1
  set W : Set (ℝ × ℝ) := Ioo (-β) β ×ˢ Ioo (-1 : ℝ) 2 with hW
  have hWo : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  set mix : ℝ → ℝ → ℝ := fun t θ => (1 - t) * f₀ θ + t * f₁ θ
  set F : ℝ → ℝ × ℝ → ℝ := fun v x => η₀ * v - mix x.2 (σ (x.1, v)) with hF
  set D : ℝ × ℝ → ℝ → ℝ := fun x v =>
    η₀ - ((1 - x.2) * deriv f₀ (σ (x.1, v)) + x.2 * deriv f₁ (σ (x.1, v))) *
      fderiv ℝ σ (x.1, v) (0, 1) with hDdef
  have hder : ∀ x v, HasDerivAt (fun u => F u x) (D x v) v := fun x v => by
    have hs : HasDerivAt (fun u => σ (x.1, u)) (fderiv ℝ σ (x.1, v) (0, 1)) v :=
      (hσ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_const v x.1).prodMk (hasDerivAt_id v))
    have e0 := ((h₀.differentiable (by simp) (σ (x.1, v))).hasDerivAt.comp v hs).const_mul
      (1 - x.2)
    have e1 := ((h₁.differentiable (by simp) (σ (x.1, v))).hasDerivAt.comp v hs).const_mul x.2
    exact (((hasDerivAt_id v).const_mul η₀).sub (e0.add e1)).congr_deriv (by
      simp only [hDdef]; ring)
  have hDpos : ∀ x ∈ W, ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), 0 < D x v := fun x hx v hv => by
    have h1 := abs_mix_lt (hf₀ (σ (x.1, v))).2 (hf₁ (σ (x.1, v))).2 hx.2
    have h2 := hM x.1 hx.1 v hv
    set b := (1 - x.2) * deriv f₀ (σ (x.1, v)) + x.2 * deriv f₁ (σ (x.1, v))
    set c := fderiv ℝ σ (x.1, v) (0, 1)
    have hb : b * c ≤ 4 * τ * M := (le_abs_self _).trans
      ((abs_mul b c).trans_le (mul_le_mul h1.le h2 (abs_nonneg _) (by linarith)))
    have hM0 : 0 ≤ M := (abs_nonneg c).trans h2
    show 0 < η₀ - b * c
    nlinarith [mul_pos hτ0 (show 0 < 1 + M by linarith)]
  have hmono : ∀ x ∈ W, StrictMonoOn (fun u => F u x) (Icc (-1 / 2 : ℝ) (1 / 2)) := fun x hx =>
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun v _ => (hder x v).continuousAt.continuousWithinAt)
      (fun v _ => (hder x v).hasDerivWithinAt)
      fun v hv => hDpos x hx v (interior_subset hv)
  have hM1 : ∀ x ∈ W, τ * 16 ≤ η₀ := fun x hx => by
    have := (abs_nonneg _).trans (hM x.1 hx.1 0 ⟨by norm_num, by norm_num⟩)
    nlinarith
  have hroot : ∀ x ∈ W, ∃ v ∈ Ioo (-1 / 2 : ℝ) (1 / 2), F v x = 0 := fun x hx => by
    have := hM1 x hx
    have b0 := abs_lt.1 (abs_mix_lt (hf₀ (σ (x.1, -1 / 2))).1 (hf₁ (σ (x.1, -1 / 2))).1 hx.2)
    have b1 := abs_lt.1 (abs_mix_lt (hf₀ (σ (x.1, 1 / 2))).1 (hf₁ (σ (x.1, 1 / 2))).1 hx.2)
    exact intermediate_value_Ioo (by norm_num)
      (fun v _ => (hder x v).continuousAt.continuousWithinAt)
      (show (0 : ℝ) ∈ Ioo (F (-1 / 2) x) (F (1 / 2) x) by
        constructor <;> simp only [hF, mix] <;> linarith)
  choose! root hrootI hroot0 using hroot
  have huniq : ∀ x ∈ W, ∀ v : ℝ, |v| < 1 / 2 → F v x = 0 → v = root x := fun x hx v hv h =>
    (hmono x hx).injOn ⟨by linarith [(abs_lt.1 hv).1], by linarith [(abs_lt.1 hv).2]⟩
      (Ioo_subset_Icc_self (hrootI x hx)) (h.trans (hroot0 x hx).symm)
  have hsmall : ∀ x ∈ W, |η₀ * root x| < 4 * τ := fun x hx => by
    rw [show η₀ * root x = mix x.2 (σ (x.1, root x)) from sub_eq_zero.1 (hroot0 x hx)]
    exact abs_mix_lt (hf₀ _).1 (hf₁ _).1 hx.2
  have hFs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2 := by
    simp only [hF, mix]
    exact (contDiff_const.mul contDiff_fst).sub
      (((contDiff_const.sub contDiff_snd.snd).mul
        (h₀.comp (hσ.comp (contDiff_snd.fst.prodMk contDiff_fst)))).add
      (contDiff_snd.snd.mul (h₁.comp (hσ.comp (contDiff_snd.fst.prodMk contDiff_fst)))))
  -- the root is continuous, so smooth
  have hcont : ∀ x ∈ W, ContinuousAt root x := fun x hx => by
    refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    set e := min ε (min (root x - -1 / 2) (1 / 2 - root x)) / 2
    have hI := hrootI x hx
    have he : 0 < e := by
      have := sub_pos.2 hI.1
      have := sub_pos.2 hI.2
      positivity
    have e1 : e ≤ (root x - -1 / 2) / 2 ∧ e ≤ (1 / 2 - root x) / 2 ∧ e < ε := by
      simp only [e]
      refine ⟨?_, ?_, ?_⟩
      · linarith [min_le_right ε (min (root x - -1 / 2) (1 / 2 - root x)),
          min_le_left (root x - -1 / 2) (1 / 2 - root x)]
      · linarith [min_le_right ε (min (root x - -1 / 2) (1 / 2 - root x)),
          min_le_right (root x - -1 / 2) (1 / 2 - root x)]
      · linarith [min_le_left ε (min (root x - -1 / 2) (1 / 2 - root x))]
    have hmem := Ioo_subset_Icc_self hI
    have hlo : root x - e ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hI.2]⟩
    have hhi : root x + e ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hI.1], by linarith⟩
    have hn : F (root x - e) x < 0 := (hmono x hx hlo hmem (by linarith)).trans_eq (hroot0 x hx)
    have hp : 0 < F (root x + e) x :=
      (hroot0 x hx).symm.trans_lt (hmono x hx hmem hhi (by linarith))
    have hF' : ∀ u, Continuous (F u) := fun u =>
      hFs.continuous.comp (continuous_const.prodMk continuous_id)
    filter_upwards [hWo.mem_nhds hx, (hF' _).continuousAt.eventually_lt continuousAt_const hn,
      continuousAt_const.eventually_lt (hF' _).continuousAt hp] with y hy h1 h2
    rw [← hroot0 y hy] at h1 h2
    have hy' := Ioo_subset_Icc_self (hrootI y hy)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [((hmono y hy).lt_iff_lt hlo hy').1 h1,
      ((hmono y hy).lt_iff_lt hy' hhi).1 h2, e1.2.2]
  have hrs : ∀ x ∈ W, ContDiffAt ℝ ∞ root x := fun x hx => by
    rw [← contMDiffAt_iff_contDiffAt]
    refine Manifold.contMDiffAt_root (F := F) (d := D x (root x)) ?_ (hder x _)
      (hDpos x hx _ (Ioo_subset_Icc_self (hrootI x hx))).ne' (hcont x hx)
      ((hWo.eventually_mem hx).mono fun y hy => hroot0 y hy)
    exact hFs.contDiffAt.contMDiffAt.comp _ (contMDiffAt_fst.prodMk_space contMDiffAt_snd)
  -- the map
  set A : ℂ → ℝ × ℝ := fun z => (σ (-z.re, root (-z.re, z.im)), η₀ * root (-z.re, z.im))
  set U : Set ℂ := Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2
  have hUW : ∀ z ∈ U, (-z.re, z.im) ∈ W := fun z hz =>
    ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
  have hlin : ContDiff ℝ ∞ fun z : ℂ => (-z.re, z.im) :=
    (Complex.reCLM.contDiff.neg).prodMk Complex.imCLM.contDiff
  have hrz : ∀ z ∈ U, ContDiffAt ℝ ∞ (fun z : ℂ => root (-z.re, z.im)) z := fun z hz =>
    ContDiffAt.comp z (hrs _ (hUW z hz)) hlin.contDiffAt
  have hA : ∀ z ∈ U, ContDiffAt ℝ ∞ A z := fun z hz =>
    (hσ.contDiffAt.comp z ((Complex.reCLM.contDiff.neg.contDiffAt).prodMk (hrz z hz))).prodMk
      (contDiffAt_const.mul (hrz z hz))
  have hQ : ∀ z ∈ U, ContDiffAt ℝ ∞ (roundPoint k R δ ∘ A) z := fun z hz =>
    (contDiff_roundPoint hR).contDiffAt.comp z (hA z hz)
  refine ⟨roundPoint k R δ ∘ A, ⟨isOpen_Ioo.reProdIm isOpen_Ioo, ?_, fun z hz z' hz' e => ?_,
    fun z hz => ?_⟩, fun z hz => ⟨⟨_, hsmall _ (hUW z hz), abs_lt.2 ⟨?_, (hrootI _ (hUW z hz)).2⟩,
      sub_eq_zero.1 (hroot0 _ (hUW z hz)), rfl⟩, fun v hv e => ?_⟩⟩
  · exact fun z hz => (hQ z hz).contMDiffAt.contMDiffWithinAt
  · obtain ⟨hy, m, hm⟩ := roundPoint_inj hR hδ e
    set x := ((-z.re, z.im) : ℝ × ℝ)
    set x' := ((-z'.re, z'.im) : ℝ × ℝ)
    have hx : x ∈ W := hUW z hz
    have hx' : x' ∈ W := hUW z' hz'
    have hv : root x = root x' := mul_left_cancel₀ hη.ne' hy
    have hθ : σ (x.1, root x) = σ (x'.1, root x') := by
      have b := abs_lt.1 (hπ _ hx.1 _ (hsmall x hx))
      have b' := abs_lt.1 (hπ _ hx'.1 _ (hsmall x' hx'))
      have hm' : σ (x.1, root x) - σ (x'.1, root x') = m * (2 * π) := hm
      have h1 : |(m : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [Real.pi_pos]
      have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      rw [this, Int.cast_zero, zero_mul] at hm'
      linarith
    have hs : x.1 = x'.1 := by
      have hv1 : |root x'| < 1 := by
        rw [abs_lt]; constructor <;> linarith [(hrootI x' hx').1, (hrootI x' hx').2]
      refine (strictMono_of_hasDerivAt_pos (f := fun s => σ (s, root x'))
        (f' := fun s => fderiv ℝ σ (s, root x') (1, 0)) (fun s => ?_)
        fun s => hσs _ hv1).injective ?_
      · exact (hσ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s (root x')))
      · show σ (x.1, root x') = σ (x'.1, root x')
        rw [← hv]; exact hθ.trans (by rw [hv])
    have ht : x.2 = x'.2 := by
      have a := hroot0 x hx
      have a' := hroot0 x' hx'
      simp only [hF, mix] at a a'
      rw [hθ, hv] at a
      nlinarith [hlt (σ (x'.1, root x'))]
    exact Complex.ext (neg_injective hs) ht
  · set x : ℝ × ℝ := (-z.re, z.im)
    have hx : x ∈ W := hUW z hz
    set v := root x
    have hR' : DifferentiableAt ℝ root x := (hrs x hx).differentiableAt (by simp)
    set L := fderiv ℝ root x
    have hv0 : HasDerivAt (fun u : ℝ => root (x.1, u)) (L (0, 1)) x.2 :=
      hR'.hasFDerivAt.comp_hasDerivAt x.2
        ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
    -- the equation differentiated in the height
    have heq : η₀ * L (0, 1) = (f₁ (σ (x.1, v)) - f₀ (σ (x.1, v))) +
        ((1 - x.2) * deriv f₀ (σ (x.1, v)) + x.2 * deriv f₁ (σ (x.1, v))) *
          (fderiv ℝ σ (x.1, v) (0, 1) * L (0, 1)) := by
      have hs : HasDerivAt (fun u => σ (x.1, root (x.1, u)))
          (fderiv ℝ σ (x.1, v) (0, L (0, 1))) x.2 :=
        (hσ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x.2
          ((hasDerivAt_const x.2 x.1).prodMk hv0)
      have e0 := ((hasDerivAt_id x.2).const_sub 1).mul
        ((h₀.differentiable (by simp) (σ (x.1, v))).hasDerivAt.comp x.2 hs)
      have e1 := (hasDerivAt_id x.2).mul
        ((h₁.differentiable (by simp) (σ (x.1, v))).hasDerivAt.comp x.2 hs)
      have hzero : HasDerivAt (fun u => F (root (x.1, u)) (x.1, u)) 0 x.2 := by
        refine (hasDerivAt_const x.2 (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hx.2] with u hu using hroot0 _ ⟨hx.1, hu⟩
      have := ((hv0.const_mul η₀).sub (e0.add e1)).unique hzero
      have hl : fderiv ℝ σ (x.1, v) (0, L (0, 1)) = fderiv ℝ σ (x.1, v) (0, 1) * L (0, 1) := by
        rw [show ((0 : ℝ), L (0, 1)) = L (0, 1) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul,
          smul_eq_mul, mul_comm]
      simp only [id_eq, comp_apply] at this
      rw [hl] at this
      linarith
    have hvI : v ∈ Icc (-1 / 2 : ℝ) (1 / 2) := Ioo_subset_Icc_self (hrootI x hx)
    have hD := hDpos x hx v hvI
    simp only [hDdef] at hD
    have hvt : 0 < L (0, 1) := by
      by_contra h
      nlinarith [hlt (σ (x.1, v)), not_lt.1 h]
    have hσs' : 0 < fderiv ℝ σ (x.1, v) (1, 0) :=
      hσs _ (abs_lt.2 ⟨by linarith [hvI.1], by linarith [hvI.2]⟩)
    -- the determinant
    set S := fderiv ℝ σ (x.1, v)
    have hlin' : HasFDerivAt (fun z : ℂ => (-z.re, z.im))
        ((-Complex.reCLM).prod Complex.imCLM) z :=
      Complex.reCLM.hasFDerivAt.neg.prodMk Complex.imCLM.hasFDerivAt
    set P : ℂ →L[ℝ] ℝ := L.comp ((-Complex.reCLM).prod Complex.imCLM)
    have hrz' : HasFDerivAt (fun z : ℂ => root (-z.re, z.im)) P z :=
      HasFDerivAt.comp (f := fun z : ℂ => (-z.re, z.im)) z hR'.hasFDerivAt hlin'
    have hA' : HasFDerivAt A ((S.comp ((-Complex.reCLM).prod P)).prod (η₀ • P)) z :=
      ((hσ.differentiable (by simp) (x.1, v)).hasFDerivAt.comp z
        (Complex.reCLM.hasFDerivAt.neg.prodMk hrz')).prodMk (hrz'.const_mul η₀)
    have hd : HasFDerivAt (roundPoint k R δ ∘ A)
        ((fderiv ℝ (roundPoint k R δ) (A z)).comp
          ((S.comp ((-Complex.reCLM).prod P)).prod (η₀ • P))) z :=
      ((contDiff_roundPoint hR).differentiable (by simp) _).hasFDerivAt.comp z hA'
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det (mfderiv_eq_fderiv.trans hd.fderiv :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (roundPoint k R δ ∘ A) z = _)).symm
    set Φ : ℂ →L[ℝ] ℂ := (fderiv ℝ (roundPoint k R δ) (A z)).comp
      ((S.comp ((-Complex.reCLM).prod P)).prod (η₀ • P)) with hΦ
    show 0 < Φ.det
    have hsplit : ∀ a b : ℝ, S (a, b) = a * S (1, 0) + b * S (0, 1) := fun a b => by
      rw [← smul_eq_mul, ← map_smul, ← smul_eq_mul b, ← map_smul, ← map_add]
      simp
    have e1 : ((S.comp ((-Complex.reCLM).prod P)).prod (η₀ • P)) 1 =
        (-S (1, 0) - L (1, 0) * S (0, 1), -(η₀ * L (1, 0))) := by
      have hP : P 1 = -L (1, 0) := by
        rw [← map_neg]
        simp [P]
      refine Prod.ext ?_ ?_
      · show S (-(1 : ℂ).re, P 1) = _
        rw [hsplit, hP, one_re]; ring
      · show η₀ * P 1 = _
        rw [hP]; ring
    have e2 : ((S.comp ((-Complex.reCLM).prod P)).prod (η₀ • P)) I =
        (L (0, 1) * S (0, 1), η₀ * L (0, 1)) := by
      have hP : P I = L (0, 1) := by simp [P]
      refine Prod.ext ?_ ?_
      · show S (-(I : ℂ).re, P I) = _
        rw [hsplit, hP, I_re]; ring
      · show η₀ * P I = _
        rw [hP]
    rw [det_eq_im_conj_mul, hΦ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      e1, e2, fderiv_roundPoint_apply hR, fderiv_roundPoint_apply hR]
    set E := Complex.exp ((A z).1 * I) with hE
    set ρ := roundRadius R δ (A z).2
    set d := deriv (roundRadius R δ) (A z).2
    have hnE : E.re * E.re + E.im * E.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hE, norm_exp_ofReal_mul_I, one_pow]
    have hpos : 0 < d * ρ * (η₀ * L (0, 1)) * S (1, 0) :=
      mul_pos (mul_pos (mul_pos (deriv_roundRadius_pos hR hδ _) (roundRadius_pos hR _))
        (mul_pos hη hvt)) hσs'
    refine lt_of_lt_of_eq hpos ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination -(d * ρ * (η₀ * L (0, 1)) * S (1, 0)) * hnE
  · linarith [(hrootI _ (hUW z hz)).1]
  · show roundPoint k R δ (σ (-z.re, root (-z.re, z.im)), η₀ * root (-z.re, z.im)) = _
    rw [← huniq _ (hUW z hz) v hv (sub_eq_zero.2 e)]

end FarFloer.Signs

end
