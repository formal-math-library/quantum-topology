/-
Stretching the horizontal diameter of the unit disc.
-/
import Canon.Lemmas.Clasper.RootedSlab.FamilyIsotopy
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SlabLift
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LineMap

/-!
# Stretching a diameter

An isotopy of the plane supported in the unit disc moves the horizontal diameter along itself,
changing the half length of a segment about the centre to a prescribed one, and fixes the centre
with the vertical direction there.

## Main results

* `DefectTQFT.FRS.exists_meridianStretch`: the isotopy.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- An odd displacement of the line inside `(-3/4, 3/4)` moving `a` to `b`. -/
theorem exists_oddDisplacement {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) (3 / 4))
    (hb : b ∈ Ioo (0 : ℝ) (3 / 4)) :
    ∃ d : ℝ → ℝ, ContDiff ℝ ∞ d ∧ (∀ x, -1 < deriv d x) ∧ (∀ x, d (-x) = -d x) ∧
      (∀ x, 3 / 4 ≤ |x| → d x = 0) ∧ a + d a = b := by
  obtain ⟨g, hg, hgd, -, ⟨S, hS, hSI, hgS⟩, hgab⟩ := exists_movePointLine ha hb
  have h0 : ∀ x, x ≤ 0 ∨ 3 / 4 ≤ x → g x = 0 ∧ deriv g x = 0 := fun x hx => by
    have hxS : x ∉ S := fun h => by rcases hx with h' | h' <;> linarith [(hSI h).1, (hSI h).2]
    refine ⟨hgS x hxS, ?_⟩
    have e : g =ᶠ[𝓝 x] fun _ => 0 :=
      eventually_of_mem (hS.isClosed.isOpen_compl.mem_nhds hxS) fun y hy => hgS y hy
    rw [e.deriv_eq, deriv_const]
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  refine ⟨fun x => g x - g (-x), hg.sub (hg.comp contDiff_neg), fun x => ?_, fun x => ?_,
    fun x hx => ?_, ?_⟩
  · have e : deriv (fun x => g x - g (-x)) x = deriv g x + deriv g (-x) := by
      have h := (hdiff x).hasDerivAt.sub ((hdiff (-x)).hasDerivAt.comp x (hasDerivAt_neg x))
      rw [show deriv (fun x => g x - g (-x)) x = _ from h.deriv]
      ring
    rw [e]
    rcases le_total x 0 with h | h
    · rw [(h0 x (Or.inl h)).2, zero_add]; exact hgd _
    · rw [(h0 (-x) (Or.inl (by linarith))).2, add_zero]; exact hgd _
  · simp only [neg_neg]
    ring
  · dsimp only
    rcases le_abs'.1 hx with h | h
    · rw [(h0 x (Or.inl (by linarith))).1, (h0 (-x) (Or.inr (by linarith))).1, sub_self]
    · rw [(h0 x (Or.inr h)).1, (h0 (-x) (Or.inl (by linarith))).1, sub_self]
  · dsimp only
    rw [(h0 (-a) (Or.inl (by linarith [ha.1]))).1, sub_zero]
    exact hgab

/-- **Stretching a diameter.**  An isotopy supported in the unit disc carries the segment of half
length `a` of the horizontal diameter onto that of half length `b`, increasingly, fixing the centre
and the vertical direction at it. -/
theorem exists_meridianStretch {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) (3 / 4))
    (hb : b ∈ Ioo (0 : ℝ) (3 / 4)) :
    ∃ (κ : Clasper.SupportedIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (φ : ℝ → ℝ),
      κ.support ⊆ Metric.ball 0 1 ∧ (∀ s, κ.toFun s 0 = 0) ∧
      (∀ s, fderiv ℝ (κ.toFun s) 0 (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1) ∧
      StrictMono φ ∧ Continuous φ ∧ φ a = b ∧ φ (-a) = -b ∧
      ∀ x, κ.toFun 1 !₂[x, 0] = !₂[φ x, 0] := by
  obtain ⟨d, hd, hd', hodd, hout, hdab⟩ := exists_oddDisplacement ha hb
  have hd0 : d 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith
  have hφm : StrictMono fun x => x + d x := by
    refine strictMono_of_deriv_pos fun x => ?_
    have h := (hasDerivAt_id x).add ((hd.differentiable (by simp)) x).hasDerivAt
    rw [show deriv (fun x => x + d x) x = _ from h.deriv]
    linarith [hd' x]
  -- the family
  set F : ℝ → ℝ → ℝ := fun s y =>
    Real.smoothTransition s * heightCutoff (1 / 4) (1 / 2) y with hF
  have hF01 : ∀ s y, F s y ∈ Icc (0 : ℝ) 1 := fun s y => by
    have h1 : heightCutoff (1 / 4) (1 / 2) y ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg s) h1.1,
      mul_le_one₀ (Real.smoothTransition.le_one s) h1.1 h1.2⟩
  have hF0 : ∀ s y, 1 / 2 ≤ |y| → F s y = 0 := fun s y hy => by
    show Real.smoothTransition s * _ = 0
    rw [heightCutoff_of_le_abs (by norm_num) (by norm_num) hy, mul_zero]
  set κ₀ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s z =>
    z + (F s (z 1) * d (z 0)) • EuclideanSpace.single 0 1 with hκ₀
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => κ₀ p.1 p.2 := by
    refine contDiff_snd.add ?_
    exact (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((contDiff_heightCutoff _ _).comp ((hp 1).comp contDiff_snd))).mul
        (hd.comp ((hp 0).comp contDiff_snd))).smul contDiff_const
  have hcoord : ∀ s z, κ₀ s z 0 = z 0 + F s (z 1) * d (z 0) ∧ κ₀ s z 1 = z 1 := fun s z => by
    simp [hκ₀]
  have hmono : ∀ c ∈ Icc (0 : ℝ) 1, StrictMono fun x => x + c * d x := fun c hc => by
    refine strictMono_of_deriv_pos fun x => ?_
    have h := (hasDerivAt_id x).add (((hd.differentiable (by simp)) x).hasDerivAt.const_mul c)
    rw [show deriv (fun x => x + c * d x) x = _ from h.deriv]
    rcases eq_or_lt_of_le hc.1 with h0 | h0
    · rw [← h0]; norm_num
    · nlinarith [hd' x, hc.2]
  have hball : {z : EuclideanSpace ℝ (Fin 2) | |z 0| ≤ 3 / 4 ∧ |z 1| ≤ 1 / 2} ⊆
      Metric.ball 0 1 := fun z ⟨h0, h1⟩ => by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' one_pos]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
  have hK : IsCompact {z : EuclideanSpace ℝ (Fin 2) | |z 0| ≤ 3 / 4 ∧ |z 1| ≤ 1 / 2} :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (hp 0).continuous.abs continuous_const).inter
        (isClosed_le (hp 1).continuous.abs continuous_const))
      ((Metric.isBounded_ball (x := 0) (r := 1)).subset hball)
  have hfix : ∀ s z, ¬ (|z 0| ≤ 3 / 4 ∧ |z 1| ≤ 1 / 2) → κ₀ s z = z := fun s z hz => by
    rcases not_and_or.1 hz with h | h
    · simp [hκ₀, hout _ (le_of_not_ge h)]
    · simp [hκ₀, hF0 s _ (le_of_not_ge h)]
  have hinj : ∀ s, Injective (κ₀ s) := fun s z z' e => by
    have e1 : z 1 = z' 1 := by rw [← (hcoord s z).2, ← (hcoord s z').2, e]
    have e0 : z 0 + F s (z 1) * d (z 0) = z' 0 + F s (z 1) * d (z' 0) := by
      rw [← (hcoord s z).1, e, (hcoord s z').1, e1]
    ext i
    fin_cases i
    exacts [(hmono _ (hF01 s _)).injective e0, e1]
  have hder : ∀ s z, Injective (fderiv ℝ (κ₀ s) z) := fun s z => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hκd : DifferentiableAt ℝ (κ₀ s) z :=
      (hs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z
    have h1 : v 1 = 0 := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp z hκd.hasFDerivAt
      have e := h.unique
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun y => (hcoord s y).2))
      have := DFunLike.congr_fun e v
      simp [hv] at this
      exact this.symm
    have hv0 : v = v 0 • EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i <;> simp [h1]
    have hline : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add z
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      (hκd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp))
    have h3 : HasDerivAt (fun t : ℝ => z 0 + t + F s (z 1) * d (z 0 + t))
        (1 + F s (z 1) * deriv d (z 0)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => z 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      have hh := ((hd.differentiable (by simp)) (z 0)).hasDerivAt.comp_of_eq 0 hl (by simp)
      exact (hl.add (hh.const_mul (F s (z 1)))).congr_deriv (by simp)
    have e := h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [hκ₀]))
    have hpos : 0 < 1 + F s (z 1) * deriv d (z 0) := by
      rcases eq_or_lt_of_le (hF01 s (z 1)).1 with h0 | h0
      · rw [← h0]; norm_num
      · nlinarith [hd' (z 0), (hF01 s (z 1)).2]
    rw [hv0, map_smul] at hv
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hv
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mul_eq_zero] at e2
    rw [hv0]
    rcases e2 with e2 | e2
    · simp [e2]
    · rw [show (fderiv ℝ (κ₀ s) z) (EuclideanSpace.single 0 1) 0 = _ from e] at e2
      linarith
  obtain ⟨κ, hκs, hκ⟩ := Clasper.SupportedIsotopy.exists_ofFamily (κ := κ₀) hs hK
    (fun z => by simp [hκ₀, hF, Real.smoothTransition.zero_of_nonpos le_rfl])
    (fun s z hz => hfix s z hz) hinj hder
  refine ⟨κ, fun x => x + d x, hκs ▸ hball, fun s => ?_, fun s => ?_, hφm,
    continuous_id.add hd.continuous, hdab, by simp only [hodd]; linarith, fun x => ?_⟩
  · simp [hκ, hκ₀, hd0]
  · have e : κ.toFun s = κ₀ s := funext (hκ s)
    rw [e]
    have hκd : DifferentiableAt ℝ (κ₀ s) 0 :=
      (hs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0
    have hline : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    refine (hκd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique
      (hline.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simp [hκ₀, hd0]
  · rw [hκ]
    have h1 : heightCutoff (1 / 4) (1 / 2) 0 = 1 :=
      heightCutoff_of_abs_le (by norm_num) (by norm_num) (by norm_num)
    simp only [one_div] at h1
    ext i
    fin_cases i <;> simp [hκ₀, hF, h1]

end DefectTQFT.FRS

end
