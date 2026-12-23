/-
Rectangles from maps of the strip without two points of its left edge.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.TRI.CornerNeck
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClass
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairClose

/-!
# Rectangles from maps of the strip

A continuous map of the closed strip without `0` and `(0, h)` with limits at both ends and at the
two points and with edges in four subsets is the strip form of a rectangle whose left vertices
have the heights `0` and `tanh (π h)`: extended by its limits it is a map of the strip with the
same limits at the ends.

## Main results

* `FloerAnalysis.im_stripMap_mul_I`: the height of a point of the left edge.
* `FloerAnalysis.exists_rectangle_of_strip`: the rectangle.
-/

open Complex Filter Metric Set
open HeegaardFloer (stripMap stripInv strip diskExtension)
open scoped Real Topology

noncomputable section

namespace FloerAnalysis

/-- The height of the point of the left edge with the time `t`. -/
theorem im_stripMap_mul_I (t : ℝ) : (stripMap (t * I)).im = Real.tanh (π * t) := by
  have hw : ((t : ℂ) * I).re ∈ Icc (0 : ℝ) 1 := by simp
  have he : cexp (π * I * (t * I)) = ((Real.exp (-(π * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination ((π : ℂ) * t) * I_mul_I
  rw [im_stripMap hw, he, show ((t : ℂ) * I).im = t by simp, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq, Complex.normSq_apply]
  simp only [add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add, mul_one]
  rw [Real.exp_neg]
  have := Real.exp_pos (π * t)
  field_simp
  ring

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v : X} {h : ℝ}

/-- A point of the circle other than `±i` is on one of the two edges of the strip. -/
theorem stripInv_of_norm_eq_one {ζ : ℂ} (hn : ‖ζ‖ = 1) (h₁ : ζ ≠ -I) (h₂ : ζ ≠ I) :
    stripMap (stripInv ζ) = ζ ∧
      ((0 < ζ.re ∧ stripInv ζ = ((1 : ℝ) : ℂ) + (stripInv ζ).im * I) ∨
        (ζ.re < 0 ∧ stripInv ζ = (stripInv ζ).im * I)) := by
  refine ⟨stripMap_stripInv_of_ne hn.le h₁ h₂, ?_⟩
  rcases lt_trichotomy ζ.re 0 with hr | hr | hr
  · refine Or.inr ⟨hr, Complex.ext ?_ (by simp)⟩
    simp [re_stripInv_eq_zero hn hr]
  · rcases eq_neg_I_or_eq_I hn hr with ⟨e, -⟩ | ⟨e, -⟩
    exacts [absurd e h₁, absurd e h₂]
  · refine Or.inl ⟨hr, Complex.ext ?_ (by simp)⟩
    simp [re_stripInv_eq_one hn hr]

/-- **The rectangle of a map of the strip.** -/
theorem exists_rectangle_of_strip (hh : 0 < h) {f : ℝ × ℝ → X}
    (hc : ContinuousOn f {q | q ∈ strip ∧ q ≠ 0 ∧ q ≠ (0, h)})
    (hbot : Tendsto f GLUB.stripBot (𝓝 x)) (htop : Tendsto f GLUB.stripTop (𝓝 v))
    (h₀ : Tendsto f (𝓝[{q | q ∈ strip ∧ q ≠ 0 ∧ q ≠ (0, h)}] 0) (𝓝 y))
    (h₁ : Tendsto f (𝓝[{q | q ∈ strip ∧ q ≠ 0 ∧ q ≠ (0, h)}] (0, h)) (𝓝 z))
    (ha : ∀ t : ℝ, f (1, t) ∈ Ta) (hb : ∀ t : ℝ, t < 0 → f (0, t) ∈ Tb)
    (hc' : ∀ t : ℝ, 0 < t → t < h → f (0, t) ∈ Tc) (hd : ∀ t : ℝ, h < t → f (0, t) ∈ Td)
    (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td) (hv : v ∈ Ta ∩ Td) :
    ∃ u : C(closedBall (0 : ℂ) 1, X),
      BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u ∧
        ∀ q ∈ {q : ℝ × ℝ | q ∈ strip ∧ q ≠ 0 ∧ q ≠ (0, h)}, stripForm u q = f q := by
  classical
  set S : Set (ℝ × ℝ) := {q | q ∈ strip ∧ q ≠ 0 ∧ q ≠ (0, h)}
  set g : ℝ × ℝ → X := fun q => if q = 0 then y else if q = (0, h) then z else f q with hg
  have hgS : ∀ q ∈ S, g q = f q := fun q hq => by simp [hg, hq.2.1, hq.2.2]
  have hne : ((0 : ℝ), h) ≠ (0 : ℝ × ℝ) := fun e => hh.ne' (congrArg Prod.snd e)
  have hsub : strip ⊆ insert (0 : ℝ × ℝ) (insert (0, h) S) := fun q hq => by
    by_cases e₀ : q = 0
    · exact Or.inl e₀
    by_cases e₁ : q = (0, h)
    · exact Or.inr (Or.inl e₁)
    exact Or.inr (Or.inr ⟨hq, e₀, e₁⟩)
  have hgc : ContinuousOn g (insert (0 : ℝ × ℝ) (insert (0, h) S)) := by
    have hnear : ∀ q₀ ∈ insert (0 : ℝ × ℝ) (insert (0, h) S), ∀ N ∈ 𝓝 (g q₀),
        g ⁻¹' N ∈ 𝓝[S] q₀ := by
      intro q₀ hq₀ N hN
      have hcongr : ∀ l : X, Tendsto f (𝓝[S] q₀) (𝓝 l) → g q₀ = l → g ⁻¹' N ∈ 𝓝[S] q₀ :=
        fun l hl he => (hl.congr' (eventually_nhdsWithin_of_forall fun q hq => (hgS q hq).symm))
          (he ▸ hN)
      rcases hq₀ with e | e | hq
      · exact hcongr y (by rw [e]; exact h₀) (by rw [e]; simp [hg])
      · exact hcongr z (by rw [e]; exact h₁) (by rw [e]; simp [hg, hne])
      · exact hcongr (f q₀) (hc q₀ hq) (hgS q₀ hq)
    intro q₀ hq₀ N hN
    rw [mem_map]
    have hp : ∀ p : ℝ × ℝ, g ⁻¹' N ∈ 𝓝[{p}] q₀ := fun p => by
      by_cases e : p = q₀
      · rw [e, nhdsWithin_singleton]
        exact mem_pure.2 (mem_of_mem_nhds hN : g q₀ ∈ N)
      · refine mem_nhdsWithin.2 ⟨{p}ᶜ, isOpen_compl_singleton, Ne.symm e, fun q hq => ?_⟩
        exact absurd hq.2 hq.1
    rw [insert_eq, insert_eq, nhdsWithin_union, nhdsWithin_union]
    exact mem_sup.2 ⟨hp 0, mem_sup.2 ⟨hp (0, h), hnear q₀ hq₀ N hN⟩⟩
  have hev : ∀ {l : Filter (ℝ × ℝ)}, (∀ᶠ q in l, q ∈ strip ∧ (q.2 < 0 ∨ h < q.2)) →
      ∀ {w : X}, Tendsto f l (𝓝 w) → Tendsto g l (𝓝 w) := fun {l} hl {w} hw =>
    hw.congr' (hl.mono fun q hq => (hgS q ⟨hq.1, fun e => by
      rcases hq.2 with h' | h' <;>
        simp only [e, Prod.snd_zero] at h' <;> linarith, fun e => by
      rcases hq.2 with h' | h' <;> simp only [e] at h' <;> linarith⟩).symm)
  have hgbot : Tendsto g GLUB.stripBot (𝓝 x) := hev (by
    filter_upwards [mem_inf_of_right (mem_principal_self _),
      (tendsto_comap.mono_left inf_le_left).eventually (eventually_lt_atBot (0 : ℝ))]
      with q hq hlt using ⟨hq, Or.inl hlt⟩) hbot
  have hgtop : Tendsto g GLUB.stripTop (𝓝 v) := hev (by
    filter_upwards [mem_inf_of_right (mem_principal_self _),
      (tendsto_comap.mono_left inf_le_left).eventually (eventually_gt_atTop h)]
      with q hq hlt using ⟨hq, Or.inr hlt⟩) htop
  have hg1 : ∀ t : ℝ, g (1, t) = f (1, t) := fun t =>
    hgS _ ⟨⟨by simp, mem_univ _⟩, fun e => one_ne_zero (congrArg Prod.fst e),
      fun e => one_ne_zero (congrArg Prod.fst e)⟩
  obtain ⟨u, hu, hform⟩ := GLUB.exists_whitneyDisk_of_strip (Tα := Ta) (Tβ := univ)
    (hgc.mono hsub) hgbot hgtop (fun _ => mem_univ _) (fun t => by rw [hg1]; exact ha t)
    ⟨hx.1, mem_univ _⟩ ⟨hv.1, mem_univ _⟩
  refine ⟨u, fun ζ hn => ?_, fun q hq => (hform q hq.1).trans (hgS q hq)⟩
  have hu_apply : ∀ w : ℂ, (ζ : ℂ) = stripMap w → w.re ∈ Icc (0 : ℝ) 1 →
      u ζ = g (w.re, w.im) := fun w hw hre => by
    rw [← hform (w.re, w.im) ⟨hre, mem_univ _⟩, stripForm, Complex.re_add_im, ← hw, diskExtension,
      dif_pos ζ.2]
  have hmono : ∀ {a b : ℝ}, Real.tanh (π * a) ≤ Real.tanh (π * b) → a ≤ b := fun h' =>
    le_of_mul_le_mul_left (strictMono_tanh.le_iff_le.1 h') Real.pi_pos
  have hm : 0 ≤ Real.tanh (π * h) := by
    rw [← Real.tanh_zero]
    exact strictMono_tanh.monotone (by positivity)
  have hm1 : Real.tanh (π * h) < 1 := Real.tanh_lt_one _
  by_cases e₁ : (ζ : ℂ) = -I
  · have := hu.1 ζ e₁
    simp only [rectangleBoundary, mem_ofPred_eq, e₁, neg_re, I_re, neg_im, I_im, neg_zero]
    refine ⟨fun _ => this, fun _ h' => by norm_num at h', fun _ h' => by linarith,
      fun h' => absurd (congrArg Complex.im h') (by norm_num), fun _ => this ▸ hx.1,
      fun _ _ => this ▸ hx.2, fun _ h' => by norm_num at h', fun _ h' => by linarith⟩
  by_cases e₂ : (ζ : ℂ) = I
  · have := hu.2.1 ζ e₂
    simp only [rectangleBoundary, mem_ofPred_eq, e₂, I_re, I_im]
    refine ⟨fun h' => absurd (congrArg Complex.im h') (by norm_num), fun _ h' => by norm_num at h',
      fun _ h' => by linarith, fun _ => this, fun _ => this ▸ hv.1, fun _ h' => by norm_num at h',
      fun _ _ h' => by linarith, fun _ _ => this ▸ hv.2⟩
  obtain ⟨hback, ⟨hre, he⟩ | ⟨hre, he⟩⟩ := stripInv_of_norm_eq_one hn e₁ e₂
  · have hval : u ζ = g (1, (stripInv ζ).im) := by
      rw [hu_apply _ hback.symm (by rw [he]; simp)]
      congr 2
      rw [he]
      simp
    refine ⟨fun h' => absurd h' e₁, fun h' => absurd h' hre.not_ge, fun h' => absurd h' hre.not_ge,
      fun h' => absurd h' e₂, fun _ => by rw [hval, hg1]; exact ha _,
      fun h' => absurd h' hre.not_ge, fun h' => absurd h' hre.not_ge,
      fun h' => absurd h' hre.not_ge⟩
  · set t := (stripInv (ζ : ℂ)).im with ht
    have hval : u ζ = g (0, t) := by
      rw [hu_apply (t * I) (by rw [← he, hback]) (by simp)]
      simp
    have him : (ζ : ℂ).im = Real.tanh (π * t) := by rw [← hback, he, im_stripMap_mul_I]
    have ht0 : Real.tanh (π * 0) = 0 := by simp
    have g0 : g (0, 0) = y := if_pos rfl
    have g1 : g (0, h) = z := by simp [hg, hne]
    have hedge : ∀ s : ℝ, s ≠ 0 → s ≠ h → g (0, s) = f (0, s) := fun s a b =>
      hgS _ ⟨⟨by simp, mem_univ _⟩, fun e => a (congrArg Prod.snd e),
        fun e => b (congrArg Prod.snd e)⟩
    refine ⟨fun h' => absurd h' e₁, fun _ hi => ?_, fun _ hi => ?_, fun h' => absurd h' e₂,
      fun h' => absurd h' hre.not_ge, fun _ hi => ?_, fun _ hi hi' => ?_, fun _ hi => ?_⟩
    all_goals rw [him] at hi; rw [hval]
    · rw [show t = 0 from le_antisymm (hmono (a := t) (b := 0) (by rw [ht0]; exact hi.le))
        (hmono (a := 0) (b := t) (by rw [ht0]; exact hi.ge)), g0]
    · rw [show t = h from le_antisymm (hmono hi.le) (hmono hi.ge), g1]
    · rcases (hmono (a := t) (b := 0) (by rw [ht0]; exact hi)).lt_or_eq with hlt | heq
      · rw [hedge t hlt.ne (by linarith)]
        exact hb t hlt
      · rw [heq, g0]
        exact hy.1
    · rw [him] at hi'
      rcases (hmono (a := 0) (b := t) (by rw [ht0]; exact hi)).lt_or_eq with hlt | heq
      · rcases (hmono hi').lt_or_eq with hlt' | heq'
        · rw [hedge t hlt.ne' hlt'.ne]
          exact hc' t hlt hlt'
        · rw [heq', g1]
          exact hz.1
      · rw [← heq, g0]
        exact hy.2
    · rcases (hmono hi).lt_or_eq with hlt | heq
      · rw [hedge t (by linarith) hlt.ne']
        exact hd t hlt
      · rw [← heq, g1]
        exact hz.2

end FloerAnalysis
