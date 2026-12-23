/-
The curves of which two-storey pictures are made, and stacks upside down.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Maps

/-!
# Pieces of pictures of two storeys

Strands are graphs over the levels.  A rise is an arc that comes up to both sides from its middle
to the top of the picture, and upside down it is a fall.  Graphs of one direction, rises and falls
with equal ends are joined by segments of velocities that avoid zero, so they are homotopic.  The
arc of a layer, lengthened through the next layer and with its parameter stretched, is a rise, as
is the arc of a layer moved up.

## Main definitions and results

* `FoamCat.KirbyColour.graphCurve`, `FoamCat.KirbyColour.riseCurve`, `FoamCat.KirbyColour.IsRise`.
* `FoamCat.KirbyColour.IsLayer.isRise_short`, `FoamCat.KirbyColour.IsLayer.isRise_long`.
* `FoamCat.KirbyColour.IsStacked.flip`: a stack upside down.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

/-- The graph of places over the levels up to `D`, run with the direction of the parallel `j`. -/
def graphCurve (D : ℝ) (j : ℕ) (f : ℝ → ℝ) (u : ℝ) : ℝ × ℝ :=
  (D * orient j u, f (D * orient j u))

/-- An arc with the level `l` and the place `y`, run between the parallels `j` and `j + 1`. -/
def riseCurve (j : ℕ) (l y : ℝ → ℝ) (u : ℝ) : ℝ × ℝ := (l (arcParam j u), y (arcParam j u))

theorem contDiff_graphCurve {D : ℝ} {j : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (graphCurve D j f) :=
  (contDiff_const.mul (contDiff_orient j)).prodMk
    (hf.comp (contDiff_const.mul (contDiff_orient j)))

theorem contDiff_riseCurve {j : ℕ} {l y : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (riseCurve j l y) :=
  (hl.comp (contDiff_arcParam j)).prodMk (hy.comp (contDiff_arcParam j))

theorem deriv_graphCurve {D : ℝ} {j : ℕ} {f : ℝ → ℝ} (hf : Differentiable ℝ f) (u : ℝ) :
    deriv (graphCurve D j f) u =
      (D * parallelSign j, deriv f (D * orient j u) * (D * parallelSign j)) :=
  (((hasDerivAt_orient j u).const_mul D).prodMk
    ((hf _).hasDerivAt.comp u ((hasDerivAt_orient j u).const_mul D))).deriv

theorem deriv_riseCurve {j : ℕ} {l y : ℝ → ℝ} (hl : Differentiable ℝ l) (hy : Differentiable ℝ y)
    (u : ℝ) : deriv (riseCurve j l y) u =
      (2 * parallelSign (j + 1)) • (deriv l (arcParam j u), deriv y (arcParam j u)) :=
  (((hl _).hasDerivAt.prodMk (hy _).hasDerivAt).scomp u (hasDerivAt_arcParam j u)).deriv

/-- The segments between the velocities of two graphs with one direction avoid zero. -/
theorem graphCurve_segment_ne_zero {D : ℝ} (hD : D ≠ 0) {j : ℕ} {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (u s : ℝ) :
    (1 - s) • deriv (graphCurve D j f) u + s • deriv (graphCurve D j g) u ≠ 0 := by
  intro e
  rw [deriv_graphCurve hf, deriv_graphCurve hg] at e
  have e1 := (Prod.ext_iff.1 e).1
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at e1
  rcases parallelSign_eq_one_or j with h | h <;> rw [h] at e1 <;> exact hD (by linarith)

/-- The parameters outside the middle are near the ends. -/
theorem orient_outside (j : ℕ) {u : ℝ} (hu : u ∉ Icc (1 / 32 : ℝ) (1 - 1 / 32)) :
    orient j u ≤ 1 / 32 ∨ 31 / 32 ≤ orient j u := by
  have hu2 : u < 1 / 32 ∨ 31 / 32 < u := by
    by_contra! hne
    exact hu ⟨hne.1, by linarith [hne.2]⟩
  rcases parallelSign_eq_one_or j with s | s <;> rcases hu2 with hu2 | hu2 <;>
    simp only [orient, s] <;> first | (left; linarith) | (right; linarith)

theorem le_abs_arcParam (j : ℕ) {u : ℝ} (hu : u ∉ Icc (1 / 32 : ℝ) (1 - 1 / 32)) :
    15 / 16 ≤ |arcParam j u| := by
  rcases orient_outside (j + 1) hu with h | h <;> simp only [arcParam, le_abs]
  · right; linarith
  · left; linarith

/-- Parallels of one parity have one parameter of arcs. -/
theorem arcParam_congr {j k : ℕ} (h : parallelSign j = parallelSign k) :
    arcParam j = arcParam k := by
  funext u
  simp [arcParam, orient, parallelSign_succ, h]

/-- **A rise** to the places `j`, `j + 1` at the top `D`. -/
structure IsRise (D : ℝ) (j : ℕ) (l y : ℝ → ℝ) : Prop where
  contDiff_level : ContDiff ℝ ∞ l
  contDiff_place : ContDiff ℝ ∞ y
  right : ∀ w, 0 ≤ w → IsUpward (deriv l w, deriv y w)
  left : ∀ w ≤ (0 : ℝ), IsUpward (-deriv l w, deriv y w)
  level_eq : ∀ w, 15 / 16 ≤ |w| → |w| ≤ 1 → l w = D - 1 + |w|
  place_left : ∀ w ∈ Icc (-1 : ℝ) (-(15 / 16)), y w = copyRadius j
  place_right : ∀ w ∈ Icc (15 / 16 : ℝ) 1, y w = copyRadius (j + 1)

namespace IsRise

variable {D : ℝ} {j : ℕ} {l y l' y' : ℝ → ℝ} (h : IsRise D j l y) (h' : IsRise D j l' y')

include h h'

/-- Rises with the same ends agree near the ends. -/
theorem riseCurve_eq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u ∉ Icc (1 / 32 : ℝ) (1 - 1 / 32)) : riseCurve j l y u = riseCurve j l' y' u := by
  have hw := le_abs_arcParam j hu'
  have hw1 := abs_arcParam_le j hu
  simp only [riseCurve, h.level_eq _ hw hw1, h'.level_eq _ hw hw1]
  obtain ⟨h0, h1⟩ := abs_le.1 hw1
  rcases le_abs.1 hw with hw | hw
  · rw [h.place_right _ ⟨hw, h1⟩, h'.place_right _ ⟨hw, h1⟩]
  · rw [h.place_left _ ⟨h0, by linarith⟩, h'.place_left _ ⟨h0, by linarith⟩]

/-- The segments between the velocities of two rises avoid zero. -/
theorem segment_ne_zero (u : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • deriv (riseCurve j l y) u + s • deriv (riseCurve j l' y') u ≠ 0 := by
  intro e
  rw [deriv_riseCurve (h.contDiff_level.differentiable (by simp))
      (h.contDiff_place.differentiable (by simp)),
    deriv_riseCurve (h'.contDiff_level.differentiable (by simp))
      (h'.contDiff_place.differentiable (by simp)),
    smul_comm, smul_comm s, ← smul_add, smul_eq_zero] at e
  rcases e with e | e
  · rcases parallelSign_eq_one_or (j + 1) with t | t <;> norm_num [t] at e
  · rcases le_total 0 (arcParam j u) with hw | hw
    · exact (h.right _ hw).segment_ne_zero (h'.right _ hw) hs e
    · exact segment_ne_zero_of_mirror (v := (deriv l _, deriv y _))
        (w := (deriv l' _, deriv y' _)) (h.left _ hw) (h'.left _ hw) hs e

end IsRise

/-- Segments of velocities that avoid zero still do so upside down. -/
theorem flipCurve_segment_ne_zero {e e' : ℝ → ℝ × ℝ} (he : Differentiable ℝ e)
    (he' : Differentiable ℝ e') {D u s : ℝ}
    (h : (1 - s) • deriv e (1 - u) + s • deriv e' (1 - u) ≠ 0) :
    (1 - s) • deriv (flipCurve D e) u + s • deriv (flipCurve D e') u ≠ 0 := by
  intro h0
  rw [deriv_flipCurve he, deriv_flipCurve he'] at h0
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h0
  refine h (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] <;> linarith [h0.1, h0.2]

/-- The stretching of `[-1, 1]` onto `[-2, 2]`: by `1` near each end. -/
def stretch (w : ℝ) : ℝ := w + 2 * Real.smoothTransition ((w + 3 / 4) / (3 / 2)) - 1

theorem contDiff_stretch : ContDiff ℝ ∞ stretch :=
  (contDiff_id.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _)))).sub contDiff_const

theorem deriv_stretch_pos (w : ℝ) : 0 < deriv stretch w := by
  have hs : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((w + 3 / 4) / (3 / 2))) ((w + 3 / 4) / (3 / 2)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hd : HasDerivAt stretch
      (1 + 2 * (deriv Real.smoothTransition ((w + 3 / 4) / (3 / 2)) * (1 / (3 / 2)))) w := by
    have h1 := ((hasDerivAt_id' w).add_const (3 / 4)).div_const (3 / 2)
    exact ((hasDerivAt_id' w).fun_add ((hs.comp w h1).const_mul 2)).sub_const 1
  rw [hd.deriv]
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg two_pos.le
    (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)))

theorem stretch_zero : stretch 0 = 0 := by
  norm_num [stretch, Real.smoothTransition_half]

theorem stretch_of_ge {w : ℝ} (hw : 3 / 4 ≤ w) : stretch w = w + 1 := by
  rw [stretch, Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)]
  ring

theorem stretch_of_le {w : ℝ} (hw : w ≤ -(3 / 4)) : stretch w = w - 1 := by
  rw [stretch, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

theorem monotone_stretch : Monotone stretch :=
  (strictMono_of_deriv_pos deriv_stretch_pos).monotone

/-- The place along an arc lengthened by the paths `q₁`, `q₀` of its ends `j + 1`, `j`. -/
def longPlace (j : ℕ) (y q₁ q₀ : ℝ → ℝ) (w : ℝ) : ℝ :=
  y w + (q₁ (w - 1) - copyRadius (j + 1)) + (q₀ (-w - 1) - copyRadius j)

theorem contDiff_longPlace {j : ℕ} {y q₁ q₀ : ℝ → ℝ} (hy : ContDiff ℝ ∞ y)
    (h₁ : ContDiff ℝ ∞ q₁) (h₀ : ContDiff ℝ ∞ q₀) : ContDiff ℝ ∞ (longPlace j y q₁ q₀) :=
  (hy.add ((h₁.comp (contDiff_id.sub contDiff_const)).sub contDiff_const)).add
    ((h₀.comp (contDiff_id.neg.sub contDiff_const)).sub contDiff_const)

namespace IsLayer

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {p : Parallel m → ℝ → ℝ} {l y : ℝ → ℝ}
  {q₁ q₀ : ℝ → ℝ} (h : IsLayer m i j p l y)

include h

/-- **The arc of a layer moved up is a rise.** -/
theorem isRise_short (D : ℝ) : IsRise D j (fun w => D - 1 + l w) y := by
  refine ⟨contDiff_const.add h.contDiff_level, h.contDiff_place, fun w hw => ?_, fun w hw => ?_,
    fun w hw _ => by rw [h.level_eq w hw], fun w hw => h.place_left w hw.2,
    fun w hw => h.place_right w hw.1⟩ <;> rw [deriv_const_add]
  exacts [h.isUpward_right hw, h.isUpward_left hw]

omit h in
/-- Below the top of the layer the lengthened place is the place of the arc. -/
theorem longPlace_eventuallyEq (e₁ : ∀ v ≤ (1 / 16 : ℝ), q₁ v = copyRadius (j + 1))
    (e₀ : ∀ v ≤ (1 / 16 : ℝ), q₀ v = copyRadius j) {w : ℝ} (hw : |w| < 17 / 16) :
    longPlace j y q₁ q₀ =ᶠ[𝓝 w] y := by
  obtain ⟨h0, h1⟩ := abs_lt.1 hw
  filter_upwards [Ioo_mem_nhds h0 h1] with v hv
  simp [longPlace, e₁ (v - 1) (by linarith [hv.2]), e₀ (-v - 1) (by linarith [hv.1])]

/-- **The arc of a layer lengthened through the next layer is a rise**, once stretched. -/
theorem isRise_long (e : ℝ) {k : ℕ} (h₁ : ContDiff ℝ ∞ q₁) (h₀ : ContDiff ℝ ∞ q₀)
    (e₁ : ∀ v ≤ (1 / 16 : ℝ), q₁ v = copyRadius (j + 1))
    (e₀ : ∀ v ≤ (1 / 16 : ℝ), q₀ v = copyRadius j)
    (f₁ : ∀ v ≥ (15 / 16 : ℝ), q₁ v = copyRadius (k + 1))
    (f₀ : ∀ v ≥ (15 / 16 : ℝ), q₀ v = copyRadius k) :
    IsRise (e + 2) k (fun w => e + l (stretch w))
      (fun w => longPlace j y q₁ q₀ (stretch w)) := by
  have hY := contDiff_longPlace (j := j) h.contDiff_place h₁ h₀
  have hd : ∀ w, deriv (fun w => e + l (stretch w)) w = deriv l (stretch w) * deriv stretch w :=
    fun w => (((h.contDiff_level.differentiable (by simp) _).hasDerivAt.comp w
      (contDiff_stretch.differentiable (by simp) w).hasDerivAt).const_add e).deriv
  have hd' : ∀ w, deriv (fun w => longPlace j y q₁ q₀ (stretch w)) w =
      deriv (longPlace j y q₁ q₀) (stretch w) * deriv stretch w := fun w =>
    ((hY.differentiable (by simp) _).hasDerivAt.comp w
      (contDiff_stretch.differentiable (by simp) w).hasDerivAt).deriv
  refine ⟨contDiff_const.add (h.contDiff_level.comp contDiff_stretch),
    hY.comp contDiff_stretch, fun w hw => ?_, fun w hw => ?_, fun w hw hw' => ?_,
    fun w hw => ?_, fun w hw => ?_⟩
  · rw [hd, hd']
    have hW : 0 ≤ stretch w := stretch_zero ▸ monotone_stretch hw
    suffices IsUpward (deriv l (stretch w), deriv (longPlace j y q₁ q₀) (stretch w)) by
      simpa [mul_comm] using! this.smul (deriv_stretch_pos w)
    rcases lt_or_ge (stretch w) 1 with h1 | h1
    · rw [(longPlace_eventuallyEq e₁ e₀ (by rw [abs_of_nonneg hW]; linarith)).deriv_eq]
      exact h.isUpward_right hW
    · refine .inl ?_
      have e : l =ᶠ[𝓝 (stretch w)] id := by
        filter_upwards [Ioi_mem_nhds (show (15 / 16 : ℝ) < stretch w by linarith)] with v hv
        rw [h.level_eq v ((le_of_lt hv).trans (le_abs_self v)),
          abs_of_nonneg (by linarith [mem_Ioi.1 hv])]
        rfl
      rw [e.deriv_eq, deriv_id]
      exact one_pos
  · rw [hd, hd']
    have hW : stretch w ≤ 0 := stretch_zero ▸ monotone_stretch hw
    suffices IsUpward (-deriv l (stretch w), deriv (longPlace j y q₁ q₀) (stretch w)) by
      simpa [mul_comm] using! this.smul (deriv_stretch_pos w)
    rcases lt_or_ge (-1) (stretch w) with h1 | h1
    · rw [(longPlace_eventuallyEq e₁ e₀ (by rw [abs_of_nonpos hW]; linarith)).deriv_eq]
      exact h.isUpward_left hW
    · refine .inl ?_
      have e : l =ᶠ[𝓝 (stretch w)] fun v => -v := by
        filter_upwards [Iio_mem_nhds (show stretch w < -(15 / 16 : ℝ) by linarith)] with v hv
        rw [h.level_eq v (by rw [abs_of_nonpos] <;> linarith [mem_Iio.1 hv]),
          abs_of_nonpos (by linarith [mem_Iio.1 hv])]
      rw [e.deriv_eq, deriv_neg']
      norm_num
  · rcases le_total 0 w with h0 | h0
    · rw [abs_of_nonneg h0] at hw hw' ⊢
      rw [stretch_of_ge (by linarith), h.level_eq _ (by rw [abs_of_nonneg] <;> linarith),
        abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos h0] at hw hw' ⊢
      rw [stretch_of_le (by linarith), h.level_eq _ (by rw [abs_of_nonpos] <;> linarith),
        abs_of_nonpos (by linarith)]
      ring
  · rw [longPlace, stretch_of_le (by linarith [hw.2]), h.place_left _ (by linarith [hw.2]),
      e₁ _ (by linarith [hw.2]), f₀ _ (by linarith [hw.2])]
    ring
  · rw [longPlace, stretch_of_ge (by linarith [hw.1]), h.place_right _ (by linarith [hw.1]),
      f₁ _ (by linarith [hw.1]), e₀ _ (by linarith [hw.1])]
    ring

end IsLayer

variable {n : ℕ} {m mid m' : Fin n → ℕ} {κ κ₁ κ₂ : Type} {comp : κ → Fin n}
  {comp₁ : κ₁ → Fin n} {comp₂ : κ₂ → Fin n} {d₁ d₂ : ℝ} {c : κ → ℝ → ℝ × ℝ}
  {P : κ₁ → ℝ → ℝ × ℝ} {Q : κ₂ → ℝ → ℝ × ℝ} {f₁ : κ₁ → κ} {φ₁ : κ₁ → ℝ → ℝ} {f₂ : κ₂ → κ}
  {φ₂ : κ₂ → ℝ → ℝ}

/-- **A stack upside down** is the stack of the two pictures upside down in the other order. -/
theorem IsStacked.flip (h : IsStacked d₁ d₂ comp comp₁ comp₂ c P Q f₁ φ₁ f₂ φ₂) :
    IsStacked d₂ d₁ comp comp₂ comp₁ (fun α => flipCurve (d₁ + d₂) (c α))
      (fun γ => flipCurve d₂ (Q γ)) (fun β => flipCurve d₁ (P β)) f₂
      (fun γ v => 1 - φ₂ γ (1 - v)) f₁ (fun β v => 1 - φ₁ β (1 - v)) := by
  have hrev : ∀ {φ : ℝ → ℝ}, Differentiable ℝ φ → ∀ v,
      HasDerivAt (fun v => 1 - φ (1 - v)) (deriv φ (1 - v)) v := fun {φ} hφ v => by
    simpa using! ((hφ _).hasDerivAt.comp v ((hasDerivAt_id' v).const_sub 1)).const_sub 1
  have hend : ∀ v : ℝ, v = 0 ∨ v = 1 → 1 - v = 0 ∨ 1 - v = 1 := by
    rintro v (rfl | rfl) <;> simp
  refine ⟨fun α => contDiff_flipCurve (h.contDiff α), h.comp₂_eq, h.comp₁_eq,
    fun γ v => (hrev (h.differentiable₂ γ) v).differentiableAt,
    fun β v => (hrev (h.differentiable₁ β) v).differentiableAt,
    fun γ v => (hrev (h.differentiable₂ γ) v).deriv ▸ h.deriv₂_pos γ _,
    fun β v => (hrev (h.differentiable₁ β) v).deriv ▸ h.deriv₁_pos β _,
    fun γ v hv => one_sub_mem (h.mem₂ γ _ (one_sub_mem hv)),
    fun β v hv => one_sub_mem (h.mem₁ β _ (one_sub_mem hv)),
    fun γ v hv => ?_, fun β v hv => ?_, fun α u hu => ?_, fun γ v hv e => ?_,
    fun β v hv e => ?_, fun γ v hv e => ?_, fun β v hv e => ?_,
    fun γ β v w hv hw hc e e' e'' => ?_⟩
  · simp only [flipCurve, sub_sub_cancel, h.eq₂ γ _ (one_sub_mem hv)]
    exact Prod.ext (by simp only; ring) rfl
  · simp only [flipCurve, sub_sub_cancel, h.eq₁ β _ (one_sub_mem hv)]
    exact Prod.ext (by simp only; ring) rfl
  · rcases h.cover α (1 - u) (one_sub_mem hu) with ⟨β, v, hv, e, e'⟩ | ⟨γ, v, hv, e, e'⟩
    · exact .inr ⟨β, 1 - v, one_sub_mem hv, e, by rw [sub_sub_cancel, e', sub_sub_cancel]⟩
    · exact .inl ⟨γ, 1 - v, one_sub_mem hv, e, by rw [sub_sub_cancel, e', sub_sub_cancel]⟩
  · rw [h.top γ _ (hend v hv) (by simp only [flipCurve] at e; linarith), sub_sub_cancel]
  · rw [h.bottom β _ (hend v hv) (by simp only [flipCurve] at e; linarith), sub_sub_cancel]
  · obtain ⟨a, b⟩ := h.middle₂ γ _ (hend v hv) (by simp only [flipCurve] at e; linarith)
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨a, b⟩ := h.middle₁ β _ (hend v hv) (by simp only [flipCurve] at e; linarith)
    exact ⟨by linarith, by linarith⟩
  · simp only [flipCurve] at e e' e''
    obtain ⟨a, b⟩ := h.meet β γ (1 - w) (1 - v) (hend w hw) (hend v hv) hc.symm (by linarith)
      (by linarith) e''.symm
    exact ⟨a.symm, by linarith⟩

end FoamCat.KirbyColour

end
