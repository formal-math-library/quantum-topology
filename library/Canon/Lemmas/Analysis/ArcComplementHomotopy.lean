/-
Smooth homotopies of paths in the complement of a tree of arcs in the plane.
-/
import Canon.Lemmas.Analysis.ArcPush
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Relative homotopies of paths in complements of trees

An open set has relative homotopies if any two smooth paths in it that agree off a closed set of
parameters are joined by a smooth homotopy in it that is constant there.  The plane without a ray
has relative homotopies, and removing an embedded arc that issues from the complement of an open
set with relative homotopies leaves such a set.  So the complement of a ray with a tree of arcs
grown on it, one arc after the other, is simply connected in this sense.  The second fact is proved
without topology of the plane: a homotopy in the larger set avoids an initial piece of the arc,
which an isotopy fixed on the two paths stretches over the whole arc.

## Main definitions and results

* `ArcComplement.HasRelHomotopies U`: the property.
* `ArcComplement.hasRelHomotopies_preimage`: invariance under diffeomorphisms.
* `ArcComplement.hasRelHomotopies_compl_ray`: the plane without a ray of the first axis.
* `ArcComplement.HasRelHomotopies.diff_arc`: removing an attached arc.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace ArcComplement

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- Any two smooth paths which have their values in `U` on a compact set `K` of parameters and
agree off a closed set `F` inside `K` are joined by a smooth homotopy with values in `U` on `K`
which is constant off `F`. -/
def HasRelHomotopies (U : Set E) : Prop :=
  ∀ (g g' : ℝ → E) (K F : Set ℝ), ContDiff ℝ ∞ g → ContDiff ℝ ∞ g' → IsCompact K → IsClosed F →
    F ⊆ interior K → (∀ t ∈ K, g t ∈ U ∧ g' t ∈ U) → (∀ t, t ∉ F → g t = g' t) →
    ∃ H : ℝ → ℝ → E, ContDiff ℝ ∞ (fun x : ℝ × ℝ => H x.1 x.2) ∧ (∀ t, H 0 t = g t) ∧
      (∀ t, H 1 t = g' t) ∧ (∀ s t, t ∉ F → H s t = g t) ∧ ∀ s, ∀ t ∈ K, H s t ∈ U

/-- A family of paths that is smooth on an open set of parameters and constant off a closed subset
of it is smooth once it is continued constantly. -/
theorem contDiff_piecewise {O F : Set ℝ} (hO : IsOpen O) (hF : IsClosed F) (hFO : F ⊆ O)
    {f : ℝ × ℝ → E} {g : ℝ → E} (hf : ∀ x : ℝ × ℝ, x.2 ∈ O → ContDiffAt ℝ ∞ f x)
    (hg : ContDiff ℝ ∞ g) (heq : ∀ x : ℝ × ℝ, x.2 ∈ O → x.2 ∉ F → f x = g x.2)
    {G : ℝ × ℝ → E} (hG₁ : ∀ x : ℝ × ℝ, x.2 ∈ O → G x = f x)
    (hG₂ : ∀ x : ℝ × ℝ, x.2 ∉ O → G x = g x.2) : ContDiff ℝ ∞ G := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x.2 ∈ O
  · refine (hf x hx).congr_of_eventuallyEq ?_
    filter_upwards [(hO.preimage continuous_snd).mem_nhds hx] with y hy using hG₁ y hy
  · refine (hg.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hF.isOpen_compl.preimage continuous_snd).mem_nhds
      (show x.2 ∈ Fᶜ from fun h => hx (hFO h))] with y hy
    by_cases hyO : y.2 ∈ O
    · rw [hG₁ y hyO, heq y hyO hy]; rfl
    · rw [hG₂ y hyO]; rfl

/-- The preimage of a set with relative homotopies under a diffeomorphism has them. -/
theorem hasRelHomotopies_preimage {U : Set E} (hU : HasRelHomotopies U) {e : E' → E} {f : E → E'}
    (he : ContDiff ℝ ∞ e) (hf : ContDiff ℝ ∞ f) (hfe : ∀ x, f (e x) = x)
    (hef : ∀ y, e (f y) = y) : HasRelHomotopies (e ⁻¹' U) := by
  intro g g' K F hg hg' hK hF hFK hmem heq
  obtain ⟨H, hH, h0, h1, hfix, hU'⟩ := hU (e ∘ g) (e ∘ g') K F (he.comp hg) (he.comp hg') hK hF
    hFK hmem (fun t ht => congrArg e (heq t ht))
  exact ⟨fun s t => f (H s t), hf.comp hH, fun t => by simp [h0, hfe], fun t => by simp [h1, hfe],
    fun s t ht => by simp [hfix s t ht, hfe],
    fun s t ht => by rw [mem_preimage, hef]; exact hU' s t ht⟩

/-- A square root of a point of the slit plane has positive real part. -/
theorem re_exp_log_half_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (Complex.exp (Complex.log z / 2)).re := by
  rw [Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have h : (Complex.log z / 2).im = z.arg / 2 := by simp [Complex.log_im]
  have h1 := Complex.neg_pi_lt_arg z
  have h2 : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
  rw [h]
  constructor <;> linarith

/-- The square of a number with positive real part lies in the slit plane. -/
theorem mul_self_mem_slitPlane {w : ℂ} (hw : 0 < w.re) : w * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : w.im = 0
  · left
    simp [h]
    positivity
  · right
    simp only [Complex.mul_im]
    intro h0
    exact h (by nlinarith)

/-- The slit plane has relative homotopies: square roots carry it to a convex set. -/
theorem hasRelHomotopies_slitPlane : HasRelHomotopies Complex.slitPlane := by
  intro g g' K F hg hg' hK hF hFK hmem heq
  classical
  set r : ℂ → ℂ := fun z => Complex.exp (Complex.log z / 2) with hr
  have hr2 : ∀ z ∈ Complex.slitPlane, r z * r z = z := fun z hz => by
    simp only [hr, ← Complex.exp_add, add_halves]
    exact Complex.exp_log (Complex.slitPlane_ne_zero hz)
  have hrs : ∀ z ∈ Complex.slitPlane, ContDiffAt ℝ ∞ r z := fun z hz => by
    have h1 : ContDiffAt ℂ ∞ Complex.log z := (analyticAt_clog hz).contDiffAt
    exact ((h1.restrict_scalars ℝ).div_const 2).cexp
  set st : ℝ → ℝ := Real.smoothTransition with hst
  set f : ℝ × ℝ → ℂ := fun x =>
    ((1 - st x.1) • r (g x.2) + st x.1 • r (g' x.2)) * ((1 - st x.1) • r (g x.2) + st x.1 • r (g' x.2))
    with hf
  set H : ℝ → ℝ → ℂ := fun s t => if t ∈ interior K then f (s, t) else g t with hH
  have hfeq : ∀ x : ℝ × ℝ, x.2 ∈ interior K → x.2 ∉ F → f x = g x.2 := fun x hx hxF => by
    have h := hr2 _ (hmem x.2 (interior_subset hx)).1
    simp only [hf, ← heq x.2 hxF, ← add_smul, sub_add_cancel, one_smul, h]
  have hfd : ∀ x : ℝ × ℝ, x.2 ∈ interior K → ContDiffAt ℝ ∞ f x := by
    intro x hx
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => r (g y.2)) x :=
      ContDiffAt.comp (g := r) (f := fun y : ℝ × ℝ => g y.2) x (hrs _ (hmem _ (interior_subset hx)).1)
        (hg.comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => r (g' y.2)) x :=
      ContDiffAt.comp (g := r) (f := fun y : ℝ × ℝ => g' y.2) x (hrs _ (hmem _ (interior_subset hx)).2)
        (hg'.comp contDiff_snd).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => st y.1) x :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt
    have h4 := ((contDiffAt_const (c := (1 : ℝ))).sub h3).smul h1 |>.add (h3.smul h2)
    exact h4.mul h4
  refine ⟨H, contDiff_piecewise isOpen_interior hF hFK hfd hg hfeq (fun x hx => if_pos hx)
    (fun x hx => if_neg hx), fun t => ?_, fun t => ?_, fun s t ht => ?_, fun s t ht => ?_⟩
  · by_cases h : t ∈ interior K
    · simp [hH, h, hf, hst, Real.smoothTransition.zero_of_nonpos le_rfl,
        hr2 _ (hmem t (interior_subset h)).1]
    · simp [hH, h]
  · by_cases h : t ∈ interior K
    · simp [hH, h, hf, hst, hr2 _ (hmem t (interior_subset h)).2]
    · simp [hH, h, heq t fun hF' => h (hFK hF')]
  · by_cases h : t ∈ interior K
    · simpa [hH, h] using hfeq (s, t) h ht
    · simp [hH, h]
  · by_cases h : t ∈ interior K
    · simp only [hH, if_pos h, hf]
      refine mul_self_mem_slitPlane ?_
      have h1 : 0 < (r (g t)).re := re_exp_log_half_pos (hmem t ht).1
      have h2 : 0 < (r (g' t)).re := re_exp_log_half_pos (hmem t ht).2
      have h3 : st s ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
      have h4 := (convex_Ioi (0 : ℝ)) h1 h2 (sub_nonneg.2 h3.2) h3.1 (sub_add_cancel _ _)
      simpa using h4
    · simpa [hH, h] using (hmem t ht).1

/-- The plane without the ray of the first axis to the left of `-M` has relative homotopies. -/
theorem hasRelHomotopies_compl_ray (M : ℝ) :
    HasRelHomotopies {x : ℝ × ℝ | x.1 ≤ -M ∧ x.2 = 0}ᶜ := by
  have h := hasRelHomotopies_preimage hasRelHomotopies_slitPlane
    (e := fun x : ℝ × ℝ => Complex.equivRealProdCLM.symm (x.1 + M, x.2))
    (f := fun z => ((Complex.equivRealProdCLM z).1 - M, (Complex.equivRealProdCLM z).2))
    (Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop))
    (by fun_prop) (fun x => by simp) (fun y => by apply Complex.ext <;> simp)
  convert h using 1
  ext x
  simp [Complex.mem_slitPlane_iff]
  constructor
  · intro h
    by_cases h2 : x.2 = 0
    · left
      by_contra h3
      exact h (by linarith) h2
    · exact Or.inr h2
  · rintro (h | h) h1
    · intro _; linarith
    · exact h

variable [FiniteDimensional ℝ E]

/-- **Removing an attached arc.**  An arc is embedded on `[a, B]`, starts outside the open set `U`
and lies in `U` afterwards.  Removing its part on `[a, b]`, `b < B`, from `U` keeps relative
homotopies. -/
theorem HasRelHomotopies.diff_arc {U : Set E} (hU : HasRelHomotopies U) (hUo : IsOpen U)
    {c : ℝ → E} (hc : ContDiff ℝ ∞ c) {a b B : ℝ} (hab : a < b) (hbB : b < B)
    (hinj : InjOn c (Icc a B)) (hd : ∀ t ∈ Icc a B, deriv c t ≠ 0) (ha : c a ∉ U)
    (hcU : ∀ t ∈ Ioc a B, c t ∈ U) : HasRelHomotopies (U \ c '' Icc a b) := by
  intro g g' K F hg hg' hK hF hFK hmem heq
  classical
  obtain ⟨H₀, hH₀, h00, h01, hfix₀, hU₀⟩ :=
    hU g g' K F hg hg' hK hF hFK (fun t ht => ⟨(hmem t ht).1.1, (hmem t ht).2.1⟩) heq
  set st : ℝ → ℝ := Real.smoothTransition with hst
  set H : ℝ → ℝ → E := fun s t => H₀ (st s) t with hHdef
  have hH : ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 x.2 :=
    hH₀.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  -- the image of the homotopy avoids an initial piece of the arc
  set S := (fun x : ℝ × ℝ => H₀ x.1 x.2) '' (Icc (0 : ℝ) 1 ×ˢ K) with hS
  have hSc : IsCompact S := (isCompact_Icc.prod hK).image hH₀.continuous
  have hHS : ∀ s, ∀ t ∈ K, H s t ∈ S := fun s t ht => ⟨(st s, t), ⟨⟨Real.smoothTransition.nonneg s,
    Real.smoothTransition.le_one s⟩, ht⟩, rfl⟩
  have hSU : S ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hU₀ _ _ hx.2
  obtain ⟨ε, hε, hεS⟩ : ∃ ε ∈ Ioo a b, ∀ t ∈ Icc a ε, c t ∉ S := by
    have h : ∀ᶠ t in 𝓝 a, c t ∉ S :=
      hc.continuous.continuousAt.preimage_mem_nhds
        (hSc.isClosed.isOpen_compl.mem_nhds fun h => ha (hSU h))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨a + min δ (b - a) / 2, ⟨?_, ?_⟩, fun t ht => hball ?_⟩
    · have := lt_min hδ (sub_pos.2 hab); linarith
    · have := min_le_right δ (b - a); linarith
    · rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      have := min_le_left δ (b - a); linarith [ht.2]
  -- a neighbourhood of the arc that misses the two paths
  set W := U \ (g '' K ∪ g' '' K) with hW
  have hWo : IsOpen W :=
    hUo.sdiff ((hK.image hg.continuous).union (hK.image hg'.continuous)).isClosed
  have hmiss : ∀ t ∈ Icc a b, c t ∉ g '' K ∪ g' '' K := by
    rintro t ht (⟨u, hu, he⟩ | ⟨u, hu, he⟩)
    · exact (hmem u hu).1.2 ⟨t, ht, he.symm⟩
    · exact (hmem u hu).2.2 ⟨t, ht, he.symm⟩
  obtain ⟨b₁, hb₁, hb₁W⟩ : ∃ b₁ ∈ Ioo b B, ∀ t ∈ Ioc a b₁, c t ∈ W := by
    have h : ∀ᶠ t in 𝓝 b, c t ∈ W := hc.continuous.continuousAt.preimage_mem_nhds
      (hWo.mem_nhds ⟨hcU b ⟨hab, hbB.le⟩, hmiss b ⟨hab.le, le_rfl⟩⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
    refine ⟨b + min δ (B - b) / 2, ⟨?_, ?_⟩, fun t ht => ?_⟩
    · have := lt_min hδ (sub_pos.2 hbB); linarith
    · have := min_le_right δ (B - b); linarith
    · rcases le_or_gt t b with h' | h'
      · exact ⟨hcU t ⟨ht.1, h'.trans hbB.le⟩, hmiss t ⟨ht.1.le, h'⟩⟩
      · refine hball ?_
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have := min_le_left δ (B - b); linarith [ht.2]
  obtain ⟨θ, -, hθd, hθfix, hθb, -, hφ⟩ := ArcPush.exists_shrink (E := E) (A := a) (B := B)
    (a := (a + ε) / 2) (b := b₁) (m := ε) (e := b) (by linarith [hε.1]) (by linarith [hε.1])
    hε.2.le hb₁.1 hb₁.2
  obtain ⟨C, φ, hCW, hφi, hφc⟩ := hφ c W hc hinj hd hWo (by
    rintro _ ⟨t, ht, rfl⟩
    exact hb₁W t ⟨by linarith [ht.1, hε.1], ht.2⟩)
  set ψ : E → E := Function.invFun (φ 1) with hψ
  have hψs : ContDiff ℝ ∞ ψ := hφi.inverse.contDiff_apply 1
  have hφψ : ∀ x, φ 1 (ψ x) = x := Function.rightInverse_invFun (hφi.bijective 1).2
  have hψfix : ∀ x, x ∉ C → ψ x = x := hφi.inverse.eq_self 1
  have hψU : ∀ x ∈ S, ψ x ∈ U \ c '' Icc a b := by
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra h
      have h1 := hφi.eq_self 1 _ fun hC => h (hCW hC).1
      rw [hφψ] at h1
      exact h (h1 ▸ hSU hx)
    · rintro ⟨t, ht, he⟩
      have h1 := hφψ x
      rw [← he, hφc t ⟨ht.1, ht.2.trans hbB.le⟩] at h1
      refine hεS (θ t) ⟨?_, ?_⟩ (h1 ▸ hx)
      · rw [← hθfix a fun h => by linarith [h.1, hε.1]]
        exact (strictMono_of_deriv_pos hθd).monotone ht.1
      · rw [← hθb]
        exact (strictMono_of_deriv_pos hθd).monotone ht.2
  have hψg : ∀ t ∈ K, ψ (g t) = g t ∧ ψ (g' t) = g' t := fun t ht =>
    ⟨hψfix _ fun h => (hCW h).2 (Or.inl ⟨t, ht, rfl⟩),
      hψfix _ fun h => (hCW h).2 (Or.inr ⟨t, ht, rfl⟩)⟩
  set G : ℝ → ℝ → E := fun s t => if t ∈ interior K then ψ (H s t) else g t with hG
  have hGeq : ∀ x : ℝ × ℝ, x.2 ∈ interior K → x.2 ∉ F → ψ (H x.1 x.2) = g x.2 :=
    fun x hx hxF => by simp [hHdef, hfix₀ _ _ hxF, (hψg _ (interior_subset hx)).1]
  refine ⟨G, contDiff_piecewise isOpen_interior hF hFK (f := fun x => ψ (H x.1 x.2))
    (fun x _ => (hψs.comp hH).contDiffAt) hg hGeq (fun x hx => if_pos hx)
    (fun x hx => if_neg hx), fun t => ?_, fun t => ?_, fun s t ht => ?_, fun s t ht => ?_⟩
  · by_cases h : t ∈ interior K
    · simp [hG, h, hHdef, hst, Real.smoothTransition.zero_of_nonpos le_rfl, h00,
        (hψg t (interior_subset h)).1]
    · simp [hG, h]
  · by_cases h : t ∈ interior K
    · simp [hG, h, hHdef, hst, h01, (hψg t (interior_subset h)).2]
    · simp [hG, h, heq t fun hF' => h (hFK hF')]
  · by_cases h : t ∈ interior K
    · simpa [hG, h] using hGeq (s, t) h ht
    · simp [hG, h]
  · by_cases h : t ∈ interior K
    · simpa [hG, h] using hψU _ (hHS s t ht)
    · simpa [hG, h] using (hmem t ht).1

end ArcComplement
