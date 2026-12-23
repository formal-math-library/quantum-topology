import Canon.Other.Proofs.Lemmas.Analysis.PeriodicGluing
import Canon.Other.Proofs.Lemmas.Knot.Framing.RelativeTurns
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Framings with prescribed values on an arc

A framing of an embedded loop can be given any values transverse to the loop on an arc shorter
than a period, with any framing number. In the frame of a framing with that number and its
completion the prescribed field has coordinates that do not vanish on a neighbourhood of the arc;
a periodic parameter with values in the neighbourhood spreads them over the loop, and pulling this
parameter to a point deforms the spread field into the framing.

## Main results

* `Kirby.exists_periodic_eqOn_id`: a periodic function that is the identity on an arc.
* `Kirby.exists_framing_eqOn`: the framing.
-/

noncomputable section

open Real Set Function Canon
open scoped ContDiff Topology
open Canon.GaussIntegral

namespace Kirby

/-- On an arc shorter than a period some smooth periodic function with values near the arc is the
identity. -/
theorem exists_periodic_eqOn_id {lo hi δ : ℝ} (hle : lo ≤ hi) (hδ : 0 < δ)
    (hlen : hi - lo + 2 * δ < 1) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Periodic ρ 1 ∧ EqOn ρ id (Icc lo hi) ∧
      ∀ t, ρ t ∈ Icc (lo - δ) (hi + δ) := by
  set L := hi - lo + 2 * δ with hL
  set χ : ℝ → ℝ := fun s =>
    smoothTransition (2 * s / δ - 1) * smoothTransition (2 * (L - s) / δ - 1)
  set f : ℝ → ℝ := fun s => lo - δ + χ s * s
  have hχ0 : ∀ s, s ≤ δ / 2 ∨ L - δ / 2 ≤ s → χ s = 0 := by
    rintro s (h | h)
    · simp only [χ]
      rw [smoothTransition.zero_of_nonpos (by
        rw [sub_nonpos, div_le_one hδ]; linarith), zero_mul]
    · simp only [χ]
      rw [smoothTransition.zero_of_nonpos (x := 2 * (L - s) / δ - 1) (by
        rw [sub_nonpos, div_le_one hδ]; linarith), mul_zero]
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_const.add (ContDiff.mul ?_ contDiff_id)
    exact (smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const _).sub
      contDiff_const)).mul (smoothTransition.contDiff.comp (((contDiff_const.mul
        (contDiff_const.sub contDiff_id)).div_const _).sub contDiff_const))
  have hper : ∀ᶠ t in 𝓝 (0 : ℝ), f (t + 1) = f t := by
    filter_upwards [Ioo_mem_nhds (show -(δ / 2) < (0 : ℝ) by linarith)
      (show (0 : ℝ) < δ / 2 by linarith)] with t ⟨h0, h1⟩
    simp only [f]
    rw [hχ0 t (.inl h1.le), hχ0 (t + 1) (.inr (by linarith))]
    ring
  have hbound : ∀ s, f s ∈ Icc (lo - δ) (hi + δ) := fun s => by
    by_cases h : s ≤ δ / 2 ∨ L - δ / 2 ≤ s
    · simp only [f]
      rw [hχ0 s h, zero_mul, add_zero]
      constructor <;> linarith
    · rw [not_or, not_le, not_le] at h
      obtain ⟨h1, h2⟩ := h
      have c0 : 0 ≤ χ s := mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
      have c1 : χ s ≤ 1 := mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)
      have h3 : χ s * s ≤ s := mul_le_of_le_one_left (by linarith) c1
      have h4 : 0 ≤ χ s * s := mul_nonneg c0 (by linarith)
      simp only [f]
      constructor <;> linarith
  refine ⟨fun t => periodicContinuation one_pos f (t - (lo - δ)),
    (contDiff_periodicContinuation one_pos hf hper).comp (contDiff_id.sub contDiff_const),
    fun t => ?_, fun t ht => ?_, fun t => hbound _⟩
  · show periodicContinuation one_pos f (t + 1 - (lo - δ)) = _
    rw [show t + 1 - (lo - δ) = t - (lo - δ) + 1 by ring, periodicContinuation_periodic one_pos f]
  · obtain ⟨t0, t1⟩ := ht
    show periodicContinuation one_pos f (t - (lo - δ)) = t
    rw [periodicContinuation_eq one_pos f ⟨by linarith, by linarith⟩]
    simp only [f, χ]
    rw [smoothTransition.one_of_one_le (x := 2 * (t - (lo - δ)) / δ - 1) (by
        rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith),
      smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith)]
    ring

/-- Cramer's rule in a frame of space. -/
theorem eq_frame_combination {e A B : EuclideanSpace ℝ (Fin 3)} (h : triple e A B ≠ 0)
    (w : EuclideanSpace ℝ (Fin 3)) : w = (triple w A B / triple e A B) • e +
      (triple e w B / triple e A B) • A + (triple e A w / triple e A B) • B := by
  have h' : triple e A B • w = triple w A B • e + triple e w B • A + triple e A w • B := by
    ext k
    fin_cases k <;> simp [triple_def] <;> ring
  have h'' := congrArg (fun x => (triple e A B)⁻¹ • x) h'
  simpa [smul_add, smul_smul, h, inv_mul_eq_div] using h''

/-- Triple products of smooth fields are smooth. -/
theorem contDiff_triple {f g h : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun t => triple (f t) (g t) (h t) := by
  simp only [triple_def]
  have hf' := contDiff_euclidean.1 hf
  have hg' := contDiff_euclidean.1 hg
  have hh' := contDiff_euclidean.1 hh
  fun_prop

/-- A combination with coefficients not both zero of two vectors that complete a vector to a
positive frame is transverse to that vector. -/
theorem combination_ne_smul {e A B : EuclideanSpace ℝ (Fin 3)} (h : 0 < triple e A B) {α β : ℝ}
    (hαβ : (α, β) ≠ (0, 0)) (η c : ℝ) : α • A + β • B + η • e ≠ c • e := fun h' => by
  have e1 := congrArg (fun x => triple e x B) h'
  have e2 := congrArg (fun x => triple e A x) h'
  have r1 : triple e (α • A + β • B + η • e) B = α * triple e A B := by simp [triple_def]; ring
  have r2 : triple e A (α • A + β • B + η • e) = β * triple e A B := by simp [triple_def]; ring
  have s1 : triple e (c • e) B = 0 := by simp [triple_def]; ring
  have s2 : triple e A (c • e) = 0 := by simp [triple_def]; ring
  simp only [r1, r2, s1, s2, mul_eq_zero, h.ne', or_false] at e1 e2
  exact hαβ (Prod.ext e1 e2)

/-- A combination of a framing and a completion with constant coefficients, not both zero, is
homotopic to the framing. -/
theorem areFramingsHomotopic_combination {γ A B : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hA : IsFraming γ A) (hB : ContDiff ℝ ∞ B) (hBp : Periodic B 1)
    (hpos : ∀ t, 0 < triple (deriv γ t) (A t) (B t)) {a b : ℝ} (hab : (a, b) ≠ (0, 0)) :
    AreFramingsHomotopic γ (fun t => a • A t + b • B t) A := by
  obtain ⟨R, θ, hR, ha, hb⟩ : ∃ R θ : ℝ, 0 < R ∧ a = R * cos θ ∧ b = R * sin θ :=
    ⟨‖(⟨a, b⟩ : ℂ)‖, Complex.arg ⟨a, b⟩, norm_pos_iff.2 fun h =>
      hab (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)),
      (Complex.norm_mul_cos_arg (⟨a, b⟩ : ℂ)).symm, (Complex.norm_mul_sin_arg (⟨a, b⟩ : ℂ)).symm⟩
  have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => smoothTransition x.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  let k : ℝ → ℝ := fun u => (1 - smoothTransition u) * R + smoothTransition u
  let φ : ℝ → ℝ := fun u => (1 - smoothTransition u) * θ
  have hk : ContDiff ℝ ∞ fun x : ℝ × ℝ => k x.1 :=
    ((contDiff_const.sub hσ).mul contDiff_const).add hσ
  have hφ : ContDiff ℝ ∞ fun x : ℝ × ℝ => φ x.1 := (contDiff_const.sub hσ).mul contDiff_const
  have hG : ContDiff ℝ ∞ (uncurry fun u t => (k u * cos (φ u)) • A t + (k u * sin (φ u)) • B t) :=
    ((hk.mul hφ.cos).smul (hA.smooth.comp contDiff_snd)).add
      ((hk.mul hφ.sin).smul (hB.comp contDiff_snd))
  have hGf : ∀ u, IsFraming γ fun t => (k u * cos (φ u)) • A t + (k u * sin (φ u)) • B t :=
      fun u => by
    refine ⟨(hA.smooth.const_smul _).add (hB.const_smul _), fun t => ?_, fun t c => ?_⟩
    · simp only [hA.periodic t, hBp t]
    have hpos' : 0 < k u := by
      rcases (smoothTransition.le_one u).eq_or_lt with h | h
      · simp [k, h]
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hR) (smoothTransition.nonneg u)
    have := combination_ne_smul (hpos t) (α := k u * cos (φ u)) (β := k u * sin (φ u)) (fun h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have := sin_sq_add_cos_sq (φ u)
      simp only [mul_eq_zero, hpos'.ne', false_or] at h1 h2
      rw [h1, h2] at this
      norm_num at this) 0 c
    simpa using this
  have e0 : (fun t => (k 0 * cos (φ 0)) • A t + (k 0 * sin (φ 0)) • B t) =
      fun t => a • A t + b • B t := by
    funext t
    simp [k, φ, smoothTransition.zero, ha, hb]
  have e1 : (fun t => (k 1 * cos (φ 1)) • A t + (k 1 * sin (φ 1)) • B t) = A := by
    funext t
    simp [k, φ, smoothTransition.one]
  exact ⟨_, hG, hGf, e0, e1⟩

/-- **A framing with prescribed values on an arc and a prescribed number.** An embedded loop has,
for each field transverse to it on an arc shorter than a period and each integer, a framing that is
the field on the arc and has that integer as its framing number. -/
theorem exists_framing_eqOn {γ W : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hγp : Periodic γ 1) (hreg : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) (hW : ContDiff ℝ ∞ W) {lo hi : ℝ}
    (hlen : hi < lo + 1) (hind : ∀ t ∈ Icc lo hi, LinearIndependent ℝ ![deriv γ t, W t]) (z : ℤ) :
    ∃ v, IsFraming γ v ∧ EqOn v W (Icc lo hi) ∧ HasPushOffLinking γ v z := by
  -- a framing with the number
  let K : Canon.Link :=
    { numComponents := 1
      curve := fun _ => γ
      smooth := fun _ => hγ
      periodic := fun _ => hγp
      deriv_ne_zero := fun _ => hreg
      eq_imp := fun i j s t h => ⟨Subsingleton.elim i j, hinj s t h⟩ }
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply K fun _ => z
  have hv0 : HasPushOffLinking γ (v (0 : Fin 1)) z := by
    have h := SpatialFramedLink.hasPushOffLinking_framingNumber ⟨K, v, hv⟩ (0 : Fin 1)
    rwa [hn] at h
  set A := v (0 : Fin 1)
  have hA : IsFraming γ A := hv (0 : Fin 1)
  rcases lt_or_ge hi lo with hlt | hle
  · exact ⟨A, hA, fun t ht => absurd (ht.1.trans ht.2) hlt.not_ge, hv0⟩
  -- its completion and the coordinates of the field
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hdp : Periodic (deriv γ) 1 := fun t => by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext hγp)
  set B : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => frameCompletion (deriv γ t) (A t) with hBdef
  have hB : ContDiff ℝ ∞ B := contDiff_frameCompletion hd hA.smooth
  have hBp : Periodic B 1 := fun t => by simp only [hBdef, hdp t, hA.periodic t]
  set τ : ℝ → ℝ := fun t => triple (deriv γ t) (A t) (B t) with hτdef
  have hτ : ∀ t, 0 < τ t := fun t =>
    triple_frameCompletion_pos (hreg t) (hA.ne_smul_deriv t)
  set a : ℝ → ℝ := fun t => triple (W t) (A t) (B t) / τ t
  set p : ℝ → ℝ := fun t => triple (deriv γ t) (W t) (B t) / τ t
  set q : ℝ → ℝ := fun t => triple (deriv γ t) (A t) (W t) / τ t
  have hτc : ContDiff ℝ ∞ τ := contDiff_triple hd hA.smooth hB
  have ha : ContDiff ℝ ∞ a := (contDiff_triple hW hA.smooth hB).div hτc fun t => (hτ t).ne'
  have hp : ContDiff ℝ ∞ p := (contDiff_triple hd hW hB).div hτc fun t => (hτ t).ne'
  have hq : ContDiff ℝ ∞ q := (contDiff_triple hd hA.smooth hW).div hτc fun t => (hτ t).ne'
  have hdecomp : ∀ t, W t = a t • deriv γ t + p t • A t + q t • B t := fun t =>
    eq_frame_combination (hτ t).ne' (W t)
  -- the coordinates do not vanish near the arc
  have hU : IsOpen {t | (p t, q t) ≠ (0, 0)} :=
    isOpen_ne.preimage (hp.continuous.prodMk hq.continuous)
  obtain ⟨ε, hε, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hU fun t ht h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine (LinearIndependent.pair_iff.1 (hind t ht) (a t) (-1) ?_).2 |> fun h => by norm_num at h
    rw [hdecomp t]
    simp only at h1 h2
    rw [h1, h2]
    module
  obtain ⟨δ, hδ, hδε, hlen'⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ hi - lo + 2 * δ < 1 :=
    ⟨min ε ((lo + 1 - hi) / 4), lt_min hε (by linarith), min_le_left _ _,
      by linarith [min_le_right ε ((lo + 1 - hi) / 4)]⟩
  have hnz : ∀ t ∈ Icc (lo - δ) (hi + δ), (p t, q t) ≠ (0, 0) := fun t ht => by
    refine hsub ?_
    rcases lt_or_ge t lo with h | h
    · exact Metric.mem_cthickening_of_dist_le t lo ε _ (left_mem_Icc.2 hle)
        (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [ht.1])
    rcases le_or_gt t hi with h' | h'
    · exact Metric.self_subset_cthickening _ ⟨h, h'⟩
    · exact Metric.mem_cthickening_of_dist_le t hi ε _ (right_mem_Icc.2 hle)
        (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [ht.2])
  obtain ⟨ρ, hρ, hρp, hρid, hρmem⟩ := exists_periodic_eqOn_id hle hδ hlen'
  -- the spread field and its deformation
  set σ := smoothTransition
  have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => σ x.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  set r : ℝ → ℝ → ℝ := fun u t => (1 - σ u) * ρ t + σ u * lo
  have hr : ContDiff ℝ ∞ (uncurry r) :=
    ((contDiff_const.sub hσ).mul (hρ.comp contDiff_snd)).add (hσ.mul contDiff_const)
  have hrmem : ∀ u t, r u t ∈ Icc (lo - δ) (hi + δ) := fun u t =>
    convex_Icc (lo - δ) (hi + δ) (hρmem t) ⟨by linarith, by linarith⟩
      (sub_nonneg.2 (smoothTransition.le_one u)) (smoothTransition.nonneg u) (by ring)
  set F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t =>
    p (r u t) • A t + q (r u t) • B t + ((1 - σ u) * a (r u t)) • deriv γ t
  have hF : ContDiff ℝ ∞ (uncurry F) :=
    (((hp.comp hr).smul (hA.smooth.comp contDiff_snd)).add
      ((hq.comp hr).smul (hB.comp contDiff_snd))).add
      (((contDiff_const.sub hσ).mul (ha.comp hr)).smul (hd.comp contDiff_snd))
  have hFu : ∀ u, ContDiff ℝ ∞ fun t => uncurry F (u, t) := fun u =>
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hFf : ∀ u, IsFraming γ (F u) := fun u =>
    ⟨hFu u, fun t => by
      simp only [F, r, hρp t, hA.periodic t, hBp t, hdp t],
      fun t c => combination_ne_smul (hτ t) (hnz _ (hrmem u t)) _ c⟩
  have hvW : EqOn (F 0) W (Icc lo hi) := fun t ht => by
    simp only [F, r, σ, smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero, hρid ht,
      id_eq]
    rw [hdecomp t]
    abel
  have h1 : F 1 = fun t => p lo • A t + q lo • B t := funext fun t => by
    simp [F, r, σ, smoothTransition.one]
  have hF01 : AreFramingsHomotopic γ (F 0) (F 1) := ⟨F, hF, hFf, rfl, rfl⟩
  rw [h1] at hF01
  have hhom : AreFramingsHomotopic γ (F 0) A := hF01.trans
    (areFramingsHomotopic_combination hA hB hBp hτ (hnz lo ⟨by linarith, by linarith⟩))
  obtain ⟨H, hH, hHf, hH0, hH1⟩ := hhom.symm
  have hlink := HasPushOffLinking.of_family (Γ := fun _ => γ) (W := H) (hγ.comp contDiff_snd) hH
    (fun _ => hγp) (fun _ => hinj) (fun _ => hreg) hHf (k := z) (by rw [hH0]; exact hv0)
  rw [hH1] at hlink
  exact ⟨F 0, hFf 0, hvW, hlink⟩

end Kirby

end
