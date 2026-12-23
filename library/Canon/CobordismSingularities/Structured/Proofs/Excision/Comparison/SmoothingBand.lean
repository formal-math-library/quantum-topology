import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.DoublePoints

/-!
# The inverses of the feet in the bands of a smoothing of doubles

The inverse of a foot uses the coordinates of its stratum and takes tangent vectors of the double
to tangent vectors of the smoothed one, over which they lie.  At a point of a double whose radial
coordinate is less than a sixteenth of the width it keeps this coordinate, commutes with the
translations along it and lies over the inverse of the deeper stratum, and so do its derivatives.
So it keeps the orthant and commutes with the signs of the radial coordinates.

## Main results

* `IsDoubleSmoothing.footInverse_band`: points and derivatives in a band.
* `IsDoubleSmoothing.footInverse_radial_nonneg`: the orthant is kept.
* `IsDoubleSmoothing.footInverse_signFlip`: the symmetries.
* `IsDoubleSmoothing.fibreDeriv_footInverse`: the derivatives on tangent vectors.
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (chartBox isOpen_chartBox foldSigns)
open CobordismSingularities.Generic (InLevel signFlip IsRadialSigns)
open CobordismSingularities.StrataSmoothing (StrataCoords foot IsFootFamily IsFootInverse overBase
  radialIndex mem_span_tangentConeAt_of_map)
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Structured.Excision.IsDoubleSmoothing

variable {n k m l M : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ}
  {hk : k ≤ M} {v : ExtSimplex l → ConfigMember X m K}
  {G : ParamFamily n n m K (ExtSimplex l)} {H : Set (Fin l → ℝ)} {δ : C((Fin l → ℝ), ℝ)}
  {ω : (Fin n → ℝ) × (Fin l → ℝ) → ℝ} {Γ : Set ((Fin l → ℝ) → Fin l → ℝ)}
  {g : Fin (k + 1) → ((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) → (Fin M → ℝ) × (Fin n → ℝ)}
  {W : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ))}
  {Z : Fin (k + 1) → Set (((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I))}
  (h : IsDoubleSmoothing hk v G H δ ω Γ g W Z)
  {F : Fin (k + 1) → ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) →
    (Fin M → ℝ) × (Fin n → ℝ)}
  (hF : ∀ j, IsFootInverse (g j) (W j) (Z j) (F j))
include h hF

variable {i : Fin k} {j : Fin (k + 1)} {a : Fin l → ℝ} {t : I}
  {e x : (Fin M → ℝ) × (Fin n → ℝ)}

omit hF in
/-- The points of a double are in the domain of its foot. -/
theorem mem_overBase (hx : (x, a) ∈ doubleSet (M := M) v (j : ℕ)) :
    (x, (a, t)) ∈ overBase (W j) :=
  (h.feet j).subset hx

/-- The foot of the inverse at a point of a double is the point. -/
theorem foot_footInverse (hx : (x, a) ∈ doubleSet (M := M) v (j : ℕ)) :
    foot (g j) (F j (x, (a, t)), (a, t)) = x :=
  ((hF j).foot_eq _ (h.mem_overBase hx)).trans ((h.feet j).foot_eq_self hx)

/-- The inverse at a point of a double is near it. -/
theorem dist_footInverse_lt (hx : (x, a) ∈ doubleSet (M := M) v (j : ℕ)) :
    dist (F j (x, (a, t))) x < min 1 (ω (x.2, a) / 64) := by
  have h' := h.dist_lt j _ ((hF j).mem _ (h.mem_overBase (t := t) hx))
  rw [h.foot_footInverse hF hx] at h'
  exact h'

/-- The inverse uses the coordinates of its stratum, and so does its derivative. -/
theorem footInverse_support {q : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I)}
    (hq : q ∈ overBase (W j)) : (configCoords n hk).proj j (F j q) = F j q ∧
      ∀ w, (configCoords n hk).proj j (fibreDeriv (F j) q w) = fibreDeriv (F j) q w := by
  refine ⟨h.zeros.support j _ ((hF j).mem q hq), fun w ↦ ?_⟩
  have hd : HasFDerivAt (fun y ↦ F j (y, q.2)) (fibreDeriv (F j) q) q.1 :=
    (hF j).smooth.hasFDerivAt hq
  have he : (fun y ↦ (configCoords n hk).proj j (F j (y, q.2))) =ᶠ[𝓝 q.1]
      fun y ↦ F j (y, q.2) := by
    filter_upwards [((StrataSmoothing.isOpen_overBase (h.feet j).isOpen).preimage
      (Continuous.prodMk_left q.2)).mem_nhds hq] with y hy
    exact h.zeros.support j _ ((hF j).mem _ hy)
  exact DFunLike.congr_fun
    ((he.hasFDerivAt_iff.1 (((configCoords n hk).proj j).hasFDerivAt.comp q.1 hd)).unique hd) w

/-- Near a band the inverse keeps the radial coordinate and commutes with the translations along
it and with the projection. -/
theorem footInverse_near_band (hij : j ≤ i.castSucc) (he : (e, a) ∈ W j) {c : ℝ}
    (hb : |(configCoords n hk).radial i e| < c) (hcq : c ≤ ω (e.2, a))
    (hcf : 8 * c ≤ ω ((foot (g j) (e, (a, t))).2, a)) :
    (configCoords n hk).radial i (F j (e, (a, t))) = (configCoords n hk).radial i e ∧
      (∀ b, |(configCoords n hk).radial i e + b| < c →
        (e + b • (configCoords n hk).dir i, a) ∈ W j →
        F j (e + b • (configCoords n hk).dir i, (a, t)) =
          F j (e, (a, t)) + b • (configCoords n hk).dir i) ∧
      (((configCoords n hk).proj i.succ e, a) ∈ W i.succ →
        F i.succ ((configCoords n hk).proj i.succ e, (a, t)) =
          (configCoords n hk).proj i.succ (F j (e, (a, t)))) := by
  set q : ((Fin M → ℝ) × (Fin n → ℝ)) × ((Fin l → ℝ) × I) := (e, (a, t))
  have hc : 0 < c := (abs_nonneg _).trans_lt hb
  have hmem : ∀ j, ∀ z ∈ Z j, (z.1, z.2.1) ∈ W j := fun j ↦ (h.feet j).mem
  have hwz : ∀ z ∈ Z j, z.2.1 = a → foot (g j) z = foot (g j) q →
      4 * c < ω (z.1.2, z.2.1) := fun z hz hza hzf ↦ by
    have := h.width_near j z hz
    rw [hzf, hza] at this
    rw [hza]
    linarith
  have hcw : ∀ z ∈ Z j, z.2.1 = a → foot (g j) z = foot (g j) q → c ≤ ω (z.1.2, z.2.1) :=
    fun z hz hza hzf ↦ by linarith [hwz z hz hza hzf]
  have hG := hwz (F j q, q.2) ((hF j).mem q he) rfl ((hF j).foot_eq q he)
  have hb' : |(configCoords n hk).radial i e| < ω ((F j q).2, a) / 4 := by linarith
  have hS₀ := (h.feet j).mem_zero_iff
  have hr := h.defect.footInverse_radial hF hmem hS₀ hij (q := q) he hb hcq hcw
  refine ⟨hr, fun b hb₁ hW ↦ ?_, fun hW ↦
    h.defect.footInverse_proj hF h.zeros hmem hS₀ hij (q := q) he hb hcq hcw hb' hW⟩
  have hsl : ∀ y, (configCoords n hk).radial i y = (configCoords n hk).radial i e →
      (configCoords n hk).slide i ((configCoords n hk).radial i e + b) y =
        y + b • (configCoords n hk).dir i := fun y hy ↦ by
    rw [StrataCoords.slide, hy, add_sub_cancel_left]
  have := h.defect.footInverse_slide hF h.zeros hmem hS₀ hij (q := q) he hb hcq hcw hb'
    (a := (configCoords n hk).radial i e + b) hb₁ (by linarith)
    (by rw [hsl e rfl]; exact hW)
  rwa [hsl e rfl, hsl _ hr] at this

/-- **The inverse in a band.** At a point of a double with radial coordinate below a sixteenth of
the width: the point, the translates and the derivatives. -/
theorem footInverse_band (hij : j ≤ i.castSucc) (hx : (x, a) ∈ doubleSet (M := M) v (j : ℕ))
    (hb : |(configCoords n hk).radial i x| < ω (x.2, a) / 16) :
    ((configCoords n hk).radial i (F j (x, (a, t))) = (configCoords n hk).radial i x ∧
      F i.succ ((configCoords n hk).proj i.succ x, (a, t)) =
        (configCoords n hk).proj i.succ (F j (x, (a, t)))) ∧
    ((∀ w, (configCoords n hk).radial i (fibreDeriv (F j) (x, (a, t)) w) =
        (configCoords n hk).radial i w) ∧
      (∀ w, (configCoords n hk).proj i.succ (fibreDeriv (F j) (x, (a, t)) w) =
        fibreDeriv (F i.succ) ((configCoords n hk).proj i.succ x, (a, t))
          ((configCoords n hk).proj i.succ w)) ∧
      fibreDeriv (F j) (x, (a, t)) ((configCoords n hk).dir i) = (configCoords n hk).dir i) ∧
    ∀ b, |(configCoords n hk).radial i x + b| < ω (x.2, a) / 16 →
      (x + b • (configCoords n hk).dir i, a) ∈ doubleSet (M := M) v (j : ℕ) ∧
      F j (x + b • (configCoords n hk).dir i, (a, t)) =
        F j (x, (a, t)) + b • (configCoords n hk).dir i ∧
      fibreDeriv (F j) (x + b • (configCoords n hk).dir i, (a, t)) =
        fibreDeriv (F j) (x, (a, t)) := by
  set c := ω (x.2, a) / 16 with hc
  set B := configCoords n hk
  have hdom : (x.2, a) ∈ chartBox G.grid := h.strata.dom j _ hx
  have hω := h.width_pos _ hdom
  have hbω : |B.radial i x| < ω (x.2, a) := by linarith
  have hpx : (B.proj i.succ x, a) ∈ doubleSet (M := M) v (i.succ : ℕ) :=
    h.strata.proj_mem i j hij (x, a) hx hbω
  have hxW : (x, a) ∈ W j := (h.feet j).subset hx
  have hfx : foot (g j) (x, (a, t)) = x := (h.feet j).foot_eq_self hx
  have hfc : ContinuousAt (fun e ↦ foot (g j) (e, (a, t))) x :=
    ((h.feet j).hasFDerivAt_foot (q := (x, (a, t))) hxW).continuousAt
  have hωc : ContinuousAt ω (x.2, a) :=
    h.continuousOn_width.continuousAt ((isOpen_chartBox G.grid).mem_nhds hdom)
  have hev : ∀ᶠ e in 𝓝 x, (e, a) ∈ W j ∧ (B.proj i.succ e, a) ∈ W i.succ ∧
      |B.radial i e| < c ∧ c ≤ ω (e.2, a) ∧ 8 * c ≤ ω ((foot (g j) (e, (a, t))).2, a) := by
    refine ((((h.defect.isOpen j).preimage (Continuous.prodMk_left a)).eventually_mem hxW).and
      ((((h.defect.isOpen i.succ).preimage ((B.proj i.succ).continuous.prodMk
        continuous_const)).eventually_mem ((h.feet i.succ).subset hpx)).and
      (((B.radial i).continuous.abs.continuousAt.eventually_lt continuousAt_const hb).and
      (?_))))
    have h₁ : ContinuousAt (fun e : (Fin M → ℝ) × (Fin n → ℝ) ↦ ω (e.2, a)) x :=
      hωc.comp (f := fun e : (Fin M → ℝ) × (Fin n → ℝ) ↦ (e.2, a))
        (continuousAt_snd.prodMk continuousAt_const)
    have h₂ : ContinuousAt (fun e ↦ ω ((foot (g j) (e, (a, t))).2, a)) x := by
      refine ContinuousAt.comp (f := fun e ↦ ((foot (g j) (e, (a, t))).2, a)) ?_
        (hfc.snd.prodMk continuousAt_const)
      rwa [hfx]
    refine ((h₁.eventually_const_lt (by linarith : c < ω (x.2, a))).and
      (h₂.eventually_const_lt (u := 8 * c) (by simp only [hfx]; linarith))).mono
        fun e he ↦ ⟨he.1.le, he.2.le⟩
  have hnear : ∀ᶠ e in 𝓝 x, B.radial i (F j (e, (a, t))) = B.radial i e ∧
      F i.succ (B.proj i.succ e, (a, t)) = B.proj i.succ (F j (e, (a, t))) := by
    filter_upwards [hev] with e he
    have := h.footInverse_near_band hF hij he.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2
    exact ⟨this.1, this.2.2 he.2.1⟩
  have hd : HasFDerivAt (fun e ↦ F j (e, (a, t))) (fibreDeriv (F j) (x, (a, t))) x :=
    (hF j).smooth.hasFDerivAt (q := (x, (a, t))) hxW
  have hrad : ∀ w, B.radial i (fibreDeriv (F j) (x, (a, t)) w) = B.radial i w := fun w ↦ by
    have he : (fun e ↦ B.radial i (F j (e, (a, t)))) =ᶠ[𝓝 x] B.radial i :=
      hnear.mono fun e he ↦ he.1
    exact DFunLike.congr_fun ((he.hasFDerivAt_iff.1
      ((B.radial i).hasFDerivAt.comp x hd)).unique (B.radial i).hasFDerivAt) w
  have hproj : ∀ w, B.proj i.succ (fibreDeriv (F j) (x, (a, t)) w) =
      fibreDeriv (F i.succ) (B.proj i.succ x, (a, t)) (B.proj i.succ w) := fun w ↦ by
    have he : (fun e ↦ B.proj i.succ (F j (e, (a, t)))) =ᶠ[𝓝 x]
        fun e ↦ F i.succ (B.proj i.succ e, (a, t)) := hnear.mono fun e he ↦ he.2.symm
    have h₁ : HasFDerivAt (fun e ↦ F i.succ (B.proj i.succ e, (a, t)))
        ((fibreDeriv (F i.succ) (B.proj i.succ x, (a, t))).comp (B.proj i.succ)) x :=
      HasFDerivAt.comp (g := fun e ↦ F i.succ (e, (a, t))) x
        ((hF i.succ).smooth.hasFDerivAt (q := (B.proj i.succ x, (a, t)))
          ((h.feet i.succ).subset hpx)) (B.proj i.succ).hasFDerivAt
    exact DFunLike.congr_fun
      ((he.hasFDerivAt_iff.1 ((B.proj i.succ).hasFDerivAt.comp x hd)).unique h₁) w
  have htr : ∀ b, |B.radial i x + b| < c →
      (x + b • B.dir i, a) ∈ doubleSet (M := M) v (j : ℕ) ∧
      ∀ᶠ e in 𝓝 x, F j (e + b • B.dir i, (a, t)) = F j (e, (a, t)) + b • B.dir i := fun b hb' ↦ by
    have hS : (x + b • B.dir i, a) ∈ doubleSet (M := M) v (j : ℕ) := by
      have := h.strata.slide_mem i j hij (x, a) hx hbω (B.radial i x + b)
        (by show _ < ω (x.2, a); linarith)
      rwa [StrataCoords.slide, add_sub_cancel_left] at this
    refine ⟨hS, ?_⟩
    have hcont : ContinuousAt (fun e ↦ (e + b • B.dir i, a)) x :=
      ((continuous_id.add continuous_const).prodMk continuous_const).continuousAt
    filter_upwards [hev, hcont.preimage_mem_nhds
        ((h.defect.isOpen j).mem_nhds ((h.feet j).subset hS)),
      (((B.radial i).continuous.add continuous_const).abs.continuousAt).eventually_lt
        continuousAt_const hb'] with e he heW heb
    exact (h.footInverse_near_band hF hij he.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2).2.1 b heb heW
  have hDb : ∀ b, |B.radial i x + b| < c →
      fibreDeriv (F j) (x + b • B.dir i, (a, t)) = fibreDeriv (F j) (x, (a, t)) := fun b hb' ↦ by
    obtain ⟨hS, he⟩ := htr b hb'
    have h₁ : HasFDerivAt (fun e ↦ F j (e + b • B.dir i, (a, t)))
        ((fibreDeriv (F j) (x + b • B.dir i, (a, t))).comp (ContinuousLinearMap.id ℝ _)) x :=
      HasFDerivAt.comp (g := fun e ↦ F j (e, (a, t))) x
        ((hF j).smooth.hasFDerivAt (q := (x + b • B.dir i, (a, t))) ((h.feet j).subset hS))
        ((hasFDerivAt_id x).add_const _)
    rw [ContinuousLinearMap.comp_id] at h₁
    exact h₁.unique ((hd.add_const _).congr_of_eventuallyEq he)
  refine ⟨hnear.self_of_nhds, ⟨hrad, hproj, ?_⟩, fun b hb' ↦
    ⟨(htr b hb').1, (htr b hb').2.self_of_nhds, hDb b hb'⟩⟩
  -- along the radial line the inverse is a translation
  have hline : HasFDerivAt (fun b : ℝ ↦ x + b • B.dir i)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (B.dir i)) 0 :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (B.dir i)).hasFDerivAt.const_add x
  have h₁ : HasFDerivAt (fun b : ℝ ↦ F j (x + b • B.dir i, (a, t)))
      ((fibreDeriv (F j) (x, (a, t))).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (B.dir i))) 0 :=
    HasFDerivAt.comp (g := fun e ↦ F j (e, (a, t))) 0 (by simpa using hd) hline
  have h₂ : HasFDerivAt (fun b : ℝ ↦ F j (x, (a, t)) + b • B.dir i)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (B.dir i)) 0 :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (B.dir i)).hasFDerivAt.const_add _
  have he : (fun b : ℝ ↦ F j (x + b • B.dir i, (a, t))) =ᶠ[𝓝 0]
      fun b ↦ F j (x, (a, t)) + b • B.dir i := by
    filter_upwards [(((continuous_const (y := B.radial i x)).add continuous_id).abs.tendsto' (0 : ℝ)
      |B.radial i x| (by simp)).eventually_lt_const hb] with b hb'
    exact (htr b hb').2.self_of_nhds
  simpa using DFunLike.congr_fun ((he.hasFDerivAt_iff.1 h₁).unique h₂) 1

/-- A nonnegative radial coordinate stays nonnegative, and stays above the bounds below a
thirty-second of the width. -/
theorem footInverse_radial_nonneg (hij : j ≤ i.castSucc)
    (hx : (x, a) ∈ doubleSet (M := M) v (j : ℕ))
    (h0 : 0 ≤ (configCoords n hk).radial i x) :
    0 ≤ (configCoords n hk).radial i (F j (x, (a, t))) ∧
      ∀ b ≤ ω (x.2, a) / 32, b ≤ (configCoords n hk).radial i x →
        b ≤ (configCoords n hk).radial i (F j (x, (a, t))) := by
  rcases lt_or_ge |(configCoords n hk).radial i x| (ω (x.2, a) / 16) with hb | hb
  · rw [(h.footInverse_band hF hij hx hb (t := t)).1.1]
    exact ⟨h0, fun b _ hb' ↦ hb'⟩
  · have hω := h.width_pos _ (h.strata.dom j _ hx)
    have hd : |(F j (x, (a, t))).1 (radialIndex hk i) - x.1 (radialIndex hk i)| <
        ω (x.2, a) / 64 := by
      rw [← Real.dist_eq]
      exact ((dist_le_pi_dist _ _ (radialIndex hk i)).trans (le_max_left _ _)).trans_lt
        ((h.dist_footInverse_lt hF hx (t := t)).trans_le (min_le_right _ _))
    simp only [configCoords_radial] at h0 hb ⊢
    rw [abs_of_nonneg h0] at hb
    rw [abs_lt] at hd
    exact ⟨by linarith, fun b hb₁ _ ↦ by linarith⟩

/-- **Symmetry.** The inverse commutes with the signs of radial coordinates. -/
theorem footInverse_signFlip (hv : IsConfigFamily v) (hkn : k ≤ n) {sg : Fin M → ℝ}
    (hsg : IsRadialSigns k sg) (hx : (x, a) ∈ doubleSet (M := M) v (j : ℕ)) :
    F j (signFlip n sg x, (a, t)) = signFlip n sg (F j (x, (a, t))) := by
  suffices key : ∀ N : ℕ, ∀ sg : Fin M → ℝ, IsRadialSigns k sg →
      ((Finset.univ : Finset (Fin M)).filter fun p ↦ sg p ≠ 1).card ≤ N →
      F j (signFlip n sg x, (a, t)) = signFlip n sg (F j (x, (a, t))) from
    key _ sg hsg le_rfl
  intro N
  induction N with
  | zero =>
    intro sg _ hcard
    have h1 : sg = 1 := funext fun p ↦ by
      by_contra hp
      exact absurd hcard (not_le.2 (Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨by simp, hp⟩⟩))
    have h2 : ∀ y : (Fin M → ℝ) × (Fin n → ℝ), signFlip n (1 : Fin M → ℝ) y = y := fun y ↦
      Prod.ext (funext fun p ↦ by simp [Generic.signFlip_fst]) rfl
    rw [h1, h2, h2]
  | succ N ih =>
    intro sg hsg hcard
    by_cases hall : ∀ p, sg p = 1
    · exact ih sg hsg (by simp [hall])
    push Not at hall
    obtain ⟨p, hp⟩ := hall
    have hpk : (p : ℕ) < k := not_le.1 fun hle ↦ hp ((hsg p).2 hle)
    have hneg : sg p = -1 := ((hsg p).1).resolve_left hp
    set sg' := Function.update sg p 1
    have hsg' : IsRadialSigns k sg' := fun q ↦ by
      rcases eq_or_ne q p with rfl | hq
      · simp [sg']
      · simpa [sg', hq] using hsg q
    have hcard' : ((Finset.univ : Finset (Fin M)).filter fun q ↦ sg' q ≠ 1).card ≤ N := by
      have : ((Finset.univ : Finset (Fin M)).filter fun q ↦ sg' q ≠ 1) =
          (((Finset.univ : Finset (Fin M)).filter fun q ↦ sg q ≠ 1).erase p) := by
        ext q
        rcases eq_or_ne q p with rfl | hq <;> simp [sg', *]
      rw [this, Finset.card_erase_of_mem (a := p) (by simp [hp])]
      omega
    have hx' : (signFlip n sg' x, a) ∈ doubleSet (M := M) v (j : ℕ) :=
      hv.signFlip_mem_doubleSet hkn hx hsg'
    have hxsg : (signFlip n sg x, a) ∈ doubleSet (M := M) v (j : ℕ) :=
      hv.signFlip_mem_doubleSet hkn hx hsg
    let ii : Fin k := ⟨k - 1 - p, by omega⟩
    have hidx : radialIndex hk ii = p := Fin.ext (show k - ((ii : ℕ) + 1) = p by
      show k - (k - 1 - (p : ℕ) + 1) = p
      omega)
    have hflip : ∀ y, signFlip n sg y = (configCoords n hk).flip ii (signFlip n sg' y) := fun y ↦ by
      rw [configCoords_flip, hidx]
      refine Prod.ext (funext fun q ↦ ?_) rfl
      simp only [Generic.signFlip_fst]
      rcases eq_or_ne q p with rfl | hq <;> simp [sg', *]
    by_cases hjp : j ≤ ii.castSucc
    · rw [hflip, hflip, ← ih sg' hsg' hcard']
      exact h.defect.footInverse_flip hF h.zeros (fun j ↦ (h.feet j).mem) hjp
        (q := (signFlip n sg' x, (a, t))) (h.mem_overBase hx')
        (by rw [← hflip]; exact h.mem_overBase hxsg)
    · have hnot : ¬ InLevel k j p := by
        rw [← CobordismSingularities.Excision.mem_stratumCoords_iff_inLevel, ← hidx]
        intro hmem
        refine hjp (Fin.le_def.2 ?_)
        show (j : ℕ) ≤ k - 1 - (p : ℕ)
        simp only [CobordismSingularities.stratumCoords, mem_ofPred_eq, hidx] at hmem
        omega
      have hsame : ∀ y : (Fin M → ℝ) × (Fin n → ℝ), y.1 p = 0 →
          signFlip n sg y = signFlip n sg' y := fun y hy ↦ by
        refine Prod.ext (funext fun q ↦ ?_) rfl
        simp only [Generic.signFlip_fst]
        rcases eq_or_ne q p with rfl | hq
        · simp [hy]
        · simp [sg', hq]
      have hFp : (F j (x, (a, t))).1 p = 0 := by
        rw [← (h.footInverse_support hF (h.mem_overBase (t := t) hx)).1, configCoords_proj,
          Generic.levelProj_fst, if_neg hnot]
      rw [hsame x (hv.support_doubleSet hx hnot), hsame _ hFp]
      exact ih sg' hsg' hcard'

/-- **Derivatives on tangent vectors.** They are tangent to the smoothed double and lie over the
vectors. -/
theorem fibreDeriv_footInverse (hx : (x, a) ∈ doubleSet (M := M) v (j : ℕ))
    {u : (Fin M → ℝ) × (Fin n → ℝ)}
    (hu : u ∈ StrataCoords.tangent (doubleSet (M := M) v (j : ℕ)) (x, a)) :
    fibreDeriv (F j) (x, (a, t)) u ∈
        StrataCoords.tangent (Z j) (F j (x, (a, t)), (a, t)) ∧
      fibreDeriv (F j) (x, (a, t)) u - fibreDeriv (g j) (F j (x, (a, t)), a)
        (fibreDeriv (F j) (x, (a, t)) u) = u := by
  obtain ⟨h₁, h₂⟩ := (hF j).fibreDeriv_spec (h.feet j).isOpen (h.feet j).smooth (h.feet j).mem
    (h.mem_overBase (t := t) hx) u
  refine ⟨h₁, ?_⟩
  have hker : fibreDeriv (g j) (x, a) u = 0 := by
    rw [← h.defect.ker_eq j (x, a) hx] at hu
    exact hu
  simpa [hker] using h₂

end CobordismSingularities.Structured.Excision.IsDoubleSmoothing
