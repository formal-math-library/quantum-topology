import Canon.Bridge.Proofs.Knot.Movie.MovedDrawing
import Canon.Bridge.Proofs.Knot.Movie.SaddleRegular
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.HandleWindow
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.MovieColumns

/-!
# The window of a flat saddle

A cobordism that rests outside a closed set of the plane and is flat over it, with one critical
point, has pictures in general position at all other times. If that point is a saddle, a change of
time that depends on the place keeps these properties, and a vertical isotopy switched on about the
time of the saddle then gives the surface the handle window of a saddle.

## Main definitions

* `Canon.LinkCobordism.IsFlatOver`.

## Main results

* `Canon.LinkCobordism.IsFlatOver.isGenericOver`;
* `Canon.LinkCobordism.IsFlatSaddle.exists_window`.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

namespace LinkCobordism

variable {L₀ L₁ : Link} {S T : LinkCobordism L₀ L₁} {A : Set (ℝ × ℝ)} {h : ℝ} {M : SpaceTime}

/-- A diffeomorphism of space-time that keeps the times takes critical points to critical points. -/
theorem IsCriticalPoint.of_image {e : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e)
    (he' : Differentiable ℝ e.symm) (htime : ∀ z, (e z).2 = z.2)
    (hT : T.carrier = e '' S.carrier) {q : SpaceTime} (hq : T.IsCriticalPoint q) :
    S.IsCriticalPoint (e.symm q) := by
  obtain ⟨p, hp, hpq⟩ := hT ▸ hq.1
  refine ⟨by rw [← hpq, e.symm_apply_apply]; exact hp, fun w hw => ?_⟩
  have h2 : ∀ z u, (fderiv ℝ e z u).2 = u.2 := fun z u => by
    have h1 := (ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt.comp z (he z).hasFDerivAt
    rw [show ⇑(ContinuousLinearMap.snd ℝ R3 ℝ) ∘ e = ⇑(ContinuousLinearMap.snd ℝ R3 ℝ) from
      funext htime] at h1
    exact congrArg (fun L : SpaceTime →L[ℝ] ℝ => L u)
      (h1.unique (ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt)
  rw [← h2 (e.symm q)]
  refine hq.2 _ ?_
  rw [hT, mem_tangentSpan_image_iff he he']
  have := EndFixed.fderiv_symm_fderiv he he' (e.symm q) w
  rw [Equiv.apply_symm_apply] at this
  rwa [this]

/-- An isotopy of a window in the slab carries a cobordism to an isotopic one. -/
theorem IsWindowIsotopy.exists_isotopic {a b : ℝ} {F : ℝ → SpaceTime ≃ SpaceTime}
    (hF : IsWindowIsotopy a b F) (ha : 0 ≤ a) (hb : b ≤ 1) (T : LinkCobordism L₀ L₁) :
    ∃ T', T.IsIsotopicRelBoundary T' ∧ T'.carrier = F 1 '' T.carrier := by
  have hends : ∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1) := fun s x =>
    ⟨hF.eq_self s _ fun h0 => ha.not_gt h0.1, hF.eq_self s _ fun h1 => hb.not_gt h1.2⟩
  have hslab : ∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := fun s p => by
    rw [hF.snd_eq]
  exact ⟨_, isIsotopicRelBoundary_map T F hF.contDiff hF.contDiff_symm hF.map_zero hends hslab,
    rfl⟩

/-- Outside the closed set `A` of the plane the surface rests, over it it lies at the height `h`
with tangent planes of that height, and the time has no critical point but `M`. -/
structure IsFlatOver (T : LinkCobordism L₀ L₁) (A : Set (ℝ × ℝ)) (h : ℝ) (M : SpaceTime) :
    Prop where
  /-- The set is closed. -/
  isClosed : IsClosed A
  /-- Outside the surface rests. -/
  outside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x 0, x 1) ∉ A → ((x, t) ∈ T.carrier ↔ x ∈ L₀.image)
  /-- Over the set it has the height `h`. -/
  flat : ∀ p ∈ T.carrier, shadowPoint p ∈ A → p.1 2 = h
  /-- There the tangent planes inside the slab have no upright part. -/
  tangent : ∀ p ∈ T.carrier, p.2 ∈ Ioo (0 : ℝ) 1 → shadowPoint p ∈ A →
    ∀ v ∈ tangentSpan T.carrier p, v.1 2 = 0
  /-- The time has one critical point. -/
  critical : ∀ q, T.IsCriticalPoint q → q = M

/-- A flat saddle is flat over its set. -/
theorem IsFlatSaddle.isFlatOver (hT : T.IsFlatSaddle A h M) : T.IsFlatOver A h M := by
  refine ⟨hT.isClosed, hT.outside, hT.flat, fun p hp hpt hpA v hv => ?_,
    hT.critical⟩
  let Q : SpaceTime →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ R3 ℝ)
  suffices hsub : {q ∈ T.carrier | shadowPoint q ∈ interior A} ⊆
      {q ∈ T.carrier | tangentSpan T.carrier q ≤ LinearMap.ker Q.toLinearMap} from
    T.tangentSpan_le_ker_of_mem_closure hp hpt Q (closure_mono hsub (hT.mem_closure p hp hpA)) hv
  refine fun q hq => ⟨hq.1, ?_⟩
  refine tangentSpan_le_ker Q.hasFDerivAt ?_
  have hsh : Continuous shadowPoint := by unfold shadowPoint; fun_prop
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (hsh.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq.2))] with w hw hwA
  exact (hT.flat w hw (interior_subset hwA)).trans (hT.flat q hq.1 (interior_subset hq.2)).symm

namespace IsFlatOver

/-- Over the set the slices have one point over each place. -/
theorem eq_of_shadow_eq (hT : T.IsFlatOver A h M) {t : ℝ} {x y : R3} (hx : (x, t) ∈ T.carrier)
    (hy : (y, t) ∈ T.carrier) (hd : (x 0, x 1) ∈ A) (he : (x 0, x 1) = (y 0, y 1)) : x = y := by
  rw [show x = flatPoint h _ from eq_flatPoint (hT.flat (x, t) hx hd),
    show y = flatPoint h _ from eq_flatPoint (hT.flat (y, t) hy (he ▸ hd :)), he]

/-- At every time but that of the critical point the pictures are in general position, if those of
the two ends are. -/
theorem isGenericOver (hT : T.IsFlatOver A h M) {D D' : LinkDiagram} (V : D.Drawing L₀)
    (V' : D'.Drawing L₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ≠ M.2) :
    T.IsGenericOver t univ := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact IsSliceAt.isGenericOver_of_drawing T.slice_zero V
  rcases ht.2.eq_or_lt with rfl | ht1
  · exact IsSliceAt.isGenericOver_of_drawing T.slice_one V'
  have hout : T.IsGenericOver t Aᶜ :=
    isGenericOver_of_resting zero_lt_one hT.isClosed hT.outside V.generic ht
  have hsame : ∀ p ∈ {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ A}, ∀ q ∈ T.carrier,
      q.2 = t → shadowPoint p = shadowPoint q → p = q := fun p ⟨hp, hpt, hpd⟩ q hq hqt he =>
    Prod.ext (hT.eq_of_shadow_eq (t := t) (by rw [← hpt]; exact hp) (by rw [← hqt]; exact hq)
      hpd he) (hpt.trans hqt.symm)
  have hin : T.IsGenericOver t A := by
    refine ⟨fun p ⟨hp, hpt, hpd⟩ => ⟨fun hc => hne ?_, fun v hv hv2 hv0 => ?_⟩,
      fun p hp q ⟨hq, hqt, _⟩ he hpq => absurd (hsame p hp q hq hqt he) hpq,
      fun p hp q ⟨hq, hqt, _⟩ r' _ he _ => .inl (hsame p hp q hq hqt he)⟩
    · rw [← hpt, hT.critical p hc]
    · refine Prod.ext ?_ hv2
      ext i
      fin_cases i
      exacts [congrArg Prod.fst hv0, congrArg Prod.snd hv0,
        hT.tangent p hp (hpt ▸ ⟨ht0, ht1⟩) hpd v hv]
  exact (union_compl_self A) ▸ hin.union hout

/-- A vertical isotopy about the time of the critical point moves that point over the origin; the
others stay away from it. -/
theorem notMem_critical (hT : T.IsFlatOver A h M) {P : VerticalIsotopy}
    (hP0 : P.toEquiv 1 M.1 0 = 0) (hP1 : P.toEquiv 1 M.1 1 = 0) {T' : LinkCobordism L₀ L₁}
    {F : ℝ → SpaceTime ≃ SpaceTime} {a b : ℝ} (hF : IsWindowIsotopy a b F)
    (hone : ∀ x, F 1 (x, M.2) = (P.toEquiv 1 x, M.2)) (hT' : T'.carrier = F 1 '' T.carrier)
    {q : SpaceTime} {ρ : ℝ} (hρ : 0 < ρ) (hq : ρ ≤ q.1 0 ^ 2 + q.1 1 ^ 2) :
    ¬ T'.IsCriticalPoint q := fun hc => by
  have hq' := hT.critical _ (hc.of_image
    ((contDiff_apply_one hF.contDiff).differentiable (by simp))
    ((contDiff_symm_apply_one hF.contDiff_symm).differentiable (by simp)) (hF.snd_eq 1) hT')
  rw [Equiv.symm_apply_eq, show M = (M.1, M.2) from rfl, hone] at hq'
  rw [hq'] at hq
  simp [hP0, hP1] at hq
  linarith

end IsFlatOver

namespace IsFlatSaddle

/-- At a flat saddle some vertical isotopy puts the surface into the normal form of a saddle. -/
theorem exists_saddleForm (hT : T.IsFlatSaddle A h M) :
    ∃ (P : VerticalIsotopy) (r δ : ℝ) (g : ℝ × ℝ → ℝ), 0 < r ∧ 0 < δ ∧ ContDiff ℝ ∞ g ∧
      P.toEquiv 1 M.1 0 = 0 ∧ P.toEquiv 1 M.1 1 = 0 ∧
      ∀ (y : R3) (τ : ℝ), |τ - M.2| ≤ δ → y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 →
        (((P.toEquiv 1).symm y, τ) ∈ T.carrier ↔
          y 2 = g (y 0, y 1) ∧ τ = M.2 + y 0 ^ 2 - y 1 ^ 2) := by
  have hcrit := hT.nondegenerate
  have hMA := interior_subset hT.shadow_mem
  have hflat := hT.isFlatOver
  have hvert : T.HasNoVerticalTangent M := fun v hv hv2 hv0 => by
    refine Prod.ext ?_ hv2
    ext i
    fin_cases i
    exacts [congrArg Prod.fst hv0, congrArg Prod.snd hv0,
      hflat.tangent M hcrit.1.1 hcrit.2.1 hMA v hv]
  have halone : ∀ q ∈ T.carrier, q.2 = M.2 → shadowPoint q = shadowPoint M → q = M :=
    fun q hq hqt he => Prod.ext (hflat.eq_of_shadow_eq (t := M.2) (by rw [← hqt]; exact hq)
      (by exact hcrit.1.1) (show shadowPoint q ∈ A from he ▸ hMA) he) hqt
  obtain ⟨P, σ, σ', r, δ, g, hσ, hσ', hr, hδ, hg, hP0, hP1, hform⟩ :=
    T.exists_morseForm hcrit hvert halone
  -- an extremum of the time is excluded
  have hnear : ∀ᶠ q in 𝓝[T.carrier] M, q.2 = M.2 + σ * (P.toEquiv 1 q.1 0) ^ 2 +
      σ' * (P.toEquiv 1 q.1 1) ^ 2 := by
    have hPc : Continuous fun q : SpaceTime => P.toEquiv 1 q.1 :=
      P.smooth.continuous.comp (continuous_const.prodMk continuous_fst)
    have h1 : ∀ᶠ q in 𝓝 M, (P.toEquiv 1 q.1 0) ^ 2 + (P.toEquiv 1 q.1 1) ^ 2 < r ^ 2 :=
      (((continuous_apply (0 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp hPc)).pow 2 |>.add
        (((continuous_apply (1 : Fin 3)).comp ((PiLp.continuous_ofLp 2 _).comp hPc)).pow 2)
        ).continuousAt.eventually_lt continuousAt_const (by simp [hP0, hP1, hr])
    have h2 : ∀ᶠ q in 𝓝 M, |q.2 - M.2| < δ :=
      (continuous_abs.comp (continuous_snd.sub continuous_const)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hδ)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2]
      with q hq hq1 hq2
    exact ((hform (P.toEquiv 1 q.1) q.2 hq2.le hq1.le).1 (by simpa using hq)).2
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
  · exact absurd (Or.inl (hnear.mono fun q hq => by
      show M.2 ≤ q.2
      linarith [sq_nonneg (P.toEquiv 1 q.1 0), sq_nonneg (P.toEquiv 1 q.1 1)])) hT.not_extr
  · exact ⟨P, r, δ, g, hr, hδ, hg, hP0, hP1, fun y τ hτ hy => (hform y τ hτ hy).trans
      (and_congr_right fun _ => by constructor <;> intro e <;> linarith)⟩
  · refine ⟨P.trans (VerticalIsotopy.rotation (Real.pi / 2)), r, δ, fun v => g (v.2, -v.1), hr, hδ,
      hg.comp (contDiff_snd.prodMk contDiff_fst.neg), ?_, ?_, fun y τ hτ hy => ?_⟩
    · simp [VerticalIsotopy.trans, VerticalIsotopy.rotation, hP1]
    · simp [VerticalIsotopy.trans, VerticalIsotopy.rotation, hP0]
    · have hz : ((P.trans (VerticalIsotopy.rotation (Real.pi / 2))).toEquiv 1).symm y =
          (P.toEquiv 1).symm !₂[y 1, -y 0, y 2] := by
        simp [VerticalIsotopy.trans, VerticalIsotopy.rotation]
      rw [hz, hform _ τ hτ (by simp; linarith)]
      simp
      intro _
      constructor <;> intro e <;> linarith
  · exact absurd (Or.inr (hnear.mono fun q hq => by
      show q.2 ≤ M.2
      linarith [sq_nonneg (P.toEquiv 1 q.1 0), sq_nonneg (P.toEquiv 1 q.1 1)])) hT.not_extr

/-- The normal form may be taken over a disc that lies over the moved set. -/
theorem exists_saddleForm_over (hT : T.IsFlatSaddle A h M) :
    ∃ (P : VerticalIsotopy) (r δ : ℝ) (g : ℝ × ℝ → ℝ), 0 < r ∧ 0 < δ ∧ ContDiff ℝ ∞ g ∧
      P.toEquiv 1 M.1 0 = 0 ∧ P.toEquiv 1 M.1 1 = 0 ∧ roundDisc (0, 0) r ⊆ P.plane 1 '' A ∧
      ∀ (y : R3) (τ : ℝ), |τ - M.2| ≤ δ → y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 →
        (((P.toEquiv 1).symm y, τ) ∈ T.carrier ↔
          y 2 = g (y 0, y 1) ∧ τ = M.2 + y 0 ^ 2 - y 1 ^ 2) := by
  obtain ⟨P, r₀, δ', g, hr₀, hδ', hg, hP0, hP1, hform₀⟩ := hT.exists_saddleForm
  -- the disc is shrunk to lie over the moved set
  have hU : P.symm.plane 1 ⁻¹' interior A ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    refine ((P.symm.differentiable_plane 1).continuous.isOpen_preimage _
        isOpen_interior).mem_nhds ?_
    have h0 : P.plane 1 (shadowPoint M) = (0, 0) :=
      (P.shadow_toEquiv 1 M.1).symm.trans (Prod.ext hP0 hP1)
    rw [mem_preimage, ← h0, P.plane_symm_plane]
    exact hT.shadow_mem
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  set r := min r₀ (ρ / 2) with hrdef
  have hr : 0 < r := lt_min hr₀ (half_pos hρ)
  have hsub : roundDisc (0, 0) r ⊆ P.plane 1 '' A := fun v hv => by
    refine ⟨_, interior_subset (hball ?_), P.symm.plane_symm_plane 1 v⟩
    simp only [roundDisc, mem_ofPred_eq, sub_zero] at hv
    have hlt : r < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact ⟨(abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v.2]) hr.le).trans_lt hlt,
      (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg v.1]) hr.le).trans_lt hlt⟩
  have hform := fun y τ hτ (hy : y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2) =>
    hform₀ y τ hτ (hy.trans (pow_le_pow_left₀ hr.le (min_le_left _ _) 2))
  exact ⟨P, r, δ', g, hr, hδ', hg, hP0, hP1, hsub, hform⟩

/-- A change of time that depends on the place in moved coordinates, and then the vertical isotopy
of these coordinates, give a flat saddle the handle window of a saddle. -/
theorem exists_window (hT : T.IsFlatSaddle A h M) {D D' : LinkDiagram} (V : D.Drawing L₀)
    (V' : D'.Drawing L₁) :
    ∃ (T₁ T₂ : LinkCobordism L₀ L₁) (P : VerticalIsotopy) (F : ℝ → SpaceTime ≃ SpaceTime)
      (ε r : ℝ) (w : ℝ → ℝ) (g : ℝ × ℝ → ℝ),
      T₁.IsFlatOver A h M ∧ T.IsIsotopicRelBoundary T₂ ∧
      IsWindowIsotopy 0 1 F ∧ (∀ τ, ∃ s, ∀ x, F 1 (x, τ) = (P.toEquiv s x, τ)) ∧
      (∀ x τ, |τ - M.2| ≤ ε → F 1 (x, τ) = (P.toEquiv 1 x, τ)) ∧
      T₂.carrier = F 1 '' T₁.carrier ∧ T₂.IsHandleWindow M.2 ε r 1 (-1) w g ∧
      0 < M.2 - ε ∧ M.2 + ε < 1 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ M.2 → T₂.IsGenericOver τ univ) ∧
      roundDisc (0, 0) r ⊆ P.plane 1 '' A := by
  obtain ⟨P, r, δ', g, hr, hδ', hg, hP0, hP1, hsub, hform⟩ := hT.exists_saddleForm_over
  have hflat := hT.isFlatOver
  obtain ⟨ht0, ht1⟩ := hT.nondegenerate.2.1
  set t := M.2 with htdef
  set δ := min δ' (min t (1 - t)) / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min hδ' (lt_min ht0 (by linarith)))
  have hδ2 : 2 * δ ≤ δ' ∧ 2 * δ ≤ t ∧ 2 * δ ≤ 1 - t := by
    have h := mul_div_cancel₀ (min δ' (min t (1 - t))) (two_ne_zero (α := ℝ))
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [min_le_left δ' (min t (1 - t)), min_le_right δ' (min t (1 - t)),
        min_le_left t (1 - t), min_le_right t (1 - t)]
  -- the weight and the displacement of times
  let β : ContDiffBump (0 : ℝ) := ⟨r ^ 2 / 4, r ^ 2 / 2, by positivity, by nlinarith⟩
  obtain ⟨Lw, hLw⟩ := (β.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport β.hasCompactSupport
    one_ne_zero
  have hw1 : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → β a = 1 := fun a ha ha' =>
    β.one_of_mem_closedBall (by simpa [Real.dist_eq, abs_of_nonneg ha] using ha')
  have hw0 : ∀ a, r ^ 2 / 2 ≤ a → β a = 0 := fun a ha =>
    β.zero_of_le_dist (by
      simpa [Real.dist_eq, abs_of_nonneg ((by positivity : 0 ≤ r ^ 2 / 2).trans ha)] using ha)
  obtain ⟨R, hR, hTR⟩ := (T.isCompact.image continuous_fst).isBounded.subset_ball_lt 0 (0 : R3)
  let B : ContDiffBump (0 : R3) := ⟨R, R + 1, hR, by linarith⟩
  let sq : R3 → ℝ := fun x => P.toEquiv 1 x 0 ^ 2 + P.toEquiv 1 x 1 ^ 2
  have hP : ContDiff ℝ ∞ fun x => P.toEquiv 1 x :=
    P.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hsq : ContDiff ℝ ∞ sq :=
    ((contDiff_euclidean.1 hP 0).pow 2).add ((contDiff_euclidean.1 hP 1).pow 2)
  let G : R3 → ℝ := fun x => (1 - β (sq x)) * B x
  have hG : ContDiff ℝ ∞ G := (contDiff_const.sub (β.contDiff.comp hsq)).mul B.contDiff
  have hGc : HasCompactSupport G := B.hasCompactSupport.mul_left
  have hG1 : ∀ x, |G x| ≤ 1 := fun x => by
    simp only [G, abs_mul]
    refine mul_le_one₀ (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (abs_le.2 ⟨?_, B.le_one⟩)
    all_goals linarith [β.nonneg (x := sq x), β.le_one (x := sq x), B.nonneg (x := x)]
  have hGM : G M.1 = 0 := by simp [G, sq, hP0, hP1, hw1 0 le_rfl (by positivity)]
  obtain ⟨CG, hCG⟩ := (hGc.fderiv ℝ).exists_bound_of_continuous (hG.continuous_fderiv (by simp))
  set K : Set SpaceTime := (Metric.closedBall (0 : R3) (R + 1) ×ˢ Icc (t - δ) (t + δ)) ∩
    {z | r ^ 2 / 4 ≤ sq z.1}
  have hK : IsCompact K := ((ProperSpace.isCompact_closedBall _ _).prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (hsq.continuous.comp continuous_fst))
  obtain ⟨W, hW, hWc, htan, hend, hunit⟩ := T.exists_liftedField hK
    (fun q hq => ⟨by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩) fun q hq hc => by
      have hq2 : r ^ 2 / 4 ≤ sq q.1 := hq.2
      rw [hT.critical q hc] at hq2
      simp [sq, hP0, hP1] at hq2
      nlinarith
  obtain ⟨N, hN⟩ := hWc.exists_bound_of_continuous hW.continuous
  set ε := min (δ / 6) (min (r ^ 2 / 12) (min (1 / (3 * (|CG| + 1) * (|N| + 1) + 1))
    (1 / (2 * |(Lw : ℝ)| + 1) / 2))) with hεdef
  have hε : 0 < ε := by positivity
  have hεδ : 6 * ε ≤ δ := by linarith [(min_le_left _ _ : ε ≤ δ / 6)]
  have hεr : 12 * ε ≤ r ^ 2 := by
    linarith [((min_le_right _ _).trans (min_le_left _ _) : ε ≤ r ^ 2 / 12)]
  have hεN : 3 * ε * |CG| * |N| < 1 := by
    have h : ε ≤ 1 / (3 * (|CG| + 1) * (|N| + 1) + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [abs_nonneg CG, abs_nonneg N, mul_nonneg hε.le (abs_nonneg CG),
      mul_nonneg hε.le (abs_nonneg N)]
  have hεL : 2 * ε * (Lw : ℝ) < 1 := by
    have h : ε ≤ 1 / (2 * |(Lw : ℝ)| + 1) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [div_div, le_div_iff₀ (by positivity)] at h
    nlinarith [le_abs_self (Lw : ℝ), abs_nonneg (Lw : ℝ)]
  let χ : ContDiffBump t := ⟨ε, 2 * ε, hε, by linarith⟩
  let c : ℝ → ℝ := fun τ => χ τ * (t - ε - τ)
  have hc : ContDiff ℝ ∞ c := χ.contDiff.mul (contDiff_const.sub contDiff_id)
  have hc0 : ∀ τ, 2 * ε ≤ |τ - t| → c τ = 0 := fun τ hτ => by
    have h0 : χ τ = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using hτ)
    simp [c, h0]
  have hc3 : ∀ τ, |c τ| ≤ 3 * ε := fun τ => by
    by_cases hτ : 2 * ε ≤ |τ - t|
    · rw [hc0 τ hτ, abs_zero]
      positivity
    · push Not at hτ
      rw [abs_lt] at hτ
      simp only [c, abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans
        (abs_le.2 ⟨by linarith, by linarith⟩)
  let θ : SpaceTime → ℝ := fun z => G z.1 * c z.2
  have hθ : ContDiff ℝ ∞ θ := (hG.comp contDiff_fst).mul (hc.comp contDiff_snd)
  have hθ3 : ∀ z, |θ z| ≤ 3 * ε := fun z => by
    simp only [θ, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hG1 _)).trans (hc3 _)
  have hθc : HasCompactSupport θ := HasCompactSupport.intro
    ((hGc.isCompact).prod (isCompact_closedBall t (2 * ε))) fun z hz => by
      simp only [mem_prod, not_and_or] at hz
      rcases hz with hz | hz
      · simp [θ, image_eq_zero_of_notMem_tsupport hz]
      · rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hz
        simp [θ, hc0 _ hz.le]
  have hθnear : ∀ z, θ z ≠ 0 → |z.2 - t| < 2 * ε := fun z hz =>
    lt_of_not_ge fun h => hz (by simp [θ, hc0 _ h])
  have hθunit : ∀ z, θ z ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, (W (z.1, z.2 + s * θ z)).2 = 1 :=
      fun z hz s hs => by
    refine hunit _ ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      have hB : B z.1 = 0 := B.zero_of_le_dist (by simpa using hlt.le)
      exact hz (by simp [θ, G, hB])
    · have h2 := abs_lt.1 (hθnear z hz)
      have h3 : |s * θ z| ≤ 3 * ε := by
        rw [abs_mul, abs_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hθ3 z)
      rw [abs_le] at h3
      exact ⟨by linarith, by linarith⟩
    · show r ^ 2 / 4 ≤ sq z.1
      by_contra hlt
      push Not at hlt
      exact hz (by simp [θ, G, hw1 _ (by positivity) hlt.le])
  have hθsmall : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1,
      s * fderiv ℝ θ z ((W (z.1, z.2 + s * θ z)).1, 0) < 1 := fun z s hs => by
    have hd : HasFDerivAt θ _ z := ((hG.differentiable (by simp) z.1).hasFDerivAt.comp z
      (ContinuousLinearMap.fst ℝ R3 ℝ).hasFDerivAt).mul
      ((hc.differentiable (by simp) z.2).hasFDerivAt.comp z
        (ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt)
    set v := (W (z.1, z.2 + s * θ z)).1
    have hv : ‖v‖ ≤ |N| := (le_max_left _ _).trans ((hN _).trans (le_abs_self N))
    have he : fderiv ℝ θ z (v, 0) = c z.2 * fderiv ℝ G z.1 v := by
      rw [hd.fderiv]
      simp
    have hb : |fderiv ℝ G z.1 v| ≤ |CG| * |N| :=
      ((fderiv ℝ G z.1).le_opNorm v).trans
        (mul_le_mul ((hCG _).trans (le_abs_self CG)) hv (norm_nonneg _) (abs_nonneg _))
    refine lt_of_le_of_lt ((le_abs_self _).trans ?_) hεN
    rw [abs_mul, he, abs_mul, abs_of_nonneg hs.1, mul_assoc (3 * ε)]
    exact (mul_le_of_le_one_left (by positivity) hs.2).trans
      (mul_le_mul (hc3 _) hb (abs_nonneg _) (by positivity))
  obtain ⟨F₂, hF₂, hF₂', hF0, hF2, hFfix, hFimg⟩ :=
    T.exists_retimed hW hWc htan hend hθ hθc hθunit hθsmall
  have hwin₂ : IsWindowIsotopy (t - 3 * ε) (t + 3 * ε) F₂ :=
    ⟨hF₂, hF₂', hF0, hF2, fun s z hz => hFfix s z (by
      have : c z.2 = 0 := hc0 _ (by
        rw [mem_Ioo, not_and, not_lt] at hz
        by_contra hlt
        push Not at hlt
        rw [abs_lt] at hlt
        linarith [hz (by linarith)])
      simp [θ, this])⟩
  obtain ⟨T₁, hiso₁, hT₁⟩ := hwin₂.exists_isotopic (by linarith) (by linarith) T
  have hcar : T₁.carrier = {z : SpaceTime | (z.1, z.2 + θ z) ∈ T.carrier} := hT₁.trans hFimg
  -- the retimed surface is flat over the set
  have hslab : ∀ z : SpaceTime, z.2 ∈ Ioo (0 : ℝ) 1 → z.2 + θ z ∈ Ioo (0 : ℝ) 1 := fun z hz => by
    rcases eq_or_ne (θ z) 0 with e | e
    · rwa [e, add_zero]
    · have h2 := abs_lt.1 (hθnear z e)
      have h3 := abs_le.1 (hθ3 z)
      exact ⟨by linarith, by linarith⟩
  have hflat₁ : T₁.IsFlatOver A h M := by
    refine ⟨hT.isClosed, fun τ hτ x hx => ?_, fun p hp hpA => ?_,
      fun p hp hpt hpA v hv => ?_, fun q hq => ?_⟩
    · rw [hcar]
      refine hT.outside _ ?_ x hx
      rcases eq_or_ne (θ (x, τ)) 0 with e | e
      · simpa [e] using hτ
      · have h2 := abs_lt.1 (hθnear _ e)
        have h3 := abs_le.1 (hθ3 (x, τ))
        exact ⟨by simp only at h2 ⊢; linarith, by simp only at h2 ⊢; linarith⟩
    · rw [hcar] at hp
      exact hT.flat (p.1, p.2 + θ p) hp hpA
    · have hψ : HasFDerivAt (fun z : SpaceTime => ((z.1, z.2 + θ z) : SpaceTime))
          ((ContinuousLinearMap.fst ℝ R3 ℝ).prod
            (ContinuousLinearMap.snd ℝ R3 ℝ + fderiv ℝ θ p)) p :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hθ.differentiable (by simp) p).hasFDerivAt)
      have hmem := tangentSpan_le_comap hψ.hasFDerivWithinAt
        (fun z hz => hcar.subset hz : MapsTo _ T₁.carrier T.carrier) hv
      have := hflat.tangent _ (hcar.subset hp) (hslab p hpt) hpA _ hmem
      simpa using this
    · have h1 := hT.critical _ (hq.of_image
        ((contDiff_apply_one hF₂).differentiable (by simp))
        ((contDiff_symm_apply_one hF₂').differentiable (by simp)) (hF2 1) hT₁)
      rw [Equiv.symm_apply_eq, hFfix 1 M (by simp [θ, hGM])] at h1
      exact h1
  -- the vertical isotopy
  obtain ⟨F₁, hF₁, hone, hsome⟩ :=
    exists_isWindowIsotopy_vertical P t hδ (show δ < 2 * δ by linarith)
  have h0 : 0 ≤ t - 2 * δ := by linarith
  have h1 : t + 2 * δ ≤ 1 := by linarith
  obtain ⟨T₂, hiso₂, hT₂⟩ := hF₁.exists_isotopic h0 h1 T₁
  obtain ⟨T₀, hT₀, -⟩ := hF₁.exists_image h0 h1 T
  have hback : ∀ y τ, |τ - t| ≤ δ → (F₁ 1).symm (y, τ) = ((P.toEquiv 1).symm y, τ) :=
    fun y τ hτ => by rw [Equiv.symm_apply_eq, hone _ τ hτ, Equiv.apply_symm_apply]
  have hform₀ : T₀.HasMorseForm t 1 (-1) r δ g := fun y τ hτ hy => by
    rw [hT₀, mem_image_equiv, hback y τ hτ, hform y τ (hτ.trans (by linarith)) hy]
    exact and_congr_right fun _ => by constructor <;> intro e <;> linarith
  have hmix : ∀ (y : R3) (τ : ℝ), |τ - t| ≤ ε → ((y, τ) ∈ T₂.carrier ↔
      (y, β (y 0 ^ 2 + y 1 ^ 2) * τ + (1 - β (y 0 ^ 2 + y 1 ^ 2)) * (t - ε)) ∈ T₀.carrier) := by
    intro y τ hτ
    obtain ⟨hτ1, hτ2⟩ := abs_le.1 hτ
    set a := β (y 0 ^ 2 + y 1 ^ 2)
    have ha0 : 0 ≤ a := β.nonneg
    have ha1 : a ≤ 1 := β.le_one
    have hτ' : |a * τ + (1 - a) * (t - ε) - t| ≤ δ := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [hT₂, mem_image_equiv, hback y τ (hτ.trans (by linarith)), hcar, hT₀, mem_image_equiv,
      hback _ _ hτ', mem_ofPred_eq]
    set x := (P.toEquiv 1).symm y
    by_cases hx : x ∈ Prod.fst '' T.carrier
    · have hB : B x = 1 := B.one_of_mem_closedBall (Metric.ball_subset_closedBall (hTR hx))
      have hχ : χ τ = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hτ)
      have : τ + θ (x, τ) = a * τ + (1 - a) * (t - ε) := by
        simp [θ, G, sq, x, hB, c, hχ, a]
        ring
      simp only [this]
    · exact iff_of_false (fun h => hx ⟨_, h, rfl⟩) fun h => hx ⟨_, h, rfl⟩
  have hgen : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≠ t → T₂.IsGenericOver τ univ := fun τ hτ hne => by
    obtain ⟨s, hs⟩ := hsome τ
    refine ((hflat₁.isGenericOver V V' hτ hne).image_vertical P s
      ((contDiff_apply_one hF₁.contDiff).differentiable (by simp))
      ((contDiff_symm_apply_one hF₁.contDiff_symm).differentiable (by simp)) (hF₁.snd_eq 1)
      hs hT₂).mono fun v _ => ?_
    set x := (P.toEquiv s).symm (!₂[v.1, v.2, 0] : R3) with hx
    obtain ⟨e₀, e₁⟩ := P.shadow s !₂[x 0, x 1, 0] x (by simp) (by simp)
    exact ⟨(x 0, x 1), mem_univ _, Prod.ext (e₀.trans (by simp [hx])) (e₁.trans (by simp [hx]))⟩
  have hwin : T₂.IsHandleWindow t ε r 1 (-1) β g := by
    refine ⟨hr, hε, hεr, fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩, hg, β.continuous,
      fun a => ⟨β.nonneg, β.le_one⟩, hw1, hw0,
      ⟨Lw, hεL, fun a b => by simpa [Real.dist_eq] using hLw.dist_le_mul a b⟩,
      fun τ hne hτ => hgen τ ⟨by linarith [(abs_le.1 hτ).1], by linarith [(abs_le.1 hτ).2]⟩ hne,
      fun τ hτ y hy => ?_, fun τ hτ y hy => ?_,
      fun q _ hq => hflat₁.notMem_critical hP0 hP1 hF₁ (fun x => hone x t (by simp [hδ.le])) hT₂
        (by positivity) hq,
      hform₀.nonempty_homeomorph_of_frozen (.inr (.inr ⟨rfl, rfl⟩)) hr hε (by linarith) hεr hεL
        β.continuous (fun a => ⟨β.nonneg, β.le_one⟩) hw1 hw0
        (fun a b => by simpa [Real.dist_eq] using hLw.dist_le_mul a b) hmix⟩
    · rw [hmix y τ hτ, hmix y (t - ε) (by simp [abs_of_pos hε]), hw0 _ hy]
      simp
    · obtain ⟨h2, h3⟩ := abs_le.1 hτ
      have w0 := β.nonneg (x := y 0 ^ 2 + y 1 ^ 2)
      have w1 := β.le_one (x := y 0 ^ 2 + y 1 ^ 2)
      rw [hmix y τ hτ, hform₀ y _ (abs_le.2 ⟨by nlinarith, by nlinarith⟩) hy]
      refine and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩ <;> linear_combination e
  exact ⟨T₁, T₂, P, F₁, ε, r, β, g, hflat₁, hiso₁.trans hiso₂, hF₁.mono h0 h1, hsome,
    fun x τ hτ => hone x τ (hτ.trans (by linarith)), hT₂, hwin,
        by linarith, by linarith, hgen, hsub⟩

end IsFlatSaddle

end LinkCobordism

end Canon

end
