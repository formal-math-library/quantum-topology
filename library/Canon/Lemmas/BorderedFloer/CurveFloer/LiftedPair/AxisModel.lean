/-
A lifted pair in the chart in which the first line is the axis.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.Developed
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.Straighten
import Mathlib.Analysis.Calculus.Darboux

/-!
# The axis model of a lifted pair

In a disc chart in which the first lifted line is the axis, the crossings with label `g` are the
points at which a plane line, the translate by `g` of the second lift, meets the axis, and bigons
are the immersed lenses with one side on the axis and the other on this line.

## Main definitions

* `BorderedFloer.CurveFloer.LiftedPair.otherLine`: the plane line.

## Main results

* `BorderedFloer.CurveFloer.LiftedPair.exists_axisChart`: the chart.
* `BorderedFloer.CurveFloer.LiftedPair.mem_liftCrossings_iff_otherLine`: crossings.
* `BorderedFloer.CurveFloer.LiftedPair.exists_axisLens_of_isBigon`,
  `BorderedFloer.CurveFloer.LiftedPair.isBigon_of_axisLens`: bigons.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveFloer.LiftedPair

open CurvePosition PuncturedTorus

variable {γ γ' : ℝ → ℝ × ℝ} (L : LiftedPair γ γ')

/-- There is a chart in which the first lifted line is the axis. -/
theorem exists_axisChart (h : ContDiff ℝ ∞ γ) (hd : ∀ t, deriv γ t ≠ 0) (hW : L.period₁ ≠ 1)
    (hinj : Function.Injective L.lift₁) :
    ∃ Φ : DiscChart L.period₁, ∀ t, Φ.toFun (L.lift₁ t) = (t, 0) :=
  exists_discChart_axis hW L.isEquivariantCurve_lift₁ (L.contDiff_lift₁ h)
    (fun t => L.deriv_lift₁_ne h (hd t)) hinj

variable (Φ : DiscChart L.period₁) (g : FreeGroup (Fin 2))

/-- The translate by `g` of the second lift, read in a chart. -/
def otherLine (t : ℝ) : ℝ × ℝ :=
  Φ.toFun (act g (L.lift₂ t))

/-- A translate of the second lift lies in the disc. -/
theorem act_lift₂_mem (t : ℝ) : act g (L.lift₂ t) ∈ disc :=
  act_mem_disc g (L.isEquivariantCurve_lift₂.2.1 t)

/-- A translate of the second lift is smooth with the curve. -/
theorem contDiff_act_lift₂ (h' : ContDiff ℝ ∞ γ') :
    ContDiff ℝ ∞ fun t => act g (L.lift₂ t) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (exists_hasFDerivAt_act g (L.isEquivariantCurve_lift₂.2.1 t)).1.comp t
      (L.contDiff_lift₂ h').contDiffAt

/-- The line is smooth with the second curve. -/
theorem contDiff_otherLine (h' : ContDiff ℝ ∞ γ') : ContDiff ℝ ∞ (L.otherLine Φ g) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (Φ.contDiffAt_toFun _ (L.act_lift₂_mem g t)).comp t (L.contDiff_act_lift₂ g h').contDiffAt

/-- The line is immersed with the second curve. -/
theorem deriv_otherLine_ne (h' : ContDiff ℝ ∞ γ') {t : ℝ} (hd : deriv γ' t ≠ 0) :
    deriv (L.otherLine Φ g) t ≠ 0 := by
  have hm := L.isEquivariantCurve_lift₂.2.1 t
  obtain ⟨-, A, hA, hApos⟩ := exists_hasFDerivAt_act g hm
  have h1 := hA.comp_hasDerivAt t ((L.contDiff_lift₂ h').differentiable (by simp) t).hasDerivAt
  obtain ⟨E, rfl⟩ := exists_equiv_of_cross_pos hApos.ne'
  obtain ⟨v, hv, hv'⟩ := Φ.hasDerivAt_toFun_comp (L := fun s => act g (L.lift₂ s))
    ((L.contDiff_act_lift₂ g h').differentiable (by simp) t)
    (fun e => L.deriv_lift₂_ne h' hd (E.map_eq_zero_iff.1 (h1.deriv ▸ e)))
    (act_mem_disc g hm)
  exact fun e => hv (hv'.deriv ▸ e)

/-- The line is embedded if the second lift is. -/
theorem injective_otherLine (hinj : Function.Injective L.lift₂) :
    Function.Injective (L.otherLine Φ g) := fun s t e => hinj (by
  have hs := L.isEquivariantCurve_lift₂.2.1 s
  have ht := L.isEquivariantCurve_lift₂.2.1 t
  rw [← act_one (L.lift₂ s), ← act_one (L.lift₂ t), ← inv_mul_cancel g, act_mul _ _ hs,
    act_mul _ _ ht, Φ.injOn_toFun (act_mem_disc g hs) (act_mem_disc g ht) e])

variable {Φ g}

/-- The crossings with label `g` are the meetings of the line with the axis, each at its
parameter. -/
theorem mem_liftCrossings_iff_otherLine (hΦ : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0)) {x : ℝ × ℝ} :
    x ∈ L.liftCrossings g ↔ L.otherLine Φ g x.2 = (x.1, 0) := by
  rw [mem_liftCrossings_iff, ← hΦ x.1, otherLine]
  exact ⟨fun e => by rw [e],
    fun e => (Φ.injOn_toFun (L.act_lift₂_mem g _) (L.isEquivariantCurve_lift₁.2.1 _) e).symm⟩

/-- The line crosses the axis transversely if the curves cross transversely. -/
theorem snd_deriv_otherLine_ne (hΦ : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0)) (h : ContDiff ℝ ∞ γ)
    (h' : ContDiff ℝ ∞ γ') (ht : IsTransverse γ γ') {t : ℝ}
    (h0 : (L.otherLine Φ g t).2 = 0) : (deriv (L.otherLine Φ g) t).2 ≠ 0 := by
  set s := (L.otherLine Φ g t).1
  have hx : ((s, t) : ℝ × ℝ) ∈ L.liftCrossings g :=
    (L.mem_liftCrossings_iff_otherLine hΦ).2 (Prod.ext rfl h0)
  have e : L.lift₁ s = act g (L.lift₂ t) := L.mem_liftCrossings_iff.1 hx
  have hD := (Φ.contDiffAt_toFun _ (L.act_lift₂_mem g t)).differentiableAt (by simp)
  have h2 : HasDerivAt (L.otherLine Φ g) (fderiv ℝ Φ.toFun (act g (L.lift₂ t))
      (deriv (fun s => act g (L.lift₂ s)) t)) t :=
    hD.hasFDerivAt.comp_hasDerivAt t
      (((L.contDiff_act_lift₂ g h').differentiable (by simp)) t).hasDerivAt
  have h1 : fderiv ℝ Φ.toFun (act g (L.lift₂ t)) (deriv L.lift₁ s) = (1, 0) := by
    rw [← e] at hD ⊢
    have := hD.hasFDerivAt.comp_hasDerivAt s
      ((L.contDiff_lift₁ h).differentiable (by simp) s).hasDerivAt
    rw [show Φ.toFun ∘ L.lift₁ = fun u => (u, 0) from funext hΦ] at this
    exact this.unique ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
  intro hc
  apply L.cross_deriv_lift_ne h h' ht hx
  have hpos := Φ.cross_pos_toFun (L.act_lift₂_mem g t)
  have h3 := CurvePosition.cross_map (fderiv ℝ Φ.toFun (act g (L.lift₂ t))) (deriv L.lift₁ s)
    (deriv (fun s => act g (L.lift₂ s)) t)
  rw [h1, ← h2.deriv] at h3
  simp only [cross] at h3 hpos ⊢
  rw [hc] at h3
  simp only [mul_zero, zero_mul, sub_zero] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left hpos.ne'

/-- A shift that fixes the label translates the line along the axis. -/
theorem otherLine_add {n : ℤ × ℤ} (hn : n ∈ L.fixer g) (t : ℝ) :
    L.otherLine Φ g (t + n.2) = L.otherLine Φ g t + ((n.1 : ℝ), 0) := by
  have hm := L.isEquivariantCurve_lift₂.2.1 t
  have e : L.lift₂ (t + n.2) = act (L.period₂ ^ n.2) (L.lift₂ t) := by
    obtain ⟨Q, hQ⟩ := L.closed₂.2.1
    have hq : (n.2 : ℝ) • latticePoint Q = latticePoint (n.2 • Q) := by
      simp [latticePoint]
    rw [lift₂, lift₂, L.sheet₂_add_int, apply_add_intCast hQ, hq]
    exact dev_mul_add _ _ (L.closed₂.2.2 t) _
  have hn' : L.period₁ ^ n.1 * g = g * L.period₂ ^ n.2 := hn
  rw [otherLine, otherLine, e, ← act_mul _ _ hm, ← hn',
    act_mul _ _ hm, Φ.shift_zpow _ (L.act_lift₂_mem g t)]

/-- A bigon is, in the chart, an immersed lens with one side on the axis and the other running
along the line without turning back. -/
theorem exists_axisLens_of_isBigon (hΦ : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0)) (h : ContDiff ℝ ∞ γ)
    (h' : ContDiff ℝ ∞ γ') (ht : IsTransverse γ γ') {s s' t t' : ℝ}
    (hb : IsBigon γ γ' s s' t t') (hg : L.label (s, t) = g) :
    ∃ (f : ℝ × ℝ → ℝ × ℝ) (φ ψ : ℝ → ℝ), IsAxisLens f ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      φ (-1) = s ∧ φ 1 = s' ∧ ψ (-1) = t ∧ ψ 1 = t' ∧ InjOn ψ (Icc (-1) 1) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -lensHeight u) = (φ u, 0) ∧
        f (upperPoint u) = L.otherLine Φ g (ψ u) := by
  obtain ⟨F, φ, ψ, hF, hFd, hφ, hψ, hφ₀, hφ₁, hψ₀, hψ₁, himm, hside⟩ :=
    L.exists_lensLift_of_isBigon hb
  rw [hg] at hside
  set f : ℝ × ℝ → ℝ × ℝ := fun z => Φ.toFun (F z)
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun z =>
    (Φ.contDiffAt_toFun _ (hFd z)).comp z hF.contDiffAt
  have hj : ∀ z ∈ lens, 0 < planeJacobian f z := fun z hz => by
    rw [planeJacobian, show f = Φ.toFun ∘ F from rfl,
      cross_fderiv_comp ((Φ.contDiffAt_toFun _ (hFd z)).differentiableAt (by simp))
        (hF.differentiable (by simp) z)]
    exact mul_pos (Φ.cross_pos_toFun (hFd z)) (himm z hz)
  have hlow : ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -lensHeight u) = (φ u, 0) := fun u hu => by
    simp only [f, (hside u hu).1, hΦ]
  have hup : ∀ u ∈ Icc (-1 : ℝ) 1, f (upperPoint u) = L.otherLine Φ g (ψ u) := fun u hu => by
    show Φ.toFun (F (u, lensHeight u)) = _
    rw [(hside u hu).2]
    rfl
  have hspeed : ∀ u ∈ Icc (-1 : ℝ) 1, fderiv ℝ f (upperPoint u) (sideDirection u) =
      deriv ψ u • deriv (L.otherLine Φ g) (ψ u) := fun u hu => by
    have h1 := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_upperPoint u)).hasDerivWithinAt (s := Icc (-1 : ℝ) 1)
    have h2 := (((L.contDiff_otherLine Φ g h').differentiable (by simp) (ψ u)).hasDerivAt.scomp u
      (hψ.differentiable (by simp) u).hasDerivAt).hasDerivWithinAt (s := Icc (-1 : ℝ) 1)
    exact (uniqueDiffOn_Icc (by norm_num) u hu).eq_deriv (Icc (-1 : ℝ) 1) h1
      (h2.congr (fun w hw => hup w hw) (hup u hu))
  have hne : ∀ u ∈ Icc (-1 : ℝ) 1, deriv ψ u ≠ 0 := fun u hu e => by
    obtain ⟨E, hE⟩ := exists_fderiv_equiv (hj _ (upperPoint_mem_lens hu))
    have := hspeed u hu
    rw [e, zero_smul, ← hE] at this
    simpa [sideDirection] using congrArg Prod.fst (E.map_eq_zero_iff.1 this)
  refine ⟨f, φ, ψ, ⟨hf, hj, fun u hu => by rw [hlow u hu], fun u hu h0 => ?_⟩, hφ, hψ, hφ₀, hφ₁,
    hψ₀, hψ₁, ?_, fun u hu => ⟨hlow u hu, hup u hu⟩⟩
  · rw [hup u hu] at h0
    rw [hspeed u hu, Prod.smul_snd, smul_eq_mul]
    exact mul_ne_zero (hne u hu) (L.snd_deriv_otherLine_ne hΦ h h' ht h0)
  · rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (-1 : ℝ) 1)
      (fun u _ => ((hψ.differentiable (by simp) u).hasDerivAt.hasDerivWithinAt)) hne with hl | hl
    · exact (strictAntiOn_of_deriv_neg (convex_Icc _ _) hψ.continuous.continuousOn
        fun u hu => hl u (interior_subset hu)).injOn
    · exact (strictMonoOn_of_deriv_pos (convex_Icc _ _) hψ.continuous.continuousOn
        fun u hu => hl u (interior_subset hu)).injOn

/-- An immersed lens in the chart with one side on the axis and the other on the line is a
bigon. -/
theorem isBigon_of_axisLens (hΦ : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0))
    {f : ℝ × ℝ → ℝ × ℝ} {φ ψ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hj : ∀ z ∈ lens, 0 < planeJacobian f z) (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hside : ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -lensHeight u) = (φ u, 0) ∧
      f (upperPoint u) = L.otherLine Φ g (ψ u)) :
    IsBigon γ γ' (φ (-1)) (φ 1) (ψ (-1)) (ψ 1) := by
  refine L.isBigon_of_lensLift (g := g) (F := fun z => Φ.invFun (f z))
    (Φ.contDiff_invFun.comp hf) (fun z => Φ.invFun_mem _) hφ hψ (fun z hz => ?_)
    fun u hu => ⟨?_, ?_⟩
  · rw [show (fun z => Φ.invFun (f z)) = Φ.invFun ∘ f from rfl,
      cross_fderiv_comp (Φ.contDiff_invFun.differentiable (by simp) _)
        (hf.differentiable (by simp) z)]
    exact mul_pos (Φ.cross_pos _) (hj z hz)
  · simp only [(hside u hu).1, ← hΦ, Φ.left_inv _ (L.isEquivariantCurve_lift₁.2.1 _)]
  · show Φ.invFun (f (upperPoint u)) = _
    rw [(hside u hu).2, otherLine, Φ.left_inv _ (L.act_lift₂_mem g _)]

end BorderedFloer.CurveFloer.LiftedPair
