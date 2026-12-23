/-
The flow over the plane along the surface near the rim of a window.
-/
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Embedding
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RimPoints
import Canon.Lemmas.FloerLinks.Adapted.Proofs.RunsAlongMap
import Canon.FoamCategories.Ball.Proofs.Spliced.SurfaceFlow

/-!
# The flow of a window near its rim

In every window a flow of space at unit speed in time, over one of the plane that keeps the disc,
runs along the surface near the rim.  From the first time to the last it carries the first slice
there forwards onto the last and each end on the rim along the surface.

## Main definitions

* `Canon.LinkCobordism.RimFlow`: the flow.

## Main results

* `Canon.LinkCobordism.IsWindow.exists_rimFlow`: **every window has one.**
* `Canon.LinkCobordism.RimFlow.exists_agreesOn`: it carries the first slice onto the last there.
-/

noncomputable section

open Set Filter Function FoamCat
open FloerLinks.MorseFlat (discFun mem_roundDisc_iff_discFun continuous_discFun)
open scoped Topology ContDiff NNReal

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link}

/-- A flow at unit speed in time over one of the plane that keeps the disc, tangent to the surface
near the rim from `a` to `b`. -/
structure RimFlow (G : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r a b : ℝ) where
  /-- The flow. -/
  space : ℝ → SpaceTime → SpaceTime
  /-- The flow of the plane and the time. -/
  plane : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ
  /-- The velocity in space. -/
  velocity : SpaceTime → EuclideanSpace ℝ (Fin 3)
  contDiff_velocity : ContDiff ℝ ∞ velocity
  lipschitz_velocity : ∃ K : ℝ≥0, LipschitzWith K velocity
  bounded_velocity : ∃ B, ∀ p, ‖velocity p‖ ≤ B
  contDiff_space : ContDiff ℝ ∞ fun z : ℝ × SpaceTime => space z.1 z.2
  space_zero : ∀ p, space 0 p = p
  space_add : ∀ s t p, space (s + t) p = space s (space t p)
  space_time : ∀ t p, (space t p).2 = p.2 + t
  hasDerivAt_space : ∀ p t, HasDerivAt (fun v => space v p) (velocity (space t p), 1) t
  contDiff_plane : ContDiff ℝ ∞ fun z : ℝ × ((ℝ × ℝ) × ℝ) => plane z.1 z.2
  plane_zero : ∀ x, plane 0 x = x
  plane_add : ∀ s t x, plane (s + t) x = plane s (plane t x)
  plane_time : ∀ t x, (plane t x).2 = x.2 + t
  shadowTime_space : ∀ t p, shadowTime (space t p) = plane t (shadowTime p)
  plane_mem_iff : ∀ t x, (plane t x).1 ∈ roundDisc c r ↔ x.1 ∈ roundDisc c r
  plane_mem_open_iff : ∀ t x, (plane t x).1 ∈ openRoundDisc c r ↔ x.1 ∈ openRoundDisc c r
  /-- Where it is tangent to the surface. -/
  near : Set SpaceTime
  isOpen_near : IsOpen near
  tangent_near : ∀ p ∈ G.carrier, p ∈ near →
    ((velocity p, 1) : SpaceTime) ∈ tangentSpan G.carrier p
  rim_mem_near : ∀ p : SpaceTime,
    (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → p.2 ∈ Icc a b → p ∈ near

/-- **Every window has a flow along the surface near its rim.** -/
theorem IsWindow.exists_rimFlow {G : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
    (hwin : G.IsWindow c r a b) : Nonempty (G.RimFlow c r a b) := by
  have hr := hwin.radius_pos
  set R : Set (ℝ × ℝ) := {P | (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2 = r ^ 2}
  have hRcl : IsClosed R := isClosed_eq (by fun_prop) continuous_const
  have hgen : ∀ τ ∈ Icc a b, G.IsGenericOver τ R := fun τ hτ => by
    refine ⟨fun p ⟨hp, hpt, hpR⟩ => ⟨fun hcrit => ?_,
      fun v hv hv2 hsh => hwin.rim_transverse p hp (hpt ▸ hτ) hpR v hv hv2 ?_⟩,
      fun p ⟨hp, hpt, hpR⟩ q ⟨hq, hqt, _⟩ he hne => absurd
        (hwin.rim_injective p hp q hq (hpt ▸ hτ) hpR (hpt.trans hqt.symm) he) hne,
      fun p ⟨hp, hpt, hpR⟩ q ⟨hq, hqt, _⟩ _ _ he _ =>
        .inl (hwin.rim_injective p hp q hq (hpt ▸ hτ) hpR (hpt.trans hqt.symm) he)⟩
    · -- the radial speed would be injective on the tangent plane
      obtain ⟨v₀, v₁, hli, hspan, -⟩ := G.exists_curves hp
      have h0 : v₀ ∈ tangentSpan G.carrier p := hspan ▸ Submodule.subset_span (mem_insert _ _)
      have h1 : v₁ ∈ tangentSpan G.carrier p :=
        hspan ▸ Submodule.subset_span (mem_insert_of_mem _ rfl)
      set rad : SpaceTime → ℝ :=
        fun v => (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 with hrad
      have key := hwin.rim_transverse p hp (hpt ▸ hτ) hpR
      have h01 : rad v₁ • v₀ + (-rad v₀) • v₁ = 0 := by
        refine key _ (add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
          (by simp [hcrit.2 _ h0, hcrit.2 _ h1]) ?_
        simp only [hrad, Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hz := (LinearIndependent.pair_iff.1 hli _ _ h01).2
      exact hli.ne_zero 0 (key v₀ h0 (hcrit.2 _ h0) (neg_eq_zero.1 hz))
    · obtain ⟨e0, e1⟩ := Prod.mk.inj hsh
      rw [e0, e1]
      ring
  -- the velocity of the plane
  obtain ⟨ρ, hρr, hρ⟩ : ∃ ρ, r < ρ ∧ ∀ p ∈ G.carrier, shadowPoint p ∈ openRoundDisc c ρ := by
    obtain ⟨M, hM⟩ := G.isCompact.bddAbove_image (f := fun p : SpaceTime =>
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2) (by fun_prop : Continuous _).continuousOn
    refine ⟨r + |M| + 1, by linarith [abs_nonneg M], fun p hp => ?_⟩
    have h := hM (mem_image_of_mem _ hp)
    show (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 < (r + |M| + 1) ^ 2
    nlinarith [le_abs_self M, abs_nonneg M]
  obtain ⟨X, OX, hX, hXc, hOX, hZX, hrim, -, hXtan⟩ := exists_planeField hwin.rim_transverse
    hwin.rim_injective (fun p hp _ => hρ p hp)
    (fun P hP => lt_of_le_of_lt (α := ℝ) hP (pow_lt_pow_left₀ hρr hr.le two_ne_zero))
    hRcl hgen
  obtain ⟨w, W, hw, hwc, hW, hZW, hwtan⟩ := G.exists_heightField hX
    (hRcl.prod isClosed_Icc) hOX hZX (fun p hp hpZ => (hgen _ hpZ.2).1 p ⟨hp, rfl, hpZ.1⟩) hXtan
  obtain ⟨KX, hKX⟩ := (hX.of_le (by simp) : ContDiff ℝ 1 X).lipschitzWith_of_hasCompactSupport
    hXc one_ne_zero
  obtain ⟨BX, hBX⟩ := hXc.exists_bound_of_continuous hX.continuous
  obtain ⟨P, hPs, hP0, hPa, hP, hPt⟩ := exists_unitSpeedFlow hX hKX hBX
  obtain ⟨hopen, hclosed, -⟩ := keepsDisc_of_tangent hX hXc hr hrim hPs.continuous hP0 hP
  -- the flow over it
  obtain ⟨Kw, hKw⟩ := (hw.of_le (by simp) : ContDiff ℝ 1 w).lipschitzWith_of_hasCompactSupport
    hwc one_ne_zero
  obtain ⟨Bw, hBw⟩ := hwc.exists_bound_of_continuous hw.continuous
  let ι : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => !₂[z.1.1, z.1.2, z.2]
        map_add' := fun y z => by ext j; fin_cases j <;> simp
        map_smul' := fun s z => by ext j; fin_cases j <;> simp }
  let u : SpaceTime → EuclideanSpace ℝ (Fin 3) := fun p => ι (X (shadowTime p), w p)
  have hu : ContDiff ℝ ∞ u := ι.contDiff.comp ((hX.comp shadowTime.contDiff).prodMk hw)
  have hKu : LipschitzWith (‖ι‖₊ * max (KX * ‖shadowTime‖₊) Kw) u :=
    ι.lipschitz.comp ((hKX.comp shadowTime.lipschitz).prodMk hKw)
  have hBu : ∀ p, ‖u p‖ ≤ ‖ι‖ * max BX Bw := fun p =>
    (ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left (max_le_max (hBX _) (hBw _)) (norm_nonneg _))
  obtain ⟨Ψ, hΨs, hΨ0, hΨa, hΨ, hΨt⟩ := exists_unitSpeedFlow hu hKu hBu
  have hlift : ∀ p, ((u p, 1) : SpaceTime) = liftVelocity (X (shadowTime p)) (w p) := fun p => rfl
  have hKV : LipschitzWith KX fun x => (X x, (1 : ℝ)) := LipschitzWith.of_dist_le_mul fun p q => by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hKX.dist_le_mul p q
  have hproj : ∀ t p, shadowTime (Ψ t p) = P t (shadowTime p) := fun t p => congrFun
    (integralCurve_unique hKV (γ := fun t => shadowTime (Ψ t p))
      (δ := fun t => P t (shadowTime p)) (fun v => by
        have h := shadowTime.hasFDerivAt.comp_hasDerivAt v (hΨ p v)
        rwa [hlift, shadowTime_liftVelocity] at h)
      (hP _) (t₀ := 0) (by simp [hΨ0, hP0])) t
  exact ⟨{
    space := Ψ
    plane := P
    velocity := u
    contDiff_velocity := hu
    lipschitz_velocity := ⟨_, hKu⟩
    bounded_velocity := ⟨_, hBu⟩
    contDiff_space := hΨs
    space_zero := hΨ0
    space_add := hΨa
    space_time := hΨt
    hasDerivAt_space := hΨ
    contDiff_plane := hPs
    plane_zero := hP0
    plane_add := hPa
    plane_time := hPt
    shadowTime_space := hproj
    plane_mem_iff := hclosed
    plane_mem_open_iff := hopen
    near := W
    isOpen_near := hW
    tangent_near := fun p hp hpW => by rw [hlift]; exact hwtan p hp hpW
    rim_mem_near := fun p hp hpt => hZW ⟨hp, hpt⟩ }⟩

namespace RimFlow

variable {G : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} (F : G.RimFlow c r a b)

/-- How far from the rim, in signed squared distance, the flow takes a point by the last time. -/
def gap (p : SpaceTime) : ℝ := discFun c r (F.plane (b - p.2) (shadowTime p)).1

theorem contDiff_gap : ContDiff ℝ ∞ F.gap := by
  have h : ContDiff ℝ ∞ fun p : SpaceTime => (F.plane (b - p.2) (shadowTime p)).1 :=
    (F.contDiff_plane.comp ((contDiff_const.sub contDiff_snd).prodMk shadowTime.contDiff)).fst
  exact ((h.fst.sub contDiff_const).pow 2).add ((h.snd.sub contDiff_const).pow 2)
    |>.sub contDiff_const

theorem gap_space (t : ℝ) (p : SpaceTime) : F.gap (F.space t p) = F.gap p := by
  show discFun c r (F.plane (b - (F.space t p).2) (shadowTime (F.space t p))).1 = _
  rw [F.shadowTime_space, F.space_time, ← F.plane_add, show b - (p.2 + t) + t = b - p.2 by ring]
  rfl

theorem gap_at_end (x : EuclideanSpace ℝ (Fin 3)) : F.gap (x, b) = discFun c r (x 0, x 1) := by
  simp [gap, F.plane_zero, shadowTime_apply, shadowPoint]

theorem mem_iff_gap (p : SpaceTime) :
    (shadowPoint p ∈ roundDisc c r ↔ F.gap p ≤ 0) ∧
      (shadowPoint p ∈ openRoundDisc c r ↔ F.gap p < 0) :=
  ⟨(F.plane_mem_iff (b - p.2) (shadowTime p)).symm.trans mem_roundDisc_iff_discFun,
    (F.plane_mem_open_iff (b - p.2) (shadowTime p)).symm.trans
      (sub_neg (b := r ^ 2) (a := ((F.plane (b - p.2) (shadowTime p)).1.1 - c.1) ^ 2 +
        ((F.plane (b - p.2) (shadowTime p)).1.2 - c.2) ^ 2)).symm⟩

theorem sq_eq_of_gap_eq_zero {p : SpaceTime} (h : F.gap p = 0) :
    (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 :=
  le_antisymm (α := ℝ) ((F.mem_iff_gap p).1.2 h.le)
    (not_lt.1 fun h' => ((F.mem_iff_gap p).2.1 h').ne h)

/-- The flow, as one along the surface near the rim. -/
def surfaceFlow : G.SurfaceFlow F.near where
  flow := F.space
  velocity := F.velocity
  contDiff_velocity := F.contDiff_velocity
  contDiff_flow := F.contDiff_space
  flow_zero := F.space_zero
  flow_add := F.space_add
  hasDerivAt_flow := F.hasDerivAt_space
  flow_time := F.space_time
  isOpen := F.isOpen_near
  tangent := F.tangent_near

/-- Where the gap is small the surface lies near the rim. -/
theorem exists_band : ∃ ε > 0, ∀ q ∈ G.carrier, q.2 ∈ Icc a b → |F.gap q| < ε → q ∈ F.near := by
  set Q : Set SpaceTime := {q ∈ G.carrier | q.2 ∈ Icc a b ∧ q ∉ F.near}
  have hQc : IsCompact Q := G.isCompact.of_isClosed_subset
    (G.isCompact.isClosed.inter ((isClosed_Icc.preimage continuous_snd).inter
      F.isOpen_near.isClosed_compl)) fun p hp => hp.1
  rcases eq_empty_or_nonempty Q with he | hne
  · exact ⟨1, one_pos, fun q hq hqt _ => by_contra fun h =>
      (he.subset (show q ∈ Q from ⟨hq, hqt, h⟩) : q ∈ (∅ : Set SpaceTime))⟩
  · obtain ⟨q₀, hq₀, hmin⟩ := hQc.exists_isMinOn hne F.contDiff_gap.continuous.abs.continuousOn
    exact ⟨|F.gap q₀|,
      abs_pos.2 fun h => hq₀.2.2 (F.rim_mem_near _ (F.sq_eq_of_gap_eq_zero h) hq₀.2.1),
      fun q hq hqt hlt => by_contra fun h => hlt.not_ge (hmin ⟨hq, hqt, h⟩)⟩

/-- Orbits near the rim stay on the surface. -/
theorem mem_of_band (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) {ε : ℝ}
    (hε : ∀ q ∈ G.carrier, q.2 ∈ Icc a b → |F.gap q| < ε → q ∈ F.near) {p : SpaceTime}
    (hp : p ∈ G.carrier) (ht : p.2 ∈ Icc a b) (hgap : |F.gap p| < ε) {σ : ℝ}
    (hσ : σ ∈ Icc a b) : F.space (σ - p.2) p ∈ G.carrier ∧ F.space (σ - p.2) p ∈ F.near :=
  F.surfaceFlow.mem_of_cylinder hab hsub (D := {q | |F.gap q| < ε}) hε
    (fun t q hq => show |F.gap (F.space t q)| < ε by rwa [F.gap_space]) hp ht hgap σ hσ

/-- The motion of space from the first time to the last. -/
def carry : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := (F.space (b - a) (x, a)).1
  invFun y := (F.space (a - b) (y, b)).1
  left_inv x := by
    show (F.space (a - b) ((F.space (b - a) (x, a)).1, b)).1 = x
    rw [show ((F.space (b - a) (x, a)).1, b) = F.space (b - a) (x, a) from
      Prod.ext rfl (by simp [F.space_time]), ← F.space_add, sub_add_sub_cancel, sub_self,
      F.space_zero]
  right_inv y := by
    show (F.space (b - a) ((F.space (a - b) (y, b)).1, a)).1 = y
    rw [show ((F.space (a - b) (y, b)).1, a) = F.space (a - b) (y, b) from
      Prod.ext rfl (by simp [F.space_time]), ← F.space_add, sub_add_sub_cancel, sub_self,
      F.space_zero]
  continuous_toFun := (F.contDiff_space.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst
  continuous_invFun := (F.contDiff_space.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst

/-- The motion of the plane under it. -/
def planeCarry : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun P := (F.plane (b - a) (P, a)).1
  invFun P := (F.plane (a - b) (P, b)).1
  left_inv P := by
    show (F.plane (a - b) ((F.plane (b - a) (P, a)).1, b)).1 = P
    rw [show ((F.plane (b - a) (P, a)).1, b) = F.plane (b - a) (P, a) from
      Prod.ext rfl (by simp [F.plane_time]), ← F.plane_add, sub_add_sub_cancel, sub_self,
      F.plane_zero]
  right_inv P := by
    show (F.plane (b - a) ((F.plane (a - b) (P, b)).1, a)).1 = P
    rw [show ((F.plane (a - b) (P, b)).1, a) = F.plane (a - b) (P, b) from
      Prod.ext rfl (by simp [F.plane_time]), ← F.plane_add, sub_add_sub_cancel, sub_self,
      F.plane_zero]
  continuous_toFun := (F.contDiff_plane.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst
  continuous_invFun := (F.contDiff_plane.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst

theorem contDiff_carry : ContDiff ℝ ∞ F.carry ∧ ContDiff ℝ ∞ F.carry.symm :=
  ⟨contDiff_fst.comp (F.contDiff_space.comp
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))),
  contDiff_fst.comp (F.contDiff_space.comp
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))⟩

theorem contDiff_planeCarry : ContDiff ℝ ∞ F.planeCarry ∧ ContDiff ℝ ∞ F.planeCarry.symm :=
  ⟨contDiff_fst.comp (F.contDiff_plane.comp
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))),
  contDiff_fst.comp (F.contDiff_plane.comp
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))⟩

private theorem injective_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₜ E) (h : ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm) (x : E) :
    Injective (fderiv ℝ e x) := by
  have hid := fderiv_comp x (h.2.differentiable (by simp) (e x)) (h.1.differentiable (by simp) x)
  rw [e.symm_comp_self, fderiv_id] at hid
  exact LeftInverse.injective (g := fderiv ℝ e.symm (e x)) fun v => (congr($hid v)).symm

theorem injective_fderiv_carry (x : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ F.carry x) :=
  injective_fderiv _ F.contDiff_carry x

theorem injective_fderiv_planeCarry (P : ℝ × ℝ) : Injective (fderiv ℝ F.planeCarry P) :=
  injective_fderiv _ F.contDiff_planeCarry P

theorem planeProj_carry (x : EuclideanSpace ℝ (Fin 3)) :
    planeProj (F.carry x) = F.planeCarry (planeProj x) :=
  congrArg Prod.fst (F.shadowTime_space (b - a) (x, a))

theorem exists_isotopy : ∃ ψ : FoamCat.PlaneIsotopy, ∀ P, ψ.toFun 1 P = F.planeCarry P := by
  have hc := F.contDiff_plane.continuous
  have h1 : ∀ τ (P : ℝ × ℝ), (F.plane (-τ) ((F.plane τ (P, a)).1, a + τ)).1 = P := fun τ P => by
    rw [show ((F.plane τ (P, a)).1, a + τ) = F.plane τ (P, a) from
      Prod.ext rfl (by rw [F.plane_time]), ← F.plane_add, neg_add_cancel, F.plane_zero]
  have h2 : ∀ τ (P : ℝ × ℝ), (F.plane τ ((F.plane (-τ) (P, a + τ)).1, a)).1 = P := fun τ P => by
    rw [show ((F.plane (-τ) (P, a + τ)).1, a) = F.plane (-τ) (P, a + τ) from
      Prod.ext rfl (by rw [F.plane_time]; ring), ← F.plane_add, add_neg_cancel, F.plane_zero]
  refine ⟨⟨fun v => ⟨⟨fun P => (F.plane (v * (b - a)) (P, a)).1,
      fun P => (F.plane (-(v * (b - a))) (P, a + v * (b - a))).1, h1 _, h2 _⟩,
      (hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst,
      (hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).fst⟩,
    (hc.comp ((continuous_fst.mul continuous_const).prodMk
      (continuous_snd.prodMk continuous_const))).fst, fun P => ?_⟩, fun P => ?_⟩
  · show (F.plane (0 * (b - a)) (P, a)).1 = P
    rw [zero_mul, F.plane_zero]
  · show (F.plane (1 * (b - a)) (P, a)).1 = _
    rw [one_mul]
    rfl

theorem planeCarry_mem_iff (P : ℝ × ℝ) :
    F.planeCarry P ∈ roundDisc c r ↔ P ∈ roundDisc c r :=
  F.plane_mem_iff (b - a) (P, a)

theorem image_roundDisc : F.planeCarry '' roundDisc c r = roundDisc c r := by
  ext P
  refine ⟨fun ⟨Q, hQ, e⟩ => e ▸ (F.planeCarry_mem_iff Q).2 hQ, fun hP => ?_⟩
  exact ⟨F.planeCarry.symm P, (F.planeCarry_mem_iff _).1
    (by rwa [F.planeCarry.apply_symm_apply]), F.planeCarry.apply_symm_apply P⟩

theorem carry_lt (hab : a < b) {x y : EuclideanSpace ℝ (Fin 3)}
    (hxy : planeProj x = planeProj y) (hlt : x 2 < y 2) : F.carry x 2 < F.carry y 2 := by
  by_contra h
  have hc : ∀ z : EuclideanSpace ℝ (Fin 3),
      Continuous fun σ => (F.space (σ - a) (z, a)).1 2 := fun z =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (F.contDiff_space.continuous.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).fst
  obtain ⟨σ, -, hσ⟩ := intermediate_value_Icc' hab.le ((hc y).sub (hc x)).continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨sub_nonpos.2 (not_lt.1 h), by
      simpa [F.space_zero] using hlt.le⟩)
  have hsh : shadowTime ((x, a) : SpaceTime) = shadowTime ((y, a) : SpaceTime) :=
    Prod.ext hxy rfl
  have hq : F.space (σ - a) (x, a) = F.space (σ - a) (y, a) := by
    have h := congrArg (F.plane (σ - a)) hsh
    rw [← F.shadowTime_space, ← F.shadowTime_space, shadowTime_apply, shadowTime_apply] at h
    obtain ⟨h01, ht⟩ := Prod.mk.inj h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h01
    refine Prod.ext ?_ ht
    ext j
    fin_cases j
    exacts [h0, h1, (sub_eq_zero.1 hσ).symm]
  have e : x = y := by
    simpa [← F.space_add, F.space_zero] using congrArg (fun p => (F.space (a - σ) p).1) hq
  exact hlt.ne (by rw [e])

/-- The ends on the rim are carried along the surface. -/
theorem carry_rim (hwin : G.IsWindow c r a b) {L' : Link} (hL' : G.IsSliceAt b L')
    {ξ : ℝ → EuclideanSpace ℝ (Fin 3)} (hξ : ContinuousOn ξ (Icc a b))
    (hmem : ∀ τ ∈ Icc a b, (ξ τ, τ) ∈ G.carrier ∧ (ξ τ 0 - c.1) ^ 2 + (ξ τ 1 - c.2) ^ 2 = r ^ 2) :
    F.carry (ξ a) = ξ b := by
  have hb := right_mem_Icc.2 hwin.lt.le
  obtain ⟨ε, hε, hband⟩ := F.exists_band
  set g : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ => (F.space (b - σ) (ξ σ, σ)).1
  set S : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z | z ∈ L'.image ∧ discFun c r (z 0, z 1) = 0} with hS
  have hmaps : MapsTo g (Icc a b) S := fun σ hσ => by
    obtain ⟨hc, hr⟩ := hmem σ hσ
    have hgt : ((g σ, b) : SpaceTime) = F.space (b - σ) (ξ σ, σ) :=
      Prod.ext rfl (by simp [F.space_time])
    have hzero : F.gap (ξ σ, σ) = 0 := le_antisymm ((F.mem_iff_gap _).1.1 (le_of_eq hr))
      (not_lt.1 fun h => (show _ < _ from (F.mem_iff_gap ((ξ σ, σ) : SpaceTime)).2.2 h).ne hr)
    refine ⟨hL'.1.subset ?_, ?_⟩
    · show ((g σ, b) : SpaceTime) ∈ G.carrier
      rw [hgt]
      exact (F.mem_of_band hwin.lt hwin.subset hband hc hσ (by rwa [hzero, abs_zero]) hb).1
    · rw [← F.gap_at_end, hgt, F.gap_space, hzero]
  have hfin : S.Finite := by
    have hcross := FloerLinks.Adapted.crossesRim_of_rim hwin.radius_pos hwin.rim_transverse
      hwin.rim_injective hb hL'
    have hpar : ∀ z ∈ L'.image, ∃ i t,
        Knot.Link.ofPeriodOne L' (Equiv.refl _) i t = z := fun z hz => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
      exact ⟨i, 2 * Real.pi * t, by
        rw [Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ (by positivity), Equiv.refl_apply]⟩
    refine Set.Finite.of_finite_image (f := planeProj) (hcross.finite_rimPoints.subset ?_) ?_
    · rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩
      obtain ⟨i, t, rfl⟩ := hpar z hz
      exact ⟨i, t, rfl, h0⟩
    · rintro z ⟨hz, h0⟩ z' ⟨hz', -⟩ he
      obtain ⟨i, t, rfl⟩ := hpar z hz
      obtain ⟨j, u, rfl⟩ := hpar z' hz'
      exact hcross.injective i j t u he
        ((FloerLinks.MorseFlat.mem_frontier_iff_discFun hwin.radius_pos.ne').2 h0)
  have hg : ContinuousOn g (Icc a b) := (F.contDiff_space.continuous.comp_continuousOn
    ((continuousOn_const.sub continuousOn_id).prodMk (hξ.prodMk continuousOn_id))).fst
  calc F.carry (ξ a) = g a := rfl
    _ = g b := isPreconnected_Icc.constant_of_mapsTo hfin.isDiscrete hg hmaps
      (left_mem_Icc.2 hwin.lt.le) hb
    _ = ξ b := by simp [g, F.space_zero]

/-- Near the rim the carried first slice is the last. -/
theorem exists_agreesOn (hwin : G.IsWindow c r a b) : ∃ ε > 0, ∀ U V : Link,
    G.IsSliceAt a U → G.IsSliceAt b V →
      (U.embedded F.contDiff_carry.1 F.carry.injective F.injective_fderiv_carry).AgreesOn V
        {P | |discFun c r P| < ε} := by
  obtain ⟨ε, hε, hband⟩ := F.exists_band
  refine ⟨ε, hε, fun U V hU hV => ⟨fun y hy => ?_, fun i s hs j t hjt => ?_⟩⟩
  · set x := F.carry.symm y with hx
    have himage : (U.embedded F.contDiff_carry.1 F.carry.injective F.injective_fderiv_carry).image =
        F.carry '' U.image :=
      (iUnion_congr fun i => range_comp F.carry (U.curve i)).trans image_iUnion.symm
    have hsp : F.space (b - a) (x, a) = (y, b) :=
      Prod.ext (F.carry.apply_symm_apply y) (by simp [F.space_time])
    have hgap : |F.gap (y, b)| < ε := by rw [F.gap_at_end]; exact hy
    rw [himage, ← hV.1, ← F.carry.apply_symm_apply y, F.carry.injective.mem_set_image, ← hx,
      ← hU.1]
    show (F.carry x, b) ∈ G.carrier ↔ (x, a) ∈ G.carrier
    rw [hx, F.carry.apply_symm_apply, ← hx]
    constructor <;> intro h
    · have h' := (F.mem_of_band hwin.lt hwin.subset hband h (right_mem_Icc.2 hwin.lt.le) hgap
        (left_mem_Icc.2 hwin.lt.le)).1
      rw [← hsp, F.space_time, show a + (b - a) = b by ring, ← F.space_add,
        sub_add_sub_cancel, sub_self, F.space_zero] at h'
      exact h'
    · have h' := (F.mem_of_band hwin.lt hwin.subset hband h (left_mem_Icc.2 hwin.lt.le)
        (by rw [← F.gap_space (b - a), hsp]; exact hgap) (right_mem_Icc.2 hwin.lt.le)).1
      rwa [show F.space (b - ((x, a) : SpaceTime).2) (x, a) = (y, b) from hsp] at h'
  · have hgap : |F.gap (U.curve i s, a)| < ε := by
      rw [← F.gap_space (b - a), show F.space (b - a) (U.curve i s, a) =
        (F.carry (U.curve i s), b) from Prod.ext rfl (by simp [F.space_time]), F.gap_at_end]
      exact hs
    obtain ⟨k, hk, hd⟩ := F.surfaceFlow.exists_forward hwin.lt hwin.subset hU hV (i := i) (s := s)
      (fun σ hσ => (F.mem_of_band hwin.lt hwin.subset hband (p := (U.curve i s, a))
        (hU.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)) (left_mem_Icc.2 hwin.lt.le) hgap hσ).2)
      (j := j) (t := t) hjt
    exact ⟨k, hk, hd.deriv⟩

end RimFlow

end Canon.LinkCobordism

end
