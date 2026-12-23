import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveIso
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.TurnedSegment

/-!
# Connected framed 1-bordisms up to the number of turns

Let `N n` be framed 1-bordisms on one connected curve which differ by turning the framing `n`
times on a segment of that curve. Every framing of that curve with positive change of frame has a
continuous angle along it, whose variation is made zero by turning on the segment. Hence every
connected framed 1-bordism with the same ends is isomorphic to some `N n`.

## Main definitions

* `CobordismLow.FramedBordism.IsTurnedAt`: turned a number of times on a segment.

## Main results

* `CobordismLow.FramedBordism.exists_isTurningAngle_of_turned`: the number of turns.
* `CobordismLow.FramedBordism.exists_iso_of_turned`: connected bordisms up to isomorphism.
-/

open Set Filter Topology Function Real CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface
open Canon (MooreBordism)

namespace FramedBordism

variable {X Y : FramedPoints} {M M₀ : FramedBordism X Y}

/-- `N` is `M` with its framing turned `n` times on the segment of times from `a` to `a + 1 / 2`
over `y`, which lies strictly between the two ends of `M`. -/
structure IsTurnedAt (M N : FramedBordism X Y) (a : ℝ) (y : Ambient) (n : ℤ) : Prop where
  carrier_eq : N.toSurface.carrier = M.toSurface.carrier
  pos : 0 < a
  lt_length : a + 1 / 2 < M.length
  mem : ∀ s ∈ Ioo a (a + 1 / 2), (s, y) ∈ M.curve
  frame : ∀ q : SurfaceSpace,
    N.toSurface.frame q = recombine (rotation2 (turnAt a y n q.2)) (M.toSurface.frame q)

/-- The change of frame from a turned bordism. -/
theorem IsTurnedAt.changeMatrix_eq {N : FramedBordism X Y} {a : ℝ} {y : Ambient} {n : ℤ}
    (h : IsTurnedAt M N a y n) (hc : M.toSurface.carrier = M₀.toSurface.carrier)
    {q : SurfaceSpace} (hq : q ∈ M.toSurface.carrier) :
    changeMatrix N.toSurface M₀.toSurface q =
      mul2 (changeMatrix M.toSurface M₀.toSurface q) (rotation2 (-turnAt a y n q.2)) :=
  FramedSurface.changeMatrix_eq (S := N.toSurface) (h.carrier_eq ▸ hq) (by
    rw [h.frame, recombine_mul2, ← recombine_mul2 (rotation2 (-turnAt a y n q.2)),
      mul2_rotation2, neg_add_cancel, rotation2_zero, recombine_one2,
      recombine_changeMatrix hc])

/-- A continuous angle along the curve of the change of frame from a turned bordism which is zero
far out joins the two bordisms. -/
theorem IsTurnedAt.isTurningAngle {N : FramedBordism X Y} {a : ℝ} {y : Ambient} {n : ℤ}
    (h : IsTurnedAt M N a y n) (hc : M.toSurface.carrier = M₀.toSurface.carrier)
    (hdet : ∀ q ∈ M.toSurface.carrier, 0 < det2 (changeMatrix M.toSurface M₀.toSurface q))
    {ψ : ℝ × Ambient → ℝ} (hψ : ContinuousOn ψ M.curve)
    (hang : ∀ x ∈ M.curve, IsAngle (mul2 (changeMatrix M.toSurface M₀.toSurface ((0 : ℝ), x))
      (rotation2 (-turnAt a y n x))) (ψ x))
    {u v : ℝ} (hu : 0 < u) (hz : ∀ x ∈ M.curve, (x.1 < u ∨ v < x.1) → ψ x = 0) :
    IsTurningAngle N M₀ ψ := by
  have hcurve : N.curve = M.curve := by
    ext x
    exact Set.ext_iff.1 h.carrier_eq _
  refine ⟨h.carrier_eq.trans hc, fun q hq ↦ ?_, hcurve ▸ hψ, fun q hq ↦ ?_,
    u, v, hu, hcurve ▸ hz⟩
  · rw [h.changeMatrix_eq hc (h.carrier_eq ▸ hq), det2_mul2, det2_rotation2, mul_one]
    exact hdet q (h.carrier_eq ▸ hq)
  · have hq' : q ∈ M.toSurface.carrier := h.carrier_eq ▸ hq
    rw [h.changeMatrix_eq hc hq']
    have he := changeMatrix_heightInvariant M.isHeightInvariant M₀.isHeightInvariant hc
      ((0 : ℝ), q.2) q.1
    simp only [zero_add, Prod.mk.eta] at he
    rw [he]
    exact hang q.2 ((M.mem_curve_iff q).2 hq')

/-- On a parameter interval on which a curve through a segment passes it once, the turning is the
step function of the parameter up to whole turns. -/
theorem isWholeTurn_turnAt_sub {γ : ℝ → ℝ × Ambient} {a : ℝ} {y : Ambient} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hseg : ∀ t : ℝ, |t| < 1 / 4 → γ t = (a + 1 / 4 + σ * t, y))
    {D : Set ℝ} (hinj : ∀ t ∈ D, ∀ t' : ℝ, |t'| < 1 / 4 → γ t = γ t' → t = t') (n : ℤ) {t : ℝ}
    (ht : t ∈ D) :
    IsWholeTurn (turnAt a y n (γ t) - n * (2 * π) * turnStep (σ * t + 1 / 4)) := by
  by_cases htw : |t| < 1 / 4
  · have hmem : a + 1 / 4 + (σ : ℝ) * t ∈ Ioo a (a + 1 / 2) := by
      rcases hσ with rfl | rfl <;> push_cast <;>
        constructor <;> linarith [(abs_lt.1 htw).1, (abs_lt.1 htw).2]
    rw [hseg t htw, turnAt, if_pos ⟨rfl, hmem⟩]
    exact ⟨0, by rw [show a + 1 / 4 + (σ : ℝ) * t - a = σ * t + 1 / 4 by ring]; simp⟩
  · have hnot : ¬((γ t).2 = y ∧ (γ t).1 ∈ Ioo a (a + 1 / 2)) := by
      rintro ⟨hy, h1, h2⟩
      have ht' : |(σ : ℝ) * ((γ t).1 - a - 1 / 4)| < 1 / 4 := by
        rw [abs_lt]
        rcases hσ with rfl | rfl <;> push_cast <;> constructor <;> linarith
      have e := hseg _ ht'
      have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [← mul_assoc, hσ2, one_mul] at e
      refine htw ?_
      rw [hinj t ht _ ht' (by rw [e]; exact Prod.ext (by simp) hy)]
      exact ht'
    rw [turnAt_of_notMem hnot]
    have hstep : turnStep (σ * t + 1 / 4) = 0 ∨ turnStep (σ * t + 1 / 4) = 1 := by
      rcases le_or_gt (1 / 4 : ℝ) t with h | h
      · rcases hσ with rfl | rfl
        · exact Or.inr (turnStep_of_ge (by push_cast; linarith))
        · exact Or.inl (turnStep_of_le (by push_cast; linarith))
      · have h' : t ≤ -(1 / 4) := by
          by_contra hlt
          exact htw (abs_lt.2 ⟨not_le.1 hlt, h⟩)
        rcases hσ with rfl | rfl
        · exact Or.inl (turnStep_of_le (by push_cast; linarith))
        · exact Or.inr (turnStep_of_ge (by push_cast; linarith))
    rcases hstep with e | e <;> rw [e]
    · exact ⟨0, by simp⟩
    · exact ⟨-n, by push_cast; ring⟩

/-- Between parameters at least a quarter before and after the middle of the segment all turns
are made. -/
theorem turnStep_sub_eq {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {t t' : ℝ} (ht : t ≤ -(1 / 4))
    (ht' : 1 / 4 ≤ t') :
    turnStep (σ * t' + 1 / 4) - turnStep (σ * t + 1 / 4) = σ := by
  rcases hσ with rfl | rfl <;> push_cast
  · rw [turnStep_of_ge (s := 1 * t' + 1 / 4) (by linarith),
      turnStep_of_le (s := 1 * t + 1 / 4) (by linarith), sub_zero]
  · rw [turnStep_of_le (s := -1 * t' + 1 / 4) (by linarith),
      turnStep_of_ge (s := -1 * t + 1 / 4) (by linarith), zero_sub]

/-- Near and beyond the two ends, away from a given interval of times, two framed 1-bordisms with
the same ends have the same frames, measured by one length. -/
theorem exists_far (M M₀ : FramedBordism X Y) {a : ℝ} (ha : 0 < a) (ha' : a + 1 / 2 < M.length) :
    ∃ δ > 0, δ ≤ a ∧ a + 1 / 2 + δ ≤ max M.length M₀.length ∧
      ∀ q : SurfaceSpace, q.2.1 < δ ∨ max M.length M₀.length - δ < q.2.1 →
        M.toSurface.frame q = M₀.toSurface.frame q := by
  obtain ⟨δ₁, h₁, hX, hY⟩ := M.exists_collar
  obtain ⟨δ₂, h₂, hX', hY'⟩ := M₀.exists_collar
  refine ⟨min (min δ₁ δ₂) (min a (M.length - (a + 1 / 2))),
    lt_min (lt_min h₁ h₂) (lt_min ha (sub_pos.2 ha')),
    (min_le_right _ _).trans (min_le_left _ _), ?_, fun q hq ↦ ?_⟩
  · linarith [(min_le_right (min δ₁ δ₂) (min a (M.length - (a + 1 / 2)))).trans (min_le_right _ _),
      le_max_left M.length M₀.length]
  have d1 := (min_le_left (min δ₁ δ₂) (min a (M.length - (a + 1 / 2)))).trans (min_le_left _ _)
  have d2 := (min_le_left (min δ₁ δ₂) (min a (M.length - (a + 1 / 2)))).trans (min_le_right _ _)
  rcases hq with h | h
  · exact (hX q (h.trans_le d1)).2.trans (hX' q (h.trans_le d2)).2.symm
  · refine (hY q (show M.length - δ₁ < q.2.1 from ?_)).2.trans
      (hY' q (show M₀.length - δ₂ < q.2.1 from ?_)).2.symm
    · linarith [le_max_left M.length M₀.length]
    · linarith [le_max_right M.length M₀.length]

/-- An angle of an array gives one of the array turned backwards, up to whole turns. -/
theorem isAngle_mul_rotation2_neg {A : Fin 2 → Fin 2 → ℝ} {φ θ θ' : ℝ} (h : IsAngle A φ)
    (hθ : IsWholeTurn (θ - θ')) : IsAngle (mul2 A (rotation2 (-θ))) (φ - θ') := by
  convert (h.mul_rotation2 (-θ)).add_wholeTurn hθ using 1
  ring

/-- Some number of turns on the segment absorbs a whole number of turns made between parameters
before and after it. -/
theorem exists_turns_eq {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {Φ : ℝ → ℝ} {t t' : ℝ}
    (ht : t ≤ -(1 / 4)) (ht' : 1 / 4 ≤ t') (hk : IsWholeTurn (Φ t' - Φ t)) :
    ∃ n : ℤ, Φ t' - n * (2 * π) * turnStep (σ * t' + 1 / 4) =
      Φ t - n * (2 * π) * turnStep (σ * t + 1 / 4) := by
  obtain ⟨k, hk⟩ := hk
  have hσ2 : (σ : ℝ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨σ * k, ?_⟩
  push_cast
  linear_combination hk - (σ : ℝ) * k * (2 * π) * turnStep_sub_eq hσ ht ht' -
    k * (2 * π) * hσ2

/-- The change of frame along a path on the carrier has a continuous angle. -/
theorem exists_angle_along (hc : M.toSurface.carrier = M₀.toSurface.carrier)
    (hdet : ∀ q ∈ M.toSurface.carrier, 0 < det2 (changeMatrix M.toSurface M₀.toSurface q))
    {γ : ℝ → ℝ × Ambient} (hγ : Continuous γ)
    (hmem : ∀ t, ((0 : ℝ), γ t) ∈ M.toSurface.carrier) :
    ∃ Φ : ℝ → ℝ, Continuous Φ ∧
      ∀ t, IsAngle (changeMatrix M.toSurface M₀.toSurface ((0 : ℝ), γ t)) (Φ t) :=
  exists_angle_path ((contDiffOn_changeMatrix hc).continuousOn.comp_continuous
    (continuous_const.prodMk hγ) hmem) fun t ↦ hdet _ (hmem t)

/-- A continuous angle of a periodic path with equal values at two parameters a period apart is
periodic. -/
theorem periodic_of_isAngle {A : ℝ → Fin 2 → Fin 2 → ℝ} {T : ℝ} (hA : Periodic A T) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (h : ∀ t, IsAngle (A t) (φ t)) {t₀ : ℝ} (h₀ : φ (t₀ + T) = φ t₀) :
    Periodic φ T := fun t ↦ by
  have := eq_of_isWholeTurn isPreconnected_univ (f := fun t ↦ φ (t + T) - φ t) (by fun_prop)
    (fun t _ ↦ (hA t ▸ h (t + T)).isWholeTurn_sub (h t)) (mem_univ t) (mem_univ t₀)
  linarith

/-- A closed curve along the segment has length at least a half. -/
theorem half_le_of_periodic {γ : ℝ → ℝ × Ambient} {T a : ℝ} {y : Ambient} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hseg : ∀ t : ℝ, |t| < 1 / 4 → γ t = (a + 1 / 4 + σ * t, y))
    (hT : 0 < T) (hper : Periodic γ T) : 1 / 2 ≤ T := by
  by_contra hlt
  push Not at hlt
  have e := hper (-(T / 2))
  rw [show -(T / 2) + T = T / 2 by ring, hseg _ (by rw [abs_lt]; constructor <;> linarith),
    hseg _ (by rw [abs_lt]; constructor <;> linarith), Prod.mk.injEq] at e
  rcases hσ with rfl | rfl <;> push_cast at e <;> linarith [e.1]

/-- Two equal values of a closed curve at parameters less than a period apart are taken at the
same parameter. -/
theorem eq_of_abs_sub_lt {γ : ℝ → ℝ × Ambient} {T : ℝ} (hT : 0 < T) (hper : Periodic γ T)
    (hinj : InjOn γ (Ico 0 T)) {s t : ℝ} (h : γ s = γ t) (hlt : |t - s| < T) : s = t := by
  obtain ⟨m, rfl⟩ := (Canon.MooreBordism.eq_iff_of_periodic hT hper hinj s t).1 h
  have hm : |(m : ℝ)| < 1 := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hT] at hlt
    exact lt_of_mul_lt_mul_right (by linarith) hT.le
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm)
  simp

/-- A continuous angle of the parameter which factors through the curve and is zero far out gives
a turning angle. -/
theorem IsTurnedAt.exists_isTurningAngle {N : FramedBordism X Y} {a : ℝ} {y : Ambient} {n : ℤ}
    (h : IsTurnedAt M N a y n) (hc : M.toSurface.carrier = M₀.toSurface.carrier)
    (hdet : ∀ q ∈ M.toSurface.carrier, 0 < det2 (changeMatrix M.toSurface M₀.toSurface q))
    {γ : ℝ → ℝ × Ambient} (hγ : M.oriented.IsCurve γ) (hrange : range γ = M.curve) {Ψ : ℝ → ℝ}
    (hΨ : Continuous Ψ) (hfac : ∀ s t, γ s = γ t → Ψ s = Ψ t)
    (hang : ∀ t, IsAngle (mul2 (changeMatrix M.toSurface M₀.toSurface ((0 : ℝ), γ t))
      (rotation2 (-turnAt a y n (γ t)))) (Ψ t))
    {u v : ℝ} (hu : 0 < u) (hz : ∀ t, ((γ t).1 < u ∨ v < (γ t).1) → Ψ t = 0) :
    ∃ ψ, IsTurningAngle N M₀ ψ := by
  obtain ⟨ψ, hψ, hψval⟩ := exists_descend hγ hΨ hfac
  refine ⟨ψ, h.isTurningAngle hc hdet (hrange ▸ hψ) ?_ hu (v := v) ?_⟩ <;>
    rw [← hrange] <;> rintro _ ⟨t, rfl⟩
  · rw [hψval]
    exact hang t
  · rw [hψval]
    exact hz t

/-- An injective curve through a connected bordism is near or beyond an end exactly on two
half-lines of parameters. -/
theorem exists_tails {ε : Type*} [InvolutiveNeg ε] {P Q : Canon.BordismPoints ε}
    {K : MooreBordism P Q} (hconn : IsPreconnected K.toSubmanifold.carrier)
    {γ : ℝ → ℝ × Ambient} (hγ : K.IsCurve γ) (hinj : Injective γ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ p q : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ t, ((γ t).1 < δ ∨ K.length - δ < (γ t).1) ↔ (p < t ∨ t < q) := by
  obtain ⟨z, hz⟩ := hγ.exists_endsAt hinj
  obtain ⟨z', hz'⟩ := hγ.comp_neg.exists_endsAt (hinj.comp neg_injective)
  obtain ⟨δc, hδc, hcol⟩ := exists_collar_iff K
  set δ := min δ₀ δc
  have hcol' : ∀ p : ℝ × Ambient,
      (p.1 < δ → (p ∈ K.toSubmanifold.carrier ↔ p.2 ∈ P.toSubmanifold.carrier)) ∧
      (K.length - δ < p.1 → (p ∈ K.toSubmanifold.carrier ↔ p.2 ∈ Q.toSubmanifold.carrier)) :=
    fun p ↦ ⟨fun hp ↦ (hcol p).1 (hp.trans_le (min_le_right _ _)),
      fun hp ↦ (hcol p).2 (by linarith [min_le_right δ₀ δc])⟩
  obtain ⟨c, hc₁⟩ := exists_eq_endRay hcol' hγ hz
  obtain ⟨c', hc₂⟩ := exists_eq_endRay hcol' hγ.comp_neg hz'
  have hray : ∀ w r, -δ < r →
      (endRay K.length w r).1 < δ ∨ K.length - δ < (endRay K.length w r).1 := by
    rintro (x | x) r hr
    · exact Or.inl (show -r < δ by linarith)
    · exact Or.inr (show K.length - δ < K.length + r by linarith)
  refine ⟨δ, c - δ, δ - c', lt_min hδ₀ hδc, min_le_left _ _, fun t ↦ ⟨fun ht ↦ ?_, ?_⟩⟩
  · obtain ⟨w, r, hw, hr, hx⟩ : ∃ w r, K.IsEnd w ∧ -δ < r ∧ γ t = endRay K.length w r := by
      rcases ht with hlt | hlt
      · exact ⟨.inl (γ t).2, -(γ t).1, ((hcol' _).1 hlt).1 (hγ.mem t), by linarith,
          Prod.ext (neg_neg _).symm rfl⟩
      · exact ⟨.inr (γ t).2, (γ t).1 - K.length, ((hcol' _).2 hlt).1 (hγ.mem t), by linarith,
          Prod.ext (by simp [endRay]) rfl⟩
    rcases Canon.MooreBordism.ends_eq_of_isPreconnected hconn ⟨γ, hγ, hz, hz'⟩ hw with rfl | rfl
    · have e := hc₁ (r + c) (by linarith)
      rw [add_sub_cancel_right, ← hx] at e
      exact Or.inl (by linarith [hinj e])
    · have e := hc₂ (r + c') (by linarith)
      rw [add_sub_cancel_right, ← hx] at e
      exact Or.inr (by linarith [hinj e])
  · rintro (ht | ht)
    · rw [hc₁ t ht]
      exact hray z _ (by linarith)
    · have e := hc₂ (-t) (by linarith)
      simp only [neg_neg] at e
      rw [e]
      exact hray z' _ (by linarith)

/-- On a closed curve some number of turns on the segment absorbs any framing with positive
change of frame. -/
theorem exists_isTurningAngle_of_periodic {N : ℤ → FramedBordism X Y} {a : ℝ} {y : Ambient}
    (h : ∀ n, IsTurnedAt M (N n) a y n) (hc : M.toSurface.carrier = M₀.toSurface.carrier)
    (hdet : ∀ q ∈ M.toSurface.carrier, 0 < det2 (changeMatrix M.toSurface M₀.toSurface q))
    {γ : ℝ → ℝ × Ambient} (hγ : M.oriented.IsCurve γ) (hrange : range γ = M.curve) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hseg : ∀ t : ℝ, |t| < 1 / 4 → γ t = (a + 1 / 4 + σ * t, y))
    {T L : ℝ} (hT : 0 < T) (hper : Periodic γ T) (hinj : InjOn γ (Ico 0 T))
    (hIoo : ∀ t, (γ t).1 ∈ Ioo 0 L) : ∃ n ψ, IsTurningAngle (N n) M₀ ψ := by
  have hT1 := half_le_of_periodic hσ hseg hT hper
  have hmem : ∀ t, ((0 : ℝ), γ t) ∈ M.toSurface.carrier := fun t ↦ hγ.mem t
  obtain ⟨Φ, hΦ, hΦA⟩ := exists_angle_along hc hdet hγ.contDiff.continuous hmem
  obtain ⟨n, hn⟩ := exists_turns_eq hσ (Φ := Φ) (t := -(T / 2)) (t' := -(T / 2) + T)
    (by linarith) (by linarith)
    (IsAngle.isWholeTurn_sub (by simpa only [hper (-(T / 2))] using hΦA (-(T / 2) + T))
      (hΦA (-(T / 2))))
  obtain ⟨Ψ, hΨ, hΨA⟩ := exists_angle_along ((h n).carrier_eq.trans hc)
    (fun q hq ↦ by
      rw [(h n).changeMatrix_eq hc ((h n).carrier_eq ▸ hq), det2_mul2, det2_rotation2, mul_one]
      exact hdet q ((h n).carrier_eq ▸ hq))
    hγ.contDiff.continuous fun t ↦ (h n).carrier_eq ▸ hmem t
  set D := Icc (-(T / 2)) (-(T / 2) + T)
  have hinjD : ∀ t ∈ D, ∀ t' : ℝ, |t'| < 1 / 4 → γ t = γ t' → t = t' := fun t ht t' ht' e ↦
    eq_of_abs_sub_lt hT hper hinj e <| abs_lt.2
      ⟨by linarith [ht.2, (abs_lt.1 ht').1], by linarith [ht.1, (abs_lt.1 ht').2]⟩
  have hcmp := angle_sub_eq (s := D) isPreconnected_Icc hΨ.continuousOn
    (φ' := fun t ↦ Φ t - n * (2 * π) * turnStep (σ * t + 1 / 4))
    (hΦ.sub (continuous_const.mul
      (contDiff_turnStep.continuous.comp (by fun_prop)))).continuousOn
    (fun t _ ↦ hΨA t) (fun t ht ↦ by
      rw [(h n).changeMatrix_eq hc (hmem t)]
      exact isAngle_mul_rotation2_neg (hΦA t) (isWholeTurn_turnAt_sub hσ hseg hinjD n ht))
    (show -(T / 2) + T ∈ D from ⟨by linarith, le_rfl⟩)
    (show -(T / 2) ∈ D from ⟨le_rfl, by linarith⟩)
  have hΨper : Periodic Ψ T := periodic_of_isAngle
    (fun t ↦ by simp only [hper t]) hΨ hΨA (t₀ := -(T / 2)) (by linarith)
  -- a closed curve stays away from both ends
  obtain ⟨_, ⟨t₀, rfl⟩, hmin⟩ := ((hper.comp Prod.fst).compact_of_continuous hT.ne'
    (continuous_fst.comp hγ.contDiff.continuous)).exists_isLeast (range_nonempty _)
  refine ⟨n, (h n).exists_isTurningAngle hc hdet hγ hrange hΨ (fun s t e ↦ ?_) (fun t ↦ ?_)
    (hIoo t₀).1 (v := L) fun t ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := (Canon.MooreBordism.eq_iff_of_periodic hT hper hinj s t).1 e
    exact (hΨper.int_mul m s).symm
  · rw [← (h n).changeMatrix_eq hc (hmem t)]
    exact hΨA t
  · rintro (ht | ht)
    · exact absurd (hmin (mem_range_self t)) (not_le.2 ht)
    · exact absurd (hIoo t).2 (not_lt.2 ht.le)

/-- On an injective curve some number of turns on the segment absorbs any framing with positive
change of frame. -/
theorem exists_isTurningAngle_of_injective {N : ℤ → FramedBordism X Y} {a : ℝ} {y : Ambient}
    (h : ∀ n, IsTurnedAt M (N n) a y n) (hconn : IsPreconnected M.curve)
    (hc : M.toSurface.carrier = M₀.toSurface.carrier)
    (hdet : ∀ q ∈ M.toSurface.carrier, 0 < det2 (changeMatrix M.toSurface M₀.toSurface q))
    {γ : ℝ → ℝ × Ambient} (hγ : M.oriented.IsCurve γ) (hrange : range γ = M.curve)
    (hinj : Injective γ) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hseg : ∀ t : ℝ, |t| < 1 / 4 → γ t = (a + 1 / 4 + σ * t, y)) :
    ∃ n ψ, IsTurningAngle (N n) M₀ ψ := by
  obtain ⟨δ₀, hδ₀, hδa, hδa', hfar⟩ := exists_far M M₀ (h 0).pos (h 0).lt_length
  set L := max M.length M₀.length
  set M₁ := M.withLength L (le_max_left _ _)
  obtain ⟨δ, p, q, hδ, hδle, htail⟩ : ∃ δ p q : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ t, ((γ t).1 < δ ∨ L - δ < (γ t).1) ↔ (p < t ∨ t < q) :=
    exists_tails (K := M₁.oriented) hconn hγ hinj hδ₀
  have hmem : ∀ t, ((0 : ℝ), γ t) ∈ M.toSurface.carrier := fun t ↦ hγ.mem t
  obtain ⟨Φ, hΦ, hΦA⟩ := exists_angle_along hc hdet hγ.contDiff.continuous hmem
  have hone : ∀ t, (γ t).1 < δ ∨ L - δ < (γ t).1 →
      changeMatrix M.toSurface M₀.toSurface ((0 : ℝ), γ t) = one2 := fun t ht ↦
    changeMatrix_eq_one2 (hfar ((0 : ℝ), γ t) (ht.imp (fun h ↦ h.trans_le hδle)
      fun h ↦ show L - δ₀ < (γ t).1 by linarith))
  have hturn : ∀ n t, (γ t).1 < δ ∨ L - δ < (γ t).1 →
      mul2 (changeMatrix M.toSurface M₀.toSurface ((0 : ℝ), γ t))
        (rotation2 (-turnAt a y n (γ t))) = one2 := fun n t ht ↦ by
    rw [hone t ht, turnAt_of_notMem fun ⟨_, h1, h2⟩ ↦ by rcases ht with ht | ht <;> linarith,
      neg_zero, ← rotation2_zero, mul2_rotation2, add_zero]
  set P := max p (1 / 4) + 1
  set Q := min q (-(1 / 4)) - 1
  have hP : p < P := by linarith [le_max_left p (1 / 4)]
  have hQ : Q < q := by linarith [min_le_left q (-(1 / 4))]
  have hP' := (htail P).2 (Or.inl hP)
  have hQ' := (htail Q).2 (Or.inr hQ)
  obtain ⟨n, hn⟩ := exists_turns_eq hσ (Φ := Φ) (t := Q) (t' := P)
    (by linarith [min_le_right q (-(1 / 4))]) (by linarith [le_max_right p (1 / 4)])
    ((hone P hP' ▸ hΦA P).isWholeTurn.sub (hone Q hQ' ▸ hΦA Q).isWholeTurn)
  set G : ℝ → ℝ := fun t ↦ Φ t - n * (2 * π) * turnStep (σ * t + 1 / 4)
  have hGA : ∀ t, IsAngle (mul2 (changeMatrix M.toSurface M₀.toSurface ((0 : ℝ), γ t))
      (rotation2 (-turnAt a y n (γ t)))) (G t) := fun t ↦
    isAngle_mul_rotation2_neg (hΦA t) (isWholeTurn_turnAt_sub hσ hseg (D := univ)
      (fun t _ t' _ e ↦ hinj e) n (mem_univ t))
  have hwQ : IsWholeTurn (G Q) := (hturn n Q hQ' ▸ hGA Q).isWholeTurn
  have hwt : ∀ t, (γ t).1 < δ ∨ L - δ < (γ t).1 → IsWholeTurn (G t - G Q) := fun t ht ↦
    (hturn n t ht ▸ hGA t).isWholeTurn.sub hwQ
  have hcs : Continuous fun t ↦ G t - G Q :=
    (hΦ.sub (continuous_const.mul (contDiff_turnStep.continuous.comp (by fun_prop)))).sub
      continuous_const
  refine ⟨n, (h n).exists_isTurningAngle hc hdet hγ hrange hcs (fun s t e ↦ by rw [hinj e])
    (fun t ↦ sub_eq_add_neg (G t) (G Q) ▸ (hGA t).add_wholeTurn hwQ.neg) hδ (v := L - δ)
    fun t ht ↦ ?_⟩
  rcases (htail t).1 ht with ht | ht
  · rw [eq_of_isWholeTurn isPreconnected_Ioi hcs.continuousOn
      (fun u hu ↦ hwt u ((htail u).2 (Or.inl hu))) (mem_Ioi.2 ht) (mem_Ioi.2 hP)]
    exact sub_eq_zero.2 hn
  · rw [eq_of_isWholeTurn isPreconnected_Iio hcs.continuousOn
      (fun u hu ↦ hwt u ((htail u).2 (Or.inr hu))) (mem_Iio.2 ht) (mem_Iio.2 hQ), sub_self]

/-- On a connected curve some number of turns on a segment absorbs any framing with positive
change of frame. -/
theorem exists_isTurningAngle_of_turned {N : ℤ → FramedBordism X Y} {a : ℝ} {y : Ambient}
    (h : ∀ n, IsTurnedAt M (N n) a y n) (hconn : IsPreconnected M.curve)
    (hc : M.toSurface.carrier = M₀.toSurface.carrier)
    (hdet : ∀ q ∈ M.toSurface.carrier, 0 < det2 (changeMatrix M.toSurface M₀.toSurface q)) :
    ∃ n ψ, IsTurningAngle (N n) M₀ ψ := by
  have hmid : ((a + 1 / 4, y) : ℝ × Ambient) ∈ M.oriented.toSubmanifold.carrier :=
    (h 0).mem _ ⟨by linarith, by linarith⟩
  obtain ⟨γ, hγ, hγ0, -, hkind⟩ := Canon.MooreBordism.exists_isCurve hmid
  obtain ⟨σ, hσ, hseg⟩ := exists_sense_segment hγ (h 0).mem hγ0
  have hrange : range γ = M.curve := range_eq_carrier hconn hγ
  rcases hkind with ⟨T, hT, hper, hinj, hIoo⟩ | ⟨hinj, -⟩
  · exact exists_isTurningAngle_of_periodic h hc hdet hγ hrange hσ hseg hT hper hinj hIoo
  · exact exists_isTurningAngle_of_injective h hconn hc hdet hγ hrange hinj hσ hseg

/-- Every connected framed 1-bordism is isomorphic to one of a family of turnings on a segment of a
connected curve with the same ends. -/
theorem exists_iso_of_turned {N : ℤ → FramedBordism X Y} {a : ℝ} {y : Ambient}
    (h : ∀ n, IsTurnedAt M (N n) a y n) (hconn : IsPreconnected M.curve)
    (M₂ : FramedBordism X Y) (hconn₂ : IsPreconnected M₂.curve) (hne₂ : M₂.curve.Nonempty) :
    ∃ n, Nonempty (M₂ ≅ N n) := by
  have hne : M.curve.Nonempty := ⟨_, (h 0).mem (a + 1 / 4) ⟨by linarith, by linarith⟩⟩
  obtain ⟨M', M'', hM', hc, hdet, -, ⟨e⟩⟩ := exists_iso_reframed hconn hconn₂ hne hne₂
  rw [hM'] at hc hdet
  obtain ⟨n, ψ, hψ⟩ := exists_isTurningAngle_of_turned h hconn hc.symm hdet
  obtain ⟨e'⟩ := hψ.nonempty_iso
  exact ⟨n, ⟨(e' ≪≫ e).symm⟩⟩

end FramedBordism

end CobordismLow
