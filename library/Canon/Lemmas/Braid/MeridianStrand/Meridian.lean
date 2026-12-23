/-
A last strand that goes once around the one before it closes up to a meridian of it.
-/
import Canon.Knot.MeridianComponent
import Canon.Lemmas.Braid.ClosedBraidTube
import Canon.Lemmas.Braid.MeridianStrand.Loop
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.TubeFlip

/-!
# The component of a last strand that goes once around the one before it

In the deformed loop of `Canon.Lemmas.Braid.MeridianStrand.Loop` the strand before the last
crosses the disc of the tilted circle once, at the point where it dips.  The circle shrinks
inside that disc, without meeting another strand, to the boundary circle of a small disc around
this point in a half-plane of the axis, that is, to the meridian of a thin tube.

## Main results

* `Braid.MeridianStrand.exists_isotopicB_circle`: the circle of the last strand shrinks.
* `Braid.MeridianStrand.exists_tube_pageDisc`: tubes with discs in the half-planes of the axis.
* `Braid.MeridianStrand.isMeridianComponent_of_twisted`: in the closed braid of the twisted word
  the component of the last strand is a meridian of the component of the one before it.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Braid

namespace MeridianStrand

open ClosedBraid

/-- The circle of the last strand, shrunk by the share `s` to the circle of radius `ρ` around the
point at the distance `2` from the axis. -/
def circle (b : Bool) (ρ s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - s) * (3 * Real.cos t) + s * (2 + ρ * Real.cos t), (1 - s) * (3 * Real.sin t),
    ((1 - s) + s * ρ) * (sign b * Real.sin t)]

/-- The square of a sign is `1`. -/
theorem sign_mul_sign (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

/-- A sign is not zero. -/
theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := fun h => by
  simpa [h] using sign_mul_sign b

variable {b : Bool} {ρ s : ℝ}

/-- The shrinking circle is jointly smooth. -/
theorem contDiff_circle (b : Bool) (ρ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => circle b ρ p.1 p.2 := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp [circle] <;> fun_prop

/-- The shrinking circle is periodic. -/
theorem periodic_circle (b : Bool) (ρ s : ℝ) :
    Function.Periodic (circle b ρ s) (2 * Real.pi) := fun t => by
  simp only [circle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The shrinking circle is embedded. -/
theorem circle_eq_imp (hρ : 0 < ρ) (hs : s ∈ Set.Icc (0 : ℝ) 1) {t t' : ℝ}
    (h : circle b ρ s t = circle b ρ s t') : ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  have hx := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  simp [circle] at hz hx
  have h1 : (1 - s) + s * ρ ≠ 0 := by
    rcases hs.2.lt_or_eq with h1 | h1
    · nlinarith [hs.1]
    · subst h1; linarith
  have hsin : Real.sin t = Real.sin t' := by
    simpa [h1, sign_ne_zero] using hz
  have h3 : (1 - s) * 3 + s * ρ ≠ 0 := by
    rcases hs.2.lt_or_eq with h1 | h1
    · nlinarith [hs.1]
    · subst h1; linarith
  have hcos : Real.cos t = Real.cos t' := mul_left_cancel₀ h3 (by linarith)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  exact ⟨k, by rw [hk]; ring⟩

/-- The shrinking circle is immersed. -/
theorem deriv_circle_ne_zero (hρ : 0 < ρ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (circle b ρ s) t ≠ 0 := fun h => by
  have hd : HasDerivAt (circle b ρ s) (0 : EuclideanSpace ℝ (Fin 3)) t := by
    rw [← h]
    exact ((((contDiff_circle b ρ).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)) t).hasDerivAt
  have hd' := fun i => (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  have h1 : 0 < (1 - s) + s * ρ := by
    rcases hs.2.lt_or_eq with h1 | h1
    · nlinarith [hs.1]
    · subst h1; linarith
  have h3 : 0 < (1 - s) * 3 + s * ρ := by linarith [hs.2]
  have e0 : HasDerivAt (fun t => circle b ρ s t 0) (((1 - s) * 3 + s * ρ) * -Real.sin t) t := by
    have e : (fun t => circle b ρ s t 0) =
        fun t => ((1 - s) * 3 + s * ρ) * Real.cos t + 2 * s := by
      funext t; simp [circle]; ring
    rw [e]
    exact ((Real.hasDerivAt_cos t).const_mul _).add_const _
  have e2 : HasDerivAt (fun t => circle b ρ s t 2)
      ((((1 - s) + s * ρ) * sign b) * Real.cos t) t := by
    have e : (fun t => circle b ρ s t 2) =
        fun t => (((1 - s) + s * ρ) * sign b) * Real.sin t := by
      funext t; simp [circle]; ring
    rw [e]
    exact (Real.hasDerivAt_sin t).const_mul _
  have hsin : Real.sin t = 0 := neg_eq_zero.1 <| (mul_eq_zero.1
    (e0.unique (by simpa [Function.comp_def] using hd' 0))).resolve_left h3.ne'
  have hcos : Real.cos t = 0 := (mul_eq_zero.1
    (e2.unique (by simpa [Function.comp_def] using hd' 2))).resolve_left
      (mul_ne_zero h1.ne' (sign_ne_zero b))
  simpa [hsin, hcos] using Real.sin_sq_add_cos_sq t

variable {n : ℕ} (u : List (Fin (n + 1 - 1) × Bool)) (i : Fin (n + 1 + 1 - 1))

/-- The shrinking circle never meets a strand of the deformed loop other than the last. -/
theorem circle_ne_strand (hlast : strandPerm u (Fin.last n) = Fin.last n) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (a : Fin (n + 1)) (θ t : ℝ) :
    circle b ρ s t ≠ cyl (radius u a.castSucc θ, height u b a.castSucc θ) θ := by
  intro h
  have hx := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have hy := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [cyl_apply_zero, cyl_apply_one, cyl_apply_two] at hx hy hz
  simp [circle] at hx hy hz
  set R := radius u a.castSucc θ with hR
  have hR3 : R ≤ 3 := by
    have e : R = (1 - s) * 3 * (Real.cos t * Real.cos θ + Real.sin t * Real.sin θ) +
        s * (2 + ρ * Real.cos t) * Real.cos θ := by
      linear_combination (-R) * Real.cos_sq_add_sin_sq θ - Real.cos θ * hx - Real.sin θ * hy
    have e1 : Real.cos t * Real.cos θ + Real.sin t * Real.sin θ ≤ 1 := by
      rw [← Real.cos_sub]; exact Real.cos_le_one _
    have e2 : (2 + ρ * Real.cos t) * Real.cos θ ≤ 3 := by
      have a0 : 0 ≤ 2 + ρ * Real.cos t := by nlinarith [Real.neg_one_le_cos t]
      have a1 : 2 + ρ * Real.cos t ≤ 3 := by nlinarith [Real.cos_le_one t]
      calc (2 + ρ * Real.cos t) * Real.cos θ ≤ (2 + ρ * Real.cos t) * 1 :=
            mul_le_mul_of_nonneg_left (Real.cos_le_one θ) a0
        _ ≤ 3 := by linarith
    have := mul_le_mul_of_nonneg_left e1 (by linarith [hs.2] : (0 : ℝ) ≤ (1 - s) * 3)
    have := mul_le_mul_of_nonneg_left e2 hs.1
    nlinarith
  have hRe := radius_castSucc u hlast a θ
  rw [← hR] at hRe
  have hr := one_le_oldRadius u a (θ + centre u)
  obtain rfl : a = Fin.last n := by
    by_contra ha
    rw [if_neg ha] at hRe
    linarith
  rw [if_pos rfl] at hRe
  have hb : bump (halfWidth u) θ ≠ 0 := fun hb => by rw [hb] at hRe; linarith
  obtain ⟨hr1, hz0⟩ := oldRadius_last_of_bump u hlast (θ := θ + centre u) (by simpa using hb)
  simp only [height, heightAt, Fin.lastCases_castSucc, hz0] at hz
  have h1 : (1 - s) + s * ρ ≠ 0 := by
    rcases hs.2.lt_or_eq with h1 | h1
    · nlinarith [hs.1]
    · subst h1; linarith
  have hsin : Real.sin t = 0 := by simpa [h1, sign_ne_zero] using hz
  have hRpos : 0 < R := by linarith [bump_le_one (halfWidth u) θ]
  have hθ : Real.sin θ = 0 := by
    simpa [hsin, hRpos.ne'] using hy.symm
  rcases Real.sin_eq_zero_iff_cos_eq.1 hθ with hc | hc
  · rw [bump_of_cos_eq_one (halfWidth_pos u) (halfWidth_le_pi u) hc, hr1] at hRe
    rw [hc, hRe] at hx
    rcases Real.sin_eq_zero_iff_cos_eq.1 hsin with ht | ht <;> rw [ht] at hx
    · nlinarith [hs.1, hs.2]
    · nlinarith [hs.1, hs.2]
  · exact hb (bump_of_cos_eq_neg_one hc)

/-- The linear change of the discs that carries the unit circle to the tilted one. -/
def discTurn (b : Bool) : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z => ⟨sign b * z.im, z.re⟩
        invFun := fun w => ⟨w.im, sign b * w.re⟩
        map_add' := fun z w => Complex.ext (by simp [mul_add]) (by simp)
        map_smul' := fun r z => Complex.ext (by simp; ring) (by simp)
        left_inv := fun z => Complex.ext rfl (by simp [← mul_assoc, sign_mul_sign])
        right_inv := fun z => Complex.ext (by simp [← mul_assoc, sign_mul_sign]) rfl })

/-- The change of the discs in coordinates. -/
theorem discTurn_apply (b : Bool) (t : ℝ) (z : ℂ) :
    discTurn b (t, z) = (t, ⟨sign b * z.im, z.re⟩) := rfl

/-- A strand of the deformed loop, as a curve around the axis. -/
def point (b : Bool) (k : Fin (n + 2)) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (radius u k θ, height u b k θ) θ

variable {i} {m : ℕ} {f : Fin m → Fin (n + 1 + 1)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The closed braid of the twisted word is isotopic to the link of the deformed loop. -/
theorem exists_isotopicB_point (hi : i.val = n) (hL : IsClosedBraidFrom (twisted u i b) f L) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      L.IsotopicB L' ∧ ∀ c t, L' c t =
        point u b (f c) (Function.minimalPeriod (strandPerm (twisted u i b)) (f c) * t) := by
  have hH := confHomotopic_radius_height u i b hi
  have hc := hH.isConfLoop_right
  exact ⟨strandLink _ (fun k θ => (radius u k θ, height u b k θ)) f hL.1
    (fun k => (hc.contDiff_r k).prodMk (hc.contDiff_z k))
    (fun k θ => Prod.ext (hc.shift_r k θ) (hc.shift_z k θ))
    (fun θ k l hkl => hc.inj θ k l (congrArg Prod.fst hkl) (congrArg Prod.snd hkl))
    fun k θ => hc.pos k θ, isotopic_of_confHomotopic hH f hL.1 _ _ hL.2 fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- In the link of the deformed loop the circle of the last strand shrinks to a circle around the
strand before it; meanwhile it may turn by an angle `φ`. -/
theorem exists_isotopicB_circle (hlast : strandPerm u (Fin.last n) = Fin.last n)
    (hf : ∀ k, ∃! c, (strandPerm (twisted u i b)).SameCycle (f c) k)
    (hL : ∀ c t, L c t =
      point u b (f c) (Function.minimalPeriod (strandPerm (twisted u i b)) (f c) * t))
    {q : Fin m} (hq : f q = Fin.last (n + 1)) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (φ : ℝ) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      L.IsotopicB L' ∧ (∀ t, L' q t = circle b ρ 1 (t + φ)) ∧
        ∀ c, c ≠ q → ∀ t, L' c t = L c t := by
  set Γ : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s c => if c = q then fun t => circle b ρ s (t + s * φ) else L c with hΓdef
  have hΓq : ∀ s, Γ s q = fun t => circle b ρ s (t + s * φ) := fun s => if_pos rfl
  have hΓo : ∀ s c, c ≠ q → Γ s c = L c := fun s c h => if_neg h
  have hΓc : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 c p.2 := fun c => by
    by_cases h : c = q
    · subst h
      simp only [hΓq]
      exact (contDiff_circle b ρ).comp (contDiff_fst.prodMk
        (contDiff_snd.add (contDiff_fst.mul contDiff_const)))
    · simp only [hΓo _ c h]
      exact (L.contDiff c).comp contDiff_snd
  have hΓp : ∀ s c, Function.Periodic (Γ s c) (2 * Real.pi) := fun s c => by
    by_cases h : c = q
    · subst h
      rw [hΓq]
      exact (periodic_circle b ρ s).add_const (s * φ)
    · rw [hΓo _ c h]
      exact L.periodic c
  have hΓd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c t, deriv (Γ s c) t ≠ 0 := fun s hs c t => by
    by_cases h : c = q
    · subst h
      rw [hΓq, deriv_comp_add_const]
      exact deriv_circle_ne_zero hρ hs _
    · rw [hΓo _ c h]
      exact L.deriv_ne_zero c t
  have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c, c ≠ q → ∀ t t', circle b ρ s t ≠ L c t' := by
    intro s hs c h t t'
    obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 fun e : f c = Fin.last (n + 1) =>
      h ((hf (Fin.last (n + 1))).unique (e ▸ .refl _ _) (hq ▸ .refl _ _))
    rw [hL, ← ha]
    exact circle_ne_strand u hlast hρ hρ1 hs a _ t
  have hΓi : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c d t t', Γ s c t = Γ s d t' →
      c = d ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
    intro s hs c d t t' h
    by_cases hc : c = q <;> by_cases hd : d = q
    · subst hc hd
      rw [hΓq] at h
      obtain ⟨k, hk⟩ := circle_eq_imp hρ hs h
      exact ⟨rfl, k, by rw [← hk]; ring⟩
    · subst hc
      rw [hΓq, hΓo _ d hd] at h
      exact absurd h (hne s hs d hd _ t')
    · subst hd
      rw [hΓq, hΓo _ c hc] at h
      exact absurd h.symm (hne s hs c hc _ t)
    · rw [hΓo _ c hc, hΓo _ d hd] at h
      exact L.injective h
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Knot.Link.ofContDiff (Γ 1)
    (fun c => (hΓc c).comp (contDiff_const.prodMk contDiff_id)) (hΓp 1) (hΓd 1 h1) (hΓi 1 h1),
    Knot.Link.isotopic_of_curveFamily _ _ Γ hΓc (fun s _ => hΓp s) hΓd hΓi (fun c t => ?_)
      fun _ _ => rfl, fun t => ?_, fun c h t => congrFun (hΓo 1 c h) t⟩
  · by_cases h : c = q
    · subst h
      rw [hΓq, hL, hq,
        Function.minimalPeriod_eq_one_iff_isFixedPt.2 (strandPerm_twisted_last u i b)]
      simp [point, circle, cyl, radius, radiusAt, height, heightAt]
    · rw [hΓo _ c h]
  · exact (congrFun (hΓq 1) t).trans (by rw [one_mul])

/-- A link that winds around the axis has thin tubes with discs in the half-planes of the axis. -/
theorem exists_tube_pageDisc
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    {N : Fin m → ℕ} (hN : ∀ c, 0 < N c) {P : Fin m → ℝ → ℝ × ℝ} (hP : ∀ c, ContDiff ℝ ∞ (P c))
    (hpos : ∀ c θ, 0 < (P c θ).1) (hL : ∀ c t, L c t = cyl (P c (N c * t)) (N c * t)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∃ T : Knot.Tube L,
      T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧ ∀ c p, T c p =
        pageDisc (L c) (N c) (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) := by
  have hang : ∀ c t, 0 < Real.cos (N c * t) * deriv (L c) t 1 -
      Real.sin (N c * t) * deriv (L c) t 0 := fun c t => by
    obtain ⟨h0, h1⟩ := deriv_cyl_apply (hP c) (N c) t
    have e : (L c : ℝ → EuclideanSpace ℝ (Fin 3)) =
        fun t => cyl (P c (N c * t)) (N c * t) := funext (hL c)
    rw [e, h0, h1]
    have e' : ∀ r R d C S : ℝ, C * (r * S + R * (C * d)) - S * (r * C + R * (-S * d)) =
        R * d * (C ^ 2 + S ^ 2) := fun r R d C S => by ring
    rw [e', Real.cos_sq_add_sin_sq, mul_one]
    exact mul_pos (hpos _ _) (Nat.cast_pos.2 (hN c))
  have hΦ := fun c => contDiff_pageDisc (L.contDiff c) (N c)
  obtain ⟨ε, hε, hεδ, T, hT⟩ := Knot.Tube.exists_eq_comp_univBall L
    (fun c => pageDisc (L c) (N c)) hΦ
    (fun c => pageDisc_add_two_pi (L.periodic c) (N c)) (fun c t => pageDisc_zero (L c) _ t)
    (fun c t => exists_equiv_fderiv_pageDisc (L.contDiff c) (hang c t)) hδ
  refine ⟨ε, hε, hεδ, T, Knot.Tube.preservesOrientation_toSphere T fun c => ⟨(0, 0), ?_⟩, hT⟩
  rw [show (T c : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) = _ from funext (hT c)]
  refine Knot.Tube.preservesAt_comp_univBall (((hΦ c).differentiable (by simp)).differentiableAt)
    hε ?_
  rw [det_fderiv_pageDisc (L.contDiff c)]
  exact hang c 0

/-- The strand before the last of the deformed loop meets the half-plane of the angle `0` at the
distance `2` from the axis. -/
theorem point_castSucc_last_zero (hlast : strandPerm u (Fin.last n) = Fin.last n) :
    point u b (Fin.last n).castSucc 0 = !₂[2, 0, 0] := by
  have hb : bump (halfWidth u) (0 : ℝ) = 1 :=
    bump_of_cos_eq_one (halfWidth_pos u) (halfWidth_le_pi u) Real.cos_zero
  obtain ⟨hr, hz⟩ := oldRadius_last_of_bump u hlast (θ := centre u) (by rw [sub_self, hb]; simp)
  simp only [point, radius_castSucc u hlast, height_castSucc, zero_add, hr, hz, hb, if_true]
  ext j
  fin_cases j <;> simp [cyl]
  norm_num

variable (i)

/-- **The meridian.**  In the closed braid of the twisted word the component of the last strand
is a meridian of the component of the strand before it. -/
theorem isMeridianComponent_of_twisted (b : Bool) (hi : i.val = n)
    (hlast : strandPerm u (Fin.last n) = Fin.last n)
    (hL : IsClosedBraidFrom (twisted u i b) f L) {cp cq : Fin m}
    (hp : f cp = (Fin.last n).castSucc) (hq : f cq = Fin.last (n + 1)) :
    L.IsMeridianComponent cq cp := by
  obtain ⟨Ls, hiso, hLs⟩ := exists_isotopicB_point u hi hL
  have hc := (confHomotopic_radius_height u i b hi).isConfLoop_right
  have hpq : cp ≠ cq := fun e =>
    (Fin.castSucc_lt_last (Fin.last n)).ne (hp.symm.trans ((congrArg f e).trans hq))
  obtain ⟨ε, hε, hε2, T, -, hT⟩ := exists_tube_pageDisc Ls (fun c => minimalPeriod_pos _ (f c))
    (P := fun c θ => (radius u (f c) θ, height u b (f c) θ))
    (fun c => (hc.contDiff_r _).prodMk (hc.contDiff_z _)) (fun c θ => hc.pos _ _) hLs
    (δ := √2) (by positivity)
  set r := ε / √2 with hr
  have hr0 : 0 < r := by positivity
  have hεr : ε = r * √2 := by rw [hr]; field_simp
  obtain ⟨L₁, hiso₁, hq₁, ho₁⟩ := exists_isotopicB_circle u hlast hL.1 hLs hq hr0
    ((div_le_one (by positivity)).2 hε2) 0
  let T' : Knot.Tube (L₁.component cp) :=
    { toFun := fun _ p => T cp (discTurn b p)
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_cle (T.contMDiff cp) _
      periodic' := fun _ t w => T.periodic cp t _
      mfderiv_injective' := fun _ p =>
        Knot.Tube.mfderiv_comp_cle_injective (T.contMDiff cp) _ p (T.mfderiv_injective cp _)
      injective' := fun a c t t' w w' h => by
        obtain ⟨-, hw, hk⟩ := T.injective h
        refine ⟨Subsingleton.elim a c, ?_, hk⟩
        exact congrArg Prod.snd ((discTurn b).injective (a₁ := (t, w)) (a₂ := (t, w'))
          (Prod.ext rfl hw))
      core' := fun _ t => by
        show T cp (discTurn b (t, 0)) = L₁ cp t
        rw [ho₁ cp hpq, ← T.core cp t, discTurn_apply]
        congr 2
        exact Complex.ext (by simp) rfl }
  refine ⟨hpq.symm, L₁, T', hiso.trans hiso₁, fun t => ?_, fun k hkq hkp => ?_⟩
  · -- the shrunk circle is the meridian
    show L₁ cq t = T cp (discTurn b (0, Complex.exp (t * Complex.I)))
    have hnorm : ‖(⟨sign b * (Complex.exp (t * Complex.I)).im,
        (Complex.exp (t * Complex.I)).re⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_re, Real.sqrt_eq_one]
      linear_combination Real.sin_sq_add_cos_sq t +
        Real.sin t ^ 2 * sign_mul_sign b
    rw [hq₁, discTurn_apply, hT, hεr, Knot.univBall_zero_apply_of_norm_eq_one hr0 hnorm, pageDisc,
      hLs, hp, mul_zero, point_castSucc_last_zero u hlast]
    ext j
    fin_cases j <;> simp [circle, cyl]
  · -- the tube misses the other components
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Knot.Tube.closedTube, Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨a, ⟨t, w⟩, -, rfl⟩ := hx
    obtain ⟨t', ht'⟩ := hx'
    have e : L₁ k t' = T cp (t, (discTurn b (t, w)).2) := ht'
    rw [ho₁ k hkq, ← T.core k t'] at e
    exact hkp (T.injective e).1

end MeridianStrand

end Braid
