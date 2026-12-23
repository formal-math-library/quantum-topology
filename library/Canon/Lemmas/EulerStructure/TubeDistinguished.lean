/-
Profile fields which represent the distinguished Euler structure of a solid torus of a tube.
-/
import Canon.Lemmas.EulerStructure.TubeProfile
import Canon.Lemmas.EulerStructure.TorusFieldHomology
import Canon.Lemmas.EulerStructure.TorusProfiles
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.TubeScale

/-!
# Distinguished fields on the solid tori of any tube

On a solid torus of a tube of any link two profile fields with real disc profiles are homologous
when their axial profiles have one sign on the core and both point outwards on the boundary.  So
a field running against the core that turns to the outward normal is distinguished: its opposite,
straightened near the core and twisted along the core run backwards, is homologous to it.

## Main results

* `Knot.Tube.homologousOn_profileField`: the criterion.
* `Knot.Tube.isDistinguishedField_profileField`: the distinguished field.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold3.IsChargeStructure Manifold3.UnknotCharge

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) {R : ℝ}
  {v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The profile against the core that turns to the outward normal, of size `c` on the collar. -/
def solidProfile (c r : ℝ) : ℝ × ℂ := (-unitClamp (1 - 2 * r), ((c / max r (1 / 2) : ℝ) : ℂ))

/-- The opposite of `solidProfile (1 / 2)`. -/
def oppositeProfile (r : ℝ) : ℝ × ℂ :=
  (Real.sin (Real.pi * unitClamp (2 - 2 * r)) + unitClamp (1 - 2 * r),
    ((Real.cos (Real.pi * unitClamp (2 - 2 * r)) * ((1 / 2) / max r (1 / 2)) : ℝ) : ℂ))

/-- The profile which is the direction of the core near it. -/
def straightProfile (r : ℝ) : ℝ × ℂ := (1, ((max 0 (r - 1 / 2) : ℝ) : ℂ))

/-- The twist of `straightProfile` along the core run backwards. -/
def twistProfile (r : ℝ) : ℝ × ℂ :=
  (-Real.cos (Real.pi * unitClamp (2 * r)),
    ((max 0 (r - 1 / 2) + Real.pi * Real.sinc (Real.pi * unitClamp (2 * r)) : ℝ) : ℂ))

theorem continuous_solidProfile (c : ℝ) : Continuous (solidProfile c) :=
  ((continuous_unitClamp.comp (by fun_prop)).neg).prodMk (Complex.continuous_ofReal.comp
    (continuous_const.div (continuous_id.max continuous_const) fun r =>
      (lt_of_lt_of_le (by norm_num) (le_max_right r _)).ne'))

theorem continuous_oppositeProfile : Continuous oppositeProfile := by
  have h : Continuous fun r : ℝ => Real.pi * unitClamp (2 - 2 * r) :=
    continuous_const.mul (continuous_unitClamp.comp (by fun_prop))
  exact ((Real.continuous_sin.comp h).add (continuous_unitClamp.comp (by fun_prop))).prodMk
    (Complex.continuous_ofReal.comp ((Real.continuous_cos.comp h).mul
      (continuous_const.div (continuous_id.max continuous_const) fun r =>
        (lt_of_lt_of_le (by norm_num) (le_max_right r _)).ne')))

theorem continuous_straightProfile : Continuous straightProfile := by
  unfold straightProfile
  fun_prop

theorem continuous_twistProfile : Continuous twistProfile := by
  have h : Continuous fun r : ℝ => Real.pi * unitClamp (2 * r) :=
    continuous_const.mul (continuous_unitClamp.comp (by fun_prop))
  exact (Real.continuous_cos.comp h).neg.prodMk (Complex.continuous_ofReal.comp
    ((continuous_const.max (by fun_prop)).add
      (continuous_const.mul (Real.continuous_sinc.comp h))))

/-- A homotopy of profiles without zeros that point outwards on the boundary shows the fields at
its ends homologous on the solid torus. -/
theorem homologousOn_family (hR : 1 < R) (i : Fin n) {F : ℝ → Fin n → ℝ → ℝ × ℂ}
    (hF : ∀ j, Continuous fun a : ℝ × ℝ => F a.1 j a.2)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      (F t i r).1 ≠ 0 ∨ r ≠ 0 ∧ (F t i r).2 ≠ 0)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (F t i 1).2.re) :
    HomologousOn {innerCollar T i} (solidTorus T i) (profileField T R (F 0) v)
      (profileField T R (F 1) v) := by
  have hmem : ∀ x ∈ solidTorus T i, ∃ p : ℝ × ℂ, ‖p.2‖ ≤ 1 ∧ T i p = x := by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact ⟨p, mem_closedBall_zero_iff.1 hp, rfl⟩
  have hc : ContinuousOn (fun a : ℝ × M =>
      (⟨a.2, profileField T R (F a.1) v a.2⟩ : TangentBundle (𝓡 3) M))
      (univ ×ˢ solidTorus T i) := by
    rintro ⟨t, x⟩ ⟨-, hx⟩
    obtain ⟨p, hp, rfl⟩ := hmem x hx
    exact (T.continuousAt_profileField hF t i p (hp.trans_lt hR)).continuousWithinAt
  have hout' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ A ⊆ solidTorus T i,
      IsOutwardOn {innerCollar T i} A (profileField T R (F t) v) := by
    intro t ht A hA
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := hmem x (hA hx)
      refine T.profileField_apply_ne_zero i p (hp.trans_lt hR) ?_
      rcases hne t ht ‖p.2‖ ⟨norm_nonneg _, hp⟩ with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨norm_ne_zero_iff.1 h, h'⟩
    rintro c rfl p hp -
    refine ⟨((F t i 1).1, (F t i 1).2.im, -2 * (F t i 1).2.re), ?_, by
      show -2 * (F t i 1).2.re < 0
      linarith [hout t ht]⟩
    rw [innerCollar, SphereTube.collar_eq_polar]
    dsimp only
    rw [T.mfderiv_comp_polarMap]
    have hq : polarMap 1 (-1 / 2) p = (p.1, Complex.exp (p.2.1 * Complex.I)) := by
      simp [polarMap, hp]
    have hn : ‖(polarMap 1 (-1 / 2) p).2‖ = 1 := by
      rw [hq]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [T.profileField_apply i _ (hn.trans_lt hR), profileVec, hn, fderiv_polarMap, hq]
    congr 2
    refine Eq.trans ?_ (show (1 : ℂ) * Complex.exp (p.2.1 * Complex.I) *
      ((F t i 1).2.re + (F t i 1).2.im * Complex.I) = _ by
        rw [hp]
        push_cast
        ring)
    rw [Complex.re_add_im]
    ring
  refine ⟨⟨hc.comp (Continuous.continuousOn (by fun_prop : Continuous fun x : M => ((0 : ℝ), x)))
      fun x hx => ⟨trivial, hx⟩, hout' 0 ⟨le_rfl, zero_le_one⟩ _ subset_rfl⟩,
    ⟨hc.comp (Continuous.continuousOn (by fun_prop : Continuous fun x : M => ((1 : ℝ), x)))
      fun x hx => ⟨trivial, hx⟩, hout' 1 ⟨zero_le_one, le_rfl⟩ _ subset_rfl⟩,
    fun x _ => ⟨fun t => profileField T R (F t) v, hc.mono ?_, fun t ht => hout' t ht _
      (sdiff_subset.trans (connectedComponentIn_subset _ x)), fun y _ => ⟨rfl, rfl⟩⟩⟩
  exact prod_mono (subset_univ _) (sdiff_subset.trans (connectedComponentIn_subset _ x))

/-- **Homologous profile fields.**  Two profiles with real disc parts whose axial parts have one
sign at the core and which point outwards on the boundary give homologous fields. -/
theorem homologousOn_profileField (hR : 1 < R) (i : Fin n) {f g : Fin n → ℝ → ℝ × ℂ}
    (hf : ∀ j, Continuous (f j)) (hg : ∀ j, Continuous (g j))
    (hfi : ∀ r ∈ Icc (0 : ℝ) 1, (f i r).2.im = 0 ∧ ((f i r).1 ≠ 0 ∨ (f i r).2.re ≠ 0))
    (hgi : ∀ r ∈ Icc (0 : ℝ) 1, (g i r).2.im = 0 ∧ ((g i r).1 ≠ 0 ∨ (g i r).2.re ≠ 0))
    (h0 : 0 < (f i 0).1 * (g i 0).1) (hf1 : 0 < (f i 1).2.re) (hg1 : 0 < (g i 1).2.re) :
    HomologousOn {innerCollar T i} (solidTorus T i) (profileField T R f v)
      (profileField T R g v) := by
  have step : ∀ e : Fin n → ℝ → ℝ × ℂ, (∀ j, Continuous (e j)) →
      (∀ r ∈ Icc (0 : ℝ) 1, (e i r).2.im = 0 ∧ ((e i r).1 ≠ 0 ∨ (e i r).2.re ≠ 0)) →
      (e i 0).1 ≠ 0 → 0 < (e i 1).2.re →
      HomologousOn {innerCollar T i} (solidTorus T i) (profileField T R e v)
        (profileField T R (fun j r => e j r + (0, Complex.I)) v) := by
    intro e he hei h0 h1
    have key := T.homologousOn_family (R := R) (v := v) hR i
      (F := fun t j r => e j r + t • ((0 : ℝ), Complex.I))
      (fun j => ((he j).comp continuous_snd).add (continuous_fst.smul continuous_const))
      (fun t _ r hr => ?_) fun t _ => by simpa using h1
    · simpa using key
    by_cases ha : (e i r).1 = 0
    · refine Or.inr ⟨fun h => h0 (h ▸ ha), fun h => ?_⟩
      exact (hei r hr).2.elim (fun h' => h' ha)
        fun h' => h' (by simpa using congrArg Complex.re h)
    · exact Or.inl (by simpa using ha)
  have hfa : (f i 0).1 ≠ 0 := left_ne_zero_of_mul h0.ne'
  have hga : (g i 0).1 ≠ 0 := right_ne_zero_of_mul h0.ne'
  refine (step f hf hfi hfa hf1).trans (HomologousOn.trans ?_ (step g hg hgi hga hg1).symm)
  have key := T.homologousOn_family (R := R) (v := v) hR i
    (F := fun t j r => (1 - t) • (f j r + (0, Complex.I)) + t • (g j r + (0, Complex.I)))
    (fun j => ((continuous_const.sub continuous_fst).smul
      (((hf j).comp continuous_snd).add continuous_const)).add
      (continuous_fst.smul (((hg j).comp continuous_snd).add continuous_const)))
    (fun t ht r hr => ?_) fun t ht => ?_
  · simpa using key
  · by_cases hr0 : r = 0
    · subst hr0
      left
      simpa using SphereTube.combination_ne_zero ht h0
    · refine Or.inr ⟨hr0, fun h => ?_⟩
      have := congrArg Complex.im h
      simp [(hfi r hr).1, (hgi r hr).1] at this
  · have := SphereTube.combination_neg ht (neg_lt_zero.2 hf1) (neg_lt_zero.2 hg1)
    simp
    linarith

omit [IsManifold (𝓡 3) ∞ M] in
/-- A multiple of the differential of a tube is the differential at the multiple. -/
theorem smul_mfderiv_apply (i : Fin n) (q : ℝ × ℂ) (c : ℝ) (u : ℝ × ℂ) :
    (c • mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q u : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q (c • u) :=
  ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q).map_smul c u).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- On the collar of radius `[1 / 2, 1]` the opposite profile is the opposite of
`solidProfile (1 / 2)`, and inside it is its negative. -/
theorem isOppositeOn_profileField (hR : 1 < R) (i : Fin n) :
    IsOppositeOn {innerCollar T i} (solidTorus T i)
      (profileField T R (fun _ => solidProfile (1 / 2)) v)
      (profileField T R (fun _ => oppositeProfile) v) := by
  refine ⟨?_, ?_⟩
  · rintro c rfl p ⟨h0, h1⟩
    rw [innerCollar, SphereTube.collar_eq_polar]
    dsimp only
    rw [T.mfderiv_comp_polarMap, T.mfderiv_comp_polarMap, fderiv_polarMap, fderiv_polarMap]
    set r := 1 + -1 / 2 * p.2.2 with hr
    have hr0 : 1 / 2 ≤ r := by simp only [r]; linarith
    have hn : ‖(polarMap 1 (-1 / 2) p).2‖ = r := by
      show ‖((r : ℝ) : ℂ) * _‖ = r
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hlt : ‖(polarMap 1 (-1 / 2) p).2‖ < R := by
      rw [hn]
      simp only [r]
      linarith
    rw [T.profileField_apply i _ hlt, T.profileField_apply i _ hlt, profileVec, profileVec, hn]
    have hb : ((1 / 2 / max r (1 / 2) : ℝ) : ℂ) * (r : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [max_eq_left hr0, ← Complex.ofReal_mul]
      congr 1
      field_simp
    have hs : unitClamp (2 - 2 * r) = p.2.2 := by
      rw [show 2 - 2 * r = p.2.2 by simp only [r]; ring, unitClamp_of_mem ⟨h0, h1⟩]
    have hw : (polarMap 1 (-1 / 2) p).2 = (r : ℂ) * Complex.exp (p.2.1 * Complex.I) := rfl
    have hcut : unitClamp (1 - 2 * r) = 0 := unitClamp_of_nonpos (by linarith)
    have hu : ((solidProfile (1 / 2) r).1, (solidProfile (1 / 2) r).2 * (polarMap 1 (-1 / 2) p).2) =
        (((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp (p.2.1 * Complex.I)) : ℝ × ℂ) := by
      refine Prod.ext (by simp [solidProfile, hcut]) ?_
      show ((1 / 2 / max r (1 / 2) : ℝ) : ℂ) * _ = _
      rw [hw, ← mul_assoc, hb]
    rw [hu]
    refine ⟨?_, ?_⟩
    · congr 2
      simp only
      push_cast
      ring
    · refine Eq.trans ?_ (congrArg₂ (· + ·) (T.smul_mfderiv_apply i _ _ _).symm
        (T.smul_mfderiv_apply i _ _ _).symm)
      refine Eq.trans ?_ ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (polarMap 1 (-1 / 2) p) :
        (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).map_add _ _)
      congr 1
      refine Prod.ext (by simp [oppositeProfile, hs, hcut]; exact (zero_add _).symm) ?_
      show ((Real.cos (Real.pi * unitClamp (2 - 2 * r)) * (1 / 2 / max r (1 / 2)) : ℝ) : ℂ) *
        (polarMap 1 (-1 / 2) p).2 = _
      rw [hs, hw, Complex.ofReal_mul, mul_assoc, ← mul_assoc ((1 / 2 / max r (1 / 2) : ℝ) : ℂ), hb]
      simp [Prod.smul_mk, Complex.real_smul]
      exact (add_zero _).symm
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ hnot
    rw [mem_closedBall_zero_iff] at hw
    have hlt : ‖w‖ < 1 / 2 := by
      by_contra hge
      rw [not_lt] at hge
      refine hnot _ rfl (t, Complex.arg w, 2 - 2 * ‖w‖) ⟨by linarith, by linarith⟩ ?_
      show T i (t, w) = innerCollar T i (t, Complex.arg w, 2 - 2 * ‖w‖)
      unfold innerCollar collar
      dsimp only
      rw [show 1 + -1 * (2 - 2 * ‖w‖) / 2 = ‖w‖ by ring, Complex.norm_mul_exp_arg_mul_I]
    rw [T.profileField_apply i _ (hw.trans_lt hR), T.profileField_apply i _ (hw.trans_lt hR)]
    refine Eq.trans ?_ ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, w) :
      (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).map_neg _)
    congr 1
    have hs : unitClamp (2 - 2 * ‖w‖) = 1 := unitClamp_of_one_le (by linarith)
    refine Prod.ext ?_ ?_ <;> simp [profileVec, oppositeProfile, solidProfile, hs]
    · exact (neg_neg _).symm
    · rfl

/-- The core of the `i`-th solid torus run backwards, with the tube of half the radius. -/
def backTube (i : Fin n) : Tube (L.component i).reverse :=
  ((T.componentTube i).scale (1 / 2) (by norm_num)).rev

omit [IsManifold (𝓡 3) ∞ M] in
/-- The point `(t, w)` of `backTube i` is the point `(-t, w̄ / 2)` of the solid torus. -/
theorem backTube_apply (i : Fin n) (t : ℝ) (w : ℂ) :
    T.backTube i 0 (t, w) = T i (-t, ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ w) := rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of `backTube i`. -/
theorem mfderiv_backTube (i : Fin n) (t : ℝ) (w : ℂ) (u : ℝ × ℂ) :
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T.backTube i 0) (t, w) u :
      EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (-t, ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ w)
        (-u.1, ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ u.2) :=
  (SphereTube.mfderiv_rev _ 0 (t, w) u).trans (Tube.mfderiv_scale _ _ _ 0 _ _)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The twist profile is the twist of the straightened one along the core run backwards. -/
theorem isTwistOn_profileField (hR : 1 < R) (i : Fin n) :
    IsTwistOn (solidTorus T i) (T.backTube i)
      (profileField T R (fun _ => straightProfile) v)
      (profileField T R (fun _ => twistProfile) v) := by
  refine ⟨?_, fun t w hw => ?_, ?_⟩
  · refine Subset.trans ?_ (interior_maximal (image_mono (prod_mono subset_rfl
      ball_subset_closedBall)) (T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)))
    intro x hx
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim j 0
    rw [mem_closedBall_zero_iff] at hw
    refine ⟨_, ⟨mem_univ _, ?_⟩, (T.backTube_apply i t w).symm⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_conj]
    norm_num
    linarith
  · have hn : ‖((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ w‖ = ‖w‖ / 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_conj]
      norm_num
      ring
    have hlt : ‖((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ w‖ < R := by
      rw [hn]
      linarith
    have hstr : max 0 (‖w‖ / 2 - 1 / 2) = 0 := max_eq_left (by linarith)
    have hc : unitClamp (2 * (‖w‖ / 2)) = ‖w‖ := by
      rw [show 2 * (‖w‖ / 2) = ‖w‖ by ring, unitClamp_of_mem ⟨norm_nonneg w, hw⟩]
    rw [T.backTube_apply]
    refine ⟨Eq.trans ?_ (T.mfderiv_backTube i t w _).symm,
      Eq.trans ?_ (T.mfderiv_backTube i t w _).symm⟩
    · rw [T.profileField_apply i _ hlt]
      congr 1
      simp only [profileVec, hn, straightProfile, hstr]
      simp
      rfl
    · rw [T.profileField_apply i _ hlt]
      congr 1
      simp only [profileVec, hn, twistProfile, hstr, hc, zero_add]
      refine Prod.ext rfl ?_
      dsimp only
      rw [map_mul, Complex.conj_ofReal]
      rcases eq_or_ne w 0 with rfl | hw0
      · simp
      · rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (norm_ne_zero_iff.2 hw0))]
        simp
        field_simp
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ hnot
    rw [mem_closedBall_zero_iff] at hw
    have hgt : 1 / 2 < ‖w‖ := by
      by_contra hle
      rw [not_lt] at hle
      refine hnot (mem_iUnion.2 ⟨0, (-t, 2 * starRingEnd ℂ w), ⟨mem_univ _, ?_⟩, ?_⟩)
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_two, Complex.norm_conj]
        linarith
      · rw [T.backTube_apply, map_mul, Complex.conj_conj, map_ofNat, neg_neg]
        simp
    rw [T.profileField_apply i _ (hw.trans_lt hR), T.profileField_apply i _ (hw.trans_lt hR)]
    have hc : unitClamp (2 * ‖w‖) = 1 := unitClamp_of_one_le (by linarith)
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [profileVec, straightProfile, twistProfile, hc,
      Real.sinc_of_ne_zero Real.pi_ne_zero]

/-- **Distinguished fields.**  A profile field whose profile in the solid torus is real, runs
against the core on it and points outwards on the boundary represents the distinguished Euler
structure. -/
theorem isDistinguishedField_profileField (hR : 1 < R) (i : Fin n) {f : Fin n → ℝ → ℝ × ℂ}
    (hf : ∀ j, Continuous (f j))
    (hfi : ∀ r ∈ Icc (0 : ℝ) 1, (f i r).2.im = 0 ∧ ((f i r).1 ≠ 0 ∨ (f i r).2.re ≠ 0))
    (h0 : (f i 0).1 < 0) (h1 : 0 < (f i 1).2.re) :
    IsDistinguishedField T i (profileField T R f v) := by
  have hpos : ∀ c : ℝ, 0 < c → ∀ r : ℝ, 0 < c / max r (1 / 2) := fun c hc r =>
    div_pos hc (lt_of_lt_of_le (by norm_num) (le_max_right r _))
  have hsolid : ∀ r ∈ Icc (0 : ℝ) 1, (solidProfile (1 / 2) r).2.im = 0 ∧
      ((solidProfile (1 / 2) r).1 ≠ 0 ∨ (solidProfile (1 / 2) r).2.re ≠ 0) := fun r _ =>
    ⟨Complex.ofReal_im _, Or.inr (hpos _ one_half_pos r).ne'⟩
  have hopp : ∀ r ∈ Icc (0 : ℝ) 1, (oppositeProfile r).2.im = 0 ∧
      ((oppositeProfile r).1 ≠ 0 ∨ (oppositeProfile r).2.re ≠ 0) := fun r _ => by
    refine ⟨Complex.ofReal_im _, ?_⟩
    by_cases h : Real.cos (Real.pi * unitClamp (2 - 2 * r)) = 0
    · refine Or.inl (ne_of_gt ?_)
      have e := eq_half_of_cos_pi_mul_eq_zero (unitClamp_mem _) h
      show 0 < Real.sin _ + _
      rw [e, mul_one_div, Real.sin_pi_div_two]
      linarith [(unitClamp_mem (1 - 2 * r)).1]
    · exact Or.inr (mul_ne_zero h (hpos _ one_half_pos r).ne')
  have hstr : ∀ r ∈ Icc (0 : ℝ) 1, (straightProfile r).2.im = 0 ∧
      ((straightProfile r).1 ≠ 0 ∨ (straightProfile r).2.re ≠ 0) := fun r _ =>
    ⟨Complex.ofReal_im _, Or.inl one_ne_zero⟩
  have htw : ∀ r ∈ Icc (0 : ℝ) 1, (twistProfile r).2.im = 0 ∧
      ((twistProfile r).1 ≠ 0 ∨ (twistProfile r).2.re ≠ 0) := fun r _ => by
    refine ⟨Complex.ofReal_im _, ?_⟩
    by_cases h : (twistProfile r).1 = 0
    · refine Or.inr (add_pos_of_nonneg_of_pos (le_max_left _ _) (mul_pos Real.pi_pos ?_)).ne'
      rw [eq_half_of_cos_pi_mul_eq_zero (unitClamp_mem _) (neg_eq_zero.1 h)]
      exact sinc_pi_mul_pos (by norm_num) (by norm_num)
    · exact Or.inl h
  have hone : unitClamp (1 : ℝ) = 1 := unitClamp_of_one_le le_rfl
  have hzero : unitClamp (0 : ℝ) = 0 := unitClamp_of_nonpos le_rfl
  have h0s : (solidProfile (1 / 2) 0).1 = -1 := by simp [solidProfile, hone]
  have h0o : (oppositeProfile 0).1 = 1 := by
    simp [oppositeProfile, hone, unitClamp_of_one_le (one_le_two : (1 : ℝ) ≤ 2)]
  have h0t : (twistProfile 0).1 = -1 := by simp [twistProfile, hzero]
  have h1o : 0 < (oppositeProfile 1).2.re := by
    show 0 < Real.cos _ * _
    rw [show (2 : ℝ) - 2 * 1 = 0 by norm_num, hzero, mul_zero, Real.cos_zero, one_mul]
    exact hpos _ one_half_pos 1
  have h1s : 0 < (solidProfile (1 / 2) 1).2.re := hpos _ one_half_pos 1
  have h1str : 0 < (straightProfile 1).2.re := by norm_num [straightProfile]
  have h1t : 0 < (twistProfile 1).2.re := by
    show 0 < _ + _
    rw [unitClamp_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1), mul_one,
      Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]
    norm_num
  refine ⟨1 / 2, (L.component i).reverse, T.backTube i, T.backTube_apply i,
    profileField T R (fun _ => oppositeProfile) v,
    ⟨_, T.homologousOn_profileField hR i hf (fun _ => continuous_solidProfile (1 / 2)) hfi hsolid
      (by rw [h0s]; linarith) h1 h1s, T.isOppositeOn_profileField hR i⟩,
    ⟨_, _, T.homologousOn_profileField hR i (fun _ => continuous_oppositeProfile)
      (fun _ => continuous_straightProfile) hopp hstr (by rw [h0o]; simp [straightProfile]) h1o
      h1str, T.isTwistOn_profileField hR i,
      T.homologousOn_profileField hR i (fun _ => continuous_twistProfile) hf htw hfi
        (by rw [h0t]; linarith) h1t h1⟩⟩

end Knot.Tube

end
