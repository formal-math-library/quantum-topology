import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction

/-!
# Charts of the standard punctured spheres in which the seams are straight

The chart of a realised standard surface is sheared by a quarter turn in the collar of each circle.
Here the shear is undone. In the new chart, onto the same plane model, the seams taken together are
the points of the real axis.

## Main definitions

* `ComplementaryLemmas.unshear`: the homeomorphism of the plane that turns back the collars.
* `ComplementaryLemmas.straight`: the chart with straight seams.

## Main results

* `ComplementaryLemmas.straight_param`: the boundary circles in the new chart.
* `ComplementaryLemmas.exists_mem_seamSet_iff`: a point lies on a seam if and only if its image in the new
  chart is real.
-/

open Set Topology Complex ComplexConjugate ModularFunctor StandardSurfaceConstruction
open scoped Real

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ}

/-- The angle by which the collar of the circle `j` is turned back at the distance `ρ` from the
centre of the circle: a quarter turn at the circle, none from depth `1` on. -/
def quarterAngle (n : ℕ) (j : Fin n) (ρ : ℝ) : ℝ :=
  if (j : ℕ) = 0 then π / 2 * clamp ((ρ - (1 - dlt n)) / dlt n)
  else π / 2 * (1 - clamp ((ρ - modelRadius n) / dlt n))

/-- The angle depends continuously on the distance. -/
theorem continuous_quarterAngle (n : ℕ) (j : Fin n) : Continuous (quarterAngle n j) := by
  have := Profile.continuous_clamp
  unfold quarterAngle
  split_ifs <;> fun_prop

/-- The plane homeomorphism that turns back the collar of the circle `j`. -/
def turnCollar (n : ℕ) (j : Fin n) : ℂ ≃ₜ ℂ where
  toFun := rotAbout (ctr n j) (quarterAngle n j)
  invFun := rotAbout (ctr n j) (-quarterAngle n j)
  left_inv := Twists.T_neg _ _
  right_inv := Twists.T_neg' _ _
  continuous_toFun := Twists.T_cont1 _ _ (continuous_quarterAngle n j)
  continuous_invFun := Twists.T_cont1 _ _ (continuous_quarterAngle n j).neg

/-- The plane homeomorphism that turns back the collars of all circles. -/
def unshear (n : ℕ) : ℂ ≃ₜ ℂ :=
  (List.finRange n).foldr (fun j e => e.trans (turnCollar n j)) (Homeomorph.refl ℂ)

/-- The side of the collar of the circle `j` on which the circle lies, with the collar. -/
def collarSide (n : ℕ) (j : Fin n) : Set ℂ :=
  {z | if (j : ℕ) = 0 then 1 - dlt n ≤ ‖z‖ else ‖z - modelCentre n j‖ ≤ modelRadius n + dlt n}

/-- Where the angle is not zero we are on the side of the circle. -/
theorem mem_collarSide_of_ne_zero {j : Fin n} {z : ℂ}
    (h : quarterAngle n j ‖z - ctr n j‖ ≠ 0) : z ∈ collarSide n j := by
  have hd := Profile.dlt_pos j.pos
  by_contra hz
  refine h ?_
  unfold quarterAngle
  by_cases hj : (j : ℕ) = 0
  · have hz' : ‖z‖ < 1 - dlt n := not_le.1 fun h' => hz (by simpa [collarSide, hj] using h')
    rw [if_pos hj, Profile.ctr_zero _ hj, sub_zero,
      Profile.clamp_lo _ (Profile.div_nonpos' _ _ hd (by linarith)), mul_zero]
  · have hz' : modelRadius n + dlt n < ‖z - modelCentre n j‖ :=
      not_le.1 fun h' => hz (by simpa [collarSide, hj] using h')
    rw [if_neg hj, Profile.ctr_ne _ hj,
      Profile.clamp_hi _ (Profile.one_le_div' _ _ hd (by linarith)), sub_self, mul_zero]

/-- The sides of two circles are disjoint. -/
theorem collarSide_disjoint {j k : Fin n} {z : ℂ} (hj : z ∈ collarSide n j)
    (hk : z ∈ collarSide n k) : j = k := by
  have hr := Profile.r_pos j.pos
  have hd := @Profile.dlt_eq n
  by_contra hjk
  unfold collarSide at hj hk
  by_cases h0 : (j : ℕ) = 0
  · have h1 : (k : ℕ) ≠ 0 := fun h => hjk (Fin.ext (h0.trans h.symm))
    have hj' : 1 - dlt n ≤ ‖z‖ := by simpa [h0] using hj
    have hk' : ‖z - modelCentre n k‖ ≤ modelRadius n + dlt n := by simpa [h1] using hk
    linarith [Profile.near_norm k h1 z _ hk']
  · have hj' : ‖z - modelCentre n j‖ ≤ modelRadius n + dlt n := by simpa [h0] using hj
    by_cases h1 : (k : ℕ) = 0
    · have hk' : 1 - dlt n ≤ ‖z‖ := by simpa [h1] using hk
      linarith [Profile.near_norm j h0 z _ hj']
    · have hk' : ‖z - modelCentre n k‖ ≤ modelRadius n + dlt n := by simpa [h1] using hk
      linarith [Profile.far j k h0 h1 hjk z _ hj']

/-- On the side of a circle the angles of the other circles vanish. -/
theorem quarterAngle_eq_zero_of_mem {j k : Fin n} (hjk : j ≠ k) {z : ℂ}
    (hj : z ∈ collarSide n j) : quarterAngle n k ‖z - ctr n k‖ = 0 := by
  by_contra h
  exact hjk (collarSide_disjoint hj (mem_collarSide_of_ne_zero h))

/-- Turning back a collar keeps the distance to its centre. -/
theorem norm_turnCollar_sub (j : Fin n) (z : ℂ) : ‖turnCollar n j z - ctr n j‖ = ‖z - ctr n j‖ :=
  Twists.T_norm _ _ _

/-- A point at which the angle of a circle vanishes is not moved. -/
theorem turnCollar_of_eq_zero {j : Fin n} {z : ℂ} (h : quarterAngle n j ‖z - ctr n j‖ = 0) :
    turnCollar n j z = z :=
  Profile.rot_one _ _ _ (by rw [h, Circle.exp_zero])

/-- A point stays on the side of a circle when its collar is turned back. -/
theorem turnCollar_mem_collarSide {j : Fin n} {z : ℂ} (h : z ∈ collarSide n j) :
    turnCollar n j z ∈ collarSide n j := by
  have h1 := norm_turnCollar_sub j z
  unfold collarSide at h ⊢
  by_cases h0 : (j : ℕ) = 0
  · rw [Profile.ctr_zero _ h0, sub_zero, sub_zero] at h1
    simpa [h0, h1] using h
  · rw [Profile.ctr_ne _ h0] at h1
    simpa [h0, h1] using h

/-- On the side of a circle only its own collar is turned back. -/
theorem unshear_of_mem {j : Fin n} {z : ℂ} (h : z ∈ collarSide n j) :
    unshear n z = turnCollar n j z := by
  have key : ∀ l : List (Fin n), l.Nodup →
      l.foldr (fun j e => e.trans (turnCollar n j)) (Homeomorph.refl ℂ) z =
        if j ∈ l then turnCollar n j z else z := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldr_cons, Homeomorph.trans_apply, ih hl.2]
      by_cases hja : j = a
      · subst hja
        rw [if_neg hl.1, if_pos List.mem_cons_self]
      · have hmem : (j ∈ a :: l) ↔ j ∈ l := by simp [hja]
        rw [if_congr hmem rfl rfl]
        split_ifs
        · exact turnCollar_of_eq_zero
            (quarterAngle_eq_zero_of_mem hja (turnCollar_mem_collarSide h))
        · exact turnCollar_of_eq_zero (quarterAngle_eq_zero_of_mem hja h)
  exact (key _ (List.nodup_finRange n)).trans (if_pos (List.mem_finRange j))

/-- A point at which all angles vanish is not moved. -/
theorem unshear_of_eq_zero {z : ℂ} (h : ∀ j : Fin n, quarterAngle n j ‖z - ctr n j‖ = 0) :
    unshear n z = z := by
  have key : ∀ l : List (Fin n),
      l.foldr (fun j e => e.trans (turnCollar n j)) (Homeomorph.refl ℂ) z = z := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons, Homeomorph.trans_apply, ih, turnCollar_of_eq_zero (h a)]
  exact key _

/-- The half cores of the model are not moved. -/
theorem unshear_of_mem_halfCore {sg : ℝ} {z : ℂ} (h : z ∈ halfCore n sg) : unshear n z = z := by
  refine unshear_of_eq_zero fun j => ?_
  have hd := Profile.dlt_pos j.pos
  unfold quarterAngle
  by_cases hj : (j : ℕ) = 0
  · rw [if_pos hj, Profile.ctr_zero _ hj, sub_zero,
      Profile.clamp_lo _ (Profile.div_nonpos' _ _ hd (by linarith [h.2.1])), mul_zero]
  · rw [if_neg hj, Profile.ctr_ne _ hj,
      Profile.clamp_hi _ (Profile.one_le_div' _ _ hd (by linarith [h.2.2 j hj])), sub_self,
      mul_zero]

/-- The sense in which the angular coordinate of a collar runs. -/
def collarSign (n : ℕ) (j : Fin n) : ℝ := if (j : ℕ) = 0 then 1 else -1

/-- In the coordinates of the collar the shear by a quarter turn is undone. -/
theorem unshear_pol (j : Fin n) (θ s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    unshear n (Pol n j θ s) = Pol n j (θ + collarSign n j * (1 - s)) s := by
  have hd := Profile.dlt_pos j.pos
  have hN := Profile.norm_pol j θ s hs
  have hmem : Pol n j θ s ∈ collarSide n j := by
    unfold collarSide
    by_cases hj : (j : ℕ) = 0
    · rw [Profile.ctr_zero _ hj, Profile.rad_zero _ hj, sub_zero] at hN
      have : 1 - dlt n ≤ ‖Pol n j θ s‖ := by nlinarith [hs.2]
      simpa [hj] using this
    · rw [Profile.ctr_ne _ hj, Profile.rad_ne _ hj] at hN
      have : ‖Pol n j θ s - modelCentre n j‖ ≤ modelRadius n + dlt n := by nlinarith [hs.2]
      simpa [hj] using this
  rw [unshear_of_mem hmem]
  change rotAbout (ctr n j) (quarterAngle n j) (Pol n j θ s) = _
  unfold rotAbout
  rw [hN]
  by_cases hj : (j : ℕ) = 0
  · rw [Profile.rad_zero _ hj, Profile.ctr_zero _ hj, quarterAngle, if_pos hj, collarSign,
      if_pos hj, show (1 - s * dlt n - (1 - dlt n)) / dlt n = 1 - s by field_simp; ring,
      Profile.clamp_mid _ (by linarith [hs.2]) (by linarith [hs.1])]
    unfold Pol
    rw [if_pos hj, if_pos hj, zero_add, sub_zero, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
      show π / 2 * (θ + s) + π / 2 * (1 - s) = π / 2 * (θ + 1 * (1 - s) + s) by ring]
  · rw [Profile.rad_ne _ hj, Profile.ctr_ne _ hj, quarterAngle, if_neg hj, collarSign, if_neg hj,
      show (modelRadius n + s * dlt n - modelRadius n) / dlt n = s by field_simp; ring,
      Profile.clamp_mid _ hs.1 hs.2]
    unfold Pol
    rw [if_neg hj, if_neg hj, add_sub_cancel_left, mul_assoc, Profile.conj_exp, Profile.conj_exp,
      ← Circle.coe_mul, ← Circle.exp_add,
      show -(π / 2 * (θ - s)) + π / 2 * (1 - s) = -(π / 2 * (θ + -1 * (1 - s) - s)) by ring]

/-- The coordinates of the collar before the shear is undone. -/
theorem unshear_pol_sub (j : Fin n) (θ s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    unshear n (Pol n j (θ - collarSign n j * (1 - s)) s) = Pol n j θ s := by
  rw [unshear_pol j _ s hs, sub_add_cancel]

/-- The plane model goes to itself. -/
theorem unshear_mem_modelSurface_iff (hn : 0 < n) (z : ℂ) :
    z ∈ modelSurface n ↔ unshear n z ∈ modelSurface n := by
  have hmodel := (Raw.ModelCover_h n hn).1
  constructor
  · intro hz
    rcases (hmodel z).1 hz with h | h | ⟨j, θ, s, hs, h⟩
    · rwa [unshear_of_mem_halfCore h]
    · rwa [unshear_of_mem_halfCore h]
    · rw [h]
      exact (hmodel _).2 (.inr (.inr ⟨j, _, s, hs, unshear_pol j θ s hs⟩))
  · intro hz
    rcases (hmodel _).1 hz with h | h | ⟨j, θ, s, hs, h⟩
    · rwa [(unshear n).injective (unshear_of_mem_halfCore h)] at hz
    · rwa [(unshear n).injective (unshear_of_mem_halfCore h)] at hz
    · rw [(unshear n).injective (h.trans (unshear_pol_sub j θ s hs).symm)]
      exact (hmodel _).2 (.inr (.inr ⟨j, _, s, hs, rfl⟩))

/-- The chart of a realised standard surface with the collars turned back. -/
def straight (S : StdS n) (hn : 0 < n) : S.Q.carrier ≃ₜ modelSurface n :=
  S.Q.chart.trans ((unshear n).subtype (unshear_mem_modelSurface_iff hn))

/-- The new chart in terms of the old one. -/
theorem straight_apply (S : StdS n) (hn : 0 < n) (x : S.Q.carrier) :
    (straight S hn x : ℂ) = unshear n (S.Q.chart x) :=
  rfl

/-- The parametrisation of the circle `j` in the new chart. -/
def straightParam (n : ℕ) (j : Fin n) (w : ℂ) : ℂ :=
  if (j : ℕ) = 0 then I * w else modelCentre n j + (modelRadius n : ℂ) * (I * conj w)

/-- The boundary circles in the new chart. -/
theorem straight_param (S : StdS n) (hn : 0 < n) (j : Fin n) (t : stdPLCircle) :
    (straight S hn (S.Q.param (S.Q.numbering j) t) : ℂ) = straightParam n j (circ t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, Circle.exp φ = circ t := ⟨_, Circle.exp_arg _⟩
  have hpi := Real.pi_pos
  have h1 : modelParam n j (circ t) = Pol n j (2 * φ / π) 0 := by
    unfold modelParam Pol
    split_ifs
    · rw [← hφ, show π / 2 * (2 * φ / π + 0) = φ by field_simp; ring]
      simp
    · rw [← hφ, show π / 2 * (2 * φ / π - 0) = φ by field_simp; ring]
      simp
  have hI : (Circle.exp (π / 2) : ℂ) = I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [straight_apply, S.Q.chart_param, S.circle_eq, h1, unshear_pol j _ 0 h0]
  unfold straightParam Pol collarSign
  split_ifs
  · rw [show π / 2 * (2 * φ / π + 1 * (1 - 0) + 0) = π / 2 + φ by field_simp; ring, Circle.exp_add,
      Circle.coe_mul, hI, hφ]
    simp
  · rw [show π / 2 * (2 * φ / π + -1 * (1 - 0) - 0) = -(π / 2) + φ by field_simp; ring,
      Circle.exp_add, Circle.coe_mul, map_mul, Profile.conj_exp, neg_neg, hI, hφ]
    simp

/-- `Family.pol_period` for the polar coordinates of `ModularFunctor.modelSurface`: the angular
coordinate of a collar counts modulo `4`. -/
theorem pol_add_four_mul (j : Fin n) (θ s : ℝ) (q : ℤ) : Pol n j (θ + 4 * q) s = Pol n j θ s :=
  Family.pol_period j θ s q

/-- The height over the real axis, in the coordinates of a collar. -/
theorem im_unshear_pol (j : Fin n) (θ s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (unshear n (Pol n j θ s)).im = Model.rad n j s * Real.sin (π / 2 * (θ + 1)) := by
  rw [unshear_pol j θ s hs]
  unfold Pol collarSign
  by_cases hj : (j : ℕ) = 0
  · rw [if_pos hj, if_pos hj, Profile.rad_zero _ hj, Complex.im_ofReal_mul, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im,
      show π / 2 * (θ + 1 * (1 - s) + s) = π / 2 * (θ + 1) by ring]
  · rw [if_neg hj, if_neg hj, Profile.rad_ne _ hj, Complex.add_im, Seams.mc_eq, Complex.ofReal_im,
      zero_add, Complex.im_ofReal_mul, Complex.conj_im, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im,
      show π / 2 * (θ + 1) = π / 2 * (θ + -1 * (1 - s) - s) + π by ring, Real.sin_add_pi]

/-- The points of a collar that become real are those with an odd angular coordinate. -/
theorem im_unshear_pol_eq_zero_iff (j : Fin n) (θ s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (unshear n (Pol n j θ s)).im = 0 ↔ ∃ m : ℤ, θ = 2 * m - 1 := by
  have hpi := Real.pi_pos
  have hrad : Model.rad n j s ≠ 0 := (Seams.rad_pos j s hs).ne'
  rw [im_unshear_pol j θ s hs, mul_eq_zero, or_iff_right hrad, Real.sin_eq_zero_iff]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · have : π * (2 * m - 1 - θ) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hpi.ne']
  · rw [h]
    ring

/-- **The seams are straight.** The points of the seams of a realised standard surface are those
that the new chart sends to the real axis. -/
theorem exists_mem_seamSet_iff (S : StdS n) (hn : 0 < n) (x : S.Q.carrier) :
    (∃ j, x ∈ seamSet S j) ↔ (straight S hn x : ℂ).im = 0 := by
  obtain ⟨hmodel, -, -, hreal⟩ := Raw.ModelCover_h n hn
  constructor
  · rintro ⟨j, hx⟩
    obtain ⟨t, ht, h⟩ := Seams.chart_edge S j x hx
    rw [straight_apply, h]
    rcases Seams.F0_cases j t with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [h2, im_unshear_pol_eq_zero_iff _ _ _ ⟨by linarith [ht.1], by linarith⟩]
      exact ⟨1, by norm_num⟩
    · have h4 := Seams.mid_core j (3 * t - 1) ⟨by linarith, by linarith⟩
      rw [h3, unshear_of_mem_halfCore h4, Complex.ofReal_im]
    · rw [h2, im_unshear_pol_eq_zero_iff _ _ _ ⟨by linarith [ht.2], by linarith⟩]
      exact ⟨2, by norm_num⟩
  · intro hx
    rw [straight_apply] at hx
    have hχ : ∀ (j : Fin n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (S.Q.chart x : ℂ) = Seams.F n j 0 t →
        ∃ j, x ∈ seamSet S j := fun j t ht h => by
      obtain ⟨y, hy, hy'⟩ := Seams.edge_of_t RealFacts_h KnGood_h S j t ht
      rw [S.Q.chart.injective (Subtype.ext (h.trans hy'.symm))]
      exact ⟨j, hy⟩
    have hcore : ∀ sg : ℝ, sg = 1 ∨ sg = -1 → (S.Q.chart x : ℂ) ∈ halfCore n sg →
        ∃ j, x ∈ seamSet S j := fun sg _ h => by
      rw [unshear_of_mem_halfCore h] at hx
      have hh : ∀ sg' : ℝ, (S.Q.chart x : ℂ) ∈ halfCore n sg' := fun sg' =>
        ⟨by rw [hx, mul_zero], h.2⟩
      obtain ⟨j, t, ht, e⟩ := (Raw.PortFacts_h n hn).2.1 _ (hh 1) (hh (-1))
      refine hχ j (1 / 3 + t / 3) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (e.trans ?_)
      rw [Seams.F0_seg j t ht]
      have h1 := Seams.pol11 j
      have h3 := Seams.pol31 (finRotate n j)
      change ((1 - t : ℝ) : ℂ) * Pol n j 1 1 + (t : ℂ) * Pol n (finRotate n j) 3 1 = _
      rw [h1, h3]
      push_cast
      ring
    rcases (hmodel _).1 (S.Q.chart x).2 with h | h | ⟨j, θ, s, hs, h⟩
    · exact hcore 1 (.inl rfl) h
    · exact hcore (-1) (.inr rfl) h
    · rw [h] at hx
      obtain ⟨m, rfl⟩ := (im_unshear_pol_eq_zero_iff j θ s hs).1 hx
      rcases Int.even_or_odd' m with ⟨q, rfl | rfl⟩
      · obtain ⟨j', rfl⟩ := (finRotate n).surjective j
        refine hχ j' (1 - s / 3) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (h.trans ?_)
        rw [Seams.F0_lastseg j' s hs, ← pol_add_four_mul _ 3 s (q - 1)]
        congr 1
        push_cast
        ring
      · refine hχ j (s / 3) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (h.trans ?_)
        rw [Seams.F0_firstseg j s hs.2, ← pol_add_four_mul _ 1 s q]
        congr 1
        push_cast
        ring

end ComplementaryLemmas
