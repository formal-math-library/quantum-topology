import Canon.Lemmas.Diagram.StraightenCrossing

/-!
# Isotopies of the plane which commute with the integer lattice

A smooth map `H` of the plane `ℝ × ℝ` which fixes a point `a` and has the identity as derivative
there is inverted near `a` by the end of a smooth family of diffeomorphisms of the plane,
starting at the identity.  This file builds such a family which commutes with the translations
by the vectors with integer coordinates and is the identity away from the translates of a small
ball about `a`.  It is applied to straighten the two branches of a transversal double point of
curves on a torus, in the coordinates of the universal cover.

## Main definitions and results

* `SmoothPerturbation.exists_lipschitzWith_eq_near_of_le`: cutting off a map with vanishing first
  jet, with control of the support.
* `SmoothPerturbation.periodize a g`: the map `g`, supported in a ball of radius less than `1/2`
  about `a`, repeated on the translates of the ball by the integer lattice.
* `SmoothPerturbation.exists_equivariant_family_eq_near`: the family of diffeomorphisms.
* `SmoothPerturbation.exists_equivariant_family_straighten`: straightening two transversal
  branches.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function Metric

noncomputable section

namespace SmoothPerturbation

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Cutting off a map with vanishing first jet, with small support.** A smooth map `h` of a
finite-dimensional normed space that vanishes at `a` together with its derivative agrees on a
closed ball about `a` with a smooth map of Lipschitz constant `1 / 2` which vanishes outside the
ball of a given radius `ρ` about `a`. -/
theorem exists_lipschitzWith_eq_near_of_le {h : E → E} (hh : ContDiff ℝ ∞ h) {a : E}
    (ha : h a = 0) (hd : fderiv ℝ h a = 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ, 0 < δ ∧ δ ≤ ρ ∧ ∃ g : E → E, ContDiff ℝ ∞ g ∧ LipschitzWith (1 / 2) g ∧
      (∀ z, dist z a ≤ δ → g z = h z) ∧ ∀ z, ρ ≤ dist z a → g z = 0 := by
  obtain ⟨χ, K, hχ, hK, h1, h0, hb⟩ :=
    PlaneDiffeo.exists_lipschitz_cutoff (E := E) one_pos one_lt_two
  have hcpos : 0 < (2 + 4 * K)⁻¹ := by positivity
  have hcont : ContinuousAt (fderiv ℝ h) a := (hh.continuous_fderiv (by simp)).continuousAt
  have hsmall : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ h z‖₊ ≤ (2 + 4 * K)⁻¹ := by
    have h' : ∀ᶠ z in 𝓝 a, ‖fderiv ℝ h z‖₊ < (2 + 4 * K)⁻¹ := by
      refine hcont.nnnorm.eventually_lt continuousAt_const ?_
      rw [hd, nnnorm_zero]
      exact hcpos
    exact h'.mono fun z hz => hz.le
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
  set r := min r₀ ρ with hrdef
  have hr : 0 < r := lt_min hr₀ hρ
  have hball : ∀ z ∈ ball a r, ‖fderiv ℝ h z‖₊ ≤ (2 + 4 * K)⁻¹ := fun z hz =>
    hball₀ z (ball_subset_ball (min_le_left _ _) hz)
  have hδ : 0 < r / 3 := by positivity
  have hsub : closedBall a (2 * (r / 3)) ⊆ ball a r := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hLip : LipschitzOnWith (2 + 4 * K)⁻¹ h (closedBall a (2 * (r / 3))) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => hh.differentiable (by simp) z)
      (fun z hz => hball z (hsub hz)) (convex_closedBall a _)
  have hL := PlaneDiffeo.lipschitzWith_cutoff_smul_of_lipschitzOnWith (D := h) hδ hK h0 hb ha hLip
  have hc1 : (2 + 4 * K)⁻¹ * (1 + 2 * K) = 1 / 2 := by
    rw [show (2 + 4 * K : ℝ≥0) = 2 * (1 + 2 * K) by ring, mul_inv, mul_assoc,
      inv_mul_cancel₀ (by positivity), mul_one, one_div]
  rw [hc1] at hL
  have hrρ : r ≤ ρ := min_le_right _ _
  refine ⟨r / 3, hδ, by linarith, fun z => χ ((r / 3)⁻¹ • (z - a)) • h z, ?_, hL,
    fun z hz => ?_, fun z hz => ?_⟩
  · exact (hχ.comp ((contDiff_id.sub contDiff_const).const_smul _)).smul hh
  · have e : χ ((r / 3)⁻¹ • (z - a)) = 1 := by
      refine h1 _ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, ← dist_eq_norm, inv_mul_le_iff₀ hδ]
      linarith
    simp only [e, one_smul]
  · have e : χ ((r / 3)⁻¹ • (z - a)) = 0 := by
      refine h0 _ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le, ← dist_eq_norm,
        le_inv_mul_iff₀ hδ]
      linarith
    simp only [e, zero_smul]

end Cutoff

/-! ### Repeating a map along the integer lattice -/

/-- The vector of the plane with the integer coordinates `m`, `n`. -/
def latticeVec (m n : ℤ) : ℝ × ℝ :=
  ((m : ℝ), (n : ℝ))

/-- The two coordinates of the plane, as continuous linear forms indexed by `Fin 2`. -/
def planeCoord (i : Fin 2) : ℝ × ℝ →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ] i

/-- Two points of the plane with the same coordinates are equal. -/
theorem eq_of_planeCoord_eq {x y : ℝ × ℝ} (h : ∀ i, planeCoord i x = planeCoord i y) : x = y :=
  Prod.ext (h 0) (h 1)

/-- A coordinate of the difference of two points of the plane is at most their distance. -/
theorem abs_planeCoord_sub_le_dist (x y : ℝ × ℝ) (i : Fin 2) :
    |planeCoord i x - planeCoord i y| ≤ dist x y := by
  rw [← map_sub, dist_eq_norm, ← Real.norm_eq_abs]
  fin_cases i
  · exact norm_fst_le (x - y)
  · exact norm_snd_le (x - y)

/-- The vector with integer coordinates nearest to `x - a`, coordinate by coordinate. -/
def nearestLattice (a x : ℝ × ℝ) : ℝ × ℝ :=
  latticeVec (round (x.1 - a.1)) (round (x.2 - a.2))

/-- The coordinates of the nearest lattice vector. -/
theorem planeCoord_nearestLattice (a x : ℝ × ℝ) (i : Fin 2) :
    planeCoord i (nearestLattice a x) = (round (planeCoord i x - planeCoord i a) : ℝ) := by
  fin_cases i <;> rfl

variable {F : Type*}

/-- The map `g`, meant to vanish outside a ball of radius less than `1/2` about `a`, repeated on
the translates of this ball by the vectors with integer coordinates. -/
def periodize (a : ℝ × ℝ) (g : ℝ × ℝ → F) (x : ℝ × ℝ) : F :=
  g (x - nearestLattice a x)

variable {a : ℝ × ℝ} {g : ℝ × ℝ → F}

/-- The nearest lattice vector of a translate by a lattice vector. -/
theorem nearestLattice_add (a x : ℝ × ℝ) (m n : ℤ) :
    nearestLattice a (x + latticeVec m n) = nearestLattice a x + latticeVec m n := by
  have e0 : (x + latticeVec m n).1 - a.1 = x.1 - a.1 + (m : ℝ) := by
    simp only [latticeVec, Prod.fst_add]
    ring
  have e1 : (x + latticeVec m n).2 - a.2 = x.2 - a.2 + (n : ℝ) := by
    simp only [latticeVec, Prod.snd_add]
    ring
  unfold nearestLattice
  rw [e0, e1, round_add_intCast, round_add_intCast]
  simp [latticeVec]

/-- The repeated map is invariant under the translations by lattice vectors. -/
theorem periodize_add (a : ℝ × ℝ) (g : ℝ × ℝ → F) (x : ℝ × ℝ) (m n : ℤ) :
    periodize a g (x + latticeVec m n) = periodize a g x := by
  unfold periodize
  rw [nearestLattice_add, add_sub_add_right_eq_sub]

/-- The difference between a real number and the nearest integer lies in `[-1/2, 1/2)`. -/
theorem sub_round_mem_Ico (t : ℝ) : t - round t ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
  have h : t ∈ Ico ((round t : ℝ) - 1 / 2) (round t + 1 / 2) := round_eq_iff.1 rfl
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

section Zero

variable [Zero F]

/-- Near a point with nearest lattice vector `k`, the repeated map is the translate of the map by
`k`: away from the walls where the nearest lattice vector jumps both are the same map, and near
these walls both vanish. -/
theorem eventually_periodize_eq {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hg : ∀ z, r ≤ dist z a → g z = 0) (x : ℝ × ℝ) :
    periodize a g =ᶠ[𝓝 x] fun y => g (y - nearestLattice a x) := by
  have hpc : ∀ i : Fin 2, Continuous fun y : ℝ × ℝ => planeCoord i y := fun i =>
    (planeCoord i).continuous
  -- a point whose `i`-th coordinate is far from the lattice is sent to zero
  have hzero : ∀ (z : ℝ × ℝ) (i : Fin 2), r < |planeCoord i z - planeCoord i a| → g z = 0 :=
    fun z i hz => hg z (hz.le.trans (abs_planeCoord_sub_le_dist z a i))
  by_cases hwall : ∀ i : Fin 2,
      -(1 / 2) < planeCoord i x - planeCoord i a - round (planeCoord i x - planeCoord i a)
  · -- away from the walls the nearest lattice vector is locally constant
    have hopen : IsOpen {y : ℝ × ℝ | ∀ i : Fin 2,
        |planeCoord i y - planeCoord i a - round (planeCoord i x - planeCoord i a)| < 1 / 2} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (((hpc i).sub continuous_const).sub continuous_const).abs continuous_const
    have hmem : x ∈ {y : ℝ × ℝ | ∀ i : Fin 2,
        |planeCoord i y - planeCoord i a - round (planeCoord i x - planeCoord i a)| < 1 / 2} := by
      intro i
      have := sub_round_mem_Ico (planeCoord i x - planeCoord i a)
      rw [abs_lt]
      exact ⟨hwall i, this.2⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    have e : nearestLattice a y = nearestLattice a x := by
      refine eq_of_planeCoord_eq fun i => ?_
      rw [planeCoord_nearestLattice, planeCoord_nearestLattice]
      have h' := abs_lt.1 (hy i)
      have : round (planeCoord i y - planeCoord i a) = round (planeCoord i x - planeCoord i a) :=
        round_eq_iff.2 ⟨by linarith [h'.1], by linarith [h'.2]⟩
      rw [this]
    show g (y - nearestLattice a y) = _
    rw [e]
  · -- near a wall both maps vanish
    push Not at hwall
    obtain ⟨i, hi⟩ := hwall
    have hxi : planeCoord i x - planeCoord i a - round (planeCoord i x - planeCoord i a) =
        -(1 / 2) :=
      le_antisymm hi (sub_round_mem_Ico (planeCoord i x - planeCoord i a)).1
    have hopen : IsOpen {y : ℝ × ℝ | |planeCoord i y - planeCoord i a -
        round (planeCoord i x - planeCoord i a) + 1 / 2| < 1 / 2 - r} :=
      isOpen_lt ((((hpc i).sub continuous_const).sub continuous_const).add
        continuous_const).abs continuous_const
    have hmem : x ∈ {y : ℝ × ℝ | |planeCoord i y - planeCoord i a -
        round (planeCoord i x - planeCoord i a) + 1 / 2| < 1 / 2 - r} := by
      show |planeCoord i x - planeCoord i a - round (planeCoord i x - planeCoord i a) + 1 / 2| <
        1 / 2 - r
      rw [hxi]
      simp only [neg_add_cancel, abs_zero]
      linarith
    filter_upwards [hopen.mem_nhds hmem] with y hy
    have hy' := abs_lt.1 hy
    have h1 : g (y - nearestLattice a x) = 0 := by
      refine hzero _ i ?_
      rw [map_sub, planeCoord_nearestLattice, lt_abs]
      right
      linarith [hy'.2]
    have h2 : g (y - nearestLattice a y) = 0 := by
      refine hzero _ i ?_
      rw [map_sub, planeCoord_nearestLattice]
      have hry := sub_round_mem_Ico (planeCoord i y - planeCoord i a)
      -- the two nearest integers differ by `0` or `1`
      have hd : |((round (planeCoord i y - planeCoord i a) : ℤ) : ℝ) -
          round (planeCoord i x - planeCoord i a) + 1 / 2| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hry.1, hry.2, hy'.1, hy'.2]
      have hd1 : ((round (planeCoord i y - planeCoord i a) -
          round (planeCoord i x - planeCoord i a) : ℤ) : ℝ) < 1 / 2 := by
        push_cast
        linarith [(abs_lt.1 hd).2]
      have hd2 : (-(3 / 2) : ℝ) < ((round (planeCoord i y - planeCoord i a) -
          round (planeCoord i x - planeCoord i a) : ℤ) : ℝ) := by
        push_cast
        linarith [(abs_lt.1 hd).1]
      have hd1' : round (planeCoord i y - planeCoord i a) -
          round (planeCoord i x - planeCoord i a) < 1 := by
        by_contra hcon
        rw [not_lt] at hcon
        have : (1 : ℝ) ≤ ((round (planeCoord i y - planeCoord i a) -
            round (planeCoord i x - planeCoord i a) : ℤ) : ℝ) := by
          exact_mod_cast hcon
        linarith
      have hd2' : -2 < round (planeCoord i y - planeCoord i a) -
          round (planeCoord i x - planeCoord i a) := by
        by_contra hcon
        rw [not_lt] at hcon
        have : ((round (planeCoord i y - planeCoord i a) -
            round (planeCoord i x - planeCoord i a) : ℤ) : ℝ) ≤ -2 := by
          exact_mod_cast hcon
        linarith
      have hcases : round (planeCoord i y - planeCoord i a) =
            round (planeCoord i x - planeCoord i a) ∨
          round (planeCoord i y - planeCoord i a) =
            round (planeCoord i x - planeCoord i a) - 1 := by omega
      rcases hcases with e | e
      · rw [e, lt_abs]
        right
        linarith [hy'.2]
      · rw [e, lt_abs]
        left
        push_cast
        linarith [hy'.1]
    show g (y - nearestLattice a y) = _
    rw [h1, h2]

/-- The repeated map vanishes away from the translates of the ball. -/
theorem periodize_eq_zero {r : ℝ} (hg : ∀ z, r ≤ dist z a → g z = 0) {x : ℝ × ℝ}
    (hx : ∀ m n : ℤ, r ≤ dist x (a + latticeVec m n)) : periodize a g x = 0 := by
  refine hg _ ?_
  have h := hx (round (x.1 - a.1)) (round (x.2 - a.2))
  rwa [dist_eq_norm, show x - (a + latticeVec (round (x.1 - a.1)) (round (x.2 - a.2))) =
    x - nearestLattice a x - a by unfold nearestLattice; abel, ← dist_eq_norm] at h

end Zero

/-- Within distance `1/2` of `a` the repeated map is the map. -/
theorem periodize_of_dist_lt (g : ℝ × ℝ → F) {x : ℝ × ℝ} (hx : dist x a < 1 / 2) :
    periodize a g x = g x := by
  have h0 : ∀ i : Fin 2, round (planeCoord i x - planeCoord i a) = 0 := by
    intro i
    have h := abs_lt.1 ((abs_planeCoord_sub_le_dist x a i).trans_lt hx)
    exact round_eq_iff.2 ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩
  have e : nearestLattice a x = 0 := by
    refine eq_of_planeCoord_eq fun i => ?_
    rw [planeCoord_nearestLattice, h0, map_zero, Int.cast_zero]
  unfold periodize
  rw [e, sub_zero]

section Normed

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The repeated map is smooth. -/
theorem contDiff_periodize {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hg : ∀ z, r ≤ dist z a → g z = 0) (hgs : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (periodize a g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 : ContDiffAt ℝ ∞ (fun y => g (y - nearestLattice a x)) x :=
    (hgs.comp (contDiff_id.sub contDiff_const)).contDiffAt
  exact h1.congr_of_eventuallyEq (eventually_periodize_eq hr0 hr hg x)

/-- The repeated map has the Lipschitz constant of the map. -/
theorem lipschitzWith_periodize {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2)
    (hg : ∀ z, r ≤ dist z a → g z = 0) (hgs : ContDiff ℝ ∞ g) {c : ℝ≥0}
    (hL : LipschitzWith c g) : LipschitzWith c (periodize a g) := by
  refine lipschitzWith_of_nnnorm_fderiv_le
    ((contDiff_periodize hr0 hr hg hgs).differentiable (by simp)) fun x => ?_
  rw [(eventually_periodize_eq hr0 hr hg x).fderiv_eq]
  have hL' : LipschitzWith c fun y => g (y - nearestLattice a x) := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    have := hL.dist_le_mul (y - nearestLattice a x) (z - nearestLattice a x)
    rwa [dist_sub_right] at this
  exact_mod_cast norm_fderiv_le_of_lipschitz ℝ hL'

end Normed

/-! ### The family of diffeomorphisms -/

/-- **Undoing a local diffeomorphism tangent to the identity, compatibly with the lattice.**  Let
`H` be a smooth map of the plane with `H a = a` whose derivative at `a` is the identity, and let
`0 < r < 1/2`.  Then there is a smooth family of diffeomorphisms `ψ u` of the plane, starting at
the identity, such that every `ψ u` commutes with the translations by the vectors with integer
coordinates and is the identity away from the translates of the ball of radius `r` about `a`,
and such that `ψ 1` inverts `H` on a closed ball about `a`. -/
theorem exists_equivariant_family_eq_near {a : ℝ × ℝ} {H : ℝ × ℝ → ℝ × ℝ}
    (hH : ContDiff ℝ ∞ H) (ha : H a = a) (hd : fderiv ℝ H a = ContinuousLinearMap.id ℝ (ℝ × ℝ))
    {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    ∃ δ, 0 < δ ∧ δ ≤ r ∧ ∃ ψ : ℝ → (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞ ∧
      (∀ u x m n, ψ u (x + latticeVec m n) = ψ u x + latticeVec m n) ∧
      (∀ u x, (∀ m n : ℤ, r ≤ dist x (a + latticeVec m n)) → ψ u x = x) ∧
      ∀ z, dist z a ≤ δ → ψ 1 (H z) = z := by
  have hh : ContDiff ℝ ∞ fun z => H z - z := hH.sub contDiff_id
  have hha : (fun z => H z - z) a = 0 := by
    simp only [ha, sub_self]
  have hhd : fderiv ℝ (fun z => H z - z) a = 0 := by
    have h : HasFDerivAt (fun z => H z - z)
        (fderiv ℝ H a - ContinuousLinearMap.id ℝ (ℝ × ℝ)) a :=
      (hH.differentiable (by simp) a).hasFDerivAt.sub (hasFDerivAt_id a)
    rw [h.fderiv, hd, sub_self]
  obtain ⟨δ, hδ, hδr, g, hg, hL, hnear, hsupp⟩ :=
    exists_lipschitzWith_eq_near_of_le hh hha hhd hr0
  have hGs : ContDiff ℝ ∞ (periodize a g) := contDiff_periodize hr0.le hr hsupp hg
  have hGL : LipschitzWith (1 / 2) (periodize a g) :=
    lipschitzWith_periodize hr0.le hr hsupp hg hL
  have hτL : ∀ s : ℝ, LipschitzWith (1 / 2) fun x => Real.smoothTransition s • periodize a g x := by
    intro s
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_smul₀, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
    calc Real.smoothTransition s * dist (periodize a g x) (periodize a g y)
        ≤ 1 * dist (periodize a g x) (periodize a g y) :=
          mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one s) dist_nonneg
      _ = dist (periodize a g x) (periodize a g y) := one_mul _
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x y := hGL.dist_le_mul x y
  have hhalf : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
  have hsm : ∀ s : ℝ, ContDiff ℝ ∞ fun x => Real.smoothTransition s • periodize a g x :=
    fun s => (contDiff_const (c := Real.smoothTransition s)).smul hGs
  let P : ℝ → (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) := fun s =>
    diffeomorph (fun x => Real.smoothTransition s • periodize a g x) (hτL s) hhalf (hsm s)
  have hP : ∀ s x, P s x = x + Real.smoothTransition s • periodize a g x := fun s x => rfl
  have hPadd : ∀ s x m n, P s (x + latticeVec m n) = P s x + latticeVec m n := by
    intro s x m n
    rw [hP, hP, periodize_add]
    abel
  have hPsymm : ∀ s y m n, (P s).symm (y + latticeVec m n) = (P s).symm y + latticeVec m n := by
    intro s y m n
    have h1 : P s ((P s).symm (y + latticeVec m n)) = P s ((P s).symm y + latticeVec m n) := by
      rw [(P s).apply_symm_apply, hPadd, (P s).apply_symm_apply]
    exact (P s).injective h1
  have hPfix : ∀ s x, (∀ m n : ℤ, r ≤ dist x (a + latticeVec m n)) → P s x = x := by
    intro s x hx
    rw [hP, periodize_eq_zero hsupp hx, smul_zero, add_zero]
  refine ⟨δ, hδ, hδr, fun u => (P 1).symm.trans (P (1 - u)), ?_, ?_, fun u x m n => ?_,
    fun u x hx => ?_, fun z hz => ?_⟩
  · have h1 : ContDiff ℝ ∞ (P 1).symm := (P 1).symm.contDiff
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (P 1).symm p.2 +
        Real.smoothTransition (1 - p.1) • periodize a g ((P 1).symm p.2) :=
      (h1.comp contDiff_snd).add
        ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)).smul
          (hGs.comp (h1.comp contDiff_snd)))
    exact h2
  · refine Diffeomorph.ext fun x => ?_
    show P (1 - 0) ((P 1).symm x) = x
    rw [sub_zero]
    exact (P 1).apply_symm_apply x
  · show P (1 - u) ((P 1).symm (x + latticeVec m n)) = P (1 - u) ((P 1).symm x) + latticeVec m n
    rw [hPsymm, hPadd]
  · show P (1 - u) ((P 1).symm x) = x
    have e : (P 1).symm x = x := by
      have h1 : P 1 ((P 1).symm x) = P 1 x := by
        rw [(P 1).apply_symm_apply, hPfix 1 x hx]
      exact (P 1).injective h1
    rw [e, hPfix _ x hx]
  · show P (1 - 1) ((P 1).symm (H z)) = z
    have h1 : H z = P 1 z := by
      rw [hP, Real.smoothTransition.one, one_smul,
        periodize_of_dist_lt g (lt_of_le_of_lt hz (by linarith)), hnear z hz]
      abel
    rw [h1, (P 1).symm_apply_apply, sub_self, hP, Real.smoothTransition.zero, zero_smul, add_zero]

/-! ### Straightening two transversal branches -/

/-- **Straightening two transversal branches, compatibly with the lattice.**  Let `γ₁`, `γ₂` be
smooth curves of the plane such that `γ₁ s₁` and `γ₂ s₂` differ by a vector with integer
coordinates and the velocities there are linearly independent, and let `0 < r < 1/2`.  Then
there is a smooth family of diffeomorphisms `ψ u` of the plane, starting at the identity, each
commuting with the translations by the vectors with integer coordinates and equal to the
identity away from the translates of the ball of radius `r` about `γ₁ s₁`, such that `ψ 1`
carries the two curves near the parameters `s₁` and `s₂` to the straight lines through
`γ₁ s₁` and `γ₂ s₂` run with the constant velocities `deriv γ₁ s₁` and `deriv γ₂ s₂`. -/
theorem exists_equivariant_family_straighten {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (h₁ : ContDiff ℝ ∞ γ₁) (h₂ : ContDiff ℝ ∞ γ₂) {s₁ s₂ : ℝ} {m n : ℤ}
    (h0 : γ₁ s₁ = γ₂ s₂ + latticeVec m n)
    (hdet : (deriv γ₁ s₁).1 * (deriv γ₂ s₂).2 - (deriv γ₁ s₁).2 * (deriv γ₂ s₂).1 ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) :
    ∃ (ρ : ℝ) (ψ : ℝ → (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)), 0 < ρ ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞ ∧
      (∀ u x k l, ψ u (x + latticeVec k l) = ψ u x + latticeVec k l) ∧
      (∀ u x, (∀ k l : ℤ, r ≤ dist x (γ₁ s₁ + latticeVec k l)) → ψ u x = x) ∧
      (∀ τ, |τ| ≤ ρ → ψ 1 (γ₁ (s₁ + τ)) = γ₁ s₁ + τ • deriv γ₁ s₁) ∧
      ∀ τ, |τ| ≤ ρ → ψ 1 (γ₂ (s₂ + τ)) = γ₂ s₂ + τ • deriv γ₂ s₂ := by
  set u := deriv γ₁ s₁ with hu
  set v := deriv γ₂ s₂ with hv
  set d := u.1 * v.2 - u.2 * v.1 with hd
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = γ₁ s₁ := ⟨_, rfl⟩
  have h0' : x₀ = γ₂ s₂ + latticeVec m n := hx₀.trans h0
  rw [← hx₀]
  -- the coordinates of a vector in the basis `u`, `v`
  let ℓ₁ : ℝ × ℝ →L[ℝ] ℝ :=
    (v.2 / d) • ContinuousLinearMap.fst ℝ ℝ ℝ - (v.1 / d) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let ℓ₂ : ℝ × ℝ →L[ℝ] ℝ :=
    (u.1 / d) • ContinuousLinearMap.snd ℝ ℝ ℝ - (u.2 / d) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hℓ₁ : ∀ w, ℓ₁ w = (w.1 * v.2 - w.2 * v.1) / d := by
    intro w
    show v.2 / d * w.1 - v.1 / d * w.2 = _
    ring
  have hℓ₂ : ∀ w, ℓ₂ w = (u.1 * w.2 - u.2 * w.1) / d := by
    intro w
    show u.1 / d * w.2 - u.2 / d * w.1 = _
    ring
  have hℓ₁u : ℓ₁ u = 1 := by
    rw [hℓ₁, ← hd]
    exact div_self hdet
  have hℓ₁v : ℓ₁ v = 0 := by
    rw [hℓ₁, mul_comm, sub_self, zero_div]
  have hℓ₂u : ℓ₂ u = 0 := by
    rw [hℓ₂, mul_comm, sub_self, zero_div]
  have hℓ₂v : ℓ₂ v = 1 := by
    rw [hℓ₂, ← hd]
    exact div_self hdet
  let H : ℝ × ℝ → ℝ × ℝ := fun x =>
    γ₁ (s₁ + ℓ₁ (x - x₀)) + γ₂ (s₂ + ℓ₂ (x - x₀)) + (latticeVec m n - x₀)
  have hH : ContDiff ℝ ∞ H :=
    ((h₁.comp (contDiff_const.add (ℓ₁.contDiff.comp (contDiff_id.sub contDiff_const)))).add
      (h₂.comp (contDiff_const.add (ℓ₂.contDiff.comp (contDiff_id.sub contDiff_const))))).add
      contDiff_const
  have hHx₀ : H x₀ = x₀ := by
    show γ₁ (s₁ + ℓ₁ (x₀ - x₀)) + γ₂ (s₂ + ℓ₂ (x₀ - x₀)) + (latticeVec m n - x₀) = x₀
    rw [sub_self, map_zero, map_zero, add_zero, add_zero, ← hx₀, h0']
    abel
  have hHd : fderiv ℝ H x₀ = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have hin : ∀ ℓ : ℝ × ℝ →L[ℝ] ℝ, ∀ s : ℝ,
        HasFDerivAt (fun x : ℝ × ℝ => s + ℓ (x - x₀)) ℓ x₀ := by
      intro ℓ s
      have h := (ℓ.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)).const_add s
      exact h
    have e₁ : HasFDerivAt (fun x : ℝ × ℝ => γ₁ (s₁ + ℓ₁ (x - x₀)))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u).comp ℓ₁) x₀ := by
      have hγ : HasDerivAt γ₁ u (s₁ + ℓ₁ (x₀ - x₀)) := by
        rw [sub_self, map_zero, add_zero]
        exact (h₁.differentiable (by simp) s₁).hasDerivAt
      exact HasFDerivAt.comp x₀ (g := γ₁) hγ.hasFDerivAt (hin ℓ₁ s₁)
    have e₂ : HasFDerivAt (fun x : ℝ × ℝ => γ₂ (s₂ + ℓ₂ (x - x₀)))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp ℓ₂) x₀ := by
      have hγ : HasDerivAt γ₂ v (s₂ + ℓ₂ (x₀ - x₀)) := by
        rw [sub_self, map_zero, add_zero]
        exact (h₂.differentiable (by simp) s₂).hasDerivAt
      exact HasFDerivAt.comp x₀ (g := γ₂) hγ.hasFDerivAt (hin ℓ₂ s₂)
    have e : HasFDerivAt H ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u).comp ℓ₁ +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).comp ℓ₂) x₀ :=
      (e₁.add e₂).add_const _
    rw [e.fderiv]
    refine ContinuousLinearMap.ext fun w => ?_
    have hd0 : d ≠ 0 := hdet
    show ℓ₁ w • u + ℓ₂ w • v = w
    rw [hℓ₁, hℓ₂]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      rw [hd]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      rw [hd]
      ring
  obtain ⟨δ, hδ, -, ψ, hψ, hψ0, hψe, hψs, hψ1⟩ :=
    exists_equivariant_family_eq_near hH hHx₀ hHd hr0 hr
  have hu0 : u ≠ 0 := by
    rintro h
    apply hdet
    rw [hd, h]
    simp
  have hN : 0 < ‖u‖ + ‖v‖ := add_pos_of_pos_of_nonneg (norm_pos_iff.2 hu0) (norm_nonneg v)
  have hsmall : ∀ (w : ℝ × ℝ) (τ : ℝ), ‖w‖ ≤ ‖u‖ + ‖v‖ →
      |τ| ≤ δ / (‖u‖ + ‖v‖) → dist (x₀ + τ • w) x₀ ≤ δ := by
    intro w τ hw hτ
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc |τ| * ‖w‖ ≤ δ / (‖u‖ + ‖v‖) * (‖u‖ + ‖v‖) :=
          mul_le_mul hτ hw (norm_nonneg w) (div_pos hδ hN).le
      _ = δ := div_mul_cancel₀ δ hN.ne'
  refine ⟨δ / (‖u‖ + ‖v‖), ψ, div_pos hδ hN, hψ, hψ0, hψe, hψs, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · have hz := hψ1 (x₀ + τ • u) (hsmall u τ (le_add_of_nonneg_right (norm_nonneg v)) hτ)
    have e : H (x₀ + τ • u) = γ₁ (s₁ + τ) := by
      show γ₁ (s₁ + ℓ₁ (x₀ + τ • u - x₀)) + γ₂ (s₂ + ℓ₂ (x₀ + τ • u - x₀)) +
        (latticeVec m n - x₀) = γ₁ (s₁ + τ)
      rw [add_sub_cancel_left, map_smul, map_smul, hℓ₁u, hℓ₂u, smul_eq_mul, mul_one, smul_zero,
        add_zero, h0']
      abel
    rw [e] at hz
    exact hz
  · have hz := hψ1 (x₀ + τ • v) (hsmall v τ (le_add_of_nonneg_left (norm_nonneg u)) hτ)
    have e : H (x₀ + τ • v) = γ₂ (s₂ + τ) + latticeVec m n := by
      show γ₁ (s₁ + ℓ₁ (x₀ + τ • v - x₀)) + γ₂ (s₂ + ℓ₂ (x₀ + τ • v - x₀)) +
        (latticeVec m n - x₀) = γ₂ (s₂ + τ) + latticeVec m n
      rw [add_sub_cancel_left, map_smul, map_smul, hℓ₁v, hℓ₂v, smul_zero, add_zero, smul_eq_mul,
        mul_one, ← hx₀]
      abel
    rw [e, hψe, h0'] at hz
    rw [eq_sub_of_add_eq hz]
    abel

end SmoothPerturbation
