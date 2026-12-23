/-
The disc with two boundary points identified.
-/
import Canon.Geometry.SkeinCount.Witnesses.DiscTypes

/-!
# A boundary node on one circle

A node between two points of one boundary circle divides it: the smoothed domain of a disc with two
boundary points identified has two boundary circles.

## Main definition

* `SkeinsOnBranes.Cylinder.bent`: the disc with the boundary points `1` and `-1` identified.

## Main result

* `SkeinsOnBranes.Cylinder.card_quot_bent`: its smoothed domain has two boundary circles.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open EuclideanHalfSpace Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Cylinder

/-- A curve along the boundary of the disc, with the disc on its left, runs anticlockwise. -/
theorem exists_hasDerivAt_val {c : ℝ → Surface} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c)
    (hb : ∀ θ, c θ ∈ (𝓡∂ 2).boundary Surface) {t : ℝ}
    (ht : 0 < BorderedRiemannSurface.boundarySpeed c univ t) :
    ∃ r : ℝ, 0 < r ∧ HasDerivAt (fun θ => val (c θ)) (r * (Complex.I * val (c t))) t := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => val (c θ)) t
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val (c t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c t)) :=
    ((Disc.contMDiff_val.mdifferentiable (by norm_num)) (c t)).hasMFDerivAt.comp t
      (hc.mdifferentiableAt (by simp)).hasMFDerivAt
  let D : ℝ →L[ℝ] ℂ := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val (c t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c t)
  have h2 : HasFDerivAt (fun θ => val (c θ)) D t := hasMFDerivAt_iff_hasFDerivAt.1 h1
  have hpos : 0 < ‖centre (Disc.index (c t)) - val (c t)‖ ^ 2 / 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 (Disc.val_ne_centre (c t)).symm)
    positivity
  refine ⟨BorderedRiemannSurface.boundarySpeed c univ t *
    (‖centre (Disc.index (c t)) - val (c t)‖ ^ 2 / 2), mul_pos ht hpos, ?_⟩
  refine h2.hasDerivAt.congr_deriv ?_
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val (c t) v)
    (mfderiv_boundary_curve hc hb t)).trans ((Disc.mfderiv_val _ _).trans ?_)
  rw [Disc.scale_boundary _ ((mem_boundary_iff _).1 (hb t)), map_smul, Disc.planeEquiv_apply,
    planeCoord_apply]
  apply Complex.ext <;> simp <;> ring

theorem pole_mem_boundary (b : Bool) : pole b ∈ (𝓡∂ 2).boundary Surface :=
  (mem_boundary_iff _).2 (norm_centre b)

theorem pole_injective : Function.Injective pole := fun a b h => by
  have h1 : centre a = centre b := congrArg val h
  cases a <;> cases b <;> first | rfl | norm_num [centre] at h1

/-- The only pair is that of `1` and `-1`. -/
theorem mk_eq_poles {p q : Surface} (h : s(p, q) = s(pole true, pole false)) :
    ∃ b, p = pole b ∧ q = pole (!b) := by
  rcases Sym2.eq_iff.1 h with h | h
  exacts [⟨true, h⟩, ⟨false, h⟩]

/-- The disc with the boundary points `1` and `-1` identified. -/
def bent : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) :=
  { discCurve with
    toFun := fun _ => 0
    contMDiff_toFun := contMDiff_const
    nodes := {s(pole true, pole false)}
    isNodeSet := fun p q h => by
      have hb (b : Bool) : pole b ∉ (𝓡∂ 2).interior Surface := fun h =>
        disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := Surface)) h (pole_mem_boundary b)
      obtain ⟨b, rfl, rfl⟩ := mk_eq_poles (Finset.mem_singleton.1 h)
      refine ⟨rfl, iff_of_false (hb _) (hb _), fun h => ?_, fun q' h' => ?_⟩
      · exact absurd (pole_injective h) (by cases b <;> decide)
      · obtain ⟨b', h1, rfl⟩ := mk_eq_poles (Finset.mem_singleton.1 h')
        rw [pole_injective h1] }

/-- The arc of the boundary that starts at the point `1` or `-1` and runs anticlockwise to the
other. -/
def arc (b : Bool) : Set ((𝓡∂ 2).boundary Surface) :=
  {p | (p : Surface) = pole b ∨ 0 < (val p * centre b).im}

theorem centre_not (b : Bool) : centre (!b) = -centre b := by cases b <;> simp [centre]

theorem im_pole_mul_centre (a b : Bool) : (val (pole a) * centre b).im = 0 := by
  cases a <;> cases b <;> simp [val_pole, centre]

/-- The points `1` and `-1` are where the boundary meets the real line. -/
theorem eq_pole_of_im_eq_zero {x : Surface} (hx : x ∈ (𝓡∂ 2).boundary Surface) {b : Bool}
    (h : (val x * centre b).im = 0) : ∃ a, x = pole a := by
  have h0 : (val x).im = 0 := by cases b <;> simpa [centre] using h
  have h1 : (val x).re * (val x).re = 1 := by
    have := (Complex.sq_norm _).symm.trans (congrArg (· ^ 2) ((mem_boundary_iff x).1 hx))
    simpa [Complex.normSq_apply, h0] using this
  rcases mul_self_eq_one_iff.1 h1 with h | h
  exacts [⟨true, val_injective (Complex.ext h h0)⟩,
    ⟨false, val_injective (Complex.ext h (h0.trans (by simp [val_pole, centre])))⟩]

/-- On the boundary the two arcs are complementary. -/
theorem mem_arc_not_iff (b : Bool) (p : (𝓡∂ 2).boundary Surface) : p ∈ arc (!b) ↔ p ∉ arc b := by
  have h1 : (val p * centre (!b)).im = -(val p * centre b).im := by
    rw [centre_not, mul_neg, Complex.neg_im]
  show _ ∨ _ ↔ ¬ (_ ∨ _)
  rw [h1, not_or, not_lt, neg_pos]
  by_cases h : (val p * centre b).im = 0
  · obtain ⟨a, ha⟩ := eq_pole_of_im_eq_zero p.2 h
    rw [h, ha]
    simp only [lt_irrefl, or_false, le_refl, and_true, pole_injective.eq_iff]
    cases a <;> cases b <;> decide
  · have h2 (a : Bool) : (p : Surface) ≠ pole a := fun h' => h (by rw [h', im_pole_mul_centre])
    simp only [h2, false_or, not_false_eq_true, true_and]
    exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' h⟩

/-- A step along the smoothed boundary does not leave the arc. -/
theorem mem_arc_of_isBoundaryStep {b : Bool} {p q : (𝓡∂ 2).boundary Surface}
    (h : bent.IsBoundaryStep p q) (hp : p ∈ arc b) : q ∈ arc b := by
  obtain ⟨c, hc, hcb, hc0, hnode, hc1⟩ := h
  replace hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c : ℝ → Surface) := hc
  let g (θ : ℝ) : ℝ := (val (c θ) * centre b).im
  have hder (t : ℝ) : ∃ r : ℝ, 0 < r ∧ HasDerivAt g (r * (val (c t) * centre b).re) t := by
    obtain ⟨r, hr, h⟩ := exists_hasDerivAt_val hc (fun θ => (hcb θ).1) (hcb t).2
    refine ⟨r, hr, (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (h.mul_const (centre b))).congr_deriv ?_⟩
    simp
    ring
  have hg : Continuous g := continuous_iff_continuousAt.2 fun t =>
    let ⟨_, _, h⟩ := hder t
    h.continuousAt
  have hnode' (a : Bool) (r : Surface) (hr : r = pole a) : s(r, pole (!a)) ∈ bent.nodes := by
    subst hr
    refine Finset.mem_singleton.2 ?_
    cases a
    exacts [Sym2.eq_swap, rfl]
  -- within the step the curve does not meet the real line
  have hne : ∀ θ ∈ Ioo (0 : ℝ) 1, g θ ≠ 0 := fun θ hθ h0 => by
    obtain ⟨a, ha⟩ := eq_pole_of_im_eq_zero (hcb θ).1 h0
    exact hnode θ hθ _ (hnode' a _ ha)
  -- where the curve starts at a pole it moves off it upwards, and it comes to a pole from below
  have hpole {t : ℝ} (ht : c t = pole b) : ∀ᶠ θ in 𝓝[≠] t, 0 < (θ - t)⁻¹ * g θ := by
    obtain ⟨r, hr, h⟩ := hder t
    have h1 : (val (c t) * centre b).re = 1 := by
      rw [ht, val_pole]
      cases b <;> simp [centre]
    have h2 : g t = 0 := by
      show (val (c t) * centre b).im = 0
      rw [ht, im_pole_mul_centre]
    rw [h1, mul_one] at h
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hr)] with θ hθ
    rwa [slope_def_field, h2, sub_zero, div_eq_inv_mul] at hθ
  have hpos : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 < g θ := by
    obtain ⟨θ₀, hθ₀, h0⟩ : ∃ θ₀ ∈ Ioo (0 : ℝ) 1, 0 < g θ₀ := by
      have h01 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT one_pos
      have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < g θ := by
        rcases hp with hp | hp
        · filter_upwards [(hpole (hc0.trans hp)).filter_mono
            (nhdsWithin_mono 0 fun θ h => ne_of_gt h), self_mem_nhdsWithin] with θ h1 h2
          exact (pos_iff_pos_of_mul_pos h1).1 (inv_pos.2 ((sub_zero θ).symm ▸ h2))
        · refine (hg.continuousAt.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
          show 0 < (val (c 0) * centre b).im
          rwa [hc0]
      obtain ⟨θ, h1, h2⟩ := (hev.and h01).exists
      exact ⟨θ, h2, h1⟩
    intro θ hθ
    by_contra hneg
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc (a := θ) (b := θ₀) hg.continuousOn
      (Icc_subset_uIcc ⟨not_lt.1 hneg, h0.le⟩)
    exact hne z (ordConnected_Ioo.uIcc_subset hθ hθ₀ hz) hz0
  have h01 : ∀ᶠ θ in 𝓝[<] (1 : ℝ), θ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  rcases hc1 with hc1 | ⟨hc1, hn⟩
  · -- the step ends at a pole, which is the other one
    obtain ⟨a, ha, hq⟩ := mk_eq_poles (Finset.mem_singleton.1 hc1)
    by_cases hab : a = b
    · subst hab
      have h2 : ∀ᶠ θ in 𝓝[<] (1 : ℝ), 0 < (θ - 1)⁻¹ * g θ :=
        (hpole ha).filter_mono (nhdsWithin_mono 1 fun θ h => ne_of_lt h)
      obtain ⟨θ, h1, h2⟩ := (h2.and h01).exists
      exact absurd h1 (mul_neg_of_neg_of_pos (inv_lt_zero.2 (sub_neg.2 h2.2)) (hpos θ h2)).not_gt
    · exact .inl (hq.trans (congrArg pole (Bool.eq_not.2 (Ne.symm hab)).symm))
  · refine .inr (lt_of_le_of_ne ?_ fun h0 => ?_)
    · have h1 : 0 ≤ g 1 := ge_of_tendsto (hg.continuousAt.mono_left nhdsWithin_le_nhds)
        (h01.mono fun θ hθ => (hpos θ hθ).le)
      rwa [← hc1]
    · obtain ⟨a, ha⟩ := eq_pole_of_im_eq_zero q.2 h0.symm
      exact hn _ (hnode' a _ (hc1.trans ha))

/-- **A node between two points of one boundary circle divides it**: the smoothed domain has two
boundary circles. -/
theorem card_quot_bent : Nat.card (Quot bent.IsBoundaryStep) = 2 := by
  obtain ⟨γ, hγ⟩ := exists_boundaryLoops
  have hper : Function.Periodic (γ 0) 1 := fun θ => ((hγ.1 0).2 θ).1
  let P (b : Bool) : (𝓡∂ 2).boundary bent.carrier := ⟨pole b, pole_mem_boundary b⟩
  have hnot (p : (𝓡∂ 2).boundary Surface) : p ∈ arc false ↔ p ∉ arc true := mem_arc_not_iff true p
  have harc (p q : (𝓡∂ 2).boundary bent.carrier) (h : bent.IsBoundaryStep p q) :
      (p ∈ arc true) = (q ∈ arc true) :=
    propext ⟨mem_arc_of_isBoundaryStep h, fun hq => by_contra fun hp =>
      (hnot q).1 (mem_arc_of_isBoundaryStep h ((hnot p).2 hp)) hq⟩
  refine Nat.card_eq_two_iff.2 ⟨Quot.mk _ (P true), Quot.mk _ (P false), fun h => ?_, ?_⟩
  · have h1 : (P true ∈ arc true) = (P false ∈ arc true) := congrArg (Quot.lift _ harc) h
    exact (hnot (P false)).1 (.inl rfl) (h1 ▸ .inl rfl)
  · refine eq_univ_of_forall fun x => ?_
    induction x using Quot.ind with | _ p
    obtain ⟨⟨i, a⟩, ⟨-, ha⟩, -⟩ := hγ.2 p.1 p.2
    obtain rfl := Subsingleton.elim i 0
    have hex (b : Bool) : ∃ t ∈ Ioc a (a + 1), γ 0 t = pole b := by
      obtain ⟨⟨j, t⟩, ⟨-, ht⟩, -⟩ := hγ.2 (pole b) (pole_mem_boundary b)
      obtain rfl := Subsingleton.elim j 0
      obtain ⟨t', ht', h⟩ := hper.exists_mem_Ioc one_pos t a
      exact ⟨t', ht', h.symm.trans ht⟩
    choose t ht htp using hex
    have huniq {θ : ℝ} {b : Bool} (hθ : θ ∈ Ioc a (a + 1)) (h : γ 0 θ = pole b) : θ = t b := by
      obtain ⟨-, m, hm⟩ := hγ.eq_iff (h.trans (htp b).symm)
      have h1 : ((-1 : ℤ) : ℝ) < m := by
        push_cast
        linarith [hθ.1, (ht b).2]
      have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        linarith [hθ.2, (ht b).1]
      have h3 := Int.cast_lt.1 h1
      have h4 := Int.cast_lt.1 h2
      rw [hm, show m = 0 by omega, Int.cast_zero, add_zero]
    have key (b : Bool) (hb : t b ≤ t (!b)) : Quot.mk bent.IsBoundaryStep p = Quot.mk _ (P !b) := by
      refine Quot.sound (NodalMap.isBoundaryStep_of_loops (u := bent) hγ (k := 0) (ht b).1
        (fun θ hθ r hr => ?_) ha (.inl ?_))
      · obtain ⟨a', h1, -⟩ := mk_eq_poles (Finset.mem_singleton.1 hr)
        have h2 := huniq ⟨hθ.1, hθ.2.le.trans (ht b).2⟩ h1
        have h3 : t b ≤ t a' := by
          by_cases h : a' = b
          · rw [h]
          · rwa [Bool.eq_not.2 h]
        exact absurd hθ.2 (h2 ▸ h3).not_gt
      · rw [htp b]
        refine Finset.mem_singleton.2 ?_
        cases b
        exacts [Sym2.eq_swap, rfl]
    rcases le_total (t true) (t false) with h | h
    exacts [.inr (key true h), .inl (key false h)]

end SkeinsOnBranes.Cylinder
