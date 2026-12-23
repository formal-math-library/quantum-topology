import Canon.Braid.Homological.Representation

/-!
# The base point of the space of pairs of points in a punctured disc

The Lawrence–Krammer representation is built from a base point `{d₁, d₂}` of the space `C` of
unordered pairs of points in a punctured disc, where `d₁` and `d₂` may be any two distinct points
of the boundary circle, and from any point of the covering space above `{d₁, d₂}`: a
homeomorphism of the disc acts on the covering space through its lift that fixes this point.
`Braid.PairConfig.base` is one such pair. This file proves that every other choice gives the same
lifts, and so the same representation.

The reason is that any two pairs of boundary points are joined by a path of such pairs, which
every homeomorphism of the disc fixes, together with the lifts of the path.

## Main results

* `Checks.BoundaryBasePairs.exists_path`: the base point can be moved to any pair of distinct
  boundary points through such pairs.
* `Checks.BoundaryBasePairs.lift_eq_self`: the lift of a homeomorphism fixes every point of the
  covering space above a pair of boundary points.
* `Checks.BoundaryBasePairs.eq_lift`: the lift that fixes a chosen point above a chosen pair of
  boundary points does not depend on these choices.
-/

namespace Checks.BoundaryBasePairs

open Braid Metric

variable (P : Finset (ball (0 : ℂ) 1))

/-- The point of the boundary circle at an angle. -/
noncomputable def circlePoint (θ : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Complex.exp (θ * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I]⟩

/-- The point of the boundary circle at an angle has norm one. -/
theorem norm_circlePoint (θ : ℝ) : ‖(circlePoint θ : ℂ)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- The point of the boundary circle depends continuously on the angle. -/
theorem continuous_circlePoint : Continuous circlePoint := by
  unfold circlePoint
  fun_prop

/-- Two angles that differ by less than a full turn give different points. -/
theorem circlePoint_ne (θ β : ℝ) (h0 : 0 < β) (h1 : β < 2 * Real.pi) :
    circlePoint θ ≠ circlePoint (θ + β) := by
  intro h
  have h' := congrArg Subtype.val h
  simp only [circlePoint] at h'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
  have h2 : θ = θ + β + n * (2 * Real.pi) := by simpa using congrArg Complex.im hn
  have h3 : (0 : ℝ) < -n := by
    by_contra hcon
    nlinarith [Real.pi_pos]
  have h4 : (-n : ℝ) < 1 := by
    by_contra hcon
    nlinarith [Real.pi_pos]
  have h5 : 0 < -n := by exact_mod_cast h3
  have h6 : -n < 1 := by exact_mod_cast h4
  omega

/-- Two distinct points of the boundary circle are given by an angle and a difference of angles
between zero and a full turn. -/
theorem exists_angles {a b : closedBall (0 : ℂ) 1} (ha : ‖(a : ℂ)‖ = 1) (hb : ‖(b : ℂ)‖ = 1)
    (hab : a ≠ b) :
    ∃ θ β : ℝ, 0 < β ∧ β < 2 * Real.pi ∧ circlePoint θ = a ∧ circlePoint (θ + β) = b := by
  have ha0 : (a : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by simp [ha])
  have hexp : ∀ {w : ℂ}, ‖w‖ = 1 → Complex.exp (w.arg * Complex.I) = w := fun {w} hw => by
    simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
  set w : ℂ := b / a with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_div, ha, hb, div_one]
  have hba : (b : ℂ) = a * w := by rw [hw, mul_div_cancel₀ _ ha0]
  have harg : w.arg ≠ 0 := fun h => hab (Subtype.ext (by
    have h1 := hexp hw1
    rw [h, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
    rw [hba, ← h1, mul_one]))
  have hfst : circlePoint (a : ℂ).arg = a := Subtype.ext (hexp ha)
  have hsnd : ∀ β : ℝ, Complex.exp (β * Complex.I) = w →
      circlePoint ((a : ℂ).arg + β) = b := fun β hβ => Subtype.ext (by
    show Complex.exp (((a : ℂ).arg + β : ℝ) * Complex.I) = b
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp ha, hβ, hba])
  rcases lt_or_gt_of_ne harg with h | h
  · refine ⟨(a : ℂ).arg, w.arg + 2 * Real.pi, ?_, by linarith, hfst, hsnd _ ?_⟩
    · linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp hw1]
      simp
  · exact ⟨(a : ℂ).arg, w.arg, h, by linarith [Complex.arg_le_pi w, Real.pi_pos], hfst,
      hsnd _ (hexp hw1)⟩

/-- The base point of the configuration space is joined to the pair of any two distinct points of
the boundary circle by a path of such pairs; every homeomorphism of the group fixes each of
them. -/
theorem exists_path {a b : closedBall (0 : ℂ) 1} (ha : ‖(a : ℂ)‖ = 1) (hb : ‖(b : ℂ)‖ = 1)
    (hab : a ≠ b) :
    ∃ γ : C(unitInterval, PairConfig P), γ 0 = PairConfig.base P ∧
      γ 1 = PairConfig.mk P a b (not_mem_punctures_of_norm_eq_one P ha)
        (not_mem_punctures_of_norm_eq_one P hb) hab ∧
      ∀ (h : discHomeoGroup P) (s : unitInterval), PairConfig.map P h (γ s) = γ s := by
  obtain ⟨θ, β, hβ, hβ', hθ, hθβ⟩ := exists_angles ha hb hab
  obtain ⟨θ₀, β₀, hβ₀, hβ₀', hθ₀, hθβ₀⟩ := exists_angles
    (a := ⟨baseWest, by simp [norm_baseWest]⟩) (b := ⟨baseEast, by simp [norm_baseEast]⟩)
    norm_baseWest norm_baseEast fun h => baseWest_ne_baseEast (congrArg Subtype.val h)
  let t : unitInterval → ℝ := fun s => (1 - s) * θ₀ + s * θ
  let u : unitInterval → ℝ := fun s => (1 - s) * β₀ + s * β
  have hu : ∀ s, u s ∈ Set.Ioo 0 (2 * Real.pi) := fun s =>
    (convex_Ioo 0 (2 * Real.pi)) ⟨hβ₀, hβ₀'⟩ ⟨hβ, hβ'⟩ (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  have hmem : ∀ s, (circlePoint (t s), circlePoint (t s + u s)) ∈ orderedConfig P := fun s =>
    ⟨not_mem_punctures_of_norm_eq_one P (norm_circlePoint _),
      not_mem_punctures_of_norm_eq_one P (norm_circlePoint _),
      circlePoint_ne _ _ (hu s).1 (hu s).2⟩
  have hcont : Continuous fun s => (⟨_, hmem s⟩ : orderedConfig P) := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_circlePoint.comp (by fun_prop)
    · exact continuous_circlePoint.comp (by fun_prop)
  refine ⟨⟨fun s => Quotient.mk (swapSetoid P) ⟨_, hmem s⟩, continuous_quotient_mk'.comp hcont⟩,
    congrArg (Quotient.mk (swapSetoid P)) (Subtype.ext (Prod.ext ?_ ?_)),
    congrArg (Quotient.mk (swapSetoid P)) (Subtype.ext (Prod.ext ?_ ?_)), fun h s =>
    congrArg (Quotient.mk (swapSetoid P)) (Subtype.ext (Prod.ext ?_ ?_))⟩
  · simpa [t] using hθ₀
  · simpa [t, u] using hθβ₀
  · simpa [t] using hθ
  · simpa [t, u] using hθβ
  · exact h.2.1 _ (norm_circlePoint _)
  · exact h.2.1 _ (norm_circlePoint _)

/-- The lift to the covering space of a homeomorphism of the disc fixes every point above a pair
of distinct points of the boundary circle. -/
theorem lift_eq_self (h : discHomeoGroup P) {a b : closedBall (0 : ℂ) 1} (ha : ‖(a : ℂ)‖ = 1)
    (hb : ‖(b : ℂ)‖ = 1) (hab : a ≠ b) (x : LKCover P)
    (hx : LKCover.proj P x = PairConfig.mk P a b (not_mem_punctures_of_norm_eq_one P ha)
      (not_mem_punctures_of_norm_eq_one P hb) hab) :
    LKCover.lift P h x = x := by
  obtain ⟨γ, h0, h1, hγ⟩ := exists_path P ha hb hab
  obtain ⟨Γ, hΓ0, hΓ⟩ := LKCover.exists_path_lift P γ (LKCover.base P) h0.symm
  have hlift := LKCover.isLift_liftFun P h
  have key : (fun s => LKCover.lift P h (Γ s)) = Γ :=
    (LKCover.isCoveringMap_proj P).eq_of_comp_eq (hlift.1.comp Γ.continuous) Γ.continuous
      (funext fun s => by
        show LKCover.proj P (LKCover.liftFun P h (Γ s)) = LKCover.proj P (Γ s)
        rw [hlift.2.1, hΓ, hγ]) 0 (by
        show LKCover.liftFun P h (Γ 0) = Γ 0
        rw [hΓ0, hlift.2.2.2])
  obtain ⟨g, hg⟩ := LKCover.exists_deck_eq P (Γ 1) x (by rw [hΓ, h1, hx])
  rw [← hg, LKCover.lift_deck, congrFun key 1]

/-- Whatever two distinct points of the boundary circle and whatever point of the covering space
above this pair are chosen as base points, the continuous map above the action of a homeomorphism
that fixes this point is the map `Braid.LKCover.lift`, as soon as the covering space is
connected. -/
theorem eq_lift [PreconnectedSpace (LKCover P)] (h : discHomeoGroup P)
    {a b : closedBall (0 : ℂ) 1} (ha : ‖(a : ℂ)‖ = 1) (hb : ‖(b : ℂ)‖ = 1) (hab : a ≠ b)
    (x : LKCover P)
    (hx : LKCover.proj P x = PairConfig.mk P a b (not_mem_punctures_of_norm_eq_one P ha)
      (not_mem_punctures_of_norm_eq_one P hb) hab)
    {F : LKCover P → LKCover P} (hF : Continuous F)
    (hproj : ∀ y, LKCover.proj P (F y) = PairConfig.map P h (LKCover.proj P y)) (hfix : F x = x) :
    F = LKCover.lift P h :=
  (LKCover.isCoveringMap_proj P).eq_of_comp_eq hF (LKCover.isLift_liftFun P h).1
    (funext fun y => (hproj y).trans ((LKCover.isLift_liftFun P h).2.1 y).symm) x
    (hfix.trans (lift_eq_self P h ha hb hab x hx).symm)

end Checks.BoundaryBasePairs
