/-
Tests for meridians in punctured discs.
-/
import Canon.Knot.DiscStringLink.Meridian
import Canon.Lemmas.Knot.DiscStringLink.PositiveTurn
import Canon.Lemmas.LinkHomotopy.Plane.InteriorArcs
import Canon.Lemmas.LinkHomotopy.Plane.Motion
import Canon.Lemmas.FurtherProofs.StringLinkSeparation.CylinderInvariant

/-!
# Tests for meridians in punctured discs

Arc systems and their failures, and the meridian of one puncture: it is the class of the loops
that turn once in the positive sense.  The meridians of a string link in a box,
`TangleB.IsStringLink.meridianHom`, are carried to meridians of the disc
(`exists_loops_of_meridianHom_box`).
-/

noncomputable section

namespace DiscStringLink.MeridianSanity

open Set unitInterval LinkHomotopy.Plane

variable {k : ℕ} {p : Fin k → ℂ}

/-- Value. The punctured disc: the closed disc, boundary included, without the given points. -/
theorem mem_puncturedDisc (z : ℂ) :
    z ∈ puncturedDisc p ↔ ‖z‖ ≤ 1 ∧ ∀ j, p j ≠ z := by
  simp [puncturedDisc]

/-- Value. The point `1` of the circle belongs to the disc punctured at `0`, and `0` does not. -/
theorem one_mem_puncturedDisc :
    (1 : ℂ) ∈ puncturedDisc ![(0 : ℂ)] ∧ (0 : ℂ) ∉ puncturedDisc ![(0 : ℂ)] :=
  ⟨⟨by simp, by simp⟩, fun h => h.2 ⟨0, rfl⟩⟩

/-- Example. The radii to `1 / 2` and `-1 / 2` form an arc system at the centre. -/
theorem isArcSystem_radii :
    IsArcSystem ![(1 / 2 : ℂ), -(1 / 2)] 0 fun j => straightArc 0 (![(1 / 2 : ℂ), -(1 / 2)] j) :=
  IsStar.isArcSystem (δ := 1 / 2) ⟨by norm_num, by simp,
    fun j => by fin_cases j <;> norm_num, fun j => by fin_cases j <;> norm_num,
    fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

/-- Example. A base point on the circle is allowed: the segment from `1` to `0`. -/
theorem isArcSystem_from_circle :
    IsArcSystem ![(0 : ℂ)] 1 fun _ => ⟨fun t => ((1 - (t : ℝ) : ℝ) : ℂ), by fun_prop⟩ := by
  have h : IsArcSystem ![(0 : ℂ)] 1 fun j => straightArc 1 (![(0 : ℂ)] j) :=
    IsStar.isArcSystem (δ := 1) ⟨one_pos, by simp, fun j => by fin_cases j; simp,
      fun j => by fin_cases j; simp, fun i j _ => Subsingleton.elim i j⟩
  have e : (fun j => straightArc 1 (![(0 : ℂ)] j)) =
      fun _ : Fin 1 => ⟨fun t : I => ((1 - (t : ℝ) : ℝ) : ℂ), by fun_prop⟩ :=
    funext fun j => ContinuousMap.ext fun t => by
      fin_cases j
      apply Complex.ext <;> simp [straightArc, sub_eq_add_neg]
  exact e ▸ h

/-- Non-example. Two arcs that cross away from the base point, if at different parameters, form
no arc system, though each is embedded and avoids the end point of the other. -/
theorem not_isArcSystem_crossing :
    ¬ IsArcSystem ![(1 / 2 : ℂ), ⟨1 / 4, 1 / 4⟩] 0
      ![⟨fun t => (((t : ℝ) / 2 : ℝ) : ℂ), by fun_prop⟩,
        ⟨fun t => (((t : ℝ) / 4 : ℝ) : ℂ) + (((t : ℝ) * (2 * t - 1) / 4 : ℝ) : ℂ) * Complex.I,
          by fun_prop⟩] := fun h => by
  have := (h.2.2.2.2.1 0 1 (by decide) ⟨1 / 4, by norm_num, by norm_num⟩
    ⟨1 / 2, by norm_num, by norm_num⟩ (by apply Complex.ext <;> norm_num)).1
  exact absurd (congrArg Subtype.val this) (by norm_num)

/-- Property. The arcs of a system lie in the punctured disc until they reach their ends, and
every configuration of points has a system. -/
theorem exists_isArcSystem_mem (hinj : Function.Injective p) (hp : ∀ j, ‖p j‖ < 1) {b : ℂ}
    (hb : ‖b‖ < 1) (hne : ∀ j, p j ≠ b) :
    ∃ a, IsArcSystem p b a ∧ ∀ j (t : I), t ≠ 1 → a j t ∈ puncturedDisc p :=
  let ⟨a, ha⟩ := exists_isArcSystem hinj hp hb hne
  ⟨a, ha, fun j _ ht => arc_mem_puncturedDisc ha j ht⟩

/-- Property. An arc system has exactly one meridian homomorphism, and it is an isomorphism of
the free group with the fundamental group. -/
theorem existsUnique_meridianHom {b : puncturedDisc p} {a : Fin k → C(I, ℂ)}
    (ha : IsArcSystem p b a) :
    ∃! e : FreeGroup (Fin k) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ,
      IsMeridianHom a e ∧ Function.Bijective e :=
  let ⟨e, he⟩ := exists_isMeridianHom ha
  ⟨e, ⟨he, bijective_of_isMeridianHom ha he⟩, fun _ h => isMeridianHom_unique ha h.1 he⟩

/-- Value. A meridian turns in the positive sense: a quarter of the way round its circle about
`0` it has got from `1 / 2` to `i / 2`. -/
theorem meridianCurve_quarter :
    meridianCurve (ContinuousMap.const I (1 / 2)) 0 0 (5 / 12) = Complex.I / 2 := by
  rw [meridianCurve, if_neg (by norm_num), if_pos (by norm_num), Circle.coe_exp,
    show 2 * Real.pi * (3 * (5 / 12) - 1) = Real.pi / 2 by ring, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  simp [div_eq_inv_mul]

/-- Property. A meridian returns to the base point of its arc. -/
theorem meridianCurve_one :
    ∀ (a : C(I, ℂ)) (c : ℂ) (τ : I), meridianCurve a c τ 1 = a 0 :=
  fun a c τ => (meridianCurve_ends a c τ).2

/-- Example. The segment from `-1` to a puncture at `1 / 2` has a meridian, though no circle about
the puncture through the base point lies in the disc. -/
theorem exists_meridianHom_far :
    ∀ b : puncturedDisc ![(1 / 2 : ℂ)], (b : ℂ) = -1 →
      ∃ e : FreeGroup (Fin 1) →* (FundamentalGroup (puncturedDisc ![(1 / 2 : ℂ)]) b)ᵐᵒᵖ,
        IsMeridianHom (fun _ => ⟨fun t => ((-1 + 3 / 2 * (t : ℝ) : ℝ) : ℂ), by fun_prop⟩) e := by
  intro b hb
  refine exists_isMeridianHom ?_
  have h : IsArcSystem ![(1 / 2 : ℂ)] (b : ℂ) fun j => straightArc b (![(1 / 2 : ℂ)] j) :=
    IsStar.isArcSystem (δ := 3 / 2) ⟨by norm_num, by rw [hb]; simp,
      fun j => by fin_cases j; norm_num, fun j => by fin_cases j; rw [hb]; norm_num,
      fun i j _ => Subsingleton.elim i j⟩
  have e : (fun j => straightArc (b : ℂ) (![(1 / 2 : ℂ)] j)) =
      fun _ : Fin 1 => ⟨fun t : I => ((-1 + 3 / 2 * (t : ℝ) : ℝ) : ℂ), by fun_prop⟩ :=
    funext fun j => ContinuousMap.ext fun t => by
      fin_cases j
      apply Complex.ext <;> simp [straightArc, hb] <;> ring
  exact e ▸ h

/-- Non-example. Sending a generator to the inverse of its meridian gives no meridian
homomorphism. -/
theorem not_isMeridianHom_inv {b : puncturedDisc p} {a : Fin k → C(I, ℂ)} (ha : IsArcSystem p b a)
    {e : FreeGroup (Fin k) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ} (he : IsMeridianHom a e)
    (j : Fin k) :
    ¬ IsMeridianHom a (e.comp (FreeGroup.lift fun l => (FreeGroup.of l)⁻¹)) := fun h => by
  have e1 : e (FreeGroup.of j) = e (FreeGroup.of j)⁻¹ := by
    conv_lhs => rw [← isMeridianHom_unique ha h he]
    simp
  have h2 := congrArg (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ))
    ((bijective_of_isMeridianHom ha he).1 e1)
  simp at h2
  exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

/-- Value. For one puncture at `0` and the base point `1 / 2`, every loop that turns once in the
positive sense around the circle of radius `1 / 2` represents the meridian. -/
theorem meridianHom_of_positive_turn {q : Fin 1 → ℂ} (hq : q 0 = 0) {b : puncturedDisc q}
    (hb : (b : ℂ) = 1 / 2) {e : FreeGroup (Fin 1) →* (FundamentalGroup (puncturedDisc q) b)ᵐᵒᵖ}
    (he : IsMeridianHom (fun _ => straightArc (1 / 2) 0) e) (θ : I → ℝ) (hθ : Continuous θ)
    (h0 : θ 0 = 0) (h1 : θ 1 = 2 * Real.pi) (l : Path b b)
    (hl : ∀ t, (l t : ℂ) = 1 / 2 * Circle.exp (θ t)) :
    e (FreeGroup.of 0) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) :=
  LinkHomotopy.Plane.meridianHom_of_positive_turn hq hb he θ hθ h0 h1 l hl

/-- Property. The map of the top face of the box of a string link `T` to the disc that turns it
over and pinches its front edge to the point `i` carries a loop in the class of each meridian of
`T` to a loop in the class of the meridian of the disc. -/
theorem exists_loops_of_meridianHom_box {p : Fin k → ℝ} {T : TangleB k 0} (hT : T.IsStringLink p)
    {q : Fin k → ℂ} (hq : ∀ i, q i = ((p i - 1 / 2) / 2 : ℝ)) {b : puncturedDisc q}
    (hb : (b : ℂ) = Complex.I) {a : Fin k → C(I, ℂ)}
    (ha : ∀ i t, a i t = ⟨t * (p i - 1 / 2) * (1 - (1 - t) ^ 2) / 2, 1 - t⟩)
    {e : FreeGroup (Fin k) →* (FundamentalGroup (puncturedDisc q) b)ᵐᵒᵖ}
    (he : IsMeridianHom a e) (i : Fin k) :
    ∃ (γ : Path T.basePoint T.basePoint) (δ : Path b b),
      hT.meridianHom (FreeGroup.of i) =
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∧
      e (FreeGroup.of i) =
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) ∧
      ∀ t, (γ t : ℝ × ℝ × ℝ).2.2 = T.height ∧
        (δ t : ℂ) = ⟨((γ t : ℝ × ℝ × ℝ).1 - 1 / 2) * (1 - (γ t : ℝ × ℝ × ℝ).2.1 ^ 2) / 2,
          -(γ t : ℝ × ℝ × ℝ).2.1⟩ :=
  FurtherProofs.StringLinkSeparation.exists_meridian_loops hT hq hb ha he i

end DiscStringLink.MeridianSanity

end
