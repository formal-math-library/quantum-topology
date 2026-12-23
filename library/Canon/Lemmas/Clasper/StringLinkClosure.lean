/-
The closure of a string link in the thickened plane and the Gauss linking integral of two of its
strands.
-/
import Canon.Clasper.StringLinkMonoid
import Canon.Lemmas.Clasper.TorusStrand
import Canon.Lemmas.Knot.GaussLinking
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The linking of two strands of a string link in the thickened plane

A string link in the thickened plane `ℝ² × [0, 1]` is closed to a link in `ℝ³` by wrapping the
thickened plane around the vertical axis: the point `((a, b), h)` goes to
`(e ^ a * cos (2π h), e ^ a * sin (2π h), b)`, so that the two faces are glued and each strand
becomes a closed curve.  The Gauss linking integral of the closures of two strands is unchanged by
an isotopy of string links.  It vanishes for the trivial string link over two points of a
horizontal line, and it is negative for the string link `twist`, a pure braid whose second strand
runs once around the first: the two are not isotopic, although their strands are homotopic.

## Main statements

* `Clasper.StringLinkClosure.contDiff_comp_fract`: a smooth map whose values near `1` repeat
  those near `0` stays smooth when made periodic.
* `Clasper.StringLinkClosure.linking_eq_of_isotopic`: the linking integral of two strands is an
  isotopy invariant.
* `Clasper.StringLinkClosure.linking_eq_zero_of_coplanar`,
  `Clasper.StringLinkClosure.linking_twist_neg`: its values on the trivial string link and on the
  twist.
* `Clasper.StringLinkClosure.not_isotopic_twist_trivial`: the twist is not isotopic to the trivial
  string link.
-/

open Set
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Clasper

namespace StringLinkClosure

/-! ### Making a map periodic -/

/-- A smooth map `g` of a point `q` and a real `t` with `g (q, t + 1) = g (q, t)` for all `t`
near `0` stays smooth when `t` is replaced by its fractional part. -/
theorem contDiff_comp_fract {Q V : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Q × ℝ → V} (hg : ContDiff ℝ ∞ g) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ q t, |t| < ε → g (q, t + 1) = g (q, t)) :
    ContDiff ℝ ∞ fun p : Q × ℝ => g (p.1, Int.fract p.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨q₀, s₀⟩
  have hsm : ContDiff ℝ ∞ fun p : Q × ℝ => g (p.1, p.2 - ⌊s₀⌋) :=
    hg.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  by_cases h0 : Int.fract s₀ = 0
  · have hs₀ : (⌊s₀⌋ : ℝ) = s₀ := by
      have := Int.fract_add_floor s₀
      linarith
    have hU : {p : Q × ℝ | s₀ - min ε 1 < p.2 ∧ p.2 < s₀ + min ε 1} ∈ 𝓝 ((q₀, s₀) : Q × ℝ) := by
      apply IsOpen.mem_nhds
      · exact (isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)
      · have : 0 < min ε 1 := lt_min hε one_pos
        exact ⟨by simp only; linarith, by simp only; linarith⟩
    filter_upwards [hU] with p hp
    have m1 : min ε 1 ≤ ε := min_le_left _ _
    have m2 : min ε 1 ≤ 1 := min_le_right _ _
    show g (p.1, Int.fract p.2) = g (p.1, p.2 - ⌊s₀⌋)
    rcases lt_or_ge p.2 s₀ with hlt | hge
    · have h3 : Int.fract p.2 = p.2 - ⌊s₀⌋ + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith [hp.1], by linarith, ⌊s₀⌋ - 1, by push_cast; ring⟩
      rw [h3]
      exact h _ _ (abs_lt.2 ⟨by linarith [hp.1], by linarith⟩)
    · have h3 : Int.fract p.2 = p.2 - ⌊s₀⌋ := by
        rw [Int.fract_eq_iff]
        exact ⟨by linarith, by linarith [hp.2], ⌊s₀⌋, by ring⟩
      rw [h3]
  · have h1 : (⌊s₀⌋ : ℝ) < s₀ := by
      have h2 := Int.fract_nonneg s₀
      have h3 := Int.fract_add_floor s₀
      have h4 : 0 < Int.fract s₀ := lt_of_le_of_ne h2 (Ne.symm h0)
      linarith
    have hU : {p : Q × ℝ | (⌊s₀⌋ : ℝ) < p.2 ∧ p.2 < ⌊s₀⌋ + 1} ∈ 𝓝 ((q₀, s₀) : Q × ℝ) := by
      apply IsOpen.mem_nhds
      · exact (isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)
      · exact ⟨h1, Int.lt_floor_add_one s₀⟩
    filter_upwards [hU] with p hp
    have h3 : Int.fract p.2 = p.2 - ⌊s₀⌋ := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [hp.1], by linarith [hp.2], ⌊s₀⌋, by ring⟩
    show g (p.1, Int.fract p.2) = g (p.1, p.2 - ⌊s₀⌋)
    rw [h3]

/-! ### Wrapping the thickened plane around an axis -/

/-- The thickened plane wrapped around the vertical axis of `ℝ³`: the point `((a, b), h)` goes
to `(e ^ a * cos (2π h), e ^ a * sin (2π h), b)`. -/
def wrap (p : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (p 0) * Real.cos (2 * π * h), Real.exp (p 0) * Real.sin (2 * π * h), p 1]

theorem wrap_add_one (p : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : wrap p (h + 1) = wrap p h := by
  simp [wrap, mul_add]

/-- The wrapping map is smooth. -/
theorem contDiff_wrap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EuclideanSpace ℝ (Fin 2)} {k : X → ℝ} (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ fun y => wrap (f y) (k y) := by
  have h0 : ContDiff ℝ ∞ fun y => Real.exp (f y 0) := ((contDiff_euclidean.1 hf) 0).exp
  have hc : ContDiff ℝ ∞ fun y => Real.cos (2 * π * k y) := (contDiff_const.mul hk).cos
  have hs : ContDiff ℝ ∞ fun y => Real.sin (2 * π * k y) := (contDiff_const.mul hk).sin
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact h0.mul hc
  · exact h0.mul hs
  · exact (contDiff_euclidean.1 hf) 1

/-- The wrapping map identifies two points only if they lie over the same point of the plane at
heights that differ by an integer. -/
theorem eq_of_wrap_eq {p q : EuclideanSpace ℝ (Fin 2)} {h h' : ℝ} (hw : wrap p h = wrap q h') :
    p = q ∧ ∃ k : ℤ, h - h' = k := by
  have e0 : Real.exp (p 0) * Real.cos (2 * π * h) = Real.exp (q 0) * Real.cos (2 * π * h') :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hw
  have e1 : Real.exp (p 0) * Real.sin (2 * π * h) = Real.exp (q 0) * Real.sin (2 * π * h') :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hw
  have e2 : p 1 = q 1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hw
  have hp := Real.exp_pos (p 0)
  have hq := Real.exp_pos (q 0)
  have hsq : Real.exp (p 0) ^ 2 = Real.exp (q 0) ^ 2 := by
    have s1 := Real.sin_sq_add_cos_sq (2 * π * h)
    have s2 := Real.sin_sq_add_cos_sq (2 * π * h')
    calc Real.exp (p 0) ^ 2 = (Real.exp (p 0) * Real.sin (2 * π * h)) ^ 2 +
          (Real.exp (p 0) * Real.cos (2 * π * h)) ^ 2 := by rw [mul_pow, mul_pow, ← mul_add, s1,
            mul_one]
      _ = Real.exp (q 0) ^ 2 := by rw [e0, e1, mul_pow, mul_pow, ← mul_add, s2, mul_one]
  have hexp : Real.exp (p 0) = Real.exp (q 0) := by nlinarith
  have h0 : p 0 = q 0 := Real.exp_injective hexp
  rw [hexp] at e0 e1
  have hcos := mul_left_cancel₀ hq.ne' e0
  have hsin := mul_left_cancel₀ hq.ne' e1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  refine ⟨?_, k, ?_⟩
  · ext i
    fin_cases i
    · exact h0
    · exact e2
  · have hπ := Real.pi_pos
    have : 2 * π * (h - h') = 2 * π * k := by linarith
    exact mul_left_cancel₀ (by positivity) this

/-! ### The closure of a string link -/

variable {n : ℕ}
  {x : Fin n ↪ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).interior (EuclideanSpace ℝ (Fin 2))}

/-- The closure of the `i`-th strand of a string link in the thickened plane: the closed curve
of period `2π` in `ℝ³` obtained by wrapping the strand around the vertical axis. -/
def closure (γ : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) (i : Fin n) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  wrap (γ.strand i (Int.fract (θ / (2 * π)))) (γ.height i (Int.fract (θ / (2 * π))))

theorem periodic_closure (γ : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) (i : Fin n) :
    Function.Periodic (closure γ i) (2 * π) := by
  intro θ
  have hπ := Real.pi_pos
  have h : (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 := by
    field_simp
  rw [closure, closure, h, Int.fract_add_one]

/-- At a parameter in `[0, 1)` the height of a strand lies in `[0, 1)`. -/
theorem height_fract_mem (γ : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) (i : Fin n)
    (s : ℝ) : γ.height i (Int.fract s) ∈ Ico (0 : ℝ) 1 := by
  rcases (Int.fract_nonneg s).eq_or_lt with h | h
  · rw [← h, γ.height_of_nonpos i le_rfl]
    exact ⟨le_rfl, one_pos⟩
  · exact ⟨(γ.height_mem_Ioo i h (Int.fract_lt_one s)).1.le,
      (γ.height_mem_Ioo i h (Int.fract_lt_one s)).2⟩

/-- The closures of two distinct strands of a string link are disjoint. -/
theorem closure_ne (γ : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) {i j : Fin n}
    (hij : i ≠ j) (θ θ' : ℝ) : closure γ i θ ≠ closure γ j θ' := by
  intro h
  obtain ⟨hs, k, hk⟩ := eq_of_wrap_eq h
  have m1 := height_fract_mem γ i (θ / (2 * π))
  have m2 := height_fract_mem γ j (θ' / (2 * π))
  have hk0 : k = 0 := by
    have h1 : (-1 : ℝ) < k := by rw [← hk]; linarith [m1.1, m2.2]
    have h2 : (k : ℝ) < 1 := by rw [← hk]; linarith [m1.2, m2.1]
    have h3 : -1 < k := by exact_mod_cast h1
    have h4 : k < 1 := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, sub_eq_zero] at hk
  exact hij (γ.eq_of_eq hs hk).1

/-- The closures of the strands of the string links of an isotopy form a smooth family of
closed curves. -/
theorem contDiff_closure {Γ : ℝ → VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (hΓ : VerticalStringLink.IsIsotopy Γ) (i : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => closure (Γ p.1) i p.2 := by
  obtain ⟨⟨ε, hε, hcol⟩, hs, hh⟩ := hΓ
  have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => wrap ((Γ q.1).strand i q.2) ((Γ q.1).height i q.2) :=
    contDiff_wrap (contMDiff_iff_contDiff.1 (hs i)) (hh i)
  have key := contDiff_comp_fract hg hε fun s t ht => by
    obtain ⟨a1, a2⟩ := hcol s i (t + 1) (Or.inr (by linarith [(abs_lt.1 ht).1]))
    obtain ⟨b1, b2⟩ := hcol s i t (Or.inl (by linarith [(abs_lt.1 ht).2]))
    show wrap ((Γ s).strand i (t + 1)) ((Γ s).height i (t + 1)) =
      wrap ((Γ s).strand i t) ((Γ s).height i t)
    rw [a1, a2, b1, b2, wrap_add_one]
  exact key.comp (contDiff_fst.prodMk (contDiff_snd.div_const (2 * π)))

/-- The Gauss linking integral of the closures of the `i`-th and the `j`-th strand of a string
link in the thickened plane. -/
def linking (γ : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) (i j : Fin n) : ℝ :=
  Knot.linkingIntegral (closure γ i) (closure γ j)

/-- Isotopic string links in the thickened plane have the same linking integrals. -/
theorem linking_eq_of_isotopic {γ γ' : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x}
    (h : γ.Isotopic γ') {i j : Fin n} (hij : i ≠ j) : linking γ i j = linking γ' i j := by
  obtain ⟨Γ, hΓ, rfl, rfl⟩ := h
  exact Knot.linkingIntegral_eq_of_contDiff_family (g₁ := fun u s => closure (Γ u) i s)
    (g₂ := fun u t => closure (Γ u) j t) ((contDiff_closure hΓ i).of_le ENat.LEInfty.out)
    ((contDiff_closure hΓ j).of_le ENat.LEInfty.out) (fun u => periodic_closure (Γ u) i)
    (fun u => periodic_closure (Γ u) j) (fun u s t => closure_ne (Γ u) hij s t) 0 1

/-- If two strands of a string link stay over one horizontal line of the plane, their linking
integral vanishes: their closures lie in one horizontal plane. -/
theorem linking_eq_zero_of_coplanar (γ : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
    {i j : Fin n} {k : ℝ} (hi : ∀ t, γ.strand i t 1 = k) (hj : ∀ t, γ.strand j t 1 = k) :
    linking γ i j = 0 :=
  GaussLinking.gaussLinking_eq_zero_of_coplanar (k := k) (fun _ => hi _) (fun _ => hj _)

/-! ### The twist -/

/-- A loop in the plane that runs once around the origin, starting at `(log (3 / 2), 0)`. -/
def twistLoop (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.log (1 + 1 / 2 * Real.cos a), 1 / 2 * Real.sin a]

theorem twistLoop_zero : twistLoop 0 = !₂[Real.log (3 / 2), 0] := by
  rw [twistLoop, Real.cos_zero, Real.sin_zero]
  norm_num

theorem twistLoop_two_pi : twistLoop (2 * π) = twistLoop 0 := by
  rw [twistLoop, twistLoop, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]

theorem one_add_half_cos_pos (a : ℝ) : 0 < 1 + 1 / 2 * Real.cos a := by
  linarith [Real.neg_one_le_cos a]

theorem contDiff_twistLoop : ContDiff ℝ ∞ twistLoop := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (contDiff_const.add (contDiff_const.mul Real.contDiff_cos)).log
      fun a => (one_add_half_cos_pos a).ne'
  · exact contDiff_const.mul Real.contDiff_sin

/-- The loop `twistLoop` does not pass through the origin. -/
theorem twistLoop_ne_zero (a : ℝ) : twistLoop a ≠ 0 := by
  intro h
  have e0 : Real.log (1 + 1 / 2 * Real.cos a) = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  have e1 : 1 / 2 * Real.sin a = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  have h1 := Real.eq_one_of_pos_of_log_eq_zero (one_add_half_cos_pos a) e0
  have hs := Real.sin_sq_add_cos_sq a
  have hsin : Real.sin a = 0 := by linarith
  have hcos : Real.cos a = 0 := by linarith
  rw [hsin, hcos] at hs
  norm_num at hs

theorem mem_interior_plane (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).interior (EuclideanSpace ℝ (Fin 2)) := by
  rw [ModelWithCorners.interior_eq_univ]
  exact mem_univ p

/-- The two base points of the twist: the origin and the point `(log (3 / 2), 0)`. -/
def twistPoints :
    Fin 2 ↪ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).interior (EuclideanSpace ℝ (Fin 2)) where
  toFun := ![⟨0, mem_interior_plane 0⟩, ⟨twistLoop 0, mem_interior_plane _⟩]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (twistLoop_ne_zero 0)
    · exact absurd (congrArg Subtype.val h) (twistLoop_ne_zero 0)
    · rfl

theorem twistPoints_zero : (twistPoints 0 : EuclideanSpace ℝ (Fin 2)) = 0 := rfl

theorem twistPoints_one : (twistPoints 1 : EuclideanSpace ℝ (Fin 2)) = !₂[Real.log (3 / 2), 0] :=
  twistLoop_zero

/-- The horizontal parts of the two strands of the twist: the first strand stays over the
origin, the second runs once around it along `twistLoop`, between the times `1 / 4` and
`3 / 4`. -/
def twistStrand : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) :=
  ![fun _ => 0, fun t => twistLoop (2 * π * TorusStrand.ramp t)]

theorem isVerticalStringLink_twist :
    IsVerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) twistPoints twistStrand fun _ t => t := by
  refine ⟨fun i => contMDiff_iff_contDiff.2 ?_, fun _ => contDiff_id,
    ⟨1 / 4, by norm_num, fun i t ht => ⟨?_, rfl⟩⟩, fun i t => mem_interior_plane _,
    fun _ t h0 h1 => ⟨h0, h1⟩, fun i t => Or.inr ?_, fun i j t t' hs hh => ?_⟩
  · fin_cases i
    · exact contDiff_const
    · exact contDiff_twistLoop.comp (contDiff_const.mul TorusStrand.contDiff_ramp)
  · fin_cases i
    · rfl
    · show twistLoop (2 * π * TorusStrand.ramp t) = twistLoop 0
      rcases ht with ht | ht
      · rw [TorusStrand.ramp_of_le ht, mul_zero]
      · rw [TorusStrand.ramp_of_ge (by linarith), mul_one, twistLoop_two_pi]
  · rw [deriv_id'']
    exact one_ne_zero
  · have hh' : t = t' := hh
    subst hh'
    refine ⟨?_, rfl⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hs.symm (twistLoop_ne_zero _)
    · exact absurd hs (twistLoop_ne_zero _)
    · rfl

/-- The twist: the string link with two strands in the thickened plane whose first strand is the
vertical arc over the origin and whose second strand, at the height `t` at the time `t`, runs
once around the first. -/
def twist : VerticalStringLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) twistPoints :=
  ⟨(twistStrand, fun _ t => t), isVerticalStringLink_twist⟩

theorem twist_height (i : Fin 2) (t : ℝ) : twist.height i t = t := rfl

theorem twist_strand_zero (t : ℝ) : twist.strand 0 t = 0 := rfl

theorem twist_strand_one (t : ℝ) :
    twist.strand 1 t = twistLoop (2 * π * TorusStrand.ramp t) := rfl

/-! ### The closure of the twist -/

theorem two_pi_mul_fract (θ : ℝ) :
    2 * π * Int.fract (θ / (2 * π)) = θ - ⌊θ / (2 * π)⌋ * (2 * π) := by
  have hπ := Real.pi_pos
  have h : 2 * π * (θ / (2 * π)) = θ := by field_simp
  rw [← Int.self_sub_floor, mul_sub, h]
  ring

/-- The closure of the first strand of the twist is the plane unit circle. -/
theorem closure_twist_zero (θ : ℝ) : closure twist 0 θ = Knot.unknotCurve θ := by
  show wrap 0 (Int.fract (θ / (2 * π))) = Knot.unknotCurve θ
  rw [wrap, two_pi_mul_fract, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  simp [Knot.unknotCurve]

/-- The point at the angle `φ` of the closed curve that lies at the distance `1 / 2` from the
plane unit circle, at the angle `a` around it. -/
def twistedPoint (a φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + 1 / 2 * Real.cos a) * Real.cos φ, (1 + 1 / 2 * Real.cos a) * Real.sin φ,
    1 / 2 * Real.sin a]

theorem twistedPoint_self (t : ℝ) : twistedPoint t t = Knot.twistedCurve (1 / 2) t := rfl

theorem twistedPoint_add_two_pi (a φ : ℝ) :
    twistedPoint (a + 2 * π) (φ + 2 * π) = twistedPoint a φ := by
  simp [twistedPoint]

theorem wrap_twistLoop (a h : ℝ) : wrap (twistLoop a) h = twistedPoint a (2 * π * h) := by
  show !₂[Real.exp (Real.log (1 + 1 / 2 * Real.cos a)) * Real.cos (2 * π * h),
    Real.exp (Real.log (1 + 1 / 2 * Real.cos a)) * Real.sin (2 * π * h), 1 / 2 * Real.sin a] = _
  rw [Real.exp_log (one_add_half_cos_pos a)]
  rfl

theorem contDiff_twistedPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a φ : X → ℝ} (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun y => twistedPoint (a y) (φ y) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact (contDiff_const.add (contDiff_const.mul ha.cos)).mul hφ.cos
  · exact (contDiff_const.add (contDiff_const.mul ha.cos)).mul hφ.sin
  · exact contDiff_const.mul ha.sin

/-- The points `twistedPoint a φ` stay off the plane unit circle. -/
theorem unknotCurve_ne_twistedPoint (s a φ : ℝ) : Knot.unknotCurve s ≠ twistedPoint a φ := by
  intro h
  have e0 : Real.cos s = (1 + 1 / 2 * Real.cos a) * Real.cos φ :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have e1 : Real.sin s = (1 + 1 / 2 * Real.cos a) * Real.sin φ :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
  have e2 : (0 : ℝ) = 1 / 2 * Real.sin a :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  have hsin : Real.sin a = 0 := by linarith
  have hcos : Real.cos a ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq a
    rw [hsin] at this
    linarith
  have hs := Real.sin_sq_add_cos_sq s
  have hφ := Real.sin_sq_add_cos_sq φ
  rw [e0, e1] at hs
  have h3 : (1 + 1 / 2 * Real.cos a) ^ 2 = 1 := by nlinarith
  have hc : Real.cos a = -1 / 4 := by nlinarith
  rw [hc] at hcos
  norm_num at hcos

/-- The curves that join the closure of the second strand of the twist, at `u = 0`, to the curve
`Knot.twistedCurve (1 / 2)`, at `u = 1`; the parameter `t` runs through `[0, 1)`. -/
def twistFamily (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  twistedPoint (2 * π * ((1 - u) * TorusStrand.ramp t + u * t)) (2 * π * t)

theorem closure_twist_one (θ : ℝ) :
    closure twist 1 θ = twistFamily 0 (Int.fract (θ / (2 * π))) := by
  show wrap (twistLoop (2 * π * TorusStrand.ramp (Int.fract (θ / (2 * π)))))
    (Int.fract (θ / (2 * π))) = _
  rw [wrap_twistLoop, twistFamily, sub_zero, one_mul, zero_mul, add_zero]

theorem twistFamily_one_fract (θ : ℝ) :
    twistFamily 1 (Int.fract (θ / (2 * π))) = Knot.twistedCurve (1 / 2) θ := by
  rw [twistFamily, sub_self, zero_mul, zero_add, one_mul, twistedPoint_self, two_pi_mul_fract]
  exact (Knot.periodic_twistedCurve (1 / 2)).sub_int_mul_eq _

/-- Near the two ends of `[0, 1]` the curves of `twistFamily` close up. -/
theorem twistFamily_add_one (u t : ℝ) (ht : |t| < 1 / 4) :
    twistFamily u (t + 1) = twistFamily u t := by
  rw [twistFamily, twistFamily, TorusStrand.ramp_of_ge (by linarith [(abs_lt.1 ht).1]),
    TorusStrand.ramp_of_le (by linarith [(abs_lt.1 ht).2]),
    show 2 * π * ((1 - u) * 1 + u * (t + 1)) = 2 * π * ((1 - u) * 0 + u * t) + 2 * π by ring,
    show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, twistedPoint_add_two_pi]

theorem contDiff_twistFamily : ContDiff ℝ ∞ fun q : ℝ × ℝ => twistFamily q.1 q.2 := by
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      2 * π * ((1 - q.1) * TorusStrand.ramp q.2 + q.1 * q.2) :=
    contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul
      (TorusStrand.contDiff_ramp.comp contDiff_snd)).add (contDiff_fst.mul contDiff_snd))
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * π * q.2 := contDiff_const.mul contDiff_snd
  exact contDiff_twistedPoint ha hφ

/-- Made periodic, the curves of `twistFamily` form a smooth family of closed curves. -/
theorem contDiff_twistFamily_fract :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => twistFamily p.1 (Int.fract (p.2 / (2 * π))) := by
  have key : ContDiff ℝ ∞ fun p : ℝ × ℝ => twistFamily p.1 (Int.fract p.2) :=
    contDiff_comp_fract contDiff_twistFamily (by norm_num : (0 : ℝ) < 1 / 4)
      fun u t ht => twistFamily_add_one u t ht
  have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2 / (2 * π)) :=
    contDiff_fst.prodMk (contDiff_snd.div_const (2 * π))
  exact ContDiff.comp (g := fun p : ℝ × ℝ => twistFamily p.1 (Int.fract p.2))
    (f := fun p : ℝ × ℝ => (p.1, p.2 / (2 * π))) key hin

/-! ### The values of the linking integral -/

/-- The linking integral of the two strands of the twist is negative. -/
theorem linking_twist_neg : linking twist 0 1 < 0 := by
  have hu : ContDiff ℝ 2 fun p : ℝ × ℝ => Knot.unknotCurve p.2 :=
    (Knot.contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out
  have k := Knot.linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => Knot.unknotCurve s)
    (g₂ := fun u θ => twistFamily u (Int.fract (θ / (2 * π)))) hu
    (contDiff_twistFamily_fract.of_le ENat.LEInfty.out) (fun _ => Knot.periodic_unknotCurve)
    (fun u θ => by
      have hπ := Real.pi_pos
      have h : (θ + 2 * π) / (2 * π) = θ / (2 * π) + 1 := by field_simp
      show twistFamily u (Int.fract ((θ + 2 * π) / (2 * π))) = _
      rw [h, Int.fract_add_one])
    (fun u s t => unknotCurve_ne_twistedPoint _ _ _) 0 1
  have e0 : closure twist 0 = Knot.unknotCurve := funext closure_twist_zero
  have e1 : closure twist 1 = fun θ => twistFamily 0 (Int.fract (θ / (2 * π))) :=
    funext closure_twist_one
  have e2 : (fun θ => twistFamily 1 (Int.fract (θ / (2 * π)))) = Knot.twistedCurve (1 / 2) :=
    funext twistFamily_one_fract
  rw [linking, e0, e1, k, e2]
  exact Knot.linkingIntegral_unknotCurve_twistedCurve_neg (by norm_num) (by norm_num)

/-- The linking integral of the two strands of the trivial string link over the base points of
the twist vanishes. -/
theorem linking_trivial : linking (VerticalStringLink.trivial twistPoints) 0 1 = 0 := by
  refine linking_eq_zero_of_coplanar _ (k := 0) (fun _ => rfl) fun _ => ?_
  show (1 / 2 : ℝ) * Real.sin 0 = 0
  rw [Real.sin_zero, mul_zero]

/-- The twist is not isotopic to the trivial string link. -/
theorem not_isotopic_twist_trivial :
    ¬ twist.Isotopic (VerticalStringLink.trivial twistPoints) := by
  intro h
  have h1 := linking_eq_of_isotopic h (i := 0) (j := 1) (by decide)
  rw [linking_trivial] at h1
  exact linking_twist_neg.ne h1

end StringLinkClosure

end Clasper
