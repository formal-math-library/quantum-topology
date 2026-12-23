/-
The closure of three open Hopf links deformed to a round circle with three meridians.
-/
import Canon.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.HopfRingShrink
import Canon.Lemmas.CGP.Keychain.ClosureStage
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Meridians

/-!
# The closure of three open Hopf links as a round circle with meridians

Moves that lead each open Hopf link to a straight strand with a small horizontal circle are made
in the three slabs of the closure.  The last stage is the closure of a vertical strand with three
small ellipses around it, which is deformable to the round circle with three meridian circles.

## Main definitions

* `RibbonDiagramB.HopfRing.IsMoveStep`: one move between states of an open Hopf link.

## Main results

* `RibbonDiagramB.HopfRing.exists_isPresentedBy_threeLinks`: the closure presents the round
  circle with the meridians of the signs `RibbonDiagramB.HopfRing.linkSign`.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.HopfRing

/-- A state of an open Hopf link: the profile of the strand and the elements of the ring. -/
abbrev State : Type :=
  (ℝ → ℝ × ℝ) × (ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop)

/-- One move leads from the state `S` to the state `S'`. -/
def IsMoveStep (S S' : State) : Prop :=
  ∃ Q g f, IsMove Q g f S.2 S'.2 ∧ Q 0 = S.1 ∧ Q 1 = S'.1

/-- The profile of a straight strand. -/
def straight (_ : ℝ) : ℝ × ℝ :=
  (1 / 2, 1 / 2)

/-- The height of the circle of the slab `j` at the last stage. -/
def circleHeight (j : Fin 3) : ℝ :=
  slabHeight j * (29 / 32) + slabBottom j

theorem circleHeight_mem (j : Fin 3) : circleHeight j ∈ Ioo (1 / 2 : ℝ) (5 / 8) := by
  fin_cases j <;> norm_num [circleHeight, slabHeight, slabBottom]

theorem circleHeight_strictMono : StrictMono circleHeight :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [circleHeight, slabHeight, slabBottom] <;> norm_num

theorem linkSign_cases (j : Fin 3) : linkSign j = 1 ∨ linkSign j = -1 := by
  fin_cases j <;> simp [linkSign]

/-! ### The last stage -/

/-- A straight strand in a slab is a piece of the loop. -/
theorem strandCurve_straight (j : Fin 3) (τ : ℝ) :
    strandCurve j straight τ = UnknotLoop.strandPoint (slabHeight j * τ + slabBottom j) := by
  simp [strandCurve, straight, piece, slab, UnknotLoop.strandPoint]
  norm_num

variable {m : ℕ} {γ₀ γ ν : Fin m → ℝ → ℝ × ℝ × ℝ} {kind : Fin m → Option (Fin 3)}
  {R : Fin 3 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop}

/-- At a straight stage a curve of the loop is the straightened first curve. -/
theorem IsStage.loop_straight (h : IsStage γ₀ kind (fun _ => straight) R γ ν) {r : Fin m}
    (hr : kind r = none) (s : ℝ) :
    UnknotLoop.IsLoopElem (γ r s) (deriv (γ r) s) (ν r s) ∧
      (IsOuter (γ₀ r s) → γ r s = γ₀ r s) ∧
        (¬IsOuter (γ₀ r s) → γ r s = UnknotLoop.strandPoint (γ₀ r s).2.2) := by
  obtain ⟨hp, hz, ho, hid⟩ := h.loop r hr s
  rcases hp with ⟨hp, hout⟩ | ⟨j, τ, hτ, a, ha, b, hb, e, hp, hv, hn⟩
  · exact ⟨hp, hid, fun hne => absurd (ho.1 hout) hne⟩
  have hk := slabHeight_pos j
  obtain ⟨hb1, hb2⟩ := slab_bounds j
  have hz' : slabHeight j * τ + slabBottom j ∈ Icc (1 / 2 : ℝ) (5 / 8) :=
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  rw [strandCurve_straight] at hp
  have hd : deriv (strandCurve j straight) τ = (0, 0, slabHeight j) := by
    have h1 : HasDerivAt (strandCurve j straight) (0, 0, slabHeight j) τ := by
      rw [funext (strandCurve_straight j)]
      refine (hasDerivAt_const τ (1 / 2 : ℝ)).prodMk ((hasDerivAt_const τ (1 / 4 : ℝ)).prodMk ?_)
      simpa using ((hasDerivAt_id τ).const_mul (slabHeight j)).add_const (slabBottom j)
    exact h1.deriv
  refine ⟨⟨Or.inr (Or.inr ⟨_, ⟨hz'.1, by linarith [hz'.2]⟩, 1, Or.inl rfl, a * slabHeight j,
    mul_pos ha hk, ?_, ?_⟩), b, hb, e, ?_⟩, hid, fun _ => ?_⟩
  · rw [hp, UnknotLoop.midPoint_one_eq_strandPoint (by linarith [hz'.2])]
  · rw [hv, hd]
    have h1 : deriv UnknotLoop.crossOffset (slabHeight j * τ + slabBottom j) = 0 := by
      rw [Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds (by linarith [hz'.2] :
        slabHeight j * τ + slabBottom j < 3 / 4)).mono fun y hy =>
          UnknotLoop.crossOffset_low hy.le), deriv_const]
    have h2 : deriv UnknotLoop.crossSide (slabHeight j * τ + slabBottom j) = 0 := by
      rw [Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds (by linarith [hz'.2] :
        slabHeight j * τ + slabBottom j < 3 / 4)).mono fun y hy =>
          UnknotLoop.crossSide_low hy.le), deriv_const]
    simp only [h1, h2, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one]
  · rw [hn, hp, UnknotLoop.framing_strandPoint hz'.2]
  · rw [← hz, hp]
    rfl

/-- At a straight stage a curve of the loop is a course of the loop. -/
theorem IsStage.isCourse (h : IsStage γ₀ kind (fun _ => straight) R γ ν) {r : Fin m}
    (hr : kind r = none) : UnknotLoop.IsCourse (γ r) where
  smooth := h.system.strand_contDiff r
  periodic := (h.system.periodic r).1
  direction s := (h.loop_straight hr s).1.1
  injective s hs s' hs' e := (h.system.injective r r s hs s' hs' e).2

/-- At a straight stage there is one curve on the loop. -/
theorem IsStage.loop_unique (h : IsStage γ₀ kind (fun _ => straight) R γ ν) {r r' : Fin m}
    (hr : kind r = none) (hr' : kind r' = none) : r' = r := by
  obtain ⟨s, hs⟩ := (h.isCourse hr).exists_parameter ((h.isCourse hr').onLoop 0)
  have hf : γ r (Int.fract s) = γ r s := by
    simpa using (h.system.periodic r).1.sub_int_mul_eq (x := s) ⌊s⌋
  exact (h.system.injective r' r 0 (left_mem_Icc.2 zero_le_one) (Int.fract s)
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ (hs.symm.trans hf.symm)).1

/-- The point of cosine `c` and sine `s` of the ellipse in the slab `j` that comes from a circle
of radius `ρ`. -/
def ellipsePoint (j : Fin 3) (ρ c s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ρ * c, 1 / 4 + linkSign j * ρ * s / 2, circleHeight j)

/-- The direction of that ellipse there. -/
def ellipseDir (j : Fin 3) (c s : ℝ) : ℝ × ℝ × ℝ :=
  (-s, linkSign j * c / 2, 0)

/-- The ellipse in the slab `j`. -/
def ellipse (j : Fin 3) (ρ : ℝ) : ℝ → ℝ × ℝ × ℝ :=
  meridianCircle (UnknotLoop.strandPoint (circleHeight j)) (ρ, 0, 0)
    (0, linkSign j * (1 / 2) * ρ, 0)

theorem ellipse_eq (j : Fin 3) (ρ x : ℝ) :
    ellipse j ρ x =
      ellipsePoint j ρ (Real.cos (2 * Real.pi * x)) (Real.sin (2 * Real.pi * x)) ∧
      deriv (ellipse j ρ) x = (2 * Real.pi * ρ) •
        ellipseDir j (Real.cos (2 * Real.pi * x)) (Real.sin (2 * Real.pi * x)) := by
  rw [ellipse, (hasDerivAt_meridianCircle _ _ _ x).deriv]
  simp only [meridianCircle, UnknotLoop.strandPoint, ellipsePoint, ellipseDir, Prod.smul_mk,
    smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ring

theorem ellipsePoint_inj {j : Fin 3} {ρ c s c' s' : ℝ} (hρ : ρ ≠ 0)
    (h : ellipsePoint j ρ c s = ellipsePoint j ρ c' s') : c = c' ∧ s = s' := by
  simp only [ellipsePoint, Prod.mk.injEq, add_right_inj, and_true] at h
  refine ⟨mul_left_cancel₀ hρ h.1, mul_left_cancel₀ (mul_ne_zero ?_ hρ)
    (mul_right_cancel₀ (by norm_num) h.2 : linkSign j * ρ * s = linkSign j * ρ * s')⟩
  rcases linkSign_cases j with e | e <;> norm_num [e]

/-- The data of an element of a ring at the last stage. -/
theorem IsSlabRingPoint.ellipse {j : Fin 3} {ρ : ℝ} {p v n : ℝ × ℝ × ℝ}
    (h : IsSlabRingPoint j (IsCircleElem (linkSign j) ρ) p v n) :
    ∃ c s, c * c + s * s = 1 ∧ p = ellipsePoint j ρ c s ∧ ∃ w > (0 : ℝ), ∃ β > (0 : ℝ), ∃ η : ℝ,
      v = w • ellipseDir j c s ∧
        n = β • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + η • ellipseDir j c s := by
  obtain ⟨q, u, w, ⟨θ, a', ha', b', hb', e', rfl, rfl, rfl⟩, -, rfl, a, ha, b, hb, e, rfl, rfl⟩ := h
  have hk := slabHeight_pos j
  refine ⟨Real.cos θ, Real.sin θ, by linear_combination Real.cos_sq_add_sin_sq θ, ?_,
    a * a', mul_pos ha ha', b * (b' * slabHeight j), mul_pos hb (mul_pos hb' hk),
    b * (e' * a') + e * (a * a'), ?_, ?_⟩
  · simp only [piece, slab, ellipsePoint, circleHeight, Prod.mk.injEq, true_and]
    refine ⟨?_, trivial⟩
    ring
  all_goals
    simp only [pieceLin, ellipseDir, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring

variable {C : Type u} [Category.{v} C] {ρ : ℝ}

/-- At the last stage a curve on a ring has the figure of the ellipse of its slab and passes
through all its points. -/
theorem IsStage.ring_ellipse (h : IsStage γ₀ kind (fun _ => straight)
      (fun j => IsCircleElem (linkSign j) ρ) γ ν) (hρ : 0 < ρ) {r : Fin m} {j : Fin 3}
    (hr : kind r = some j) (X : C) :
    (curveFigure (γ r) (ν r) 1 X).1 =
        (curveFigure (ellipse j ρ) (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) 1 X).1 ∧
      ∀ c s, c * c + s * s = 1 → ∃ t ∈ Icc (0 : ℝ) 1, γ r t = ellipsePoint j ρ c s := by
  choose c s hcs hp w hw β hβ η hv hn using fun t => (h.ring r j hr t).ellipse
  have hε : linkSign j * linkSign j = 1 := by
    rcases linkSign_cases j with e | e <;> norm_num [e]
  have hcov : ∀ x y, x * x + y * y = 1 →
      ∃ t ∈ Icc (0 : ℝ) 1, γ r t = ellipsePoint j ρ x y := by
    intro x y hxy
    have hcont := (h.system.strand_contDiff r).continuous
    obtain ⟨t, ht, e1, e2⟩ := UnknotLoop.exists_hit
      (u := fun t => ((γ r t).1 - 1 / 2) / (4 * ρ))
      (v := fun t => linkSign j * ((γ r t).2.1 - 1 / 4) / (2 * ρ))
      ((hcont.fst.sub continuous_const).div_const _)
      ((continuous_const.mul (hcont.snd.fst.sub continuous_const)).div_const _)
      (fun t => by
        simp only [hp, ellipsePoint]
        field_simp
        linear_combination 256 * ρ ^ 2 * hcs t +
          256 * ρ ^ 2 * (s t) ^ 2 * (linkSign j ^ 2 + 1) * hε)
      (by simp [show γ r 1 = γ r 0 by simpa using (h.system.periodic r).1 0])
      (fun t ht t' ht' e1 e2 => by
        refine (h.system.injective r r t ht t' ht' ?_).2
        simp only [hp, ellipsePoint] at e1 e2 ⊢
        field_simp at e1 e2
        refine Prod.ext (by linarith) (Prod.ext ?_ rfl)
        simp only
        have : linkSign j * (linkSign j * ρ * s t) = linkSign j * (linkSign j * ρ * s t') := by
          linarith
        rw [mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hε) this])
      (a := x / 4) (b := y / 4) (by linear_combination hxy / 16)
    refine ⟨t, ht, ?_⟩
    simp only [hp, ellipsePoint] at e1 e2
    field_simp at e1 e2
    rw [hp]
    simp only [ellipsePoint, Prod.mk.injEq, and_true]
    refine ⟨by linarith, ?_⟩
    linear_combination (linkSign j / 8) * e2 - (ρ * s t * linkSign j / 2) * hε
  refine ⟨?_, hcov⟩
  ext z
  constructor
  · rintro ⟨t, -, a, ha, b, hb, e, rfl⟩
    set θ := Complex.arg ⟨c t, s t⟩ with hθ
    have hnorm : ‖(⟨c t, s t⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, hcs t, Real.sqrt_one]
    have hc : Real.cos θ = c t := by
      rw [hθ, Complex.cos_arg (fun h0 => by simp [h0] at hnorm), hnorm]
      simp
    have hs' : Real.sin θ = s t := by
      rw [hθ, Complex.sin_arg, hnorm]
      simp
    have hpi := Real.pi_pos
    set x := Int.fract (θ / (2 * Real.pi)) with hx
    have hx' : 2 * Real.pi * x = θ - (⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      rw [hx, Int.fract]
      field_simp
    obtain ⟨e1, e2⟩ := ellipse_eq j ρ x
    rw [hx', Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi, hc, hs'] at e1 e2
    refine ⟨x, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, a * w t / (2 * Real.pi * ρ),
      div_pos (mul_pos ha (hw t)) (by positivity), b * β t, mul_pos hb (hβ t),
      (b * η t + e * w t) / (2 * Real.pi * ρ), ?_⟩
    rw [e1, e2]
    have hne : 2 * Real.pi * ρ ≠ 0 := by positivity
    simp only [hp, hv, hn, smul_add, smul_smul, mul_one]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp only
    · rw [div_mul_cancel₀ _ hne]
    · rw [div_mul_cancel₀ _ hne, add_smul, add_assoc]
  · rintro ⟨x, -, a, ha, b, hb, e, rfl⟩
    obtain ⟨e1, e2⟩ := ellipse_eq j ρ x
    obtain ⟨t, ht, ht'⟩ := hcov (Real.cos (2 * Real.pi * x)) (Real.sin (2 * Real.pi * x))
      (by linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * x))
    obtain ⟨hc, hs'⟩ := ellipsePoint_inj hρ.ne' ((hp t).symm.trans ht')
    have hw' := (hw t).ne'
    have hβ' := (hβ t).ne'
    refine ⟨t, ht, a * (2 * Real.pi * ρ) / w t, div_pos (by positivity) (hw t), b / β t,
      div_pos hb (hβ t), (e * (2 * Real.pi * ρ) - b / β t * η t) / w t, ?_⟩
    rw [e1, e2, ht']
    simp only [hv, hn, hc, hs', smul_add, smul_smul, mul_one]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp only
    · rw [div_mul_cancel₀ _ hw']
    · rw [div_mul_cancel₀ _ hw', div_mul_cancel₀ _ hβ', sub_smul]
      abel

/-- At the last stage there is one curve on each ring. -/
theorem IsStage.ring_unique (h : IsStage γ₀ kind (fun _ => straight)
      (fun j => IsCircleElem (linkSign j) ρ) γ ν) (hρ : 0 < ρ) {r r' : Fin m} {j : Fin 3}
    (hr : kind r = some j) (hr' : kind r' = some j) (X : C) : r' = r := by
  obtain ⟨c, s, hcs, hp, -⟩ := (h.ring r' j hr' 0).ellipse
  obtain ⟨t, ht, ht'⟩ := (h.ring_ellipse hρ hr X).2 c s hcs
  exact (h.system.injective r' r 0 (left_mem_Icc.2 zero_le_one) t ht (hp.trans ht'.symm)).1

/-! ### The deformation -/

variable [MonoidalCategory C] [RightRigidCategory C]

/-- Moves in one slab. -/
theorem IsStage.exists_chain {P : Fin 3 → ℝ → ℝ × ℝ} (h : IsStage γ₀ kind P R γ ν) (j : Fin 3)
    (col : Fin m → C) {S : State} (hS : Relation.ReflTransGen IsMoveStep (P j, R j) S) :
    ∃ (γ' ν' : Fin m → ℝ → ℝ × ℝ × ℝ)
      (h' : IsStage γ₀ kind (Function.update P j S.1) (Function.update R j S.2) γ' ν'),
        (Diagram.ofLoops h.system col).IsDeformableTo (Diagram.ofLoops h'.system col) := by
  induction hS with
  | refl =>
    exact ⟨γ, ν, by simpa using h, Diagram.IsDeformableTo.refl _⟩
  | @tail S S' _ hstep ih =>
    obtain ⟨γ₁, ν₁, h₁, hdef⟩ := ih
    obtain ⟨Q, g, f, hmove, h0, h1⟩ := hstep
    have hmove' : IsMove Q g f (Function.update R j S.2 j) S'.2 := by
      rwa [Function.update_self]
    obtain ⟨γ₂, ν₂, h₂, hdef'⟩ := h₁.exists_step j hmove'
      (by rw [Function.update_self]; exact h0) col
    simp only [Function.update_idem, h1] at h₂ hdef'
    exact ⟨γ₂, ν₂, h₂, hdef.trans hdef'⟩

/-- The last stage. -/
theorem exists_last_stage {P : Fin 3 → ℝ → ℝ × ℝ} (h : IsStage γ₀ kind P R γ ν) {ρ : ℝ}
    (col : Fin m → C) (hmoves : ∀ j, Relation.ReflTransGen IsMoveStep (P j, R j)
      (straight, IsCircleElem (linkSign j) ρ)) :
    ∃ (γ' ν' : Fin m → ℝ → ℝ × ℝ × ℝ)
      (h' : IsStage γ₀ kind (fun _ => straight) (fun j => IsCircleElem (linkSign j) ρ) γ' ν'),
        (Diagram.ofLoops h.system col).IsDeformableTo (Diagram.ofLoops h'.system col) := by
  obtain ⟨γ₁, ν₁, h₁, d₁⟩ := h.exists_chain 0 col (hmoves 0)
  obtain ⟨γ₂, ν₂, h₂, d₂⟩ := h₁.exists_chain 1 col
    (S := (straight, IsCircleElem (linkSign 1) ρ)) (by simpa using hmoves 1)
  obtain ⟨γ₃, ν₃, h₃, d₃⟩ := h₂.exists_chain 2 col
    (S := (straight, IsCircleElem (linkSign 2) ρ)) (by simpa using hmoves 2)
  have e1 : Function.update (Function.update (Function.update P 0 straight) 1 straight) 2 straight =
      fun _ => straight := by
    funext j
    fin_cases j <;> simp
  have e2 : Function.update (Function.update (Function.update R 0 (IsCircleElem (linkSign 0) ρ))
      1 (IsCircleElem (linkSign 1) ρ)) 2 (IsCircleElem (linkSign 2) ρ) =
        fun j => IsCircleElem (linkSign j) ρ := by
    funext j
    fin_cases j <;> simp
  simp only [e1, e2] at h₃ d₃
  exact ⟨γ₃, ν₃, h₃, (d₁.trans d₂).trans d₃⟩

/-- **The closure of three open Hopf links, the last one negative, presents the round circle with
three meridian circles** at angles increasing within one turn, of the senses `1`, `1`, `-1`. -/
theorem exists_isPresentedBy_threeLinks
    {θ : Fin 3 → ℝ} (hθ : StrictMono θ) (hθs : ∀ j k, θ j - θ k < 1) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ (V : C) (A : Fin 3 → C),
      ∃ h : IsLoopSystem (roundMeridians θ linkSign δ) (roundMeridianNormals θ fun _ => 1),
        (Diagram.ofLoops h (Fin.cons V A)).IsPresentedBy (threeLinks V A).closure := by
  obtain ⟨δ₀, hδ₀, hround⟩ := UnknotLoop.exists_isDeformableTo_roundMeridians (C := C)
    (z := circleHeight) (θ := θ) (σ := linkSign) (μ := fun _ => 1) (ρ := fun _ => 1 / 2)
    circleHeight_mem circleHeight_strictMono hθ hθs
    (fun j => by rcases linkSign_cases j with e | e <;> norm_num [e]) (fun _ => one_ne_zero)
    fun _ => by norm_num
  refine ⟨δ₀, hδ₀, fun δ hδ V A => ?_⟩
  have hmoves : ∀ j, ∃ r₀ > (0 : ℝ), ∀ ρ ∈ Ioc 0 r₀, Relation.ReflTransGen IsMoveStep
      (startProfile j, IsRingElem (linkSign j)) (straight, IsCircleElem (linkSign j) ρ) :=
    fun j => exists_reflTransGen_moves (linkSign_cases j)
  choose r₀ hr₀ hmove using hmoves
  obtain ⟨m, γ₀, ν₀, kind, hst, hfig, hsurj⟩ := exists_stage_closure V A
  choose pick hpick using hsurj
  set col : Fin m → C := fun r => stageColour V A (kind r) with hcol
  set r₁ := min (r₀ 0) (min (r₀ 1) (r₀ 2)) with hr₁
  have hr₁pos : 0 < r₁ := lt_min (hr₀ 0) (lt_min (hr₀ 1) (hr₀ 2))
  have hr₁le : ∀ j, r₁ ≤ r₀ j := fun j => by fin_cases j <;> simp [hr₁]
  -- a first run determines the curve of the loop
  obtain ⟨γ₁, ν₁, h₁, -⟩ := exists_last_stage hst col
    fun j => hmove j r₁ ⟨hr₁pos, hr₁le j⟩
  obtain ⟨ε₀, hε₀, hfinal⟩ := hround δ hδ (γ₁ (pick none)) (h₁.isCourse (hpick none))
  set ρ := min r₁ ε₀ with hρ
  have hρpos : 0 < ρ := lt_min hr₁pos hε₀
  obtain ⟨γ₂, ν₂, h₂, hdef⟩ := exists_last_stage hst col
    fun j => hmove j ρ ⟨hρpos, (min_le_left _ _).trans (hr₁le j)⟩
  have hsame : γ₂ (pick none) = γ₁ (pick none) := funext fun s => by
    obtain ⟨-, a₂, b₂⟩ := h₂.loop_straight (hpick none) s
    obtain ⟨-, a₁, b₁⟩ := h₁.loop_straight (hpick none) s
    by_cases ho : IsOuter (γ₀ (pick none) s)
    · rw [a₂ ho, a₁ ho]
    · rw [b₂ ho, b₁ ho]
  obtain ⟨hsys, hto⟩ := hfinal ρ ⟨hρpos, min_le_right _ _⟩ V A
  obtain ⟨E, hE⟩ : ∃ E : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      E.figure = (threeLinks V A).closure.figure := isDrawn_closure_threeLinks V A
  refine ⟨hsys, E, hE, ((Diagram.isDeformableTo_of_figure_eq (hE.trans hfig.symm)).trans
    hdef).trans (hto _ ?_)⟩
  rw [Diagram.figure_ofLoops]
  refine Prod.ext ?_ rfl
  have hloop : (curveFigure (γ₂ (pick none)) (ν₂ (pick none)) 1 V).1 =
      (curveFigure (γ₁ (pick none)) (fun s => UnknotLoop.framing (γ₁ (pick none) s)) 1 V).1 := by
    rw [← hsame]
    exact congrArg Prod.fst (curveFigure_congr_framing fun s _ =>
      (h₂.loop_straight (hpick none) s).1.2)
  have hring : ∀ j, (curveFigure (γ₂ (pick (some j))) (ν₂ (pick (some j))) 1 (A j)).1 =
      (curveFigure (meridianCircle (UnknotLoop.strandPoint (circleHeight j)) (ρ, 0, 0)
        (0, linkSign j * (1 / 2) * ρ, 0)) (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) 1 (A j)).1 :=
    fun j => (h₂.ring_ellipse hρpos (hpick (some j)) (A j)).1
  refine Set.ext fun z => ?_
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨r, hz⟩
    rcases hk : kind r with _ | j
    · obtain rfl := h₂.loop_unique (hpick none) hk
      simp only [hcol, hk] at hz
      rw [show stageColour V A none = V from rfl, hloop] at hz
      exact Or.inl hz
    · obtain rfl := h₂.ring_unique hρpos (hpick (some j)) hk V
      simp only [hcol, hk] at hz
      rw [show stageColour V A (some j) = A j from rfl, hring] at hz
      exact Or.inr ⟨j, hz⟩
  · rintro (hz | ⟨j, hz⟩)
    · refine ⟨pick none, ?_⟩
      simp only [hcol, hpick none]
      rw [show stageColour V A none = V from rfl, hloop]
      exact hz
    · refine ⟨pick (some j), ?_⟩
      simp only [hcol, hpick (some j)]
      rw [show stageColour V A (some j) = A j from rfl, hring]
      exact hz

end RibbonDiagramB.HopfRing

end
