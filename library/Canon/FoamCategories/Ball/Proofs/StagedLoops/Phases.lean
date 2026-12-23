/-
The loop of swings as a carried step.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Sweep

/-!
# The phases of the loop

The loop raises the arc, sweeps it over the rest, lowers it through the far side, sweeps it back
under the rest and raises it again.  The raisings and the lowering are regular, and the two
sweeps are carried, so the loop is carried between places on the rest.

## Main results

* `FloerLinks.Sweep.IsSweepRest.isCarriedBetween_loop`: **the loop.**
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks.SphereLoops
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {α P : Type*}

/-- **Families that agree between two times** have the same piece there. -/
theorem alongTo_congr_of_eqOn {Q Q' : ℝ → Link (𝓡 3) Space n} (hQ : Link.IsLinkFamily Q)
    (hQ' : Link.IsLinkFamily Q') {x y : ℝ} (hxy : x ≤ y) (he : ∀ t ∈ Icc x y, Q t = Q' t)
    {L L' : Link (𝓡 3) Space n} (hx : Q x = L) (hy : Q y = L') (hx' : Q' x = L)
    (hy' : Q' y = L') :
    Link.Isotopy.alongTo hQ hx hy = Link.Isotopy.alongTo hQ' hx' hy' := by
  refine Link.Isotopy.eq_of_toFun_eq (funext fun t => he _ ?_)
  obtain ⟨h0, h1⟩ := Link.Isotopy.profile_mem_Icc t
  simp only [smul_eq_mul, mem_Icc]
  constructor <;> nlinarith

/-- A piece of a family that is a path of positions between two times is carried if the straight
piece between its ends is. -/
theorem IsCarriedBetween.of_path {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {QV : V → Link (𝓡 3) Space n} {hQV : Link.IsLinkFamily QV} {Q : ℝ → Link (𝓡 3) Space n}
    (hQ : Link.IsLinkFamily Q) {w : ℝ → V} (hw : ContDiff ℝ ∞ w) {v v' : V} {x y : ℝ}
    (hv : w x = v) (hv' : w y = v') (hxy : x ≤ y) (he : ∀ t ∈ Icc x y, Q t = QV (w t))
    {A : α → Fin n × ℝ} {T : P → Fin n × ℝ}
    (h : IsCarriedBetween N k
      (Link.Isotopy.alongTo hQV (rfl : QV v = QV v) (rfl : QV v' = QV v')) A A T T) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      A A T T := by
  subst hv hv'
  have ex := he x (left_mem_Icc.2 hxy)
  have ey := he y (right_mem_Icc.2 hxy)
  suffices key : ∀ (L L' : Link (𝓡 3) Space n) (hx : Q x = L) (hy : Q y = L')
      (gx : QV (w x) = L) (gy : QV (w y) = L'),
      IsCarriedBetween N k (Link.Isotopy.alongTo hQ hx hy) A A T T from
    key _ _ rfl rfl ex.symm ey.symm
  intro L L' hx hy gx gy
  subst gx gy
  rw [alongTo_congr_of_eqOn hQ (Link.IsLinkFamily.comp hQV hw) hxy he hx hy rfl rfl]
  exact fun _ _ _ _ _ _ ha hb => (h ha hb).of_isIsotopic (isIsotopic_alongTo_comp hQV hw rfl rfl)

namespace IsSweepRest

variable {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ : ℝ}
  (h : IsSweepRest L M i a b ρ c θ₁ θ₂)

include h

variable [Finite P] {A : α → Fin n × ℝ}
  (hstep : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 →
      ∀ {Q : ℝ → Link (𝓡 3) Space n} (hQ : Link.IsLinkFamily Q),
      (∀ t j θ, Q t j θ = sweptCurve M i ρ σ (sideLine c σ t) j θ) →
      ∀ {T : P → Fin n × ℝ}, IsRestPlaces M i a b A T → ∀ t₀,
      (t₀ = M i θ₁ 0 ∨ t₀ = M i θ₂ 0 ∨ ∃ j θ, OffArc i a b j θ ∧
        (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) ∧ level M c σ j θ = t₀) →
      (∀ p, level M c σ (T p).1 (T p).2 ≠ t₀) →
      ∃ δ > 0, ∀ t t', t₀ - δ < t → t < t₀ → t₀ < t' → t' < t₀ + δ →
        IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q t = Q t) (rfl : Q t' = Q t'))
          A A T T)

include hstep

/-- **The loop of swings** is carried between places on the rest. -/
theorem isCarriedBetween_loop (hN : 2 ≤ N) {Q : ℝ → Link (𝓡 3) Space n}
    (hQ : Link.IsLinkFamily Q)
    (hQeq : ∀ t j θ, Q t j θ = sweptCurve M i ρ (loopIm t) (fun _ => loopRe t) j θ)
    {T : P → Fin n × ℝ} (hAT : IsRestPlaces M i a b A T) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q 0 = Q 0) (rfl : Q 1 = Q 1))
      A A T T := by
  have hgap : ∀ {r : ℝ}, |r| = 1 → ∀ p, restGap M (fun _ => r) (T p).1 (T p).2 ≠ 0 :=
    fun {r} hr p e => by
      have h1 := h.abs_coord_le_one (hAT.2 p).1 1
      rw [restGap, sub_eq_zero] at e
      rw [e, abs_mul, hr] at h1
      norm_num at h1
  have hconst : ∀ {r : ℝ}, |r| = 1 → IsRegularSweep M i a b θ₁ θ₂ fun _ => r := fun {r} hr =>
    h.isRegularSweep_of_far contDiff_const fun z _ => by rw [hr]; norm_num
  -- the regular phases
  have hflat : ∀ {x y : ℝ}, x ≤ y → (∀ u ∈ Icc x y, |loopRe u| = 1) → IsCarriedBetween N k
      (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)) A A T T := fun hxy hre =>
    h.isCarriedBetween_stretch hN hQ hxy hQeq (fun u hu => hconst (hre u hu)) hAT
      fun u hu => hgap (hre u hu)
  -- the swept phases
  have hswept : ∀ {σ x y : ℝ}, σ = 1 ∨ σ = -1 → x ≤ y → loopRe x = σ → loopRe y = -σ →
      (∀ u ∈ Icc x y, loopIm u = σ) → IsCarriedBetween N k
      (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y)) A A T T := by
    intro σ x y hσ hxy hx hy him
    obtain ⟨QV, hQV, hQVeq⟩ := h.exists_sweptFamily (V := ℝ × ℝ)
      (r := fun v z => v.1 + v.2 * z) (s := fun _ => σ) (by fun_prop) contDiff_const
      fun v z => one_le_norm_of_side hσ _
    have hw : ContDiff ℝ ∞ fun t => (loopRe t, (0 : ℝ)) :=
      (Complex.reCLM.contDiff.comp contDiff_swingLoop).prodMk contDiff_const
    refine (h.isCarriedBetween_side  hN hσ hQV hQVeq
      (fun hQ' => hstep hσ hQ') hAT).of_path hQ hw (by rw [hx]) (by rw [hy]) hxy fun t ht => ?_
    refine Link.ext fun j θ => ?_
    rw [hQeq, hQVeq, him t ht]
    simp
  have hsteps : ∀ {u : ℝ}, |loopRe u| = 1 → ∃ (b' : SameLink.Drawing (Q u))
      (m : α → Fin b'.diagram.numCrossings) (π : P → b'.diagram.Piece),
      IsPlacedAt b' m π A T := fun {u} hu =>
    exists_drawing_isPlacedAt (h.exists_projection (hQeq u) (hconst hu))
      (fun e => h.isDouble_swept (hQeq u) (hAT.1 e).1 (hAT.1 e).2)
      fun p => h.not_isDouble_swept (hQeq u) (hAT.2 p).1 (hAT.2 p).2 (hgap hu p)
  have h13 : |loopRe (1 / 3)| = 1 := by rw [loopRe_of_mem ⟨le_rfl, by norm_num⟩]; norm_num
  have h23 : |loopRe (2 / 3)| = 1 := by rw [loopRe_of_mem ⟨by norm_num, le_rfl⟩]; norm_num
  have h16 : |loopRe (1 / 6)| = 1 := by rw [loopRe_of_le le_rfl, abs_one]
  have h56 : |loopRe (5 / 6)| = 1 := by rw [loopRe_of_ge le_rfl, abs_one]
  refine ((((hflat (x := 0) (y := 1 / 6) (by norm_num)
    (fun u hu => by rw [loopRe_of_le hu.2, abs_one])).alongTo_trans hQ
      (hswept (σ := 1) (x := 1 / 6) (y := 1 / 3) (.inl rfl) (by norm_num) (loopRe_of_le le_rfl)
        (loopRe_of_mem ⟨le_rfl, by norm_num⟩)
        fun u hu => loopIm_of_mem ⟨by linarith [hu.1], hu.2⟩) (hsteps h16)).alongTo_trans hQ
      (hflat (x := 1 / 3) (y := 2 / 3) (by norm_num)
        fun u hu => by rw [loopRe_of_mem hu]; norm_num) (hsteps h13)).alongTo_trans hQ
      (hswept (σ := -1) (x := 2 / 3) (y := 5 / 6) (.inr rfl) (by norm_num)
        (loopRe_of_mem ⟨by norm_num, le_rfl⟩) (by rw [loopRe_of_ge le_rfl, neg_neg])
        fun u hu => loopIm_of_mem' ⟨hu.1, by linarith [hu.2]⟩) (hsteps h23)).alongTo_trans hQ
      (hflat (x := 5 / 6) (y := 1) (by norm_num)
        fun u hu => by rw [loopRe_of_ge hu.1, abs_one]) (hsteps h56)

end IsSweepRest

end FloerLinks.Sweep
