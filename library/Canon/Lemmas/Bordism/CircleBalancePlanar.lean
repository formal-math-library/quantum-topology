/-
The square of the clockwise half twist and the twists of the pair of pants, in the plane.
-/
import Canon.Bordism.CircleCells.PlanarModels

/-!
# The balance of the clockwise half twist in the plane

The square of a clockwise half twist, preceded by the positive twists of collars of the two
legs, is isotopic to the positive twist of a collar of the waist, through diffeomorphisms of the
plane which fix every point near the three boundary circles of the pair of pants.  The isotopy
follows the half twists backwards and turns the plane rigidly in their place.

## Main definitions

* `PlanarBalance.radialTurn c φ`: the turns of the plane about `c` by angles which depend on
  the radius.
* `PlanarBalance.waistTwist Gw`, `PlanarBalance.legsTwist Gl`: the positive twists.

## Main results

* `BordismB.IsPlanarHalfTwist.exists_balance_isotopy`: the isotopy.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace BordismB

namespace PlanarBalance

/-- The plane turned about `c` by the angle `a (1 - φ r)` on the circle of radius `r`. -/
def radialTurn (c : ℂ) (φ : ℝ → ℝ) (p : ℝ × ℂ) : ℂ :=
  c + Complex.exp ((p.1 * (1 - φ ‖p.2 - c‖) : ℝ) * Complex.I) * (p.2 - c)

/-- A radial turn preserves the distance to its centre. -/
theorem norm_radialTurn_sub (c : ℂ) (φ : ℝ → ℝ) (a : ℝ) (z : ℂ) :
    ‖radialTurn c φ (a, z) - c‖ = ‖z - c‖ := by
  rw [radialTurn, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The opposite radial turn undoes a radial turn. -/
theorem radialTurn_neg (c : ℂ) (φ : ℝ → ℝ) (a : ℝ) (z : ℂ) :
    radialTurn c φ (-a, radialTurn c φ (a, z)) = z := by
  conv_lhs => rw [radialTurn]
  simp only [norm_radialTurn_sub]
  rw [radialTurn, add_sub_cancel_left, ← mul_assoc, ← Complex.exp_add, ← add_mul,
    ← Complex.ofReal_add, show -a * (1 - φ ‖z - c‖) + a * (1 - φ ‖z - c‖) = 0 by ring,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, add_sub_cancel]

/-- A radial turn fixes the circles on which `φ` is `1`. -/
theorem radialTurn_of_one {c : ℂ} {φ : ℝ → ℝ} {z : ℂ} (h : φ ‖z - c‖ = 1) (a : ℝ) :
    radialTurn c φ (a, z) = z := by
  simp [radialTurn, h]

/-- A full negative turn turns by `2π φ`. -/
theorem radialTurn_neg_two_pi (c : ℂ) (φ : ℝ → ℝ) (z : ℂ) :
    radialTurn c φ (-(2 * Real.pi), z) =
      c + (Circle.exp (2 * Real.pi * φ ‖z - c‖) : ℂ) * (z - c) := by
  have e : Circle.exp (-(2 * Real.pi) * (1 - φ ‖z - c‖)) =
      Circle.exp (2 * Real.pi * φ ‖z - c‖) := by
    rw [show 2 * Real.pi * φ ‖z - c‖ =
        -(2 * Real.pi) * (1 - φ ‖z - c‖) + 2 * Real.pi by ring, Circle.exp_add,
      Circle.exp_two_pi, mul_one]
  rw [← e, Circle.coe_exp]
  rfl

/-- A radial turn by a smooth function which is constant near the centre is smooth. -/
theorem contDiff_radialTurn (c : ℂ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {k a : ℝ} (ha : 0 < a)
    (h0 : ∀ r ≤ a, φ r = k) : ContDiff ℝ ∞ (radialTurn c φ) := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => φ ‖z - c‖ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z - c = 0
    · refine (contDiffAt_const (c := k)).congr_of_eventuallyEq ?_
      have : Tendsto (fun w : ℂ => ‖w - c‖) (𝓝 z) (𝓝 0) := by
        simpa [hz] using (show Continuous fun w : ℂ => ‖w - c‖ by fun_prop).tendsto z
      filter_upwards [this.eventually (Iio_mem_nhds ha)] with w hw
      exact h0 _ (le_of_lt hw)
    · exact hφ.contDiffAt.comp z
        ((contDiffAt_norm ℝ hz).comp z (contDiffAt_id.sub contDiffAt_const))
  have ha' : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.1 * (1 - φ ‖p.2 - c‖) :=
    contDiff_fst.mul (contDiff_const.sub (hn.comp contDiff_snd))
  exact contDiff_const.add ((Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp ha').mul contDiff_const)).mul
      (contDiff_snd.sub contDiff_const))

/-- The positive twist of the waist, with the profile `Gw` of the radius. -/
def waistTwist (Gw : ℝ → ℝ) (z : ℂ) : ℂ := radialTurn 0 Gw (-(2 * Real.pi), z)

/-- The positive twists of the two legs, with the profile `Gl` of the distance to the centre. -/
def legsTwist (Gl : ℝ → ℝ) (z : ℂ) : ℂ :=
  radialTurn (-1 / 4) Gl (-(2 * Real.pi), radialTurn (1 / 4) Gl (-(2 * Real.pi), z))

/-- The centres of the legs lie at distance `1 / 4` from the origin. -/
theorem norm_centre {c : ℂ} (hc : c = -1 / 4 ∨ c = 1 / 4) : ‖c‖ = 1 / 4 := by
  rcases hc with rfl | rfl <;> norm_num

/-- A point near one leg is far from the other. -/
theorem le_norm_sub_neg_centre {c z : ℂ} (hc : c = -1 / 4 ∨ c = 1 / 4) (hz : ‖z - c‖ ≤ 1 / 8) :
    1 / 8 ≤ ‖z - -c‖ := by
  have h := norm_sub_norm_le (2 * c) (-(z - c))
  rw [show 2 * c - -(z - c) = z - -c by ring, norm_neg, norm_mul, norm_centre hc,
    Complex.norm_ofNat] at h
  linarith

/-- A point outside the circle of radius `1 / 2` is far from both legs. -/
theorem le_norm_sub_centre {c z : ℂ} (hc : c = -1 / 4 ∨ c = 1 / 4) (hz : 1 / 2 ≤ ‖z‖) :
    1 / 8 ≤ ‖z - c‖ := by
  have h := norm_sub_norm_le z c
  rw [norm_centre hc] at h
  linarith

end PlanarBalance

open PlanarBalance

/-- **The balance in the plane**: the twists of the legs followed by the square of a clockwise
half twist are joined to the twist of the waist by an isotopy which fixes every point outside
the circle of radius `b` and every point within distance `a` of a centre of a leg. -/
theorem IsPlanarHalfTwist.exists_balance_isotopy {h : ℂ → ℂ} (hh : IsPlanarHalfTwist (-1) h)
    {Gw Gl : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 8) (hb : 1 / 2 ≤ b)
    (hGw : ContDiff ℝ ∞ Gw) (hw0 : ∀ r ≤ 1 / 2, Gw r = 0) (hw1 : ∀ r, b ≤ r → Gw r = 1)
    (hGl : ContDiff ℝ ∞ Gl) (hl0 : ∀ r ≤ a, Gl r = 0) (hl1 : ∀ r, 1 / 8 ≤ r → Gl r = 1) :
    ∃ K K' : ℝ × ℂ → ℂ, ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ K' ∧
      (∀ s z, K' (s, K (s, z)) = z ∧ K (s, K' (s, z)) = z) ∧
      (∀ z, K (0, z) = h (h (legsTwist Gl z))) ∧ (∀ z, K (1, z) = waistTwist Gw z) ∧
      ∀ s z, (b ≤ ‖z‖ ∨ ‖z - -1 / 4‖ ≤ a ∨ ‖z - 1 / 4‖ ≤ a) → K (s, z) = z := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hd⟩ := hh
  have hb' : h = fun z => Φ (1, z) := funext fun z => (h1 z).symm
  let ρ₀ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s)
  let ρ₁ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1)
  -- the two half twists one after the other, and their inverse
  let F : ℝ × ℂ → ℂ := fun p => Φ (ρ₁ p.1, Φ (ρ₀ p.1, p.2))
  let F' : ℝ × ℂ → ℂ := fun p => Ψ (ρ₀ p.1, Ψ (ρ₁ p.1, p.2))
  -- the turns which replace them
  let θ : ℝ → ℝ := fun s => Real.pi * (ρ₀ s + ρ₁ s)
  let W := radialTurn 0 Gw
  let Ll := radialTurn (-1 / 4) Gl
  let Lr := radialTurn (1 / 4) Gl
  let E : ℝ × ℂ → ℂ := fun p => W (-θ p.1, Ll (θ p.1, Lr (θ p.1, p.2)))
  let E' : ℝ × ℂ → ℂ := fun p => Lr (-θ p.1, Ll (-θ p.1, W (θ p.1, p.2)))
  let T : ℂ → ℂ := legsTwist Gl
  let T' : ℂ → ℂ := fun z =>
    Lr (2 * Real.pi, Ll (2 * Real.pi, z))
  have undo : ∀ (c : ℂ) φ s z, radialTurn c φ (s, radialTurn c φ (-s, z)) = z := fun c φ s z => by
    simpa using radialTurn_neg c φ (-s) z
  have hE' : ∀ s z, E' (s, E (s, z)) = z := fun s z => by
    simp only [E, E', W, Ll, Lr, undo, radialTurn_neg]
  have hE : ∀ s z, E (s, E' (s, z)) = z := fun s z => by
    simp only [E, E', W, Ll, Lr, undo, radialTurn_neg]
  have hT' : ∀ z, T' (T z) = z ∧ T (T' z) = z := fun z => by
    constructor <;> simp only [T, T', Ll, Lr, legsTwist, undo, radialTurn_neg]
  have hF : ∀ s z, F' (s, F (s, z)) = z ∧ F (s, F' (s, z)) = z := fun s z => by
    constructor <;> simp only [F, F', (hinv _ _).1, (hinv _ _).2]
  have hF1 : ∀ z, F (1, z) = h (h z) := fun z => by
    simp only [F, ρ₀, ρ₁, hb',
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 by norm_num),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 - 1 by norm_num)]
  have hθ1 : θ 1 = 2 * Real.pi := by
    simp only [θ, ρ₀, ρ₁,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 by norm_num),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 - 1 by norm_num)]
    ring
  have hexp : ∀ s : ℝ, Complex.exp ((s : ℝ) * Complex.I) * Complex.exp ((-s : ℝ) * Complex.I) = 1 :=
    fun s => by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero,
        zero_mul, Complex.exp_zero]
  have far : ∀ (c : ℂ) (s : ℝ) z, 1 / 8 ≤ ‖z - c‖ → radialTurn c Gl (s, z) = z :=
    fun c s z hz => radialTurn_of_one (hl1 _ hz) s
  -- near a leg both motions carry the disc by a translation
  have hdisc : ∀ (s : ℝ) (v : ℂ), ‖v‖ ≤ a →
      E (s, -1 / 4 + v) = F (s, -1 / 4 + v) ∧ E (s, 1 / 4 + v) = F (s, 1 / 4 + v) := by
    intro s v hv
    have hv8 : ‖v‖ ≤ 1 / 8 := hv.trans ha'
    have hE : ∀ c : ℂ, c = -1 / 4 ∨ c = 1 / 4 →
        E (s, c + v) = Complex.exp ((-θ s : ℝ) * Complex.I) * c + v := fun c hc => by
      have hv' : ‖c + Complex.exp ((θ s : ℝ) * Complex.I) * v - c‖ ≤ 1 / 8 := by
        rwa [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hrot : radialTurn c Gl (θ s, c + v) = c + Complex.exp ((θ s : ℝ) * Complex.I) * v := by
        simp [radialTurn, hl0 _ hv]
      have hin : ‖c + Complex.exp ((θ s : ℝ) * Complex.I) * v‖ ≤ 1 / 2 := by
        have := norm_add_le c (Complex.exp ((θ s : ℝ) * Complex.I) * v)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_centre hc] at this
        linarith
      have hW : W (-θ s, c + Complex.exp ((θ s : ℝ) * Complex.I) * v) =
          Complex.exp ((-θ s : ℝ) * Complex.I) * c + v := by
        have e := hw0 _ hin
        simp only [W, radialTurn, sub_zero, e, mul_one, zero_add]
        rw [mul_add, ← mul_assoc, mul_comm (Complex.exp _) (Complex.exp ((θ s : ℝ) * _)),
          hexp, one_mul]
      rcases hc with rfl | rfl
      · change W (-θ s, Ll (θ s, Lr (θ s, -1 / 4 + v))) = _
        have h' := le_norm_sub_neg_centre (Or.inl rfl)
          (show ‖-1 / 4 + v - -1 / 4‖ ≤ 1 / 8 by rwa [add_sub_cancel_left])
        rw [show (-(-1 / 4) : ℂ) = 1 / 4 by ring] at h'
        simp only [Ll, Lr, far _ _ _ h', hrot, hW]
      · change W (-θ s, Ll (θ s, Lr (θ s, 1 / 4 + v))) = _
        have h' := le_norm_sub_neg_centre (Or.inr rfl) hv'
        rw [show (-(1 / 4) : ℂ) = -1 / 4 by ring] at h'
        simp only [Lr, hrot, Ll, far _ _ _ h', hW]
    rw [hE _ (Or.inl rfl), hE _ (Or.inr rfl)]
    by_cases hs : s ≤ 1 / 2
    · have e : ρ₁ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [F, e, h0, (hd (ρ₀ s) v hv8).1, (hd (ρ₀ s) v hv8).2, θ, add_zero]
      push_cast
      constructor <;> ring_nf
    · have e : ρ₀ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have e1 : Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * ((1 : ℝ) : ℂ) * Complex.I) = -1 := by
        rw [show ((-1 : ℝ) : ℂ) * Real.pi * ((1 : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      simp only [F, e, (hd 1 v hv8).1, (hd 1 v hv8).2, e1, θ]
      rw [show -(-1 / 4 : ℂ) + v = 1 / 4 + v by ring, (hd (ρ₁ s) v hv8).1, (hd (ρ₁ s) v hv8).2]
      have e' : Complex.exp ((-(Real.pi * (1 + ρ₁ s)) : ℝ) * Complex.I) =
          -Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * (ρ₁ s) * Complex.I) := by
        rw [show ((-(Real.pi * (1 + ρ₁ s)) : ℝ) : ℂ) * Complex.I =
            ((-1 : ℝ) : ℂ) * Real.pi * (ρ₁ s) * Complex.I - Real.pi * Complex.I by
          push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
      rw [e']
      constructor <;> ring
  have hsame : ∀ s z, (b ≤ ‖z‖ ∨ ‖z - -1 / 4‖ ≤ a ∨ ‖z - 1 / 4‖ ≤ a) → E (s, z) = F (s, z) := by
    rintro s z (hz | hz | hz)
    · have hz' : 1 / 2 ≤ ‖z‖ := hb.trans hz
      simp only [E, F, Ll, Lr, far _ _ _ (le_norm_sub_centre (Or.inr rfl) hz'),
        far _ _ _ (le_norm_sub_centre (Or.inl rfl) hz'), hfix _ z hz']
      exact radialTurn_of_one (by rw [sub_zero]; exact hw1 _ hz) _
    · simpa using (hdisc s (z - -1 / 4) hz).1
    · simpa using (hdisc s (z - 1 / 4) hz).2
  -- the twist of the legs preserves the outside and the small discs
  have hTmem : ∀ z, (b ≤ ‖z‖ ∨ ‖z - -1 / 4‖ ≤ a ∨ ‖z - 1 / 4‖ ≤ a) → T z = z := by
    rintro z (hz | hz | hz)
    · have hz' : 1 / 2 ≤ ‖z‖ := hb.trans hz
      simp only [T, legsTwist, far _ _ _ (le_norm_sub_centre (Or.inr rfl) hz'),
        far _ _ _ (le_norm_sub_centre (Or.inl rfl) hz')]
    · have h' := le_norm_sub_neg_centre (Or.inl rfl) (hz.trans ha')
      rw [show (-(-1 / 4) : ℂ) = 1 / 4 by ring] at h'
      simp only [T, legsTwist, far _ _ _ h', radialTurn_neg_two_pi, hl0 _ hz, mul_zero,
        Circle.exp_zero, Circle.coe_one, one_mul, add_sub_cancel]
    · have h' := le_norm_sub_neg_centre (Or.inr rfl) (hz.trans ha')
      rw [show (-(1 / 4) : ℂ) = -1 / 4 by ring] at h'
      simp only [T, legsTwist, radialTurn_neg_two_pi (1 / 4), hl0 _ hz, mul_zero,
        Circle.exp_zero, Circle.coe_one, one_mul, add_sub_cancel, far _ _ _ h']
  have hρ : ContDiff ℝ ∞ ρ₀ ∧ ContDiff ℝ ∞ ρ₁ :=
    ⟨Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id),
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)⟩
  have hθ : ContDiff ℝ ∞ fun p : ℝ × ℂ => θ p.1 :=
    (contDiff_const.mul (hρ.1.add hρ.2)).comp contDiff_fst
  have hWc : ContDiff ℝ ∞ W := contDiff_radialTurn 0 hGw (show (0 : ℝ) < 1 / 2 by norm_num) hw0
  have hL : ∀ c, ContDiff ℝ ∞ (radialTurn c Gl) := fun c => contDiff_radialTurn c hGl ha hl0
  have hT : ContDiff ℝ ∞ T := (hL _).comp (contDiff_const.prodMk
    ((hL _).comp (contDiff_const.prodMk contDiff_id)))
  have hTi : ContDiff ℝ ∞ T' := (hL _).comp (contDiff_const.prodMk
    ((hL _).comp (contDiff_const.prodMk contDiff_id)))
  have hhc : ContDiff ℝ ∞ h := hb' ▸ hΦ.comp (contDiff_const.prodMk contDiff_id)
  let h' : ℂ → ℂ := fun z => Ψ (1, z)
  have hh' : ∀ z, h' (h z) = z ∧ h (h' z) = z := fun z => by
    rw [hb']; exact hinv 1 z
  have hhc' : ContDiff ℝ ∞ h' := hΨ.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun p => h (h (F' (p.1, E (p.1, T p.2)))),
    fun p => T' (E' (p.1, F (p.1, h' (h' p.2)))), ?_, ?_, fun s z => ⟨?_, ?_⟩, fun z => ?_,
    fun z => ?_, fun s z hz => ?_⟩
  · have hEc : ContDiff ℝ ∞ fun p : ℝ × ℂ => E (p.1, T p.2) := hWc.comp (hθ.neg.prodMk
      ((hL _).comp (hθ.prodMk ((hL _).comp (hθ.prodMk (hT.comp contDiff_snd))))))
    exact hhc.comp (hhc.comp (hΨ.comp ((hρ.1.comp contDiff_fst).prodMk
      (hΨ.comp ((hρ.2.comp contDiff_fst).prodMk hEc)))))
  · have hFc : ContDiff ℝ ∞ fun p : ℝ × ℂ => F (p.1, h' (h' p.2)) :=
      hΦ.comp ((hρ.2.comp contDiff_fst).prodMk (hΦ.comp ((hρ.1.comp contDiff_fst).prodMk
        (hhc'.comp (hhc'.comp contDiff_snd)))))
    exact hTi.comp ((hL _).comp (hθ.neg.prodMk ((hL _).comp (hθ.neg.prodMk
      (hWc.comp (hθ.prodMk hFc))))))
  · simp only [(hh' _).1, (hF _ _).2, hE', (hT' _).1]
  · simp only [(hh' _).2, (hF _ _).1, hE, (hT' _).2]
  · have e : θ 0 = 0 ∧ ρ₀ 0 = 0 ∧ ρ₁ 0 = 0 := by
      simp [θ, ρ₀, ρ₁, Real.smoothTransition.zero_of_nonpos]
    have hW0 : ∀ (c : ℂ) (φ : ℝ → ℝ) w, radialTurn c φ (0, w) = w := by simp [radialTurn]
    have hΨ0 : ∀ w, Ψ (0, w) = w := fun w => by simpa [h0] using (hinv 0 w).1
    simp only [F', E, W, Ll, Lr, e.1, e.2.1, e.2.2, neg_zero, hW0, hΨ0, T]
  · have hL1 : Ll (θ 1, Lr (θ 1, T z)) = z := by
      -- the turns of the legs commute: each is the identity where the other moves
      have hcomm : ∀ w, Ll (θ 1, Lr (θ 1, w)) = Lr (θ 1, Ll (θ 1, w)) := fun w => by
        by_cases hw : ‖w - 1 / 4‖ ≤ 1 / 8
        · have h1 := le_norm_sub_neg_centre (Or.inr rfl) hw
          have h2 := le_norm_sub_neg_centre (Or.inr rfl)
            (show ‖Lr (θ 1, w) - 1 / 4‖ ≤ 1 / 8 by rw [norm_radialTurn_sub]; exact hw)
          rw [show (-(1 / 4) : ℂ) = -1 / 4 by ring] at h1 h2
          simp only [Ll, far _ _ _ h1, far _ _ _ h2]
        · have h1 : ∀ u, 1 / 8 ≤ ‖u - 1 / 4‖ → Lr (θ 1, u) = u := fun u hu => far _ _ _ hu
          rw [h1 w (le_of_not_ge hw), h1]
          by_contra hlt
          have h2 := le_norm_sub_neg_centre (Or.inr rfl) (le_of_not_ge hlt)
          rw [show (-(1 / 4) : ℂ) = -1 / 4 by ring] at h2
          have h3 : 1 / 8 ≤ ‖w - -1 / 4‖ := by rwa [norm_radialTurn_sub] at h2
          simp only [Ll, far _ _ _ h3] at hlt
          exact hw (le_of_not_ge hlt)
      rw [hcomm]
      simp only [T, legsTwist, Ll, Lr, hθ1, undo]
    simp only [← hF1, (hF _ _).2, E, hL1]
    simp only [W, hθ1, waistTwist]
  · change h (h (F' (s, E (s, T z)))) = z
    rw [hTmem z hz]
    have := hsame s z hz
    simp only [this, (hF _ _).1]
    exact (hF1 z).symm.trans ((hsame 1 z hz).symm.trans (by
      simp only [E, hθ1]
      rcases hz with hz | hz | hz
      · have hz' : 1 / 2 ≤ ‖z‖ := hb.trans hz
        simp only [Ll, Lr, far _ _ _ (le_norm_sub_centre (Or.inr rfl) hz'),
          far _ _ _ (le_norm_sub_centre (Or.inl rfl) hz')]
        exact radialTurn_of_one (by rw [sub_zero]; exact hw1 _ hz) _
      all_goals
        have hrot : ∀ c : ℂ, ‖z - c‖ ≤ a →
            radialTurn c Gl (2 * Real.pi, z) = z := fun c hc => by
          simp [radialTurn, hl0 _ hc, Complex.exp_two_pi_mul_I]
      · have h' := le_norm_sub_neg_centre (Or.inl rfl) (hz.trans ha')
        rw [show (-(-1 / 4) : ℂ) = 1 / 4 by ring] at h'
        simp only [Ll, Lr, far _ _ _ h', hrot _ hz, W, radialTurn_neg_two_pi, sub_zero, zero_add]
        have hin : ‖z‖ ≤ 1 / 2 := by
          have := norm_add_le (-1 / 4 : ℂ) (z - -1 / 4)
          rw [add_sub_cancel, norm_centre (Or.inl rfl)] at this
          linarith
        simp [hw0 _ hin]
      · have h' := le_norm_sub_neg_centre (Or.inr rfl) (hz.trans ha')
        rw [show (-(1 / 4) : ℂ) = -1 / 4 by ring] at h'
        simp only [Ll, Lr, hrot _ hz, far _ _ _ h', W, radialTurn_neg_two_pi, sub_zero, zero_add]
        have hin : ‖z‖ ≤ 1 / 2 := by
          have := norm_add_le (1 / 4 : ℂ) (z - 1 / 4)
          rw [add_sub_cancel, norm_centre (Or.inr rfl)] at this
          linarith
        simp [hw0 _ hin]))

end BordismB
