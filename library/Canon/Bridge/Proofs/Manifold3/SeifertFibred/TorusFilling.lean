/-
A fibre coordinate on the boundary of a fibred solid torus is linear up to a homeomorphism of it.
-/
import Canon.Lemmas.Topology.CircleFamily
import Canon.Lemmas.Topology.SolidTorusIsotopy
import Canon.Lemmas.Topology.TorusExponential

/-!
# Linear fibre coordinates on fibred solid tori

On the boundary torus the orbits of `θ • (z, w) = (θ ^ p z, θ ^ q w)` are the levels of
`z ^ q w ^ (-p)`. A coordinate along the orbits, that is a map to the circle injective on each
orbit, is isotopic among such maps to a monomial `z ^ a w ^ b` with `a p + b q = ± 1`, and the
isotopy extends to the solid torus.

## Main result

* `Manifold3.exists_linear_fibreCoordinate`
-/

open Set Function Metric Topology SolidTorusExtension Real

noncomputable section

namespace Manifold3

/-- A lift `t ↦ t + G t` of an injective map of the circle, with `G` periodic, becomes a bijective
one for every multiple `s G`, `0 ≤ s ≤ 1`. -/
theorem bijective_mul_exp_of_injective {G : Circle → ℝ} (hG : Continuous G)
    (hinj : Injective fun v : Circle => v * Circle.exp (G v)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Bijective fun v : Circle => v * Circle.exp (s * G v) := by
  set L : ℝ → ℝ := fun t => t + G (Circle.exp t) with hL
  have hLc : Continuous L := continuous_id.add (hG.comp Circle.exp.continuous)
  have hLp : ∀ t, L (t + 2 * π) = L t + 2 * π := fun t => by
    simp only [hL, Circle.exp_add_two_pi]
    ring
  have hLe : ∀ t, Circle.exp (L t) = Circle.exp t * Circle.exp (G (Circle.exp t)) := fun t => by
    rw [hL, Circle.exp_add]
  have hLm : StrictMono L := Circle.strictMono_of_injective hLc hLp fun x y h => by
    rw [hLe, hLe] at h
    exact hinj h
  set K : ℝ → ℝ := fun t => t + s * G (Circle.exp t) with hK
  have hKc : Continuous K := continuous_id.add (continuous_const.mul
    (hG.comp Circle.exp.continuous))
  have hKe : ∀ t, Circle.exp (K t) = Circle.exp t * Circle.exp (s * G (Circle.exp t)) :=
    fun t => by rw [hK, Circle.exp_add]
  have hKm : StrictMono K := fun x y hxy => by
    have h : L x < L y := hLm hxy
    simp only [hL] at h
    simp only [hK]
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · simpa [← h0] using hxy
    · nlinarith [mul_lt_mul_of_pos_left h h0, mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 hs.2)]
  have hKp : ∀ t, ∀ m : ℤ, K (t + m * (2 * π)) = K t + m * (2 * π) := fun t m => by
    have h : Periodic (fun t => K t - t) (2 * π) := fun t => by
      simp only [hK, Circle.exp_add_two_pi]
      ring
    have := h.int_mul m t
    linarith
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Circle)).exists_bound_of_continuousOn
    (continuous_const.mul hG : Continuous fun v => s * G v).continuousOn
  refine ⟨fun v w h => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := Circle.exp_surjective v
    obtain ⟨x', rfl⟩ := Circle.exp_surjective w
    simp only [← hKe] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    rw [← hKp] at hm
    rw [hKm.injective hm, Circle.exp_eq_exp]
    exact ⟨m, rfl⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective y
    have hb : ∀ x, |s * G (Circle.exp x)| ≤ C := fun x => hC _ trivial
    have h1 : K (t - C) ≤ t := by
      simp only [hK]; linarith [(abs_le.1 (hb (t - C))).2]
    have h2 : t ≤ K (t + C) := by
      simp only [hK]; linarith [(abs_le.1 (hb (t + C))).1]
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (by linarith [(abs_nonneg _).trans (hb 0)] : t - C ≤ t + C) hKc.continuousOn ⟨h1, h2⟩
    exact ⟨Circle.exp x, by simp only [← hKe, hx]⟩

/-- **A fibre coordinate on the boundary of a fibred solid torus becomes linear** after a
homeomorphism of the solid torus that keeps every fibre of the boundary. -/
theorem exists_linear_fibreCoordinate {p : ℤ} {q : ℕ}
    (g : C(Circle × Circle, Circle))
    (hinj : ∀ x : Circle × Circle,
      Injective fun θ : Circle => g (θ ^ p * x.1, θ ^ q * x.2)) :
    ∃ (a b : ℤ) (σ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      (a * p + b * q = 1 ∨ a * p + b * q = -1) ∧ (∀ x, ‖((σ x).1 : ℂ)‖ = ‖(x.1 : ℂ)‖) ∧
      ∀ z w : Circle, ∃ z' w' : Circle, σ (circleToDisc z, w) = (circleToDisc z', w') ∧
        z' ^ q * w' ^ (-p) = z ^ q * w ^ (-p) ∧ z' ^ a * w' ^ b = g (z, w) := by
  obtain ⟨G, hG⟩ := Torus.exists_eq_zpow_mul_zpow_mul_exp g
  set a := Circle.degree (g.comp Torus.loopFst)
  set b := Circle.degree (g.comp Torus.loopSnd)
  set e : ℤ := a * p + b * q with he
  have hzp : ∀ (t : ℝ) (m : ℤ), Circle.exp t ^ m = Circle.exp (m * t) := fun t m =>
    (Circle.exp_intCast_mul t m).symm
  -- along an orbit the coordinate moves once
  have hε : e = 1 ∨ e = -1 := by
    let F : ℝ → ℝ := fun t => (e : ℝ) * t + G (Circle.exp t ^ p, Circle.exp t ^ q)
    refine Circle.eq_one_or_neg_one_of_injective (F := F) ?_ (fun x => ?_) fun x y h => ?_
    · exact (continuous_const.mul continuous_id).add (G.continuous.comp
        ((((continuous_zpow p).comp Circle.exp.continuous)).prodMk
          ((continuous_pow q).comp Circle.exp.continuous)))
    · simp only [F, Circle.exp_add_two_pi]
      ring
    · refine hinj (1, 1) ?_
      have key : ∀ t, g (Circle.exp t ^ p * 1, Circle.exp t ^ q * 1) = Circle.exp (F t) := by
        intro t
        rw [hG, mul_one, mul_one, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
          Circle.exp_add, ← hzp]
        rw [he, mul_comm a p, mul_comm b]
        simp [zpow_natCast]
      simp only [key]
      exact h
  have hee : e * e = 1 := by rcases hε with h | h <;> simp [h]
  -- linear coordinates on the torus
  let lin : Circle × Circle → Circle × Circle := fun x =>
    (x.1 ^ q * x.2 ^ (-p), x.1 ^ a * x.2 ^ b)
  let linv : Circle × Circle → Circle × Circle := fun y =>
    (y.1 ^ (e * b) * y.2 ^ (e * p), y.1 ^ (-(e * a)) * y.2 ^ (e * (q : ℤ)))
  have hmono : ∀ (x : Circle × Circle) (c d c' d' m n : ℤ),
      (x.1 ^ c * x.2 ^ d) ^ m * (x.1 ^ c' * x.2 ^ d') ^ n =
        x.1 ^ (c * m + c' * n) * x.2 ^ (d * m + d' * n) := fun x c d c' d' m n => by
    simp only [mul_zpow, ← zpow_mul, zpow_add]
    exact mul_mul_mul_comm _ _ _ _
  have hleft : ∀ x, linv (lin x) = x := by
    intro x
    simp only [lin, linv, ← zpow_natCast, hmono]
    refine Prod.ext ?_ ?_
    · show x.1 ^ ((q : ℤ) * (e * b) + a * (e * p)) * x.2 ^ (-p * (e * b) + b * (e * p)) = x.1
      rw [show (q : ℤ) * (e * b) + a * (e * p) = e * e by rw [he]; ring, hee,
        show -p * (e * b) + b * (e * p) = 0 by ring]
      simp
    · show x.1 ^ ((q : ℤ) * -(e * a) + a * (e * q)) * x.2 ^ (-p * -(e * a) + b * (e * q)) = x.2
      rw [show -p * -(e * a) + b * (e * q) = e * e by rw [he]; ring, hee,
        show (q : ℤ) * -(e * a) + a * (e * q) = 0 by ring]
      simp
  have hright : ∀ y, lin (linv y) = y := by
    intro y
    simp only [lin, linv, ← zpow_natCast, hmono]
    refine Prod.ext ?_ ?_
    · show y.1 ^ (e * b * q + -(e * a) * -p) * y.2 ^ (e * p * q + e * q * -p) = y.1
      rw [show e * b * q + -(e * a) * -p = e * e by rw [he]; ring, hee,
        show e * p * q + e * q * -p = 0 by ring]
      simp
    · show y.1 ^ (e * b * a + -(e * a) * b) * y.2 ^ (e * p * a + e * q * b) = y.2
      rw [show e * p * a + e * q * b = e * e by rw [he]; ring, hee,
        show e * b * a + -(e * a) * b = 0 by ring]
      simp
  have hlc : Continuous lin :=
    (((continuous_pow q).comp continuous_fst).mul
      ((continuous_zpow (-p)).comp continuous_snd)).prodMk
      (((continuous_zpow a).comp continuous_fst).mul ((continuous_zpow b).comp continuous_snd))
  have hlic : Continuous linv :=
    (((continuous_zpow (e * b)).comp continuous_fst).mul
      ((continuous_zpow (e * p)).comp continuous_snd)).prodMk
      (((continuous_zpow (-(e * a))).comp continuous_fst).mul
        ((continuous_zpow (e * (q : ℤ))).comp continuous_snd))
  -- the deformation of the coordinate along the orbits
  have hfib : ∀ u : Circle, Injective fun v : Circle => v * Circle.exp (G (linv (u, v))) := by
    intro u v v' h
    have key : ∀ v : Circle, v * Circle.exp (G (linv (u, v))) =
        g ((v ^ e) ^ p * u ^ (e * b), (v ^ e) ^ q * u ^ (-(e * a))) := by
      intro v
      have hv : linv (u, v) = ((v ^ e) ^ p * u ^ (e * b), (v ^ e) ^ q * u ^ (-(e * a))) := by
        simp only [linv, ← zpow_natCast, ← zpow_mul]
        exact Prod.ext (mul_comm _ _) (mul_comm _ _)
      rw [← hv, hG]
      have := congrArg Prod.snd (hright (u, v))
      simp only [lin] at this
      rw [this]
    simp only [key] at h
    have h1 : v ^ e = v' ^ e := hinj (u ^ (e * b), u ^ (-(e * a))) h
    calc v = (v ^ e) ^ e := by rw [← zpow_mul, hee, zpow_one]
      _ = (v' ^ e) ^ e := by rw [h1]
      _ = v' := by rw [← zpow_mul, hee, zpow_one]
  let H : unitInterval × (Circle × Circle) → Circle × Circle := fun r =>
    linv ((lin r.2).1, (lin r.2).2 * Circle.exp ((r.1 : ℝ) * G r.2))
  have hHc : Continuous H := hlic.comp (((continuous_fst.comp hlc).comp continuous_snd).prodMk
    (((continuous_snd.comp hlc).comp continuous_snd).mul (Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (G.continuous.comp continuous_snd)))))
  have hHb : ∀ t, Bijective fun x => H (t, x) := by
    intro t
    have hb := fun u : Circle => bijective_mul_exp_of_injective
      (G := fun v => G (linv (u, v))) (G.continuous.comp (hlic.comp (Continuous.prodMk_right u)))
      (hfib u) (s := (t : ℝ)) t.2
    constructor
    · intro x x' h
      have h' := congrArg lin h
      simp only [H, hright] at h'
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
      simp only at h1 h2
      have h3 : (lin x).2 = (lin x').2 := by
        refine (hb (lin x).1).1 ?_
        show (lin x).2 * Circle.exp ((t : ℝ) * G (linv ((lin x).1, (lin x).2))) =
          (lin x').2 * Circle.exp ((t : ℝ) * G (linv ((lin x).1, (lin x').2)))
        rw [Prod.mk.eta, hleft, h1, Prod.mk.eta, hleft]
        exact h2
      rw [← hleft x, ← hleft x', show lin x = lin x' from Prod.ext h1 h3]
    · intro y
      obtain ⟨v, hv⟩ := (hb (lin y).1).2 (lin y).2
      refine ⟨linv ((lin y).1, v), ?_⟩
      simp only [H, hright] at hv ⊢
      rw [hv, Prod.mk.eta, hleft]
  obtain ⟨σ, hσn, hσ⟩ := exists_homeomorph_of_isotopy H hHc hHb fun x => by
    simp [H, hleft]
  refine ⟨a, b, σ, hε, hσn, fun z w => ⟨_, _, hσ z w, ?_, ?_⟩⟩
  all_goals
    have key := hright ((lin (z, w)).1, (lin (z, w)).2 * Circle.exp (1 * G (z, w)))
    obtain ⟨k1, k2⟩ := Prod.ext_iff.1 key
  · simp only [H, Icc.coe_one]
    exact k1
  · simp only [H, Icc.coe_one]
    refine k2.trans ?_
    simp [lin, hG]

end Manifold3
