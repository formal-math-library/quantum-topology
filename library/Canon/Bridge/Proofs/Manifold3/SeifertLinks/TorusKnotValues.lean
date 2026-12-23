/-
Seifert links with one component and the key chain without keys are torus knots.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.MoveFibres
import Canon.Knot.TorusKnot

/-!
# Torus knots among the Seifert links

## Main results

* `Knot.isTorusKnot_seifertLink_empty_of_gcd_eq_one`: for non-zero `p`, `q` with `gcd (p, q) = 1`
  the set `S(p, q | ∅)` is a torus knot.
* `Knot.isTorusKnot_keyChain_ring`: the key chain without keys is a torus knot.
-/

open Set Topology

noncomputable section

namespace Knot

/-- A curve of coprime type lies on the Clifford torus. -/
theorem isTorusKnot_of_ambientIsotopic_cliffordCurve {p q : ℤ} (hpq : IsCoprime p q)
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : AmbientIsotopic K (range (cliffordCurve p q))) : IsTorusKnot K :=
  ⟨cliffordCurve p q, isEmbedding_cliffordCurve hpq,
    range_subset_iff.2 fun z => (exists_cliffordMap_eq_iff _).1 ⟨z ^ q, z ^ p, rfl⟩, h⟩

/-- For non-zero `p`, `q` without common factor the set `S(p, q | ∅)` is a torus knot. -/
theorem isTorusKnot_seifertLink_empty_of_gcd_eq_one {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : Int.gcd p q = 1) : IsTorusKnot (seifertLink p q ∅) := by
  have hpq : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.2 hd
  obtain ⟨r₀, hr₀, heq⟩ := exists_seifertLink_eq_fibreUnion hq hp one_pos (∅ : Set (Fin 2))
  simp only [Nat.cast_one, one_mul] at heq
  have hc : cliffordRadius ^ 2 = 1 / 2 := by
    rw [cliffordRadius, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hc0 : 0 < cliffordRadius := by rw [cliffordRadius]; positivity
  have hc1 : cliffordRadius < 1 := by nlinarith
  let rc : unitInterval := ⟨cliffordRadius, hc0.le, hc1.le⟩
  have hrc : rc ≠ 0 ∧ rc ≠ 1 :=
    ⟨fun h => hc0.ne' (congrArg Subtype.val h), fun h => hc1.ne (congrArg Subtype.val h)⟩
  have hjoin : ∀ u v : Circle, joinPoint (rc, u, v) = cliffordMap u v := fun u v => by
    have hs : √(1 - cliffordRadius ^ 2) = cliffordRadius := by
      rw [show 1 - cliffordRadius ^ 2 = cliffordRadius ^ 2 by linarith, Real.sqrt_sq hc0.le]
    simp only [joinPoint, cliffordMap, rc, hs]
  have hψ : ∀ j : Fin 1, Circle.exp (2 * Real.pi * (j : ℕ) / 1) = 1 := fun j => by
    simp
  have hrange : fibreUnion q p (range fun _ : Fin 1 => (rc, (1 : Circle))) ∅ =
      range (cliffordCurve p q) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [mem_empty_iff_false, false_and, or_false, range_const, mem_singleton_iff,
        mem_ofPred_eq] at hx
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
      obtain ⟨θ, hθ⟩ : ∃ θ : Circle, x.2.1 = θ ^ q ∧ x.2.2 = θ ^ p := by
        obtain ⟨s, t, hst⟩ := hpq
        have hw : x.2.1 ^ p = x.2.2 ^ q := div_eq_one.1 h2
        refine ⟨x.2.1 ^ t * x.2.2 ^ s, ?_, ?_⟩
        · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm s q, zpow_mul _ q s, ← hw, ← zpow_mul,
            ← zpow_add, show t * q + p * s = 1 by linarith, zpow_one]
        · rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm t p, zpow_mul _ p t, hw, ← zpow_mul,
            ← zpow_add, show q * t + s * p = 1 by linarith, zpow_one]
      refine ⟨θ, ?_⟩
      show cliffordMap (θ ^ q) (θ ^ p) = _
      rw [← hθ.1, ← hθ.2, ← hjoin]
      exact congrArg joinPoint (Prod.ext h1.symm rfl)
    · rintro ⟨z, rfl⟩
      refine ⟨(rc, z ^ q, z ^ p), Or.inl ⟨0, Prod.ext rfl ?_⟩, hjoin _ _⟩
      show (1 : Circle) = (z ^ q) ^ p / (z ^ p) ^ q
      rw [← zpow_mul, ← zpow_mul, mul_comm q p, div_self']
  have h := ambientIsotopic_fibreUnion_of_angles q p (fun _ : Fin 1 => r₀) (fun _ => rc)
    (fun _ => hr₀) (fun _ => hrc) (fun _ => 1) (fun i j _ => Subsingleton.elim i j) ∅
  simp only [hψ] at heq
  rw [← heq, hrange] at h
  exact isTorusKnot_of_ambientIsotopic_cliffordCurve hpq h

/-- The key chain without keys is a torus knot. -/
theorem isTorusKnot_keyChain_ring : IsTorusKnot (keyChainLink 0) := by
  have h1 := ambientIsotopic_tilt_image (Real.pi / 2)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
  rw [tilt_image_greatCircle_snd] at h1
  have h2 := ambientIsotopic_tilt_image (Real.pi / 4)
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 2 = 0 ∧ x.1 3 = 0}
  rw [tilt_image_greatCircle] at h2
  refine isTorusKnot_of_ambientIsotopic_cliffordCurve (p := 1) (q := 1) isCoprime_one_left ?_
  have he : keyChainLink 0 =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 = 0 ∧ x.1 1 = 0} := by
    ext x
    simp [keyChainLink]
  rw [he]
  exact h1.symm.trans h2

end Knot
