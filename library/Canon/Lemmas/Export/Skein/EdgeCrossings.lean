/-
Crossings of the links of the once-punctured torus with the edges of its ideal triangulation.
-/
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Topology.CirclePower
import Canon.Lemmas.Topology.CirclePower.Core
import Canon.Skein.TorusMulticurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Links of the once-punctured torus cross its edges transversally

The edges of the ideal triangulation of the once-punctured torus are the arcs of the meridian, the
longitude and the diagonal.  The link labelled by a pair `(p, q)` of integers meets them in `|q|`,
`|p|` and `|p - q|` points.  For coprime `p` and `q` it is a curve, and the coordinate that is `1`
on an edge moves along it with speed `q`, `p` or `p - q`, so every crossing is transversal.

## Main results

* `Skein.ncard_puncturedTorusMulticurve_inter_edgeSet`: the numbers of crossings.
* `Skein.exists_range_eq_torusMulticurve`: the crossings are transversal.
-/

open Set

namespace Skein

/-- The circle contains exactly `|n|` solutions of `z ^ n = -1`. -/
theorem ncard_zpow_eq_neg_one (n : ℤ) : {z : Circle | z ^ n = -1}.ncard = n.natAbs := by
  have key : ∀ n : ℕ, {z : Circle | z ^ (n : ℤ) = -1}.ncard = n := fun n => by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [(Circle.neg_ne_self 1).symm]
    · exact Circle.card_zpow_preimage hn (-1)
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact key m
  · rw [Int.natAbs_neg]
    refine Eq.trans (congrArg Set.ncard (ext fun z => ?_)) (key m)
    simp only [zpow_neg, mem_ofPred_eq, inv_eq_iff_eq_inv, inv_neg, inv_one]

/-- **Crossing numbers of the links of the once-punctured torus** with the three edges. -/
theorem ncard_puncturedTorusMulticurve_inter_edgeSet (p q : ℤ) (e : Fin 3) :
    (puncturedTorusMulticurve (p, q) ∩
      Surface.IdealTriangulation.puncturedTorus.edgeSet e).ncard =
        ![q.natAbs, p.natAbs, (p - q).natAbs] e := by
  have key : ∀ (A : Set Surface.puncturedTorus) (f : Surface.puncturedTorus → Circle) (n : ℤ),
      InjOn f A → f '' A = {z : Circle | z ^ n = -1} → A.ncard = n.natAbs := fun A f n hf hA => by
    rw [← hf.ncard_image, hA, ncard_zpow_eq_neg_one]
  have hne : ∀ {n : ℤ} {z : Circle}, z ^ n = -1 → z ≠ 1 := by
    rintro n z h rfl
    exact Circle.neg_ne_self 1 ((one_zpow n).symm.trans h).symm
  have h₀ : (puncturedTorusMulticurve (p, q) ∩
      Surface.IdealTriangulation.puncturedTorus.edgeSet 0).ncard = q.natAbs := by
    rw [Surface.IdealTriangulation.puncturedTorus_edgeSet_zero]
    refine key _ (fun x => (x : Circle × Circle).1) q
      (fun x hx y hy h => Subtype.ext (Prod.ext h (hx.2.trans hy.2.symm)))
      (ext fun z => ⟨?_, fun hz => ⟨⟨(z, 1), fun h => hne hz (congrArg Prod.fst h)⟩, ?_, rfl⟩⟩)
    · rintro ⟨⟨⟨z, w⟩, hzw⟩, ⟨h, rfl : w = 1⟩, rfl⟩
      exact (show z ^ q = -(1 : Circle) ^ p from h).trans (by rw [one_zpow])
    · exact ⟨show z ^ q = -(1 : Circle) ^ p by rw [one_zpow]; exact hz, rfl⟩
  have h₁ : (puncturedTorusMulticurve (p, q) ∩
      Surface.IdealTriangulation.puncturedTorus.edgeSet 1).ncard = p.natAbs := by
    rw [Surface.IdealTriangulation.puncturedTorus_edgeSet_one]
    refine key _ (fun x => (x : Circle × Circle).2) p
      (fun x hx y hy h => Subtype.ext (Prod.ext (hx.2.trans hy.2.symm) h))
      (ext fun z => ⟨?_, fun hz => ⟨⟨(1, z), fun h => hne hz (congrArg Prod.snd h)⟩, ?_, rfl⟩⟩)
    · rintro ⟨⟨⟨w, z⟩, hzw⟩, ⟨h, rfl : w = 1⟩, rfl⟩
      have h' : (1 : Circle) ^ q = -z ^ p := h
      rw [one_zpow] at h'
      exact neg_eq_iff_eq_neg.1 h'.symm
    · exact ⟨show (1 : Circle) ^ q = -z ^ p by rw [one_zpow, hz, neg_neg], rfl⟩
  have h₂ : (puncturedTorusMulticurve (p, q) ∩
      Surface.IdealTriangulation.puncturedTorus.edgeSet 2).ncard = (p - q).natAbs := by
    rw [Surface.IdealTriangulation.puncturedTorus_edgeSet_two, ← Int.natAbs_neg, neg_sub]
    refine key _ (fun x => (x : Circle × Circle).1) (q - p)
      (fun x hx y hy h => Subtype.ext (Prod.ext h (hx.2.symm.trans (h.trans hy.2))))
      (ext fun z => ⟨?_, fun hz => ⟨⟨(z, z), fun h => hne hz (congrArg Prod.fst h)⟩, ?_, rfl⟩⟩)
    · rintro ⟨⟨⟨z, w⟩, hzw⟩, ⟨h, rfl : z = w⟩, rfl⟩
      show z ^ (q - p) = -1
      rw [zpow_sub, show z ^ q = -z ^ p from h, neg_mul, mul_inv_cancel]
    · refine ⟨show z ^ q = -z ^ p from ?_, rfl⟩
      have h : z ^ (q - p) * z ^ p = -1 * z ^ p := congrArg (· * z ^ p) hz
      rwa [← zpow_add, sub_add_cancel, neg_mul, one_mul] at h
  fin_cases e
  exacts [h₀, h₁, h₂]

/-- A point that moves around the circle with speed `n` passes `1` with speed `n`. -/
theorem hasDerivAt_im_mul_exp {a : Circle} {n t : ℝ} (h : a * Circle.exp (n * t) = 1) :
    HasDerivAt (fun s : ℝ => ((a * Circle.exp (n * s) : Circle) : ℂ).im) n t := by
  have e : (fun s : ℝ => ((a * Circle.exp (n * s) : Circle) : ℂ).im) =
      fun s => Real.sin (n * (s - t)) := funext fun s => by
    rw [show n * s = n * t + n * (s - t) by ring, Circle.exp_add, ← mul_assoc, h, one_mul,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [e]
  simpa using (((hasDerivAt_id t).sub_const t).const_mul n).sin

/-- **The curve of coprime slope `(p, q)` crosses the three edges transversally**: it has a
parametrisation for which the coordinate that vanishes on an edge, `x₂ = 1`, `x₁ = 1` or
`x₁ / x₂ = 1`, has speed `q`, `p` or `p - q` at each crossing with it. -/
theorem exists_range_eq_torusMulticurve {p q : ℤ} (h : IsCoprime p q) :
    ∃ γ : ℝ → Circle × Circle, range γ = torusMulticurve (p, q) ∧
      (∀ t, (γ t).2 = 1 → HasDerivAt (fun s => ((γ s).2 : ℂ).im) q t) ∧
      (∀ t, (γ t).1 = 1 → HasDerivAt (fun s => ((γ s).1 : ℂ).im) p t) ∧
      ∀ t, (γ t).1 = (γ t).2 →
        HasDerivAt (fun s => (((γ s).1 / (γ s).2 : Circle) : ℂ).im) (p - q) t := by
  obtain ⟨r, s, hrs⟩ := h
  set a : Circle := (-1) ^ s with ha
  set b : Circle := (-1) ^ (-r) with hb
  have hab : a ^ q = -b ^ p := by
    rw [ha, hb, ← zpow_mul, ← zpow_mul, show s * q = 1 + -r * p by linarith, zpow_add, zpow_one,
      neg_one_mul]
  refine ⟨fun t => (a * Circle.exp (p * t), b * Circle.exp (q * t)),
    ext fun x => ⟨?_, fun hx => ?_⟩, fun t ht => hasDerivAt_im_mul_exp ht,
    fun t ht => hasDerivAt_im_mul_exp ht, fun t ht => ?_⟩
  · rintro ⟨t, rfl⟩
    show (a * Circle.exp (p * t)) ^ q = -(b * Circle.exp (q * t)) ^ p
    rw [mul_zpow, mul_zpow, hab, neg_mul, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
      mul_left_comm]
  · have hx' : (a⁻¹ * x.1) ^ q = (b⁻¹ * x.2) ^ p := by
      rw [mul_zpow, mul_zpow, inv_zpow, inv_zpow, hab, show x.1 ^ q = -x.2 ^ p from hx, inv_neg,
        neg_mul_neg]
    obtain ⟨t, ht⟩ := Circle.exp_surjective ((a⁻¹ * x.1) ^ r * (b⁻¹ * x.2) ^ s)
    refine ⟨t, Prod.ext ?_ ?_⟩
    · show a * Circle.exp (p * t) = x.1
      rw [Circle.exp_intCast_mul, ht, mul_zpow, ← zpow_mul, zpow_comm, ← hx', ← zpow_mul,
        ← zpow_add, mul_comm q, hrs, zpow_one, mul_inv_cancel_left]
    · show b * Circle.exp (q * t) = x.2
      rw [Circle.exp_intCast_mul, ht, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm r, zpow_mul, hx',
        ← zpow_mul, ← zpow_add, mul_comm p, hrs, zpow_one, mul_inv_cancel_left]
  · have e : ∀ s : ℝ, a * Circle.exp (p * s) / (b * Circle.exp (q * s)) =
        a / b * Circle.exp ((p - q) * s) := fun s => by
      rw [mul_div_mul_comm, ← Circle.exp_sub, sub_mul]
    have h1 : a / b * Circle.exp ((p - q) * t) = 1 := by
      rw [← e, div_eq_one]
      exact ht
    simpa only [e] using hasDerivAt_im_mul_exp h1

end Skein
