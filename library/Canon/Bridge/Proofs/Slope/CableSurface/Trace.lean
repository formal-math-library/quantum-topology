import Canon.Bridge.Proofs.Slope.CableSurface.Glue
import Canon.Other.Proofs.Knot.SurfaceRatio
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.AnnulusSeam
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Horizontal
import Canon.Other.Proofs.Lemmas.Manifold.Slope

/-!
# The boundary of a continued surface

On the boundary torus of the cable the level pair is a family of parallel lines. For a surface of
slope `r = c / n` of the companion, continued with the rates `k = p n - q c` and `m = n`, they have
slope `q ^ 2 r`, and there are `2 n` of them a turn of the meridian.

## Main results

* `Canon.CableSurface.boundaryTorus_mem_continued_iff`
* `Canon.CableSurface.trace_continued`
-/

noncomputable section

open Set Topology
open Canon.ConnectedSumSurface

namespace Canon.CableSurface

variable {p : ℤ} {q : ℕ}

variable {k : ℤ} {m : ℕ} {f : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
  {τ : SolidTorus → SphereThree} (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ)) (P : LineSurface (knotExterior τ))
  (hτ : IsTube τ) (ht : ∀ z, P.torus z = hτ.isTubeFamily.boundaryTorus () z)
  (hline : ∀ z, P.torus z ∈ P.carrier ↔ outerValue p q k m z ^ 2 = 1)

include hτ ht hline in
/-- The lines in which the continued surface meets the boundary torus of the cable. -/
theorem boundaryTorus_mem_continued_iff (z : Torus) :
    (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () z ∈
        continued k m hf hfτ hq hpq P ↔
      z ∈ TorusLineFamily.level (2 * ((q : ℤ) * k - p * q * m)) (2 * m : ℕ) 1 := by
  rw [boundaryTorus_eq_fromSpace hf hfτ hq hpq,
    fromSpace_mem_continued_iff hf hfτ hq hpq P hτ ht hline, mem_preimage, mem_singleton_iff,
    levelMap_innerTorus]
  simp only [TorusLineFamily.level, mem_ofPred_eq]
  push_cast
  ring_nf

include hτ ht hline in
/-- The continued surface has the slope `q ^ 2 r` and `2 n` lines a turn of the meridian. -/
theorem trace_continued {c : ℤ} {r : ℚ} (hm : 0 < m) (hr : r = c / m)
    (hk : k = p * m - q * c) :
    ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () ⁻¹'
        continued k m hf hfτ hq hpq P).Nonempty ∧
      (∀ x ∈ (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () ⁻¹'
          continued k m hf hfτ hq hpq P,
        (Slope.ofRat (((q : ℚ) ^ 2 * r : ℚ) : OnePoint ℚ)).IsRepresentedBy
          (connectedComponentIn
            ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () ⁻¹'
              continued k m hf hfτ hq hpq P) x)) ∧
      numBoundaryCircles (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq)
          (continued k m hf hfτ hq hpq P) * ((q : ℚ) ^ 2 * r).den = 2 * m := by
  set g := Int.gcd (2 * (q : ℤ) ^ 2 * c) (2 * (m : ℤ))
  have hg : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  obtain ⟨a, ha⟩ : (g : ℤ) ∣ 2 * (q : ℤ) ^ 2 * c := Int.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : (g : ℤ) ∣ 2 * (m : ℤ) := Int.gcd_dvd_right _ _
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg
  have hb0 : 0 < b := pos_of_mul_pos_right (by rw [← hb]; positivity) hgz.le
  have hab : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have h : Int.gcd ((g : ℤ) * a) ((g : ℤ) * b) = g := by rw [← ha, ← hb]
    rw [Int.gcd_mul_left, Int.natAbs_natCast] at h
    exact Nat.eq_of_mul_eq_mul_left hg (h.trans (mul_one g).symm)
  have hr' : ((q : ℚ) ^ 2 * r) = a / b := by
    have h1 : (2 * (q : ℚ) ^ 2 * c) = g * a := by exact_mod_cast ha
    have h2 : (2 * (m : ℚ)) = g * b := by exact_mod_cast hb
    rw [hr, mul_div_assoc', div_eq_div_iff (by positivity) (by exact_mod_cast hb0.ne')]
    linear_combination (b : ℚ) / 2 * h1 - (a : ℚ) / 2 * h2
  have hnum : ((q : ℚ) ^ 2 * r).num = a := by
    rw [hr']
    exact Rat.num_div_eq_of_coprime hb0 (Int.isCoprime_iff_nat_coprime.1 hab)
  have hden : (((q : ℚ) ^ 2 * r).den : ℤ) = b := by
    rw [hr']
    exact Rat.den_div_eq_of_coprime hb0 (Int.isCoprime_iff_nat_coprime.1 hab)
  have he : (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () ⁻¹'
      continued k m hf hfτ hq hpq P = TorusLineFamily.level (g * -a) (g * b) 1 := by
    ext z
    rw [mem_preimage, boundaryTorus_mem_continued_iff hf hfτ hq hpq P hτ ht hline,
      show 2 * ((q : ℤ) * k - p * q * m) = g * -a by rw [hk]; linear_combination (-1) * ha,
      show ((2 * m : ℕ) : ℤ) = g * b by push_cast; exact hb]
  have hab' : IsCoprime (-a) b := hab.neg_left
  have hs : Slope.ofRat (((q : ℚ) ^ 2 * r : ℚ) : OnePoint ℚ) =
      Slope.ofCoprime (-a) (-b) hab'.neg_right :=
    (Slope.ofCoprime_eq_iff (Rat.isCoprime_num_den _) _).2 (Or.inr ⟨by rw [hnum, neg_neg], by rw [hden, neg_neg]⟩)
  refine ⟨⟨1, ?_⟩, fun x hx => ?_, ?_⟩
  · rw [he]
    simp [TorusLineFamily.level]
  · rw [he] at hx ⊢
    rw [hs]
    exact TorusLineFamily.isRepresentedBy_component hab' hg hx
  · rw [numBoundaryCircles, he, TorusLineFamily.natCard_connectedComponents hab' hg]
    exact_mod_cast (by rw [hden, ← hb] : (g : ℤ) * ((q : ℚ) ^ 2 * r).den = 2 * m)

end Canon.CableSurface

end
