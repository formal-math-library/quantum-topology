import Canon.Bridge.Proofs.Knot.OrientedTwoBridgePlats
import Canon.Bridge.Proofs.Knot.TwoBridgeNecessity
import Canon.Knot.TwoBridgeLink
import Canon.Lemmas.TwoBridgeCover.BridgeDirection

/-!
# Schubert's normal form as a plat

Schubert's normal form of `b(p, q)` consists of two chords in the upper ball and two arcs of slope
`(q, p)` in the lower one.  The lower arcs are the image of two chords under the cone of a torus map
with first column `(q, p)`, up to a change of depth.  The plat of a twist word with fraction `q / p`
is glued by such a map too, so an orientation-preserving homeomorphism carries the normal form onto
this plat, and it respects the direction in which the link passes the equator.

## Main results

* `Knot.TwoBridgeCover.exists_image_platSet_of_isSchubertTwoBridge`
-/

open scoped Manifold
open Metric Set Canon Canon.PlatModel

noncomputable section

namespace Knot.TwoBridgeCover

/-- Every reduced fraction is the value of a continued fraction, with the signs of its terms. -/
theorem exists_continuedFractionPair_eq {a b : ℤ} (h : IsCoprime a b) :
    ∃ l, continuedFractionPair l = (a, b) := by
  induction hn : b.natAbs using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    subst hn
    rcases eq_or_ne b 0 with rfl | hb
    · rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 h) with rfl | rfl
      · exact ⟨[], rfl⟩
      · exact ⟨[0, 1, -1, 1, 0], rfl⟩
    · have ha := Int.mul_ediv_add_emod a b
      obtain ⟨l, hl⟩ := ih (a % b).natAbs
        (by zify; rw [abs_of_nonneg (Int.emod_nonneg a hb)]; exact Int.emod_lt_abs a hb) (a := b)
        (by rw [← ha] at h; exact (IsCoprime.mul_add_left_left_iff.1 h).symm) rfl
      exact ⟨a / b :: l, Prod.ext (by simp only [continuedFractionPair, hl]; linarith)
        (by simp only [continuedFractionPair, hl])⟩

/-- The plat of a twist word is carried onto the plat glued by any torus map with the fraction of
the word as first column, by a homeomorphism isotopic to the identity that keeps the sign of the
height, and at the points on the equator that of the first coordinate. -/
theorem exists_isotopicB_refl_image_plat_cone (l : List ℤ) {b d : ℤ}
    {G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hG : IsTorusMap G (continuedFractionPair l).1 b (continuedFractionPair l).2 d) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      h.IsotopicB (Homeomorph.refl _) ∧
        h '' (stereoInv '' platSet (twistWord true l)) =
          plat (Homeomorph.refl _) (Homeomorph.SphereCone.coneHomeomorph G) ∧
        (∀ y, SignType.sign ((h y).1 2) = SignType.sign (y.1 2)) ∧
        ∀ x, x.1 2 = 0 → SignType.sign ((h x).1 0) = SignType.sign (x.1 0) := by
  obtain ⟨D, hDiso, hDs, hD⟩ := exists_plat_platSet
  obtain ⟨u, w, F, hu, hw, ⟨-, G₁, b₁, d₁, hFG, hG₁⟩, hset⟩ := hD l
  have hB : ExtendsOverBall (F.trans G.symm) := by
    have h1 : ExtendsOverBall (F.trans G₁.symm) :=
      extendsOverBall_of_isEndIsotopic (hFG.symm.symm_comp :)
    have h2 : IsTorusMap (G₁.trans G.symm) 1 (d * b₁ - b * d₁) 0 1 := by
      have h := hG.symm.comp hG₁
      have e := hG.1
      have e₁ := hG₁.1
      convert h using 1
      · rfl
      · linarith
      · ring
      · ring
      · linarith
    have h3 := h1.trans (extendsOverBall_of_isTorusMap h2)
    convert h3 using 1
    exact Homeomorph.ext fun q => by simp
  obtain ⟨h, hh, himg, heq, hh2⟩ := exists_image_plat_sign (U := Homeomorph.refl _) (L := F)
    (A := Homeomorph.refl _) (F' := G) (u' := Homeomorph.refl _)
    (w' := Homeomorph.SphereCone.coneHomeomorph G) hu hw (fun q => rfl)
    (fun q => Subtype.ext (Homeomorph.SphereCone.cone_of_norm_eq_one _
      (mem_sphere_zero_iff_norm.1 q.2))) ⟨Homeomorph.refl _, fun q => rfl, by simp⟩ hB
    (fun q => by simp) (Homeomorph.IsotopicB.refl _)
  have hDi : ∀ x i, i ≠ 3 → SignType.sign ((D.symm x).1 i) = SignType.sign (x.1 i) :=
    fun x i hi => by
    obtain ⟨c, hc, e⟩ := hDs (D.symm x) i hi
    rw [D.apply_symm_apply] at e
    rw [e, sign_mul, sign_pos hc, one_mul]
  have hDsymm : D.symm.IsotopicB (Homeomorph.refl _) := by
    have h1 := (Homeomorph.IsotopicB.refl D.symm).trans_homeomorph hDiso.symm
    rwa [show D.symm.trans (Homeomorph.refl _) = D.symm from Homeomorph.ext fun _ => rfl,
      show D.symm.trans D = Homeomorph.refl _ from Homeomorph.ext D.apply_symm_apply] at h1
  refine ⟨D.symm.trans h, hDsymm.trans_homeomorph hh, ?_, fun y => ?_, fun x hx => ?_⟩
  · rw [hset, ← himg, image_image]
    simp
  · rw [Homeomorph.trans_apply, hh2, hDi _ 2 (by decide)]
  · have h2 : (D.symm x).1 2 = 0 := by
      rw [← sign_eq_zero_iff, hDi _ 2 (by decide), hx, sign_zero]
    obtain ⟨q, hq⟩ := exists_equator_eq h2
    rw [← hDi x 0 (by decide), Homeomorph.trans_apply, ← hq, heq]
    simp

/-- The four arcs of Schubert's normal form are two chords in the upper ball and two arcs of slope
`(q, p)` in the lower one. -/
theorem schubertArcs_eq (p : ℕ) (q : ℤ) :
    schubertArcs p q = upper '' ballChords ∪ lower '' slopeArcs q p := by
  have hcase : ∀ {ε : ℝ} (hε : ε ^ 2 = 1) (x y : ℝ)
      (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), z.1 = pillowcase ε x y ↔
        hemisphere ε hε (innerPillow (Circle.exp (Real.pi * x), Circle.exp (Real.pi * y))) = z :=
    fun hε x y z => by
    rw [Subtype.ext_iff, coe_hemisphere_innerPillow, eq_comm]
    rfl
  rw [← slopeArcs_one_zero]
  ext z
  constructor
  · rintro ⟨t, ht, c, hc, h | h⟩
    · exact Or.inl ⟨_, ⟨t, ht, c, hc, rfl⟩, by simpa using (hcase (one_pow 2) t c z).1 h⟩
    · exact Or.inr ⟨_, ⟨t, ht, c, hc, rfl⟩,
        by simpa using (hcase neg_one_sq (q * t) (p * t + c) z).1 h⟩
  · rintro (⟨_, ⟨t, ht, c, hc, rfl⟩, h⟩ | ⟨_, ⟨t, ht, c, hc, rfl⟩, h⟩)
    · exact ⟨t, ht, c, hc, Or.inl ((hcase (one_pow 2) t c z).2 (by simpa using h))⟩
    · exact ⟨t, ht, c, hc,
        Or.inr ((hcase neg_one_sq (q * t) (p * t + c) z).2 (by simpa using h))⟩

variable {n : ℕ} {p : ℕ} {q : ℤ}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Schubert's normal form as a plat.**  The oriented link `b(p, q)` is carried by an
orientation-preserving homeomorphism onto the plat of a twist word with fraction `q / p`, where it
crosses the equator by the rule `CrossesLikePlat`, and every component meets the equator. -/
theorem exists_image_platSet_of_isSchubertTwoBridge (hK : IsSchubertTwoBridge p q K) :
    ∃ (l : List ℤ)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      continuedFractionPair l = (q, (p : ℤ)) ∧ PreservesSphereOrientation g ∧
        g '' K.carrier = stereoInv '' platSet (twistWord true l) ∧
        (CrossesLikePlat fun i t => g (K i t)) ∧ ∀ i, ∃ t, (g (K i t)).1 2 = 0 := by
  obtain ⟨hpq, hq, g, hg, hgK, hb⟩ := hK
  obtain ⟨l, hl⟩ := exists_continuedFractionPair_eq hpq.symm
  obtain ⟨hrule, hmeet⟩ := crossesLikePlat_of_bridge g (hgK.trans (schubertArcs_eq p q))
    fun ε hε => by
      obtain ⟨i, θ, hθ⟩ := hb ε hε
      refine ⟨i, θ, fun t ht => Subtype.ext ((hθ t ht).trans ?_)⟩
      rw [bridge, coe_hemisphere_innerPillow]
      rfl
  obtain ⟨h, G, b, d, hh, hG, himg, hup, hh2⟩ := exists_isotopicB_refl_image_slopeArcs hq hpq.symm
  obtain ⟨k, hk, hkimg, hk2, hk0⟩ := exists_isotopicB_refl_image_plat_cone l (by rwa [hl])
  have h2 : ∀ y, SignType.sign (((h.trans k.symm) y).1 2) = SignType.sign (y.1 2) := fun y => by
    rw [← hh2 y, ← hk2, Homeomorph.trans_apply, k.apply_symm_apply]
  refine ⟨l, g.trans (h.trans k.symm), hl, preservesSphereOrientation_trans hg
    (preservesSphereOrientation_trans
      (isOrientationPreserving_of_isotopicB_refl hh isOpen_univ fun _ => rfl)
      (preservesSphereOrientation_symm
        (isOrientationPreserving_of_isotopicB_refl hk isOpen_univ fun _ => rfl))), ?_,
    hrule.comp one_ne_zero (f := h.trans k.symm) (fun i t => by rw [h2, one_mul])
      fun i t ht => ?_, fun i => ?_⟩
  · rw [show ⇑(g.trans (h.trans k.symm)) = k.symm ∘ h ∘ g from rfl, image_comp, image_comp, hgK,
      schubertArcs_eq, himg, ← hkimg]
    exact k.toEquiv.symm_image_image _
  · obtain ⟨x, hx⟩ := exists_equator_eq ht
    have hfix : h (g (K i t)) = g (K i t) := by
      rw [← hx, ← hemisphere_of_norm_eq_one (one_pow 2) (q := toBall x) rfl]
      exact hup _
    rw [one_mul, ← hk0 _ (by rw [← sign_eq_zero_iff, h2, ht, sign_zero]), Homeomorph.trans_apply,
      k.apply_symm_apply, hfix]
  · obtain ⟨t, ht⟩ := hmeet i
    exact ⟨t, by rw [← sign_eq_zero_iff, Homeomorph.trans_apply, h2, ht, sign_zero]⟩

end Knot.TwoBridgeCover
