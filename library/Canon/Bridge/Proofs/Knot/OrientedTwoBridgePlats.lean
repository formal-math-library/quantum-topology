import Canon.Bridge.Proofs.Knot.TwoBridgePlats
import Canon.Lemmas.TwoBridgeCover.ExactTorusMap
import Mathlib.Data.Sign.Basic

/-!
# Oriented plats with fractions congruent modulo twice the denominator

A torus map with the first row congruent to `(1, 0)` modulo two multiplies the first coordinate of
the four corners by a common sign, and a translation by a point of order two changes this sign.
So the homeomorphism between the plats of `(a, n)` and `(a', n)`, with `a'` odd and `a' ≡ a` or
`a a' ≡ 1` modulo `2n`, can be chosen to multiply the sign of the height everywhere and that of
the first coordinate of the four points on the equator by one and the same sign.

## Main results

* `Knot.TwoBridgeCover.exists_isotopicB_refl_image_platSet_sign`
-/

open scoped Manifold ContDiff Real
open Metric Set Function Canon Canon.PlatModel

noncomputable section

namespace Knot.TwoBridgeCover

variable {F F' G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {a a' b d n : ℤ}
  {f g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-! ### The corners -/

/-- End isotopic maps agree on the corners. -/
theorem IsEndIsotopic.apply_corner (h : IsEndIsotopic f g)
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hq : q ∈ corners) : g q = f q := by
  obtain ⟨H, -, -, -, h1, he⟩ := h
  rw [← he 1 q hq, h1]

/-- The first coordinate of a corner. -/
theorem pillow_apply_zero_of_sq {x : Circle × Circle} (h1 : x.1 ^ 2 = 1) (h2 : x.2 ^ 2 = 1) :
    (pillow x).1 0 = (x.1 : ℂ).re / √2 := by
  have hv : ‖pillowVec x.1 x.2‖ = √2 := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq zero_le_two (norm_nonneg _), norm_sq_eq]
    rcases eq_one_or_eq_halfCircle h1 with e | e <;>
      rcases eq_one_or_eq_halfCircle h2 with e' | e' <;>
      norm_num [pillowVec, e, e', coe_halfCircle]
  rw [coe_pillow, hv]
  simp [pillowVec, div_eq_inv_mul]

/-- A torus map with first row congruent to `(1, 0)` modulo two multiplies the first coordinate of
the corners by a sign. -/
theorem exists_mul_apply_corner {c : ℤ} (hf : IsTorusMap f a b c d) (ha : Odd a) (hb : Even b) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ q ∈ corners, (f q).1 0 = σ * q.1 0 := by
  obtain ⟨hdet, s, s', hs, hs', hx⟩ := hf
  refine ⟨(s : ℂ).re, ?_, fun q hq => ?_⟩
  · rcases eq_one_or_eq_halfCircle hs with rfl | rfl <;> simp [coe_halfCircle]
  obtain ⟨x, rfl⟩ := pillow_surjective q
  obtain ⟨h1, h2⟩ := (pillow_mem_corners_iff x).1 hq
  obtain ⟨h1', h2'⟩ := (pillow_mem_corners_iff _).1
    (hx x ▸ IsTorusMap.mapsTo_corners ⟨hdet, s, s', hs, hs', hx⟩ hq)
  have e : (torusFun a b c d s s' x).1 = s * x.1 := by
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    simp only [torusFun]
    rw [zpow_add_one, zpow_mul, show x.1 ^ (2 : ℤ) = 1 from h1, one_zpow, one_mul, ← two_mul,
      zpow_mul, show x.2 ^ (2 : ℤ) = 1 from h2, one_zpow, mul_one]
  rw [hx, pillow_apply_zero_of_sq h1' h2', pillow_apply_zero_of_sq h1 h2, e]
  rcases eq_one_or_eq_halfCircle hs with rfl | rfl <;>
    simp [coe_halfCircle, neg_div]

/-- A shear, isotopic to the identity and extending over the ball, whose composite with a given
torus map multiplies the first coordinate of the corners by a given sign. -/
theorem exists_shear_mul_apply_corner {c : ℤ} (k : ℤ) (hf : IsTorusMap f a b c d)
    (ha : Odd (a + k * c)) (hb : Even (b + k * d)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (A GA : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      A.IsotopicB (Homeomorph.refl _) ∧ ExtendsOverBall A ∧ IsEndIsotopic A GA ∧
        IsTorusMap GA 1 k 0 1 ∧ ∀ q ∈ corners, (A (f q)).1 0 = σ * q.1 0 := by
  obtain ⟨A, GA, hA, hAext, hAG, hGA⟩ := exists_extendsOverBall_shear k
  obtain ⟨τ, hτ, hτq⟩ := exists_mul_apply_corner (hGA.comp hf)
    (by simpa using ha) (by simpa using hb)
  set s : Circle := if σ = τ then 1 else halfCircle with hs
  have hs2 : s ^ 2 = 1 := by rw [hs]; split_ifs <;> simp [halfCircle_sq]
  obtain ⟨T, hT, hTx⟩ := exists_isotopicB_refl_translation hs2 (one_pow 2)
  have hTt : IsTorusMap T 1 0 0 1 :=
    ⟨by ring, s, 1, hs2, one_pow 2, fun x => by rw [hTx]; simp [torusFun]⟩
  have hTq : ∀ q ∈ corners, (T q).1 0 = σ * τ * q.1 0 := fun q hq => by
    obtain ⟨x, rfl⟩ := pillow_surjective q
    obtain ⟨h1, h2⟩ := (pillow_mem_corners_iff x).1 hq
    rw [hTx, pillow_apply_zero_of_sq (by rw [mul_pow, hs2, h1, one_mul]) (by simpa using h2),
      pillow_apply_zero_of_sq h1 h2, hs]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
      norm_num [coe_halfCircle, neg_div]
  refine ⟨A.trans T, GA.trans T, ?_, hAext.trans (extendsOverBall_of_isTorusMap hTt),
    (IsEndIsotopic.refl T.continuous T.bijective).comp hAG (hAG.mapsTo_corners hGA), ?_,
    fun q hq => ?_⟩
  · exact hA.trans_homeomorph hT
  · have h := hTt.comp hGA
    exact (by simpa using h : IsTorusMap (⇑T ∘ ⇑GA) 1 k 0 1)
  · have hAq := hAG.mapsTo_corners hGA (hf.mapsTo_corners hq)
    rw [Homeomorph.trans_apply, hTq _ hAq, ← hAG.apply_corner (hf.mapsTo_corners hq)]
    show σ * τ * ((GA ∘ f) q).1 0 = _
    rw [hτq q hq]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> ring

/-! ### Plats -/

variable {u w : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
  closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}

/-- A plat meets the equator in the corners. -/
theorem exists_corner_of_mem_plat (hu : ∀ q, u (toBall q) = toBall q)
    (hw : ∀ q, w (toBall q) = toBall (F q)) (hF : MapsTo F corners corners)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ plat u w) (h2 : x.1 2 = 0) :
    ∃ q ∈ corners, equator q = x := by
  obtain ⟨p, rfl⟩ := exists_equator_eq h2
  have hcorner : ∀ q, toBall q ∈ ballChords → q ∈ corners := fun q hq => by
    obtain ⟨h2, h1, -⟩ : q.1 2 = 0 ∧ q.1 1 ^ 2 = 1 / 2 ∧ q.1 0 ^ 2 ≤ 1 / 2 := hq
    refine ⟨h2, ?_, h1⟩
    have h := sum_sq_sphere q
    rw [h2, h1] at h
    linarith
  have hball : ∀ {ε : ℝ} (hε : ε ^ 2 = 1) {c}, hemisphere ε hε c = equator p → c = toBall p :=
    fun hε => fun h => hemisphere_injective hε (h.trans (hemisphere_of_norm_eq_one hε rfl).symm)
  rcases hx with ⟨_, ⟨c, hc, rfl⟩, hcx⟩ | ⟨_, ⟨c, hc, rfl⟩, hcx⟩
  · obtain rfl : c = toBall p := u.injective (((hball _ hcx)).trans (hu p).symm)
    exact ⟨p, hcorner p hc, rfl⟩
  · have h := hball _ hcx
    rw [← F.apply_symm_apply p, ← hw] at h
    obtain rfl := w.injective h
    exact ⟨p, F.apply_symm_apply p ▸ hF (hcorner _ hc), rfl⟩

/-- A map that carries either hemisphere onto itself keeps the sign of the height. -/
theorem sign_apply_two {h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hup : ∀ q, ∃ q', h (upper q) = upper q') (hup' : ∀ q', ∃ q, h (upper q) = upper q')
    (hlo : ∀ q, ∃ q', h (lower q) = lower q') (hlo' : ∀ q', ∃ q, h (lower q) = lower q')
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    SignType.sign ((h y).1 2) = SignType.sign (y.1 2) := by
  have hnn : ∀ q, 0 ≤ (upper q).1 2 := fun q => by simp [hemisphere_apply_two]
  have hnp : ∀ q, (lower q).1 2 ≤ 0 := fun q => by simp [hemisphere_apply_two]
  have e1 : 0 ≤ y.1 2 ↔ 0 ≤ (h y).1 2 := by
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨q', hq'⟩ := hup (ballProj y)
      have e : upper (ballProj y) = y := hemisphere_ballProj (one_pow 2) (by simpa using hy)
      rw [← e, hq']
      exact hnn _
    · obtain ⟨q, hq⟩ := hup' (ballProj (h y))
      rw [← h.injective (hq.trans (hemisphere_ballProj (one_pow 2) (by simpa using hy)))]
      exact hnn _
  have e2 : y.1 2 ≤ 0 ↔ (h y).1 2 ≤ 0 := by
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨q', hq'⟩ := hlo (ballProj y)
      have e : lower (ballProj y) = y := hemisphere_ballProj neg_one_sq (by simpa using hy)
      rw [← e, hq']
      exact hnp _
    · obtain ⟨q, hq⟩ := hlo' (ballProj (h y))
      rw [← h.injective (hq.trans (hemisphere_ballProj neg_one_sq (by simpa using hy)))]
      exact hnp _
  rcases lt_trichotomy (y.1 2) 0 with h' | h' | h'
  · rw [sign_neg h', sign_neg (not_le.1 fun hc => h'.not_ge (e1.2 hc))]
  · rw [h', le_antisymm (e2.1 h'.le) (e1.1 h'.ge)]
  · rw [sign_pos h', sign_pos (not_le.1 fun hc => h'.not_ge (e2.2 hc))]

/-- The plat glued by `F` is carried onto that glued by `F'` by a homeomorphism that keeps the
sign of the height and is given on the equator by the map `A` of the upper ball. -/
theorem exists_image_plat_sign {u' w' : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {U L A B : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu : ∀ q, u (toBall q) = toBall (U q)) (hw : ∀ q, w (toBall q) = toBall (L q))
    (hu' : ∀ q, u' (toBall q) = toBall q) (hw' : ∀ q, w' (toBall q) = toBall (F' q))
    (hA : ExtendsOverBall A) (hB : ExtendsOverBall B)
    (hAB : ∀ q, A (U.symm q) = F' (B (L.symm q)))
    (hiso : (U.symm.trans A).IsotopicB (Homeomorph.refl _)) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      h.IsotopicB (Homeomorph.refl _) ∧ h '' plat u w = plat u' w' ∧
        (∀ q, h (equator q) = equator (A (U.symm q))) ∧
        ∀ y, SignType.sign ((h y).1 2) = SignType.sign (y.1 2) := by
  obtain ⟨α, hα, hαc⟩ := hA
  obtain ⟨β, hβ, hβc⟩ := hB
  obtain ⟨h, hh, hup, hlo⟩ := exists_isotopicB_refl_plat_apply (U := U) (L := L)
    (U' := Homeomorph.refl _) (L' := F') hu hw hu' hw' hα hβ hAB hiso
  refine ⟨h, hh, ?_, fun q => ?_, sign_apply_two (fun q => ?_) (fun q' => ?_) (fun q => ?_)
    fun q' => ?_⟩
  · rw [plat, plat, image_union]
    refine congrArg₂ (· ∪ ·) ?_ ?_
    · conv_rhs => rw [← hαc]
      simp only [image_image, hup]
    · conv_rhs => rw [← hβc]
      simp only [image_image, hlo]
  · have h1 := hup (toBall (U.symm q))
    rw [hu, U.apply_symm_apply, hα, hu'] at h1
    rw [← hemisphere_of_norm_eq_one (one_pow 2) (q := toBall q) rfl, h1]
    exact hemisphere_of_norm_eq_one _ rfl
  · exact ⟨_, by rw [← u.apply_symm_apply q, hup]⟩
  · exact ⟨u (α.symm (u'.symm q')), by simp [hup]⟩
  · exact ⟨_, by rw [← w.apply_symm_apply q, hlo]⟩
  · exact ⟨w (β.symm (w'.symm q')), by simp [hlo]⟩

/-- The plats of two twist words with fractions `a / n` and `a' / n`, `a'` odd and `a' ≡ a` or
`a a' ≡ 1` modulo `2n`, differ by a homeomorphism isotopic to the identity that multiplies the
sign of the height, and at the points of the plat on the equator that of the first coordinate, by
one sign; `ε` allows for the two ways of writing a fraction. -/
theorem exists_isotopicB_refl_image_platSet_sign (l l' : List ℤ) (ε : ℤˣ)
    (hn0 : (continuedFractionPair l).2 ≠ 0) (hodd : Odd (continuedFractionPair l').1)
    (hn : (continuedFractionPair l').2 = ε * (continuedFractionPair l).2)
    (hc : 2 * (continuedFractionPair l).2 ∣
        ε * (continuedFractionPair l').1 - (continuedFractionPair l).1 ∨
      2 * (continuedFractionPair l).2 ∣
        ε * (continuedFractionPair l').1 * (continuedFractionPair l).1 - 1) :
    ∃ (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (σ : SignType), σ ≠ 0 ∧ h.IsotopicB (Homeomorph.refl _) ∧
        h '' (stereoInv '' platSet (twistWord true l)) =
          stereoInv '' platSet (twistWord true l') ∧
        (∀ y, SignType.sign ((h y).1 2) = σ * SignType.sign (y.1 2)) ∧
        ∀ x ∈ stereoInv '' platSet (twistWord true l), x.1 2 = 0 →
          SignType.sign ((h x).1 0) = σ * SignType.sign (x.1 0) := by
  obtain ⟨D, -, hDs, hD⟩ := exists_plat_platSet
  obtain ⟨u, w, F, hu, hw, hF, hset⟩ := hD l
  obtain ⟨u', w', F', hu', hw', hF', hset'⟩ := hD l'
  set a := (continuedFractionPair l).1
  set n := (continuedFractionPair l).2
  set a' := (ε : ℤ) * (continuedFractionPair l').1
  have ha' : Odd a' := by
    rcases Int.units_eq_one_or ε with e | e <;> simp [a', e, hodd]
  have hF'n : IsGluing F' a' n := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [a', Units.val_one, one_mul] at hn ⊢
      exact hn ▸ hF'
    · have h := hF'.neg
      rw [hn] at h
      simpa [a'] using h
  obtain ⟨hiso, G, b, d, hFG, hG⟩ := hF
  have hFc : MapsTo F corners corners := hFG.mapsTo_corners hG
  suffices key : ∃ (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (σ : SignType), σ ≠ 0 ∧
      h.IsotopicB (Homeomorph.refl _) ∧ h '' plat u w = plat u' w' ∧
      (∀ y, SignType.sign ((h y).1 2) = σ * SignType.sign (y.1 2)) ∧
      ∀ q ∈ corners,
        SignType.sign ((h (equator q)).1 0) = σ * SignType.sign ((equator q).1 0) by
    obtain ⟨h, σ, hσ, hh, himg, hh2, hh0⟩ := key
    have hDi : ∀ x i, i ≠ 3 → SignType.sign ((D x).1 i) = SignType.sign (x.1 i) := fun x i hi => by
      obtain ⟨c, hc, e⟩ := hDs x i hi
      rw [e, sign_mul, sign_pos hc, one_mul]
    have hDi' : ∀ x i, i ≠ 3 → SignType.sign ((D.symm x).1 i) = SignType.sign (x.1 i) :=
      fun x i hi => by rw [← hDi (D.symm x) i hi, D.apply_symm_apply]
    refine ⟨D.symm.trans (h.trans D), σ, hσ, ?_, ?_, fun y => ?_, fun x hx hx2 => ?_⟩
    · have h1 := (Homeomorph.IsotopicB.refl D.symm).trans_homeomorph
        (hh.trans_homeomorph (Homeomorph.IsotopicB.refl D))
      rwa [show D.symm.trans ((Homeomorph.refl _).trans D) = Homeomorph.refl _ from
        Homeomorph.ext D.apply_symm_apply] at h1
    · rw [hset, hset', ← himg]
      simp only [image_image]
      exact image_congr fun q _ => by simp
    · simp only [Homeomorph.trans_apply]
      rw [hDi _ 2 (by decide), hh2, hDi' _ 2 (by decide)]
    · simp only [Homeomorph.trans_apply]
      rw [hset] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hz2 : z.1 2 = 0 := by
        rw [← sign_eq_zero_iff, ← hDi z 2 (by decide), hx2, sign_zero]
      obtain ⟨q, hq, rfl⟩ := exists_corner_of_mem_plat hu hw hFc hz hz2
      rw [D.symm_apply_apply, hDi _ 0 (by decide), hDi _ 0 (by decide), hh0 q hq]
  rcases hc with hc | hc
  · obtain ⟨k, hk⟩ := hc
    obtain ⟨A, GA, hAiso, hA, hAG, hGA, hAq⟩ := exists_shear_mul_apply_corner
      (f := _root_.id) (σ := 1) (2 * k) isTorusMap_id (by simp) (by simp) (Or.inl rfl)
    have hB := extendsOverBall_shear hFG hG hF'n (k := 2 * k) (by rw [hk]; ring) hAG hGA
    obtain ⟨h, hh, himg, heq, hh2⟩ := exists_image_plat_sign (U := Homeomorph.refl _) (L := F)
      hu hw hu' hw' hA hB (fun q => by simp) hAiso
    refine ⟨h, 1, one_ne_zero, hh, himg, fun y => by rw [hh2, one_mul], fun q hq => ?_⟩
    rw [heq, one_mul]
    show SignType.sign ((A (_root_.id q)).1 0) = SignType.sign (q.1 0)
    rw [hAq q hq, one_mul]
  · obtain ⟨m, hm⟩ := hc
    obtain ⟨hFG₁, hG₁⟩ := isTorusMap_flip hFG hG
    obtain ⟨k, hk⟩ : n ∣ a' - d := by
      have hdet := hG.1
      refine ⟨2 * m * d - b * a', ?_⟩
      linear_combination d * hm - a' * hdet
    have hbk : Even (b + k * a) := by
      refine ⟨m, mul_left_cancel₀ hn0 ?_⟩
      linear_combination -hG.1 + hm - a * hk
    obtain ⟨A, GA, hAiso, hA, hAG, hGA, hAq⟩ := exists_shear_mul_apply_corner
      (σ := -1) k hG₁ (by rw [show d + k * n = a' by linarith]; exact ha') hbk (Or.inr rfl)
    have hB := extendsOverBall_shear hFG₁ hG₁ hF'n hk hAG hGA
    obtain ⟨h₀, hh₀, himg₀, hturn⟩ := exists_isotopicB_refl_image_plat_swap u w
    have hs : ∀ p, sphereFlip.symm p = sphereFlip p := fun p => by
      rw [Homeomorph.symm_apply_eq, sphereFlip_sphereFlip]
    have hiso' : ((sphereFlip.trans (F.trans sphereFlip)).symm.trans A).IsotopicB
        (Homeomorph.refl _) := by
      obtain ⟨d', -, hF₁⟩ := IsGluing.exists_flip ⟨hiso, G, b, d, hFG, hG⟩
      have h := hF₁.1.trans_homeomorph hAiso
      rwa [show (sphereFlip.trans (F.trans sphereFlip)).symm.trans A =
          (sphereFlip.trans (F.symm.trans sphereFlip)).trans A from
        Homeomorph.ext fun q => by simp [hs]]
    obtain ⟨h₁, hh₁, himg₁, heq, hh2⟩ := exists_image_plat_sign
      (u := ballFlip.trans (w.trans ballFlip)) (w := ballFlip.trans (u.trans ballFlip))
      (U := sphereFlip.trans (F.trans sphereFlip)) (L := Homeomorph.refl _)
      (fun q => by simp [ballFlip_toBall, hw])
      (fun q => by simp [ballFlip_toBall, hu, sphereFlip_sphereFlip]) hu' hw' hA hB
      (fun q => by simp [hs]) hiso'
    refine ⟨h₀.trans h₁, -1, by decide, hh₀.trans_homeomorph hh₁, ?_, fun y => ?_, fun q hq => ?_⟩
    · rw [← himg₁, ← himg₀, image_image]
      rfl
    · rw [Homeomorph.trans_apply, hh2, hturn, neg_one_mul, ← Left.sign_neg]
      simp [lastTurn]
    · have hfix : h₀ (equator q) = equator q := by
        rw [hturn]
        refine sphere_four_eq ?_ ?_ ?_ ?_ <;> simp [lastTurn, equator, hq.1]
      rw [Homeomorph.trans_apply, hfix, heq, neg_one_mul, ← Left.sign_neg]
      show SignType.sign ((A ((sphereFlip.trans (F.trans sphereFlip)).symm q)).1 0) =
        SignType.sign (-q.1 0)
      rw [show (sphereFlip.trans (F.trans sphereFlip)).symm q =
        (sphereFlip.trans (F.symm.trans sphereFlip)) q by simp [hs],
        ← hFG₁.apply_corner hq, hAq q hq, neg_one_mul]

end Knot.TwoBridgeCover
