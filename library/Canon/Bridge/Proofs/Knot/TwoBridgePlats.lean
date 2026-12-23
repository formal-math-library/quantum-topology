import Canon.Bridge.Proofs.Knot.TwoBridgeCover
import Canon.Lemmas.Knot.SphereDilation
import Canon.Lemmas.TwoBridgeCover.Glue

/-!
# Plats with congruent fractions

The plat of a twist word is a pair of balls with two chords each, glued by a map that is end
isotopic to the torus map whose first column is the fraction `(a, n)`, and isotopic to the
identity.  Composing the gluing map on either side with maps that extend over the balls changes
`a` by multiples of `n`, and exchanging the balls changes it to its inverse modulo `n`.  So two
plats with fractions `(a, n)`, `(a', n)` are carried to one another by a homeomorphism of the
sphere isotopic to the identity when `a' ≡ a` or `a a' ≡ 1` modulo `n`.

## Main results

* `Knot.TwoBridgeCover.exists_isotopicB_refl_image_platSet`
-/

open scoped Manifold ContDiff Real
open Metric Set Function Canon Canon.PlatModel

noncomputable section

namespace Knot.TwoBridgeCover

/-! ### Gluing maps -/

/-- A gluing map: a homeomorphism of the pillowcase that is isotopic to the identity and end
isotopic to a torus map with the first column `(a, n)`. -/
def IsGluing (F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (a n : ℤ) : Prop :=
  F.IsotopicB (Homeomorph.refl _) ∧
    ∃ (G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (b d : ℤ), IsEndIsotopic F G ∧ IsTorusMap G a b n d

variable {F F' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {a a' n : ℤ}

/-- A map end isotopic to a homeomorphism is a homeomorphism. -/
theorem exists_homeomorph_of_isEndIsotopic
    {f g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsEndIsotopic f g) :
    ∃ G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⇑G = g :=
  ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g h.symm.bijective_left)
    h.symm.continuous_left, rfl⟩

theorem IsGluing.neg (h : IsGluing F a n) : IsGluing F (-a) (-n) := by
  obtain ⟨h1, G, b, d, hG, hg⟩ := h
  exact ⟨h1, G, -b, -d, hG, hg.neg⟩

/-- Conjugation by the reflection and inversion take the matrix `(a, b; n, d)` to
`(d, b; n, a)`. -/
theorem isTorusMap_flip {b d : ℤ}
    {G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hG : IsEndIsotopic F G) (hg : IsTorusMap G a b n d) :
    IsEndIsotopic (sphereFlip.trans (F.symm.trans sphereFlip))
        (sphereFlip.trans (G.symm.trans sphereFlip)) ∧
      IsTorusMap (sphereFlip.trans (G.symm.trans sphereFlip)) d b n a := by
  refine ⟨?_, ?_⟩
  · have hflip : MapsTo sphereFlip corners corners := fun p hp =>
      ⟨show -p.1 2 = 0 by rw [hp.1, neg_zero], hp.2⟩
    have hGs : MapsTo G.symm corners corners := hg.symm.mapsTo_corners
    have h5 := hG.symm_comp.comp (IsEndIsotopic.refl G.symm.continuous G.symm.bijective) hGs
    rw [show (F.symm ∘ G) ∘ G.symm = F.symm from funext fun q => by simp] at h5
    have hFs : MapsTo F.symm corners corners :=
      (h5.symm : IsEndIsotopic F.symm (id ∘ G.symm)).mapsTo_corners hg.symm
    have hr := IsEndIsotopic.refl sphereFlip.continuous sphereFlip.bijective
    exact (hr.comp (h5.symm.comp hr hflip) (hFs.comp hflip) :)
  · obtain ⟨hdet, s, s', hs, hs', hx⟩ := hg.symm
    refine ⟨by linarith [hdet], s, s', hs, hs', fun x => ?_⟩
    have hfl : ∀ y : Circle × Circle, sphereFlip (pillow y) = pillow (y.1⁻¹, y.2) := by
      intro y
      have hv : pillowVec y.1⁻¹ y.2 = vec (pillowVec y.1 y.2 0) (pillowVec y.1 y.2 1)
          (-pillowVec y.1 y.2 2) := by
        simp [pillowVec]
      have hn : ‖pillowVec y.1⁻¹ y.2‖ = ‖pillowVec y.1 y.2‖ := by
        rw [hv, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, norm_sq_eq]
        simp
      refine Subtype.ext ?_
      rw [coe_pillow (y.1⁻¹, y.2), hn, hv]
      change vec _ _ _ = _
      ext i
      fin_cases i <;> simp [coe_pillow]
    simp only [Homeomorph.trans_apply, hfl, hx]
    refine congrArg pillow (Prod.ext ?_ ?_) <;>
      simp [torusFun, inv_eq_self_of_sq hs, inv_zpow', mul_comm, zpow_neg]

/-- Conjugation by the reflection and inversion take a gluing map with the column `(a, n)` to one
with a column `(d, n)`, where `d` is inverse to `a` modulo `n`. -/
theorem IsGluing.exists_flip (h : IsGluing F a n) :
    ∃ d, n ∣ a * d - 1 ∧ IsGluing (sphereFlip.trans (F.symm.trans sphereFlip)) d n := by
  obtain ⟨h1, G, b, d, hG, hg⟩ := h
  obtain ⟨hG', hg'⟩ := isTorusMap_flip hG hg
  refine ⟨d, ⟨b, by linarith [hg.1]⟩, ?_, sphereFlip.trans (G.symm.trans sphereFlip), b, a, hG',
    hg'⟩
  have h2 : F.symm.IsotopicB (Homeomorph.refl _) := by
    have h3 := (Homeomorph.IsotopicB.refl F.symm).trans_homeomorph h1.symm
    rw [show F.symm.trans (Homeomorph.refl _) = F.symm from Homeomorph.ext fun _ => rfl,
      show F.symm.trans F = Homeomorph.refl _ from Homeomorph.ext F.apply_symm_apply] at h3
    exact h3
  have h4 := (Homeomorph.IsotopicB.refl sphereFlip).trans_homeomorph
    (h2.trans_homeomorph (Homeomorph.IsotopicB.refl sphereFlip))
  rwa [show sphereFlip.trans ((Homeomorph.refl _).trans sphereFlip) = Homeomorph.refl _ from
    Homeomorph.ext sphereFlip_sphereFlip] at h4

/-- A map isotopic to the identity that extends over the ball and shears the first column. -/
theorem exists_extendsOverBall_shear (k : ℤ) :
    ∃ (A G : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      A.IsotopicB (Homeomorph.refl _) ∧ ExtendsOverBall A ∧ IsEndIsotopic A G ∧
        IsTorusMap G 1 k 0 1 := by
  obtain ⟨f, g, hfg, hg, -, ⟨H, hH, hHb, h0, h1⟩, -⟩ := exists_isEndIsotopic_turn twistCutoff
    continuous_twistCutoff (Real.smoothTransition.one_of_one_le (by norm_num))
    (fun s hs => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))) (-k)
  rw [neg_neg] at hg
  obtain ⟨A, rfl⟩ := exists_homeomorph_of_isEndIsotopic hfg.symm
  obtain ⟨G, rfl⟩ := exists_homeomorph_of_isEndIsotopic hfg
  have hh : ∀ t, IsHomeomorph (H t) := fun t => isHomeomorph_iff_continuous_bijective.2
    ⟨hH.comp (Continuous.prodMk_right t), hHb t⟩
  refine ⟨A, G, Homeomorph.IsotopicB.symm (Homeomorph.isotopic_iff.2
    ⟨⟨fun p => H p.1 p.2, hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)⟩, fun x => congrFun h0 x, fun x => congrFun h1 x, fun t => hh (t : ℝ)⟩),
    ?_, hfg, hg⟩
  have hG' : ExtendsOverBall (A.trans G.symm) :=
    extendsOverBall_of_isEndIsotopic (hfg.symm.symm_comp :)
  have h2 := hG'.trans (extendsOverBall_of_isTorusMap hg)
  rwa [show (A.trans G.symm).trans G = A from Homeomorph.ext fun q => by simp] at h2

/-- A map end isotopic to a shear that takes the first column of one gluing map to that of
another differs from the composite of the two by a map that extends over the ball. -/
theorem extendsOverBall_shear {b d k : ℤ}
    {G A GA : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hFG : IsEndIsotopic F G) (hG : IsTorusMap G a b n d) (h' : IsGluing F' a' n)
    (hk : a' - a = n * k) (hAG : IsEndIsotopic A GA) (hGA : IsTorusMap GA 1 k 0 1) :
    ExtendsOverBall (F.trans (A.trans F'.symm)) := by
  obtain ⟨-, G', b', d', hFG', hG'⟩ := h'
  -- a torus map between two maps end isotopic to the identity
  have hT : IsTorusMap (G.trans (GA.trans G'.symm)) (1 : ℤ) (d' * (b + k * d) - b' * d) 0 1 := by
    have h3 := hG'.symm.comp (hGA.comp hG)
    have e1 : a' = a + k * n := by linarith
    have hd := hG.1
    have hd' := hG'.1
    convert h3 using 1
    · rfl
    · subst e1; linear_combination -hd'
    · ring
    · subst e1; ring
    · subst e1; linear_combination -hd
  have hcomp : IsEndIsotopic (A ∘ F) (GA ∘ G) := hAG.comp hFG (hFG.mapsTo_corners hG)
  have h1 : ExtendsOverBall ((F.trans A).trans (G.trans GA).symm) :=
    extendsOverBall_of_isEndIsotopic
      (IsEndIsotopic.symm_comp (F := G.trans GA) (g := A ∘ F) hcomp.symm :)
  have h2 : ExtendsOverBall (G'.trans F'.symm) :=
    extendsOverBall_of_isEndIsotopic (hFG'.symm_comp :)
  have h4 := (h1.trans (extendsOverBall_of_isTorusMap hT)).trans h2
  convert h4 using 1
  exact Homeomorph.ext fun q => by simp

/-- Gluing maps with first columns congruent modulo the common second entry differ by maps that
extend over the balls. -/
theorem IsGluing.exists_extendsOverBall (h : IsGluing F a n) (h' : IsGluing F' a' n)
    (ha : n ∣ a' - a) :
    ∃ A B : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      A.IsotopicB (Homeomorph.refl _) ∧ ExtendsOverBall A ∧ ExtendsOverBall B ∧
        ∀ q, A (F q) = F' (B q) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨-, G, b, d, hFG, hG⟩ := h
  obtain ⟨A, GA, hA, hAext, hAG, hGA⟩ := exists_extendsOverBall_shear k
  exact ⟨A, F.trans (A.trans F'.symm), hA, hAext,
    extendsOverBall_shear hFG hG h' hk hAG hGA, fun q => by simp⟩

/-! ### The gluing map of a twist word -/

/-- A continuous family of bijections of the sphere starting at the identity ends at a
homeomorphism isotopic to the identity. -/
theorem exists_isotopicB_refl_of_family
    {H : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hH : Continuous (uncurry H)) (hb : ∀ t, Bijective (H t)) (h0 : H 0 = id) :
    ∃ T : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⇑T = H 1 ∧ T.IsotopicB (Homeomorph.refl _) := by
  have hh : ∀ t, IsHomeomorph (H t) := fun t => isHomeomorph_iff_continuous_bijective.2
    ⟨hH.comp (Continuous.prodMk_right t), hb t⟩
  exact ⟨(hh 1).homeomorph _, rfl, Homeomorph.IsotopicB.symm (Homeomorph.isotopic_iff.2
    ⟨⟨fun p => H (p.1 : ℝ) p.2, hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)⟩, fun x => congrFun h0 x, fun x => rfl, fun t => hh (t : ℝ)⟩)⟩

/-- The turn of the sphere about its vertical axis through the angle `t`. -/
def axisTurn (t : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  spherePt (Real.cos t * p.1 0 - Real.sin t * p.1 1) (Real.sin t * p.1 0 + Real.cos t * p.1 1)
    (p.1 2) (by
      linear_combination sum_sq_sphere p +
        (p.1 0 ^ 2 + p.1 1 ^ 2) * Real.sin_sq_add_cos_sq t)

/-- The quarter turn of the pillowcase is isotopic to the identity. -/
theorem exists_isotopicB_refl_quarterMap :
    ∃ Q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⇑Q = quarterMap ∧ Q.IsotopicB (Homeomorph.refl _) := by
  have hc : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      axisTurn (p.1 * (π / 2)) p.2 := by
    refine Continuous.subtype_mk (continuous_vec ?_ ?_ ?_) _ <;> fun_prop
  have hb : ∀ t, Bijective (axisTurn t) := fun t => by
    have h : ∀ s u p, axisTurn s (axisTurn u p) = axisTurn (s + u) p := fun s u p => by
      refine sphere_eq ?_ ?_ ?_ <;>
        simp only [axisTurn, spherePt, vec_apply_zero, vec_apply_one, vec_apply_two,
          Real.cos_add, Real.sin_add] <;> ring
    have h0 : ∀ p, axisTurn 0 p = p := fun p => by
      refine sphere_eq ?_ ?_ ?_ <;> simp [axisTurn, spherePt]
    exact bijective_iff_has_inverse.2 ⟨axisTurn (-t),
      fun p => by rw [h, neg_add_cancel, h0], fun p => by rw [h, add_neg_cancel, h0]⟩
  obtain ⟨T, hT, hiso⟩ := exists_isotopicB_refl_of_family
    (H := fun t => axisTurn (t * (π / 2))) hc (fun t => hb _)
    (funext fun p => by refine sphere_eq ?_ ?_ ?_ <;> simp [axisTurn, spherePt])
  refine ⟨T, hT.trans (funext fun p => ?_), hiso⟩
  refine sphere_eq ?_ ?_ ?_ <;> simp [axisTurn, spherePt, quarterMap]

/-- A map of the sphere is determined by the map of the plane that it extends. -/
theorem IsPlaneExtension.unique {f : ℝ × ℝ → ℝ × ℝ}
    {G G' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsPlaneExtension f G) (h' : IsPlaneExtension f G') : G = G' := funext fun q => by
  rcases eq_northPole_or_exists_planePt q with rfl | ⟨x, rfl⟩
  · rw [h.1, h'.1]
  · rw [h.2, h'.2]

/-- A half twist of the plane extends to a homeomorphism of the sphere isotopic to the
identity. -/
theorem exists_isotopicB_refl_planeTwist (h : Bool) (k : ℤ) :
    ∃ T : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsPlaneExtension (planeTwist (bandCentre h) k) T ∧ T.IsotopicB (Homeomorph.refl _) := by
  obtain ⟨f, g, -, -, hN, ⟨H, hH, hb, h0, h1⟩, hf⟩ := exists_isEndIsotopic_turn twistCutoff
    continuous_twistCutoff (Real.smoothTransition.one_of_one_le (by norm_num))
    (fun s hs => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))) k
  obtain ⟨T, hT, hiso⟩ := exists_isotopicB_refl_of_family hH hb h0
  have hTe : IsPlaneExtension (planeTwist (0, -1) k) T := by
    rw [hT, h1]
    exact ⟨hN, fun x => (hf x).trans rfl⟩
  cases h
  · obtain ⟨Q, hQ, hQiso⟩ := exists_isotopicB_refl_quarterMap
    have hQe : IsPlaneExtension quarterTurn Q := hQ ▸ isPlaneExtension_quarterMap
    refine ⟨((Q.trans Q).trans Q).trans (T.trans Q), ?_, ?_⟩
    · have h2 := hQe.comp (hTe.comp (hQe.comp (hQe.comp hQe)))
      refine ⟨h2.1, fun x => (h2.2 x).trans (congrArg planePt ?_)⟩
      simp only [Function.comp_apply, quarterTurn_apply, neg_neg]
      rw [← quarterTurn_apply]
      exact planeTwist_vertical_eq k x
    · have h2 := ((hQiso.trans_homeomorph hQiso).trans_homeomorph hQiso).trans_homeomorph
        (hiso.trans_homeomorph hQiso)
      exact h2
  · exact ⟨T, hTe, hiso⟩

/-- The twist word extends to a gluing map with the fraction as its column. -/
theorem exists_isGluing_twistWord (l : List ℤ) :
    ∃ F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsPlaneExtension (twistWord true l) F ∧ IsGluing F (continuedFractionPair l).1 (continuedFractionPair l).2 := by
  have key : ∀ (h : Bool) (l : List ℤ),
      ∃ F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        IsPlaneExtension (twistWord h l) F ∧ F.IsotopicB (Homeomorph.refl _) := by
    intro h l
    induction l generalizing h with
    | nil =>
      cases h
      · obtain ⟨Q, hQ, hQiso⟩ := exists_isotopicB_refl_quarterMap
        exact ⟨Q, hQ ▸ isPlaneExtension_quarterMap, hQiso⟩
      · exact ⟨Homeomorph.refl _, ⟨rfl, fun x => rfl⟩, Homeomorph.IsotopicB.refl _⟩
    | cons e l ih =>
      obtain ⟨F, hF, hFiso⟩ := ih !h
      obtain ⟨T, hT, hTiso⟩ := exists_isotopicB_refl_planeTwist h (bandPower h e)
      exact ⟨F.trans T, hT.comp hF, hFiso.trans_homeomorph hTiso⟩
  obtain ⟨F, hF, hFiso⟩ := key true l
  obtain ⟨F', g, b, d, hF', hFg, hg⟩ := exists_extension_twistWord true l
  obtain ⟨G, rfl⟩ := exists_homeomorph_of_isEndIsotopic hFg
  rw [← hF.unique hF'] at hFg
  exact ⟨F, hF, hFiso, G, b, d, hFg, by simpa using hg⟩

/-! ### The plats of twist words -/

/-- A homeomorphism of the sphere that preserves a hemisphere is a homeomorphism of the ball in
the coordinates of this hemisphere. -/
theorem exists_ballHomeomorph {ε : ℝ} (hε : ε ^ 2 = 1)
    (U : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hU : ∀ x, 0 ≤ ε * (U x).1 2 ↔ 0 ≤ ε * x.1 2) :
    ∃ u : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ q, hemisphere ε hε (u q) = U (hemisphere ε hε q) := by
  have hmem : ∀ q, 0 ≤ ε * (hemisphere ε hε q).1 2 := fun q => by
    rw [hemisphere_apply_two, ← mul_assoc, ← sq, hε, one_mul]
    exact Real.sqrt_nonneg _
  refine ⟨{ toFun := fun q => ballProj (U (hemisphere ε hε q)),
            invFun := fun q => ballProj (U.symm (hemisphere ε hε q)),
            left_inv := fun q => ?_, right_inv := fun q => ?_,
            continuous_toFun :=
              continuous_ballProj.comp (U.continuous.comp (continuous_hemisphere hε)),
            continuous_invFun :=
              continuous_ballProj.comp (U.symm.continuous.comp (continuous_hemisphere hε)) },
    fun q => hemisphere_ballProj hε ((hU _).2 (hmem q))⟩
  · simp only
    rw [hemisphere_ballProj hε ((hU _).2 (hmem q)), U.symm_apply_apply, ballProj_hemisphere]
  · simp only
    rw [hemisphere_ballProj hε ((hU _).1 (by rw [U.apply_symm_apply]; exact hmem q)),
      U.apply_symm_apply, ballProj_hemisphere]

/-- In suitable coordinates of the sphere, the plats of twist words are plats glued by gluing maps
with the fraction as column.  The change of coordinates is isotopic to the identity. -/
theorem exists_plat_platSet :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      D.IsotopicB (Homeomorph.refl _) ∧
      (∀ x i, i ≠ 3 → ∃ c : ℝ, 0 < c ∧ (D x).1 i = c * x.1 i) ∧ ∀ l : List ℤ, ∃ (u w : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∀ q, u (toBall q) = toBall q) ∧ (∀ q, w (toBall q) = toBall (F q)) ∧
          IsGluing F (continuedFractionPair l).1 (continuedFractionPair l).2 ∧
          stereoInv '' platSet (twistWord true l) = D '' plat u w := by
  obtain ⟨D, hDiso, hDpole, hD⟩ := exists_isotopicB_refl_dilation (Real.sqrt_pos.2 two_pos)
  replace hD : ∀ q, D (stereoInv q) = stereoInv (shrink.symm q) := fun q => by
    rw [hD, shrink.eq_symm_apply.2 (inv_smul_smul₀ (Real.sqrt_ne_zero'.2 two_pos) q)]
  refine ⟨D, hDiso, fun x i hi => ?_, fun l => ?_⟩
  · rcases eq_or_ne x spherePole with rfl | hx
    · exact ⟨1, one_pos, by rw [hDpole, one_mul]⟩
    obtain ⟨u, rfl⟩ : x ∈ range stereoInv := range_stereoInv_eq_compl_pole ▸ hx
    obtain ⟨q, rfl⟩ := shrink.surjective u
    rw [hD, shrink.symm_apply_apply]
    refine ⟨√2 * ((‖shrink q‖ ^ 2 + 1) / (‖q‖ ^ 2 + 1)), by positivity, ?_⟩
    rw [stereoInv_apply, stereoInv_apply]
    fin_cases i
    iterate 3
      simp only [shrink_apply, Matrix.cons_val, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      field_simp
    exact absurd rfl hi
  obtain ⟨F, hF, hgl⟩ := exists_isGluing_twistWord l
  set f := twistWord true l
  obtain ⟨U, hU, hUpole, hUsign⟩ :=
    exists_sphereHomeomorph straighten.toHomeomorph straighten_apply_two
  obtain ⟨L, hL, hLpole, hLsign⟩ :=
    exists_sphereHomeomorph (lowerMap f).toHomeomorph (lowerMap_apply_two f)
  have hUeq : ∀ q, U (equator q) = equator q := fun q => by
    rcases eq_northPole_or_exists_planePt q with rfl | ⟨x, rfl⟩
    · rw [equator_northPole, hUpole]
    · rw [equator_planePt, hU]
      congr 2
      change straighten _ = _
      rw [straighten_apply, vec_apply_two, verticalStretch_zero, one_mul]
      rfl
  have hLeq : ∀ q, L (equator q) = equator (F q) := fun q => by
    rcases eq_northPole_or_exists_planePt q with rfl | ⟨x, rfl⟩
    · rw [hF.1, equator_northPole, hLpole]
    · rw [hF.2, equator_planePt, equator_planePt, hL]
      congr 2
      change lowerMap f _ = _
      rw [lowerMap_apply, planeLift_apply]
      simp [straighten_apply, verticalStretch_zero, vec]
  obtain ⟨u, hu⟩ := exists_ballHomeomorph (one_pow 2) U fun x => by simpa using (hUsign x).1
  obtain ⟨w, hw⟩ := exists_ballHomeomorph neg_one_sq L fun x => by simpa using (hLsign x).2
  have hbd : ∀ {ε : ℝ} (hε : ε ^ 2 = 1) (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      hemisphere ε hε (toBall q) = equator q := fun hε q => hemisphere_of_norm_eq_one hε rfl
  refine ⟨u, w, F, fun q => hemisphere_injective (one_pow 2) ?_,
    fun q => hemisphere_injective neg_one_sq ?_, hgl, ?_⟩
  · rw [hu, hbd, hUeq]
  · rw [hw, hbd, hLeq, hbd]
  · -- the chords are the halves of the two circles
    have hcup : ∀ {ε : ℝ} (hε : ε ^ 2 = 1),
        hemisphere ε hε '' ballChords = cupCircles ∩ {x | 0 ≤ ε * x.1 2} := fun {ε} hε => by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        refine ⟨(hemisphere_mem_cupCircles_iff hε q).2 hq, ?_⟩
        rw [Set.mem_ofPred_eq, hemisphere_apply_two, ← mul_assoc, ← sq, hε, one_mul]
        exact Real.sqrt_nonneg _
      · rintro ⟨hx, hx2⟩
        obtain ⟨q, rfl⟩ := exists_hemisphere_eq hε hx2
        exact ⟨q, (hemisphere_mem_cupCircles_iff hε q).1 hx, rfl⟩
    have h1 : upper '' (u '' ballChords) = U '' (stereoInv ∘ shrink '' (cups ∩ {q | 0 ≤ q 2})) := by
      have h := image_cups_half 1
      simp only [one_mul] at h
      rw [h, image_image]
      simp only [hu]
      rw [← image_image U, hcup (one_pow 2)]
      simp
    have h2 : lower '' (w '' ballChords) = L '' (stereoInv ∘ shrink '' (cups ∩ {q | q 2 ≤ 0})) := by
      have h := image_cups_half (-1)
      simp only [neg_mul, one_mul, neg_nonneg] at h
      rw [h, image_image]
      simp only [hw]
      rw [← image_image L, hcup neg_one_sq]
      simp
    rw [plat, h1, h2, platSet, image_union, image_union]
    simp only [image_image]
    congr 1 <;> refine image_congr fun q _ => ?_
    · simp [hU, hD]
    · simp [hL, hD]

/-- The plats of two twist words whose fractions are `a / n` and `a' / n` with `a' ≡ a` or
`a a' ≡ 1` modulo `n` differ by a homeomorphism of the sphere isotopic to the identity; the sign
`ε` allows for the two ways of writing a fraction. -/
theorem exists_isotopicB_refl_image_platSet (l l' : List ℤ) (ε : ℤˣ)
    (hn : (continuedFractionPair l').2 = ε * (continuedFractionPair l).2)
    (ha : (continuedFractionPair l).2 ∣ ε * (continuedFractionPair l').1 - (continuedFractionPair l).1 ∨
      (continuedFractionPair l).2 ∣
        ε * (continuedFractionPair l').1 * (continuedFractionPair l).1 - 1) :
    ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      h.IsotopicB (Homeomorph.refl _) ∧
        h '' (stereoInv '' platSet (twistWord true l)) =
          stereoInv '' platSet (twistWord true l') := by
  obtain ⟨D, -, -, hD⟩ := exists_plat_platSet
  obtain ⟨u, w, F, hu, hw, hF, hset⟩ := hD l
  obtain ⟨u', w', F', hu', hw', hF', hset'⟩ := hD l'
  set a := (continuedFractionPair l).1
  set n := (continuedFractionPair l).2
  have hF'n : IsGluing F' (ε * (continuedFractionPair l').1) n := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [Units.val_one, one_mul] at hn ⊢
      exact hn ▸ hF'
    · have h := hF'.neg
      rw [hn] at h
      simpa using h
  suffices h : ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      h.IsotopicB (Homeomorph.refl _) ∧ h '' plat u w = plat u' w' by
    obtain ⟨h, hh, himg⟩ := h
    refine ⟨D.symm.trans (h.trans D), ?_, ?_⟩
    · have h1 := (Homeomorph.IsotopicB.refl D.symm).trans_homeomorph
        (hh.trans_homeomorph (Homeomorph.IsotopicB.refl D))
      rwa [show D.symm.trans ((Homeomorph.refl _).trans D) = Homeomorph.refl _ from
        Homeomorph.ext D.apply_symm_apply] at h1
    · rw [hset, hset', ← himg]
      simp only [image_image]
      exact image_congr fun q _ => by simp
  rcases ha with ha | ha
  · obtain ⟨A, B, hAiso, hA, hB, hAB⟩ := hF.exists_extendsOverBall hF'n ha
    refine exists_isotopicB_refl_image_plat (U := Homeomorph.refl _) (L := F)
      (U' := Homeomorph.refl _) (L' := F') hu hw hu' hw' hA hB (fun q => ?_) ?_
    · have h := hAB (F.symm q)
      rw [F.apply_symm_apply] at h
      exact h
    · exact hAiso
  · obtain ⟨d, had, hF₁⟩ := hF.exists_flip
    have hd : n ∣ ε * (continuedFractionPair l').1 - d := by
      have h1 := (ha.mul_right d).sub (had.mul_left (ε * (continuedFractionPair l').1))
      have e : (ε : ℤ) * (continuedFractionPair l').1 - d = (ε * (continuedFractionPair l').1 * a - 1) * d -
          ε * (continuedFractionPair l').1 * (a * d - 1) := by ring
      rw [e]
      exact h1
    obtain ⟨A, B, hAiso, hA, hB, hAB⟩ := hF₁.exists_extendsOverBall hF'n hd
    obtain ⟨h₀, hh₀, himg₀, -⟩ := exists_isotopicB_refl_image_plat_swap u w
    have hiso : ((sphereFlip.trans (F.trans sphereFlip)).symm.trans
        (A.trans (Homeomorph.refl _))).IsotopicB (Homeomorph.refl _) := by
      have h := hF₁.1.trans_homeomorph hAiso
      rwa [show (sphereFlip.trans (F.trans sphereFlip)).symm.trans (A.trans (Homeomorph.refl _)) =
          (sphereFlip.trans (F.symm.trans sphereFlip)).trans A from Homeomorph.ext fun q => by
        have hs : sphereFlip.symm q = sphereFlip q := by
          rw [Homeomorph.symm_apply_eq, sphereFlip_sphereFlip]
        simp only [Homeomorph.trans_apply, Homeomorph.symm_trans_apply, Homeomorph.refl_apply, hs,
          id_eq]
        congr 1]
    obtain ⟨h₁, hh₁, himg₁⟩ := exists_isotopicB_refl_image_plat
      (u := ballFlip.trans (w.trans ballFlip)) (l := ballFlip.trans (u.trans ballFlip))
      (U := sphereFlip.trans (F.trans sphereFlip)) (L := Homeomorph.refl _)
      (U' := Homeomorph.refl _) (L' := F')
      (fun q => by simp [ballFlip_toBall, hw])
      (fun q => by simp [ballFlip_toBall, hu, sphereFlip_sphereFlip]) hu' hw' hA hB
      (fun q => by
        have hs : ∀ p, sphereFlip.symm p = sphereFlip p := fun p => by
          rw [Homeomorph.symm_apply_eq, sphereFlip_sphereFlip]
        have h := hAB q
        simp only [Homeomorph.trans_apply, Homeomorph.symm_trans_apply, hs, Homeomorph.refl_apply,
          Homeomorph.refl_symm, id_eq] at h ⊢
        exact h) hiso
    refine ⟨h₀.trans h₁, hh₀.trans_homeomorph hh₁, ?_⟩
    rw [← himg₁, ← himg₀, image_image]
    rfl

end Knot.TwoBridgeCover
