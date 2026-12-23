import Canon.Knot.TwoBridge
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Knot.TwoBridgeNumber
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.TwoBridgeCover.LensCover
import Canon.Lemmas.TwoBridgeCover.Twist

/-!
# The lens space doubly covers the sphere along a two-bridge knot

A knot `b(p, m)` given by a rational tangle lies on the plat of the twist word of a continued
fraction.  On the plane through the four ends the word is, up to an isotopy relative to these
ends, induced by a matrix of the torus whose first column is the fraction.  So the sphere is
doubly covered, with branching along the plat, by the lens space `L(p, m)`.

## Main results

* `Knot.isTwoBridge_toSphere_of_isTwoBridgeOfType`: a knot drawn as `b(p, m)`, with odd `p > 1`,
  is the two-bridge knot `b(p, m)` of the 3-sphere.
-/

open scoped Manifold ContDiff Real
open Metric Set Canon Canon.PlatModel

noncomputable section

namespace Knot.TwoBridgeCover

/-! ### The plane inside the sphere -/

/-- The shrinking of space by the factor `1 / √2`, which carries the four ends into the unit
sphere. -/
def shrink : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  Homeomorph.smulOfNeZero (√2)⁻¹ (inv_ne_zero (Real.sqrt_ne_zero'.2 two_pos))

theorem shrink_apply (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : shrink q i = q i / √2 := by
  simp [shrink, div_eq_inv_mul]

theorem norm_sq_shrink (q : EuclideanSpace ℝ (Fin 3)) :
    ‖shrink q‖ ^ 2 = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) / 2 := by
  rw [norm_sq_eq, shrink_apply, shrink_apply, shrink_apply]
  simp only [div_pow, Real.sq_sqrt two_pos.le]
  ring

theorem equator_planePt (x : ℝ × ℝ) :
    equator (planePt x) = stereoInv (shrink (vec x.1 x.2 0)) := by
  refine Subtype.ext ?_
  rw [stereoInv_apply, norm_sq_shrink]
  have h : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt two_pos.le
  ext i
  fin_cases i <;> simp [equator, planePt, spherePt, shrink_apply] <;> field_simp <;>
    first
    | linear_combination x.1 * h2
    | linear_combination x.2 * h2

theorem equator_northPole : equator northPole = spherePole := by
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [equator, northPole, spherePt, spherePole]

theorem equator_injective : Function.Injective equator := by
  intro q q' h
  have h' : ∀ i, (equator q).1 i = (equator q').1 i := fun i => by rw [h]
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · simpa [equator] using h' 0
  · simpa [equator] using h' 1
  · simpa [equator] using h' 3

/-- A point of the 2-sphere is the pole or comes from the plane. -/
theorem eq_northPole_or_exists_planePt (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    q = northPole ∨ ∃ x, planePt x = q := by
  by_cases h : equator q = spherePole
  · exact Or.inl (equator_injective (h.trans equator_northPole.symm))
  obtain ⟨u, hu⟩ : equator q ∈ range stereoInv := range_stereoInv_eq_compl_pole ▸ h
  obtain ⟨v, rfl⟩ := shrink.surjective u
  have hv : v 2 = 0 := by
    have := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => y.1 2) hu
    simp only [stereoInv_apply, equator, shrink_apply] at this
    have hd : ‖shrink v‖ ^ 2 + 1 ≠ 0 := by positivity
    simpa [hd] using this
  refine Or.inr ⟨(v 0, v 1), equator_injective ?_⟩
  rw [equator_planePt, ← hu]
  congr 2
  rw [← hv, ← eq_vec]

/-- The map `F` of the 2-sphere fixes the pole and is `f` on the plane. -/
def IsPlaneExtension (f : ℝ × ℝ → ℝ × ℝ)
    (F : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Prop :=
  F northPole = northPole ∧ ∀ x, F (planePt x) = planePt (f x)

theorem IsPlaneExtension.comp {f f' : ℝ × ℝ → ℝ × ℝ}
    {F F' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsPlaneExtension f F) (h' : IsPlaneExtension f' F') :
    IsPlaneExtension (f ∘ f') (F ∘ F') :=
  ⟨by rw [Function.comp_apply, h'.1, h.1], fun x => by
    rw [Function.comp_apply, h'.2, h.2, Function.comp_apply]⟩

theorem isPlaneExtension_quarterMap : IsPlaneExtension quarterTurn quarterMap := by
  refine ⟨sphere_eq ?_ ?_ ?_, fun x => sphere_eq ?_ ?_ ?_⟩
  all_goals simp [quarterMap, northPole, planePt, spherePt]
  all_goals ring_nf

/-! ### The matrix of a twist word -/

theorem continuous_twistCutoff : Continuous twistCutoff :=
  Real.smoothTransition.continuous.comp (by fun_prop)

/-- A power of the horizontal half twist is a shear up to isotopy. -/
theorem exists_extension_horizontal (k : ℤ) : ∃ F g, IsPlaneExtension (planeTwist (0, -1) k) F ∧
    IsEndIsotopic F g ∧ IsTorusMap g 1 (-k) 0 1 := by
  obtain ⟨f, g, hfg, hg, hN, -, hf⟩ := exists_isEndIsotopic_turn twistCutoff continuous_twistCutoff
    (Real.smoothTransition.one_of_one_le (by norm_num))
    (fun s hs => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))) k
  exact ⟨f, g, ⟨hN, fun x => (hf x).trans rfl⟩, hfg, hg⟩

theorem planeTwist_vertical_eq (k : ℤ) (x : ℝ × ℝ) :
    quarterTurn (planeTwist (0, -1) k (x.2, -x.1)) = planeTwist (1, 0) k x := by
  have h : (x.2 - 0) ^ 2 + (-x.1 - -1) ^ 2 = (x.1 - 1) ^ 2 + (x.2 - 0) ^ 2 := by ring
  simp only [planeTwist_apply, twistFun, quarterTurn_apply, h]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- A power of the vertical half twist is a shear up to isotopy. -/
theorem exists_extension_vertical (k : ℤ) : ∃ F g, IsPlaneExtension (planeTwist (1, 0) k) F ∧
    IsEndIsotopic F g ∧ IsTorusMap g 1 0 k 1 := by
  obtain ⟨F, g, hF, hFg, hg⟩ := exists_extension_horizontal k
  have hQ := IsEndIsotopic.refl continuous_quarterMap bijective_quarterMap
  have hc := mapsTo_quarterMap
  refine ⟨quarterMap ∘ F ∘ quarterMap ∘ quarterMap ∘ quarterMap,
    quarterMap ∘ g ∘ quarterMap ∘ quarterMap ∘ quarterMap, ?_,
    hQ.comp (hFg.comp (hQ.comp (hQ.comp hQ hc) (hc.comp hc)) (hc.comp (hc.comp hc)))
      ((hFg.mapsTo_corners hg).comp (hc.comp (hc.comp hc))), ?_⟩
  · have h := isPlaneExtension_quarterMap.comp (hF.comp (isPlaneExtension_quarterMap.comp
      (isPlaneExtension_quarterMap.comp isPlaneExtension_quarterMap)))
    refine ⟨h.1, fun x => (h.2 x).trans (congrArg planePt ?_)⟩
    simp only [Function.comp_apply, quarterTurn_apply, neg_neg]
    rw [← quarterTurn_apply]
    exact planeTwist_vertical_eq k x
  · have h := isTorusMap_quarterMap.comp (hg.comp (isTorusMap_quarterMap.comp
      (isTorusMap_quarterMap.comp isTorusMap_quarterMap)))
    convert h using 1 <;> ring

/-- The twist word is, up to isotopy, induced by a matrix whose first column is the fraction. -/
theorem exists_extension_twistWord (h : Bool) (l : List ℤ) :
    ∃ F g, ∃ b d : ℤ, IsPlaneExtension (twistWord h l) F ∧ IsEndIsotopic F g ∧
      IsTorusMap g (if h then continuedFractionPair l else (continuedFractionPair l).swap).1 b
        (if h then continuedFractionPair l else (continuedFractionPair l).swap).2 d := by
  induction l generalizing h with
  | nil =>
    cases h
    · exact ⟨quarterMap, quarterMap, -1, 0, isPlaneExtension_quarterMap,
        IsEndIsotopic.refl continuous_quarterMap bijective_quarterMap, isTorusMap_quarterMap⟩
    · exact ⟨id, id, 0, 1, ⟨rfl, fun x => rfl⟩, IsEndIsotopic.refl continuous_id
        Function.bijective_id, isTorusMap_id⟩
  | cons e l ih =>
    obtain ⟨F, g, b, d, hF, hFg, hg⟩ := ih !h
    cases h
    · obtain ⟨T, t, hT, hTt, ht⟩ := exists_extension_vertical e
      refine ⟨T ∘ F, t ∘ g, 1 * b + 0 * d, e * b + 1 * d, hT.comp hF,
        hTt.comp hFg (hFg.mapsTo_corners hg), ?_⟩
      convert ht.comp hg using 1 <;> simp [continuedFractionPair]
    · obtain ⟨T, t, hT, hTt, ht⟩ := exists_extension_horizontal (-e)
      refine ⟨T ∘ F, t ∘ g, 1 * b + -(-e) * d, 0 * b + 1 * d, hT.comp hF,
        hTt.comp hFg (hFg.mapsTo_corners hg), ?_⟩
      convert ht.comp hg using 1 <;> simp [continuedFractionPair]; ring

/-! ### The covering of the sphere along a plat -/

theorem mem_cupCircles_stereoInv_iff (q : EuclideanSpace ℝ (Fin 3)) :
    stereoInv (shrink q) ∈ cupCircles ↔ q ∈ cups := by
  have h := norm_sq_shrink q
  have h1 : ‖shrink q‖ ^ 2 + 1 ≠ 0 := by positivity
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt two_pos.le
  simp only [cupCircles, cups, Set.mem_ofPred_eq, stereoInv_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val, shrink_apply, div_eq_zero_iff, h1, or_false]
  constructor
  · rintro ⟨hy, hn⟩
    have hn' : ‖shrink q‖ ^ 2 = 1 := by linarith
    rw [hn'] at hy h
    field_simp at hy
    rw [h2] at hy
    constructor <;> nlinarith
  · rintro ⟨hxz, hy⟩
    have hn' : ‖shrink q‖ ^ 2 = 1 := by rw [h]; linarith
    refine ⟨?_, by linarith⟩
    rw [hn']
    field_simp
    nlinarith

/-- The two half spaces of the cups go to the two halves of the circles. -/
theorem image_cups_half (ε : ℝ) :
    (stereoInv ∘ shrink) '' (cups ∩ {q | 0 ≤ ε * q 2}) = cupCircles ∩ {x | 0 ≤ ε * x.1 2} := by
  have hsign : ∀ q, 0 ≤ ε * (stereoInv (shrink q)).1 2 ↔ 0 ≤ ε * q 2 := fun q => by
    rw [stereoInv_apply]
    simp only [Matrix.cons_val, shrink_apply]
    have hd : (0 : ℝ) < 2 / √2 / (‖shrink q‖ ^ 2 + 1) := by positivity
    rw [show ε * (2 * (q 2 / √2) / (‖shrink q‖ ^ 2 + 1)) =
      (2 / √2 / (‖shrink q‖ ^ 2 + 1)) * (ε * q 2) by ring]
    exact mul_nonneg_iff_of_pos_left hd
  ext x
  constructor
  · rintro ⟨q, ⟨hq, hq2⟩, rfl⟩
    exact ⟨(mem_cupCircles_stereoInv_iff q).2 hq, (hsign q).2 hq2⟩
  · rintro ⟨hx, hx2⟩
    have hne : x ≠ spherePole := by
      rintro rfl
      simpa [spherePole] using hx.2
    obtain ⟨u, rfl⟩ : x ∈ range stereoInv := range_stereoInv_eq_compl_pole ▸ hne
    obtain ⟨q, rfl⟩ := shrink.surjective u
    exact ⟨q, ⟨(mem_cupCircles_stereoInv_iff q).1 hx, (hsign q).1 hx2⟩, rfl⟩

/-- A homeomorphism of space that keeps the height gives one of the sphere that keeps the sign
of the third coordinate. -/
theorem exists_sphereHomeomorph (φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ q, φ q 2 = q 2) :
    ∃ ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ q, ψ (stereoInv (shrink q)) = stereoInv (shrink (φ q))) ∧
        ψ spherePole = spherePole ∧
        ∀ x, (0 ≤ (ψ x).1 2 ↔ 0 ≤ x.1 2) ∧ ((ψ x).1 2 ≤ 0 ↔ x.1 2 ≤ 0) := by
  obtain ⟨ψ, hψ, hpole⟩ := exists_homeomorph_sphere_stereoInv (shrink.symm.trans (φ.trans shrink))
  have hψ' : ∀ q, ψ (stereoInv (shrink q)) = stereoInv (shrink (φ q)) := fun q => by
    rw [hψ]
    simp
  refine ⟨ψ, hψ', hpole, fun x => ?_⟩
  rcases eq_or_ne x spherePole with rfl | hx
  · rw [hpole]
    exact ⟨Iff.rfl, Iff.rfl⟩
  obtain ⟨u, rfl⟩ : x ∈ range stereoInv := range_stereoInv_eq_compl_pole ▸ hx
  obtain ⟨q, rfl⟩ := shrink.surjective u
  rw [hψ', stereoInv_apply, stereoInv_apply]
  simp only [Matrix.cons_val, shrink_apply, hφ]
  have hd : ∀ r : EuclideanSpace ℝ (Fin 3), (0 : ℝ) < 2 / √2 / (‖r‖ ^ 2 + 1) := fun r => by
    positivity
  have e : ∀ r : EuclideanSpace ℝ (Fin 3), 2 * (q 2 / √2) / (‖r‖ ^ 2 + 1) =
      2 / √2 / (‖r‖ ^ 2 + 1) * q 2 := fun r => by ring
  refine ⟨?_, ?_⟩
  · rw [e, e, mul_nonneg_iff_of_pos_left (hd _), mul_nonneg_iff_of_pos_left (hd _)]
  · rw [e, e, ← neg_nonneg, ← mul_neg, mul_nonneg_iff_of_pos_left (hd _),
      ← neg_nonneg (a := _ * q 2),
      ← mul_neg, mul_nonneg_iff_of_pos_left (hd _)]

theorem verticalStretch_zero : verticalStretch 0 = 1 := by
  simp [verticalStretch, heightCutoff]

/-- The sphere is doubly covered by a lens space, branched along the shrunk plat of a twist word,
the classes of the two solid tori lying over the two hemispheres and the torus between them over
the pillowcase. -/
theorem exists_cover_shrink_platSet {n : ℕ} (hn : 0 < n) {a b d : ℤ}
    {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
    {F g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hF : IsPlaneExtension f F) (hFg : IsEndIsotopic F g) (hg : IsTorusMap g a b n d) :
    ∃ Ψ : Manifold3.LensSpace n (-d) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold3.IsDoubleBranchedCover Ψ ((stereoInv ∘ shrink) '' platSet f) ∧ Continuous Ψ ∧
      (∀ e e', Ψ e = Ψ e' ↔ e' = e ∨ e' = lensConj n (-d) e) ∧
      Ψ '' {e | lensConj n (-d) e = e} = (stereoInv ∘ shrink) '' platSet f ∧
      (∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ →
          0 ≤ (Ψ (Manifold3.LensSpace.mk n (-d) x)).1 2) ∧
      (∀ x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ →
          (Ψ (Manifold3.LensSpace.mk n (-d) x)).1 2 ≤ 0) ∧
      ∃ s s' : Circle, ∀ (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (u v : Circle),
        ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ →
        (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ : ℂ) * v = (x : EuclideanSpace ℂ (Fin 2)) 0 →
        (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) * u = (x : EuclideanSpace ℂ (Fin 2)) 1 →
          Ψ (Manifold3.LensSpace.mk n (-d) x) =
            equator (pillow (s * (v * u ^ a), s' * u ^ n)) := by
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
  obtain ⟨Ψ, hΨ, hΨc, hfib, hfix, hrest⟩ := exists_isDoubleBranchedCover hn hFg hg U L
    (fun x => (hUsign x).1) (fun x => (hLsign x).2) hUeq hLeq
  suffices hB : (stereoInv ∘ shrink) '' platSet f =
      U '' (cupCircles ∩ {x | 0 ≤ x.1 2}) ∪ L '' (cupCircles ∩ {x | x.1 2 ≤ 0}) from
    ⟨Ψ, hB ▸ hΨ, hΨc, hfib, hfix.trans hB.symm, hrest⟩
  have h1 := image_cups_half 1
  have h2 := image_cups_half (-1)
  simp only [one_mul] at h1
  simp only [neg_mul, one_mul, neg_nonneg] at h2
  rw [platSet, image_union, ← h1, ← h2]
  simp only [image_image]
  congr 1 <;> refine image_congr fun q _ => ?_
  · simp [hU]
  · simp [hL]

/-- The sphere is doubly covered by a lens space, branched along the plat of a twist word. -/
theorem exists_cover_platSet {n : ℕ} (hn : 0 < n) {a b d : ℤ}
    {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
    {F g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hF : IsPlaneExtension f F) (hFg : IsEndIsotopic F g) (hg : IsTorusMap g a b n d) :
    ∃ Ψ : Manifold3.LensSpace n (-d) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold3.IsDoubleBranchedCover Ψ (stereoInv '' platSet f) := by
  obtain ⟨Ψ, hΨ, -⟩ := exists_cover_shrink_platSet hn hF hFg hg
  obtain ⟨D, hD, -⟩ := exists_homeomorph_sphere_stereoInv shrink.symm
  refine ⟨D ∘ Ψ, ?_⟩
  convert BranchedCover.isDoubleBranchedCover_homeomorph_comp hΨ D using 1
  rw [image_image]
  exact image_congr fun q _ => by simp [hD]

/-- The lens space of the matrix is the lens space of the name. -/
theorem nonempty_homeomorph_lens {p : ℕ} {m a d : ℤ} (had : (p : ℤ) ∣ a * d - 1)
    (hma : (p : ℤ) ∣ m - a ∨ (p : ℤ) ∣ m * a - 1) :
    Nonempty (Manifold3.LensSpace p m ≃ₜ Manifold3.LensSpace p (-d)) := by
  have hq : ∀ q : ℤ, Topology.IsQuotientMap (Manifold3.LensSpace.mk p q) := fun q =>
    isQuotientMap_quotient_mk'
  have hf : ∀ q : ℤ, ∀ x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      Manifold3.LensSpace.mk p q x = Manifold3.LensSpace.mk p q y ↔ ∃ k : ℤ,
        (y : EuclideanSpace ℂ (Fin 2)) 0 =
            (Circle.exp (2 * π / p) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
          (y : EuclideanSpace ℂ (Fin 2)) 1 =
            (Circle.exp (2 * π / p) ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun q x y => Quotient.eq (r := Manifold3.lensSetoid p q)
  have hζ := Circle.exp_two_pi_div_pow_self p
  have had' : a * d ≡ 1 [ZMOD p] := (Int.modEq_iff_dvd.2 had).symm
  rcases hma with h | h
  · obtain ⟨e, -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_modEq_neg (hq m) (hq (-a)) hζ
      (hf m) (hf (-a)) (m' := -a) ((Int.modEq_iff_dvd.2 h).neg)
    obtain ⟨e', -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_mul_modEq_one (hq (-a))
      (hq (-d)) hζ (hf (-a)) (hf (-d)) (by simpa using had')
    exact ⟨e.trans e'⟩
  · have h' : d ≡ m [ZMOD p] := by
      calc d = 1 * d := (one_mul d).symm
        _ ≡ m * a * d [ZMOD p] := (Int.modEq_iff_dvd.2 h).mul_right d
        _ = m * (a * d) := mul_assoc m a d
        _ ≡ m * 1 [ZMOD p] := had'.mul_left m
        _ = m := mul_one m
    obtain ⟨e, -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_modEq_neg (hq m) (hq (-d)) hζ
      (hf m) (hf (-d)) h'.neg
    exact ⟨e⟩

end Knot.TwoBridgeCover

namespace Knot

/-- A knot of space drawn as `b(p, m)` by a rational tangle, with odd `p > 1`, gives the
two-bridge knot `b(p, m)` of the 3-sphere. -/
theorem isTwoBridge_toSphere_of_isTwoBridgeOfType
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ} {m : ℤ} (hp : 1 < p) (hodd : Odd p)
    (h : K.toPeriodOneKnot.1.IsTwoBridgeOfType p m) : IsTwoBridge p m K.toSphere := by
  -- the matrix of the word of the plat
  obtain ⟨l, hrep, hpair⟩ := id h
  obtain ⟨K', hiso, himg⟩ := PlatModel.exists_knot_image_platSet_twistWord hrep (by
    change 0 < (UnorientedVirtualTangleDiagram.rationalTangleAux true l).numCrossings
    rw [UnorientedVirtualTangleDiagram.numCrossings_rationalTangleAux, Nat.pos_iff_ne_zero]
    intro h0
    have := (UnorientedVirtualTangleDiagram.natAbs_continuedFractionPair_le_one l h0).2
    have hd : (continuedFractionPair l).2.natAbs = p := by
      rcases hpair with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    omega)
  obtain ⟨F, g, b, d, hF, hFg, hg⟩ := TwoBridgeCover.exists_extension_twistWord true l
  simp only [if_true] at hg
  obtain ⟨a, b, d, hg, hma⟩ : ∃ a b d, TwoBridgeCover.IsTorusMap g a b p d ∧
      ((p : ℤ) ∣ m - a ∨ (p : ℤ) ∣ m * a - 1) := by
    rcases hpair with ⟨hD, hm⟩ | ⟨hD, hm⟩
    · exact ⟨_, b, d, hD ▸ hg, hm⟩
    · refine ⟨-(continuedFractionPair l).1, -b, -d, by simpa [hD] using hg.neg, ?_⟩
      refine hm.imp (fun h => by simpa using h) fun h => ?_
      have : m * -(continuedFractionPair l).1 - 1 = -(m * (continuedFractionPair l).1 + 1) := by
        ring
      rw [this]
      exact h.neg_right
  have had : (p : ℤ) ∣ a * d - 1 := ⟨b, by linarith [hg.1]⟩
  -- the knot on the plat
  obtain ⟨e, hKK'⟩ := Link.exists_isotopicB_ofPeriodOne hiso
  set K₀ := Link.ofPeriodOne K'.1 e
  have hcarrier : K₀.toSphere.carrier = stereoInv '' platSet (twistWord true l) := by
    rw [← himg, ← Link.carrier_ofPeriodOne K'.1 e]
    exact Link.carrier_map K₀ _ _ _ _
  obtain ⟨Ψ, hΨ⟩ := TwoBridgeCover.exists_cover_platSet (by omega) hF hFg hg
  obtain ⟨φ⟩ := TwoBridgeCover.nonempty_homeomorph_lens had hma
  refine ⟨?_, K₀, Link.isotopic_toSphere_iff.2 hKK', ?_, Ψ ∘ φ, hcarrier ▸
    BranchedCover.isDoubleBranchedCover_comp_homeomorph hΨ φ⟩
  · obtain ⟨u, hu⟩ := had
    rcases hma with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact ⟨-v * d - u, d, by linear_combination d * hv + hu⟩
    · exact ⟨-v, a, by linear_combination hv⟩
  · rw [← bridgeNumber_eq_of_isotopic hKK']
    exact bridgeNumber_eq_two_of_isTwoBridgeOfType hp hodd h

end Knot
