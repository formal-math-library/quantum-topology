/-
The longitude of the Clifford torus adds a longitude on top in the standard handlebody.
-/
import Canon.Export.TQFT.HoleLongitude
import Canon.Lemmas.Export.TQFT.StandardTorus

/-!
# The operator of the longitude

Under the identification of the space of the Clifford torus with the state space of the standard
handlebody of genus one, the operator of the longitude of the torus is the one that puts a round
longitude above every link.

## Main results

* `Export.StandardTorus.stateSpaceEquiv_longitude`: the two operators agree.
* `Export.StandardTorus.exists_linearEquiv`: the identification and its values.
-/

open Set Function Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace Export.StandardTorus

open WRT WRT.Clifford

variable {e : ℝ} (he : e ^ 2 = 1)

/-- The height of the longitude in the handlebody that comes from the height `t` of the collar. -/
def rimHeight (t : ℝ) : ℝ := 1 / 2 + 5 / 16 * (t + √(1 + t ^ 2))

/-- The quotient of the moduli at the height `t` of the collar. -/
theorem sqrt_weight (t : ℝ) : √(weight t) = (t + √(1 + t ^ 2)) * √(1 - weight t) := by
  have hs := sqrt_one_add_sq_pos t
  have h2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ t + √(1 + t ^ 2) := by linarith [neg_abs_le t, abs_lt_sqrt_one_add_sq t]
  rw [Real.sqrt_eq_iff_mul_self_eq (weight_pos t).le (mul_nonneg h0 (Real.sqrt_nonneg _)),
    ← sq, mul_pow, Real.sq_sqrt (by linarith [weight_lt_one t]), weight]
  field_simp
  linear_combination -(t + √(1 + t ^ 2)) * h2

/-- The points of the longitude of the torus in the handlebody. -/
theorem toSpace_bicollar (u : Circle) (t : ℝ) :
    toSpace e (bicollar ((u, 1), t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[3 + 5 / 4 * (u : ℂ).re, e * (5 / 4 * (u : ℂ).im), rimHeight t] := by
  have hw : 0 < √(1 - weight t) := Real.sqrt_pos.2 (by linarith [weight_lt_one t])
  set x : EuclideanSpace ℝ (Fin 4) := (bicollar ((u, 1), t) : EuclideanSpace ℝ (Fin 4))
  have h0 : x 0 = √(1 - weight t) * (u : ℂ).re := by
    simpa [coord₁] using congrArg Complex.re (coord₁_bicollar ((u, 1), t))
  have h1 : x 1 = √(1 - weight t) * (u : ℂ).im := by
    simpa [coord₁] using congrArg Complex.im (coord₁_bicollar ((u, 1), t))
  have h2 : x 2 = √(weight t) := by
    simpa [coord₂] using congrArg Complex.re (coord₂_bicollar ((u, 1), t))
  have h3 : x 3 = 0 := by
    simpa [coord₂] using congrArg Complex.im (coord₂_bicollar ((u, 1), t))
  have hn : x 0 ^ 2 + x 1 ^ 2 = √(1 - weight t) ^ 2 := by
    rw [Real.sq_sqrt (by linarith [weight_lt_one t])]
    exact normSq₁_bicollar ((u, 1), t)
  have hr : root x = 5 * √(1 - weight t) := by
    rw [root, h3, hn, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    ring
  have hsc : scale x = 5 / (4 * √(1 - weight t)) := by
    rw [scale, hr, h3]
    field_simp
    ring
  have hc : ∀ a, 5 / (4 * √(1 - weight t)) * (√(1 - weight t) * a) = 5 / 4 * a := fun a => by
    field_simp
  rw [toSpace, hsc, h0, h1, h2, sqrt_weight, rimHeight, hc, hc, mul_comm (t + _), hc]
  ext i
  fin_cases i <;> simp
  ring

/-- The heights of the handlebody increase with those of the collar. -/
theorem strictMono_rimHeight : StrictMono rimHeight := by
  have h : StrictMono fun t : ℝ => t + √(1 + t ^ 2) := by
    intro a b hab
    have h1 := sqrt_one_add_sq_pos a
    have h2 := sqrt_one_add_sq_pos b
    have e1 : √(1 + a ^ 2) ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
    have e2 : √(1 + b ^ 2) ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
    have h3 := (neg_abs_le a).trans_lt' (neg_lt_neg (abs_lt_sqrt_one_add_sq a))
    have h4 := (neg_abs_le b).trans_lt' (neg_lt_neg (abs_lt_sqrt_one_add_sq b))
    show a + √(1 + a ^ 2) < b + √(1 + b ^ 2)
    by_contra hc
    have : (√(1 + a ^ 2) - √(1 + b ^ 2)) * (√(1 + a ^ 2) + √(1 + b ^ 2)) = (a - b) * (a + b) := by
      linear_combination e1 - e2
    nlinarith
  exact fun a b hab => by
    have := h hab
    simp only [rimHeight]
    linarith

/-- The heights of the collar go above the height `1/2`. -/
theorem half_lt_rimHeight (t : ℝ) : 1 / 2 < rimHeight t := by
  rw [rimHeight]
  linarith [neg_abs_le t, abs_lt_sqrt_one_add_sq t]

/-- Every height above `1/2` comes from the collar. -/
theorem exists_rimHeight_eq {z : ℝ} (hz : 1 / 2 < z) : ∃ t, rimHeight t = z := by
  set v := 16 / 5 * (z - 1 / 2) with hv
  have hv0 : 0 < v := by linarith
  refine ⟨(v - v⁻¹) / 2, ?_⟩
  have h : √(1 + ((v - v⁻¹) / 2) ^ 2) = (v + v⁻¹) / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    ring
  rw [rimHeight, h]
  linarith

/-- The band over the longitude between the heights `a` and `b` of the collar is a round band. -/
theorem image_toSpace_longitude (he : e ^ 2 = 1) (a b : ℝ) :
    (fun q : (Circle × Circle) × ℝ => toSpace e (bicollar q : EuclideanSpace ℝ (Fin 4))) ''
        (torusCurve 1 0 ×ˢ Icc a b) =
      {p | p 2 ∈ Icc (rimHeight a) (rimHeight b) ∧ ‖(⟨p 0, p 1⟩ : ℂ) - 3‖ = 5 / 4} := by
  ext p
  constructor
  · rintro ⟨⟨_, t⟩, ⟨⟨u, rfl⟩, ht⟩, rfl⟩
    simp only [zpow_one, zpow_zero]
    rw [toSpace_bicollar]
    refine ⟨⟨strictMono_rimHeight.monotone ht.1, strictMono_rimHeight.monotone ht.2⟩, ?_⟩
    have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have := Complex.sq_norm (u : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply] at this
      linarith
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    simp
    linear_combination (25 / 16 : ℝ) * hu + (25 / 16 * (u : ℂ).im ^ 2) * he
  · rintro ⟨hz, hp⟩
    obtain ⟨t, ht⟩ := exists_rimHeight_eq ((half_lt_rimHeight a).trans_le hz.1)
    rw [← ht] at hz
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_iff_mul_self_eq (by positivity)
      (by norm_num)] at hp
    simp at hp
    have hu : ‖(⟨4 / 5 * (p 0 - 3), 4 / 5 * (e * p 1)⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
      linear_combination (16 / 25 * p 1 ^ 2) * he + (16 / 25 : ℝ) * hp
    refine ⟨((⟨_, mem_sphere_zero_iff_norm.2 hu⟩, 1), t), ⟨⟨⟨_, mem_sphere_zero_iff_norm.2 hu⟩,
      Prod.ext (zpow_one _) (zpow_zero _)⟩, strictMono_rimHeight.le_iff_le.1 hz.1,
      strictMono_rimHeight.le_iff_le.1 hz.2⟩, ?_⟩
    refine (toSpace_bicollar _ _).trans ?_
    rw [ht]
    ext i
    fin_cases i <;> simp
    · ring
    · linear_combination p 1 * he

/-- Near the core of the first solid torus the points of the handlebody are low. -/
theorem toSpace_two_lt (he : e ^ 2 = 1) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : normSq₂ (x : EuclideanSpace ℝ (Fin 4)) ≤ 3 / 20) :
    toSpace e (x : EuclideanSpace ℝ (Fin 4)) 2 < 2 / 3 := by
  have hadd := normSq_add x
  have h := normSq_toSphere he (toSpace e (x : EuclideanSpace ℝ (Fin 4)))
  rw [toSphere_toSpace he (lt_root (by linarith))] at h
  obtain ⟨c, hc, h1, h2⟩ := h
  generalize toSpace e (x : EuclideanSpace ℝ (Fin 4)) = p at *
  generalize (p 0 - 3) ^ 2 + p 1 ^ 2 = Q at *
  by_contra hp
  have h3 : (4 * (p 2 - 1 / 2)) ^ 2 + (2 * Q - 25 / 8) ^ 2 ≤ 3 / 17 * Q := by
    refine le_of_mul_le_mul_left ?_ hc
    linarith
  nlinarith [sq_nonneg (Q - 8 / 5)]

/-- The weight at the height `-1` of the collar. -/
theorem weight_neg_one_le : weight (-1) ≤ 3 / 20 := by
  have h : √(1 + (-1) ^ 2 : ℝ) ≤ 10 / 7 := Real.sqrt_le_iff.2 (by norm_num)
  have h0 := sqrt_one_add_sq_pos (-1)
  have : 7 / 10 ≤ 1 / √(1 + (-1) ^ 2 : ℝ) := by
    rw [le_div_iff₀ h0]
    linarith
  unfold weight
  rw [neg_div]
  linarith

variable {s : HeegaardSplitting Surface.torusOrientation 1} (hl : s.lower = lower)
  (hb : s.bicollar = bicollar)

/-- The points of a link off the collar are near the core. -/
theorem normSq₂_le_of_disjoint (hl : s.lower = lower) (hb : s.bicollar = bicollar)
    {L : FramedLink (𝓡 3) s.lower} (hL : Disjoint (range s.collar) (L : Set s.lower)) {x : s.lower}
    (hx : x ∈ L) :
    normSq₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) ≤
      3 / 20 := by
  have := s.compactSpace
  by_cases hr : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range bicollar
  · obtain ⟨⟨p, t⟩, hp⟩ := hr
    have ht := s.isSplittingCollar.le_neg_one_of_disjoint s.coe_collar hL (p := p) (t := t)
      ⟨x, hx, by rw [hb, hp]⟩
    rw [← hp, normSq₂_bicollar]
    exact (strictMono_weight.monotone ht).trans weight_neg_one_le
  · have hx' : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ lower := hl ▸ x.2
    rw [range_bicollar] at hr
    have h1 : coord₁ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ 0 :=
      (normSq₁_pos_iff _).1 ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt
        (show normSq₂ _ < normSq₁ _ from hx'))
    have h2 : ¬ 0 < normSq₂ ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) := fun h => hr ⟨h1, (normSq₂_pos_iff _).1 h⟩
    linarith

variable (ho : (Manifold.Orientation.euclidean 3).Preserves s.orientation (toSphere e))
  {k : Fin [1].length} {j : Fin ([1].get k)}

include hb ho

/-- The longitude of the collar is on top of every link off the collar. -/
theorem isLongitudeAddition {L K : FramedLink (𝓡 3) s.lower}
    {C : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hC : (C : Set ((Circle × Circle) × ℝ)) = torusCurve 1 0 ×ˢ Icc 0 1)
    (hL : Disjoint (range s.collar) (L : Set s.lower))
    (hK : (K : Set s.lower) = s.collar '' (C : Set ((Circle × Circle) × ℝ)) ∪ (L : Set s.lower)) :
    IsLongitudeAddition k j (L.map (toHandlebody he hl)) (K.map (toHandlebody he hl)) := by
  have := s.compactSpace
  have hm : ∀ M : FramedLink (𝓡 3) s.lower,
      ((M.map (toHandlebody he hl) : FramedLink (𝓡 3) (standardHandlebodies [1])) :
        Set (standardHandlebodies [1])) = toHandlebody he hl '' (M : Set s.lower) :=
    FramedLink.coe_map (contMDiff_toHandlebody he hl) (injective_toHandlebody he hl)
      (preserves_toHandlebody he hl ho)
  have hk : (k : ℕ) = 0 := Nat.lt_one_iff.1 k.2
  have hj : (j : ℕ) = 0 := by
    obtain rfl : k = 0 := Fin.ext hk
    exact Nat.lt_one_iff.1 j.2
  obtain ⟨D, hD⟩ : ∃ D : FramedLink (𝓡 3) s.lower,
      (D : Set s.lower) = s.collar '' (C : Set ((Circle × Circle) × ℝ)) :=
    ⟨_, FramedLink.coe_map (o := thickenedOrientation Surface.torusOrientation)
      (s.isSplittingCollar.contMDiff_collar s.coe_collar)
      (s.isSplittingCollar.injective_collar s.coe_collar)
      (s.isSplittingCollar.preserves_collar s.preserves_lower s.coe_collar) C⟩
  set a := rimHeight (lowerCollar 0)
  set b := rimHeight (lowerCollar 1)
  refine ⟨D.map (toHandlebody he hl), (a + b) / 2, (b - a) / 2, ?_, ?_, ?_⟩
  · have ha := half_lt_rimHeight (lowerCollar 0)
    have hab : a < b := strictMono_rimHeight (isReparam_lowerCollar.strictMono zero_lt_one)
    have hb1 : b < 13 / 16 := by
      refine (strictMono_rimHeight (lowerCollar_neg 1)).trans_le ?_
      norm_num [rimHeight]
    refine ⟨by linarith, by rw [hk]; push_cast; linarith, by rw [hk]; push_cast; linarith, ?_⟩
    rw [hj, hm, hD, hC, show (a + b) / 2 - (b - a) / 2 = a by ring,
      show (a + b) / 2 + (b - a) / 2 = b by ring, Nat.cast_zero, zero_add, mul_one,
      ← image_toSpace_longitude he, ← isReparam_lowerCollar.1.continuous.image_Icc_of_strictMono
        isReparam_lowerCollar.strictMono, image_image, image_image]
    have hc : ∀ q : (Circle × Circle) × ℝ,
        (toHandlebody he hl (s.collar q) : EuclideanSpace ℝ (Fin 3)) =
          toSpace e (bicollar (q.1, lowerCollar q.2) : EuclideanSpace ℝ (Fin 4)) := fun q => by
      rw [← hb, ← s.coe_collar]
      rfl
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, lowerCollar q.2), ⟨hq.1, mem_image_of_mem _ hq.2⟩, (hc q).symm⟩
    · rintro ⟨⟨c, _⟩, ⟨hq, t, ht, rfl⟩, rfl⟩
      exact ⟨(c, t), ⟨hq, ht⟩, hc (c, t)⟩
  · intro x hx _
    replace hx : x ∈ ((L.map (toHandlebody he hl) : FramedLink (𝓡 3) (standardHandlebodies [1])) :
      Set (standardHandlebodies [1])) := hx
    rw [hm] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have ha : 2 / 3 < a := by
      have h : 11 / 10 ≤ √(1 + (-1 / 2) ^ 2 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
      have h0 : lowerCollar 0 = -1 / 2 := by norm_num [lowerCollar]
      simp only [a, rimHeight, h0]
      linarith
    refine (toSpace_two_lt he (normSq₂_le_of_disjoint hl hb hL hy)).trans ?_
    linarith
  · rw [hm, hm, hm, hK, hD, image_union, union_comm]

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The operator of the longitude of the torus puts a longitude on top. -/
theorem stateSpaceEquiv_longitude {T : Module.End R (StandardStateSpace [1] R A)}
    (hT : ∀ L W : FramedLink (𝓡 3) (standardHandlebodies [1]), IsLongitudeAddition k j L W →
      T (StandardStateSpace.ofLink R A L) = StandardStateSpace.ofLink R A W)
    (v : BHMVSpace s R A) :
    stateSpaceEquiv he hl hb ho R A (skeinOperator s R A
        (curveClass Surface.torusOrientation R A (torusCurve 1 0)) v) =
      T (stateSpaceEquiv he hl hb ho R A v) := by
  have := s.compactSpace
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine LinearMap.congr_fun (SkeinModule.hom_ext _ R A
    (g := (stateSpaceEquiv he hl hb ho R A).toLinearMap ∘ₗ skeinOperator s R A
      (curveClass Surface.torusOrientation R A (torusCurve 1 0)) ∘ₗ BHMVSpace.mk s R A)
    (g' := T ∘ₗ (stateSpaceEquiv he hl hb ho R A).toLinearMap ∘ₗ BHMVSpace.mk s R A)
    fun L => ?_) u
  have hC := coe_ofSet_torusCurve_prod_Icc isCoprime_one_left (q := 0) zero_lt_one
  obtain ⟨L', hiso, hoff⟩ := s.isSplittingCollar.exists_isotopic_disjoint_collar s.preserves_lower
    s.coe_collar L
  obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar
    (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (torusCurve 1 0 ×ˢ Icc 0 1)) hoff
  rw [SkeinModule.mk_eq_of_isotopic _ R A hiso]
  have h1 := stateSpaceEquiv_ofLink he hl hb ho R A L'
  have h2 := stateSpaceEquiv_ofLink he hl hb ho R A K
  have h3 := hT _ _ (isLongitudeAddition he hl hb ho (k := k) (j := j) hC hoff hK)
  have h4 : skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0))
      (BHMVSpace.ofLink s R A L') = BHMVSpace.ofLink s R A K := by
    rw [curveClass_torusCurve_eq_mk R A isCoprime_one_left zero_lt_one hC]
    exact congrArg (BHMVSpace.mk s R A) (s.isCollarAction_collarAction R A _ L' K hoff hK)
  exact (congrArg (stateSpaceEquiv he hl hb ho R A) h4).trans
    (h2.trans (h3.symm.trans (congrArg T h1.symm)))

omit he hb ho in
/-- The state space of the standard handlebody of genus one is the space of a splitting of the
3-sphere along the Clifford torus, over every ring and at every parameter.  An embedding of the
first solid torus in the handlebody gives the vectors of links, and the operator of the longitude
of the torus puts a longitude on top. -/
theorem exists_linearEquiv (hl : s.lower = lower) (hb : s.bicollar = bicollar) :
    ∃ (ψ : s.lower → standardHandlebodies [1])
      (Θ : BHMVSpace s R A ≃ₗ[R] StandardStateSpace [1] R A),
      (ContMDiff (𝓡 3) (𝓡 3) ∞ ψ ∧ Injective ψ ∧
        s.lowerOrientation.Preserves (standardHandlebodiesOrientation [1]) ψ) ∧
      (∀ L : FramedLink (𝓡 3) s.lower, Θ (BHMVSpace.ofLink s R A L) =
        StandardStateSpace.ofLink R A (L.map ψ)) ∧
      ∀ (k : Fin [1].length) (j : Fin ([1].get k)) (T : Module.End R (StandardStateSpace [1] R A)),
        (∀ L W : FramedLink (𝓡 3) (standardHandlebodies [1]), IsLongitudeAddition k j L W →
          T (StandardStateSpace.ofLink R A L) = StandardStateSpace.ofLink R A W) →
        ∀ v, Θ (skeinOperator s R A (curveClass Surface.torusOrientation R A (torusCurve 1 0)) v) =
          T (Θ v) := by
  obtain ⟨e, he, ho⟩ := exists_preserves_toSphere s.orientation
  exact ⟨toHandlebody he hl, stateSpaceEquiv he hl hb ho R A, ⟨contMDiff_toHandlebody he hl,
    injective_toHandlebody he hl, preserves_toHandlebody he hl ho⟩,
    stateSpaceEquiv_ofLink he hl hb ho R A,
    fun _ _ _ hT => stateSpaceEquiv_longitude he hl hb ho R A hT⟩

end Export.StandardTorus

end
