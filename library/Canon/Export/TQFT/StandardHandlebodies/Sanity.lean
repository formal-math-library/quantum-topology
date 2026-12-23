/-
Tests for `Canon.Export.TQFT.StandardHandlebodies`.
-/
import Canon.Export.TQFT.StandardHandlebodies
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Topology.CircleWindingComp
import Canon.Lemmas.Topology.PlanarSign
import Canon.Manifold3.Handlebody

/-!
# Tests for the standard handlebodies in space

* The empty list gives the empty set; the centres of the holes and the gaps between two
  handlebodies are left out; the `k`-th handlebody lies at height `2k`; two handlebodies are not
  connected to each other.
* One handlebody of genus `g` is the interior of a compact set homeomorphic to
  `Manifold3.handlebody g`.
* A round circle has winding `1` about a hole that it encloses and `0` about one that it does
  not; a reversal changes the sign; a loop at the height of another handlebody has winding zero.
* The sign does not depend on the core curves and only depends on the isotopy class; it is `1`
  for the empty link and `-1` for a round band about a hole, which has sign `1` at the other
  holes.
-/

noncomputable section

namespace Export

namespace StandardHandlebodiesSanity

open Set Metric
open scoped Manifold ContDiff

/-- Test helper: the point of space over a plane point at a height. -/
def pointAt (z : ℂ) (h : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, h]

/-- Test helper: the plane coordinate of `pointAt`. -/
theorem spacePlaneCoord_pointAt (z : ℂ) (h : ℝ) : spacePlaneCoord (pointAt z h) = z := by
  apply Complex.ext <;> simp [spacePlaneCoord, pointAt]

/-- Test helper: the height of `pointAt`. -/
theorem pointAt_two (z : ℂ) (h : ℝ) : pointAt z h 2 = h := by
  simp [pointAt]

/-- Test helper: every point is given by its plane coordinate and height. -/
theorem pointAt_spacePlaneCoord (p : EuclideanSpace ℝ (Fin 3)) :
    pointAt (spacePlaneCoord p) (p 2) = p := by
  ext i
  fin_cases i <;> simp [spacePlaneCoord, pointAt]

/-- Test helper: a point of space from a plane point and a height, continuously. -/
theorem continuous_pointAt : Continuous fun q : ℂ × ℝ => pointAt q.1 q.2 := by
  unfold pointAt
  fun_prop

/-- Test helper: space as plane times line. -/
def spaceHomeomorph : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun q := pointAt q.1 q.2
  invFun p := (spacePlaneCoord p, p 2)
  left_inv q := by simp [spacePlaneCoord_pointAt, pointAt_two]
  right_inv p := pointAt_spacePlaneCoord p
  continuous_toFun := continuous_pointAt
  continuous_invFun := continuous_spacePlaneCoord.prodMk (PiLp.continuous_apply 2 _ 2)

/-- The empty list of genera gives no handlebody. -/
theorem standardHandlebodies_nil : standardHandlebodies [] = ⊥ := by
  ext p
  simp only [standardHandlebodies, TopologicalSpace.Opens.coe_mk, mem_ofPred_eq,
    TopologicalSpace.Opens.coe_bot, mem_empty_iff_false, iff_false]
  rintro ⟨k, -⟩
  exact k.elim0

/-- A handlebody of genus one contains a point beside its hole but neither the centre of the hole
nor a point at distance one half from it. -/
theorem mem_and_centre_notMem_genus_one :
    pointAt 0 (1 / 2) ∈ standardHandlebodies [1] ∧
      pointAt 3 (1 / 2) ∉ standardHandlebodies [1] ∧
      pointAt (7 / 2) (1 / 2) ∉ standardHandlebodies [1] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨0, by simp⟩, ?_, ?_, fun j => ?_⟩
    · rw [pointAt_two]; norm_num
    · rw [spacePlaneCoord_pointAt]; norm_num
    · have hj : (j : ℕ) = 0 := Nat.lt_one_iff.1 j.2
      rw [spacePlaneCoord_pointAt, hj]; norm_num
  · rintro ⟨k, -, -, hj⟩
    have hk : k = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
    subst hk
    have := hj ⟨0, by simp⟩
    rw [spacePlaneCoord_pointAt] at this
    norm_num at this
  · rintro ⟨k, -, -, hj⟩
    have hk : k = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
    subst hk
    have := hj ⟨0, by simp⟩
    rw [spacePlaneCoord_pointAt] at this
    norm_num at this

/-- The handlebody of genus zero contains the middle of its axis. -/
theorem mem_genus_zero :
    !₂[(0 : ℝ), 0, 1 / 2] ∈ standardHandlebodies [0] := by
  refine ⟨⟨0, by simp⟩, ⟨?_, ?_⟩, ?_, fun j => absurd j.2 (by simp)⟩
  · simp
  · simp; norm_num
  · simp [spacePlaneCoord, Complex.norm_eq_sqrt_sq_add_sq]

/-- A handlebody of genus one lies inside the disc of radius five. -/
theorem outside_disc_notMem_genus_one :
    !₂[(-(11 / 2) : ℝ), 0, 1 / 2] ∉ standardHandlebodies [1] := by
  rintro ⟨k, -, hn, -⟩
  have hk : k = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
  subst hk
  rw [spacePlaneCoord, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (by simp; norm_num)] at hn
  norm_num at hn

/-- The middle of the axis belongs to the handlebody of genus one: its hole is beside the axis. -/
theorem axis_mem_genus_one :
    !₂[(0 : ℝ), 0, 1 / 2] ∈ standardHandlebodies [1] := by
  refine ⟨⟨0, by simp⟩, ⟨?_, ?_⟩, ?_, fun j => ?_⟩
  · simp
  · simp; norm_num
  · simp [spacePlaneCoord, Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  · rw [show (j : ℕ) = 0 from Nat.lt_one_iff.1 j.2, spacePlaneCoord,
      Complex.norm_eq_sqrt_sq_add_sq]
    refine (Real.lt_sqrt zero_le_one).2 ?_
    simp

/-- The second handlebody of a list lies at height two, and the gap below it is left out. -/
theorem second_handlebody_height :
    pointAt 0 (5 / 2) ∈ standardHandlebodies [0, 0] ∧
      pointAt 0 (3 / 2) ∉ standardHandlebodies [0, 0] := by
  constructor
  · refine ⟨⟨1, by simp⟩, ?_, ?_, fun j => absurd j.2 (by simp)⟩
    · rw [pointAt_two]; norm_num
    · rw [spacePlaneCoord_pointAt]; norm_num
  · rintro ⟨k, hk, -, -⟩
    rw [pointAt_two] at hk
    rcases k with ⟨k, hk2⟩
    simp at hk2
    interval_cases k <;> norm_num at hk

/-- Two handlebodies in a list are not connected to one another. -/
theorem not_isPreconnected_two :
    ¬ IsPreconnected (standardHandlebodies [0, 0] : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro h
  have h0 : pointAt 0 (1 / 2) ∈ standardHandlebodies [0, 0] := by
    refine ⟨⟨0, by simp⟩, ?_, ?_, fun j => absurd j.2 (by simp)⟩
    · rw [pointAt_two]; norm_num
    · rw [spacePlaneCoord_pointAt]; norm_num
  have := h.intermediate_value (a := pointAt 0 (1 / 2)) (b := pointAt 0 (5 / 2)) h0
    second_handlebody_height.1 (f := fun p => p 2)
    (PiLp.continuous_apply 2 _ 2).continuousOn
    (show (3 / 2 : ℝ) ∈ Icc (pointAt 0 (1 / 2) 2) (pointAt 0 (5 / 2) 2) by
      rw [pointAt_two, pointAt_two]; norm_num)
  obtain ⟨p, ⟨k, hk, -, -⟩, hp⟩ := this
  simp only at hp
  rw [hp] at hk
  rcases k with ⟨k, hk2⟩
  simp at hk2
  interval_cases k <;> norm_num at hk

/-- Test helper: a disc about the origin with `g` round holes is planar of type `(0, g + 1)`. -/
theorem isOfType_disc_diff_holes {g : ℕ} (ρ : ℝ) (hρ : 0 < ρ) (c : Fin g → ℂ) (r : Fin g → ℝ)
    (hr : ∀ i, 0 < r i ∧ ‖c i‖ + r i < ρ) (hd : Pairwise fun i j => r i + r j < ‖c i - c j‖) :
    Surface.IsOfType {z : ℂ | ‖z‖ ≤ ρ ∧ ∀ i, r i ≤ ‖z - c i‖} 0 (g + 1) 0 := by
  have hconf : Skein.IsHoleConfiguration (fun i => c i / (ρ : ℂ)) fun i => r i / ρ := by
    refine ⟨fun i => ⟨div_pos (hr i).1 hρ, closedBall_subset_ball' ?_⟩, fun i j hij => ?_⟩
    · rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, ← add_div,
        div_lt_one hρ]
      linarith [(hr i).2]
    · refine closedBall_disjoint_closedBall ?_
      rw [dist_eq_norm, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        ← add_div]
      exact div_lt_div_of_pos_right (hd hij) hρ
  refine (Skein.isOfType_discWithHoles hconf).of_homeomorph ?_
  refine (Homeomorph.mulLeft₀ (ρ : ℂ) (by exact_mod_cast hρ.ne')).subtype fun z => ?_
  simp only [Skein.discWithHoles, mem_sdiff, mem_closedBall, sub_zero, mem_iUnion,
    mem_ball, dist_eq_norm, not_exists, not_lt, Homeomorph.coe_mulLeft₀, mem_ofPred_eq]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    constructor <;> intro h <;> nlinarith
  · rw [show (ρ : ℂ) * z - c i = (ρ : ℂ) * (z - c i / ρ) by
        rw [mul_sub, mul_div_cancel₀ _ (by exact_mod_cast hρ.ne')], norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀' hρ]

/-- One standard handlebody of genus `g` is the interior of a compact set which is homeomorphic
to the standard handlebody `Manifold3.handlebody g`. -/
theorem exists_isCompact_interior_homeomorph_handlebody (g : ℕ) :
    ∃ X : Set (EuclideanSpace ℝ (Fin 3)), IsCompact X ∧
      interior X = standardHandlebodies [g] ∧ Nonempty (X ≃ₜ Manifold3.handlebody g) := by
  set D : Set ℂ := {z | ‖z‖ ≤ 3 * g + 2 ∧ ∀ i : Fin g, 1 ≤ ‖z - 3 * ((i : ℕ) + 1)‖} with hD
  have h3 : ∀ a b : ℕ, a ≠ b → (3 : ℝ) ≤ ‖(3 : ℂ) * (a + 1) - 3 * (b + 1)‖ := fun a b hab => by
    have h0 : (a : ℤ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
    have h1 : (1 : ℝ) ≤ |(a : ℝ) - b| := by
      have := (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
      push_cast at this
      exact this
    rw [show (3 : ℂ) * (a + 1) - 3 * (b + 1) = ((3 * ((a : ℤ) - b : ℤ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    push_cast at h1 ⊢
    linarith
  have hT : Surface.IsOfType D 0 (g + 1) 0 := by
    refine isOfType_disc_diff_holes _ (by positivity) _ (fun _ => 1) (fun i => ⟨one_pos, ?_⟩)
      fun i j hij => ?_
    · have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
      rw [norm_mul, show ((i : ℕ) : ℂ) + 1 = (((i : ℕ) + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]
      push_cast
      norm_num
      linarith
    · linarith [h3 i j (Fin.val_ne_of_ne hij)]
  have hT' : Surface.IsOfType (Manifold3.discWithHoles g) 0 (g + 1) 0 := by
    have h := isOfType_disc_diff_holes ((g : ℝ) + 1) (by positivity)
      (fun i : Fin g => ((i : ℕ) : ℂ)) (fun _ => 1 / 4) (fun i => ⟨by norm_num, ?_⟩)
      fun i j hij => ?_
    · refine h.of_homeomorph (Homeomorph.setCongr ?_)
      ext z
      simp only [Manifold3.discWithHoles, mem_ofPred_eq]
      exact and_congr_right fun _ => ⟨fun h k hk => h ⟨k, hk⟩, fun h i => h i i.2⟩
    · have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
      simp
      linarith
    · have h0 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 :=
        sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne hij)
      have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
        have := (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
        push_cast at this
        exact this
      beta_reduce
      rw [show ((i : ℕ) : ℂ) - ((j : ℕ) : ℂ) = ((((i : ℕ) : ℝ) - (j : ℕ) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
      linarith
  obtain ⟨e⟩ := Surface.nonempty_homeomorph_of_isOfType hT hT'
  have hD' : D = closedBall (0 : ℂ) (3 * g + 2) \ ⋃ i : Fin g, ball (3 * ((i : ℕ) + 1)) 1 := by
    ext z
    simp [hD, dist_eq_norm]
  have hint : interior D = {z : ℂ | ‖z‖ < 3 * g + 2 ∧ ∀ i : Fin g, 1 < ‖z - 3 * ((i : ℕ) + 1)‖} := by
    rw [hD', sdiff_eq, interior_inter, interior_compl, interior_closedBall _ (by positivity),
      closure_iUnion_of_finite]
    ext z
    simp [closure_ball _ (one_ne_zero), dist_eq_norm]
  refine ⟨spaceHomeomorph '' (D ×ˢ Icc 0 1), ?_, ?_,
    ⟨((spaceHomeomorph.image _).symm.trans (Homeomorph.Set.prod _ _)).trans
      ((e.prodCongr (Homeomorph.refl _)).trans (Homeomorph.Set.prod _ _).symm)⟩⟩
  · refine ((IsCompact.prod ?_ isCompact_Icc).image spaceHomeomorph.continuous)
    rw [hD']
    exact (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)
  · rw [← spaceHomeomorph.image_interior, interior_prod_eq, hint, interior_Icc]
    ext p
    rw [Homeomorph.image_eq_preimage_symm]
    simp only [mem_preimage, mem_prod, mem_ofPred_eq, standardHandlebodies,
      TopologicalSpace.Opens.coe_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨0, by simp⟩, ?_, h1, fun j => h2 ⟨j, j.2⟩⟩
      exact ⟨by simpa [spaceHomeomorph] using h3, by simpa [spaceHomeomorph] using h4⟩
    · rintro ⟨k, hk, h1, h2⟩
      have hk0 : k = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 k.2)
      subst hk0
      exact ⟨⟨h1, fun i => h2 ⟨i, i.2⟩⟩, by simpa [spaceHomeomorph] using hk⟩

/-! ### Winding numbers -/

/-- Test helper: the direction of a round circle seen from a point inside has degree one, from
a point outside degree zero. -/
theorem degree_circle_direction {R : ℝ} (hR : 0 < R) (a : ℂ)
    (h : ∀ z : Circle, (R : ℂ) * z - a ≠ 0) :
    (‖a‖ < R → Circle.degree (Circle.unitDirection
      ⟨fun z : Circle => (R : ℂ) * z - a, by fun_prop⟩ h) = 1) ∧
    (R < ‖a‖ → Circle.degree (Circle.unitDirection
      ⟨fun z : Circle => (R : ℂ) * z - a, by fun_prop⟩ h) = 0) := by
  constructor
  · intro ha
    have hne : ∀ p : unitInterval × Circle, (R : ℂ) * p.2 - ((p.1 : ℝ) : ℂ) * a ≠ 0 := by
      intro p hp
      have := congrArg norm (sub_eq_zero.1 hp)
      simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg hR.le, Real.norm_of_nonneg p.1.2.1] at this
      nlinarith [p.1.2.2, norm_nonneg a]
    rw [Circle.degree_eq_of_homotopic (Circle.unitDirection_homotopic
      (h₁ := ⟨fun z : Circle => (R : ℂ) * z - a, by fun_prop⟩)
      ⟨fun p : unitInterval × Circle => (R : ℂ) * p.2 - ((p.1 : ℝ) : ℂ) * a, by fun_prop⟩ hne
      ⟨fun z : Circle => (R : ℂ) * z, by fun_prop⟩
      (fun z => mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Circle.coe_ne_zero z)) h
      (fun z => by simp) (fun z => by simp)).symm]
    convert Circle.degree_id using 2
    ext z
    rw [Circle.coe_unitDirection, ContinuousMap.id_apply]
    simp only [ContinuousMap.coe_mk]
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hR.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]
  · intro ha
    have hne : ∀ p : unitInterval × Circle, ((p.1 : ℝ) : ℂ) * ((R : ℂ) * p.2) - a ≠ 0 := by
      intro p hp
      have := congrArg norm (sub_eq_zero.1 hp)
      simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg hR.le, Real.norm_of_nonneg p.1.2.1] at this
      nlinarith [p.1.2.2, p.1.2.1]
    have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha; linarith
    rw [(Circle.degree_eq_of_homotopic (Circle.unitDirection_homotopic
      (h₁ := ⟨fun z : Circle => (R : ℂ) * z - a, by fun_prop⟩)
      ⟨fun p : unitInterval × Circle => ((p.1 : ℝ) : ℂ) * ((R : ℂ) * p.2) - a, by fun_prop⟩ hne
      ⟨fun _ : Circle => -a, by fun_prop⟩
      (fun _ => neg_ne_zero.2 ha0) h
      (fun z => by simp) (fun z => by simp))).symm]
    convert Circle.degree_const (Circle.unitDirection
      (⟨fun _ : Circle => -a, by fun_prop⟩ : C(Circle, ℂ)) (fun _ => neg_ne_zero.2 ha0) 1) using 2
    ext z
    simp [Circle.coe_unitDirection]

variable {genera : List ℕ}

/-- Test helper: a round horizontal circle about a centre, at a height. -/
def roundCircle (a : ℂ) (R h : ℝ)
    (hmem : ∀ z : Circle, pointAt (a + R * z) h ∈ standardHandlebodies genera) :
    C(Circle, standardHandlebodies genera) :=
  ⟨fun z => ⟨pointAt (a + R * z) h, hmem z⟩,
    (continuous_pointAt.comp
      ((show Continuous fun z : Circle => a + R * (z : ℂ) by fun_prop).prodMk
        continuous_const)).subtype_mk _⟩

/-- A round circle at the height of a handlebody winds once about a hole inside it, and not at
all about a hole outside it. -/
theorem holeWinding_roundCircle (k : Fin genera.length) (j : Fin (genera.get k)) (a : ℂ)
    (R h : ℝ) (hR : 0 < R) (hh : h ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1))
    (hmem : ∀ z : Circle, pointAt (a + R * z) h ∈ standardHandlebodies genera) :
    (‖3 * (((j : ℕ) : ℂ) + 1) - a‖ < R → holeWinding k j (roundCircle a R h hmem) = 1) ∧
      (R < ‖3 * (((j : ℕ) : ℂ) + 1) - a‖ → holeWinding k j (roundCircle a R h hmem) = 0) := by
  have hcond : ∀ z, ((roundCircle a R h hmem z : standardHandlebodies genera) :
      EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := fun z => by
    simpa [roundCircle, pointAt_two] using hh
  have hne : ∀ z : Circle, (R : ℂ) * z - (3 * (((j : ℕ) : ℂ) + 1) - a) ≠ 0 := fun z => by
    have := spacePlaneCoord_sub_centre_ne_zero k j (hmem z) (by rw [pointAt_two]; exact hh)
    rw [spacePlaneCoord_pointAt] at this
    convert this using 1
    ring
  have key : holeWinding k j (roundCircle a R h hmem) = Circle.degree (Circle.unitDirection
      ⟨fun z : Circle => (R : ℂ) * z - (3 * (((j : ℕ) : ℂ) + 1) - a), by fun_prop⟩ hne) := by
    rw [holeWinding, dif_pos hcond]
    congr 1
    ext z
    simp only [Circle.coe_unitDirection, ContinuousMap.coe_mk, roundCircle,
      spacePlaneCoord_pointAt,
      show ∀ w : ℂ, a + w - 3 * (((j : ℕ) : ℂ) + 1) = w - (3 * (((j : ℕ) : ℂ) + 1) - a) from
        fun w => by ring]
  rw [key]
  exact degree_circle_direction hR _ hne

/-- The circle of radius `3/2` about the hole of genus one, run counterclockwise, has winding
one. -/
theorem exists_counterclockwise_holeWinding_one :
    ∃ c : C(Circle, standardHandlebodies [1]),
      (∀ z : Circle, (c z : EuclideanSpace ℝ (Fin 3)) =
        !₂[3 + 3 / 2 * (z : ℂ).re, 3 / 2 * (z : ℂ).im, 1 / 2]) ∧
      holeWinding (genera := [1]) ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ c = 1 := by
  have hmem : ∀ z : Circle,
      pointAt ((3 : ℂ) + ((3 / 2 : ℝ) : ℂ) * z) (1 / 2) ∈ standardHandlebodies [1] := by
    intro z
    refine ⟨⟨0, by simp⟩, by rw [pointAt_two]; norm_num, ?_, fun j => ?_⟩
    · rw [spacePlaneCoord_pointAt]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Circle.norm_coe, Complex.norm_real]
      norm_num
    · rw [show (j : ℕ) = 0 from Nat.lt_one_iff.1 j.2, spacePlaneCoord_pointAt]
      norm_num [Circle.norm_coe]
  refine ⟨roundCircle 3 (3 / 2) (1 / 2) hmem, fun z => ?_,
    (holeWinding_roundCircle (genera := [1]) ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ 3 (3 / 2) (1 / 2)
      (by norm_num) (by norm_num) hmem).1 (by norm_num)⟩
  ext i
  fin_cases i <;> simp [roundCircle, pointAt]

/-- A loop which runs at the height of another handlebody has winding zero. -/
theorem holeWinding_eq_zero_of_other {k i : Fin genera.length} (hik : i ≠ k)
    (j : Fin (genera.get k)) (c : C(Circle, standardHandlebodies genera))
    (hc : (c 1 : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo (2 * (i : ℕ) : ℝ) (2 * (i : ℕ) + 1)) :
    holeWinding k j c = 0 := by
  rw [holeWinding, dif_neg]
  intro h
  have h1 := h 1
  have e1 : ((i : ℕ) : ℝ) < (((k : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith [hc.1, h1.2]
  have e2 : ((k : ℕ) : ℝ) < (((i : ℕ) + 1 : ℕ) : ℝ) := by push_cast; linarith [h1.1, hc.2]
  exact hik (Fin.ext (by have := Nat.cast_lt.1 e1; have := Nat.cast_lt.1 e2; omega))

/-- Reversing a loop changes the sign of its winding. -/
theorem holeWinding_comp_invMap (k : Fin genera.length) (j : Fin (genera.get k))
    (c : C(Circle, standardHandlebodies genera)) :
    holeWinding k j (c.comp Circle.invMap) = -holeWinding k j c := by
  by_cases h : ∀ z, (c z : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1)
  · have hm : Circle.degree Circle.invMap = -1 := by
      have := Circle.degree_invMap_comp (ContinuousMap.id Circle)
      rwa [Circle.degree_id, ContinuousMap.comp_id] at this
    rw [holeWinding, dif_pos (fun z => by simpa using h z⁻¹), holeWinding, dif_pos h]
    trans Circle.degree ((Circle.unitDirection
      ⟨fun z => spacePlaneCoord (c z : EuclideanSpace ℝ (Fin 3)) - 3 * (((j : ℕ) : ℂ) + 1),
        (continuous_spacePlaneCoord.comp (continuous_subtype_val.comp c.continuous)).sub
          continuous_const⟩ fun z =>
      spacePlaneCoord_sub_centre_ne_zero k j (c z).2 (h z)).comp Circle.invMap)
    · congr 1
    · rw [Circle.degree_comp, hm, mul_neg_one]
  · rw [holeWinding, dif_neg fun h' => h fun z => by simpa using h' z⁻¹, holeWinding, dif_neg h,
      neg_zero]

/-- Homotopic loops have the same winding. -/
theorem holeWinding_eq_of_homotopic (k : Fin genera.length) (j : Fin (genera.get k))
    {c c' : C(Circle, standardHandlebodies genera)} (hcc : c.Homotopic c') :
    holeWinding k j c = holeWinding k j c' := by
  obtain ⟨H⟩ := hcc
  set f : unitInterval × Circle → ℝ := fun p => (H p : EuclideanSpace ℝ (Fin 3)) 2
  have hf : Continuous f :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      (continuous_subtype_val.comp H.continuous)
  have hoff : ∀ p, f p ≠ (2 * (k : ℕ) : ℝ) ∧ f p ≠ 2 * (k : ℕ) + 1 := by
    intro p
    obtain ⟨i, hi, -, -⟩ := (H p).2
    rcases lt_trichotomy (i : ℕ) (k : ℕ) with hik | hik | hik
    · have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℕ) := mod_cast hik
      constructor <;> linarith [hi.1, hi.2, show f p = (H p : EuclideanSpace ℝ (Fin 3)) 2 from rfl]
    · have : ((i : ℕ) : ℝ) = (k : ℕ) := mod_cast hik
      constructor <;> linarith [hi.1, hi.2, show f p = (H p : EuclideanSpace ℝ (Fin 3)) 2 from rfl]
    · have : ((k : ℕ) : ℝ) + 1 ≤ (i : ℕ) := mod_cast hik
      constructor <;> linarith [hi.1, hi.2, show f p = (H p : EuclideanSpace ℝ (Fin 3)) 2 from rfl]
  have : ConnectedSpace Circle := Circle.connectedSpace
  have hstay : ∀ p q, f p ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) →
      f q ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := by
    intro p q hp
    by_contra hq
    rcases lt_or_gt_of_ne (hoff q).1 with h1 | h1
    · obtain ⟨r, hr⟩ := intermediate_value_univ q p hf
        (show (2 * (k : ℕ) : ℝ) ∈ Icc (f q) (f p) from ⟨h1.le, hp.1.le⟩)
      exact (hoff r).1 hr
    · rcases lt_or_gt_of_ne (hoff q).2 with h2 | h2
      · exact hq ⟨h1, h2⟩
      · obtain ⟨r, hr⟩ := intermediate_value_univ p q hf
          (show (2 * (k : ℕ) + 1 : ℝ) ∈ Icc (f p) (f q) from ⟨hp.2.le, h2.le⟩)
        exact (hoff r).2 hr
  by_cases h : ∀ z, (c z : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1)
  · have h' : ∀ p, f p ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) :=
      fun p => hstay (0, 1) p (by simpa [f] using h 1)
    rw [holeWinding, dif_pos h, holeWinding,
      dif_pos fun z => by simpa [f] using h' (1, z)]
    exact Circle.degree_eq_of_homotopic (Circle.unitDirection_homotopic
      ⟨fun p => spacePlaneCoord (H p : EuclideanSpace ℝ (Fin 3)) - 3 * (((j : ℕ) : ℂ) + 1),
        (continuous_spacePlaneCoord.comp (continuous_subtype_val.comp H.continuous)).sub
          continuous_const⟩
      (fun p => spacePlaneCoord_sub_centre_ne_zero k j (H p).2 (h' p)) _ _ _ _
      (fun z => by simp) (fun z => by simp))
  · rw [holeWinding, dif_neg h, holeWinding, dif_neg]
    intro h'
    exact h fun z => by simpa [f] using hstay (1, 1) (0, z) (by simpa [f] using h' 1)

/-! ### Signs -/

/-- Test helper: a sign to a sum is the product of the signs. -/
theorem negOne_zpow_sum {m : ℕ} (w : Fin m → ℤ) : (-1 : ℤˣ) ^ (∑ i, w i) = ∏ i, (-1) ^ w i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_succ, Fin.prod_univ_succ, zpow_add, ih]

/-- Test helper: a sign to an exponent only depends on the exponent up to sign. -/
theorem negOne_zpow_eq {a b : ℤ} (h : a = b ∨ a = -b) : (-1 : ℤˣ) ^ a = (-1) ^ b := by
  rcases h with rfl | rfl
  · rfl
  · rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- The sign is given by any core curves of the link. -/
theorem holeSign_eq {L : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)} {n : ℕ}
    {c : Fin n → C(Circle, standardHandlebodies genera)} (hc : L.HasCores c)
    (k : Fin genera.length) (j : Fin (genera.get k)) :
    holeSign L k j = (-1) ^ ∑ i, holeWinding k j (c i) := by
  obtain ⟨e, he⟩ := hc.exists_equiv_homotopic L.exists_hasCores.choose_spec.choose_spec
  rw [holeSign, negOne_zpow_sum, negOne_zpow_sum]
  refine (Fintype.prod_equiv e _ _ fun i => negOne_zpow_eq ?_).symm
  rcases he i with h | h
  · exact Or.inl (holeWinding_eq_of_homotopic k j h)
  · exact Or.inr ((holeWinding_eq_of_homotopic k j h).trans (holeWinding_comp_invMap k j _))

/-- The sign of the empty link is `1` at every hole. -/
theorem holeSign_empty (k : Fin genera.length) (j : Fin (genera.get k)) :
    holeSign (∅ : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)) k j = 1 := by
  rw [holeSign_eq (Skein.FramedLink.hasCores_empty fun i => i.elim0) k j]
  simp

/-- Isotopic links have the same sign. -/
theorem holeSign_eq_of_isotopic {L L' : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)}
    (h : L.IsotopicB L') (k : Fin genera.length) (j : Fin (genera.get k)) :
    holeSign L k j = holeSign L' k j := by
  obtain ⟨n, c, hc⟩ := L.exists_hasCores
  obtain ⟨n', c', hc'⟩ := L'.exists_hasCores
  obtain ⟨e, he⟩ := Skein.FramedLink.HasCores.exists_equiv_homotopic_of_isotopic h hc hc'
  rw [holeSign_eq hc, holeSign_eq hc']
  rw [negOne_zpow_sum, negOne_zpow_sum]
  refine Fintype.prod_equiv e _ _ fun i => negOne_zpow_eq ?_
  rcases he i with h | h
  · exact Or.inl (holeWinding_eq_of_homotopic k j h)
  · exact Or.inr ((holeWinding_eq_of_homotopic k j h).trans (holeWinding_comp_invMap k j _))

/-! ### Round bands -/

/-- Test helper: the map of space whose restriction to the strip is a round vertical band. -/
def bandMap (a : ℂ) (h w : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (pointAt a h + (5 / 4 * Real.cos (2 * Real.pi * p.1)) • EuclideanSpace.single 0 1) +
    (5 / 4 * Real.sin (2 * Real.pi * p.1)) • EuclideanSpace.single 1 1 +
    (w * (4 / Real.pi * Real.arctan p.2)) • EuclideanSpace.single 2 1

/-- Test helper: the coordinates of the band. -/
theorem bandMap_apply (a : ℂ) (h w : ℝ) (p : ℝ × ℝ) :
    bandMap a h w p = pointAt (a + ((5 / 4 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * p.1))
      (h + w * (4 / Real.pi * Real.arctan p.2)) := by
  ext i
  fin_cases i <;> simp [bandMap, pointAt, Circle.coe_exp, Complex.exp_re, Complex.exp_im]

/-- Test helper: a round vertical band about a centre, as a family of one band in the handlebodies,
when the band lies in them. -/
theorem exists_bandFamily (a : ℂ) (h w : ℝ) (hw : 0 < w)
    (hmem : ∀ p, bandMap a h w p ∈ standardHandlebodies genera) :
    ∃ b : Fin 1 → ℝ × ℝ → standardHandlebodies genera, Skein.IsBandFamily (𝓡 3) b ∧
      (∀ s, (b 0 (s, 0) : EuclideanSpace ℝ (Fin 3)) =
        pointAt (a + ((5 / 4 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * s)) h) ∧
      Subtype.val '' Skein.bandSet b = {p : EuclideanSpace ℝ (Fin 3) | p 2 ∈ Icc (h - w) (h + w) ∧
        ‖(⟨p 0, p 1⟩ : ℂ) - a‖ = 5 / 4} := by
  have hπ := Real.pi_pos
  have hsm : ContDiff ℝ ∞ (bandMap a h w) := by
    have hat : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.arctan p.2 :=
      Real.contDiff_arctan.comp contDiff_snd
    refine ((ContDiff.add contDiff_const ?_).add ?_).add
      ((contDiff_const.mul (contDiff_const.mul hat)).smul contDiff_const)
    · fun_prop
    · fun_prop
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
      (fun p => (⟨bandMap a h w p, hmem p⟩ : standardHandlebodies genera)) := fun x => by
    have h1 := hsm.contMDiff.contMDiffAt (x := x)
    rw [contMDiffAt_iff_target] at h1 ⊢
    exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.1, h1.2⟩
  have harc : ∀ t : ℝ, |t| ≤ 1 → |4 / Real.pi * Real.arctan t| ≤ 1 := fun t ht => by
    have h1 := Real.arctan_mono (abs_le.1 ht).2
    have h2 := Real.arctan_mono (abs_le.1 ht).1
    rw [Real.arctan_one] at h1
    rw [Real.arctan_neg, Real.arctan_one] at h2
    have h4 : (0 : ℝ) < 4 / Real.pi := by positivity
    have e : 4 / Real.pi * (Real.pi / 4) = 1 := by field_simp
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 h4.le,
      mul_le_mul_of_nonneg_left h2 h4.le]
  refine ⟨fun _ p => ⟨bandMap a h w p, hmem p⟩, ⟨fun _ => hb, fun _ s t => ?_, fun _ s t _ => ?_,
    fun i j s t s' t' _ _ e => ⟨Subsingleton.elim i j, ?_⟩,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩, fun s => ?_, ?_⟩
  · refine Subtype.ext ?_
    simp [bandMap_apply, mul_add, Circle.exp_add, Circle.exp_two_pi]
  · set V := (fun p => (⟨bandMap a h w p, hmem p⟩ : standardHandlebodies genera))
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (bandMap a h w) (s, t) =
        (mfderiv (𝓡 3) (𝓡 3) Subtype.val (V (s, t))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) V (s, t)) :=
      mfderiv_comp (s, t) (((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) _)
        (hb.mdifferentiable (by simp) _)
    have hinj : Function.Injective (fderiv ℝ (bandMap a h w) (s, t)) := by
      have hd : HasFDerivAt (bandMap a h w) _ (s, t) :=
        ((((((hasFDerivAt_fst (𝕜 := ℝ) (p := (s, t))).const_mul (2 * Real.pi)).cos).const_mul
          (5 / 4 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add
            (pointAt a h)).add
          (((((hasFDerivAt_fst (𝕜 := ℝ) (p := (s, t))).const_mul (2 * Real.pi)).sin).const_mul
            (5 / 4 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) |>.add
          (((((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, t))).arctan).const_mul
            (4 / Real.pi)).const_mul w).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
      rw [hd.fderiv, injective_iff_map_eq_zero]
      rintro ⟨u, v⟩ huv
      have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) huv
      have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) huv
      have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) huv
      simp [hw.ne', hπ.ne'] at e0 e1 e2
      have hv : v = 0 := by
        rcases e2 with h0 | h0
        · exfalso
          nlinarith [sq_nonneg t]
        · exact h0
      have hu : u = 0 := by
        by_contra hu
        have s0 : Real.sin (2 * Real.pi * s) = 0 := by
          rcases e0 with h0 | h0
          · exact h0
          · exact absurd h0 hu
        have c0 : Real.cos (2 * Real.pi * s) = 0 := by
          rcases e1 with h0 | h0
          · exact h0
          · exact absurd h0 hu
        have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
        rw [s0, c0] at this
        norm_num at this
      rw [hu, hv]
      rfl
    rw [← mfderiv_eq_fderiv, hcomp] at hinj
    exact Function.Injective.of_comp hinj
  · have e' : bandMap a h w (s, t) = bandMap a h w (s', t') := congrArg Subtype.val e
    rw [bandMap_apply, bandMap_apply] at e'
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e'
    have ez := congrArg spacePlaneCoord e'
    simp only [pointAt_two] at e2
    rw [spacePlaneCoord_pointAt, spacePlaneCoord_pointAt, add_right_inj,
      mul_right_inj' (by norm_num)] at ez
    have h4 : (4 : ℝ) / Real.pi ≠ 0 := by positivity
    refine ⟨Real.arctan_injective (mul_left_cancel₀ h4 (mul_left_cancel₀ hw.ne'
      (add_left_cancel e2))), ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext ez).symm
    exact ⟨m, mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) (by rw [hm]; ring)⟩
  · simp [bandMap_apply]
  · ext q
    constructor
    · rintro ⟨x, ⟨i, s, t, ht, rfl⟩, rfl⟩
      show bandMap a h w (s, t) ∈ _
      rw [bandMap_apply]
      refine ⟨?_, ?_⟩
      · rw [pointAt_two]
        obtain ⟨h1, h2⟩ := abs_le.1 (harc t ht)
        constructor <;> nlinarith
      · show ‖spacePlaneCoord _ - a‖ = _
        rw [spacePlaneCoord_pointAt, add_sub_cancel_left, norm_mul, Circle.norm_coe,
          Complex.norm_real]
        norm_num
    · rintro ⟨hq, hn⟩
      change ‖spacePlaneCoord q - a‖ = 5 / 4 at hn
      set t := Real.tan (Real.pi / 4 * ((q 2 - h) / w)) with ht
      have hr : |(q 2 - h) / w| ≤ 1 := by
        rw [abs_div, abs_of_pos hw, div_le_one hw, abs_le]
        constructor <;> linarith [hq.1, hq.2]
      obtain ⟨hr1, hr2⟩ := abs_le.1 hr
      have hlo : -(Real.pi / 2) < Real.pi / 4 * ((q 2 - h) / w) := by nlinarith
      have hhi : Real.pi / 4 * ((q 2 - h) / w) < Real.pi / 2 := by nlinarith
      have htt : Real.arctan t = Real.pi / 4 * ((q 2 - h) / w) := Real.arctan_tan hlo hhi
      have htab : |t| ≤ 1 := by
        rw [abs_le]
        constructor
        · by_contra hc
          push Not at hc
          have := Real.arctan_strictMono hc
          rw [Real.arctan_neg, Real.arctan_one, htt] at this
          nlinarith
        · by_contra hc
          push Not at hc
          have := Real.arctan_strictMono hc
          rw [Real.arctan_one, htt] at this
          nlinarith
      obtain ⟨s, hs⟩ := Circle.exists_exp_two_pi_mul
        ⟨(spacePlaneCoord q - a) / ((5 / 4 : ℝ) : ℂ), by
          simp [Submonoid.unitSphere, hn]⟩
      refine ⟨_, ⟨0, s, t, htab, rfl⟩, ?_⟩
      show bandMap a h w (s, t) = q
      have hs' := congrArg (fun z : Circle => (z : ℂ)) hs
      simp only at hs'
      rw [bandMap_apply, htt, hs', mul_div_cancel₀ _ (by norm_num), add_sub_cancel]
      conv_rhs => rw [← pointAt_spacePlaneCoord q]
      congr 1
      field_simp
      ring

/-- For every hole the band of the hypothesis on longitudes exists: a vertical band on the circle
of radius `5/4` about the hole, inside its handlebody.  Its sign is `-1` at this hole and `1` at
the other holes. -/
theorem exists_longitude_holeSign (k : Fin genera.length) (j : Fin (genera.get k)) :
    ∃ (C : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)) (h w : ℝ),
      0 < w ∧ 2 * (k : ℕ) < h - w ∧ h + w < 2 * (k : ℕ) + 1 ∧
      Subtype.val '' (C : Set (standardHandlebodies genera)) =
        {p : EuclideanSpace ℝ (Fin 3) | p 2 ∈ Icc (h - w) (h + w) ∧
          ‖(⟨p 0, p 1⟩ : ℂ) - 3 * ((j : ℕ) + 1)‖ = 5 / 4} ∧
      holeSign C k j = -1 ∧
      (∀ i : Fin (genera.get k), i ≠ j → holeSign C k i = 1) ∧
      ∀ l : Fin genera.length, l ≠ k → ∀ i, holeSign C l i = 1 := by
  set a : ℂ := 3 * (((j : ℕ) : ℂ) + 1) with ha
  have hgap : ∀ i : Fin (genera.get k), i ≠ j → (3 : ℝ) ≤ ‖3 * (((i : ℕ) : ℂ) + 1) - a‖ := by
    intro i hi
    have h0 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 :=
      sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne hi)
    have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
      have := (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
      push_cast at this
      exact this
    rw [ha, show 3 * (((i : ℕ) : ℂ) + 1) - 3 * (((j : ℕ) : ℂ) + 1) =
      ((3 * (((i : ℕ) : ℝ) - (j : ℕ)) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hin : ∀ (z : Circle) (t : ℝ), t ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) →
      pointAt (a + ((5 / 4 : ℝ) : ℂ) * z) t ∈ standardHandlebodies genera := by
    intro z t ht
    refine ⟨k, by rwa [pointAt_two], ?_, fun i => ?_⟩
    · rw [spacePlaneCoord_pointAt]
      refine (norm_add_le _ _).trans_lt ?_
      have hj : ((j : ℕ) : ℝ) + 1 ≤ (genera.get k : ℕ) := by exact_mod_cast j.2
      rw [ha, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real,
        show ((j : ℕ) : ℂ) + 1 = (((j : ℕ) + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast,
        Nat.cast_succ, show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(5 / 4 : ℝ)‖ = 5 / 4 by norm_num]
      linarith
    · rw [spacePlaneCoord_pointAt]
      rcases eq_or_ne i j with rfl | hi
      · rw [ha, add_sub_cancel_left, norm_mul, Circle.norm_coe, Complex.norm_real]
        norm_num
      · have h1 := hgap i hi
        have h2 := norm_sub_norm_le (3 * (((i : ℕ) : ℂ) + 1) - a) (((5 / 4 : ℝ) : ℂ) * z)
        rw [norm_mul, Circle.norm_coe, Complex.norm_real] at h2
        rw [show a + ((5 / 4 : ℝ) : ℂ) * z - 3 * (((i : ℕ) : ℂ) + 1) =
          -(3 * (((i : ℕ) : ℂ) + 1) - a - ((5 / 4 : ℝ) : ℂ) * z) by ring, norm_neg]
        norm_num at h2 ⊢
        linarith
  set h : ℝ := 2 * (k : ℕ) + 1 / 2 with hh
  have hmem : ∀ p, bandMap a h (1 / 8) p ∈ standardHandlebodies genera := fun p => by
    rw [bandMap_apply]
    refine hin _ _ ?_
    have hπ := Real.pi_pos
    have h1 := Real.neg_pi_div_two_lt_arctan p.2
    have h2 := Real.arctan_lt_pi_div_two p.2
    have e : 4 / Real.pi * (Real.pi / 2) = 2 := by field_simp; norm_num
    have h4 : (0 : ℝ) < 4 / Real.pi := by positivity
    constructor <;> nlinarith [mul_lt_mul_of_pos_left h1 h4, mul_lt_mul_of_pos_left h2 h4]
  obtain ⟨b, hb, hcore, himg⟩ := exists_bandFamily a h (1 / 8) (by norm_num) hmem
  set C : Skein.FramedLink (𝓡 3) (standardHandlebodies genera) := ⟨Skein.bandSet b, 1, b, hb, rfl⟩
  have hh' : h ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := by
    constructor <;> simp [hh]
    linarith
  set c := roundCircle a (5 / 4) h fun z => hin z h hh' with hc
  have hC : C.HasCores fun _ : Fin 1 => c := ⟨b, hb, rfl, fun i s => by
    refine Subtype.ext ?_
    rw [Subsingleton.elim i 0, hcore s]
    simp [hc, roundCircle]⟩
  refine ⟨C, h, 1 / 8, by norm_num, by rw [hh]; linarith, by rw [hh]; linarith, himg, ?_,
    fun i hi => ?_, fun l hl i => ?_⟩
  · rw [holeSign_eq hC, Fin.sum_univ_one,
      (holeWinding_roundCircle k j a (5 / 4) h (by norm_num) hh' _).1 (by rw [← ha]; norm_num),
      zpow_one]
  · rw [holeSign_eq hC, Fin.sum_univ_one,
      (holeWinding_roundCircle k i a (5 / 4) h (by norm_num) hh' _).2
        (by linarith [hgap i hi]), zpow_zero]
  · rw [holeSign_eq hC, Fin.sum_univ_one, holeWinding_eq_zero_of_other (i := k) (Ne.symm hl) i,
      zpow_zero]
    simpa [hc, roundCircle, pointAt_two] using hh'

end StandardHandlebodiesSanity

end Export

end
