/-
Tests for the planar models of the surfaces of the circle: Dehn twists, half twists, reflections of
glued surfaces, and the classes which commute with the reflections.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.CircleCellsExist
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.CircleCellsTwist
import Canon.Lemmas.Bordism.DehnTwistClass
import Canon.Lemmas.Bordism.ProductChart
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.Surface.AnnulusTwist
import Canon.Lemmas.Surface.PlanarHalfTwist
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt

noncomputable section

namespace BordismB

namespace CircleCellsSanity

open scoped Manifold ContDiff Topology ComplexConjugate
open Set
open Surface.AnnulusTwist (profile profile_of_le profile_of_ge contDiff_profile)

/-! ### Rotations of the circle -/

/-- The rotations of the circle are the multiplications by the points `e^{ia}`. -/
theorem isCircleRotation_iff (r : ℝ → circle.carrier → circle.carrier) :
    IsCircleRotation r ↔ r = fun (a : ℝ) (w : Circle) => Circle.exp a * w :=
  ⟨fun h => eq_of_heq h.2, fun h => ⟨rfl, heq_of_eq h⟩⟩

/-- The circle is not the disjoint union of two circles. -/
theorem circle_ne_sum : circle ≠ circle.sum circle := by
  intro h
  have hc : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  have hc' : ConnectedSpace (circle.sum circle).carrier := h ▸ hc
  have hopen : IsClopen (range (Sum.inl : circle.carrier → (circle.sum circle).carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  have hp : PreconnectedSpace (circle.carrier ⊕ circle.carrier) := hc'.toPreconnectedSpace
  have huniv : range (Sum.inl : circle.carrier → (circle.sum circle).carrier) = univ :=
    (isClopen_iff.1 hopen).resolve_left (range_nonempty _).ne_empty
  have hmem : (Sum.inr (1 : Circle) : (circle.sum circle).carrier) ∈
      range (Sum.inl : circle.carrier → (circle.sum circle).carrier) := huniv ▸ mem_univ _
  obtain ⟨w, hw⟩ := hmem
  exact Sum.inl_ne_inr hw

/-- There are no rotations of the disjoint union of two circles. -/
theorem not_isCircleRotation_sum
    (r : ℝ → (circle.sum circle).carrier → (circle.sum circle).carrier) : ¬ IsCircleRotation r :=
  fun h => circle_ne_sum h.1.symm

/-- A rotation by a full turn is the identity, and the rotations add up. -/
theorem IsCircleRotation.apply_add {M : ClosedOrientedManifold 1} {r : ℝ → M.carrier → M.carrier}
    (h : IsCircleRotation r) (a b : ℝ) (x : M.carrier) : r (a + b) x = r a (r b x) := by
  obtain ⟨rfl, hr⟩ := h
  obtain rfl := eq_of_heq hr
  change Circle.exp (a + b) * (show Circle from x) =
    Circle.exp a * (Circle.exp b * (show Circle from x))
  rw [Circle.exp_add, mul_assoc]

/-! ### Dehn twists -/

/-- A continuous real function on `[0, 1]` whose values give the trivial rotation takes equal
values at `0` and `1`. -/
theorem eq_of_circleExp_eq_one {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * g t) = 1) : g 0 = g 1 := by
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, g t = n := by
    intro t ht
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (h t ht)
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpi (by rw [hn]; ring)
  by_contra hne
  obtain ⟨n₀, hn₀⟩ := hint 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨n₁, hn₁⟩ := hint 1 (right_mem_Icc.2 zero_le_one)
  have hnn : n₀ ≠ n₁ := fun hh => hne (by rw [hn₀, hn₁, hh])
  rcases lt_or_gt_of_ne hnn with hlt | hgt
  · have hmem : (n₀ : ℝ) + 1 / 2 ∈ Icc (g 0) (g 1) := by
      rw [hn₀, hn₁]
      have : (n₀ : ℝ) + 1 ≤ n₁ := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc zero_le_one hg.continuousOn hmem
    obtain ⟨k, hk⟩ := hint t ht
    rw [hk] at hgt'
    have h2 : ((2 * (k - n₀) : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h3 : (2 * (k - n₀) : ℤ) = 1 := by exact_mod_cast h2
    omega
  · have hmem : (n₁ : ℝ) + 1 / 2 ∈ Icc (g 1) (g 0) := by
      rw [hn₀, hn₁]
      have : (n₁ : ℝ) + 1 ≤ n₀ := by exact_mod_cast hgt
      constructor <;> linarith
    obtain ⟨t, ht, hgt'⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn hmem
    obtain ⟨k, hk⟩ := hint t ht
    rw [hk] at hgt'
    have h2 : ((2 * (k - n₁) : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h3 : (2 * (k - n₁) : ℤ) = 1 := by exact_mod_cast h2
    omega

/-- A Dehn twist is not the identity: it turns the outgoing circle once around relative to the
incoming circle. -/
theorem IsDehnTwist.ne_id {M : ClosedOrientedManifold 1} {S : BordismB M M}
    {ψ : S.carrier → S.carrier} (h : IsDehnTwist ψ) : ψ ≠ id := by
  obtain ⟨r, f, c, g, ⟨rfl, hr⟩, -, hg, h0, h1, h⟩ := h
  obtain rfl := eq_of_heq hr
  intro hid
  have key : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * g t) = 1 := by
    intro t ht
    have h2 := h ⟨t, ht⟩ (1 : Circle)
    rw [hid] at h2
    have h3 : (1 : Circle) = Circle.exp (2 * Real.pi * g t) * 1 :=
      congrArg Prod.snd (c.injective h2)
    rw [mul_one] at h3
    exact h3.symm
  have := eq_of_circleExp_eq_one hg.continuous key
  rw [h0.self_of_nhds, h1.self_of_nhds] at this
  exact zero_ne_one this

/-- The twist of `[0, 1] × S¹` with angle profile `g`: the circle at height `t` is rotated by
the angle `2π g(t)`. -/
def twistMap (g : ℝ → ℝ) (p : Icc (0 : ℝ) 1 × Circle) : Icc (0 : ℝ) 1 × Circle :=
  (p.1, Circle.exp (2 * Real.pi * g p.1) * p.2)

/-- On the cylinder over the circle, the Dehn twists are the twists of `[0, 1] × S¹` whose
angle profile is smooth, `0` near `0` and `1` near `1`: the product structure of the definition
is the one of the cylinder. -/
theorem isDehnTwist_cylinder_iff (ψ : (cylinder circle).carrier → (cylinder circle).carrier) :
    IsDehnTwist ψ ↔ ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ᶠ t in 𝓝 0, g t = 0) ∧
      (∀ᶠ t in 𝓝 1, g t = 1) ∧
      ∀ p, cylinderDiffeomorph circle (ψ p) = twistMap g (cylinderDiffeomorph circle p) := by
  constructor
  · rintro ⟨r, f, c, g, hr, hc, hg, h0, h1, h⟩
    obtain rfl := (isCircleRotation_iff r).1 hr
    obtain rfl := hc.chart_eq (isProduct_cylinder circle)
    refine ⟨g, hg, h0, h1, fun p => ?_⟩
    have h2 := h (cylinderDiffeomorph circle p).1 (cylinderDiffeomorph circle p).2
    rw [Prod.mk.eta, Diffeomorph.symm_apply_apply] at h2
    rw [h2, Diffeomorph.apply_symm_apply]
    rfl
  · rintro ⟨g, hg, h0, h1, h⟩
    refine ⟨fun (a : ℝ) (w : Circle) => Circle.exp a * w, id, (cylinderDiffeomorph circle).symm,
      g, ⟨rfl, HEq.rfl⟩, isProduct_cylinder circle, hg, h0, h1, fun u x => ?_⟩
    have h2 := h ((cylinderDiffeomorph circle).symm (u, x))
    rw [Diffeomorph.apply_symm_apply] at h2
    exact ((cylinderDiffeomorph circle).symm_apply_apply _).symm.trans
      (congrArg (cylinderDiffeomorph circle).symm h2)

/-- The point of the cylinder over the circle at height `t` over `w`. -/
def pt (t : Icc (0 : ℝ) 1) (w : Circle) : (cylinder circle).carrier :=
  (cylinderDiffeomorph circle).symm (t, w)

/-- A Dehn twist with profile `f` rotates the circle at height `t` by the angle `2π f(t)`. -/
theorem apply_pt {ψ : (cylinder circle).carrier → (cylinder circle).carrier} {f : ℝ → ℝ}
    (h : ∀ p, cylinderDiffeomorph circle (ψ p) = twistMap f (cylinderDiffeomorph circle p))
    (t : Icc (0 : ℝ) 1) (w : Circle) : ψ (pt t w) = pt t (Circle.exp (2 * Real.pi * f t) * w) :=
  h (pt t w)

/-- A Dehn twist of the cylinder over the circle preserves the height. -/
theorem IsDehnTwist.fst_eq {ψ : (cylinder circle).carrier → (cylinder circle).carrier}
    (h : IsDehnTwist ψ) (p : (cylinder circle).carrier) :
    (cylinderDiffeomorph circle (ψ p)).1 = (cylinderDiffeomorph circle p).1 := by
  obtain ⟨f, -, -, -, hf⟩ := (isDehnTwist_cylinder_iff ψ).1 h
  rw [hf p]
  rfl

/-- The composite of two Dehn twists is not the identity: the inverse of a Dehn twist, the
twist in the other sense, is not a Dehn twist. -/
theorem comp_ne_id {ψ ψ' : (cylinder circle).carrier → (cylinder circle).carrier}
    (h : IsDehnTwist ψ) (h' : IsDehnTwist ψ') : ψ ∘ ψ' ≠ id := by
  obtain ⟨f, hf, h0, h1, h⟩ := (isDehnTwist_cylinder_iff ψ).1 h
  obtain ⟨f', hf', h0', h1', h'⟩ := (isDehnTwist_cylinder_iff ψ').1 h'
  intro hid
  have key : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * (f t + f' t)) = 1 := by
    intro t ht
    have h2 : ψ (ψ' (pt ⟨t, ht⟩ 1)) = pt ⟨t, ht⟩ 1 := congrFun hid _
    rw [apply_pt h', apply_pt h] at h2
    have h3 : Circle.exp (2 * Real.pi * f t) * (Circle.exp (2 * Real.pi * f' t) * 1) = 1 :=
      congrArg Prod.snd h2
    rw [mul_add, Circle.exp_add]
    rwa [mul_one] at h3
  have := eq_of_circleExp_eq_one (g := fun t => f t + f' t)
    (hf.continuous.add hf'.continuous) key
  rw [h0.self_of_nhds, h1.self_of_nhds, h0'.self_of_nhds, h1'.self_of_nhds] at this
  norm_num at this

/-- The composite of two Dehn twists is not a Dehn twist. -/
theorem not_isDehnTwist_comp {ψ ψ' : (cylinder circle).carrier → (cylinder circle).carrier}
    (h : IsDehnTwist ψ) (h' : IsDehnTwist ψ') : ¬ IsDehnTwist (ψ ∘ ψ') := by
  obtain ⟨f, hf, h0, h1, h⟩ := (isDehnTwist_cylinder_iff ψ).1 h
  obtain ⟨f', hf', h0', h1', h'⟩ := (isDehnTwist_cylinder_iff ψ').1 h'
  intro hcomp
  obtain ⟨g, hg, g0, g1, hc⟩ := (isDehnTwist_cylinder_iff _).1 hcomp
  have key : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * (f t + f' t - g t)) = 1 := by
    intro t ht
    have h2 : ψ (ψ' (pt ⟨t, ht⟩ 1)) = pt ⟨t, ht⟩ (Circle.exp (2 * Real.pi * g t) * 1) :=
      apply_pt hc ⟨t, ht⟩ 1
    rw [apply_pt h', apply_pt h] at h2
    have h3 : Circle.exp (2 * Real.pi * f t) * (Circle.exp (2 * Real.pi * f' t) * 1) =
        Circle.exp (2 * Real.pi * g t) * 1 := congrArg Prod.snd h2
    rw [mul_sub, Circle.exp_sub, mul_add, Circle.exp_add]
    rw [mul_one, mul_one] at h3
    rw [h3, div_self']
  have := eq_of_circleExp_eq_one (g := fun t => f t + f' t - g t)
    ((hf.continuous.add hf'.continuous).sub hg.continuous) key
  rw [h0.self_of_nhds, h1.self_of_nhds, h0'.self_of_nhds, h1'.self_of_nhds, g0.self_of_nhds,
    g1.self_of_nhds] at this
  norm_num at this

/-- The twist with a smooth angle profile is a smooth map of `[0, 1] × S¹`. -/
theorem contMDiff_twistMap {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ (twistMap f) := by
  have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × Circle => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have ha : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × Circle => 2 * Real.pi * f p.1) :=
    contMDiff_const.mul (hf.contMDiff.comp ht)
  exact contMDiff_fst.prodMk ((contMDiff_circleExp.comp ha).mul contMDiff_snd)

/-- Twists compose by adding the angle profiles. -/
theorem twistMap_twistMap (f g : ℝ → ℝ) (p : Icc (0 : ℝ) 1 × Circle) :
    twistMap f (twistMap g p) = twistMap (fun t => f t + g t) p := by
  refine Prod.ext rfl ?_
  change Circle.exp (2 * Real.pi * f p.1) * (Circle.exp (2 * Real.pi * g p.1) * p.2) =
    Circle.exp (2 * Real.pi * (f p.1 + g p.1)) * p.2
  rw [← mul_assoc, ← Circle.exp_add, mul_add]

/-- The twist with zero profile is the identity. -/
theorem twistMap_zero (p : Icc (0 : ℝ) 1 × Circle) : twistMap (fun _ => 0) p = p := by
  refine Prod.ext rfl ?_
  change Circle.exp _ * p.2 = p.2
  rw [mul_zero, Circle.exp_zero, one_mul]

/-- The twist of `[0, 1] × S¹` with the standard profile, as a diffeomorphism. -/
def twistDiffeomorph : (Icc (0 : ℝ) 1 × Circle) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), (𝓡∂ 1).prod (𝓡 1)⟯
    (Icc (0 : ℝ) 1 × Circle) where
  toFun := twistMap profile
  invFun := twistMap fun t => -profile t
  left_inv p := by
    rw [twistMap_twistMap]
    simpa using twistMap_zero p
  right_inv p := by
    rw [twistMap_twistMap]
    simpa using twistMap_zero p
  contMDiff_toFun := contMDiff_twistMap contDiff_profile
  contMDiff_invFun := contMDiff_twistMap contDiff_profile.neg

/-- The Dehn twist of the cylinder over the circle with the standard profile, as a
diffeomorphism. -/
def dehnTwist : (cylinder circle).carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
    (cylinder circle).carrier :=
  (cylinderDiffeomorph circle).trans (twistDiffeomorph.trans (cylinderDiffeomorph circle).symm)

/-- The standard profile is a profile of a Dehn twist. -/
theorem isDehnTwist_dehnTwist : IsDehnTwist dehnTwist := by
  refine (isDehnTwist_cylinder_iff _).2 ⟨profile, contDiff_profile, ?_, ?_, fun p => rfl⟩
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
    exact profile_of_le (le_of_lt ht)
  · filter_upwards [Ioi_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
    exact profile_of_ge (le_of_lt ht)

/-- Under the exchange of the two factors, the twist of `[0, 1] × S¹` with the standard profile
is the twist by one turn of the annulus `S¹ × [0, 1]`, the model of the Dehn twists of a
surface. -/
theorem swap_twistMap_profile (p : Icc (0 : ℝ) 1 × Circle) :
    (twistMap profile p).swap = Surface.AnnulusTwist.twist 1 p.swap := by
  rw [Surface.AnnulusTwist.twist_apply]
  refine Prod.ext ?_ rfl
  change Circle.exp (2 * Real.pi * profile p.1) * p.2 =
    p.2 * Circle.exp (2 * Real.pi * 1 * profile p.1)
  rw [mul_one, mul_comm]

/-- Below height `1 / 3` the twist with the standard profile is the identity. -/
theorem twistMap_profile_of_le {q : Icc (0 : ℝ) 1 × Circle} (h : (q.1 : ℝ) ≤ 1 / 3) :
    twistMap profile q = q := by
  refine Prod.ext rfl ?_
  change Circle.exp (2 * Real.pi * profile q.1) * q.2 = q.2
  rw [profile_of_le h, mul_zero, Circle.exp_zero, one_mul]

/-- Above height `2 / 3` the twist with the standard profile is the identity. -/
theorem twistMap_profile_of_ge {q : Icc (0 : ℝ) 1 × Circle} (h : 2 / 3 ≤ (q.1 : ℝ)) :
    twistMap profile q = q := by
  refine Prod.ext rfl ?_
  change Circle.exp (2 * Real.pi * profile q.1) * q.2 = q.2
  rw [profile_of_ge h, mul_one, Circle.exp_two_pi, one_mul]

/-- Below height `1 / 3` the Dehn twist with the standard profile is the identity. -/
theorem dehnTwist_of_le {p : (cylinder circle).carrier}
    (hp : ((cylinderDiffeomorph circle p).1 : ℝ) ≤ 1 / 3) : dehnTwist p = p :=
  twistMap_profile_of_le (q := cylinderDiffeomorph circle p) hp

/-- Above height `2 / 3` the Dehn twist with the standard profile is the identity. -/
theorem dehnTwist_of_ge {p : (cylinder circle).carrier}
    (hp : 2 / 3 ≤ ((cylinderDiffeomorph circle p).1 : ℝ)) : dehnTwist p = p :=
  twistMap_profile_of_ge (q := cylinderDiffeomorph circle p) hp

/-- The Dehn twist with the standard profile preserves the orientation of the cylinder: it is a
diffeomorphism of a connected manifold which is the identity near the bottom circle. -/
theorem preserves_dehnTwist :
    (cylinder circle).orientation.Preserves (cylinder circle).orientation dehnTwist := by
  intro x
  have : PreconnectedSpace (cylinder circle).carrier :=
    inferInstanceAs (PreconnectedSpace (Icc (0 : ℝ) 1 × Circle))
  let x₀ : (cylinder circle).carrier :=
    (cylinderDiffeomorph circle).symm (⟨0, by simp⟩, (1 : Circle))
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) isPreconnected_univ (fun y _ => dehnTwist.isLocalDiffeomorph y) (mem_univ x₀) ?_
    (mem_univ x)
  refine (Manifold.Orientation.preservesAt_id _ x₀).congr_of_eventuallyEq ?_
  have hopen : IsOpen {p : (cylinder circle).carrier |
      ((cylinderDiffeomorph circle p).1 : ℝ) < 1 / 3} :=
    isOpen_lt (continuous_subtype_val.comp
      (continuous_fst.comp (cylinderDiffeomorph circle).continuous)) continuous_const
  have hmem : x₀ ∈ {p : (cylinder circle).carrier |
      ((cylinderDiffeomorph circle p).1 : ℝ) < 1 / 3} := by
    change (0 : ℝ) < 1 / 3
    norm_num
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact (dehnTwist_of_le (le_of_lt hp)).symm

/-- The profile of the collars of the cylinder is at most `1 / 3` below `1`. -/
theorem collarProfile_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) : collarProfile t ≤ 1 / 3 := by
  unfold collarProfile
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- There is a class of a Dehn twist of the cylinder over the circle: the class of the mapping
cylinder of the Dehn twist with the standard profile. -/
theorem exists_isDehnTwist :
    ∃ a : TwoBordism.Class (cylinder circle) (cylinder circle), a.IsDehnTwist := by
  have hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < ε →
      dehnTwist ((cylinder circle).inCollar p) = (cylinder circle).inCollar p := by
    refine ⟨1, one_pos, fun p hp => dehnTwist_of_le ?_⟩
    change ((cylinderInCollar circle.carrier p).1 : ℝ) ≤ 1 / 3
    rw [cylinderInCollar_fst]
    exact collarProfile_le (Manifold.halfLineCoord_nonneg p.1) hp
  have hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < ε →
      dehnTwist ((cylinder circle).outCollar p) = (cylinder circle).outCollar p := by
    refine ⟨1, one_pos, fun p hp => dehnTwist_of_ge ?_⟩
    change 2 / 3 ≤ ((cylinderOutCollar circle.carrier p).1 : ℝ)
    rw [cylinderOutCollar_fst]
    have := collarProfile_le (Manifold.halfLineCoord_nonneg p.1) hp
    linarith
  exact ⟨_, dehnTwist, ⟨dehnTwist, preserves_dehnTwist, hin, hout, fun _ => rfl, rfl⟩,
    isDehnTwist_dehnTwist⟩

/-- The class of the cylinder over a bordism is the class of the mapping cylinder of the
identity. -/
theorem isMappingCylinder_id {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N) :
    (TwoBordism.Class.id S).IsMappingCylinder id :=
  ⟨Diffeomorph.refl _ _ _, fun x => Manifold.Orientation.preservesAt_id _ x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩, fun _ => rfl, rfl⟩

/-- A rotation of the levels of a cylinder over the circle which makes `n ≠ 0` turns has not
the class of the mapping cylinder of a map `ψ'` which carries one line `[0, 1] × {w₀}` into
itself.  An equivalence would carry the square `[0, 1] × ([0, 1] × {w₀})` to a square whose
circle coordinate is `w₀` on three sides and turns `n` times around on the fourth. -/
theorem ne_of_line {S : BordismB circle circle} {a b : TwoBordism.Class S S}
    {f : Circle → Circle}
    {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier}
    (hc : IsProduct S f c) {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) (h1 : g 1 ≠ 0)
    {ψ₀ ψ' : S.carrier → S.carrier} (hb : b.IsMappingCylinder ψ₀)
    (hrψ₀ : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      ψ₀ (c (u, w)) = c (u, Circle.exp (2 * Real.pi * g u) * w))
    (ha : a.IsMappingCylinder ψ') {w₀ : Circle} (hline : ∀ u, (c.symm (ψ' (c (u, w₀)))).2 = w₀) :
    a ≠ b := by
  intro hab
  obtain ⟨ψ, hψ, hin, hout, hψ₀, heq₀⟩ := hb
  obtain ⟨χ, hχ, hχin, hχout, hχψ, heq'⟩ := ha
  obtain rfl : (χ : S.carrier → S.carrier) = ψ' := funext hχψ
  have hw₀ := hline
  have hfψ : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      ψ (c (u, w)) = c (u, Circle.exp (2 * Real.pi * g u) * w) :=
    fun u w => by rw [hψ₀]; exact hrψ₀ u w
  have heq := heq'.symm.trans (hab.trans heq₀)
  obtain ⟨Φ, -, ε, hε, hsrc, htgt, hinC, houtC⟩ := TwoBordism.Class.mk_eq_mk_iff.1 heq
  -- the four faces
  have hz : ∀ t : ℝ, (Manifold.halfLineMk t).1 0 = max t 0 := fun t => by
    simp [Manifold.halfLineMk]
  have e0 : ∀ q : S.carrier,
      Φ ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), q) = ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), q) := by
    intro q
    have h := hsrc (Manifold.halfLineMk 0, q) (by rw [hz]; simpa using hε)
    have hc' : cylinderInCollar S.carrier (Manifold.halfLineMk 0, q) =
        ((⟨0, by simp⟩ : Icc (0 : ℝ) 1), q) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [cylinderInCollar_fst]
      simp [Manifold.halfLineCoord, hz, collarProfile]
    change Φ (cylinderInCollar _ _) = cylinderInCollar _ _ at h
    rwa [hc'] at h
  have e1 : ∀ q : S.carrier,
      Φ ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), q) = ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), ψ.symm (χ q)) := by
    intro q
    have h := htgt (Manifold.halfLineMk 0, χ q) (by rw [hz]; simpa using hε)
    have hc' : ∀ q' : S.carrier,
        cylinderOutCollar S.carrier (Manifold.halfLineMk 0, q') =
          ((⟨1, by simp⟩ : Icc (0 : ℝ) 1), q') := by
      intro q'
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [cylinderOutCollar_fst]
      simp [Manifold.halfLineCoord, hz, collarProfile]
    change Φ (cylinderOutCollar _ (Manifold.halfLineMk 0, χ.symm (χ q))) =
      cylinderOutCollar _ (Manifold.halfLineMk 0, ψ.symm (χ q)) at h
    rwa [χ.symm_apply_apply, hc', hc'] at h
  have c0 : ∀ w : Circle, S.inCollar (Manifold.halfLineMk 0, w) = c (⟨0, by simp⟩, w) :=
    fun w => hc.2.1 _ w _ (by simp [hz])
  have c1 : ∀ w : Circle, S.outCollar (Manifold.halfLineMk 0, f w) = c (⟨1, by simp⟩, w) :=
    fun w => hc.2.2 _ w _ (by simp [hz])
  have e2 : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      Φ (u, c (⟨0, by simp⟩, w)) = (u, c (⟨0, by simp⟩, w)) := by
    intro u w
    have h := hinC (Manifold.halfLineMk 0, (cylinderDiffeomorph circle).symm (u, w))
      (by rw [hz]; simpa using hε)
    change Φ (u, S.inCollar (Manifold.halfLineMk 0, w)) =
      (u, S.inCollar (Manifold.halfLineMk 0, w)) at h
    rwa [c0] at h
  have e3 : ∀ (u : Icc (0 : ℝ) 1) (w : Circle),
      Φ (u, c (⟨1, by simp⟩, w)) = (u, c (⟨1, by simp⟩, w)) := by
    intro u w
    have h := houtC (Manifold.halfLineMk 0, (cylinderDiffeomorph circle).symm (u, f w))
      (by rw [hz]; simpa using hε)
    change Φ (u, S.outCollar (Manifold.halfLineMk 0, f w)) =
      (u, S.outCollar (Manifold.halfLineMk 0, f w)) at h
    rwa [c1] at h
  -- the circle coordinate of the image of the square `[0, 1] × ([0, 1] × {1})`
  let P : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  have hP0 : P 0 = ⟨0, by simp⟩ := projIcc_left _
  have hP1 : P 1 = ⟨1, by simp⟩ := projIcc_right _
  have hpt : Continuous fun q : ℝ × ℝ => c (P q.2, w₀) :=
    c.continuous.comp ((hP.comp continuous_snd).prodMk continuous_const)
  have hΦ : Continuous fun q : ℝ × ℝ => Φ (P q.1, c (P q.2, w₀)) :=
    Φ.continuous.comp ((hP.comp continuous_fst).prodMk hpt)
  let H : C(ℝ × ℝ, Circle) :=
    ⟨fun q => (c.symm (Φ (P q.1, c (P q.2, w₀))).2).2,
      continuous_snd.comp (c.symm.continuous.comp (continuous_snd.comp hΦ))⟩
  have hH : ∀ q : ℝ × ℝ, H q = (c.symm (Φ (P q.1, c (P q.2, w₀))).2).2 :=
    fun _ => rfl
  have hbot : ∀ r : ℝ, H (r, 0) = w₀ := fun r => by
    rw [hH, hP0]
    exact (congrArg (fun z => (c.symm z.2).2) (e2 (P r) w₀)).trans
      (congrArg Prod.snd (c.symm_apply_apply _))
  have htop : ∀ r : ℝ, H (r, 1) = w₀ := fun r => by
    rw [hH, hP1]
    exact (congrArg (fun z => (c.symm z.2).2) (e3 (P r) w₀)).trans
      (congrArg Prod.snd (c.symm_apply_apply _))
  have hleft : ∀ t : ℝ, H (0, t) = w₀ := fun t => by
    rw [hH, hP0, e0, Diffeomorph.symm_apply_apply]
  -- the second coordinate is kept by the map, and the first one runs from `0` to `1`
  let T : ℝ → ℝ := fun t => ((c.symm (χ (c (P t, w₀)))).1 : ℝ)
  have hT : Continuous T := continuous_subtype_val.comp (continuous_fst.comp
    (c.symm.continuous.comp (χ.continuous.comp
      (c.continuous.comp (hP.prodMk continuous_const)))))
  have hT0 : T 0 = 0 := by
    obtain ⟨δ, hδ, hd⟩ := hχin
    have h := hd (Manifold.halfLineMk 0, w₀) (by rw [hz]; simpa using hδ)
    have h' := ((congrArg χ (c0 w₀)).symm.trans h).trans (c0 w₀)
    simp only [T, hP0, h', Diffeomorph.symm_apply_apply]
  have hT1 : T 1 = 1 := by
    obtain ⟨δ, hδ, hd⟩ := hχout
    have h := hd (Manifold.halfLineMk 0, f w₀) (by rw [hz]; simpa using hδ)
    have h' := ((congrArg χ (c1 w₀)).symm.trans h).trans (c1 w₀)
    simp only [T, hP1, h', Diffeomorph.symm_apply_apply]
  have hright : ∀ t : ℝ, H (1, t) = Circle.exp (-(2 * Real.pi * g (T t))) * w₀ := fun t => by
    obtain ⟨⟨u, w⟩, hu⟩ : ∃ p : Icc (0 : ℝ) 1 × Circle, c p = χ (c (P t, w₀)) :=
      c.surjective _
    have hw : w = w₀ := (congrArg Prod.snd (c.symm_apply_apply (u, w))).symm.trans
      ((congrArg (fun q => (c.symm q).2) hu).trans (hw₀ (P t)))
    subst hw
    have h := hfψ u (Circle.exp (-(2 * Real.pi * g u)) * w)
    rw [← mul_assoc, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, one_mul] at h
    have k : ψ.symm (χ (c (P t, w))) = c (u, Circle.exp (-(2 * Real.pi * g u)) * w) :=
      (congrArg ψ.symm (hu.symm.trans h.symm)).trans (ψ.symm_apply_apply _)
    have hTu : (u : ℝ) = T t :=
      (congrArg (fun q => ((q.1 : Icc (0 : ℝ) 1) : ℝ)) (c.symm_apply_apply (u, w))).symm.trans
        (congrArg (fun q => ((c.symm q).1 : ℝ)) hu)
    rw [hH, hP1, e1, ← hTu]
    exact (congrArg (fun q => (c.symm q).2) k).trans (congrArg Prod.snd (c.symm_apply_apply _))
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (H (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    H (0 : ℝ × ℝ) e₀ he₀
  have hL' : ∀ q, Circle.exp (L q) = H q := fun q => congrFun hL q
  have hLc : Continuous L := L.continuous
  have hb : (fun r : ℝ => L (r, 0)) = fun _ => L (0, 0) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun r => by rw [hL', hL', hbot, hbot]) 0 rfl
  have ht : (fun r : ℝ => L (r, 1)) = fun _ => L (0, 1) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun r => by rw [hL', hL', htop, htop]) 0 rfl
  have hl : (fun t : ℝ => L (0, t)) = fun _ => L (0, 0) :=
    Circle.eq_of_exp_eq (by fun_prop) continuous_const
      (fun t => by rw [hL', hL', hleft, hleft]) 0 rfl
  have hfc : Continuous fun t : ℝ => g (T t) := hg.comp hT
  have hr : (fun t : ℝ => L (1, t)) = fun t => L (1, 0) + -(2 * Real.pi * g (T t)) := by
    refine Circle.eq_of_exp_eq (by fun_prop) (by fun_prop) (fun t => ?_) 0 ?_
    · rw [hL', Circle.exp_add, hL', hbot, hright, mul_comm]
    · rw [hT0, h0]
      ring
  have k1 : L (1, 1) = L (1, 0) + -(2 * Real.pi * g 1) := by
    have h := congrFun hr 1
    change L (1, 1) = L (1, 0) + -(2 * Real.pi * g (T 1)) at h
    rwa [hT1] at h
  have k2 : L (1, 1) = L (0, 1) := congrFun ht 1
  have k3 : L (0, 1) = L (0, 0) := congrFun hl 1
  have k4 : L (1, 0) = L (0, 0) := congrFun hb 1
  exact mul_ne_zero Real.two_pi_pos.ne' h1 (by linarith)

/-- The class of a Dehn twist is not the class of the mapping cylinder of a map `ψ'` which
carries, in a product structure, one line `[0, 1] × {w₀}` into itself. -/
theorem not_isDehnTwist_of_line {M : ClosedOrientedManifold 1} {S : BordismB M M}
    {a : TwoBordism.Class S S} {ψ' : S.carrier → S.carrier} (ha : a.IsMappingCylinder ψ')
    (hline : ∀ (f : M.carrier → M.carrier)
      (c : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier),
      IsProduct S f c → Nonempty M.carrier → ∃ w₀, ∀ u, (c.symm (ψ' (c (u, w₀)))).2 = w₀) :
    ¬ a.IsDehnTwist := by
  rintro ⟨ψ₀, hψ₀, ⟨r, f, c, g, ⟨rfl, hr⟩, hc, hg, h0, h1, hrψ₀⟩⟩
  obtain rfl := eq_of_heq hr
  obtain ⟨w₀, hw₀⟩ := hline f c hc ⟨(1 : Circle)⟩
  exact ne_of_line hc hg.continuous h0.self_of_nhds (by rw [h1.self_of_nhds]; exact one_ne_zero)
    hψ₀ (fun u w => hrψ₀ u w) ha hw₀ rfl

/-- The class of a Dehn twist is not the identity class: the mapping cylinder of a Dehn twist of
a cylinder `S` over the circle is not equivalent to the cylinder `[0, 1] × S`. -/
theorem not_isDehnTwist_id {M : ClosedOrientedManifold 1} (S : BordismB M M) :
    ¬ (TwoBordism.Class.id S).IsDehnTwist :=
  not_isDehnTwist_of_line (isMappingCylinder_id S) fun _ c _ hM =>
    hM.elim fun w₀ => ⟨w₀, fun u => by rw [id_eq, c.symm_apply_apply]⟩

/-- The square of the class of a Dehn twist is not the identity class: the Dehn twist is not its
own inverse, so the two senses differ. -/
theorem IsDehnTwist.vcomp_self_ne_id {M : ClosedOrientedManifold 1} {S : BordismB M M}
    {a : TwoBordism.Class S S} (ha : a.IsDehnTwist) :
    TwoBordism.Class.vcomp a a ≠ TwoBordism.Class.id S := by
  obtain ⟨ψ, hψ, r, f, c, g, ⟨rfl, hr⟩, hc, hg, h0, h1, hrψ⟩ := ha
  obtain rfl := eq_of_heq hr
  obtain ⟨P, hP, rfl⟩ := hψ.exists_eq_ofDiffeo
  rw [TwoBordism.Class.vcomp_ofDiffeo]
  refine Ne.symm (ne_of_line hc (g := fun t => g t + g t) (hg.continuous.add hg.continuous)
    (by simp [h0.self_of_nhds]) (by norm_num [h1.self_of_nhds])
    (TwoBordism.Class.isMappingCylinder_ofDiffeo (P.trans P)) (fun u w => ?_)
    (isMappingCylinder_id S) (w₀ := (1 : Circle))
    fun u => congrArg Prod.snd (c.symm_apply_apply (u, (1 : Circle))))
  rw [CollarDiffeo.trans_apply, hP, hP]
  refine (congrArg ψ (hrψ u w)).trans ((hrψ u _).trans (congrArg (fun z => c (u, z)) ?_))
  change Circle.exp _ * (Circle.exp _ * w) = _
  rw [← mul_assoc, ← Circle.exp_add, ← mul_add]

/-! ### Reflections of glued surfaces -/

/-- The map `(u, x) ↦ (u, ρ x)` of the cylinder over `M` induced by a map `ρ` of `M`. -/
def cylinderMap {m : ℕ} (M : ClosedOrientedManifold m) (ρ : M.carrier → M.carrier)
    (p : (cylinder M).carrier) : (cylinder M).carrier :=
  (cylinderDiffeomorph M).symm ((cylinderDiffeomorph M p).1, ρ (cylinderDiffeomorph M p).2)

/-- The induced map of the cylinder carries the collar line of the incoming end over `x` to the
line over `ρ x`. -/
theorem cylinderMap_inCollar {m : ℕ} (M : ClosedOrientedManifold m) (ρ : M.carrier → M.carrier)
    (t : EuclideanHalfSpace 1) (x : M.carrier) :
    cylinderMap M ρ ((cylinder M).inCollar (t, x)) = (cylinder M).inCollar (t, ρ x) :=
  rfl

/-- The induced map of the cylinder carries the collar line of the outgoing end over `x` to the
line over `ρ x`. -/
theorem cylinderMap_outCollar {m : ℕ} (M : ClosedOrientedManifold m) (ρ : M.carrier → M.carrier)
    (t : EuclideanHalfSpace 1) (x : M.carrier) :
    cylinderMap M ρ ((cylinder M).outCollar (t, x)) = (cylinder M).outCollar (t, ρ x) :=
  rfl

/-- The reflections of the cylinder over `M` as a product are the maps `(u, x) ↦ (u, ρ x)` for the
continuous involutions `ρ` of `M` which fix no nonempty open set pointwise. -/
theorem isFibrewise_cylinder_iff {m : ℕ} (M : ClosedOrientedManifold m)
    (τ : (cylinder M).carrier → (cylinder M).carrier) :
    IsFibrewise τ ↔ ∃ ρ, Continuous ρ ∧ Function.Involutive ρ ∧ Dense {x | ρ x ≠ x} ∧
      τ = cylinderMap M ρ := by
  constructor
  · rintro ⟨f, c, ρ, hc, hρc, hρi, hρd, h⟩
    obtain rfl := hc.chart_eq (isProduct_cylinder M)
    refine ⟨ρ, hρc, hρi, hρd, funext fun p => ?_⟩
    have h2 := h (cylinderDiffeomorph M p).1 (cylinderDiffeomorph M p).2
    rwa [Prod.mk.eta, Diffeomorph.symm_apply_apply] at h2
  · rintro ⟨ρ, hρc, hρi, hρd, rfl⟩
    exact ⟨id, (cylinderDiffeomorph M).symm, ρ, isProduct_cylinder M, hρc, hρi, hρd,
      fun u x => rfl⟩

/-- The identity of a cylinder over the circle is not a reflection: it fixes every point. -/
theorem not_isFibrewise_id : ¬ IsFibrewise (id : (cylinder circle).carrier → _) := by
  intro h
  obtain ⟨ρ, -, -, hd, hρ⟩ := (isFibrewise_cylinder_iff circle _).1 h
  obtain ⟨x, -, hx⟩ := dense_iff_inter_open.1 hd univ isOpen_univ ⟨(1 : Circle), trivial⟩
  exact hx (congrArg Prod.snd (congrFun hρ (pt ⟨0, by simp⟩ x))).symm

/-- The Dehn twist does not preserve the product structure of the cylinder: it is not of the
form `(u, x) ↦ (u, ρ x)`. -/
theorem not_isFibrewise_dehnTwist : ¬ IsFibrewise dehnTwist := by
  intro h
  obtain ⟨ρ, -, -, -, hρ⟩ := (isFibrewise_cylinder_iff circle _).1 h
  have h2 : ∀ (t : Icc (0 : ℝ) 1) (w : Circle),
      Circle.exp (2 * Real.pi * profile t) * w = ρ w := by
    intro t w
    have h3 : dehnTwist (pt t w) = cylinderMap circle ρ (pt t w) := congrFun hρ _
    exact congrArg Prod.snd h3
  have key : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (2 * Real.pi * profile t) = 1 := by
    intro t ht
    have h4 := h2 ⟨t, ht⟩ 1
    have h5 := h2 ⟨0, by simp⟩ 1
    rw [mul_one] at h4 h5
    rw [h4, ← h5]
    change Circle.exp (2 * Real.pi * profile 0) = 1
    rw [profile_of_le (by norm_num), mul_zero, Circle.exp_zero]
  have := eq_of_circleExp_eq_one contDiff_profile.continuous key
  rw [profile_of_le (by norm_num), profile_of_ge (by norm_num)] at this
  exact zero_ne_one this

/-- A fibrewise map of a product acts in the same way on the two ends: it carries the incoming
boundary point over `x` and the outgoing boundary point over `f x` to the points over `ρ x`
and `f (ρ x)`, for one map `ρ`. -/
theorem IsFibrewise.exists_boundary {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}
    {τ : S.carrier → S.carrier} (h : IsFibrewise τ) :
    ∃ (f : M.carrier → N.carrier) (ρ : M.carrier → M.carrier), ∀ x,
      τ (S.inCollar (Manifold.halfLineMk 0, x)) = S.inCollar (Manifold.halfLineMk 0, ρ x) ∧
      τ (S.outCollar (Manifold.halfLineMk 0, f x)) =
        S.outCollar (Manifold.halfLineMk 0, f (ρ x)) := by
  obtain ⟨f, c, ρ, hc, -, -, -, h⟩ := h
  have hz : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  have c0 : ∀ x, S.inCollar (Manifold.halfLineMk 0, x) = c (⟨0, by simp⟩, x) :=
    fun x => hc.2.1 _ x _ (by simp [hz])
  have c1 : ∀ x, S.outCollar (Manifold.halfLineMk 0, f x) = c (⟨1, by simp⟩, x) :=
    fun x => hc.2.2 _ x _ (by simp [hz])
  exact ⟨f, ρ, fun x => ⟨by rw [c0, c0, h], by rw [c1, c1, h]⟩⟩

/-- Commuting with the reflection `(u, w) ↦ (u, w⁻¹)` excludes Dehn twists: the class of the
mapping cylinder of a diffeomorphism of the cylinder over the circle which commutes with it is
not the class of a Dehn twist.  So equivariance tells apart the classes that differ by a twist
of a cylinder, as the associator and the unitors must. -/
theorem not_isDehnTwist_of_isEquivariant {a : TwoBordism.Class (cylinder circle) (cylinder circle)}
    (h : a.IsEquivariant (cylinderMap circle (Inv.inv : Circle → Circle))
      (cylinderMap circle (Inv.inv : Circle → Circle))) : ¬ a.IsDehnTwist := by
  obtain ⟨ψ, hψ, hcomm⟩ := h
  refine not_isDehnTwist_of_line hψ fun f c hc _ => ?_
  obtain rfl := hc.chart_eq (isProduct_cylinder circle)
  obtain ⟨Ψ, -, ⟨δ, hδ, hin⟩, -, hΨ, -⟩ := hψ
  let w : ℝ → Circle := fun t =>
    (cylinderDiffeomorph circle (Ψ (pt (projIcc 0 1 zero_le_one t) 1))).2
  have hw : ∀ t, w t = (w t)⁻¹ := fun t => by
    have h := congrArg (fun z => (cylinderDiffeomorph circle z).2)
      (hcomm (pt (projIcc 0 1 zero_le_one t) 1))
    rw [← hΨ, ← hΨ, show cylinderMap circle (Inv.inv : Circle → Circle)
      (pt (projIcc 0 1 zero_le_one t) 1) = pt (projIcc 0 1 zero_le_one t) 1 from
        congrArg (fun z : Circle => pt (projIcc 0 1 zero_le_one t) z) inv_one] at h
    exact h
  let y : ℝ → ℝ := fun t => (w t : ℂ).re
  have hy : Continuous y := Complex.continuous_re.comp (continuous_subtype_val.comp
    (continuous_snd.comp ((cylinderDiffeomorph circle).continuous.comp (Ψ.continuous.comp
      ((cylinderDiffeomorph circle).symm.continuous.comp
        (continuous_projIcc.prodMk continuous_const))))))
  have hsq : ∀ t, (w t : ℂ).im = 0 ∧ y t ^ 2 = 1 := fun t => by
    have h1 := congrArg (fun z : Circle => (z : ℂ).im) (hw t)
    simp only [Circle.coe_inv_eq_conj, Complex.conj_im] at h1
    have h2 := Circle.normSq_coe (w t)
    have him : (w t : ℂ).im = 0 := by linarith
    rw [Complex.normSq_apply, him] at h2
    exact ⟨him, by simp only [y]; linarith⟩
  have h0 : w 0 = 1 := by
    have h := hin (Manifold.halfLineMk 0, (1 : Circle)) (by simpa [Manifold.halfLineMk] using hδ)
    have e : (cylinder circle).inCollar (Manifold.halfLineMk 0, (1 : Circle)) =
        pt (projIcc 0 1 zero_le_one 0) 1 :=
      (isProduct_cylinder circle).2.1 _ _ _ (by simp [Manifold.halfLineMk, projIcc_left])
    rw [e] at h
    exact congrArg (fun z => (cylinderDiffeomorph circle z).2) h
  refine ⟨(1 : Circle), fun u => ?_⟩
  have key : w u = 1 := by
    have hpos : 0 < y u := by
      by_contra hneg
      have h00 : y 0 = 1 := by simp [y, h0]
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := (u : ℝ)) (b := 0) hy.continuousOn
        (show (0 : ℝ) ∈ uIcc (y u) (y 0) from
          mem_uIcc.2 (Or.inl ⟨not_lt.1 hneg, h00 ▸ zero_le_one⟩))
      have := (hsq t).2
      rw [ht] at this
      norm_num at this
    obtain ⟨him, hre⟩ := hsq u
    refine Circle.ext (Complex.ext ?_ (by simpa using him))
    have : y u = 1 := by nlinarith
    simpa using this
  simp only [w, projIcc_val] at key
  rw [← hΨ]
  exact key

section Glued

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The identity of a gluing is made of the identities of the two pieces. -/
theorem isPiecewiseMap_id : IsPiecewiseMap j₁ j₂ (· = id) (· = id) (id : X.carrier → X.carrier) :=
  ⟨id, id, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- A map of a gluing is determined by the two maps of which it is made. -/
theorem IsPiecewiseMap.eq_of_pieces (hX : IsGluing W₁ W₂ X j₁ j₂)
    {τ₁ : W₁.carrier → W₁.carrier} {τ₂ : W₂.carrier → W₂.carrier} {τ τ' : X.carrier → X.carrier}
    (h : IsPiecewiseMap j₁ j₂ (· = τ₁) (· = τ₂) τ)
    (h' : IsPiecewiseMap j₁ j₂ (· = τ₁) (· = τ₂) τ') : τ = τ' :=
  h.eq_of_isGluing hX h' (fun _ _ r r' _ => r.trans r'.symm) fun _ _ r r' => r.trans r'.symm

/-- A map of a gluing can only be made of two maps which agree on the seam: if the first carries
the outgoing boundary point over `y` to the one over `y'`, the second carries the incoming
boundary point over `y` to the one over `y'`. -/
theorem IsPiecewiseMap.seam (hX : IsGluing W₁ W₂ X j₁ j₂) {τ₁ : W₁.carrier → W₁.carrier}
    {τ₂ : W₂.carrier → W₂.carrier} {τ : X.carrier → X.carrier}
    (h : IsPiecewiseMap j₁ j₂ (· = τ₁) (· = τ₂) τ) {y y' : N.carrier}
    (hy : τ₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) =
      W₁.outCollar (Manifold.halfLineMk 0, y')) :
    τ₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) = W₂.inCollar (Manifold.halfLineMk 0, y') := by
  obtain ⟨_, _, rfl, rfl, h1, h2⟩ := h
  have hseam : ∀ z : N.carrier, j₁ (W₁.outCollar (Manifold.halfLineMk 0, z)) =
      j₂ (W₂.inCollar (Manifold.halfLineMk 0, z)) :=
    fun z => (hX.eq_iff _ _).2 ⟨z, rfl, rfl⟩
  have e1 := h1 (W₁.outCollar (Manifold.halfLineMk 0, y))
  rw [hy, hseam, hseam, h2] at e1
  exact hX.injective_right e1

end Glued

/-! ### The half twist of the plane -/

/-- For both senses, the two discs are exchanged at the end of the isotopy. -/
theorem exp_sense_pi {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Complex.exp (ε * Real.pi * (1 : ℝ) * Complex.I) = -1 := by
  rcases hε with rfl | rfl
  · simp [Complex.exp_pi_mul_I]
  · have : ((-1 : ℝ) : ℂ) * Real.pi * (1 : ℝ) * Complex.I = -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- A half twist moves the disc about `-1 / 4` onto the disc about `1 / 4` by a translation. -/
theorem halfTwist_apply_left {ε : ℝ} {b : ℂ → ℂ} (hε : ε = 1 ∨ ε = -1)
    (h : IsPlanarHalfTwist ε b) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : b (-1 / 4 + z) = 1 / 4 + z := by
  obtain ⟨Φ, Ψ, -, -, -, -, h1, -, hd⟩ := h
  rw [← h1, (hd 1 z hz).1, exp_sense_pi hε]
  norm_num

/-- A half twist moves the disc about `1 / 4` onto the disc about `-1 / 4` by a translation. -/
theorem halfTwist_apply_right {ε : ℝ} {b : ℂ → ℂ} (hε : ε = 1 ∨ ε = -1)
    (h : IsPlanarHalfTwist ε b) {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : b (1 / 4 + z) = -1 / 4 + z := by
  obtain ⟨Φ, Ψ, -, -, -, -, h1, -, hd⟩ := h
  rw [← h1, (hd 1 z hz).2, exp_sense_pi hε]

/-- A half twist exchanges the centres of the two discs. -/
theorem halfTwist_apply_centre {ε : ℝ} {b : ℂ → ℂ} (hε : ε = 1 ∨ ε = -1)
    (h : IsPlanarHalfTwist ε b) : b (-1 / 4) = 1 / 4 ∧ b (1 / 4) = -1 / 4 := by
  have h1 := halfTwist_apply_left hε h (z := 0) (by norm_num)
  have h2 := halfTwist_apply_right hε h (z := 0) (by norm_num)
  rw [add_zero, add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- Half way through a half twist of sense `1`, the disc which started about `-1 / 4` is below
the origin, about `-i / 4`: the discs turn counterclockwise. -/
theorem halfTwist_isotopy_half {Φ : ℝ × ℂ → ℂ}
    (hd : ∀ (s : ℝ) (z : ℂ), ‖z‖ ≤ 1 / 8 →
      Φ (s, -1 / 4 + z) = -(Complex.exp ((1 : ℝ) * Real.pi * s * Complex.I) / 4) + z ∧
      Φ (s, 1 / 4 + z) = Complex.exp ((1 : ℝ) * Real.pi * s * Complex.I) / 4 + z) :
    Φ ((1 / 2 : ℝ), -1 / 4) = -Complex.I / 4 := by
  have h := (hd (1 / 2) 0 (by norm_num)).1
  rw [add_zero, add_zero] at h
  rw [h]
  have : ((1 : ℝ) : ℂ) * Real.pi * ((1 / 2 : ℝ) : ℂ) * Complex.I =
      (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

/-- A half twist fixes the points of norm at least `1 / 2`. -/
theorem halfTwist_apply_of_le {ε : ℝ} {b : ℂ → ℂ} (h : IsPlanarHalfTwist ε b) {z : ℂ}
    (hz : 1 / 2 ≤ ‖z‖) : b z = z := by
  obtain ⟨Φ, Ψ, -, -, -, -, h1, hfix, -⟩ := h
  rw [← h1, hfix 1 z hz]

/-- A half twist is a bijection of the plane. -/
theorem halfTwist_bijective {ε : ℝ} {b : ℂ → ℂ} (h : IsPlanarHalfTwist ε b) :
    Function.Bijective b := by
  obtain ⟨Φ, Ψ, -, -, hinv, -, h1, -, -⟩ := h
  have hb : b = fun z => Φ (1, z) := funext fun z => (h1 z).symm
  rw [hb]
  exact Function.bijective_iff_has_inverse.2
    ⟨fun z => Ψ (1, z), fun z => (hinv 1 z).1, fun z => (hinv 1 z).2⟩

/-- A half twist is a smooth map of the plane. -/
theorem halfTwist_contDiff {ε : ℝ} {b : ℂ → ℂ} (h : IsPlanarHalfTwist ε b) :
    ContDiff ℝ ∞ b := by
  obtain ⟨Φ, Ψ, hΦ, -, -, -, h1, -, -⟩ := h
  have hb : b = fun z => Φ (1, z) := funext fun z => (h1 z).symm
  rw [hb]
  exact hΦ.comp (contDiff_const.prodMk contDiff_id)

/-- The identity of the plane is not a half twist. -/
theorem not_isPlanarHalfTwist_id {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : ¬ IsPlanarHalfTwist ε id := by
  intro h
  have := (halfTwist_apply_centre hε h).1
  norm_num at this

/-- The square of a half twist is not a half twist: it carries each of the two discs to
itself. -/
theorem not_isPlanarHalfTwist_comp {ε ε' ε'' : ℝ} {b b' : ℂ → ℂ} (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) (hε'' : ε'' = 1 ∨ ε'' = -1) (h : IsPlanarHalfTwist ε b)
    (h' : IsPlanarHalfTwist ε' b') : ¬ IsPlanarHalfTwist ε'' (b ∘ b') := by
  intro hc
  have h1 := (halfTwist_apply_centre hε'' hc).1
  rw [Function.comp_apply, (halfTwist_apply_centre hε' h').1,
    (halfTwist_apply_centre hε h).2] at h1
  norm_num at h1

/-- An isotopy of sense `0` does not move the discs: its end is not a half twist exchanging
them. -/
theorem halfTwist_sense_zero {b : ℂ → ℂ} (h : IsPlanarHalfTwist 0 b) : b (-1 / 4) = -1 / 4 := by
  obtain ⟨Φ, Ψ, -, -, -, -, h1, -, hd⟩ := h
  have h2 := (hd 1 0 (by norm_num)).1
  rw [add_zero, add_zero] at h2
  rw [← h1, h2]
  simp
  norm_num

/-- There is a half twist of each sense `ε`: the end of the isotopy which turns the disc of
radius `3 / 8` about the origin by the angle `πεs` at time `s`, after the two discs of radius
`1 / 8` about `-1 / 4` and `1 / 4` have been turned back by the same angle about their
centres. -/
theorem exists_isPlanarHalfTwist (ε : ℝ) : ∃ b, IsPlanarHalfTwist ε b :=
  ⟨fun z => Surface.PlanarHalfTwist.isotopy ε (1, z), Surface.PlanarHalfTwist.isotopy ε,
    Surface.PlanarHalfTwist.inverse ε, Surface.PlanarHalfTwist.contDiff_isotopy ε,
    Surface.PlanarHalfTwist.contDiff_inverse ε,
    fun s z => ⟨Surface.PlanarHalfTwist.inverse_isotopy ε s z,
      Surface.PlanarHalfTwist.isotopy_inverse ε s z⟩,
    Surface.PlanarHalfTwist.isotopy_zero ε, fun _ => rfl,
    fun s _ hz => Surface.PlanarHalfTwist.isotopy_of_le ε s hz,
    fun s _ hz => ⟨Surface.PlanarHalfTwist.isotopy_left ε s hz,
      Surface.PlanarHalfTwist.isotopy_right ε s hz⟩⟩

/-! ### Maps of the plane outside the two discs -/

/-- Read through the identity model of the plane, a map of the plane is itself outside the two
discs. -/
theorem isPlanarMapOffLegs_self (h : ℂ → ℂ) : IsPlanarMapOffLegs id h h id :=
  fun _ _ _ _ hq => hq.symm

/-- In the identity model the condition fixes the map at the origin, which lies outside the two
discs. -/
theorem IsPlanarMapOffLegs.apply_zero {h ψ : ℂ → ℂ} (H : IsPlanarMapOffLegs id h ψ id) :
    ψ 0 = h 0 :=
  H 0 (h 0) (by norm_num) (by norm_num) rfl

/-- In the identity model the condition fixes the map on the circles of radius `1 / 8` about
`-1 / 4` and `1 / 4`, the boundaries of the two discs. -/
theorem IsPlanarMapOffLegs.apply_boundary {h ψ : ℂ → ℂ} (H : IsPlanarMapOffLegs id h ψ id) :
    ψ (-1 / 8) = h (-1 / 8) ∧ ψ (1 / 8) = h (1 / 8) :=
  ⟨H (-1 / 8) (h (-1 / 8)) (by norm_num) (by norm_num) rfl,
    H (1 / 8) (h (1 / 8)) (by norm_num) (by norm_num) rfl⟩

/-- The condition says nothing inside the two discs: a map which agrees with the identity
outside them and moves the centre `-1 / 4` satisfies it for the identity. -/
theorem exists_isPlanarMapOffLegs_ne :
    ∃ ψ : ℂ → ℂ, IsPlanarMapOffLegs id id ψ id ∧ ψ (-1 / 4) ≠ -1 / 4 := by
  refine ⟨fun z => if z = -1 / 4 then 0 else z, fun p q hp _ hq => ?_, by norm_num⟩
  have hne : p ≠ -1 / 4 := by
    rintro rfl
    norm_num at hp
  simp only [id] at hq
  simp only [hne, if_false, id, hq]

/-! ### The sense of a half twist -/

/-- A continuous real function whose values at `0` and `1` have the same point `-1` of the circle
and whose cosine is negative in between takes equal values at `0` and `1`. -/
theorem eq_of_cos_neg {D : ℝ → ℝ} (hD : Continuous D) (h0 : Circle.exp (D 0) = Circle.exp Real.pi)
    (h1 : Circle.exp (D 1) = Circle.exp Real.pi)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, Real.cos (D s) < 0) : D 0 = D 1 := by
  obtain ⟨n₀, hn₀⟩ := Circle.exp_eq_exp.1 h0
  obtain ⟨n₁, hn₁⟩ := Circle.exp_eq_exp.1 h1
  by_contra hne
  have hπ := Real.pi_pos
  have hsub : uIcc (D 0) (D 1) ⊆ D '' Icc (0 : ℝ) 1 := by
    have h := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hD.continuousOn
    rwa [uIcc_of_le zero_le_one] at h
  have hnn : n₀ ≠ n₁ := fun h => hne (by rw [hn₀, hn₁, h])
  have key : ∀ a b : ℤ, a < b → ((a + 1 : ℤ) : ℝ) * (2 * Real.pi) ∈
      Icc (Real.pi + a * (2 * Real.pi)) (Real.pi + b * (2 * Real.pi)) := by
    intro a b hab
    have hb : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    push_cast
    constructor <;> nlinarith
  have hk : ∃ k : ℤ, (k : ℝ) * (2 * Real.pi) ∈ uIcc (D 0) (D 1) := by
    rcases lt_or_gt_of_ne hnn with hlt | hgt
    · exact ⟨n₀ + 1, Icc_subset_uIcc (hn₀ ▸ hn₁ ▸ key n₀ n₁ hlt)⟩
    · exact ⟨n₁ + 1, Icc_subset_uIcc' (hn₀ ▸ hn₁ ▸ key n₁ n₀ hgt)⟩
  obtain ⟨k, hk⟩ := hk
  obtain ⟨s, hs, hsD⟩ := hsub hk
  have := hc s hs
  rw [hsD, Real.cos_int_mul_two_pi] at this
  linarith

/-- The arc from the outgoing circle to the first leg along the real axis, read from the centre
of the second disc during a half twist: at the end its angle has grown by `επ`. -/
theorem halfTwist_winding {ε : ℝ} {h : ℂ → ℂ} (hε : ε = 1 ∨ ε = -1)
    (hh : IsPlanarHalfTwist ε h) :
    ∃ L : ℝ → ℝ, Continuous L ∧ L 1 = L 0 + ε * Real.pi ∧
      ∀ u : ℝ, Circle.exp (L u) =
        PlanarDomain.dir (h (-1 + 5 / 8 * (projIcc 0 1 zero_le_one u : ℝ)) + 1 / 4) := by
  obtain ⟨Φ, Ψ, hΦ, -, hinv, h0, h1, hfix, hd⟩ := hh
  let γ : ℝ → ℂ := fun u => -1 + 5 / 8 * ((projIcc (0 : ℝ) 1 zero_le_one u : ℝ) : ℂ)
  let G : ℝ × ℝ → ℂ := fun q => Φ (q.1, γ q.2) - Φ (q.1, 1 / 4)
  have hγ : Continuous γ := by
    have := continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one' ℝ))
    fun_prop
  have hne : ∀ q, G q ≠ 0 := by
    intro q hq
    have h2 : γ q.2 = 1 / 4 := by
      have e := sub_eq_zero.1 hq
      have := congrArg (fun z => Ψ (q.1, z)) e
      simpa [(hinv _ _).1] using this
    have h3 : (γ q.2).re = (1 / 4 : ℂ).re := congrArg Complex.re h2
    have h4 := (projIcc (0 : ℝ) 1 zero_le_one q.2).2.2
    simp [γ] at h3
    linarith
  have hG : Continuous G :=
    (hΦ.continuous.comp (continuous_fst.prodMk (hγ.comp continuous_snd))).sub
      (hΦ.continuous.comp (continuous_fst.prodMk continuous_const))
  let H : C(ℝ × ℝ, Circle) :=
    ⟨fun q => PlanarDomain.dir (G q),
      continuous_iff_continuousAt.2 fun q =>
        ((PlanarDomain.contMDiffAt_dir (hne q)).continuousAt).comp hG.continuousAt⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (H (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    H (0 : ℝ × ℝ) e₀ he₀
  have hL' : ∀ q, Circle.exp (L q) = PlanarDomain.dir (G q) := fun q => congrFun hL q
  have hLc : Continuous L := L.continuous
  have hdir : ∀ r : ℝ, r < 0 → PlanarDomain.dir (r : ℂ) = Circle.exp Real.pi := fun r hr => by
    have e : ((-r : ℝ) : ℂ) * (Circle.exp Real.pi : ℂ) = (r : ℂ) := by
      rw [Circle.coe_exp, Complex.exp_pi_mul_I]
      push_cast
      ring
    rw [← e, PlanarDomain.dir_mul_coe (by linarith)]
  have hcos : ∀ (z : ℂ) (a : ℝ), z ≠ 0 → Circle.exp a = PlanarDomain.dir z →
      Real.cos a = z.re / ‖z‖ := fun z a hz ha => by
    have e := congrArg (fun w : Circle => (w : ℂ).re) ha
    rw [PlanarDomain.coe_dir hz] at e
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.div_ofReal_re] using e
  have hγ0 : γ 0 = -1 := by simp [γ]
  have hγ1 : γ 1 = -1 / 4 + -1 / 8 := by simp [γ]; norm_num
  -- at time `0` the arc lies on the negative axis
  have hbot : (fun u : ℝ => L (0, u)) = fun _ => L (0, 0) := by
    refine Circle.eq_of_exp_eq (by fun_prop) continuous_const (fun u => ?_) 0 rfl
    have e : ∀ v : ℝ, G (0, v) = ((-(5 / 4) + 5 / 8 * (projIcc (0 : ℝ) 1 zero_le_one v : ℝ) : ℝ) :
        ℂ) := fun v => by
      simp only [G, h0, γ]
      push_cast
      ring
    have hneg : ∀ v : ℝ, -(5 / 4) + 5 / 8 * (projIcc (0 : ℝ) 1 zero_le_one v : ℝ) < 0 :=
      fun v => by
        have := (projIcc (0 : ℝ) 1 zero_le_one v).2.2
        linarith
    rw [hL', hL', e, e, hdir _ (hneg u), hdir _ (hneg 0)]
  -- the outer end stays in the left half-plane
  have hout : L (0, 0) = L (1, 0) := by
    have e : ∀ s, G (s, 0) = -1 - Complex.exp (ε * Real.pi * s * Complex.I) / 4 := fun s => by
      have h2 := (hd s 0 (by norm_num)).2
      rw [add_zero, add_zero] at h2
      simp only [G, hγ0, h2, hfix s (-1) (by norm_num)]
    refine eq_of_cos_neg (D := fun s => L (s, 0)) (by fun_prop) ?_ ?_ fun s _ => ?_
    · rw [hL', e, show (-1 : ℂ) - Complex.exp (ε * Real.pi * (0 : ℝ) * Complex.I) / 4 =
        ((-5 / 4 : ℝ) : ℂ) by simp; norm_num, hdir _ (by norm_num)]
    · rw [hL', e, exp_sense_pi hε, show (-1 : ℂ) - -1 / 4 = ((-3 / 4 : ℝ) : ℂ) by norm_num,
        hdir _ (by norm_num)]
    · rw [hcos _ _ (hne _) (hL' _)]
      refine div_neg_of_neg_of_pos ?_ (norm_pos_iff.2 (hne _))
      rw [e]
      have hb := (Complex.abs_re_le_norm (Complex.exp (ε * Real.pi * s * Complex.I)))
      rw [show (ε * Real.pi * s * Complex.I : ℂ) = ((ε * Real.pi * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I] at hb
      rw [show (ε * Real.pi * s * Complex.I : ℂ) = ((ε * Real.pi * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.div_ofNat_re]
      linarith [(abs_le.1 hb).1]
  -- the inner end turns by half a turn
  have hin : L (1, 1) = L (0, 1) + ε * Real.pi := by
    have e : ∀ s, G (s, 1) = -(Complex.exp (ε * Real.pi * s * Complex.I) / 2 + 1 / 8) := fun s => by
      have h2 := (hd s 0 (by norm_num)).2
      have h3 := (hd s (-1 / 8) (by norm_num)).1
      rw [add_zero, add_zero] at h2
      simp only [G, hγ1, h2, h3]
      ring
    have key : (fun s => L (s, 1) - ε * Real.pi * s) 0 =
        (fun s => L (s, 1) - ε * Real.pi * s) 1 := by
      refine eq_of_cos_neg (D := fun s => L (s, 1) - ε * Real.pi * s) (by fun_prop) ?_ ?_
        fun s _ => ?_
      · simp only [mul_zero, sub_zero]
        rw [hL', e, show -(Complex.exp (ε * Real.pi * (0 : ℝ) * Complex.I) / 2 + 1 / 8) =
          ((-5 / 8 : ℝ) : ℂ) by simp; norm_num, hdir _ (by norm_num)]
      · simp only [mul_one]
        have e2 : Circle.exp (ε * Real.pi) = Circle.exp Real.pi := by
          rcases hε with rfl | rfl
          · rw [one_mul]
          · refine Circle.exp_eq_exp.2 ⟨-1, ?_⟩
            push_cast
            ring
        rw [Circle.exp_sub, hL', e, exp_sense_pi hε, show -((-1 : ℂ) / 2 + 1 / 8) =
          (((3 / 8 : ℝ)) : ℂ) * ((1 : Circle) : ℂ) by norm_num,
          PlanarDomain.dir_mul_coe (by norm_num : (0 : ℝ) < 3 / 8), e2]
        rw [div_eq_iff_eq_mul, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      · set θ : ℝ := ε * Real.pi * s
        have hc := hcos _ _ (hne (s, 1)) (hL' (s, 1))
        have hsn : Real.sin (L (s, 1)) = (G (s, 1)).im / ‖G (s, 1)‖ := by
          have e' := congrArg (fun w : Circle => (w : ℂ).im) (hL' (s, 1))
          rw [PlanarDomain.coe_dir (hne _)] at e'
          simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.div_ofReal_im] using e'
        change Real.cos (L (s, 1) - θ) < 0
        rw [Real.cos_sub, hc, hsn, e,
          show (ε * Real.pi * s * Complex.I : ℂ) = (θ : ℂ) * Complex.I by
            simp [θ]]
        have hG : 0 < ‖-(Complex.exp ((θ : ℂ) * Complex.I) / 2 + 1 / 8)‖ := by
          have := norm_pos_iff.2 (hne (s, 1))
          rwa [e, show (ε * Real.pi * s * Complex.I : ℂ) = (θ : ℂ) * Complex.I by
            simp [θ]] at this
        simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        refine div_neg_of_neg_of_pos ?_ hG
        nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ, Real.neg_one_le_cos θ]
    simp only [mul_zero, sub_zero, mul_one] at key
    linarith
  refine ⟨fun u => L (1, u), by fun_prop, ?_, fun u => ?_⟩
  · have : L (0, 1) = L (0, 0) := congrFun hbot 1
    change L (1, 1) = L (1, 0) + ε * Real.pi
    linarith
  · have h2 := (hd 1 0 (by norm_num)).2
    rw [add_zero, add_zero, exp_sense_pi hε] at h2
    rw [hL']
    simp only [G, h2, ← h1, γ]
    congr 1
    ring

/-- The sense of a half twist is determined by what it does outside the collars of the two legs:
two half twists of senses `±1` which agree there have the same sense. -/
theorem halfTwist_sense_unique {ε ε' : ℝ} {h h' : ℂ → ℂ} (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) (hh : IsPlanarHalfTwist ε h) (hh' : IsPlanarHalfTwist ε' h')
    (heq : ∀ z, 1 / 8 ≤ ‖z + 1 / 4‖ → 1 / 8 ≤ ‖z - 1 / 4‖ → h z = h' z) : ε = ε' := by
  obtain ⟨L, hL, hL1, hLe⟩ := halfTwist_winding hε hh
  obtain ⟨L', hL', hL1', hLe'⟩ := halfTwist_winding hε' hh'
  have hsame : ∀ u, Circle.exp (L u) = Circle.exp (L' u) := fun u => by
    rw [hLe, hLe']
    have h0 := (projIcc (0 : ℝ) 1 zero_le_one u).2
    congr 2
    apply heq
    · rw [show (-1 : ℂ) + 5 / 8 * ((projIcc (0 : ℝ) 1 zero_le_one u : ℝ) : ℂ) + 1 / 4 =
        ((-3 / 4 + 5 / 8 * (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [h0.2])]
      linarith [h0.2]
    · rw [show (-1 : ℂ) + 5 / 8 * ((projIcc (0 : ℝ) 1 zero_le_one u : ℝ) : ℂ) - 1 / 4 =
        ((-5 / 4 + 5 / 8 * (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [h0.2])]
      linarith [h0.2]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hsame 0)
  have hfun : L = fun u => L' u + n * (2 * Real.pi) := by
    refine Circle.eq_of_exp_eq hL (by fun_prop) (fun u => ?_) 0 hn
    rw [hsame u, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have h2 : L 1 = L' 1 + n * (2 * Real.pi) := congrFun hfun 1
  have h3 : ε * Real.pi = ε' * Real.pi := by linarith
  exact mul_right_cancel₀ Real.pi_pos.ne' h3

/-! ### Exchanges of the legs -/

/-- The centres of the two legs, as collars of width zero. -/
def centres (p : EuclideanHalfSpace 1 × Bool) : ℂ := bif p.2 then 1 / 4 else -1 / 4

/-- In the identity model of the plane, with the centres for collars and the two legs exchanged,
the end of the standard isotopy of sense `-1` is a clockwise exchange of the legs. -/
theorem isLegExchange_clockwise :
    IsLegExchange id centres not (fun _ => (5 : ℂ)) id
      (fun z => Surface.PlanarHalfTwist.isotopy (-1) (1, z)) := by
  have hb : IsPlanarHalfTwist (-1) fun z => Surface.PlanarHalfTwist.isotopy (-1) (1, z) :=
    ⟨Surface.PlanarHalfTwist.isotopy (-1), Surface.PlanarHalfTwist.inverse (-1),
      Surface.PlanarHalfTwist.contDiff_isotopy _, Surface.PlanarHalfTwist.contDiff_inverse _,
      fun s z => ⟨Surface.PlanarHalfTwist.inverse_isotopy _ s z,
        Surface.PlanarHalfTwist.isotopy_inverse _ s z⟩,
      Surface.PlanarHalfTwist.isotopy_zero _, fun _ => rfl,
      fun s _ hz => Surface.PlanarHalfTwist.isotopy_of_le _ s hz,
      fun s _ hz => ⟨Surface.PlanarHalfTwist.isotopy_left _ s hz,
        Surface.PlanarHalfTwist.isotopy_right _ s hz⟩⟩
  refine ⟨_, hb, fun _ _ _ _ hq => hq.symm, fun t x => Or.inr ⟨t, ?_⟩⟩
  have h := halfTwist_apply_centre (Or.inr rfl) hb
  cases x
  · exact h.1
  · exact h.2

/-- The end of the standard isotopy of sense `1` is not a clockwise exchange of the legs, in any
system of collars and lines: it turns the discs counterclockwise. -/
theorem not_isLegExchange_counterclockwise {L : Type*}
    (collar : EuclideanHalfSpace 1 × L → ℂ) (f : L → L) (c : Icc (0 : ℝ) 1 × L → ℂ) :
    ¬ IsLegExchange id collar f c id
      (fun z => Surface.PlanarHalfTwist.isotopy 1 (1, z)) := by
  rintro ⟨h, hh, hoff, -⟩
  obtain ⟨Φ, hΦ⟩ : IsPlanarHalfTwist 1 fun z => Surface.PlanarHalfTwist.isotopy 1 (1, z) :=
    ⟨Surface.PlanarHalfTwist.isotopy 1, Surface.PlanarHalfTwist.inverse 1,
      Surface.PlanarHalfTwist.contDiff_isotopy _, Surface.PlanarHalfTwist.contDiff_inverse _,
      fun s z => ⟨Surface.PlanarHalfTwist.inverse_isotopy _ s z,
        Surface.PlanarHalfTwist.isotopy_inverse _ s z⟩,
      Surface.PlanarHalfTwist.isotopy_zero _, fun _ => rfl,
      fun s _ hz => Surface.PlanarHalfTwist.isotopy_of_le _ s hz,
      fun s _ hz => ⟨Surface.PlanarHalfTwist.isotopy_left _ s hz,
        Surface.PlanarHalfTwist.isotopy_right _ s hz⟩⟩
  have := halfTwist_sense_unique (Or.inl rfl) (Or.inr rfl) ⟨Φ, hΦ⟩ hh
    fun z h1 h2 => hoff z (h z) h1 h2 rfl
  norm_num at this

/-- The exchange of the legs is an exchange: with the legs left in place the end of the standard
isotopy of sense `-1` is not one. -/
theorem not_isLegExchange_fixed :
    ¬ IsLegExchange id centres id (fun _ => (5 : ℂ)) id
      (fun z => Surface.PlanarHalfTwist.isotopy (-1) (1, z)) := by
  rintro ⟨h, -, -, hl⟩
  have e : Surface.PlanarHalfTwist.isotopy (-1) (1, centres (Manifold.halfLineMk 0, false)) =
      1 / 4 := by
    have := Surface.PlanarHalfTwist.isotopy_left (-1) 1 (z := 0) (by norm_num)
    rw [add_zero, add_zero, exp_sense_pi (Or.inr rfl)] at this
    exact this.trans (by norm_num)
  rcases hl (Manifold.halfLineMk 0) false with ⟨v, hv⟩ | ⟨t', ht'⟩
  · have hv' : (1 / 4 : ℂ) = 5 := e.symm.trans hv
    norm_num at hv'
  · have ht : (1 / 4 : ℂ) = centres (t', false) := e.symm.trans ht'
    norm_num [centres] at ht

/-! ### Maps made of two pieces -/

/-- On a disjoint union of two pieces, a map is made of the two maps which it restricts to, in
their order. -/
theorem isPiecewiseMap_sumMap :
    IsPiecewiseMap Sum.inl Sum.inr (· = not) (· = id) (Sum.map not id : Bool ⊕ Bool → Bool ⊕ Bool) ∧
      ¬ IsPiecewiseMap Sum.inl Sum.inr (· = not) (· = id)
        (Sum.map id id : Bool ⊕ Bool → Bool ⊕ Bool) ∧
      ¬ IsPiecewiseMap Sum.inl Sum.inr (· = not) (· = id)
        (Sum.map not not : Bool ⊕ Bool → Bool ⊕ Bool) := by
  refine ⟨⟨not, id, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · rintro ⟨_, _, rfl, rfl, h, -⟩
    simpa using h true
  · rintro ⟨_, _, rfl, rfl, -, h⟩
    simpa using h true

/-! ### Mapping cylinders -/

/-- The class of the cylinder over a bordism is the class of the mapping cylinder of a
diffeomorphism which commutes with any map: the identity. -/
theorem isEquivariant_id {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)
    (τ : S.carrier → S.carrier) : (TwoBordism.Class.id S).IsEquivariant τ τ :=
  ⟨id, isMappingCylinder_id S, fun _ => rfl⟩

/-! ### Planar models -/

/-- The empty manifold is not the disjoint union of two circles. -/
theorem empty_ne_sum : ClosedOrientedManifold.empty 1 ≠ circle.sum circle := by
  intro h
  have he : IsEmpty (ClosedOrientedManifold.empty 1).carrier := inferInstance
  have he' : IsEmpty (circle.sum circle).carrier := h ▸ he
  exact he'.false (Sum.inl (1 : Circle))

/-- For a bordism from two circles to one, the planar models of a pair of pants are the models
of `BordismB.IsStandardPants`: no particular bordism is singled out. -/
theorem isPantsModel_iff (W : BordismB (circle.sum circle) circle) (ι : W.carrier → ℂ) :
    IsPantsModel W ι ↔ IsStandardPants W ι := by
  constructor
  · rintro ⟨-, -, W₀, ι₀, h, hW, hι⟩
    obtain rfl := eq_of_heq hW
    obtain rfl := eq_of_heq hι
    exact h
  · exact fun h => ⟨rfl, rfl, W, ι, h, HEq.rfl, HEq.rfl⟩

/-- The pair of pants has a standard planar model. -/
theorem exists_isPantsModel : ∃ ι, IsPantsModel pants ι :=
  ⟨_, (isPantsModel_iff _ _).2 (Classical.choose_spec exists_isStandardPants).choose_spec⟩

/-- The closed unit disc with two holes is a pair of pants, whether or not it is
the bordism that `BordismB.pants` picks. -/
theorem isPantsModel_planarPants : IsPantsModel planarPants planarPantsVal :=
  (isPantsModel_iff _ _).2 ⟨⟨injective_planarPantsVal, contMDiff_planarPantsVal,
    contMDiffAt_of_planarPantsVal_comp, preserves_planarPantsVal⟩, range_planarPantsVal,
    planarPantsVal_inCollar_inl, planarPantsVal_inCollar_inr, planarPantsVal_outCollar⟩

/-- The cylinder over the circle is not the pair of pants. -/
theorem not_isPantsModel_cylinder (ι : (cylinder circle).carrier → ℂ) :
    ¬ IsPantsModel (cylinder circle) ι :=
  fun h => circle_ne_sum h.1

/-- The disc is not the pair of pants. -/
theorem not_isPantsModel_disc (κ : disc.carrier → ℂ) : ¬ IsPantsModel disc κ :=
  fun h => empty_ne_sum h.1

/-- For a bordism from nothing to the circle, the planar models of a disc are the models of
`BordismB.IsStandardDisc`: no particular bordism is singled out. -/
theorem isDiscModel_iff (W : BordismB (ClosedOrientedManifold.empty 1) circle)
    (κ : W.carrier → ℂ) : IsDiscModel W κ ↔ IsStandardDisc W κ := by
  constructor
  · rintro ⟨-, -, W₀, κ₀, h, hW, hκ⟩
    obtain rfl := eq_of_heq hW
    obtain rfl := eq_of_heq hκ
    exact h
  · exact fun h => ⟨rfl, rfl, W, κ, h, HEq.rfl, HEq.rfl⟩

/-- The disc has a standard planar model. -/
theorem exists_isDiscModel : ∃ κ, IsDiscModel disc κ :=
  ⟨_, (isDiscModel_iff _ _).2 (Classical.choose_spec exists_isStandardDisc).choose_spec⟩

/-- The closed unit disc, built by hand, is a disc, whether or not it is the bordism that
`BordismB.disc` picks. -/
theorem isDiscModel_planarDisc : IsDiscModel planarDisc planarDiscVal :=
  (isDiscModel_iff _ _).2 ⟨⟨injective_planarDiscVal, contMDiff_planarDiscVal,
    contMDiffAt_of_planarDiscVal_comp, preserves_planarDiscVal⟩, range_planarDiscVal,
    planarDiscVal_outCollar⟩

/-- The pair of pants is not the disc. -/
theorem not_isDiscModel_pants (ι : pants.carrier → ℂ) : ¬ IsDiscModel pants ι :=
  fun h => empty_ne_sum h.1.symm

/-- A standard planar model of the pair of pants has exactly one reflection: a map `σ` of the
surface which is complex conjugation in the model. -/
theorem IsStandardPants.existsUnique_reflection {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) :
    ∃! σ : W.carrier → W.carrier, ∀ p, ι (σ p) = conj (ι p) := by
  have hmem : ∀ p, conj (ι p) ∈ range ι := by
    intro p
    have hp : ι p ∈ range ι := mem_range_self p
    rw [h.2.1] at hp ⊢
    obtain ⟨h1, h2, h3⟩ := hp
    have e1 : conj (ι p) + 1 / 4 = conj (ι p + 1 / 4) := by
      rw [map_add, map_div₀, map_one, Complex.conj_ofNat]
    have e2 : conj (ι p) - 1 / 4 = conj (ι p - 1 / 4) := by
      rw [map_sub, map_div₀, map_one, Complex.conj_ofNat]
    refine ⟨?_, ?_, ?_⟩
    · rwa [Complex.norm_conj]
    · rwa [e1, Complex.norm_conj]
    · rwa [e2, Complex.norm_conj]
  refine ⟨fun p => Classical.choose (hmem p), fun p => Classical.choose_spec (hmem p), ?_⟩
  intro σ hσ
  funext p
  exact h.1.1 ((hσ p).trans (Classical.choose_spec (hmem p)).symm)

/-- The reflection of a standard planar model of the pair of pants is an involution. -/
theorem IsStandardPants.reflection_involutive {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) {σ : W.carrier → W.carrier}
    (hσ : ∀ p, ι (σ p) = conj (ι p)) (p : W.carrier) : σ (σ p) = p :=
  h.1.1 (by rw [hσ, hσ, Complex.conj_conj])

/-- The reflection of a standard planar model of the pair of pants carries the collar line of
the first leg over `w` to the line over the conjugate of `w`. -/
theorem IsStandardPants.reflection_inCollar_inl {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) {σ : W.carrier → W.carrier}
    (hσ : ∀ p, ι (σ p) = conj (ι p)) (t : EuclideanHalfSpace 1) (w : Circle) :
    σ (W.inCollar (t, Sum.inl w)) = W.inCollar (t, Sum.inl (w⁻¹ : Circle)) := by
  refine h.1.1 ?_
  rw [hσ, h.2.2.1 (t, w), h.2.2.1 (t, w⁻¹), map_add, map_mul, Complex.conj_ofReal,
    Circle.coe_inv_eq_conj, map_div₀, map_neg, map_one, Complex.conj_ofNat]

/-- The reflection of a standard planar model of the pair of pants carries the collar line of
the second leg over `w` to the line over the conjugate of `w`. -/
theorem IsStandardPants.reflection_inCollar_inr {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) {σ : W.carrier → W.carrier}
    (hσ : ∀ p, ι (σ p) = conj (ι p)) (t : EuclideanHalfSpace 1) (w : Circle) :
    σ (W.inCollar (t, Sum.inr w)) = W.inCollar (t, Sum.inr (w⁻¹ : Circle)) := by
  refine h.1.1 ?_
  rw [hσ, h.2.2.2.1 (t, w), h.2.2.2.1 (t, w⁻¹), map_add, map_mul, Complex.conj_ofReal,
    Circle.coe_inv_eq_conj, map_div₀, map_one, Complex.conj_ofNat]

/-- The reflection of a standard planar model of the pair of pants carries the collar line of
the waist over `w` to the line over the conjugate of `w`. -/
theorem IsStandardPants.reflection_outCollar {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) {σ : W.carrier → W.carrier}
    (hσ : ∀ p, ι (σ p) = conj (ι p)) (t : EuclideanHalfSpace 1) (w : Circle) :
    σ (W.outCollar (t, w)) = W.outCollar (t, (w⁻¹ : Circle)) := by
  refine h.1.1 ?_
  have e1 := h.2.2.2.2 (t, w)
  have e2 := h.2.2.2.2 (t, w⁻¹)
  rw [hσ]
  refine (congrArg conj e1).trans (Eq.trans ?_ e2.symm)
  rw [map_mul, Complex.conj_ofReal, Circle.coe_inv_eq_conj]

/-! ### The sense of the half twist and the balance -/

/-- The point `c + v` turned about `c` is at distance `‖v‖` from `c`. -/
theorem norm_exp_mul (a : ℝ) (v : ℂ) : ‖Complex.exp ((a : ℂ) * Complex.I) * v‖ = ‖v‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

open Surface.PlanarHalfTwist in
/-- **The square of the clockwise half twist.**  There is a half twist of sense `-1` whose square
is the identity outside three annuli, turns the annulus `15 / 32 ≤ ‖z‖ ≤ 1 / 2` about the waist
by an angle which grows from `0` to `2π` with the radius, a positive Dehn twist, and turns the
annuli `1 / 8 ≤ ‖z ± 1 / 4‖ ≤ 3 / 16` about the legs by an angle which falls from `0` to `-2π`
with the radius, two negative Dehn twists.  So the positive Dehn twist of the waist is this
square after positive Dehn twists of the two legs, the balance with the sense that is asked. -/
theorem exists_halfTwist_square :
    ∃ (h : ℂ → ℂ) (g k : ℝ → ℝ), IsPlanarHalfTwist (-1) h ∧ Continuous g ∧ Continuous k ∧
      (∀ r, 0 ≤ r → r ≤ 15 / 32 → g r = 0) ∧ (∀ r, 1 / 2 ≤ r → g r = 1) ∧
      (∀ r, 0 ≤ r → r ≤ 1 / 8 → k r = 0) ∧ (∀ r, 3 / 16 ≤ r → k r = 1) ∧
      (∀ z, 15 / 32 ≤ ‖z‖ →
        h (h z) = Complex.exp ((2 * Real.pi * g ‖z‖ : ℝ) * Complex.I) * z) ∧
      (∀ v : ℂ, ‖v‖ ≤ 3 / 16 → h (h (-1 / 4 + v)) =
        -1 / 4 + Complex.exp ((-(2 * Real.pi * k ‖v‖) : ℝ) * Complex.I) * v) ∧
      (∀ v : ℂ, ‖v‖ ≤ 3 / 16 → h (h (1 / 4 + v)) =
        1 / 4 + Complex.exp ((-(2 * Real.pi * k ‖v‖) : ℝ) * Complex.I) * v) ∧
      ∀ z, ‖z‖ ≤ 15 / 32 → 3 / 16 ≤ ‖z - -1 / 4‖ → 3 / 16 ≤ ‖z - 1 / 4‖ → h (h z) = z := by
  -- the turn of the whole disc, and the turns about the two centres
  let R0 : ℝ × ℂ → ℂ := Surface.PlanarHalfTwist.rotation 0 (225 / 1024) (1 / 4)
  let Rl : ℝ × ℂ → ℂ := Surface.PlanarHalfTwist.rotation (-1 / 4) (1 / 64) (9 / 256)
  let Rr : ℝ × ℂ → ℂ := Surface.PlanarHalfTwist.rotation (1 / 4) (1 / 64) (9 / 256)
  let Φ : ℝ × ℂ → ℂ := fun p => R0 (-p.1, Rr (p.1, Rl (p.1, p.2)))
  let Ψ : ℝ × ℂ → ℂ := fun p => Rl (-p.1, Rr (-p.1, R0 (p.1, p.2)))
  have hfar : ∀ (s : ℝ) (z c : ℂ), 3 / 16 ≤ ‖z - c‖ →
      Surface.PlanarHalfTwist.rotation c (1 / 64) (9 / 256) (s, z) = z := fun s z c hz =>
    rotation_of_ge (by norm_num) s (by nlinarith)
  have hrigid : ∀ (s : ℝ) (z : ℂ), ‖z‖ ≤ 15 / 32 →
      R0 (s, z) = Complex.exp ((Real.pi * s : ℝ) * Complex.I) * z := fun s z hz => by
    change Surface.PlanarHalfTwist.rotation 0 (225 / 1024) (1 / 4) (s, z) = _
    rw [rotation_of_le (by norm_num) s (by rw [sub_zero]; nlinarith [norm_nonneg z]), zero_add,
      sub_zero]
  have hl : ∀ (s : ℝ) (v : ℂ), Rl (s, -1 / 4 + v) = -1 / 4 +
      Complex.exp ((Real.pi * s * cutoff (1 / 64) (9 / 256) (‖v‖ ^ 2) : ℝ) * Complex.I) * v :=
    fun s v => by
      change Surface.PlanarHalfTwist.rotation (-1 / 4) (1 / 64) (9 / 256) (s, -1 / 4 + v) = _
      simp only [Surface.PlanarHalfTwist.rotation, add_sub_cancel_left]
  have hr : ∀ (s : ℝ) (v : ℂ), Rr (s, 1 / 4 + v) = 1 / 4 +
      Complex.exp ((Real.pi * s * cutoff (1 / 64) (9 / 256) (‖v‖ ^ 2) : ℝ) * Complex.I) * v :=
    fun s v => by
      change Surface.PlanarHalfTwist.rotation (1 / 4) (1 / 64) (9 / 256) (s, 1 / 4 + v) = _
      simp only [Surface.PlanarHalfTwist.rotation, add_sub_cancel_left]
  have hapartr : ∀ v : ℂ, ‖v‖ ≤ 3 / 16 → 3 / 16 ≤ ‖-1 / 4 + v - 1 / 4‖ := fun v hv => by
    have := norm_sub_norm_le (-(1 / 2) : ℂ) (-v)
    rw [show -(1 / 2) - -v = -1 / 4 + v - 1 / 4 by ring, norm_neg, norm_neg,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at this
    linarith
  have hapartl : ∀ v : ℂ, ‖v‖ ≤ 3 / 16 → 3 / 16 ≤ ‖1 / 4 + v - -1 / 4‖ := fun v hv => by
    have := norm_sub_norm_le (1 / 2 : ℂ) (-v)
    rw [show 1 / 2 - -v = 1 / 4 + v - -1 / 4 by ring, norm_neg,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at this
    linarith
  have hin : ∀ (c v : ℂ), ‖c‖ = 1 / 4 → ‖v‖ ≤ 3 / 16 → ‖c + v‖ ≤ 15 / 32 := fun c v hc hv => by
    linarith [norm_add_le c v]
  have hq : ‖(-1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have hq' : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  -- the half twist on the two discs and off them
  have hleft : ∀ (s : ℝ) (v : ℂ), ‖v‖ ≤ 3 / 16 → Φ (s, -1 / 4 + v) =
      Complex.exp ((Real.pi * -s : ℝ) * Complex.I) * (-1 / 4 + Complex.exp
        ((Real.pi * s * cutoff (1 / 64) (9 / 256) (‖v‖ ^ 2) : ℝ) * Complex.I) * v) := by
    intro s v hv
    change R0 (-s, Rr (s, Rl (s, -1 / 4 + v))) = _
    rw [hl, show ∀ w, Rr (s, w) =
        Surface.PlanarHalfTwist.rotation (1 / 4) (1 / 64) (9 / 256) (s, w) from fun _ => rfl,
      hfar s _ _ (hapartr _ (by rwa [norm_exp_mul])),
      hrigid _ _ (hin _ _ hq (by rwa [norm_exp_mul]))]
  have hright : ∀ (s : ℝ) (v : ℂ), ‖v‖ ≤ 3 / 16 → Φ (s, 1 / 4 + v) =
      Complex.exp ((Real.pi * -s : ℝ) * Complex.I) * (1 / 4 + Complex.exp
        ((Real.pi * s * cutoff (1 / 64) (9 / 256) (‖v‖ ^ 2) : ℝ) * Complex.I) * v) := by
    intro s v hv
    change R0 (-s, Rr (s,
      Surface.PlanarHalfTwist.rotation (-1 / 4) (1 / 64) (9 / 256) (s, 1 / 4 + v))) = _
    rw [hfar s _ _ (hapartl _ hv), hr, hrigid _ _ (hin _ _ hq' (by rwa [norm_exp_mul]))]
  have hturn : Complex.exp ((Real.pi * -(1 : ℝ) : ℝ) * Complex.I) = -1 := by
    simp [Complex.exp_neg]
  have hfix : ∀ (s : ℝ) (z : ℂ), 3 / 16 ≤ ‖z - -1 / 4‖ → 3 / 16 ≤ ‖z - 1 / 4‖ →
      Φ (s, z) = R0 (-s, z) := fun s z h1 h2 => by
    change R0 (-s, Surface.PlanarHalfTwist.rotation (1 / 4) (1 / 64) (9 / 256)
      (s, Surface.PlanarHalfTwist.rotation (-1 / 4) (1 / 64) (9 / 256) (s, z))) = _
    rw [hfar s z _ h1, hfar s z _ h2]
  have houter : ∀ z : ℂ, 15 / 32 ≤ ‖z‖ → 3 / 16 ≤ ‖z - -1 / 4‖ ∧ 3 / 16 ≤ ‖z - 1 / 4‖ :=
    fun z hz => by
      have h1 := norm_sub_norm_le z (-1 / 4 : ℂ)
      have h2 := norm_sub_norm_le z (1 / 4 : ℂ)
      rw [hq] at h1
      rw [hq'] at h2
      constructor <;> linarith
  have hhalf : IsPlanarHalfTwist (-1) fun z => Φ (1, z) := by
    refine ⟨Φ, Ψ, ?_, ?_, fun s z => ⟨?_, ?_⟩, fun z => ?_, fun _ => rfl, fun s z hz => ?_,
      fun s v hv => ⟨?_, ?_⟩⟩
    · exact (contDiff_rotation _ _ _).comp (contDiff_fst.neg.prodMk
        ((contDiff_rotation _ _ _).comp (contDiff_fst.prodMk
          ((contDiff_rotation _ _ _).comp (contDiff_fst.prodMk contDiff_snd)))))
    · exact (contDiff_rotation _ _ _).comp (contDiff_fst.neg.prodMk
        ((contDiff_rotation _ _ _).comp (contDiff_fst.neg.prodMk
          ((contDiff_rotation _ _ _).comp (contDiff_fst.prodMk contDiff_snd)))))
    · simp only [Φ, Ψ, R0, Rl, Rr]
      rw [rotation_rotation_neg, rotation_neg_rotation, rotation_neg_rotation]
    · simp only [Φ, Ψ, R0, Rl, Rr]
      rw [rotation_rotation_neg, rotation_rotation_neg, rotation_neg_rotation]
    · simp only [Φ, R0, Rl, Rr, neg_zero, rotation_zero]
    · obtain ⟨h1, h2⟩ := houter z (by linarith)
      rw [hfix s z h1 h2]
      exact rotation_of_ge (by norm_num) _ (by rw [sub_zero]; nlinarith)
    all_goals
      have hc : cutoff (1 / 64) (9 / 256) (‖v‖ ^ 2) = 1 :=
        cutoff_of_le (by norm_num) (by nlinarith [norm_nonneg v])
      have e : Complex.exp ((Real.pi * -s : ℝ) * Complex.I) *
          Complex.exp ((Real.pi * s : ℝ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
        exact Complex.exp_zero
      have e' : Complex.exp ((Real.pi * -s : ℝ) * Complex.I) =
          Complex.exp (((-1 : ℝ) : ℂ) * Real.pi * s * Complex.I) := by
        push_cast
        ring_nf
    · rw [hleft s v (by linarith), hc, mul_one, mul_add, ← mul_assoc, e, one_mul, e']
      ring
    · rw [hright s v (by linarith), hc, mul_one, mul_add, ← mul_assoc, e, one_mul, e']
      ring
  let k : ℝ → ℝ := fun r => 1 - cutoff (1 / 64) (9 / 256) (r ^ 2)
  let g : ℝ → ℝ := fun r => 1 - cutoff (225 / 1024) (1 / 4) (r ^ 2)
  have hcont : ∀ a b : ℝ, Continuous fun r : ℝ => 1 - cutoff a b (r ^ 2) := fun a b =>
    continuous_const.sub ((contDiff_cutoff a b).continuous.comp (continuous_pow 2))
  have hfull : ∀ c : ℝ, Complex.exp ((-(2 * Real.pi * (1 - c)) : ℝ) * Complex.I) =
      Complex.exp ((Real.pi * c : ℝ) * Complex.I) * Complex.exp ((Real.pi * c : ℝ) * Complex.I) :=
    fun c => by
      rw [← Complex.exp_add, show ((-(2 * Real.pi * (1 - c)) : ℝ) : ℂ) * Complex.I =
        ((Real.pi * c : ℝ) : ℂ) * Complex.I + ((Real.pi * c : ℝ) : ℂ) * Complex.I -
          2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I,
        div_one]
  refine ⟨fun z => Φ (1, z), g, k, hhalf, hcont _ _, hcont _ _, fun r h0 h1 => ?_,
    fun r h1 => ?_, fun r h0 h1 => ?_, fun r h1 => ?_, fun z hz => ?_, fun v hv => ?_,
    fun v hv => ?_, fun z hz h1 h2 => ?_⟩
  · simp only [g, cutoff_of_le (show (225 / 1024 : ℝ) < 1 / 4 by norm_num)
      (show r ^ 2 ≤ 225 / 1024 by nlinarith), sub_self]
  · simp only [g, cutoff_of_ge (show (225 / 1024 : ℝ) < 1 / 4 by norm_num)
      (show 1 / 4 ≤ r ^ 2 by nlinarith), sub_zero]
  · simp only [k, cutoff_of_le (show (1 / 64 : ℝ) < 9 / 256 by norm_num)
      (show r ^ 2 ≤ 1 / 64 by nlinarith), sub_self]
  · simp only [k, cutoff_of_ge (show (1 / 64 : ℝ) < 9 / 256 by norm_num)
      (show 9 / 256 ≤ r ^ 2 by nlinarith), sub_zero]
  · obtain ⟨h1, h2⟩ := houter z hz
    have hn : ∀ w : ℂ, ‖R0 (-1, w)‖ = ‖w‖ := fun w => by
      have h := norm_rotation_sub 0 (225 / 1024) (1 / 4) (-1) w
      rwa [sub_zero, sub_zero] at h
    obtain ⟨h3, h4⟩ := houter (R0 (-1, z)) (by rwa [hn])
    change Φ (1, Φ (1, z)) = _
    rw [hfix 1 z h1 h2, hfix 1 _ h3 h4]
    simp only [R0, Surface.PlanarHalfTwist.rotation, sub_zero, zero_add, norm_exp_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 1
    rw [show ((2 * Real.pi * g ‖z‖ : ℝ) : ℂ) * Complex.I =
      ((Real.pi * -(1 : ℝ) * cutoff (225 / 1024) (1 / 4) (‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I +
        ((Real.pi * -(1 : ℝ) * cutoff (225 / 1024) (1 / 4) (‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I +
          2 * Real.pi * Complex.I by simp only [g]; push_cast; ring, Complex.exp_add _ (2 * _ * _),
      Complex.exp_two_pi_mul_I, mul_one]
  · change Φ (1, Φ (1, -1 / 4 + v)) = _
    rw [hleft 1 v hv, hturn, mul_one, show ∀ w : ℂ, -1 * (-1 / 4 + w) = 1 / 4 + -w from
      fun w => by ring, hright 1 _ (by rwa [norm_neg, norm_exp_mul]), hturn, norm_neg,
      norm_exp_mul, mul_one, hfull]
    ring
  · change Φ (1, Φ (1, 1 / 4 + v)) = _
    rw [hright 1 v hv, hturn, mul_one, show ∀ w : ℂ, -1 * (1 / 4 + w) = -1 / 4 + -w from
      fun w => by ring, hleft 1 _ (by rwa [norm_neg, norm_exp_mul]), hturn, norm_neg,
      norm_exp_mul, mul_one, hfull]
    ring
  · change Φ (1, Φ (1, z)) = z
    rw [hfix 1 z h1 h2, hrigid _ z hz, hturn, neg_one_mul, hfix 1 (-z)
      (by rw [← norm_neg]; rwa [show -(-z - -1 / 4) = z - 1 / 4 by ring])
      (by rw [← norm_neg]; rwa [show -(-z - 1 / 4) = z - -1 / 4 by ring]),
      hrigid _ (-z) (by rwa [norm_neg]), hturn, neg_one_mul, neg_neg]

/-! ### The associator and the unitor classes -/

section Classes

open TwoBordism (Class)

/-- The diffeomorphisms from the product `[0, 1] × M` to the surface `S`. -/
abbrev ProductChart {M N : ClosedOrientedManifold 1} (S : BordismB M N) : Type :=
  (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ S.carrier

/-- Three circles, the first two taken together. -/
abbrev threeCirclesLeft : ClosedOrientedManifold 1 := (circle.sum circle).sum circle

/-- Three circles, the last two taken together. -/
abbrev threeCirclesRight : ClosedOrientedManifold 1 := circle.sum (circle.sum circle)

variable {V : BordismB (circle.sum circle) circle} {ιV : V.carrier → ℂ}
  {D : BordismB (ClosedOrientedManifold.empty 1) circle} {ιD : D.carrier → ℂ}
  {σ : V.carrier → V.carrier} {δ : D.carrier → D.carrier} {C : BordismB circle circle}
  {c : ProductChart C}

/-- **The associator clause tells classes apart**: for every standard model of a pair of pants
and every choice of products and gluings there are an associator class and a class of a mapping
cylinder which is not one.  Having a mapping cylinder alone is not enough. -/
theorem exists_isAssociatorClass_and_not (hV : IsStandardPants V ιV)
    (hσ : ∀ p, ιV (σ p) = conj (ιV p)) (hC : IsProduct C id c)
    {A : BordismB threeCirclesLeft threeCirclesRight} {ca : ProductChart A}
    (hA : IsProduct A (Equiv.sumAssoc circle.carrier circle.carrier circle.carrier) ca)
    {X : BordismB threeCirclesLeft circle} {i₁ : (V.sum C).carrier → X.carrier}
    {i₂ : V.carrier → X.carrier} (hX : IsGluing (V.sum C) V X i₁ i₂)
    {Y : BordismB threeCirclesRight circle} {k₁ : (C.sum V).carrier → Y.carrier}
    {k₂ : V.carrier → Y.carrier} (hY : IsGluing (C.sum V) V Y k₁ k₂)
    {Z : BordismB threeCirclesLeft circle} {l₁ : A.carrier → Z.carrier}
    {l₂ : Y.carrier → Z.carrier} (hZ : IsGluing A Y Z l₁ l₂) :
    ∃ a b : Class X Z,
      a.IsAssociatorClass σ i₁ i₂ Sum.inl Sum.inr l₁ l₂ k₁ k₂ Sum.inl Sum.inr ∧
      (∃ ψ, b.IsMappingCylinder ψ) ∧
      ¬ b.IsAssociatorClass σ i₁ i₂ Sum.inl Sum.inr l₁ l₂ k₁ k₂ Sum.inl Sum.inr := by
  obtain ⟨a, τ, τ', ha, hτ, hτ', -⟩ := exists_isEquivariant_associator hV hσ hC hA hX hY hZ
  obtain ⟨T, hT⟩ := exists_twist_associator_aux hV hσ hC hA hX hY hZ
  refine ⟨a, _, ⟨τ, τ', ha, hτ, hτ'⟩, ?_, hT a ⟨τ, τ', ha, hτ, hτ'⟩⟩
  obtain ⟨ψ, hψ, -⟩ := ha
  obtain ⟨P, -, rfl⟩ := hψ.exists_eq_ofDiffeo
  exact ⟨_, Class.vcomp_ofDiffeo P T ▸ Class.isMappingCylinder_ofDiffeo _⟩

/-- **The left unitor clause tells classes apart**: there are a left unitor class and a class of
a mapping cylinder which is not one. -/
theorem exists_isUnitorClass_left_and_not (hV : IsStandardPants V ιV)
    (hσ : ∀ p, ιV (σ p) = conj (ιV p)) (hD : IsStandardDisc D ιD)
    (hδ : ∀ p, ιD (δ p) = conj (ιD p)) (hC : IsProduct C id c)
    {L : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle} {cl : ProductChart L}
    (hL : IsProduct L (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier circle.carrier) cl)
    {X : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle}
    {i₁ : (D.sum C).carrier → X.carrier} {i₂ : V.carrier → X.carrier}
    (hX : IsGluing (D.sum C) V X i₁ i₂) :
    ∃ a b : Class X L, a.IsUnitorClass σ δ i₁ i₂ Sum.inl Sum.inr ∧
      (∃ ψ, b.IsMappingCylinder ψ) ∧ ¬ b.IsUnitorClass σ δ i₁ i₂ Sum.inl Sum.inr := by
  obtain ⟨a, τ, τ', ha, hτ, hτ', -⟩ := exists_isEquivariant_leftUnitor hV hσ hD hδ hC hL hX
  obtain ⟨T, hT⟩ := exists_twist_leftUnitor_aux hV hσ hD hδ hC hL hX
  refine ⟨a, _, ⟨τ, τ', ha, hτ, hτ'⟩, ?_, hT a ⟨τ, τ', ha, hτ, hτ'⟩⟩
  obtain ⟨ψ, hψ, -⟩ := ha
  obtain ⟨P, -, rfl⟩ := hψ.exists_eq_ofDiffeo
  exact ⟨_, Class.vcomp_ofDiffeo P T ▸ Class.isMappingCylinder_ofDiffeo _⟩

/-- **The right unitor clause tells classes apart**: there are a right unitor class and a class
of a mapping cylinder which is not one. -/
theorem exists_isUnitorClass_right_and_not (hV : IsStandardPants V ιV)
    (hσ : ∀ p, ιV (σ p) = conj (ιV p)) (hD : IsStandardDisc D ιD)
    (hδ : ∀ p, ιD (δ p) = conj (ιD p)) (hC : IsProduct C id c)
    {R : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle} {cr : ProductChart R}
    (hR : IsProduct R (Equiv.sumEmpty circle.carrier (ClosedOrientedManifold.empty 1).carrier) cr)
    {X : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle}
    {i₁ : (C.sum D).carrier → X.carrier} {i₂ : V.carrier → X.carrier}
    (hX : IsGluing (C.sum D) V X i₁ i₂) :
    ∃ a b : Class X R, a.IsUnitorClass σ δ i₁ i₂ Sum.inr Sum.inl ∧
      (∃ ψ, b.IsMappingCylinder ψ) ∧ ¬ b.IsUnitorClass σ δ i₁ i₂ Sum.inr Sum.inl := by
  obtain ⟨a, τ, τ', ha, hτ, hτ', -⟩ := exists_isEquivariant_rightUnitor hV hσ hD hδ hC hR hX
  obtain ⟨T, hT⟩ := exists_twist_rightUnitor_aux hV hσ hD hδ hC hR hX
  refine ⟨a, _, ⟨τ, τ', ha, hτ, hτ'⟩, ?_, hT a ⟨τ, τ', ha, hτ, hτ'⟩⟩
  obtain ⟨ψ, hψ, -⟩ := ha
  obtain ⟨P, -, rfl⟩ := hψ.exists_eq_ofDiffeo
  exact ⟨_, Class.vcomp_ofDiffeo P T ▸ Class.isMappingCylinder_ofDiffeo _⟩

/-- The source of an associator clause has at most one reflection: the clause names a map and not
a choice. -/
theorem reflection_source_unique {X : BordismB threeCirclesLeft circle}
    {i₁ : (V.sum C).carrier → X.carrier} {i₂ : V.carrier → X.carrier}
    (hX : IsGluing (V.sum C) V X i₁ i₂) {τ υ : X.carrier → X.carrier}
    (hτ : IsPiecewiseMap i₁ i₂ (IsPiecewiseMap Sum.inl Sum.inr (· = σ) IsFibrewise) (· = σ) τ)
    (hυ : IsPiecewiseMap i₁ i₂ (IsPiecewiseMap Sum.inl Sum.inr (· = σ) IsFibrewise) (· = σ) υ) :
    τ = υ :=
  hτ.eq_associator_source hX hυ

/-- The target of an associator clause has at most one reflection. -/
theorem reflection_target_unique {A : BordismB threeCirclesLeft threeCirclesRight}
    {Y : BordismB threeCirclesRight circle} {k₁ : (C.sum V).carrier → Y.carrier}
    {k₂ : V.carrier → Y.carrier} (hY : IsGluing (C.sum V) V Y k₁ k₂)
    {Z : BordismB threeCirclesLeft circle} {l₁ : A.carrier → Z.carrier}
    {l₂ : Y.carrier → Z.carrier} (hZ : IsGluing A Y Z l₁ l₂) {τ υ : Z.carrier → Z.carrier}
    (hτ : IsPiecewiseMap l₁ l₂ IsFibrewise
      (IsPiecewiseMap k₁ k₂ (IsPiecewiseMap Sum.inl Sum.inr IsFibrewise (· = σ)) (· = σ)) τ)
    (hυ : IsPiecewiseMap l₁ l₂ IsFibrewise
      (IsPiecewiseMap k₁ k₂ (IsPiecewiseMap Sum.inl Sum.inr IsFibrewise (· = σ)) (· = σ)) υ) :
    τ = υ :=
  hτ.eq_associator_target hY hZ hυ

end Classes

end CircleCellsSanity

end BordismB

end
