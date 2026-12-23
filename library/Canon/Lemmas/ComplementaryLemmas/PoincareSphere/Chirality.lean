/-
The Poincaré homology sphere is not diffeomorphic to its mirror image.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold3.ComplexSphere.Quaternion
import Canon.Lemmas.Manifold3.LensSpace.Chirality
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Lemmas.Manifold3.SphereQuotientOrientation
import Canon.Manifold.OrientedDiffeomorphic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The Poincaré homology sphere is chiral

Let `G` be a finite group of unit quaternions whose order is divisible by three.  A
diffeomorphism of the orbit space of `G` lifts to the unit quaternions, and the lift carries the
orbits of an element of order three to the orbits of another.  Both elements are conjugate to
`exp (2πi/3)`, so after left multiplications, which preserve orientation, the lift is one of a
diffeomorphism of the lens space `L(3, 1)`.  That lens space has no orientation-reversing
diffeomorphism, so neither has the orbit space of `G`.

## Main results

* `ComplementaryLemmas.PoincareSphere.not_diffeomorphic_neg_quotient`: the orbit space of `G` is not
  diffeomorphic to its mirror image as an oriented manifold.
* `ComplementaryLemmas.PoincareSphere.not_diffeomorphic_neg`: the Poincaré homology sphere, for which
  `G` has order `120`, is not diffeomorphic to its mirror image.
-/

open Metric Manifold3
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PoincareSphere

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.connectedSpace_sphere Quaternion.fact_finrank_euclideanSpace_four

/-! ### Cube roots of one are conjugate -/

/-- Two quaternions `g`, `e` with `g² + g + 1 = 0` and `e² + e + 1 = 0` are conjugate by a unit
quaternion. -/
theorem exists_mul_eq_mul {g e : ℍ[ℝ]} (hg : g * g + g + 1 = 0) (he : e * e + e + 1 = 0) :
    ∃ c : sphere (0 : ℍ[ℝ]) 1, g * c = c * e := by
  obtain ⟨y, hy⟩ : ∃ y : ℍ[ℝ], g * y + y + y * e ≠ 0 := by
    by_contra! h
    have hge : g = -1 - e := by
      rw [eq_sub_iff_add_eq, eq_neg_iff_add_eq_zero, ← h 1]
      noncomm_ring
    have hcomm : ∀ y : ℍ[ℝ], y * e = e * y := fun y => by
      rw [← sub_eq_zero, ← h y, hge]
      noncomm_ring
    have hK : ∀ y : ℍ[ℝ], y.imI * e.imJ - y.imJ * e.imI = e.imI * y.imJ - e.imJ * y.imI :=
      fun y => by
        have h1 := congrArg (fun z : ℍ[ℝ] => z.imK) (hcomm y)
        simp only [Quaternion.imK_mul] at h1
        linarith
    have hI : ∀ y : ℍ[ℝ], y.imJ * e.imK - y.imK * e.imJ = e.imJ * y.imK - e.imK * y.imJ :=
      fun y => by
        have h1 := congrArg (fun z : ℍ[ℝ] => z.imI) (hcomm y)
        simp only [Quaternion.imI_mul] at h1
        linarith
    have h1 := hK ⟨0, 1, 0, 0⟩
    have h2 := hK ⟨0, 0, 1, 0⟩
    have h3 := hI ⟨0, 0, 1, 0⟩
    have h4 := congrArg (fun z : ℍ[ℝ] => z.re) he
    simp at h1 h2 h3 h4
    have h5 : e.imI = 0 := by linarith
    have h6 : e.imJ = 0 := by linarith
    have h7 : e.imK = 0 := by linarith
    rw [h5, h6, h7] at h4
    nlinarith [sq_nonneg (e.re + 1 / 2)]
  set c := g * y + y + y * e with hc
  have hgc : g * c = c * e := by
    have h1 : g * c - c * e = (g * g + g + 1) * y - y * (e * e + e + 1) := by
      rw [hc]; noncomm_ring
    rw [← sub_eq_zero, h1, hg, he]
    simp
  refine ⟨⟨‖c‖⁻¹ • c, by simp [norm_smul, hy]⟩, ?_⟩
  simp [hgc]

/-! ### The lens space `L(3, 1)` as an orbit space of the unit quaternions -/

/-- The unit quaternion `exp (2πi/3)`. -/
def cubeRoot : sphere (0 : ℍ[ℝ]) 1 :=
  ComplexSphere.toQuaternion (ComplexSphere.mk (Circle.exp (2 * Real.pi / (3 : ℕ))) 0
    (by rw [Circle.norm_coe, norm_zero]; norm_num))

/-- Left multiplication by `exp (2πi/3)` rotates both complex coordinates. -/
theorem cubeRoot_mul (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    cubeRoot * ComplexSphere.toQuaternion x = ComplexSphere.toQuaternion
      (ComplexSphere.rot (Circle.exp (2 * Real.pi / (3 : ℕ)))
        (Circle.exp (2 * Real.pi / (3 : ℕ))) x) := by
  rw [← ComplexSphere.toQuaternion.symm.injective.eq_iff,
    ComplexSphere.toQuaternion.symm_apply_apply, cubeRoot]
  apply ComplexSphere.ext <;> rw [ComplexSphere.toQuaternion_symm_mul] <;> simp

/-- Left multiplication by a power of `exp (2πi/3)`. -/
theorem cubeRoot_zpow_mul (k : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    cubeRoot ^ k * ComplexSphere.toQuaternion x = ComplexSphere.toQuaternion
      (ComplexSphere.rot (Circle.exp (2 * Real.pi / (3 : ℕ)) ^ k)
        (Circle.exp (2 * Real.pi / (3 : ℕ)) ^ k) x) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp [ComplexSphere.rot_one_one]
  | succ n ih =>
    rw [zpow_add_one, mul_assoc, cubeRoot_mul, ih, zpow_add_one, ← ComplexSphere.rot_mul]
  | pred n ih =>
    rw [zpow_sub_one, mul_assoc, zpow_sub_one, ComplexSphere.rot_mul, ← ih]
    congr 1
    rw [inv_mul_eq_iff_eq_mul, cubeRoot_mul, ← ComplexSphere.rot_mul]
    simp [ComplexSphere.rot_one_one]

/-- The third power of `exp (2πi/3)` is one. -/
theorem cubeRoot_pow_three : cubeRoot ^ 3 = 1 := by
  have h := cubeRoot_zpow_mul 3 (ComplexSphere.toQuaternion.symm 1)
  have h3 : Circle.exp (2 * Real.pi / (3 : ℕ)) ^ (3 : ℤ) = 1 := by
    exact_mod_cast Circle.exp_two_pi_div_pow_self 3
  rw [h3, ComplexSphere.rot_one_one, ComplexSphere.toQuaternion.apply_symm_apply, mul_one] at h
  exact_mod_cast h

/-- The group generated by `exp (2πi/3)` is finite. -/
theorem finite_zpowers_cubeRoot : Finite (Subgroup.zpowers cubeRoot) :=
  finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨3, by norm_num, cubeRoot_pow_three⟩)

attribute [local instance] finite_zpowers_cubeRoot finrank_real_complexPlane_eq_three_add_one

/-- The unit quaternion with given coordinates, as a diffeomorphism of the spheres. -/
def coords : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : ℍ[ℝ]) 1 where
  toEquiv := Quaternion.unitSphereHomeomorph.symm.toEquiv
  contMDiff_toFun := Quaternion.contMDiff_unitSphereHomeomorph_symm.of_le (by simp)
  contMDiff_invFun := Quaternion.contMDiff_unitSphereHomeomorph.of_le (by simp)

/-- The two identifications of the unit sphere of `ℂ²` with the unit quaternions agree. -/
theorem coords_coordSphere (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    coords (coordSphere x) = ComplexSphere.toQuaternion x :=
  rfl

/-- A diffeomorphism of the unit quaternions that commutes with the left multiplication by
`exp (2πi/3)`, followed by the orbit projection, is a projection onto the lens space `L(3, 1)`. -/
theorem isLensSpaceProjection {K : sphere (0 : ℍ[ℝ]) 1 → sphere (0 : ℍ[ℝ]) 1}
    (hK : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ K) (hb : Function.Bijective K)
    (h : ∀ x, K (cubeRoot * x) = cubeRoot * K x) :
    IsLensSpaceProjection (𝓡 3) 3 1
      ((SphereQuotient.mk (Subgroup.zpowers cubeRoot) ∘ K ∘ coords) ∘ coordSphere) := by
  have hz : ∀ (k : ℤ) x, K (cubeRoot ^ k * x) = cubeRoot ^ k * K x := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => intro x; rw [zpow_add_one, mul_assoc, ih, h, mul_assoc]
    | pred n ih =>
      intro x
      rw [zpow_sub_one, mul_assoc, ih, mul_assoc]
      congr 1
      rw [eq_inv_mul_iff_mul_eq, ← h, mul_inv_cancel_left]
  refine ⟨fun x => ?_, ?_, fun x y => ?_⟩
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) _ (coordSphere.isLocalDiffeomorph x)
      (IsLocalDiffeomorphAt.comp (𝓡 3) _ (IsLocalDiffeomorphAt.comp (𝓡 3) _
        (coords.isLocalDiffeomorph _) (hK _))
        (IsLocalDiffeomorph.of_le (SphereQuotient.isLocalDiffeomorph_mk _) le_top _))
  · exact ((SphereQuotient.mk_surjective _).comp
      (hb.surjective.comp coords.surjective)).comp coordSphere.surjective
  · rw [LensSpace.mk_eq_mk_iff]
    change SphereQuotient.mk _ (K (ComplexSphere.toQuaternion x)) =
      SphereQuotient.mk _ (K (ComplexSphere.toQuaternion y)) ↔ _
    rw [SphereQuotient.mk_eq_mk_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hk⟩
      refine ⟨k, ?_⟩
      rw [← hz, hb.injective.eq_iff, cubeRoot_zpow_mul, ComplexSphere.toQuaternion.injective.eq_iff,
        eq_comm, ComplexSphere.rot_eq_iff] at hk
      simpa using hk
    · rintro ⟨k, hk⟩
      refine ⟨cubeRoot ^ k, ⟨k, rfl⟩, ?_⟩
      rw [← hz, hb.injective.eq_iff, cubeRoot_zpow_mul, ComplexSphere.toQuaternion.injective.eq_iff,
        eq_comm, ComplexSphere.rot_eq_iff]
      simpa using hk

/-- The coordinates carry the standard orientation of the sphere of `ℝ⁴` to that of the unit
quaternions. -/
theorem preserves_coords :
    (Manifold.sphereOrientation 3).Preserves Quaternion.sphereOrientation coords := by
  intro y
  obtain ⟨x, rfl⟩ := coords.symm.surjective y
  have h : Quaternion.sphereOrientation.PreservesAt (Manifold.sphereOrientation 3) coords.symm x :=
    Manifold.Orientation.preserves_comap _ _ _ _ x
  refine h.of_comp_right ?_ ((coords.contMDiff _).mdifferentiableAt (by simp))
    ((coords.symm.contMDiff _).mdifferentiableAt (by simp))
  have e : coords ∘ coords.symm = id := funext coords.apply_symm_apply
  rw [e]
  exact Manifold.Orientation.preservesAt_id _ x

/-- No diffeomorphism of the unit quaternions that commutes with the left multiplication by
`exp (2πi/3)` reverses orientation. -/
theorem not_reverses {K : sphere (0 : ℍ[ℝ]) 1 → sphere (0 : ℍ[ℝ]) 1}
    (hK : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ K) (hb : Function.Bijective K)
    (h : ∀ x, K (cubeRoot * x) = cubeRoot * K x) :
    ¬ Quaternion.sphereOrientation.Reverses Quaternion.sphereOrientation K := by
  intro hr
  obtain ⟨o, ho, -⟩ := SphereQuotient.existsUnique_preserves_mk (Subgroup.zpowers cubeRoot)
    Quaternion.sphereOrientation
  have hmk : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3)
      (SphereQuotient.mk (Subgroup.zpowers cubeRoot)) x := fun x =>
    ((SphereQuotient.isLocalDiffeomorph_mk _).contMDiff x).mdifferentiableAt (by simp)
  have hc : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) coords x := fun x =>
    (coords.contMDiff x).mdifferentiableAt (by simp)
  have hKd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) K x := fun x =>
    (hK.contMDiff x).mdifferentiableAt (by simp)
  refine false_of_projections_three (o := o)
    (isLensSpaceProjection (K := id) (Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph
      Function.bijective_id fun _ => rfl) (fun x => ?_)
    (isLensSpaceProjection hK hb h) fun x => ?_
  · exact (ho _).comp (preserves_coords x) (hmk _) (hc x)
  · exact (ho _).neg_neg.comp ((hr _).comp (preserves_coords x) (hKd _) (hc x)) (hmk _)
      ((hKd _).comp x (hc x))

/-! ### Chirality -/

/-- A unit quaternion of order three is a root of `X² + X + 1`. -/
theorem mul_self_add_add_one {g : sphere (0 : ℍ[ℝ]) 1} (h : g ^ 3 = 1) (h1 : g ≠ 1) :
    (g : ℍ[ℝ]) * g + g + 1 = 0 := by
  have h3 : (g : ℍ[ℝ]) ^ 3 = 1 := by
    have := congrArg (fun z : sphere (0 : ℍ[ℝ]) 1 => (z : ℍ[ℝ])) h
    simpa using this
  have h2 : ((g : ℍ[ℝ]) - 1) * ((g : ℍ[ℝ]) * g + g + 1) = (g : ℍ[ℝ]) ^ 3 - 1 := by noncomm_ring
  rw [h3, sub_self] at h2
  refine (mul_eq_zero.1 h2).resolve_left fun h4 => h1 (Subtype.ext ?_)
  simpa using sub_eq_zero.1 h4

/-- The unit quaternion `exp (2πi/3)` is not one. -/
theorem cubeRoot_ne_one : cubeRoot ≠ 1 := by
  intro h
  have h1 := (Circle.isPrimitiveRoot_exp_two_pi_div 3 (by norm_num)).ne_one (by norm_num)
  refine h1 (Circle.ext (Complex.ext ?_ ?_))
  · exact congrArg (fun z : sphere (0 : ℍ[ℝ]) 1 => (z : ℍ[ℝ]).re) h
  · exact congrArg (fun z : sphere (0 : ℍ[ℝ]) 1 => (z : ℍ[ℝ]).imI) h

/-- The orbit space of a finite group of unit quaternions whose order is divisible by three is
not diffeomorphic to its mirror image. -/
theorem not_diffeomorphic_neg_quotient (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G]
    (hG : 3 ∣ Nat.card G) (o : Manifold.Orientation (𝓡 3) (SphereQuotient G)) :
    ¬ o.Diffeomorphic (-o) := by
  rintro ⟨f, hf⟩
  -- a lift of the diffeomorphism
  have hsc := Quaternion.simplyConnectedSpace_sphere
  have hloc : LocallyPathConnectedSpace (sphere (0 : ℍ[ℝ]) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have hc := SphereQuotient.isCoveringMap_mk G
  obtain ⟨y₀, hy₀⟩ := SphereQuotient.mk_surjective G (f (SphereQuotient.mk G 1))
  obtain ⟨H, hH, -⟩ := (hc.homeomorph_comp f.toHomeomorph).exists_homeomorph_of_simplyConnected
    hc 1 y₀ hy₀.symm
  replace hH : SphereQuotient.mk G ∘ H = f ∘ SphereQuotient.mk G := hH
  have hH' : ∀ x, SphereQuotient.mk G (H x) = f (SphereQuotient.mk G x) := congrFun hH
  -- it carries the multiplication by an element of order three to another
  obtain ⟨⟨w, hwG⟩, hw⟩ := exists_prime_orderOf_dvd_card' 3 hG
  have hw3 : w ^ 3 = 1 := by
    have := pow_orderOf_eq_one (⟨w, hwG⟩ : G)
    rw [hw] at this
    exact congrArg Subtype.val this
  have hw1 : w ≠ 1 := by
    rintro rfl
    have h1 : (⟨1, hwG⟩ : G) = 1 := rfl
    rw [h1, orderOf_one] at hw
    norm_num at hw
  obtain ⟨v, hv⟩ : ∃ v : sphere (0 : ℍ[ℝ]) 1, ∀ x, H (w * x) = v * H x := by
    have h0 : ∀ x, SphereQuotient.mk G (w * x) = SphereQuotient.mk G x := fun x =>
      ((SphereQuotient.mk_eq_mk_iff G).2 ⟨w, hwG, rfl⟩).symm
    obtain ⟨v, hvG, hv⟩ := (SphereQuotient.mk_eq_mk_iff G (x := H 1) (y := H (w * 1))).1
      (by rw [hH', hH', h0])
    refine ⟨v, congrFun (hc.eq_of_comp_eq (H.continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.mul H.continuous) (funext fun x => ?_) 1 hv)⟩
    change SphereQuotient.mk G (H (w * x)) = SphereQuotient.mk G (v * H x)
    rw [hH', h0, ← hH']
    exact (SphereQuotient.mk_eq_mk_iff G).2 ⟨v, hvG, rfl⟩
  have hv3 : v ^ 3 = 1 := by
    have h1 : H (w ^ 3 * 1) = v ^ 3 * H 1 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc, hv]
    rw [hw3, one_mul] at h1
    exact (mul_eq_right.1 h1.symm)
  have hv1 : v ≠ 1 := by
    rintro rfl
    have h1 := hv 1
    rw [one_mul, H.injective.eq_iff, mul_one] at h1
    exact hw1 h1
  obtain ⟨b, hb⟩ := exists_mul_eq_mul (mul_self_add_add_one hw3 hw1)
    (mul_self_add_add_one cubeRoot_pow_three cubeRoot_ne_one)
  obtain ⟨c, hc'⟩ := exists_mul_eq_mul (mul_self_add_add_one hv3 hv1)
    (mul_self_add_add_one cubeRoot_pow_three cubeRoot_ne_one)
  replace hb : w * b = b * cubeRoot := Subtype.ext hb
  replace hc' : v * c = c * cubeRoot := Subtype.ext hc'
  -- the lift reverses orientation
  have hmk : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (SphereQuotient.mk G) :=
    IsLocalDiffeomorph.of_le (SphereQuotient.isLocalDiffeomorph_mk G) le_top
  have hHd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ H := fun x =>
    IsLocalDiffeomorphAt.of_comp_left H.continuous.continuousAt (hmk (H x)) (by
      rw [hH]
      exact IsLocalDiffeomorphAt.comp (𝓡 3) _ (hmk x) (f.isLocalDiffeomorph _))
  obtain ⟨o₁, ho₁, -⟩ := SphereQuotient.existsUnique_preserves_mk G Quaternion.sphereOrientation
  have hf₁ : o₁.Preserves (-o₁) f := by
    rcases Manifold.Orientation.eq_or_eq_neg o o₁ with rfl | rfl
    · exact hf
    · exact fun x => by simpa only [Manifold.Orientation.neg_neg] using (hf x).neg_neg
  have hd : ∀ {g : sphere (0 : ℍ[ℝ]) 1 → sphere (0 : ℍ[ℝ]) 1},
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g → ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) g x := fun hg x =>
    (hg.contMDiff x).mdifferentiableAt (by simp)
  have hHr : Quaternion.sphereOrientation.Reverses Quaternion.sphereOrientation H := fun x => by
    refine (Manifold.Orientation.preservesAt_or_neg _ _
      ((hHd x).bijective_mfderiv (by simp))).resolve_left fun hx => ?_
    have h1 := (ho₁ (H x)).comp hx ((hmk.contMDiff _).mdifferentiableAt (by simp)) (hd hHd x)
    rw [hH] at h1
    exact h1.not_neg ((hf₁ _).comp (ho₁ x) ((f.contMDiff _).mdifferentiableAt (by simp))
      ((hmk.contMDiff _).mdifferentiableAt (by simp)))
  -- left multiplications turn it into a map that commutes with `exp (2πi/3)`
  have hmul : ∀ g : sphere (0 : ℍ[ℝ]) 1,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : sphere (0 : ℍ[ℝ]) 1 => g * x) := fun g =>
    Diffeomorph.isLocalDiffeomorph
      { toEquiv := Equiv.mulLeft g
        contMDiff_toFun := (Quaternion.contMDiff_mul_left g).of_le le_top
        contMDiff_invFun := (Quaternion.contMDiff_mul_left g⁻¹).of_le le_top }
  refine not_reverses (K := (fun x => c⁻¹ * x) ∘ H ∘ fun x => b * x) (fun x => ?_)
    ((Equiv.mulLeft c⁻¹).bijective.comp (H.bijective.comp (Equiv.mulLeft b).bijective))
    (fun x => ?_) fun x => ?_
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) _ (IsLocalDiffeomorphAt.comp (𝓡 3) _ (hmul b x) (hHd _))
      (hmul c⁻¹ _)
  · change c⁻¹ * H (b * (cubeRoot * x)) = cubeRoot * (c⁻¹ * H (b * x))
    rw [← mul_assoc, ← hb, mul_assoc, hv, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hc', mul_inv_cancel_right]
  · exact (Quaternion.preserves_mul_left _ c⁻¹ _).neg_neg.comp
      ((hHr _).comp (Quaternion.preserves_mul_left _ b x) (hd hHd _) (hd (hmul b) x))
      (hd (hmul c⁻¹) _) ((hd hHd _).comp x (hd (hmul b) x))

/-- **The Poincaré homology sphere is chiral**: it is not diffeomorphic to its mirror image. -/
theorem not_diffeomorphic_neg (o : Manifold.Orientation (𝓡 3) PoincareSphere) :
    ¬ o.Diffeomorphic (-o) :=
  not_diffeomorphic_neg_quotient Quaternion.binaryIcosahedral
    (Quaternion.card_binaryIcosahedral ▸ by norm_num) o

end ComplementaryLemmas.PoincareSphere
