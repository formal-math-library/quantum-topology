/-
The preimage of a lens space knot in the 3-sphere, as a knot with a tube.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Coordinates
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold3.OrientedSurgery

/-!
# The lifted knot

Let a map `F` of `ℝ × ℂ` to the 3-sphere lift the tube of a knot in `L(p, q)`, and let the period
`2π` of the angle turn it by the `i`-th element of the group, `i` prime to `p`.  Then the preimage
of the knot is one knot, `t ↦ F (p t, 0)`, with the positive tube `(t, w) ↦ F (p t, w)`.

## Main definitions

* `FarFloer.LensDual.rot`: the elements of the group of `L(p, q)`.

## Main results

* `FarFloer.LensDual.exists_liftTube`: the knot and its tube.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensDual

open LensBerge (Projection zc wc S3)

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

/-- The `m`-th element `(z, w) ↦ (ζ^m z, ζ^(q m) w)` of the group of `L(p, q)`. -/
def rot (p : ℕ) (q m : ℤ) (x : S3) : S3 :=
  Manifold.sphereEquiv (Manifold3.realRot (Circle.exp (2 * π * m / p))
    (Circle.exp (2 * π * (q * m) / p))) x

variable {p : ℕ} {q : ℤ}

/-- The first coordinate of a rotated point. -/
theorem zc_rot (m : ℤ) (x : S3) : zc (rot p q m x) = Circle.exp (2 * π * m / p) * zc x := by
  have h : ∀ u, zc (Manifold3.coordIsometry u) = u 0 := fun u => Complex.ext rfl rfl
  have h' : ∀ y, Manifold3.coordIsometry.symm y 0 = zc y := fun y => rfl
  show zc (Manifold3.coordIsometry (Manifold3.ComplexSphere.rotLinear _ _
    (Manifold3.coordIsometry.symm x))) = _
  rw [h, ← h']
  simp [Manifold3.ComplexSphere.rotLinear]

/-- The second coordinate of a rotated point. -/
theorem wc_rot (m : ℤ) (x : S3) : wc (rot p q m x) = Circle.exp (2 * π * (q * m) / p) * wc x := by
  have h : ∀ u, wc (Manifold3.coordIsometry u) = u 1 := fun u => Complex.ext rfl rfl
  have h' : ∀ y, Manifold3.coordIsometry.symm y 1 = wc y := fun y => rfl
  show wc (Manifold3.coordIsometry (Manifold3.ComplexSphere.rotLinear _ _
    (Manifold3.coordIsometry.symm x))) = _
  rw [h, ← h']
  simp [Manifold3.ComplexSphere.rotLinear]

/-- The elements of the group are continuous. -/
theorem continuous_rot (p : ℕ) (q m : ℤ) : Continuous (rot p q m) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (Manifold.contMDiff_sphereEquiv (n := 3) _).continuous

/-- The elements add up. -/
theorem rot_rot (m n : ℤ) (x : S3) : rot p q m (rot p q n x) = rot p q (m + n) x := by
  refine LensBerge.ext_zc_wc ?_ ?_
  · rw [zc_rot, zc_rot, zc_rot, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    push_cast
    ring_nf
  · rw [wc_rot, wc_rot, wc_rot, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    push_cast
    ring_nf

/-- A multiple of `p` gives the identity. -/
theorem rot_mul_self (hp : 0 < p) (k : ℤ) (x : S3) : rot p q (p * k) x = x := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have h : ∀ c : ℤ, Circle.exp (2 * π * (p * c : ℤ) / p) = 1 := fun c =>
    Circle.exp_eq_one.2 ⟨c, by push_cast; field_simp⟩
  refine LensBerge.ext_zc_wc ?_ ?_
  · rw [zc_rot, h, Circle.coe_one, one_mul]
  · rw [wc_rot, show ((q : ℝ) * ((p * k : ℤ) : ℝ)) = ((p * (q * k) : ℤ) : ℝ) by push_cast; ring,
      h, Circle.coe_one, one_mul]

/-- Only the multiples of `p` fix a point, if `q` is prime to `p`. -/
theorem dvd_of_rot_eq (hp : 0 < p) (hq : IsCoprime (p : ℤ) q) {m : ℤ} {x : S3}
    (h : rot p q m x = x) : (p : ℤ) ∣ m := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have key : ∀ (c : ℤ) (z : ℂ), z ≠ 0 → (Circle.exp (2 * π * c / p) : ℂ) * z = z →
      (p : ℤ) ∣ c := by
    intro c z hz he
    have h1 : Circle.exp (2 * π * c / p) = 1 :=
      Circle.coe_injective ((mul_eq_right₀ hz).1 he)
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
    refine ⟨n, ?_⟩
    have : (c : ℝ) = p * n := by
      field_simp at hn
      linarith
    exact_mod_cast this
  by_cases hz : zc x = 0
  · have hw : wc x ≠ 0 := fun hw => by
      have := LensBerge.normSq_zc_add x
      simp [hz, hw] at this
    refine hq.dvd_of_dvd_mul_left (key (q * m) _ hw ?_)
    rw [Int.cast_mul, ← wc_rot, h]
  · exact key m _ hz (by rw [← zc_rot, h])

variable {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L} (π' : Projection p q oL)

/-- The elements of the group do not change the projection. -/
theorem apply_rot (m : ℤ) (x : S3) : π' (rot p q m x) = π' x := by
  refine ((π'.eq_iff x _).2 ⟨m, ?_, ?_⟩).symm
  · rw [zc_rot, Circle.coe_exp]
  · rw [wc_rot, Circle.coe_exp]

/-- Two points with the same projection differ by an element of the group. -/
theorem exists_rot_eq {x y : S3} (h : π' x = π' y) : ∃ m, y = rot p q m x := by
  obtain ⟨m, hz, hw⟩ := (π'.eq_iff x y).1 h
  refine ⟨m, LensBerge.ext_zc_wc ?_ ?_⟩
  · rw [zc_rot, Circle.coe_exp, hz]
  · rw [wc_rot, Circle.coe_exp, hw]

variable {F : ℝ × ℂ → S3} {i : ℤ}

/-- Over `k` periods the lift turns by `k i`. -/
theorem apply_add_periods (hper : ∀ θ w, F (θ + 2 * π, w) = rot p q i (F (θ, w))) (k : ℤ) (θ : ℝ)
    (w : ℂ) : F (θ + k * (2 * π), w) = rot p q (k * i) (F (θ, w)) := by
  induction k using Int.induction_on generalizing θ with
  | zero =>
    rw [Int.cast_zero, zero_mul, add_zero, zero_mul]
    refine LensBerge.ext_zc_wc ?_ ?_ <;> simp [zc_rot, wc_rot]
  | succ n ih =>
    push_cast at ih ⊢
    rw [show θ + ((n : ℝ) + 1) * (2 * π) = θ + n * (2 * π) + 2 * π by ring, hper, ih, rot_rot]
    ring_nf
  | pred n ih =>
    push_cast at ih ⊢
    have h1 := hper (θ + (-(n : ℝ) - 1) * (2 * π)) w
    rw [show θ + (-(n : ℝ) - 1) * (2 * π) + 2 * π = θ + -(n : ℝ) * (2 * π) by ring, ih] at h1
    have h2 := congrArg (rot p q (-i)) h1
    rw [rot_rot, rot_rot, neg_add_cancel] at h2
    have h3 : ∀ x : S3, rot p q 0 x = x := fun x => by
      refine LensBerge.ext_zc_wc ?_ ?_ <;> simp [zc_rot, wc_rot]
    rw [h3] at h2
    rw [← h2]
    ring_nf

variable [T2Space L] {K : Knot.Link (𝓡 3) L 1} {T : Knot.Tube K}

/-- **The lifted knot.**  If the `i`-th element is a generator, the preimage of the knot is one
knot with a positive tube. -/
theorem exists_liftTube (hp : 0 < p) (hq : IsCoprime (p : ℤ) q) (hi : IsCoprime (p : ℤ) i)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ F) (hlift : ∀ z, π' (F z) = T 0 z)
    (hper : ∀ θ w, F (θ + 2 * π, w) = rot p q i (F (θ, w)))
    (hT : T.PreservesOrientation oL) :
    ∃ (K' : Knot.Link (𝓡 3) S3 1) (T' : Knot.Tube K'),
      T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ t w, T' 0 (t, w) = F (p * t, w)) ∧
      ∀ x ∈ K'.complement, π' x ∈ K.complement := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hπd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) π' x := fun x =>
    π'.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have hT0 : (fun z => π' (F z)) = T 0 := funext hlift
  have hinj : ∀ z, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) F z) := fun z => by
    have h := T.mfderiv_injective 0 z
    rw [← hT0, show (fun z => π' (F z)) = π'.toFun ∘ F from rfl,
      mfderiv_comp z (hπd _) (hF.mdifferentiableAt (by simp))] at h
    exact Function.Injective.of_comp h
  let e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (p : ℝ) hp')).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℂ)
  have he : ∀ t w, e (t, w) = (p * t, w) := fun t w => rfl
  have hperp : ∀ t w, F (p * (t + 2 * π), w) = F (p * t, w) := fun t w => by
    rw [show (p : ℝ) * (t + 2 * π) = p * t + ((p : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      apply_add_periods hper, rot_mul_self hp]
  have hinjF : ∀ s t w w', F (p * s, w) = F (p * t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro s t w w' h
    obtain ⟨-, rfl, k, hk⟩ :=
      T.injective (show T 0 (p * s, w) = T 0 (p * t, w') by rw [← hlift, ← hlift, h])
    rw [show (p : ℝ) * s = p * t + k * (2 * π) by linarith, apply_add_periods hper] at h
    obtain ⟨c, hc⟩ := hi.dvd_of_dvd_mul_right (dvd_of_rot_eq hp hq h)
    refine ⟨rfl, c, ?_⟩
    have hk' : (k : ℝ) = p * c := by exact_mod_cast hc
    rw [hk'] at hk
    field_simp at hk ⊢
    linarith
  let K' : Knot.Link (𝓡 3) S3 1 :=
    { toFun := fun _ t => F (p * t, 0)
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_curve hF (contDiff_const.mul contDiff_id)
        contDiff_const
      periodic' := fun _ t => hperp t 0
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero hF
        ((hasDerivAt_id t).const_mul (p : ℝ)) (hasDerivAt_const t (0 : ℂ))
        (Or.inl (by simpa using hp')) (hinj _)
      injective' := fun a b s t h => ⟨Subsingleton.elim _ _, (hinjF s t 0 0 h).2⟩ }
  let T' : Knot.Tube K' :=
    { toFun := fun _ z => F (e z)
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_cle hF e
      periodic' := fun _ t w => hperp t w
      mfderiv_injective' := fun _ z => Knot.Tube.mfderiv_comp_cle_injective hF e z (hinj _)
      injective' := fun a b s t w w' h => ⟨Subsingleton.elim _ _, hinjF s t w w' h⟩
      core' := fun _ t => rfl }
  refine ⟨K', T', (Knot.Tube.preservesOrientation_iff_forall_exists T' _).2 fun a => ⟨0, ?_⟩,
    fun t w => rfl, ?_⟩
  · have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (e 0) :=
      (T.contMDiff_self 0).mdifferentiableAt (by simp)
    have hed : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) e (0 : ℝ × ℂ) :=
      e.differentiableAt.mdifferentiableAt
    have hdet : 0 < (fderiv ℝ e (0 : ℝ × ℂ)).det := by
      rw [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.det,
        show ((e : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) =
          ((p : ℝ) • LinearMap.id).prodMap LinearMap.id from LinearMap.ext fun _ => rfl,
        LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id,
        Module.finrank_self, pow_one, mul_one, mul_one]
      exact_mod_cast hp
    have h1 := (hT 0 (e 0)).comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos Manifold3.stdOrientationRealComplex hdet)
      hTd hed
    have h2 : (T 0 ∘ e) = π'.toFun ∘ T' a := funext fun z => (hlift (e z)).symm
    rw [h2] at h1
    exact Manifold.Orientation.PreservesAt.of_comp_left (π'.preserves _) h1 (hπd _)
      ((T'.contMDiff_self a).mdifferentiableAt (by simp))
  · intro x hx
    rw [Knot.Link.mem_complement] at hx ⊢
    intro a t ht
    obtain rfl : a = 0 := Subsingleton.elim a 0
    rw [← T.core, ← hlift] at ht
    obtain ⟨m, hm⟩ := exists_rot_eq π' ht
    obtain ⟨u, v, huv⟩ := hi
    refine hx 0 ((t + (v * m : ℤ) * (2 * π)) / p) ?_
    show F (p * ((t + (v * m : ℤ) * (2 * π)) / p), 0) = x
    rw [mul_div_cancel₀ _ hp', apply_add_periods hper, hm,
      show v * m * i = m + (p : ℤ) * (-(u * m)) by linear_combination m * huv, ← rot_rot,
      rot_mul_self hp]

end FarFloer.LensDual

end
