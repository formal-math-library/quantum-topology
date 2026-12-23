import Canon.Lemmas.Brouwer.FixedPoint

/-!
# Spheres are not contractible

Consequences of the no-retraction theorem for the unit sphere of a finite-dimensional real inner
product space `E` (for `E = EuclideanSpace ℝ (Fin (n + 1))` this is the sphere `S^n`):

* `Brouwer.not_nullhomotopic_id_sphere`: the identity map of the sphere is not null-homotopic;
* `Brouwer.not_contractibleSpace_sphere`: the sphere is not contractible;
* `Brouwer.not_nullhomotopic_of_leftInverse`: a map of the sphere with a continuous left inverse
  is not null-homotopic;
* `Brouwer.not_nullhomotopic_sphereToComplZero`, `Brouwer.not_contractibleSpace_compl_zero`: the
  inclusion of the sphere into the complement of the origin is not null-homotopic, and the
  complement of a point is not contractible.

A homotopy from the identity to a constant map factors through the cone map
`(t, s) ↦ (1 - t) • s` from the cylinder over the sphere onto the closed ball, and the induced map
on the ball is a retraction onto the sphere.
-/

open Set Metric Filter Topology
open scoped unitInterval

namespace Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The identity map of the unit sphere of a finite-dimensional real inner product space is not
null-homotopic. -/
theorem not_nullhomotopic_id_sphere :
    ¬ (ContinuousMap.id (sphere (0 : E) 1)).Nullhomotopic := by
  rintro ⟨y, ⟨H⟩⟩
  have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  -- the cone map from the cylinder over the sphere onto the closed ball
  let q : I × sphere (0 : E) 1 → closedBall (0 : E) 1 := fun p =>
    ⟨(1 - (p.1 : ℝ)) • (p.2 : E), by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp p.2.2, mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2)]
      linarith [p.1.2.1]⟩
  have hqc : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)
  have hqs : Function.Surjective q := by
    rintro ⟨x, hx⟩
    rw [mem_closedBall_zero_iff] at hx
    by_cases hx0 : x = 0
    · refine ⟨(1, y), Subtype.ext ?_⟩
      simp [q, hx0]
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
      refine ⟨(⟨1 - ‖x‖, by constructor <;> linarith [norm_nonneg x]⟩,
        ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hn]⟩), Subtype.ext ?_⟩
      simp [q, smul_smul, mul_inv_cancel₀ hn]
  have hq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  -- the homotopy factors through the cone map
  classical
  let r : closedBall (0 : E) 1 → sphere (0 : E) 1 := fun x =>
    if h : (x : E) = 0 then y else
      H (⟨1 - ‖(x : E)‖, by
          have := mem_closedBall_zero_iff.mp x.2
          constructor <;> linarith [norm_nonneg (x : E)]⟩,
        ⟨‖(x : E)‖⁻¹ • (x : E), by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩)
  have hrq : r ∘ q = H := by
    funext ⟨t, s⟩
    have hs : ‖(s : E)‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
    have hs0 : (s : E) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hs; exact zero_ne_one hs
    by_cases ht : (t : ℝ) = 1
    · have ht' : t = 1 := Subtype.ext ht
      have h0 : ((q (t, s) : closedBall (0 : E) 1) : E) = 0 := by simp [q, ht]
      simp only [Function.comp_apply, r, dif_pos h0]
      rw [ht']
      simp [(H.apply_one s)]
    · have h1t : 0 < 1 - (t : ℝ) := by
        have := t.2.2
        exact sub_pos.mpr (lt_of_le_of_ne this ht)
      have hne : ((q (t, s) : closedBall (0 : E) 1) : E) ≠ 0 := by
        simp only [q]
        exact smul_ne_zero h1t.ne' hs0
      have hnorm : ‖((q (t, s) : closedBall (0 : E) 1) : E)‖ = 1 - (t : ℝ) := by
        simp only [q]
        rw [norm_smul, hs, mul_one, Real.norm_of_nonneg h1t.le]
      simp only [Function.comp_apply, r, dif_neg hne]
      congr 1
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · simp only [hnorm]; ring
      · simp only [hnorm, q, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul]
  have hrc : Continuous r := by
    rw [hq.continuous_iff, hrq]
    exact H.continuous
  -- extend to a function on the whole space and apply the no-retraction theorem
  refine not_exists_retraction
    (r := fun x : E => if h : x ∈ closedBall (0 : E) 1 then (r ⟨x, h⟩ : E) else 0) ?_ ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp hrc).congr fun x => ?_
    change (r x : E) = if h : (x : E) ∈ closedBall (0 : E) 1 then (r ⟨x, h⟩ : E) else 0
    rw [dif_pos x.2]
  · intro x hx
    have hx' : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr hx
    simp only [dif_pos hx']
    exact mem_sphere_zero_iff_norm.mp (r ⟨x, hx'⟩).2
  · intro x hx
    have hx' : x ∈ closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr hx.le
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx
    simp only [dif_pos hx', r, dif_neg hx0]
    have h1 : (⟨1 - ‖x‖, by rw [hx]; simp⟩ : I) = 0 := Subtype.ext (by simp [hx])
    have h2 : (⟨‖x‖⁻¹ • x, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, hx]; simp⟩ :
        sphere (0 : E) 1) = ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩ := Subtype.ext (by simp [hx])
    rw [h1, h2]
    simp [H.apply_zero ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩]

/-- The unit sphere of a finite-dimensional real inner product space is not contractible. -/
theorem not_contractibleSpace_sphere : ¬ ContractibleSpace (sphere (0 : E) 1) := by
  intro h
  exact not_nullhomotopic_id_sphere (contractible_iff_id_nullhomotopic _ |>.mp h)

/-- A map of the unit sphere into a space `X` that has a continuous left inverse is not
null-homotopic. -/
theorem not_nullhomotopic_of_leftInverse {X : Type*} [TopologicalSpace X]
    (g : C(sphere (0 : E) 1, X)) (ρ : C(X, sphere (0 : E) 1)) (h : ∀ v, ρ (g v) = v) :
    ¬ g.Nullhomotopic := by
  intro hg
  have h1 := hg.comp_right ρ
  have h2 : ρ.comp g = ContinuousMap.id (sphere (0 : E) 1) := ContinuousMap.ext h
  rw [h2] at h1
  exact not_nullhomotopic_id_sphere h1

section Punctured

variable {F : Type*} [NormedAddCommGroup F]

/-- The inclusion of the unit sphere of a normed space into the complement of the origin. -/
def sphereToComplZero : C(sphere (0 : F) 1, ({0}ᶜ : Set F)) where
  toFun v := ⟨v.1, fun h => by
    have hv := mem_sphere_zero_iff_norm.mp v.2
    rw [mem_singleton_iff.mp h, norm_zero] at hv
    exact zero_ne_one hv⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem norm_ne_zero_of_mem_compl_zero (x : ({0}ᶜ : Set F)) : ‖(x : F)‖ ≠ 0 :=
  norm_ne_zero_iff.mpr x.2

variable [NormedSpace ℝ F]

theorem normalize_mem_sphere (x : ({0}ᶜ : Set F)) : ‖(x : F)‖⁻¹ • (x : F) ∈ sphere (0 : F) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_of_mem_compl_zero x)]

/-- The radial projection of the complement of the origin of a real normed space onto the unit
sphere. -/
noncomputable def complZeroToSphere : C(({0}ᶜ : Set F), sphere (0 : F) 1) where
  toFun x := ⟨‖(x : F)‖⁻¹ • (x : F), normalize_mem_sphere x⟩
  continuous_toFun :=
    ((continuous_subtype_val.norm.inv₀ norm_ne_zero_of_mem_compl_zero).smul
      continuous_subtype_val).subtype_mk _

theorem complZeroToSphere_sphereToComplZero (v : sphere (0 : F) 1) :
    complZeroToSphere (sphereToComplZero v) = v := by
  refine Subtype.ext ?_
  change ‖(v : F)‖⁻¹ • (v : F) = v
  rw [mem_sphere_zero_iff_norm.mp v.2, inv_one, one_smul]

end Punctured

/-- The inclusion of the unit sphere into the complement of the origin is not null-homotopic:
the radial projection is a left inverse. -/
theorem not_nullhomotopic_sphereToComplZero :
    ¬ (sphereToComplZero : C(sphere (0 : E) 1, ({0}ᶜ : Set E))).Nullhomotopic :=
  not_nullhomotopic_of_leftInverse _ complZeroToSphere complZeroToSphere_sphereToComplZero

/-- The complement of a point in a finite-dimensional real inner product space is not
contractible. -/
theorem not_contractibleSpace_compl_zero : ¬ ContractibleSpace ({0}ᶜ : Set E) := by
  intro h
  obtain ⟨p, hp⟩ := id_nullhomotopic ({0}ᶜ : Set E)
  refine not_nullhomotopic_sphereToComplZero (E := E) ⟨p, ?_⟩
  simpa using hp.comp (ContinuousMap.Homotopic.refl sphereToComplZero)

end Brouwer
