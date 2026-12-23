import Canon.Lemmas.Brouwer.Sphere

/-!
# A hemisphere around a puncture cannot be pushed into its equatorial hyperplane

Let `c` be a unit vector of a finite-dimensional real inner product space `E`, and let `H` be the
half of the sphere of radius `2` about the origin on which `⟪c, u⟫ ≥ 0`.  Its edge, where
`⟪c, u⟫ = 0`, lies in the hyperplane `c^⊥`, and `H` together with the flat disc of radius `2` in
that hyperplane encloses the point `c`.

`Brouwer.not_exists_homotopy_hemisphere_into_hyperplane`: there is no homotopy of the inclusion
of `H` in the complement of the point `c` that keeps the edge in the hyperplane and ends with a
map into the hyperplane.  Folding the unit sphere onto `H` by the reflection in the hyperplane,
and projecting the image of the folded half to the hyperplane, such a homotopy would deform a
sphere around `c` to a map into the hyperplane, in the complement of `c`; a sphere around `c` is
not null-homotopic there (`Brouwer.not_nullhomotopic_of_leftInverse`).

`Brouwer.not_exists_homotopy_hemisphere_into_coordinate_hyperplane` is the same statement in
`ℝ^(n+1)` for the point `(1, 0, …, 0)` and the hyperplane `x₀ = 0`.
-/

open Set Metric
open scoped unitInterval RealInnerProductSpace

namespace Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Replacing the component `⟪c, v⟫` of `v` along a unit vector `c` by its absolute value does not
change the norm. -/
private theorem norm_add_abs_sub_smul {c : E} (hc : ‖c‖ = 1) (v : E) :
    ‖v + (|⟪c, v⟫| - ⟪c, v⟫) • c‖ = ‖v‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_add_sq_real, norm_smul, hc, mul_one, inner_smul_right, real_inner_comm v c,
    Real.norm_eq_abs, sq_abs]
  linear_combination sq_abs ⟪v, c⟫

/-- The component along a unit vector `c` of the vector obtained from `v` by replacing that
component by its absolute value. -/
private theorem inner_add_abs_sub_smul {c : E} (hc : ‖c‖ = 1) (v : E) :
    ⟪c, v + (|⟪c, v⟫| - ⟪c, v⟫) • c⟫ = |⟪c, v⟫| := by
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hc]
  ring

omit [InnerProductSpace ℝ E] in
/-- Two maps into the complement of a point `c` are homotopic as soon as a continuous map into
the complement of `c` restricts to them at the two ends of the interval. -/
private theorem homotopic_of_map {Y : Type*} [TopologicalSpace Y] {c : E}
    (f g : C(Y, {x : E // x ≠ c})) (K : I × Y → E) (hK : Continuous K) (hne : ∀ p, K p ≠ c)
    (h0 : ∀ y, K (0, y) = f y) (h1 : ∀ y, K (1, y) = g y) : f.Homotopic g :=
  ⟨{ toFun := fun p => ⟨K p, hne p⟩
     continuous_toFun := hK.subtype_mk _
     map_zero_left := fun y => Subtype.ext (h0 y)
     map_one_left := fun y => Subtype.ext (h1 y) }⟩

variable [FiniteDimensional ℝ E]

/-- Let `c` be a unit vector of a finite-dimensional real inner product space and `H` the half
`⟪c, u⟫ ≥ 0` of the sphere of radius `2` about the origin.  No homotopy `h` of the inclusion of
`H`, in the complement of the point `c`, keeps the edge `⟪c, u⟫ = 0` of `H` in the hyperplane
orthogonal to `c` and ends with a map into that hyperplane. -/
theorem not_exists_homotopy_hemisphere_into_hyperplane {c : E} (hc : ‖c‖ = 1)
    (h : {u : E // ‖u‖ = 2 ∧ 0 ≤ ⟪c, u⟫} × I → E) (hcont : Continuous h)
    (hne : ∀ p, h p ≠ c) (h0 : ∀ u, h (u, 0) = ↑u) (h1 : ∀ u, ⟪c, h (u, 1)⟫ = 0)
    (hb : ∀ (u : {u : E // ‖u‖ = 2 ∧ 0 ≤ ⟪c, u⟫}) (t : I), ⟪c, (u : E)⟫ = 0 → ⟪c, h (u, t)⟫ = 0) :
    False := by
  have hcc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc, one_pow]
  have hne_of : ∀ x : E, ⟪c, x⟫ ≠ 1 → x ≠ c := fun x hx hxc => hx (hxc ▸ hcc)
  have hnorm : ∀ v : sphere (0 : E) 1, ‖(v : E)‖ = 1 := fun v => mem_sphere_zero_iff_norm.1 v.2
  -- the point of the hemisphere over a point of the unit sphere: fold, then double
  let hemi : sphere (0 : E) 1 → {u : E // ‖u‖ = 2 ∧ 0 ≤ ⟪c, u⟫} := fun v =>
    ⟨(2 : ℝ) • ((v : E) + (|⟪c, (v : E)⟫| - ⟪c, (v : E)⟫) • c), by
      rw [norm_smul, norm_add_abs_sub_smul hc, hnorm]; norm_num, by
      rw [inner_smul_right, inner_add_abs_sub_smul hc]; positivity⟩
  have hhemi : Continuous hemi := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hhemi_inner : ∀ v, ⟪c, (hemi v : E)⟫ = 2 * |⟪c, (v : E)⟫| := fun v => by
    change ⟪c, (2 : ℝ) • ((v : E) + (|⟪c, (v : E)⟫| - ⟪c, (v : E)⟫) • c)⟫ = _
    rw [inner_smul_right, inner_add_abs_sub_smul hc]
  -- the deformation of the unit sphere: the image of the folded half is projected
  let G : sphere (0 : E) 1 × I → E := fun p =>
    if 0 ≤ ⟪c, (p.1 : E)⟫ then h (hemi p.1, p.2)
    else h (hemi p.1, p.2) - ⟪c, h (hemi p.1, p.2)⟫ • c
  have hG : Continuous G := by
    have hh : Continuous fun p : sphere (0 : E) 1 × I => h (hemi p.1, p.2) :=
      hcont.comp ((hhemi.comp continuous_fst).prodMk continuous_snd)
    refine Continuous.if_le hh (hh.sub ((continuous_const.inner hh).smul continuous_const))
      continuous_const (continuous_const.inner (continuous_subtype_val.comp continuous_fst))
      fun p hp => ?_
    have : ⟪c, h (hemi p.1, p.2)⟫ = 0 := hb _ _ (by rw [hhemi_inner, ← hp, abs_zero, mul_zero])
    rw [this, zero_smul, sub_zero]
  have hGne : ∀ p, G p ≠ c := fun p => by
    by_cases hp : 0 ≤ ⟪c, (p.1 : E)⟫
    · simp only [G, if_pos hp]
      exact hne _
    · simp only [G, if_neg hp]
      refine hne_of _ ?_
      rw [inner_sub_right, inner_smul_right, hcc, mul_one, sub_self]
      exact zero_ne_one
  -- the sphere around `c`, with its radial left inverse
  let g : C(sphere (0 : E) 1, {x : E // x ≠ c}) :=
    ⟨fun v => ⟨c + v, fun hv => by
      have hv0 : (v : E) = 0 := by simpa using hv
      have := hnorm v
      rw [hv0, norm_zero] at this
      exact zero_ne_one this⟩, (continuous_const.add continuous_subtype_val).subtype_mk _⟩
  have hsub : Continuous fun x : {x : E // x ≠ c} => (x : E) - c :=
    continuous_subtype_val.sub continuous_const
  have hρ : ∀ x : {x : E // x ≠ c}, ‖(x : E) - c‖⁻¹ • ((x : E) - c) ∈ sphere (0 : E) 1 :=
    fun x => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 x.2))]
  let ρ : C({x : E // x ≠ c}, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖(x : E) - c‖⁻¹ • ((x : E) - c), hρ x⟩,
      ((hsub.norm.inv₀ fun x => norm_ne_zero_iff.2 (sub_ne_zero.2 x.2)).smul hsub).subtype_mk hρ⟩
  have hρg : ∀ v, ρ (g v) = v := fun v => Subtype.ext <| by
    change ‖c + (v : E) - c‖⁻¹ • (c + (v : E) - c) = v
    rw [add_sub_cancel_left, hnorm, inv_one, one_smul]
  -- the two ends of the deformation
  let f₀ : C(sphere (0 : E) 1, {x : E // x ≠ c}) :=
    ⟨fun v => ⟨G (v, 0), hGne _⟩,
      (hG.comp (continuous_id.prodMk continuous_const)).subtype_mk fun v => hGne (v, 0)⟩
  let f₁ : C(sphere (0 : E) 1, {x : E // x ≠ c}) :=
    ⟨fun v => ⟨G (v, 1), hGne _⟩,
      (hG.comp (continuous_id.prodMk continuous_const)).subtype_mk fun v => hGne (v, 1)⟩
  have h01 : f₀.Homotopic f₁ :=
    homotopic_of_map f₀ f₁ (fun p => G (p.2, p.1)) (hG.comp (continuous_snd.prodMk continuous_fst))
      (fun p => hGne _) (fun _ => rfl) (fun _ => rfl)
  -- the sphere around `c` is joined to the start of the deformation by segments
  have hg0 : g.Homotopic f₀ := by
    refine homotopic_of_map g f₀
      (fun p => (1 - (p.1 : ℝ)) • (c + (p.2 : E)) + (p.1 : ℝ) • G (p.2, 0)) ?_ ?_ ?_ ?_
    · have hG0 : Continuous fun p : I × sphere (0 : E) 1 => G (p.2, 0) :=
        hG.comp (continuous_snd.prodMk continuous_const)
      fun_prop
    · rintro ⟨s, v⟩ heq
      have hs0 : 0 ≤ (s : ℝ) := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      by_cases hp : 0 ≤ ⟪c, (v : E)⟫
      · have hGv : G (v, 0) = (2 : ℝ) • (v : E) := by
          simp only [G, if_pos hp]
          rw [h0]
          change (2 : ℝ) • ((v : E) + (|⟪c, (v : E)⟫| - ⟪c, (v : E)⟫) • c) = _
          rw [abs_of_nonneg hp, sub_self, zero_smul, add_zero]
        have hv : (1 + (s : ℝ)) • (v : E) = (s : ℝ) • c := by
          simp only [hGv] at heq
          linear_combination (norm := module) heq
        have := congrArg norm hv
        rw [norm_smul, norm_smul, hnorm, hc, Real.norm_of_nonneg hs0,
          Real.norm_of_nonneg (by linarith)] at this
        linarith
      · have hGv : ⟪c, G (v, 0)⟫ = 0 := by
          simp only [G, if_neg hp]
          rw [inner_sub_right, inner_smul_right, hcc, mul_one, sub_self]
        have := congrArg (fun x => ⟪c, x⟫) heq
        simp only [inner_add_right, inner_smul_right, hGv, hcc] at this
        have hs : (s : ℝ) = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 (not_le.1 hp).le)]
        rw [hs] at this
        exact hp (by linarith)
    · intro v
      simp [g]
    · intro v
      simp [f₀]
  -- the end of the deformation lies in the hyperplane and is joined to a constant by segments
  have hG1 : ∀ v, ⟪c, G (v, 1)⟫ = 0 := fun v => by
    by_cases hp : 0 ≤ ⟪c, (v : E)⟫
    · simp only [G, if_pos hp]
      exact h1 _
    · simp only [G, if_neg hp]
      rw [inner_sub_right, inner_smul_right, hcc, mul_one, sub_self]
  have hc0 : (0 : E) ≠ c := fun h => by
    rw [← h, norm_zero] at hc
    exact zero_ne_one hc
  have h1c : f₁.Homotopic (ContinuousMap.const _ ⟨0, hc0⟩) := by
    refine homotopic_of_map f₁ _ (fun p => (1 - (p.1 : ℝ)) • G (p.2, 1)) ?_ ?_ ?_ ?_
    · have hG1' : Continuous fun p : I × sphere (0 : E) 1 => G (p.2, 1) :=
        hG.comp (continuous_snd.prodMk continuous_const)
      fun_prop
    · rintro ⟨s, v⟩
      refine hne_of _ ?_
      rw [inner_smul_right, hG1, mul_zero]
      exact zero_ne_one
    · intro v
      simp [f₁]
    · intro v
      simp
  exact not_nullhomotopic_of_leftInverse g ρ hρg ⟨_, (hg0.trans h01).trans h1c⟩

/-- Let `H` be the half `u₀ ≥ 0` of the sphere of radius `2` about the origin of `ℝ^(n+1)`.  No
homotopy `h` of the inclusion of `H`, in the complement of the point `(1, 0, …, 0)`, keeps the
edge `u₀ = 0` of `H` in the hyperplane `x₀ = 0` and ends with a map into that hyperplane. -/
theorem not_exists_homotopy_hemisphere_into_coordinate_hyperplane {n : ℕ}
    (h : {u : EuclideanSpace ℝ (Fin (n + 1)) // ‖u‖ = 2 ∧ 0 ≤ u 0} × I →
      EuclideanSpace ℝ (Fin (n + 1)))
    (hcont : Continuous h) (hne : ∀ p, h p ≠ EuclideanSpace.single 0 1)
    (h0 : ∀ u, h (u, 0) = ↑u) (h1 : ∀ u, h (u, 1) 0 = 0)
    (hb : ∀ (u : {u : EuclideanSpace ℝ (Fin (n + 1)) // ‖u‖ = 2 ∧ 0 ≤ u 0}) (t : I),
      (u : EuclideanSpace ℝ (Fin (n + 1))) 0 = 0 → h (u, t) 0 = 0) : False := by
  have hin : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))), x⟫ = x 0 := fun x => by
    simp [EuclideanSpace.inner_single_left]
  have hc : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  let j : {u : EuclideanSpace ℝ (Fin (n + 1)) //
        ‖u‖ = 2 ∧ 0 ≤ ⟪(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))), u⟫} →
      {u : EuclideanSpace ℝ (Fin (n + 1)) // ‖u‖ = 2 ∧ 0 ≤ u 0} :=
    fun u => ⟨u, u.2.1, (hin u).symm ▸ u.2.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  refine not_exists_homotopy_hemisphere_into_hyperplane hc (fun p => h (j p.1, p.2))
    (hcont.comp ((hj.comp continuous_fst).prodMk continuous_snd)) (fun p => hne _)
    (fun u => h0 (j u)) (fun u => ?_) (fun u t hu => ?_)
  · rw [hin]
    exact h1 _
  · rw [hin] at hu ⊢
    exact hb _ _ hu

end Brouwer
