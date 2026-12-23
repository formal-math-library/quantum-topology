/-
The ECH index of the plane of the hyperboloid form.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Orbit
import Canon.Lemmas.EmbeddedContact.Hyperboloid.RadialField
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Reparam

/-!
# The ECH index of the plane

In a frame that winds `j` times the `d`-fold plane has `c = j + 1`, `Q = j` and covers of index
`-2 j k`, so that its index `d (j + 1) + d² j - j d (d + 1)` is `d` in every frame and
parametrisation.

## Main results

* `EmbeddedContact.Hyperboloid.hasECHIndex_plane_iff`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- The field that winds once round the orbit: the radial field rotated by the angle. -/
def windingField (p : Space3) : Space3 :=
  p 0 • radialField p + p 1 • turn p (radialField p)

theorem form_windingField (p : Space3) : form p (fun _ => windingField p) = 0 := by
  have h1 := form_radialField p
  have h2 := form_turn p (radialField p)
  rw [form_eq] at h1 h2 ⊢
  simp [windingField]
  linear_combination p 0 * h1 + p 1 * h2

theorem contDiff_windingField : ContDiff ℝ ∞ windingField :=
  ((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff.smul contDiff_radialField).add
    ((EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff.smul
      (contDiff_turn_field contDiff_radialField))

theorem windingField_circle (a : ℝ) :
    windingField (circle a) = encode a (Complex.exp (a * Complex.I)) := by
  have e : radialField (circle a) = encode a 1 := by
    rw [radialField_of_two (by simp [circle])]
    ext i
    fin_cases i <;> simp [circle, encode, frameVector]
  rw [windingField, e, turn_encode]
  ext i
  fin_cases i <;> simp [circle, encode, frameVector, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem windingField_ne_zero (a : ℝ) : windingField (circle a) ≠ 0 := fun h => by
  have h0 := congrArg (fun v : Space3 => v 0) h
  have h1 := congrArg (fun v : Space3 => v 1) h
  have h2 := congrArg (fun v : Space3 => v 2) h
  simp [windingField_circle, encode, frameVector, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h0 h1 h2
  nlinarith [Real.cos_sq_add_sin_sq a]

theorem exists_circle_eq {p : Space3} (hp : radiusSq p = 1) (h2 : p 2 = 0) :
    ∃ a, circle a = p := by
  have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    rw [← hp, radiusSq]
    ring
  refine ⟨Complex.arg ⟨p 0, p 1⟩, ?_⟩
  have h0 := Complex.norm_mul_cos_arg (⟨p 0, p 1⟩ : ℂ)
  have h1 := Complex.norm_mul_sin_arg (⟨p 0, p 1⟩ : ℂ)
  rw [hn, one_mul] at h0 h1
  ext i
  fin_cases i
  · simpa [circle] using h0
  · simpa [circle] using h1
  · simp [circle, h2]

theorem isWinding_windingField : IsWinding windingField 1 :=
  (ContinuousLog.hasLogOn_const one_ne_zero _).congr fun z hz => by
    have hn : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz, one_pow]
    have hz0 : z ≠ 0 := fun h => by simp [h] at hn
    have e : Complex.exp (Complex.arg z * Complex.I) = z := by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, mem_sphere_zero_iff_norm.1 hz]
      simp
    have ec : coord windingField z = z := by
      have hw : windingField (point z) = encode (Complex.arg z) z := by
        rw [← e, point_exp, windingField_circle]
        simp [e]
      have hre : Real.cos (Complex.arg z) = z.re := by
        rw [← Complex.exp_ofReal_mul_I_re, e]
      have him : Real.sin (Complex.arg z) = z.im := by
        rw [← Complex.exp_ofReal_mul_I_im, e]
      rw [Complex.normSq_apply] at hn
      apply Complex.ext <;> simp [coord, hw, encode, frameVector, hre, him]
      linear_combination z.re * hn
    rw [ec, zpow_neg_one, mul_inv_cancel₀ hz0]

/-- In the frame that winds once the `k`-fold cover has index `-2 k`. -/
theorem hasOrbitIndex_windingField_iff {k : ℕ} (hk : 0 < k) (n : ℤ) :
    HasOrbitIndex form structureMap windingField (range circle) k n ↔ n = -(2 * k) := by
  refine (hasOrbitIndex_circle_iff contDiff_windingField form_windingField (fun p hp h2 => ?_)
    isWinding_windingField hk n).trans (by rw [mul_one])
  obtain ⟨a, rfl⟩ := exists_circle_eq hp h2
  exact windingField_ne_zero a

theorem image_plane : plane.image = range planeFun := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, coe_mem_interior w, rfl⟩

/-- The covers of the orbit add up to `-j d (d + 1)`. -/
theorem sum_cover (j : ℤ) (d : ℕ) :
    ∑ k ∈ Finset.Icc 1 d, -(2 * j * (k : ℤ)) = -(j * d * (d + 1)) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- A curve of the current has only positive ends. -/
theorem forall_positive_end {u : Parametrisation Space3} {P N : Set Space3 →₀ ℕ}
    (h : u.HasEnds form P N) (hN : N = 0) :
    ∀ p ∈ u.punctures, ∃ C m, u.IsEnd form p 1 C m := by
  classical
  obtain ⟨σ, C, k, hend, -, hm⟩ := h
  intro p hp
  refine ⟨C p, k p, ?_⟩
  rcases Int.units_eq_one_or (σ p) with e | e
  · exact e ▸ hend p hp
  · exfalso
    have h0 := congrArg (fun f : Set Space3 →₀ ℕ => f (C p)) (hN ▸ hm).symm
    simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_eq_zero_iff,
      Finset.mem_filter] at h0
    have := h0 p ⟨hp, e⟩
    simp [(hend p hp).1.ne'] at this

/-- **The `d`-fold plane has ECH index `d` and no other.** -/
theorem hasECHIndex_plane_iff {d : ℕ} (hd : d ≠ 0) (I : ℤ) :
    HasECHIndex form structureMap (Finsupp.single (range circle) d) 0
      (Finsupp.single (range planeFun) d) I ↔ I = d := by
  classical
  set 𝒞 : Set (ℝ × Space3) →₀ ℕ := Finsupp.single (range planeFun) d
  have hsupp : 𝒞.support = {range planeFun} := Finsupp.support_single _ hd
  have hmem : range planeFun ∈ 𝒞.support := by simp [hsupp]
  let i₀ : ↥𝒞.support := ⟨range planeFun, hmem⟩
  have huniq : ∀ i : ↥𝒞.support, i = i₀ := fun i =>
    Subtype.ext (Finset.mem_singleton.1 (hsupp ▸ i.2))
  have hval : ∀ i : ↥𝒞.support, 𝒞 (i : Set (ℝ × Space3)) = d := fun i => by
    rw [huniq i]
    exact Finsupp.single_eq_same
  have hsum : ∀ {A : Type} [AddCommMonoid A] (f : ↥𝒞.support → A), ∑ i, f i = f i₀ := fun f =>
    Fintype.sum_eq_single i₀ fun i hi => absurd (huniq i) hi
  have hindex : ∀ c q (n : Set Space3 → ℕ → ℤ),
      indexValue (fun i : ↥𝒞.support => 𝒞 (i : Set (ℝ × Space3))) c q n
        (Finsupp.single (range circle) d) 0 =
      d * c i₀ + d * d * q i₀ i₀ + ∑ k ∈ Finset.Icc 1 d, n (range circle) k := fun c q n => by
    simp only [indexValue, coverSum, hsum, hval, Finsupp.support_single _ hd,
      Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.support_zero, Finset.sum_empty,
      sub_zero]
  constructor
  · rintro ⟨-, ψ, hψ, hker, u, ⟨hcurve, himage, P, N, hends, -, hN⟩, c, q, n, hc, hq, hn, rfl⟩
    have hψd : ContDiff ℝ ∞ ψ := contMDiff_iff_contDiff.1 fun p => by
      have h2 := (Bundle.contMDiffAt_totalSpace.1 (hψ p)).2
      simpa [tangentBundleCore_coordChange_model_space] using h2
    have hcov : ∀ k ∈ Finset.Icc 1 d, HasOrbitIndex form structureMap ψ (range circle) k
        (n (range circle) k) := fun k hk =>
      hn _ (by simp [Finsupp.support_single _ hd]) k (by simpa using hk)
    have hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → ψ p ≠ 0 := fun p hp h2 => by
      obtain ⟨a, ha⟩ := exists_circle_eq hp h2
      exact ((hcov 1 (by simp; omega)).2.1 p ⟨a, ha⟩).2
    obtain ⟨j, hj⟩ := exists_isWinding hψd.continuous hker hne
    have hN0 : N i₀ = 0 := by
      rw [hsum, hval] at hN
      exact (smul_eq_zero.1 hN.symm).resolve_left hd
    have hpos := forall_positive_end (hends i₀) hN0
    have him : (u i₀).image = range planeFun := himage i₀
    have hc' : c i₀ = j + 1 := eq_of_hasRelativeChernNumber hψd.continuous hker hne hj
      (hasRelativeChernNumber_plane_of_curve hψd hker hne (hcurve i₀) him hpos (hc i₀))
    have hq' : q i₀ i₀ = j := eq_of_hasRelativeIntersection hψd.continuous hker hne hj
      (hasRelativeIntersection_plane_of_curve hψd hker hne (hcurve i₀) him hpos (hq i₀ i₀))
    rw [hindex, hc', hq', Finset.sum_congr rfl fun k hk =>
      (hasOrbitIndex_circle_iff hψd hker hne hj (Finset.mem_Icc.1 hk).1 _).1 (hcov k hk),
      sum_cover]
    ring
  · rintro rfl
    refine ⟨isCompatibleStructure_structureMap, radialField,
      DiscPlane.contMDiff_section contDiff_radialField, form_radialField, fun _ => plane,
      ⟨fun _ => isCurve_plane, fun k => ?_, fun _ => Finsupp.single (range circle) 1, 0,
        fun _ => hasEnds_plane, ?_, ?_⟩, fun _ => 1, fun _ _ => 0, fun _ _ => 0,
      fun _ => hasRelativeChernNumber_radialField, fun _ _ => hasRelativeIntersection_radialField,
      fun C hC k hk => ?_, ?_⟩
    · rw [huniq k]
      exact image_plane
    · rw [hsum, hval]
      simp
    · simp
    · obtain rfl : C = range circle := by simpa [Finsupp.support_single _ hd] using hC
      exact (hasOrbitIndex_circle_iff contDiff_radialField form_radialField
        (fun _ hu h => radialField_ne_zero hu h) isWinding_radialField
        (Finset.mem_Icc.1 hk).1 0).2 (by ring)
    · rw [hindex]
      simp

end EmbeddedContact.Hyperboloid

end
