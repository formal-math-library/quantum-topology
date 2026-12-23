/-
A periodic map of the 3-sphere with an unknotted circle of fixed points is a rotation.
-/
import Canon.Bridge.Proofs.Knot.ParallelPower
import Canon.Knot.Periodic
import Canon.Lemmas.Knot.Periodic.OrbitManifold
import Canon.Lemmas.Knot.Periodic.PlaneTurn
import Canon.Lemmas.Knot.Periodic.StandardTube
import Canon.Lemmas.Knot.Periodic.TurningTube
import Canon.Lemmas.Manifold.OrientationCover.SimplyConnected
import Canon.Riemannian.SphericalSpaceForm.Proofs

/-!
# Periodic maps about an unknotted circle are rotations

A smooth orientation-preserving map of finite order of the 3-sphere whose fixed points form an
unknotted circle is a rotation of the standard sphere in suitable coordinates.

The orbit space is a simply connected closed 3-manifold, so it is the 3-sphere, and the image of the
circle has a null-homotopic parallel, so it is unknotted.  Hence all maps that turn the discs of a
tube by the same angle have the same orbit map, and they are conjugate.

## Main results

* `Knot.exists_isAxisQuotient_sphere`: the orbit map to the 3-sphere.
* `Knot.exists_rotation_coordinates`: the coordinates in which the map is a rotation.
-/

noncomputable section

open Function Metric Set
open scoped Manifold ContDiff

namespace Knot

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A periodic map of the 3-sphere that turns the discs of a tube with trivial parallel and is free
off the knot has the 3-sphere as its orbit space, with the great circle as the image of the knot. -/
theorem exists_isAxisQuotient_sphere {A : Link (𝓡 3) S3 1} {T : Tube A}
    (hT : T.parallelClass 0 = 1) {g : S3 → S3} {p : ℕ} (hp : 0 < p)
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hper : g^[p] = id)
    (hfree : ∀ x ∉ A.carrier, ∀ i, 0 < i → i < p → g^[i] x ≠ x)
    (hrot : ∀ t w, g (T 0 (t, w)) = T 0 (t, Complex.exp (2 * Real.pi * Complex.I / p) * w)) :
    ∃ P : S3 → S3, IsAxisQuotient T (SphereTube.tube 0) g p P := by
  obtain ⟨N, _, _, _, L, S, P, _, hP, hPs, hPT, h⟩ :=
    exists_orbitManifold T hp hg hper hfree hrot
  have := L.t2Space
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace N :=
    h.simplyConnectedSpace hp hg.continuous hper hfree hrot hP hPs hPT
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨Φ⟩ := (Riemannian.poincare_and_elliptisation_proved N
    Manifold.nonempty_orientation_of_simplyConnectedSpace (L 0 0) inferInstance).2 inferInstance
  have h' := h.comp_diffeomorph Φ (S' := S.mapDiffeo Φ) fun _ _ _ => rfl
  have hS := h'.parallelClass_eq_one hT
  have hS0 : (S.mapDiffeo Φ).IsZeroFramed :=
    (Tube.isZeroFramed_iff_abelianization_of_eq_one _ ((S.mapDiffeo Φ).torusLoop 0 0 1)
      fun s => by simp [Tube.torusLoop]).2 ((congrArg Abelianization.of hS).trans (map_one _))
  obtain ⟨F, hF⟩ := hS0.exists_diffeomorph_standard
    ((S.mapDiffeo Φ).isotopicB_unknot_toSphere_of_parallelClass_zpow_eq_one one_ne_zero
      (by rw [hS, one_zpow]))
  exact ⟨_, h'.comp_diffeomorph F hF⟩

/-- Two periodic maps of the 3-sphere about unknotted circles are conjugate up to powers. -/
theorem exists_conjugate_powers {p : ℕ} (hp : 1 < p) {h₁ h₂ : S3 → S3}
    (hh₁ : ContMDiff (𝓡 3) (𝓡 3) ∞ h₁) (hh₂ : ContMDiff (𝓡 3) (𝓡 3) ∞ h₂)
    (hor₁ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h₁)
    (hor₂ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h₂)
    (hper₁ : h₁^[p] = id) (hper₂ : h₂^[p] = id) (hmin₁ : ∀ k, 0 < k → k < p → h₁^[k] ≠ id)
    (hmin₂ : ∀ k, 0 < k → k < p → h₂^[k] ≠ id) {A₁ A₂ : Link (𝓡 3) S3 1}
    (hA₁ : A₁.IsotopicB unknot.toSphere) (hA₂ : A₂.IsotopicB unknot.toSphere)
    (hfix₁ : A₁.carrier = {x | h₁ x = x}) (hfix₂ : A₂.carrier = {x | h₂ x = x}) :
    ∃ (φ : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (k : ℕ),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ ∧ k.Coprime p ∧
        ∀ x, φ (h₁ x) = h₂^[k] (φ x) := by
  obtain ⟨T₁, j₁, k₁, ho₁, hT₁, hk₁, hback₁, hfree₁, hrot₁⟩ :=
    exists_turningTube hp hh₁ hor₁ hper₁ hmin₁ hA₁ hfix₁
  obtain ⟨T₂, j₂, k₂, ho₂, hT₂, -, -, hfree₂, hrot₂⟩ :=
    exists_turningTube hp hh₂ hor₂ hper₂ hmin₂ hA₂ hfix₂
  have hper : ∀ (f : S3 → S3), f^[p] = id → ∀ j, (f^[j])^[p] = id := fun f hf j => by
    rw [← iterate_mul, mul_comm, iterate_mul, hf, iterate_id]
  have hp0 := zero_lt_one.trans hp
  obtain ⟨P₁, hP₁⟩ := exists_isAxisQuotient_sphere hT₁ hp0 (hh₁.iterate j₁) (hper _ hper₁ j₁)
    hfree₁ hrot₁
  obtain ⟨P₂, hP₂⟩ := exists_isAxisQuotient_sphere hT₂ hp0 (hh₂.iterate j₂) (hper _ hper₂ j₂)
    hfree₂ hrot₂
  obtain ⟨φ, hφ, hφT⟩ := IsAxisQuotient.exists_diffeomorph hp0 hP₁ hP₂ (hh₁.iterate j₁).continuous
    (hh₂.iterate j₂).continuous (hper _ hper₁ j₁) (hper _ hper₂ j₂) hfree₁ hfree₂ hrot₁ hrot₂
  refine ⟨φ, j₂ * k₁, ?_, Nat.Coprime.mul_left ?_ hk₁, fun x => ?_⟩
  · have := Manifold.connectedSpace_sphere 3
    have hat : (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) φ
        (T₁ 0 (0, 0)) := by
      refine Manifold.Orientation.PreservesAt.of_comp_right (ho₁ 0 (0, 0))
        ((ho₂ 0 (0, 0)).congr_of_eventuallyEq ?_) (φ.mdifferentiable (by simp) _)
        ((T₁.contMDiff_self 0).mdifferentiableAt (by simp))
      filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds
        (show ((0 : ℝ), (0 : ℂ)) ∈ Prod.snd ⁻¹' ball (0 : ℂ) 1 by simp)] with x hx
      exact (hφT x.1 x.2 (mem_ball_zero_iff.1 hx).le).symm
    exact fun x => hat.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => φ.isLocalDiffeomorph y) (mem_univ _) (mem_univ x)
  · by_contra hd
    have hpd := Nat.gcd_dvd_right j₂ p
    have hd1 : 1 < j₂.gcd p := lt_of_le_of_ne (Nat.gcd_pos_of_pos_right _ hp0) (Ne.symm hd)
    refine hfree₂ (T₂ 0 (0, 1)) (T₂.mem_complement 0 0 one_ne_zero) (p / j₂.gcd p)
      (Nat.div_pos (Nat.le_of_dvd hp0 hpd) (zero_lt_one.trans hd1)) (Nat.div_lt_self hp0 hd1) ?_
    rw [← iterate_mul, ← Nat.mul_div_assoc _ hpd, mul_comm,
      Nat.mul_div_assoc _ (Nat.gcd_dvd_left j₂ p), iterate_mul, hper₂, iterate_id, id]
  · rw [iterate_mul, ← hback₁]
    exact Semiconj.iterate_right hφ k₁ x

/-- **Periodic maps about an unknotted circle are rotations.**  A smooth orientation-preserving map
of the 3-sphere of exact order `p` whose fixed points form an unknotted circle is, in suitable
oriented coordinates, a rotation by a multiple `2πk/p` of the angle `2π/p`, with `k` prime to `p`.

Route: the orbit space of a power that turns the discs of a tube by `2π/p` is the 3-sphere, by the
Poincaré conjecture, and the image of the circle is unknotted, by the loop theorem; so all such maps
have the same orbit map, and they are conjugate. -/
theorem exists_rotation_coordinates {p : ℕ} (hp : 0 < p) (h : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3)
    (hor : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) h)
    (hper : (⇑h)^[p] = id) (hmin : ∀ k, 0 < k → k < p → (⇑h)^[k] ≠ id) {A : Link (𝓡 3) S3 1}
    (hA : A.IsotopicB unknot.toSphere) (hfix : A.carrier = {x | h x = x}) :
    ∃ (φ : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) (k : ℕ),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ ∧ k.Coprime p ∧
        ∀ x, (φ (h x) : EuclideanSpace ℝ (Fin 4)) = fourTurnBy (2 * Real.pi * k / p) (φ x) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : 1 < p := by
    by_contra hlt
    obtain rfl : p = 1 := by omega
    obtain ⟨T⟩ := Tube.nonempty_sphere A
    exact T.mem_complement 0 0 one_ne_zero (hfix ▸ congrFun hper (T 0 (0, 1)))
  have hcos : ∀ m : ℕ, 0 < m → m < p → Real.cos (m * (2 * Real.pi / p)) ≠ 1 := fun m hm hmp =>
    cos_turn_ne_one hp fun hd => absurd (Nat.le_of_dvd hm hd) (by omega)
  have hmin' : ∀ m, 0 < m → m < p → (⇑(sphereTurn (2 * Real.pi / p)))^[m] ≠ id := by
    intro m hm hmp he
    have h1 := congrFun he (unknot.toSphere 0 0)
    rw [sphereTurn_iterate, id, sphereTurn_eq_self_iff (hcos m hm hmp), mem_carrier_poleCircle_iff,
      Link.coe_unknot_toSphere_apply] at h1
    simpa using h1.1
  obtain ⟨φ, k, hφ, hk, hconj⟩ := exists_conjugate_powers hp1 h.contMDiff
    (sphereTurn (2 * Real.pi / p)).contMDiff hor (preserves_sphereTurn _) hper
    (by rw [sphereTurn_iterate, mul_div_cancel₀ _ hp0]; simpa using sphereTurn_two_pi_mul 1)
    hmin hmin' hA Link.poleCircle_isotopic_unknot_toSphere hfix
    (Set.ext fun x => (sphereTurn_eq_self_iff (by simpa using hcos 1 one_pos hp1)).symm)
  refine ⟨φ, k, hφ, hk, fun x => ?_⟩
  rw [hconj, sphereTurn_iterate, coe_sphereTurn]
  congr 1
  ring

end Knot
