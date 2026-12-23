/-
Links and the spheres that meet them in two points, in a standard picture.
-/
import Canon.Lemmas.Checks.PrimeLink.Proofs.Round
import Canon.Lemmas.Links3.Proofs.Knot.DecomposingSphere.Picture
import Canon.Lemmas.Knot.SumPrinciple.CrossesAtSphere
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlongExists
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Intersection

/-!
# Two crossings

A link of the 3-sphere and a smoothly embedded sphere that meets it transversally in exactly two
points are carried by a diffeomorphism to a standard picture: the sphere becomes the closure of the
plane `x = 0`, one component crosses it twice, along the unit circle, and the other components miss
it.  This is the position in which `Knot.Link.IsConnectedSum` describes a connected sum.

## Main results

* `MeetsTwice`: a sphere that meets a link transversally in exactly two points.
* `transverse_iff`: transversality, read off in one coordinate.
* `exists_picture`: the standard picture.
-/

open Set Metric Function
open scoped Manifold ContDiff RealInnerProductSpace

namespace Checks.PrimeLink

open Knot Knot.Link Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
private local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

variable {n : ℕ}

/-- The coordinate functions of the 3-sphere, carried along by a diffeomorphism, are smooth. -/
theorem contMDiff_coord_symm (Q : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (j : Fin 4) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (Q.symm y : E4) j :=
  (EuclideanSpace.proj j : E4 →L[ℝ] ℝ).contDiff.contMDiff.comp
    (contMDiff_coe_sphere.comp Q.symm.contMDiff)

/-- A coordinate function of the 3-sphere, carried along by a diffeomorphism, has no critical point
on its zero set. -/
theorem exists_mfderiv_coord_ne_zero (Q : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (j : Fin 4) {z : S3}
    (hz : (Q.symm z : E4) j = 0) :
    ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Q.symm y : E4) j) z v ≠ 0 := by
  obtain ⟨y, rfl⟩ : ∃ y, Q y = z := ⟨Q.symm z, Q.apply_symm_apply z⟩
  rw [Q.symm_apply_apply] at hz
  have hj : ⟪(y : E4), EuclideanSpace.single j 1⟫ = 0 := by
    rw [EuclideanSpace.inner_single_right, hz]
    simp
  obtain ⟨w, hw⟩ : ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) y w =
      EuclideanSpace.single j 1 :=
    (range_mvfderiv_subtypeVal (n := 3) y).ge
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hj)
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) y :=
    (contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiable (by simp) y
  let ℓ : E4 →L[ℝ] ℝ := EuclideanSpace.proj j
  have h1 := mfderiv_comp y ((contMDiff_coord_symm Q j).mdifferentiable (by simp) (Q y))
    (Q.contMDiff.mdifferentiable (by simp) y)
  have h2 := mfderiv_comp y ℓ.differentiableAt.mdifferentiableAt hc
  rw [show (fun z => (Q.symm z : E4) j) ∘ Q = ℓ ∘ (Subtype.val : S3 → E4) from
    funext fun x => by simp [ℓ], h2, mfderiv_eq_fderiv, ℓ.fderiv] at h1
  refine ⟨mfderiv (𝓡 3) (𝓡 3) Q y w, fun h => ?_⟩
  have h3 : ℓ (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) y w) = 0 :=
    (DFunLike.congr_fun h1 w).trans h
  rw [hw] at h3
  simp [ℓ] at h3

/-- The tangent spaces of a sphere that a diffeomorphism makes of a coordinate sphere. -/
theorem range_mfderiv_eq_ker {Q : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {j : Fin 4} {ι : S2 → S3}
    (hι : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι) (hQ : Q '' {x | (x : E4) j = 0} = range ι) (p : S2) :
    (show E3 →L[ℝ] ℝ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Q.symm y : E4) j) (ι p)).ker =
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 from mfderiv (𝓡 2) (𝓡 3) ι p).range := by
  have h0 (p) : (Q.symm (ι p) : E4) j = 0 := by
    obtain ⟨x, hx, h⟩ := hQ.symm.subset (mem_range_self p)
    rw [← h, Q.symm_apply_apply]
    exact hx
  obtain ⟨v, hv⟩ := exists_mfderiv_coord_ne_zero Q j (h0 p)
  have h1 := mfderiv_comp p ((contMDiff_coord_symm Q j).mdifferentiable (by simp) (ι p))
    (hι.contMDiff.mdifferentiable (by simp) p)
  rw [show (fun z => (Q.symm z : E4) j) ∘ ι = fun _ => 0 from funext h0, mfderiv_const] at h1
  set G := (show E3 →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Q.symm y : E4) j) (ι p))
  set T := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 from mfderiv (𝓡 2) (𝓡 3) ι p)
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact (DFunLike.congr_fun h1 u).symm
  · have hT : Injective T := hι.isImmersion.injective_mfderiv (by simp) p
    have hG : Surjective (G : E3 →ₗ[ℝ] ℝ) :=
      LinearMap.surjective fun h => hv (DFunLike.congr_fun h v)
    have h2 := (G : E3 →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hG, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin]
      at h2
    refine (LinearMap.finrank_range_of_inj (f := (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E3)) hT).trans
      ?_
    rw [finrank_euclideanSpace_fin]
    exact (Nat.add_left_cancel h2 : _ = 2).symm

/-- **Transversality in a coordinate.**  A curve is transverse to a sphere that a diffeomorphism
makes of a coordinate sphere if and only if the coordinate, carried along, has nonzero derivative at
every parameter where the curve meets the sphere. -/
theorem transverse_iff {Q : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {j : Fin 4} {ι : S2 → S3}
    (hι : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι) (hQ : Q '' {x | (x : E4) j = 0} = range ι)
    {c : ℝ → S3} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) :
    Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) ι c ↔
      ∀ t, c t ∈ range ι → deriv (fun s => (Q.symm (c s) : E4) j) t ≠ 0 := by
  have key (p : S2) (t : ℝ) (h : ι p = c t) : Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) ι c p t) ↔
      deriv (fun s => (Q.symm (c s) : E4) j) t ≠ 0 := by
    have hker := range_mfderiv_eq_ker hι hQ p
    obtain ⟨v, hv⟩ := exists_mfderiv_coord_ne_zero Q j (z := ι p) (by
      obtain ⟨x, hx, h⟩ := hQ.symm.subset (mem_range_self p)
      rw [← h, Q.symm_apply_apply]
      exact hx)
    have h1 := mfderiv_comp t ((contMDiff_coord_symm Q j).mdifferentiable (by simp) (c t))
      (hc.mdifferentiable (by simp) t)
    let G : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Q.symm y : E4) j) (ι p)
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 := mfderiv (𝓡 2) (𝓡 3) ι p
    let C : ℝ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t
    have hG (z : S3) (hz : ι p = z) : (show E3 →L[ℝ] ℝ from
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (Q.symm y : E4) j) z) = G := by
      subst hz
      rfl
    have h2 : deriv (fun s => (Q.symm (c s) : E4) j) t = G (C 1) := by
      rw [← hG _ h]
      rw [mfderiv_eq_fderiv] at h1
      exact DFunLike.congr_fun h1 (1 : ℝ)
    have hT (u) : G (T u) = 0 := hker.ge ⟨u, rfl⟩
    have hs (u : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
        sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) ι c p t (u, s) = T u + s • C 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
      rfl
    rw [h2]
    refine ⟨fun h3 h4 => ?_, fun h3 w => ?_⟩
    · obtain ⟨⟨u, s⟩, rfl⟩ := h3 v
      refine hv ?_
      change G (sumDeriv (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) ι c p t (u, s)) = 0
      rw [hs, map_add, map_smul, hT, h4, smul_zero, add_zero]
    · obtain ⟨u, hu⟩ : w - (G w / G (C 1)) • C 1 ∈ T.range := hker.le (by
        change G _ = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ h3, sub_self])
      exact ⟨(u, G w / G (C 1)), by rw [hs]; exact eq_sub_iff_add_eq.1 hu⟩
  exact ⟨fun h t ⟨p, hp⟩ => (key p t hp).1 (h p t hp), fun h p t hp => (key p t hp).2 (h t ⟨p, hp⟩)⟩

/-- The sphere `ι` meets the link `L` transversally in exactly two points. -/
def MeetsTwice (ι : S2 → S3) (L : Link (𝓡 3) S3 n) : Prop :=
  (range ι ∩ L.carrier).ncard = 2 ∧ ∀ i, Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) ι (L i)

/-- The copy of the unit sphere in the 3-sphere. -/
theorem stereoInv_image_sphere :
    stereoInv '' sphere (0 : E3) 1 = {x : S3 | (x : E4) 3 = 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := stereoInv_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hx)
    simp [this]
  · intro hy
    have hp : y ≠ spherePole := fun h => by
      rw [h] at hy
      simp [spherePole] at hy
    rcases eq_spherePole_or_exists_stereoInv y with h | ⟨x, rfl⟩
    · exact absurd h hp
    · refine ⟨x, ?_, rfl⟩
      have h1 : (stereoInv x : E4) 3 = 0 := hy
      rw [stereoInv_apply] at h1
      have h2 : (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) = 0 := by simpa using h1
      rw [div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero] at h2
      rw [mem_sphere_zero_iff_norm]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 h2

/-- A curve of `ℝ³` that is transverse to the unit sphere in the 3-sphere crosses it. -/
theorem crossesAt_of_deriv_ne_zero {c : ℝ → E3} (hc : ContDiff ℝ ∞ c) {t : ℝ}
    (ht : c t ∈ sphere (0 : E3) 1) (h : deriv (fun s => (stereoInv (c s) : E4) 3) t ≠ 0) :
    CrossesAt (sphere (0 : E3) 1) c t := by
  refine crossesAt_sphere one_pos ht fun h0 => h ?_
  have h1 := (hc.differentiable (by simp) t).hasDerivAt.norm_sq
  rw [sub_zero, real_inner_comm] at h0
  rw [h0, mul_zero] at h1
  have h2 := (h1.sub_const 1).div (h1.add_const 1) (by positivity)
  rw [zero_mul, mul_zero, sub_zero, zero_div] at h2
  refine (h2.congr_of_eventuallyEq (.of_forall fun s => ?_)).deriv
  simp [stereoInv_apply]

/-- **The component that is cut.**  A link of `ℝ³` that crosses the unit sphere in exactly two
points crosses it with one component only. -/
theorem exists_cut {k : Link (𝓡 3) E3 n} (h2 : (sphere (0 : E3) 1 ∩ k.carrier).ncard = 2)
    (hc : ∀ i t, k i t ∈ sphere (0 : E3) 1 → CrossesAt (sphere (0 : E3) 1) (k i) t) :
    ∃ (i : Fin n) (a b : ℝ), a < b ∧ b < a + 2 * Real.pi ∧ k i a ∈ sphere (0 : E3) 1 ∧
      k i b ∈ sphere (0 : E3) 1 ∧ ∀ j t, k j t ∈ sphere (0 : E3) 1 →
        j = i ∧ ∃ m : ℤ, t = a + m * (2 * Real.pi) ∨ t = b + m * (2 * Real.pi) := by
  have hπ := Real.pi_pos
  obtain ⟨x, y, hxy, hs⟩ := ncard_eq_two.1 h2
  obtain ⟨hx, hx'⟩ : x ∈ sphere (0 : E3) 1 ∩ k.carrier := hs.symm.subset (mem_insert _ _)
  obtain ⟨hy, hy'⟩ : y ∈ sphere (0 : E3) 1 ∩ k.carrier :=
    hs.symm.subset (mem_insert_of_mem _ rfl)
  obtain ⟨_, ⟨i, rfl⟩, a, rfl⟩ := hx'
  obtain ⟨_, ⟨i', rfl⟩, b₀, rfl⟩ := hy'
  have hz (m : ℤ) (h1 : -(2 * Real.pi) < m * (2 * Real.pi)) (h2 : m * (2 * Real.pi) < 2 * Real.pi) :
      m = 0 := by
    have h3 : (-1 : ℝ) < m := by nlinarith
    have h4 : (m : ℝ) < 1 := by nlinarith
    have h5 : (-1 : ℤ) < m := by exact_mod_cast h3
    have h6 : m < 1 := by exact_mod_cast h4
    omega
  have hmem (j t) (h : k j t ∈ sphere (0 : E3) 1) : k j t = k i a ∨ k j t = k i' b₀ :=
    hs.subset ⟨h, mem_iUnion.2 ⟨j, t, rfl⟩⟩
  obtain rfl : i' = i := by
    by_contra hi
    have h1 (t) (h : k i t ∈ sphere (0 : E3) 1) : ∃ m : ℤ, t - a = m * (2 * Real.pi) := by
      rcases hmem i t h with h | h
      · exact (k.injective h).2
      · exact absurd (k.injective h).1.symm hi
    refine isSmoothSphere_unitSphere.isPresentedSphere.false_of_crossesAt (hc i a hx)
      (u := a - Real.pi) (w := a + Real.pi) (by linarith) (by linarith)
      (k.contDiff i).continuous.continuousOn (fun t ht h => ?_) (Z := {k i (a - Real.pi)})
      isPreconnected_singleton (disjoint_singleton_left.2 fun h => ?_) rfl ?_
    · obtain ⟨m, hm⟩ := h1 t h
      rw [hz m (by linarith [ht.1]) (by linarith [ht.2])] at hm
      simpa [sub_eq_zero] using hm
    · obtain ⟨m, hm⟩ := h1 _ h
      rw [hz m (by linarith) (by linarith)] at hm
      simp at hm
    · rw [mem_singleton_iff, ← k.periodic i (a - Real.pi)]
      congr 1
      ring
  obtain ⟨ha, hb⟩ := toIcoMod_mem_Ico Real.two_pi_pos a b₀
  have hb₀ : k i' (toIcoMod Real.two_pi_pos a b₀) = k i' b₀ := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    exact (k.periodic i').sub_int_mul_eq _
  generalize toIcoMod Real.two_pi_pos a b₀ = b at *
  rw [← hb₀] at hxy hmem hy
  refine ⟨i', a, b, ha.lt_of_ne fun h => hxy (by rw [h]), hb, hx, hy, fun j t h => ?_⟩
  rcases hmem j t h with h | h
  · obtain ⟨h1, m, hm⟩ := k.injective h
    exact ⟨h1, m, .inl (by linarith)⟩
  · obtain ⟨h1, m, hm⟩ := k.injective h
    exact ⟨h1, m, .inr (by linarith)⟩

/-- **The picture.**  A link and a smoothly embedded sphere which meets it transversally in exactly
two points are the image under a diffeomorphism of a link of `ℝ³` and the plane `x = 0`, which one
component of the link crosses twice, along the unit circle, and which the other components miss. -/
theorem exists_picture {ι : S2 → S3} (hι : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι)
    {L : Link (𝓡 3) S3 n} (h : MeetsTwice ι L) :
    ∃ (k : Link (𝓡 3) E3 n) (i : Fin n) (R : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3), L.IsotopicB k.toSphere ∧
      R '' {x | (x : E4) 0 = 0} = range ι ∧ (∀ x, R x ∈ L.carrier ↔ x ∈ k.toSphere.carrier) ∧
      (∃ η > 0, ∀ t, |Real.cos t| < η → k i t = unknotCurve t) ∧
      (∀ t, Real.cos t < 0 → k i t 0 < 0) ∧ (∀ t, 0 < Real.cos t → 0 < k i t 0) ∧
      ∀ j, j ≠ i → (∀ t, k j t 0 < 0) ∨ ∀ t, 0 < k j t 0 := by
  obtain ⟨k₀, Q, hiso, hQk, hQS⟩ := exists_round hι L
  have hQS' := hQS
  rw [stereoInv_image_sphere] at hQS'
  have hQi : Injective Q := Q.injective
  obtain rfl : k₀.toSphere.mapDiffeo Q = L := Link.ext hQk
  have hmem (i t) : k₀ i t ∈ sphere (0 : E3) 1 ↔ Q (stereoInv (k₀ i t)) ∈ range ι := by
    rw [← hQS, hQi.mem_set_image, stereoInv_injective.mem_set_image]
  have hcross (i t) (ht : k₀ i t ∈ sphere (0 : E3) 1) :
      CrossesAt (sphere (0 : E3) 1) (k₀ i) t := by
    refine crossesAt_of_deriv_ne_zero (k₀.contDiff i) ht ?_
    have h1 := (transverse_iff hι hQS' (Link.contMDiff _ i)).1 (h.2 i) t ((hmem i t).1 ht)
    simpa only [mapDiffeo_apply, toSphere_apply, Q.symm_apply_apply] using h1
  have hcard : (sphere (0 : E3) 1 ∩ k₀.carrier).ncard = 2 := by
    rw [← h.1, carrier_mapDiffeo, carrier_toSphere, ← hQS, ← image_inter hQi,
      ← image_inter stereoInv_injective, ncard_image_of_injective _ hQi,
      ncard_image_of_injective _ stereoInv_injective]
  obtain ⟨i, a, b, hab, hba, ha, hb, hmem'⟩ := exists_cut hcard hcross
  have hS := isSmoothSphere_unitSphere
  obtain ⟨φ, j', κ₁, κ₂, τ, hφ, hj', hτ, -⟩ := exists_witness_of_crossesAt hS isOpen_univ
    (by rw [inter_univ]; exact hS.isConnected.isPreconnected) (j := k₀.component i) hab hba
    (fun t ht => (hmem' i t ht).2) (mem_univ _) (mem_univ _) (hcross i a ha) (hcross i b hb)
  obtain ⟨k₁, hk₁⟩ := Published3.Links.DecomposingSphere.exists_isPicture hS.isPresentedSphere hτ
  obtain ⟨k₂, ⟨hneg, hpos, P, hP, hPS, hPk⟩, η, hη, hcirc⟩ := hk₁.exists_circle hτ
  -- the whole link, carried back
  let ψ (m : Fin n) : ℝ → ℝ := if m = i then φ else id
  let k' := k₀.reparam ψ (fun m => by by_cases h : m = i <;> simp [ψ, h, hφ.contDiff, contDiff_id])
    (fun m t => by by_cases h : m = i <;> simp [ψ, h, hφ.deriv_pos])
    fun m t => by by_cases h : m = i <;> simp [ψ, h, hφ.add_two_pi]
  have hk'i (t) : stereoInv (k' i t) = P (stereoInv (k₂ 0 t)) := by
    rw [hPk, hj']
    simp [k', ψ]
  have hk'j (j) (hj : j ≠ i) (t) : k' j t = k₀ j t := by simp [k', ψ, hj]
  have hoff (j) (hj : j ≠ i) (t) : (P.symm (stereoInv (k' j t)) : E4) 0 ≠ 0 := fun h0 => by
    have h1 := hPS.subset (mem_image_of_mem P h0)
    rw [P.apply_symm_apply, stereoInv_injective.mem_set_image, hk'j j hj] at h1
    exact hj (hmem' j t h1).1
  obtain ⟨k, hk, -⟩ := (k'.toSphere.mapDiffeo P.symm).exists_toSphere_eq fun j t h0 => by
    by_cases hj : j = i
    · subst hj
      refine stereoInv_ne_spherePole (k₂ 0 t) (Eq.trans ?_ h0)
      rw [mapDiffeo_apply, toSphere_apply, hk'i, P.symm_apply_apply]
    · refine hoff j hj t ?_
      rw [show P.symm (stereoInv (k' j t)) = spherePole from h0]
      simp [spherePole]
  have hkk (j t) : stereoInv (k j t) = P.symm (stereoInv (k' j t)) :=
    congrArg (fun l => l j t) hk
  have hki (t) : k i t = k₂ 0 t := stereoInv_injective (by
    rw [hkk, hk'i, P.symm_apply_apply])
  refine ⟨k, i, P.trans Q, ?_, ?_, fun x => ?_, ⟨η, hη, fun t ht => ?_⟩, fun t ht => ?_,
    fun t ht => ?_, fun j hj => ?_⟩
  · rw [hk]
    exact hiso.trans
      ((isotopic_reparam k₀ ψ _ _ _).toSphere.trans (isotopicB_mapDiffeo _ hP.symm))
  · rw [show ⇑(P.trans Q) = Q ∘ P from rfl, image_comp, hPS, hQS]
  · rw [hk, carrier_mapDiffeo, carrier_mapDiffeo, carrier_toSphere, carrier_toSphere,
      carrier_reparam]
    refine hQi.mem_set_image.trans ⟨fun h => ⟨P x, h, P.symm_apply_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    change P (P.symm y) ∈ _
    rwa [P.apply_symm_apply]
  · rw [hki, hcirc t ht]
  · rw [hki]
    exact hneg t ht
  · rw [hki]
    exact hpos t ht
  · have h0 (t) : k j t 0 ≠ 0 := fun h => hoff j hj t (by
      rwa [← hkk, Published3.Links.DecomposingSphere.stereoInv_apply_zero_eq_zero_iff])
    by_contra! h1
    obtain ⟨⟨t, ht⟩, s, hs⟩ := h1
    obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge
      (contDiff_euclidean.1 (k.contDiff j) 0).continuous ⟨s, hs⟩ ⟨t, ht⟩
    exact h0 u hu

end Checks.PrimeLink
