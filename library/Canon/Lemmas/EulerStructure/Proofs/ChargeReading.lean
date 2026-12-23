/-
The charges of a vector field on a surgery presentation.
-/
import Canon.Bridge.Proofs.Export.CGP.TubeSign
import Canon.Lemmas.EulerStructure.Proofs.ChargeSource
import Canon.Lemmas.Links2.Proofs.Kirby.GluedBy
import Canon.Lemmas.Links3.Proofs.Manifold3.Charge

/-!
# The charges of a field on a surgery presentation

Let a closed 3-manifold be obtained by surgery on a framed link of the 3-sphere.  Every vector field
without zeros has charges, and with a charge all those that differ from it by twice an element of
the image of the linking matrix.

## Main results

* `Manifold3.IsSurgeryMap.exists_forall_isChargeStructure`
-/

open scoped Manifold ContDiff Real
open Set Metric Canon Matrix Published3.Links.ChargeStructure
open CGP.IsQuadraticLinkingValue (framedLinkingMatrix)

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The solid tori of all radii of a tube do not cover the 3-sphere. -/
theorem exists_forall_ne (T : Tube L) :
    ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ i q, T i q ≠ p := by
  by_contra! h
  obtain ⟨i, -, -⟩ := h spherePole
  have hR (R : ℕ) : (0 : ℝ) < R + 1 := by positivity
  have hmem (R : ℕ) (j : Fin n) (q : ℝ × ℂ) :
      T j q ∈ (T.scale (R + 1) (hR R).ne').openTube ↔ ‖q.2‖ < R + 1 := by
    have e : T j q = T.scale (R + 1) (hR R).ne' j (q.1, ((R + 1 : ℝ) : ℂ)⁻¹ * q.2) := by
      rw [scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (hR R).ne')]
    rw [e, apply_mem_openTube_iff, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hR R).le, inv_mul_lt_iff₀ (hR R), mul_one]
  obtain ⟨R, hR'⟩ := isCompact_univ.elim_directed_cover
    (fun R : ℕ => (T.scale (R + 1) (hR R).ne').openTube) (fun R => isOpen_openTube _)
    (fun p _ => by
      obtain ⟨j, q, rfl⟩ := h p
      obtain ⟨R, hR'⟩ := exists_nat_gt ‖q.2‖
      exact mem_iUnion.2 ⟨R, (hmem R j q).2 (by linarith)⟩)
    (directed_of_isDirected_le fun R R' hRR' x hx => by
      obtain ⟨j, q, rfl⟩ := h x
      exact (hmem R' j q).2 (((hmem R j q).1 hx).trans_le (by simpa using hRR')))
  have h1 := (hmem R i (0, ((R + 1 : ℝ) : ℂ))).1 (hR' (mem_univ _))
  rw [Complex.norm_real, Real.norm_of_nonneg (hR R).le] at h1
  exact lt_irrefl _ h1

/-- A tube of the 3-sphere is carried to space by a diffeomorphism. -/
theorem exists_mapDiffeo_ne_spherePole (T : Tube L) :
    ∃ (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        K.toSphere = L.mapDiffeo Φ ∧ ∀ i p, T.mapDiffeo Φ i p ≠ spherePole := by
  obtain ⟨p, hp⟩ := T.exists_forall_ne
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  obtain ⟨g, ⟨ψ, hψ, -, hψ0, hψ1, -⟩, hgp⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 3)
    (U := (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) isOpen_univ isPreconnected_univ
    (mem_univ p) (mem_univ spherePole)
  have hav : ∀ i q, T.mapDiffeo (ψ 1) i q ≠ spherePole := fun i q e =>
    hp i q ((ψ 1).injective (e.trans ((congrFun hψ1 p).trans hgp).symm))
  obtain ⟨K, hK, -⟩ := Link.exists_toSphere_eq (L.mapDiffeo (ψ 1)) fun i t e =>
    hav i (t, 0) (((T.mapDiffeo (ψ 1)).core i t).trans e)
  exact ⟨ψ 1, K, Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ
    (Diffeomorph.ext fun x => hψ0 x) 1, hK, hav⟩

end Knot.Tube

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The charges of a field on a surgery presentation by a link in space. -/
private theorem exists_forall_of_space (F : Canon.Link)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) F.numComponents}
    (hK : Knot.Link.ofPeriodOne F (Equiv.refl _) = K)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) F.numComponents}
    (hL : K.toSphere = L) (T : Knot.Tube L) (hT : ∀ i p, T i p ≠ Knot.spherePole)
    (h : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) (u : NonsingularVectorField 3 M) :
    ∃ k : Fin F.numComponents → ℤ, ∀ m : Fin F.numComponents → ℤ,
      IsChargeStructure o (T.scale (1 / 2) (by norm_num)) φ
        (fun i => k i + 2 * (framedLinkingMatrix (T.scale (1 / 2) (by norm_num)) *ᵥ m) i)
        (ofField u) := by
  subst hK hL
  obtain ⟨S, rfl⟩ := Knot.Tube.exists_toSphere_eq T hT
  obtain ⟨τ, hτ, rfl, σ, g⟩ := Published2.Links.Kirby.exists_isSurgeryGluing h
  have hpos (i) : tubeSign (τ i) = 1 := Export.tubeSign_eq_one_of_stereoInv_eq h.2.1 hτ (j := i)
    le_rfl fun t z => by
      show _ = Knot.stereoInv (τ i ((2 * π)⁻¹ * (2 * π * t), Knot.radialShrink 0 z))
      rw [inv_mul_cancel_left₀ (by positivity)]
      simp [Knot.radialShrink]
  let F' : SpatialFramedLink := ⟨F, Canon.Link.normalField τ 1, hτ.isFraming_normalField⟩
  have hτ' : F'.toLink.HasTubeFramings τ F'.framingNumber :=
    Canon.Link.hasTubeFramings_of_hasPushOffLinking hτ fun i =>
      F'.hasPushOffLinking_framingNumber i
  obtain ⟨k, hk⟩ := (g.scale (c := 3) (by norm_num)).exists_hasCharge u
  refine ⟨k, fun m => ?_⟩
  have key := (hasCharge_iff g hpos).1
    (Published3.Links.ChargeTwist.hasCharge_add (F := F') hτ' g hpos hk m)
  have h2 : framedLinkingMatrix (sphereTube hτ) = F'.linkingMatrix :=
    framedLinkingMatrix_sphereTube hτ'
  refine (congrArg (fun c => IsChargeStructure o (sphereTube hτ) φ c (ofField u))
    (funext fun i => ?_)).mp key
  have h3 : (framedLinkingMatrix (sphereTube hτ) *ᵥ m) i = ∑ j, F'.linkingMatrix j i * m j := by
    rw [h2]
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [F'.isSymm_linkingMatrix.apply]
  exact congrArg (fun a => k i + 2 * a) h3.symm

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Charge structures on equal tubes. -/
private theorem IsChargeStructure.congr_tube {k : Fin n → ℤ} {σ : SmoothEulerStructure (𝓡 3) M}
    (h : IsChargeStructure o Tb φ k σ)
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T' : Knot.Tube L')
    (hT' : ∀ i p, T' i p = Tb i p) {φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hφ' : φ' = φ) : IsChargeStructure o T' φ' k σ := by
  obtain rfl : L' = L := Knot.Link.ext fun i t => by rw [← T'.core, hT', Tb.core]
  obtain rfl : T' = Tb := Knot.Tube.ext hT'
  rwa [hφ']

/-- **The charges of a field on a surgery presentation.**  There are charges of the field, and with
a charge all those that differ from it by twice an element of the image of the linking matrix. -/
theorem IsSurgeryMap.exists_forall_isChargeStructure
    (h : IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ) (u : NonsingularVectorField 3 M) :
    ∃ k : Fin n → ℤ, ∀ m : Fin n → ℤ,
      IsChargeStructure o Tb φ (fun i => k i + 2 * (framedLinkingMatrix Tb *ᵥ m) i)
        (ofField u) := by
  obtain ⟨Φ, K, hΦ, hK, hav⟩ := (Tb.scale 2 two_ne_zero).exists_mapDiffeo_ne_spherePole
  let T := ((Tb.scale 2 two_ne_zero).mapDiffeo Φ).scale (1 / 2) (by norm_num)
  have hT : T = Tb.mapDiffeo Φ := Knot.Tube.ext fun i p => by
    show Φ (Tb i (p.1, ((2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * p.2))) = Φ (Tb i p)
    rw [← mul_assoc, ← Complex.ofReal_mul]
    norm_num
  obtain ⟨k, hk⟩ : ∃ k : Fin n → ℤ, ∀ m : Fin n → ℤ, IsChargeStructure o T (φ ∘ Φ.symm)
      (fun i => k i + 2 * (framedLinkingMatrix T *ᵥ m) i) (ofField u) :=
    exists_forall_of_space K.toPeriodOne (Knot.Link.ofPeriodOne_toPeriodOne K) hK _ hav
      ((h.scale two_pos).mapDiffeo Φ hΦ) u
  have hM : framedLinkingMatrix (Tb.mapDiffeo Φ) = framedLinkingMatrix Tb := by
    have h1 (i : Fin n) : (Tb.mapDiffeo Φ).corePair i = (Tb.corePair i).mapDiffeo Φ :=
      Knot.Link.ext fun j t => by fin_cases j <;> rfl
    simp only [framedLinkingMatrix, Knot.Link.linkingMatrix, h1,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ Φ hΦ]
  refine ⟨k, fun m => ?_⟩
  have h1 := hk m
  rw [hT, hM] at h1
  exact (h1.mapDiffeo Φ.symm hΦ.diffeomorph_symm).congr_tube Tb
    (fun i p => (Φ.symm_apply_apply (Tb i p)).symm)
    (funext fun y => congrArg φ (Φ.symm_apply_apply y).symm)

end Manifold3
