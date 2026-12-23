/-
The Euler structures presented by charges on the unknot framed by zero.
-/
import Canon.EulerStructure.Opposite
import Canon.Lemmas.EulerStructure.SphereField
import Canon.Lemmas.EulerStructure.ZeroSurgery.GluedDegree
import Canon.Lemmas.EulerStructure.ZeroSurgery.Twist

/-!
# Charges on the unknot framed by zero

The degree of the structure with the charge `k` is `(k - 1) / 2` and the degree classifies the
structures, so the charge determines the structure and is determined by it, opposite structures
have charges with the sum `2`, and a twist along the new core adds `2` to the charge.

## Main results

* `Manifold3.ZeroSurgery.eq_iff_charge_eq`: the structure and the charge determine each other.
* `Manifold3.ZeroSurgery.eq_conj_iff`: the charge of the opposite structure.
* `Manifold3.ZeroSurgery.eq_mk_twist_iff`: the charge of a twisted structure.
* `Manifold3.ZeroSurgery.mk_twist_twist_eq_conj`: two twists of the structure of the charge `-1`.
* `SmoothEulerStructure.sphere_eq`: the 3-sphere has one structure.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter PoleDegree SmoothEulerStructure

noncomputable section

/-- The 3-sphere has one smooth Euler structure. -/
theorem SmoothEulerStructure.sphere_eq
    (σ τ : SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : σ = τ := by
  induction σ using Quotient.ind with
  | _ u =>
  induction τ using Quotient.ind with
  | _ v =>
  have hc : ∀ {w : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x},
      IsRelativeVectorField (𝓡 3) w →
      Continuous (fun y => Manifold3.ZeroSurgery.unpair
        (Manifold3.ChargeDetermined.fieldCoord y (w y))) ∧
      ∀ y, Manifold3.ZeroSurgery.unpair (Manifold3.ChargeDetermined.fieldCoord y (w y)) ≠ 0 :=
    fun {w} hw => by
    refine ⟨?_, fun y h => hw.2.1 y ?_⟩
    · have h1 : Continuous Manifold3.ZeroSurgery.unpair := by
        unfold Manifold3.ZeroSurgery.unpair
        fun_prop
      refine h1.comp (continuousOn_univ.1 ?_)
      exact Manifold3.ChargeDetermined.continuousOn_fieldCoord_comp (F := fun _ => w)
        continuousOn_id hw.1.continuousOn
    · rw [← Manifold3.ZeroSurgery.quatFrame_unpair_fieldCoord (w y), h, map_zero]
  refine Quotient.sound fun x => ?_
  obtain ⟨F, hF, hne, h01⟩ :=
    exists_homotopy_quatFrame (hc u.2).1 (hc v.2).1 (hc u.2).2 (hc v.2).2 x
  refine ⟨F, hF.mono (prod_mono (subset_univ _) fun y hy => hy.2),
    fun t _ y hy => ⟨hne t y hy.2, fun hb => ?_⟩, fun y hy => ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)
  · obtain ⟨h0, h1⟩ := h01 y hy.2
    rw [Manifold3.ZeroSurgery.quatFrame_unpair_fieldCoord] at h0 h1
    exact ⟨h0, h1⟩

namespace Manifold3.ZeroSurgery

open Knot.SphereTube UnknotCharge IsChargeStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K}
  {k k' : Fin 1 → ℤ} {σ σ' : SmoothEulerStructure (𝓡 3) M}
  {u v u' v' : ∀ x : M, TangentSpace (𝓡 3) x}
  {hu : IsRelativeVectorField (𝓡 3) u} {hv : IsRelativeVectorField (𝓡 3) v}

/-- **The structure and the charge determine each other.** -/
theorem eq_iff_charge_eq (h : IsChargeStructure o (tube 0) φ k σ)
    (h' : IsChargeStructure o (tube 0) φ k' σ') : σ = σ' ↔ k = k' := by
  have := h.1.1
  obtain ⟨K, T', hT', -⟩ := exists_directedTube_zero h.1
  obtain ⟨G, hG, d, rfl, hk, hd⟩ := exists_degree_of_isChargeStructure h.1 hT' h
  obtain ⟨G', hG', d', rfl, hk', hd'⟩ := exists_degree_of_isChargeStructure h.1 hT' h'
  constructor
  · intro he
    have := (hd.congr h.1 hT' le_rfl (Quotient.exact he) hG).unique h.1 hT' hG'.2.1 le_rfl hd'
    funext i
    rw [Subsingleton.elim i 0]
    omega
  · rintro rfl
    obtain rfl : d = d' := by omega
    exact Quotient.sound (homologous_of_hasSphereDegree h.1 hT' hG hG' hd hd')

/-- The opposite structure has the opposite degree. -/
theorem exists_degree_conj [TopologicalSpace.MetrizableSpace M]
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ) (hT' : IsNewTube φ T')
    {G : ∀ x : M, TangentSpace (𝓡 3) x} (hG : IsRelativeVectorField (𝓡 3) G) {d : ℤ}
    (hd : HasSphereDegree φ T' 1 G d) :
    ∃ (G' : ∀ x : M, TangentSpace (𝓡 3) x) (hG' : IsRelativeVectorField (𝓡 3) G'),
      (SmoothEulerStructure.mk G hG).conj = SmoothEulerStructure.mk G' hG' ∧
        HasSphereDegree φ T' 1 G' (-d) := by
  have hnb : ∀ x : M, x ∉ (𝓡 3).boundary M := fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)
  refine ⟨fun x => -G x, ⟨Manifold.continuous_tangent_neg hG.1, fun x => neg_ne_zero.2 (hG.2.1 x),
    fun x hx => absurd hx (hnb x)⟩, ?_, hd.neg hφ hT' hG.2.1 le_rfl⟩
  exact Quotient.sound ((Classical.choose_spec (exists_isOppositeField hG)).homologous
    (v' := fun x => -G x) ⟨fun _ => 0, fun _ x => -G x, fun x hx => absurd hx (hnb x),
      (Manifold.continuous_tangent_neg hG.1).comp_continuousOn continuousOn_snd,
      fun _ _ x => neg_ne_zero.2 (hG.2.1 x), fun _ => ⟨rfl, rfl⟩,
      fun _ _ x hx => absurd hx (hnb x)⟩
    (Homologous.of_isRelativeVectorField hG))

/-- **The opposite structure has the opposite charge about `1`.** -/
theorem eq_conj_iff [TopologicalSpace.MetrizableSpace M] (h : IsChargeStructure o (tube 0) φ k σ)
    (h' : IsChargeStructure o (tube 0) φ k' σ') : σ' = σ.conj ↔ k 0 + k' 0 = 2 := by
  have := h.1.1
  obtain ⟨K, T', hT', -⟩ := exists_directedTube_zero h.1
  obtain ⟨G, hG, d, rfl, hk, hd⟩ := exists_degree_of_isChargeStructure h.1 hT' h
  obtain ⟨G', hG', d', rfl, hk', hd'⟩ := exists_degree_of_isChargeStructure h.1 hT' h'
  obtain ⟨H, hH, hconj, hdn⟩ := exists_degree_conj h.1 hT' hG hd
  rw [hconj]
  constructor
  · intro he
    have := (hd'.congr h.1 hT' le_rfl (Quotient.exact he) hG').unique h.1 hT' hH.2.1 le_rfl hdn
    omega
  · intro hs
    obtain rfl : d' = -d := by omega
    exact Quotient.sound (homologous_of_hasSphereDegree h.1 hT' hG' hH hd' hdn)

variable (hT' : IsNewTube φ T')

include hT' in
/-- The degree of a twist of the structure of a charge. -/
theorem exists_degree_twist (h : IsChargeStructure o (tube 0) φ k σ)
    (hmk : SmoothEulerStructure.mk u hu = σ) (hv : IsRelativeVectorField (𝓡 3) v)
    (htw : IsTwistOn univ T' u v) :
    ∃ d : ℤ, k 0 = 2 * d + 1 ∧ HasSphereDegree φ T' 1 v (d + 1) := by
  obtain ⟨G, hG, d, rfl, hk, hd⟩ := exists_degree_of_isChargeStructure h.1 hT' h
  exact ⟨d, hk, hasSphereDegree_twist h.1 hT' hu hv htw
    (hd.congr h.1 hT' le_rfl (Quotient.exact hmk.symm) hG)⟩

include hT' in
/-- **A twist along the new core, directed as the positive meridian, adds `2` to the charge.** -/
theorem eq_mk_twist_iff (h : IsChargeStructure o (tube 0) φ k σ)
    (h' : IsChargeStructure o (tube 0) φ k' σ') (hmk : SmoothEulerStructure.mk u hu = σ)
    (htw : IsTwistOn univ T' u v) :
    σ' = SmoothEulerStructure.mk v hv ↔ k' 0 = k 0 + 2 := by
  obtain ⟨d, hk, hd⟩ := exists_degree_twist hT' h hmk hv htw
  obtain ⟨G', hG', d', rfl, hk', hd'⟩ := exists_degree_of_isChargeStructure h.1 hT' h'
  constructor
  · intro he
    have := (hd'.congr h.1 hT' le_rfl (Quotient.exact he) hG').unique h.1 hT' hv.2.1 le_rfl hd
    omega
  · intro hs
    obtain rfl : d' = d + 1 := by omega
    exact Quotient.sound (homologous_of_hasSphereDegree h.1 hT' hG' hv hd' hd)

include hT' in
/-- **The Chern class for the charge `-1`.**  Twisted twice along the new core the structure is
its opposite. -/
theorem mk_twist_twist_eq_conj [TopologicalSpace.MetrizableSpace M]
    (h : IsChargeStructure o (tube 0) φ k σ) (hk : k 0 = -1)
    (hmk : SmoothEulerStructure.mk u hu = σ) (htw : IsTwistOn univ T' u v)
    (hu' : IsRelativeVectorField (𝓡 3) u') (hv' : IsRelativeVectorField (𝓡 3) v')
    (hmk' : SmoothEulerStructure.mk u' hu' = SmoothEulerStructure.mk v hv)
    (htw' : IsTwistOn univ T' u' v') :
    SmoothEulerStructure.mk v' hv' = σ.conj := by
  obtain ⟨d, hk', hd⟩ := exists_degree_twist hT' h hmk hv htw
  obtain rfl : d = -1 := by omega
  have h2 := hasSphereDegree_twist h.1 hT' hu' hv' htw'
    (hd.congr h.1 hT' le_rfl (Quotient.exact hmk'.symm) hv)
  obtain ⟨G, hG, d₀, rfl, hk₀, hd₀⟩ := exists_degree_of_isChargeStructure h.1 hT' h
  obtain rfl : d₀ = -1 := by omega
  obtain ⟨H, hH, hconj, hdn⟩ := exists_degree_conj h.1 hT' hG hd₀
  rw [hconj]
  exact Quotient.sound (homologous_of_hasSphereDegree h.1 hT' hv' hH h2 (by simpa using hdn))

end Manifold3.ZeroSurgery
