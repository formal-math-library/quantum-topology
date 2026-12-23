/-
Carrying a tube of a knot by a homeomorphism of the sphere, with or without reversing its circle.
-/
import Canon.Knot.Quandle.Proofs.TubeAlgebra
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.SeifertInvariance

/-!
# The peripheral pair of a carried tube

A homeomorphism `g` of the sphere carries a tube `τ` of a knot to the tube `g ∘ τ` and induces an
isomorphism of knot groups that carries the meridian and the longitude to those of the new tube.
If the circle factor is reversed as well, the longitude goes to the inverse of the new one.
-/

open Metric Set Topology unitInterval

noncomputable section

namespace Knot.IsTube

variable {K K' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {τ τ' : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Reversing the circle factor of the solid torus. -/
theorem comp_inv_fst (h : IsTube K τ) :
    IsTube K fun q : Circle × closedBall (0 : ℂ) 1 => τ (q.1⁻¹, q.2) := by
  let S : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1 :=
    (Homeomorph.inv Circle).prodCongr (Homeomorph.refl _)
  refine ⟨h.1.comp S.isEmbedding, ?_, ?_⟩
  · rw [← h.2.1]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1⁻¹, q.2), hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1⁻¹, q.2), hq, by simp⟩
  · have : range (fun q : Circle × closedBall (0 : ℂ) 1 => τ (q.1⁻¹, q.2)) = range τ :=
      S.surjective.range_comp τ
    rw [this]
    exact h.2.2

/-- A homeomorphism of the sphere carrying one tube to another induces an isomorphism of the
knot groups, with meridian to meridian and longitude to longitude. -/
theorem exists_mulEquiv_of_homeomorph (h : IsTube K τ) (h' : IsTube K' τ')
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : ∀ q, τ' q = g (τ q)) :
    ∃ φ : FundamentalGroup ↥Kᶜ (h.boundaryTorus (1, 1)) ≃*
        FundamentalGroup ↥K'ᶜ (h'.boundaryTorus (1, 1)),
      φ (h.meridian (1, 1)) = h'.meridian (1, 1) ∧
        φ (h.longitude (1, 1)) = h'.longitude (1, 1) := by
  have hK : K' = g '' K := by
    rw [← h'.2.1, ← h.2.1, image_image]
    exact image_congr fun q _ => hg q
  let G := complHomeomorph g hK
  have hG : (G : C(↥Kᶜ, ↥K'ᶜ)) (h.boundaryTorus (1, 1)) = h'.boundaryTorus (1, 1) :=
    Subtype.ext (hg _).symm
  let φ : FundamentalGroup ↥Kᶜ (h.boundaryTorus (1, 1)) ≃*
      FundamentalGroup ↥K'ᶜ (h'.boundaryTorus (1, 1)) :=
    MulEquiv.ofBijective (FundamentalGroup.mapOfEq (G : C(↥Kᶜ, ↥K'ᶜ)) hG) <|
      Function.Bijective.comp (g := (CategoryTheory.Iso.conj (CategoryTheory.eqToIso
        (congrArg FundamentalGroupoid.mk hG))).toMonoidHom) (MulEquiv.bijective _)
        (FundamentalGroup.map_homeomorph_bijective G _)
  have hμ : φ (h.meridian (1, 1)) = h'.meridian (1, 1) := by
    refine (FundamentalGroup.mapOfEq_apply (G : C(↥Kᶜ, ↥K'ᶜ)) hG _).trans ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact Subtype.ext (hg _).symm
  have hp : φ (h.parallel (1, 1)) = h'.parallel (1, 1) := by
    refine (FundamentalGroup.mapOfEq_apply (G : C(↥Kᶜ, ↥K'ᶜ)) hG _).trans ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact Subtype.ext (hg _).symm
  refine ⟨φ, hμ, ?_⟩
  obtain ⟨n, hn, -⟩ := h.existsUnique_longitude_exponent (1, 1)
  rw [(h.longitude_eq_iff (1, 1) n).2 hn, map_mul, map_zpow, hμ, hp,
    eq_comm, h'.longitude_eq_iff]
  have h1 := congr(φ.abelianizationCongr $hn)
  rwa [abelianizationCongr_of, map_one, map_mul, map_zpow, hμ, hp] at h1

/-- A homeomorphism of the sphere carrying one tube to another with the circle reversed induces
an isomorphism of the knot groups, with meridian to meridian and longitude to the inverse of the
longitude. -/
theorem exists_mulEquiv_of_homeomorph_reverse (h : IsTube K τ) (h' : IsTube K' τ')
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : ∀ q, τ' q = g (τ (q.1⁻¹, q.2))) :
    ∃ φ : FundamentalGroup ↥Kᶜ (h.boundaryTorus (1, 1)) ≃*
        FundamentalGroup ↥K'ᶜ (h'.boundaryTorus (1, 1)),
      φ (h.meridian (1, 1)) = h'.meridian (1, 1) ∧
        φ (h.longitude (1, 1)) = (h'.longitude (1, 1))⁻¹ := by
  have hK : K' = g '' K := by
    rw [← h'.2.1, ← h.comp_inv_fst.2.1, image_image]
    exact image_congr fun q _ => hg q
  let G := complHomeomorph g hK
  have hG : (G : C(↥Kᶜ, ↥K'ᶜ)) (h.boundaryTorus (1, 1)) = h'.boundaryTorus (1, 1) := by
    refine Subtype.ext ?_
    change g (τ (torusInclusion (1, 1))) = τ' (torusInclusion (1, 1))
    rw [hg]
    simp [torusInclusion]
  let φ : FundamentalGroup ↥Kᶜ (h.boundaryTorus (1, 1)) ≃*
      FundamentalGroup ↥K'ᶜ (h'.boundaryTorus (1, 1)) :=
    MulEquiv.ofBijective (FundamentalGroup.mapOfEq (G : C(↥Kᶜ, ↥K'ᶜ)) hG) <|
      Function.Bijective.comp (g := (CategoryTheory.Iso.conj (CategoryTheory.eqToIso
        (congrArg FundamentalGroupoid.mk hG))).toMonoidHom) (MulEquiv.bijective _)
        (FundamentalGroup.map_homeomorph_bijective G _)
  have hμ : φ (h.meridian (1, 1)) = h'.meridian (1, 1) := by
    refine (FundamentalGroup.mapOfEq_apply (G : C(↥Kᶜ, ↥K'ᶜ)) hG _).trans ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
    change g (τ (torusInclusion (1, 1 * Circle.exp (2 * Real.pi * t)))) =
      τ' (torusInclusion (1, 1 * Circle.exp (2 * Real.pi * t)))
    rw [hg]
    simp [torusInclusion]
  have hp : φ (h.parallel (1, 1)) = (h'.parallel (1, 1))⁻¹ := by
    refine (FundamentalGroup.mapOfEq_apply (G : C(↥Kᶜ, ↥K'ᶜ)) hG _).trans ?_
    change _ = Path.Homotopic.Quotient.mk
      (((torusParallelLoop ((1 : Circle), (1 : Circle))).map h'.boundaryTorus.continuous).symm)
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext ?_))
    change g (τ (torusInclusion (1 * Circle.exp (2 * Real.pi * t), 1))) =
      τ' (torusInclusion (1 * Circle.exp (2 * Real.pi * (σ t : I)), 1))
    rw [hg]
    refine congrArg g (congrArg τ (Prod.ext ?_ rfl))
    simp [torusInclusion, mul_sub, Circle.exp_sub]
  refine ⟨φ, hμ, ?_⟩
  obtain ⟨n, hn, -⟩ := h.existsUnique_longitude_exponent (1, 1)
  have hl' : h'.longitude (1, 1) = h'.parallel (1, 1) * h'.meridian (1, 1) ^ (-n) := by
    rw [h'.longitude_eq_iff]
    have h1 := congr(φ.abelianizationCongr $hn)
    rw [abelianizationCongr_of, map_one, map_mul, map_zpow, hμ, hp, map_mul, map_inv,
      map_zpow, inv_mul_eq_one] at h1
    rw [map_mul, map_zpow, zpow_neg, h1, mul_inv_cancel]
  rw [(h.longitude_eq_iff (1, 1) n).2 hn, map_mul, map_zpow, hμ, hp,
    hl', mul_inv_rev, zpow_neg, inv_inv]
  exact (((h'.meridian_commute_parallel (1, 1)).symm.inv_left).zpow_right n).eq

end Knot.IsTube
