/-
Solid tori whose boundary torus is fibred by circles.
-/
import Canon.Manifold3.SeifertFibred
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique

/-!
# Filling a fibred torus by a solid torus

Let the boundary torus of the solid torus be fibred by the level circles of the first coordinate
of a homeomorphism `φ` of the torus. The meridian is carried by `φ` to a curve isotopic to a
linear one, so after a self-homeomorphism of the solid torus that keeps the core the fibres are
linear. Either they cross the meridian, and then they are the boundary fibres of a fibred solid
torus with the same core, or they are the meridian circles.

## Main results

* `Manifold3.exists_fibredSolidTorus_or_meridian`: the two cases.
-/

open Set Topology

namespace Manifold3

/-- The solid torus `S¹ × D²` with its factors exchanged, as in
`Manifold3.fibredSolidTorus`. -/
noncomputable def solidTorusSwap : Canon.SolidTorus ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
  Homeomorph.prodComm _ _

/-- **A fibred torus filled by a solid torus.** If the fibres on the boundary of the solid torus
are the level circles of `fun x => (φ x).1`, a self-homeomorphism `Ψ` of the solid torus that
keeps the core and is `β` on the boundary carries the boundary fibres of a fibred solid torus
onto them, or the meridian circles. -/
theorem exists_fibredSolidTorus_or_meridian (φ : Canon.Torus ≃ₜ Canon.Torus) :
    ∃ (Ψ : Canon.SolidTorus ≃ₜ Canon.SolidTorus) (β : Canon.Torus ≃ₜ Canon.Torus),
      Ψ '' range Canon.SolidTorus.core = range Canon.SolidTorus.core ∧
      (∀ x, Ψ (Canon.SolidTorus.boundaryMap x) = Canon.SolidTorus.boundaryMap (β x)) ∧
      ((∃ p q : ℤ, IsCoprime p q ∧ q ≠ 0 ∧ ∀ x y : Canon.Torus,
          (φ (β x)).1 = (φ (β y)).1 ↔ (fibredSolidTorus p q).r
            (solidTorusSwap (Canon.SolidTorus.boundaryMap x))
            (solidTorusSwap (Canon.SolidTorus.boundaryMap y))) ∨
        ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ∀ x : Canon.Torus, (φ (β x)).1 = x.1 ^ u) := by
  set m := Canon.SolidTorus.meridian with hm
  obtain ⟨hmn, hms⟩ : Canon.Slope.meridian.IsRepresentedBy m :=
    Canon.Slope.ofCoprime_isRepresentedBy isCoprime_one_left Canon.meridian_eq_range_torusCurve
  -- the curve to which the meridian goes is linear up to isotopy
  have hC : Canon.IsNontrivialSimpleClosedCurve (φ '' m) := by
    obtain ⟨c, hc, hr, hn⟩ := hmn
    refine ⟨(φ : C(Canon.Torus, Canon.Torus)).comp c, φ.isEmbedding.comp hc, ?_, fun h => hn ?_⟩
    · rw [← hr]
      exact range_comp φ c
    · convert h.comp_right (φ.symm : C(Canon.Torus, Canon.Torus)) using 1
      exact ContinuousMap.ext fun z => (φ.symm_apply_apply _).symm
  obtain ⟨P, Q, ⟨u, v, huv⟩, hiso⟩ := Canon.exists_areAmbientIsotopic_torusCurve hC
  set L := Canon.linearGluing P Q u v huv with hL
  have hLm : L '' m = range (Canon.torusCurve P Q) := by
    ext z
    constructor
    · rintro ⟨⟨a, b⟩, ha : a = 1, rfl⟩
      exact ⟨b, by subst ha; simp [hL, Canon.linearGluing, Canon.torusCurve]⟩
    · rintro ⟨b, rfl⟩
      exact ⟨(1, b), rfl, by simp [hL, Canon.linearGluing, Canon.torusCurve]⟩
  have hiso' : Canon.AreAmbientIsotopic m ((L.trans φ.symm) '' m) := by
    have h := hiso.image_homeomorph φ.symm
    rwa [← image_comp, φ.symm_comp_self, image_id, ← hLm, ← image_comp] at h
  have hmn' : Canon.IsNontrivialSimpleClosedCurve ((L.trans φ.symm) '' m) := by
    obtain ⟨c, hc, hr, hn⟩ := hmn
    refine ⟨((L.trans φ.symm : Canon.Torus ≃ₜ Canon.Torus) : C(Canon.Torus, Canon.Torus)).comp c,
      (L.trans φ.symm).isEmbedding.comp hc, ?_, fun h => hn ?_⟩
    · rw [← hr]
      exact range_comp (L.trans φ.symm) c
    · convert h.comp_right ((L.trans φ.symm).symm : C(Canon.Torus, Canon.Torus)) using 1
      exact ContinuousMap.ext fun z => ((L.trans φ.symm).symm_apply_apply _).symm
  have hrep : Canon.Slope.meridian.IsRepresentedBy ((L.trans φ.symm) '' m) :=
    ⟨hmn', (Quotient.sound hiso'.symm).trans hms⟩
  obtain ⟨Ψ, hΨ, hcore⟩ := Canon.exists_extension_of_isRepresentedBy_core
    (φ := L.trans φ.symm) (φ' := Homeomorph.refl _) hrep
    (show Canon.Slope.meridian.IsRepresentedBy (id '' m) by rw [image_id]; exact ⟨hmn, hms⟩)
  refine ⟨Ψ, L.trans φ.symm, hcore, hΨ, ?_⟩
  rcases eq_or_ne Q 0 with rfl | hQ
  · right
    have h1 : u * P = 1 := by simpa using huv
    refine ⟨u, Int.isUnit_eq_one_or (IsUnit.of_mul_eq_one _ h1), fun x => ?_⟩
    simp [hL, Canon.linearGluing]
  · refine Or.inl ⟨u, -Q, ⟨P, -v, by linear_combination huv⟩, neg_ne_zero.2 hQ, fun s t => ?_⟩
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, φ.apply_symm_apply, φ.apply_symm_apply]
    change s.1 ^ u * s.2 ^ Q = t.1 ^ u * t.2 ^ Q ↔
      ∃ θ : Circle, (t.2 : ℂ) = (θ ^ u : Circle) * (s.2 : ℂ) ∧ t.1 = θ ^ (-Q) * s.1
    constructor
    · intro h
      refine ⟨(t.1 / s.1) ^ (-v) * (t.2 / s.2) ^ P, ?_, ?_⟩
      · rw [← Circle.coe_mul]
        have key : (t.1 / s.1) ^ u * (t.2 / s.2) ^ Q = 1 := by
          rw [div_zpow, div_zpow, div_mul_div_comm, h, div_self']
        rw [Circle.coe_inj]
        refine eq_mul_of_div_eq (?_ : t.2 / s.2 = _)
        calc t.2 / s.2 = (t.2 / s.2) ^ (u * P + v * Q) *
              ((t.1 / s.1) ^ u * (t.2 / s.2) ^ Q) ^ (-v) := by
              rw [huv, key, one_zpow, zpow_one, mul_one]
          _ = ((t.1 / s.1) ^ (-v) * (t.2 / s.2) ^ P) ^ u := by
              simp only [mul_zpow, ← zpow_mul]
              rw [mul_left_comm, ← zpow_add, mul_comm u (-v)]
              congr 2
              ring
      · have key : (t.1 / s.1) ^ u * (t.2 / s.2) ^ Q = 1 := by
          rw [div_zpow, div_zpow, div_mul_div_comm, h, div_self']
        refine eq_mul_of_div_eq (?_ : t.1 / s.1 = _)
        calc t.1 / s.1 = (t.1 / s.1) ^ (u * P + v * Q) *
              ((t.1 / s.1) ^ u * (t.2 / s.2) ^ Q) ^ (-P) := by
              rw [huv, key, one_zpow, zpow_one, mul_one]
          _ = ((t.1 / s.1) ^ (-v) * (t.2 / s.2) ^ P) ^ (-Q) := by
              simp only [mul_zpow, ← zpow_mul]
              rw [← mul_assoc, ← zpow_add]
              congr 2 <;> ring
    · rintro ⟨θ, h2, h1⟩
      rw [← Circle.coe_mul] at h2
      rw [h1, Circle.coe_inj.1 h2, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
        ← zpow_add, show -Q * u + u * Q = 0 by ring, zpow_zero, one_mul]

end Manifold3
