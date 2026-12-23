/-
A solid torus with longitudinal circles as a product over one of two annuli.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Annulus.Halves
import Canon.Lemmas.Manifold3.DehnFillingSlope
import Canon.Other.Proofs.Lemmas.Topology.DiscSquare
import Canon.Lemmas.Topology.SolidTorusExtension

/-!
# The product structure of a solid torus

When coordinates of the boundary torus of a solid torus extend over it up to a shear that keeps
the first coordinate, the solid torus is a product over the annulus of the first coordinates in
the upper half, and the rest of the boundary of the product lies over the lower half.

## Main results

* `CyclicSurgery.exists_product_of_sheared`
-/

open Set Function Metric Topology Real SolidTorusExtension
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

/-- **A product over the upper annulus.** -/
theorem exists_product_of_sheared {M : Type*} [TopologicalSpace M] {Y : Set M}
    {Φ : C(Circle × Circle, M)} (hΦ : Injective Φ) {n : ℤ}
    (F : closedBall (0 : ℂ) 1 × Circle ≃ₜ Y)
    (hF : ∀ x y, (F (circleToDisc x, y) : M) = Φ (x, x ^ n * y)) :
    ∃ P : (Circle × I) × I ≃ₜ Y,
      (range fun a => (P (a, 0) : M)) = Φ '' {q | 0 ≤ (q.1 : ℂ).im} ∧
      (∀ a t, a.2 = 0 ∨ a.2 = 1 ∨ t = 1 → (P (a, t) : M) ∈ Φ '' {q | (q.1 : ℂ).im ≤ 0}) ∧
      ∀ a, (P (a, 0) : M) ∈ Φ '' {q | (q.1 : ℂ).im = 0} → a.2 = 0 ∨ a.2 = 1 := by
  obtain ⟨D, hD, -, -, -⟩ := Canon.exists_homeomorph_square
  let edge : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1) ∨ (p.2 = 0 ∨ p.2 = 1) → Circle := fun p hp =>
    ⟨(D.symm p : ℂ), mem_sphere_zero_iff_norm.2 ((hD _).2 (by rwa [D.apply_symm_apply]))⟩
  have hedge : ∀ p hp, circleToDisc (edge p hp) = D.symm p := fun p hp => Subtype.ext rfl
  let bottom : C(I, Circle) :=
    ⟨fun r => edge (r, 0) (.inr (.inl rfl)), (continuous_subtype_val.comp
      (D.symm.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
  have hbi : Injective bottom := fun r r' h => by
    have h' := D.symm.injective (Subtype.ext (congrArg (fun z : Circle => (z : ℂ)) h) :
      D.symm (r, 0) = D.symm (r', 0))
    exact congrArg Prod.fst h'
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_homeomorph_upper bottom hbi
  obtain ⟨ρ', -, hρ'⟩ := Manifold3.exists_homeomorph_disc_of_circle ρ
  let P : (Circle × I) × I ≃ₜ Y :=
    (((Homeomorph.prodAssoc Circle I I).trans (Homeomorph.prodComm _ _)).trans
      ((D.symm.trans ρ').prodCongr (Homeomorph.refl Circle))).trans F
  have hP : ∀ z p hp, (P ((z, p.1), p.2) : M) =
      Φ (ρ (edge p hp), ρ (edge p hp) ^ n * z) := fun z p hp => by
    show (F (ρ' (D.symm p), z) : M) = _
    rw [← hedge p hp, hρ', hF]
  refine ⟨P, ?_, fun a t hat => ?_, fun a ha => ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨z, r⟩, rfl⟩
      refine ⟨_, ?_, (hP z (r, 0) (.inr (.inl rfl))).symm⟩
      exact hρ.subset ⟨_, mem_range_self r, rfl⟩
    · rintro ⟨⟨x, w⟩, hx, rfl⟩
      obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hρ.superset (show x ∈ {z : Circle | 0 ≤ (z : ℂ).im} from hx)
      refine ⟨((ρ (bottom r) ^ n)⁻¹ * w, r), (hP _ (r, 0) (.inr (.inl rfl))).trans ?_⟩
      exact congrArg Φ (Prod.ext rfl (mul_inv_cancel_left _ _))
  · have hp : (a.2 = 0 ∨ a.2 = 1) ∨ (t = 0 ∨ t = 1) := by
      rcases hat with h | h | h
      exacts [.inl (.inl h), .inl (.inr h), .inr (.inr h)]
    refine ⟨_, ?_, (hP a.1 (a.2, t) hp).symm⟩
    show (ρ (edge (a.2, t) hp) : ℂ).im ≤ 0
    by_contra hlt
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hρ.superset
      (show ρ (edge (a.2, t) hp) ∈ {z : Circle | 0 ≤ (z : ℂ).im} from (not_le.1 hlt).le)
    have hat' := D.symm.injective (Subtype.ext (congrArg (fun z : Circle => (z : ℂ))
      (ρ.injective hr)) : D.symm (r, 0) = D.symm (a.2, t))
    obtain ⟨rfl, rfl⟩ : r = a.2 ∧ (0 : I) = t := Prod.mk.inj hat'
    refine hlt (le_of_eq ?_)
    rw [← hr]
    rcases hat with h | h | h
    · rw [h, hρ0]; simp
    · rw [h, hρ1]; simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    · exact absurd h (zero_ne_one (α := I))
  · obtain ⟨q, hq, hqa⟩ := ha
    rw [hP a.1 (a.2, 0) (.inr (.inl rfl))] at hqa
    have hq' : (q.1 : ℂ).im = 0 := hq
    rw [hΦ hqa] at hq'
    rcases eq_one_or_eq_exp_pi hq' with h | h
    · exact .inl (hbi (ρ.injective (h.trans hρ0.symm)))
    · exact .inr (hbi (ρ.injective (h.trans hρ1.symm)))

end CyclicSurgery
