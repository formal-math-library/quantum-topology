/-
Characters of a branched cover and of the zero surgery along the lift of the knot.
-/
import Canon.Lemmas.CassonGordon.RationalSphere.Basic
import Canon.Lemmas.CassonGordon.ZeroSurgery.Homology

/-!
# Characters of a branched cover and the meridian of the lift

Let `M` be a cyclic cover of the 3-sphere branched along a knot and `N` the zero surgery along the
lift of the knot.  A character of `H₁(M; ℤ)` and one of `H₁(N; ℤ)` extend each other when they agree
on the complement of the lift, which lies in both manifolds.  Every character of `M` extends to
exactly one character of `N`, and the characters of `N` that arise are those that vanish on the
meridian of the lift.  The extension is one coordinate of a character with values in `A × ℤ` that
takes the meridian to the generator of `ℤ`.

The longitude would not do in place of the meridian: its class in `N` is zero, so that every
character of `N` vanishes on it.

## Main results

* `Checks.LiftMeridian.existsUnique_extension`
* `Checks.LiftMeridian.apply_meridian_eq_zero_iff`
* `Checks.LiftMeridian.exists_extension_prod`
-/

open Knot SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.LiftMeridian

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {oN : Manifold.Orientation (𝓡 3) N} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}
  {A : Type*} [AddCommGroup A]

/-- The meridian of the lift comes from the complement of the lift. -/
theorem exists_map_eq_meridian (hN : IsLiftMeridian K o p oN f μ) :
    ∃ m, integralH1.map f m = μ := by
  obtain ⟨-, ν, ψ, γ, -, -, -, -, rfl⟩ := hN
  refine ⟨integralH1.map γ integralH1.circleGenerator, ?_⟩
  rw [IsZeroSurgeryOfLift.chainImage, Finsupp.mapDomain_single, ← integralH1.map_comp_apply,
    ← integralH1.chainClass_circleSimplex]
  rfl

/-- **A character of the cover extends to the surgery together with the degree.**  For a character
`χ` of the cover there is a homomorphism from the first homology of the surgery to `A × ℤ` that
takes the meridian of the lift to `(0, 1)` and whose first coordinate extends `χ`. -/
theorem exists_extension_prod (hN : IsLiftMeridian K o p oN f μ) (χ : integralH1 M →+ A) :
    ∃ η : integralH1 N →+ A × ℤ, η μ = (0, 1) ∧
      ∀ y, (η (integralH1.map f y)).1 =
        χ (integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ y) := by
  obtain ⟨q, -, hq⟩ := hN.1
  obtain ⟨Φ, hμ, hΦ⟩ := hq.exists_addEquiv_zeroSurgery hN
  refine ⟨(χ.prodMap (AddMonoidHom.id ℤ)).comp Φ.toAddMonoidHom, ?_, fun y => ?_⟩
  · change (χ (Φ μ).1, (Φ μ).2) = _
    rw [hμ, map_zero]
  · change χ (Φ (integralH1.map f y)).1 = _
    rw [hΦ]

/-- **A character of the cover extends to exactly one character of the surgery.** -/
theorem existsUnique_extension (hN : IsLiftMeridian K o p oN f μ) (χ : integralH1 M →+ A) :
    ∃! χ' : integralH1 N →+ A, ∀ y, χ' (integralH1.map f y) =
      χ (integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ y) := by
  obtain ⟨q, -, hq⟩ := hN.1
  obtain ⟨η, hη, hηf⟩ := exists_extension_prod hN χ
  refine ⟨(AddMonoidHom.fst A ℤ).comp η, hηf, fun χ' hχ' => ?_⟩
  obtain ⟨Φ, hμ, hΦ⟩ := hq.exists_addEquiv_zeroSurgery hN
  obtain ⟨m, hm⟩ := exists_map_eq_meridian hN
  ext z
  obtain ⟨y, hy⟩ := hq.surjective_map_inclusion_compl (Φ z).1
  have hz : z = integralH1.map f (y + ((Φ z).2 - (Φ (integralH1.map f y)).2) • m) := by
    rw [map_add, map_zsmul, hm]
    refine Φ.injective (Prod.ext ?_ ?_)
    · rw [map_add, map_zsmul, hμ, Prod.fst_add, hΦ, Prod.smul_fst, zsmul_zero, add_zero]
      exact hy.symm
    · rw [map_add, map_zsmul, hμ]
      simp
  rw [hz, hχ']
  exact (hηf _).symm

/-- **The characters of the surgery that vanish on the meridian of the lift are those that extend a
character of the cover.** -/
theorem apply_meridian_eq_zero_iff (hN : IsLiftMeridian K o p oN f μ) (χ' : integralH1 N →+ A) :
    χ' μ = 0 ↔ ∃ χ : integralH1 M →+ A, ∀ y, χ' (integralH1.map f y) =
      χ (integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ y) := by
  obtain ⟨q, -, hq⟩ := hN.1
  obtain ⟨Φ, hμ, hΦ⟩ := hq.exists_addEquiv_zeroSurgery hN
  constructor
  · intro h
    refine ⟨χ'.comp (Φ.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)), fun y => ?_⟩
    have hy : Φ.symm ((Φ (integralH1.map f y)).1, 0) =
        integralH1.map f y - (Φ (integralH1.map f y)).2 • μ := by
      rw [AddEquiv.symm_apply_eq, map_sub, map_zsmul, hμ]
      exact Prod.ext (by simp [zsmul_zero]) (by simp)
    change _ = χ' (Φ.symm (_, 0))
    rw [← hΦ, hy, map_sub, map_zsmul, h, smul_zero, sub_zero]
  · rintro ⟨χ, hχ⟩
    obtain ⟨m, rfl⟩ := exists_map_eq_meridian hN
    rw [hχ, ← hΦ, hμ, map_zero]

end Checks.LiftMeridian
