import Canon.Lemmas.AlgebraicTopology.CapChain
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.RelativeCohomology.CupComm

/-!
# The quadratic form of the signature

The quadratic form `Q` of `Manifold.IsSignature` is determined by its values `⟨φ ∪ φ, z⟩` on the
classes of relative cocycles, and it is the quadratic form of the symmetric bilinear form with the
values `⟨φ ∪ ψ, z⟩`.

## Main results

* `Checks.SignatureForm.exists_isSymm_toQuadraticMap_eq`
-/

open scoped Manifold
open AlgebraicTopology

universe u

namespace Checks.SignatureForm

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type u} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W]
  {o : Orientation J W} {k : ℕ}

/-- A quadratic form with the values `⟨φ ∪ φ, z⟩` for a fundamental cycle `z` is the quadratic form
of exactly one symmetric bilinear form, that with the values `⟨φ ∪ ψ, z⟩`; so there is only one. -/
theorem exists_isSymm_toQuadraticMap_eq {z : singularChain W (2 * k + 2 * k)}
    (hz : IsFundamentalCycle o z)
    {Q : QuadraticForm ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k))}
    (hQ : ∀ φ : relativeCocycles ℝ W ℝ (J.boundary W) (2 * k), Q (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 φ.1) z) :
    ∃! B : LinearMap.BilinForm ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k)),
      B.IsSymm ∧ B.toQuadraticMap = Q ∧
        ∀ φ ψ : relativeCocycles ℝ W ℝ (J.boundary W) (2 * k),
          B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) = Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 ψ.1) z := by
  have hz' := hz.2.1
  let B : LinearMap.BilinForm ℝ (relativeCohomology ℝ W ℝ (J.boundary W) (2 * k)) :=
    (IntersectionForm.cupPairing (J.boundary W) z).liftQ₂ _ _
      (fun _ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
        IntersectionForm.cupPairing_eq_zero_left hz' hφ ψ))
      (fun _ hφ => LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
        IntersectionForm.cupPairing_eq_zero_right hz' hφ ψ))
  have hB (φ ψ : relativeCocycles ℝ W ℝ (J.boundary W) (2 * k)) :
      B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) = Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * k) (2 * k) φ.1 ψ.1) z := rfl
  refine ⟨B, ⟨⟨fun x y => ?_⟩, ?_, hB⟩, fun B' h => ?_⟩
  · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨η, hη, h⟩ := mem_relativeCoboundaries_iff.1
      (cochainCup_sub_mem_relativeCoboundaries (LinearMap.mul ℝ ℝ) φ.2 ψ.2)
    have hflip : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ :=
      LinearMap.ext₂ fun a b => mul_comm b a
    have h0 := linearCombination_eq_zero_of_mem_relativeCochains hη hz'
    rw [← linearCombination_singularCoboundaryTo (R := ℝ), h, hflip,
      ((even_two_mul k).mul_right _).neg_one_pow, one_zsmul, linearCombination_sub_fun,
      sub_eq_zero] at h0
    exact h0
  · refine QuadraticMap.ext fun x => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (hQ φ).symm
  · refine LinearMap.ext₂ fun x y => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (h.2.2 φ ψ).trans (hB φ ψ).symm

end Checks.SignatureForm
