import Canon.Bordism.Higher.MappingLoop

/-!
# Loops of framed bordisms at two markings of one manifold

A strictly framed diffeomorphism `ψ` of a closed framed manifold carries a marking `j` to the
marking `j ∘ ψ` with the same image and the same framing. The loops of a framed mapping class
`a` at `j ∘ ψ` are loops of the conjugate class `ψ a ψ⁻¹` at `j`. So an action of the framed
mapping class group through loops depends on the marking, by exactly this conjugation.

## Main results

* `BraidedDualizability.IsMappingLoop.conjugate`: a loop of `a` at `j ∘ ψ` is a loop of
  `ψ a ψ⁻¹` at `j`.
-/

open CategoryTheory Opposite Bundle HigherCat HigherBord Function
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace BraidedDualizability

variable {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}
  {γ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌}
  {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {hF : Manifold.IsTangentFraming F} {r : ℕ}

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- The inverse of a strictly framed diffeomorphism carries the framing to itself. -/
theorem mfderiv_symm_apply_framing (ψ : Manifold.FramedDiffeo hF)
    (hψ : ∀ p, ψ.homotopy p = 1) (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    mfderiv (𝓡∂ n) (𝓡∂ n) ψ.toHomeomorph.symm x (F x v) = F (ψ.toHomeomorph.symm x) v := by
  have h := Manifold.FramedDiffeo.invHomotopy_zero ψ x v
  simpa [Manifold.FramedDiffeo.invHomotopy, hψ] using h

/-- For a strictly framed diffeomorphism `ψ`, a loop of the class `a` that starts at `j ∘ ψ` is
a loop of the class `ψ a ψ⁻¹` that starts at `j`. -/
theorem IsMappingLoop.conjugate (ψ : Manifold.FramedDiffeo hF) (hψ : ∀ p, ψ.homotopy p = 1)
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {a : Manifold.FramedMCG hF}
    (h : PBordFrGamma.IsMappingLoop γ M hF (fun x => j (ψ.toHomeomorph x)) a) :
    PBordFrGamma.IsMappingLoop γ M hF j
      (let c : Manifold.FramedMCG hF := QuotientGroup.mk ψ
       c * a * c⁻¹) := by
  obtain ⟨hK, hδ, φ, r', J, rfl, hJ, hinj, hd, h0, h1, hsupp, hint, hfr⟩ := h
  set χ := ψ.toHomeomorph.symm with hχ
  have hχs : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ χ := ψ.smooth_symm
  have hJt : ∀ t, ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) ∞ (J t) := fun t =>
    (hJ.comp (contMDiff_const.prodMk contMDiff_id) :)
  have hcomp : ∀ t x w, mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J t ∘ χ) x (F x w) =
      mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J t) (χ x) (F (χ x) w) := by
    intro t x w
    rw [mfderiv_comp x ((hJt t).mdifferentiableAt (by simp)) (hχs.mdifferentiableAt (by simp))]
    exact congrArg (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (J t) (χ x))
      (mfderiv_symm_apply_framing ψ hψ x w)
  refine ⟨hK, hδ, ψ * φ * ψ⁻¹, r', fun t => J t ∘ χ, rfl, ?_, fun t => (hinj t).comp χ.injective,
    ?_, ?_, ?_, ?_, fun s x i => hint s (χ x) i, ?_⟩
  · exact hJ.comp (contMDiff_fst.prodMk (hχs.comp contMDiff_snd))
  · intro t x v w e
    obtain ⟨v', rfl⟩ := (F x).surjective v
    obtain ⟨w', rfl⟩ := (F x).surjective w
    rw [hcomp, hcomp] at e
    rw [(F (χ x)).injective (hd t (χ x) e)]
  · intro x
    simpa [hχ] using h0 (χ x)
  · intro x
    change J 1 (χ x) = J 0 (χ (ψ.toHomeomorph (φ.toHomeomorph (χ x))))
    rw [hχ, Homeomorph.symm_apply_apply, h1]
  · rw [hsupp]
    ext z
    constructor
    · rintro ⟨⟨s, x⟩, rfl⟩
      exact ⟨(s, ψ.toHomeomorph x), by simp [hχ]⟩
    · rintro ⟨⟨s, x⟩, rfl⟩
      exact ⟨(s, χ x), rfl⟩
  · intro s ht x v
    have hh : (ψ * φ * ψ⁻¹).homotopy (⟨1 - s.1 1, ht⟩, x) =
        φ.homotopy (⟨1 - s.1 1, ht⟩, χ x) := by
      change (ψ.homotopy (_, χ x))⁻¹ * (φ.homotopy (_, χ x) * ψ.homotopy (_, _)) = _
      rw [hψ, hψ, inv_one, one_mul, mul_one]
    rw [hh, hcomp]
    exact hfr s ht (χ x) v

end BraidedDualizability
