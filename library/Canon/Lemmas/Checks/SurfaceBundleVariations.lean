/-
The tangent vectors of the space of connections on a bundle over a surface.
-/
import Canon.ChernSimons.Classical.SurfaceBundle
import Canon.Lemmas.ChernSimons.Prequantum.TwoForm
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.Gauge.ConnectionExists

/-!
# Translations of the space of connections

The connections on a principal bundle `P` over a closed surface form an affine space. Its
translations are the one-forms on the surface with values in the adjoint bundle: smooth families
`α p` of one-forms on the surface with values in the Lie algebra, for the points `p` of `P`, with
`α (p g) = Ad g⁻¹ (α p)`.

## Main results

* `Checks.exists_surfaceVariation_iff`: the translations.
-/

open Bundle MulOpposite ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace Checks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The translations of the space of connections on `P` are the one-forms `α` on the surface with
values in the adjoint bundle, pulled back to the total space. -/
theorem exists_surfaceVariation_iff (P : SurfaceBundle I G)
    (η : ∀ p : P.bundle.E, TangentSpace P.IQ p →L[ℝ] GroupLieAlgebra I G) :
    (∃ a : P.Variation, a.1 = η) ↔
      ContMDiff P.IQ.tangent 𝓘(ℝ, E) ∞
        (fun v : TangentBundle P.IQ P.bundle.E => @id E (η v.1 v.2)) ∧
      ∃ α : P.bundle.E → EuclideanSpace ℝ (Fin 2) →L[ℝ] GroupLieAlgebra I G,
        (∀ (g : G) p v, α (op g • p) v = LieGroup.adjoint I G g⁻¹ (α p v)) ∧
          ∀ p v, η p v = α p (mfderiv P.IQ (𝓡 2) P.bundle.proj p v) := by
  have htr (g : G) (p : P.bundle.E) (v : TangentSpace P.IQ p) :
      (mfderiv P.IQ (𝓡 2) P.bundle.proj (op g • p)
        (mfderiv P.IQ P.IQ (fun q : P.bundle.E => op g • q) p v) : EuclideanSpace ℝ (Fin 2)) =
        mfderiv P.IQ (𝓡 2) P.bundle.proj p v := by
    have h := mfderiv_comp_apply_of_eq (g := P.bundle.proj) (f := fun q : P.bundle.E => op g • q) p
      (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
      ((P.isSmooth.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp)) rfl v
    rw [show P.bundle.proj ∘ (fun q : P.bundle.E => op g • q) = P.bundle.proj from
      funext fun q => P.bundle.proj_smul _ q] at h
    exact h.symm
  refine ⟨?_, fun ⟨hs, α, hα, h⟩ => ?_⟩
  · rintro ⟨a, rfl⟩
    have hver (p : P.bundle.E) {v w : TangentSpace P.IQ p}
        (h : (mfderiv P.IQ (𝓡 2) P.bundle.proj p v : EuclideanSpace ℝ (Fin 2)) =
          mfderiv P.IQ (𝓡 2) P.bundle.proj p w) : a.1 p v = a.1 p w := by
      obtain ⟨ξ, hξ⟩ := SurfaceBundle.exists_eq_mfderiv_orbit p (u := v - w)
        ((map_sub _ _ _).trans (sub_eq_zero.2 h))
      refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans ?_)
      exact (congrArg (a.1 p) hξ).symm.trans (SurfaceBundle.variation_vertical a p ξ)
    have hL (p : P.bundle.E) : ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] P.EQ,
        ∀ v, (mfderiv P.IQ (𝓡 2) P.bundle.proj p (L v) : EuclideanSpace ℝ (Fin 2)) = v := by
      let D : P.EQ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv P.IQ (𝓡 2) P.bundle.proj p
      obtain ⟨L, hL⟩ := D.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.2 (P.isSmooth.surjective_mfderiv_proj p))
      exact ⟨L, fun v => DFunLike.congr_fun hL v⟩
    choose L hL using hL
    refine ⟨SurfaceBundle.variation_contMDiff a, fun p => (a.1 p).comp (L p), fun g p v => ?_,
      fun p v => hver p (hL p _).symm⟩
    refine Eq.trans (hver _ ((hL _ v).trans ((hL p v).symm.trans (htr g p (L p v)).symm))) ?_
    exact SurfaceBundle.variation_equivariant a g p (L p v)
  · obtain ⟨A, hA⟩ := P.isSmooth.nonempty_connections
    refine ⟨⟨η, SurfaceBundle.mem_direction_of_contMDiff ⟨A, hA⟩ hs (fun g p v => ?_)
      fun p ξ => ?_⟩, rfl⟩
    · refine (h _ _).trans ((congrArg (α (op g • p)) (htr g p v)).trans ((hα g p _).trans ?_))
      exact congrArg (LieGroup.adjoint I G g⁻¹) (h p v).symm
    · refine (h p _).trans ((congrArg (α p) ?_).trans (map_zero (α p)))
      have h₁ := mfderiv_comp_apply_of_eq (g := P.bundle.proj) (f := fun a : G => op a • p) 1
        (P.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
        ((P.isSmooth.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
          (by simp)) (one_smul _ p) ξ
      rw [show P.bundle.proj ∘ (fun a : G => op a • p) = fun _ => P.bundle.proj p from
        funext fun a => P.bundle.proj_smul _ p, mfderiv_const] at h₁
      exact h₁.symm

end Checks
