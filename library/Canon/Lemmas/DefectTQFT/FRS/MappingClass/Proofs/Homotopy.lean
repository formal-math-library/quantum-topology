/-
Isotopies of surfaces with given germs at marked points, from homotopies.
-/
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Rays
import Canon.Lemmas.Surface.MarkedIsotopy.Proofs.Homotopy

/-!
# Isotopies with given germs at marked points

Let a smooth isotopy `ψ` of a surface end, near finitely many marked points, at a diffeomorphism
`φ`.  If what is left of `φ` is homotopic to the identity, with contractible tracks near the marked
points, then `φ` is the end of a smooth isotopy which agrees with `ψ` near the marked points.

## Main results

* `Surface.exists_isotopy_eq_near_marked`.
-/

open Set Function Filter Topology Manifold
open StableMappingClass.EarleEells StatementNotions.OpenModuli
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]

/-- **An isotopy with given germs at the marked points**, from a homotopy. -/
theorem exists_isotopy_eq_near_marked (o : Manifold.Orientation (𝓡∂ 2) S) {P : Set S}
    (hP : P.Finite) (hPi : P ⊆ (𝓡∂ 2).interior S) {φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S}
    {ψ : ℝ → S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun z : ℝ × S => ψ z.1 z.2)
    (hψ0 : ψ 0 = Diffeomorph.refl (𝓡∂ 2) S ∞) (hψ1 : ∀ p ∈ P, ∀ᶠ x in 𝓝 p, ψ 1 x = φ x)
    {F : I × S → S} (hF : Continuous F) (h0 : ∀ x, F (0, x) = x)
    (h1 : ∀ x, F (1, x) = (ψ 1).symm (φ x))
    (hFb : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary S, F (t, x) ∈ (𝓡∂ 2).boundary S)
    (hFP : ∀ t, ∀ x ∉ P, F (t, x) ∉ P)
    (htrack : ∀ p ∈ P, ∃ᶠ x in 𝓝[≠] p, ∃ G : C(I × I, S), (∀ t, G (0, t) = F (t, x)) ∧
      (∀ t, G (1, t) = x) ∧ (∀ s, G (s, 0) = x ∧ G (s, 1) = x) ∧ ∀ w, G w ∉ P) :
    ∃ Ψ : ℝ → S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S => Ψ z.1 z.2) ∧
      Ψ 0 = Diffeomorph.refl (𝓡∂ 2) S ∞ ∧ Ψ 1 = φ ∧
      (∀ p ∈ P, ∀ᶠ x in 𝓝 p, ∀ t, Ψ t x = ψ t x) ∧
      ∀ x ∈ (𝓡∂ 2).boundary S, (∀ t, F (t, x) = x) → ∀ t, Ψ t x = ψ t x := by
  obtain ⟨U, hU, hPU, M, hM0, hM1, hMK⟩ := exists_mem_isotopyGroup_of_homotopy o hP hPi
    (φ := φ.trans (ψ 1).symm)
    (fun p hp => (hψ1 p hp).mono fun x hx => (ψ 1).injective
      (((ψ 1).apply_symm_apply (φ x)).trans hx.symm)) hF h0 h1 hFb hFP htrack
  refine ⟨fun t => (member M t).trans (ψ t), hψ.comp (contMDiff_fst.prodMk M.contMDiff_toFun),
    Diffeomorph.ext fun x => ?_, Diffeomorph.ext fun x => ?_, fun p hp => ?_, fun x hx hF t => ?_⟩
  · show ψ 0 (M.toFun (0, x)) = x
    rw [hM0, hψ0]
    rfl
  · show ψ 1 (M.toFun (1, x)) = φ x
    rw [hM1]
    exact (ψ 1).apply_symm_apply (φ x)
  · exact eventually_of_mem (hU.mem_nhds (hPU hp)) fun x hx t =>
      congrArg (ψ t) (hMK t x (Or.inl hx))
  · exact congrArg (ψ t) (hMK t x (Or.inr ⟨hx, hF⟩))

end Surface

end
