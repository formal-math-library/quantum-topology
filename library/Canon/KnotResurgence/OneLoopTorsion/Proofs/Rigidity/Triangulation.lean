/-
Rigidity at the cusps of a truncated ideal triangulation.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.CirclePath
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.CuspCover
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.ParallelVector
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Rigidity.Rigid

/-!
# Rigidity of a truncated triangulation

For a complete structure of finite volume on the interior, crossed homomorphisms orthogonal to
fixed vectors at curves of non-trivial holonomy, one on each cusp torus, are principal.

## Main results

* `SpineCalculus.Peripheral.exists_eq_sub_of_traceForm`
-/

noncomputable section

open Matrix TuraevViro TuraevViro.GluedTetrahedra Hyperbolic
open SpineCalculus.InfinitesimalRigidity SpineCalculus.OneLoop
open scoped MatrixGroups

namespace SpineCalculus.Peripheral

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **Infinitesimal rigidity of a complete structure of finite volume.** -/
theorem exists_eq_sub_of_traceForm (hO : T.IsOrientedIdeal) (S : CompleteStructure (Interior T))
    (hvol : S.volume < ⊤) {x₀ : Interior T}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hS : S.IsHolonomy (ρ.comp (FundamentalGroup.map incl x₀)))
    {γ : ∀ t, Path.Homotopic.Quotient (x₀ : M) (T.centre t)} {V : VertexLift T}
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))
    {n : ℕ} (k : Fin n ≃ T.Cusp) (μ : Fin n → C(Circle, M))
    (hμ : ∀ i θ, μ i θ ∈ T.cuspTorus (k i))
    (d : ∀ i, Path.Homotopic.Quotient (x₀ : M) (μ i 1))
    (hne : ∀ i, ρ (FundamentalGroup.fromPath
      (((d i).trans (Path.Homotopic.Quotient.mk (circlePath (μ i)))).trans (d i).symm)) ≠ 1)
    (P : Fin n → Fin 3 → ℂ) (hP0 : ∀ i, P i ≠ 0)
    (hP : ∀ i, (adjointPSL (ρ (FundamentalGroup.fromPath
      (((d i).trans (Path.Homotopic.Quotient.mk (circlePath (μ i)))).trans (d i).symm))) :
        Matrix (Fin 3) (Fin 3) ℂ) *ᵥ P i = P i)
    (C : FundamentalGroup M x₀ → Fin 3 → ℂ)
    (hC : ∀ g h, C (g * h) = C g + (adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ C h)
    (htr : ∀ i, traceForm (C (FundamentalGroup.fromPath
      (((d i).trans (Path.Homotopic.Quotient.mk (circlePath (μ i)))).trans (d i).symm)))
        (P i) = 0) :
    ∃ w, ∀ g, C g = (adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w - w := by
  have hI : ∀ t a, T.ideal t a := hO.1
  have hfix : ∀ (h : T.Cusp) (y : M) (c : Path.Homotopic.Quotient (x₀ : M) y),
      y ∈ T.cuspTorus h → ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
        ∀ η : Path y y, (∀ u, η u ∈ T.cuspTorus h) → ∀ A : SL(2, ℂ),
          (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (conjugateLoop c η) →
            (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = w ∨
              (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = -w := by
    intro h y c hy
    have hsurf : ∀ z ∈ T.cuspTorus h, z ∈ T.truncationSurface := fun z hz =>
      iUnion_cuspTorus hI ▸ Set.mem_iUnion.2 ⟨h, hz⟩
    have hy' : y ∈ Set.range (surfaceMap T) := (range_surfaceMap hI).symm ▸ hsurf y hy
    exact ⟨parallelVector γ V ρ hy' c, parallelVector_ne_zero hy' c, fun η hη A hA =>
      mulVec_parallelVector hρ hI η (fun u => hsurf _ (hη u)) hy' c A hA⟩
  obtain ⟨H, ht, hsys, hlink⟩ := exists_isCuspSystem S ρ hO hvol hS hfix
  obtain ⟨p, -⟩ := (isQuotientMap_spacePoint (T := T)).surjective (x₀ : M)
  have : Nonempty T.Cusp := ⟨T.cuspAt p.1 0⟩
  refine exists_eq_sub_of_cuspSystem S x₀ hS (surjective_map_of_deformation (pushInward hO)
    (pushInward_zero hO) (fun s z hz => pushInward_mem hO s z hz) x₀) hsys C hC fun h => ?_
  obtain ⟨i, rfl⟩ := k.surjective h
  exact ⟨_, P i, hne i, hlink (k i) _ (hμ i 1) (d i) _ (fun u => hμ i _), hP i, hP0 i, htr i⟩

end SpineCalculus.Peripheral

end
