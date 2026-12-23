import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.CuspDouble
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.FixedLine
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Ratio
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.WithBoundary
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.WitnessClasses
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph

/-!
# The adjoint torsion of a cusped manifold is unique up to sign

Two witnesses of the adjoint torsion differ by the torsion of the comparison of their
triangulations and by signs: the comparison carries the classes of the curves and of the tori to
the same multiples, and its torsion is a sign as the adjoint holonomy is unimodular and has flags
on the boundary tori.

## Main results

* `SpineCalculus.OneLoop.eq_or_eq_neg_of_isAdjointTorsion`
-/

noncomputable section

open Matrix TuraevViro TuraevViro.GluedTetrahedra
open scoped MatrixGroups

namespace SpineCalculus.OneLoop

open Singular Singular.LocalSystem SingularSubdivision

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The adjoint torsion of a cusped manifold is unique up to sign.**  Any two witnesses, with
any triangulations, paths and parallel sections, give the same number or opposite ones. -/
theorem eq_or_eq_neg_of_isAdjointTorsion {x₀ : M} {n : ℕ}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hT : T.IsTorusCusped) (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ)
    {z : T.Tet → ℂ} (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ)
    {γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)} {V : VertexLift T}
    (hρ : ∀ f, (V.mat f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))
    (c : Fin n ≃ T.Cusp) (L : Fin n → T.CuspLoop) (μ : Fin n → C(Circle, M))
    (hμ : ∀ i θ, μ i θ ∈ T.cuspTorus (c i)) (hL : ∀ i, (L i).Represents (μ i))
    (hτ : ∀ i, V.translation (L i) ≠ 0) {τ τ' : ℂ}
    (h : TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ)
    (h' : TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ') :
    τ = τ' ∨ τ = -τ' := by
  have hI := hT.1.1
  obtain ⟨D, γ₁, N, e, b, u, m, v, cu, ε, z₁, z₂, hA, hu0, hu, hloop, hz₁₂, rfl⟩ := h
  obtain ⟨D', γ₂, N', e', b', u', m', v', cu', ε', z₁', z₂', hA', hu0', hu', hloop', hz₁₂', rfl⟩ :=
    h'
  obtain ⟨g, hflag⟩ := exists_isFlagOn_cuspTori hI hz hdev γ₂
  have hline : ∀ i, ∃ (b : M) (l : Path b b), (∀ s, l s ∈ T.cuspTorus (c i)) ∧
      ∀ x y : Fin 3 → ℂ, x ≠ 0 →
        (ofRepresentation γ₂ (Hyperbolic.adjointPSL.comp ρ)).val (pathEdge l) x = x →
        (ofRepresentation γ₂ (Hyperbolic.adjointPSL.comp ρ)).val (pathEdge l) y = y →
        ∃ a : ℂ, y = a • x := fun i =>
    ⟨_, circlePath (μ i), fun _ => hμ i _, fun x y hx h₁ h₂ =>
      exists_eq_smul_of_represents hflag hρ (fun θ => Set.mem_iUnion.2 ⟨c i, hμ i θ⟩) (hL i) (hτ i)
        hx h₁ h₂⟩
  have hdet : ∀ a, ((Hyperbolic.adjointPSL.comp ρ) a : Matrix (Fin 3) (Fin 3) ℂ).det = 1 :=
    fun a => det_adjointPSL (ρ a)
  obtain ⟨P, a, hP, hcone, hh₁, hh₂⟩ := exists_chainMap_classes (Hyperbolic.adjointPSL.comp ρ) hdet
    (fun i => Peripheral.nonempty_homeomorph_cuspTorus hT (c i)) hline b b' hA hA' hu0 hu0' hu hu'
    hloop hloop' hz₁₂ hz₁₂'
  obtain ⟨-, s, hs⟩ := exists_twistedTorsion_eq_cone_mul D D' _ γ₁ γ₂ e e' b b' P hP a hh₁ hh₂
  have : Nonempty M := ⟨x₀⟩
  have := t2Space T
  have := TuraevViro.GluedTetrahedra.compactSpace T
  obtain ⟨hclosed, col, hcol, hcol0⟩ := Peripheral.exists_collar_iUnion_cuspTorus hI
  have := (nonempty_chartedSpace_of_completeStructure S).some
  have hsub : ∀ (D : TriangulationB M),
      (∀ i, ∀ x ∈ T.cuspTorus (c i), ∃ s ∈ D.faces, D.carrier s ⊆ T.cuspTorus (c i) ∧
        x ∈ D.carrier s) →
      ∀ x ∈ ⋃ h, T.cuspTorus h, ∃ s ∈ D.faces, D.carrier s ⊆ ⋃ h, T.cuspTorus h ∧
        x ∈ D.carrier s := fun D hD x hx => by
    obtain ⟨h, hxh⟩ := Set.mem_iUnion.1 hx
    obtain ⟨i, rfl⟩ := c.surjective h
    obtain ⟨s, hs, hsi, hxs⟩ := hD i x hxh
    exact ⟨s, hs, hsi.trans (Set.subset_iUnion _ (c i)), hxs⟩
  obtain ⟨s', hs'⟩ := exists_coneTorsion_eq_sign γ₂ (Hyperbolic.adjointPSL.comp ρ) hclosed
    (Peripheral.nonempty_iUnion_cuspTorus hI) col hcol hcol0 hdet
    (fun x => det_adjointPSL (g x)) hflag (T := D) (T' := D') (hsub D hA) (hsub D' hA')
  rw [hcone, hs'] at hs
  rw [hs]
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or s' with rfl | rfl <;>
    simp

end SpineCalculus.OneLoop

end
