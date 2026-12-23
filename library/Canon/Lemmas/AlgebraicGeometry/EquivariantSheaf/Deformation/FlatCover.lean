/-
The free cover is flat over a principal thickening.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Complexes
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.Thickening
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FreeCover

/-!
# The free cover over a principal thickening

When on every open `η` kills only its multiples, it kills only its multiples on free modules, so
the free cover is a natural flat cover of the thickening of modules.

## Main definitions and results

* `IsPrincipalThickening.isFlat_of_tot`, `IsPrincipalThickening.freeCoverFlat`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule DirectSum TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

/-- The counit of the free cover is an epimorphism. -/
theorem epi_freeCounit_app {P : Type} [Preorder P] {W : GradedRingDiagram P} (M : W.Modules) :
    Epi ((freeCounit ℂ W.Site).app M) :=
  { left_cancellation := fun φ ψ h => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
      ModuleCat.hom_ext <| LinearMap.ext fun x => by
        have h' := ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app B) h)
          (incl (corep ℂ) M B B (x ⊗ₜ 𝟙 B))
        have e : ((freeCounit ℂ W.Site).app M).hom.app B (incl (corep ℂ) M B B (x ⊗ₜ 𝟙 B)) = x :=
          (freeCounit_app_incl M B B x (𝟙 B)).trans
            (ConcreteCategory.congr_hom (M.obj.map_id B) x)
        exact (congrArg (φ.hom.app B) e).symm.trans (h'.trans (congrArg (ψ.hom.app B) e)) }

end AlgebraicGeometry.GradedRingDiagram

namespace AlgebraicGeometry.GradedRingDiagram.IsPrincipalThickening

variable {P : Type} [Preorder P] {W A : GradedRingDiagram P}
  {app : ∀ U, W.ring U →ₐ[ℂ] A.ring U} {η : ∀ U, W.ring U} {m : ℤ}
  (hη : IsPrincipalThickening app η m)

include hη

open scoped Classical in
/-- Multiplication by `η` on one weight. -/
theorem component_eta_smul (M : W.Modules) (B : W.Site) (z : Tot M B.pos) :
    DirectSum.component ℂ ℤ (fun d => M.obj.obj (⟨B.pos, d⟩ : W.Site)) B.wt (η B.pos • z) =
      M.obj.map (hη.actHom B) (DirectSum.component ℂ ℤ
        (fun d => M.obj.obj (⟨B.pos, d⟩ : W.Site)) (B.wt - m) z) :=
  component_smul η hη.mem_piece M B z

/-- A module on whose sums of weights `η` kills only its multiples is flat. -/
theorem isFlat_of_tot {M : W.Modules}
    (h : ∀ U (z : Tot M U), η U • z = 0 → ∃ z', η U • z' = z) :
    hη.moduleThickening.IsFlat M :=
  hη.isFlat_of_exists_eq fun B x hx => exists_map_globalMulHom_eq η hη.mem_piece h B x hx

/-- **The free cover is flat.** -/
theorem isFlat_freeCover (hann : ∀ U (f : W.ring U), f * η U = 0 → ∃ g, g * η U = f)
    (M : W.Modules) : hη.moduleThickening.IsFlat ((freeCover ℂ W.Site).obj M) := by
  refine hη.isFlat_of_tot fun U z hz => ?_
  have := free_tot_freeCover M U
  let b := Module.Free.chooseBasis (W.ring U) (Tot ((freeCover ℂ W.Site).obj M) U)
  have hc (i) : b.repr z i * η U = 0 := by
    have := congrArg (fun c => c i) (congrArg b.repr hz)
    simpa [mul_comm] using this
  choose g hg using fun i => hann U _ (hc i)
  refine ⟨∑ i ∈ (b.repr z).support, g i • b i, ?_⟩
  conv_rhs => rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm, hg]

/-- The free cover, as a natural flat cover. -/
def freeCoverFlat (hann : ∀ U (f : W.ring U), f * η U = 0 → ∃ g, g * η U = f) :
    hη.moduleThickening.Cover where
  F := freeCover ℂ W.Site
  η := freeCounit ℂ W.Site
  epi := epi_freeCounit_app
  isFlat M := hη.isFlat_freeCover hann M

end AlgebraicGeometry.GradedRingDiagram.IsPrincipalThickening

end
