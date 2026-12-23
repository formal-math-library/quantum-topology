import Canon.Lemmas.AlgebraicGeometry.QuotientStack.EquivariantTorsors
import Canon.Lemmas.AlgebraicGeometry.SmoothSections
import Canon.Lemmas.MainEquivalence.Isogeny.InducedIntegral

/-!
# Étale local sections of torsors

The total space of a torsor under a smooth group is smooth over the test scheme, so it has sections
over an étale covering of the test scheme.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Smooth G.hom]

/-- **Torsors under a smooth group have sections over an étale covering.** -/
theorem exists_mem_etaleTopology_section (a : Bun (𝟙_ (Over B)) G) :
    ∃ R ∈ Scheme.etaleTopology.over B a.base, ∀ ⦃T : Over B⦄ (f : T ⟶ a.base), R f →
      ∃ s : T ⟶ a.torsor.tot, s ≫ totalProj.app a = f := by
  have := a.torsor.smooth_proj
  have := a.torsor.surjective
  let q : (𝟙_ (Over B) ⊗ a.base) ⟶ a.base := snd _ _
  have : IsIso q := inferInstanceAs (IsIso (λ_ a.base).hom)
  have : IsIso q.left := inferInstanceAs (IsIso ((Over.forget B).map q))
  have : Smooth (a.torsor.proj ≫ q).left := inferInstanceAs (Smooth (a.torsor.proj.left ≫ q.left))
  have : Surjective (a.torsor.proj ≫ q).left :=
    inferInstanceAs (Surjective (a.torsor.proj.left ≫ q.left))
  refine ⟨_, Smooth.generate_mem_etaleTopology_over (a.torsor.proj ≫ q), ?_⟩
  rintro T _ ⟨_, s, _, ⟨⟩, hs⟩
  exact ⟨s, hs⟩

end ClassicalLanglands.Bun
