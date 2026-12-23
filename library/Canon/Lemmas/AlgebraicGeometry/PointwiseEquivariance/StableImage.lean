import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointAction
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Images of equivariant open immersions are stable
-/

noncomputable section

universe v u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

namespace ComplementaryLemmas

variable {S : Scheme.{u}} {G U X : Over S} [GrpObj G] [ModObj G X]

/-- The image of an open immersion is stable if the action restricts to it. -/
theorem isStableOpen_opensRange_of_comp_eq (j : U ⟶ X) [IsOpenImmersion j.left] (a : G ⊗ U ⟶ U)
    (ha : a ≫ j = G ◁ j ≫ γ[G, X]) : IsStableOpen G X j.left.opensRange := by
  have hr (z : (G ⊗ X).left) : (snd G X).left z ∈ Set.range j.left →
      (γ[G, X] : G ⊗ X ⟶ X).left z ∈ Set.range j.left := by
    intro hz
    have h := Scheme.Pullback.range_map G.hom U.hom G.hom X.hom (𝟙 G.left) j.left (𝟙 S)
      (by simp) (by simp)
    obtain ⟨w, rfl⟩ : z ∈ Set.range (𝟙 G ⊗ₘ j).left := by
      rw [Over.tensorHom_left]
      exact h ▸ ⟨⟨_, rfl⟩, hz⟩
    rw [id_tensorHom]
    exact ⟨a.left w, congrArg (fun f : G ⊗ U ⟶ X => f.left w) ha⟩
  have hinv : lift (fst G X ≫ ι[G]) γ[G, X] ≫ γ[G, X] = snd G X := by
    have h : γ[G, X] = fst G X • snd G X := by
      rw [Hom.smul_def, lift_fst_snd, Category.id_comp]
    show (fst G X ≫ ι[G]) • (γ[G, X] : G ⊗ X ⟶ X) = _
    rw [h, ← Hom.inv_def, inv_smul_smul]
  refine TopologicalSpace.Opens.ext (Set.ext fun z => ⟨fun hz => ?_, hr z⟩)
  have h := hr ((lift (fst G X ≫ ι[G]) γ[G, X]).left z)
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left,
    lift_snd, hinv] at h
  exact h hz

/-- The image of an equivariant open immersion is stable. -/
theorem isStableOpen_opensRange (j : U ⟶ X) [ModObj G U] [IsOpenImmersion j.left]
    [IsModHom G j] : IsStableOpen G X j.left.opensRange :=
  isStableOpen_opensRange_of_comp_eq j γ[G, U] (IsModHom.smul_hom (A := G) (f := j))

end ComplementaryLemmas
