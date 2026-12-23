import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet.ExcisivePresheafWidening.KanExtension

/-- The excluded instance, the dropped assumption: `Δ[1]` is not a Kan complex: the horn
`Λ[2, 0]` with vertices `0, 1, 0` (faces `0 → 1` and `0 → 0`) has no filler, as
`[2] → [1]`, `0, 1, 2 ↦ 0, 1, 0` is not monotone. Written out again after the helper of the same
name in the checks of `Canon.AlgebraicTopology.Quasicategory.Exodromy`. -/
theorem not_kanComplex_stdSimplex_one : ¬ KanComplex (Δ[1] : SSet.{u}) := by
  intro h
  rw [KanComplex.iff] at h
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ Δ[1]) := fun j _ =>
    if j = 1 then SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) else 𝟙 _
  have key : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) =
      SSet.stdSimplex.δ 1 ≫ 𝟙 Δ[1] := by
    rw [Category.comp_id]
    refine (SSet.stdSimplex.map_comp _ _).symm.trans (congrArg _ ?_)
    ext i
    fin_cases i
    rfl
  have hf : horn.IsCompatible f := by
    refine (horn.isCompatible_iff (n := 0) f).2 ?_
    intro j k hj hk hjk
    have e : j = 1 ∧ k = 2 := by revert j k; decide
    obtain ⟨rfl, rfl⟩ := e
    exact key
  obtain ⟨φ, hφ⟩ := h f hf
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.map_surjective φ
  have h1 : SimplexCategory.δ 1 ≫ g = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 1 (by decide)).trans rfl))
  have h2 : SimplexCategory.δ 2 ≫ g = 𝟙 _ :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 2 (by decide)).trans (SSet.stdSimplex.map_id _).symm))
  have a : g.toOrderHom 1 = 1 := congrArg (fun h => h.toOrderHom 1) h2
  have b : g.toOrderHom 2 = 0 := congrArg (fun h => h.toOrderHom 1) h1
  have := g.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [a, b] at this
  exact absurd this (by decide)

/-- `f^*` at the excluded instance: along `𝟙 Δ[1]` it is the identity of `Fun(Δ[1], C)`. -/
theorem restrictAlong_id_stdSimplex_one (C : SSet.{u}) :
    restrictAlong (𝟙 (Δ[1] : SSet.{u})) C = 𝟙 _ := by
  simp [restrictAlong]

/-- The declaration at the excluded instance: a left Kan extension along `𝟙 Δ[1]`, the map of a
simplicial set that is not a Kan complex, into any quasi-category `C` (the identity). -/
theorem nonempty_leftKanExtension_id_stdSimplex_one (C : SSet.{u}) [Quasicategory C] :
    Nonempty (LeftKanExtension (𝟙 (Δ[1] : SSet.{u})) C) := by
  refine ⟨⟨𝟙 _, ?_⟩⟩
  rw [restrictAlong_id_stdSimplex_one]
  exact Bicategory.Adjunction.id _

/-- The declaration at the excluded instance: a right Kan extension along `𝟙 Δ[1]`, the map of a
simplicial set that is not a Kan complex, into any quasi-category `C` (the identity). -/
theorem nonempty_rightKanExtension_id_stdSimplex_one (C : SSet.{u}) [Quasicategory C] :
    Nonempty (RightKanExtension (𝟙 (Δ[1] : SSet.{u})) C) := by
  refine ⟨⟨𝟙 _, ?_⟩⟩
  rw [restrictAlong_id_stdSimplex_one]
  exact Bicategory.Adjunction.id _

/-- At a named quasi-category, `C = N(0 < 1)`: both Kan extensions along `𝟙 Δ[1]` exist. -/
theorem nonempty_kanExtensions_nerve_fin_two :
    Nonempty (LeftKanExtension (𝟙 (Δ[1] : SSet.{0})) (nerve (Fin 2))) ∧
      Nonempty (RightKanExtension (𝟙 (Δ[1] : SSet.{0})) (nerve (Fin 2))) :=
  ⟨nonempty_leftKanExtension_id_stdSimplex_one _, nonempty_rightKanExtension_id_stdSimplex_one _⟩

end SSet.ExcisivePresheafWidening.KanExtension
