/-
Common restrictions of two families.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts

/-!
# Common restrictions of two families

## Main results

* `ClassicalLanglands.exists_common_restriction`: families over parts that meet.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry
open CategoryTheory.Functor CategoryTheory.Functor.IsFiberedInGroupoids

namespace ClassicalLanglands

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B} [p.IsFiberedInGroupoids]

/-- Two families over parts of a family that meet in its base have a common member. -/
theorem exists_common_restriction {c d t : 𝒳} (ψ : c ⟶ t) (χ : d ⟶ t)
    (h : (Set.range (p.map ψ).left ∩ Set.range (p.map χ).left).Nonempty) :
    ∃ e : 𝒳, Nonempty (p.obj e).left ∧ Nonempty (e ⟶ c) ∧ Nonempty (e ⟶ d) := by
  obtain ⟨_, ⟨s, rfl⟩, s', hs⟩ := h
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback s s' hs.symm
  let P : Over B := Over.mk (pullback.fst (p.map ψ).left (p.map χ).left ≫ (p.obj c).hom)
  let f : P ⟶ p.obj c := Over.homMk (pullback.fst _ _)
  let g : P ⟶ p.obj d := Over.homMk (pullback.snd _ _) (by
    rw [← Over.w (p.map χ), ← pullback.condition_assoc, Over.w]
    rfl)
  obtain ⟨l, -, -⟩ := existsUnique_lift χ (restrictMap p c f ≫ ψ)
    (eqToHom (restrict_obj p c f) ≫ g) (by
      rw [p.map_comp, map_restrictMap, Category.assoc, Category.assoc]
      exact congrArg _ (Over.OverMorphism.ext pullback.condition.symm))
  exact ⟨restrict p c f, (restrict_obj p c f).symm ▸ ⟨z⟩, ⟨restrictMap p c f⟩, ⟨l⟩⟩

end ClassicalLanglands
