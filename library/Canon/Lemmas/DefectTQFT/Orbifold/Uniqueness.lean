/-
An orbifold of a Reshetikhin–Turaev theory is determined up to exactly one isomorphism.
-/
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev
import Canon.Lemmas.FurtherTheory.DefectTQFT.ClosedTriangulation

/-!
# Uniqueness of orbifold theories

An orbifold of a theory is given by its description: the spaces are limits over triangulations, and
the maps are induced by state sums.  So two orbifolds by one datum are isomorphic in exactly one
way.

## Main results

* `DefectTQFT.OrbifoldRTTheory.existsUnique_iso`: the isomorphism, natural in all bordisms.
-/

open BordismB CategoryTheory MonoidalCategory DGGPR
open FurtherTheory.BordismStateSum (nonempty_orderedTriangulation)

universe v u

namespace DefectTQFT

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **An orbifold of a theory is determined up to exactly one isomorphism**: the spaces of two
orbifolds by one datum are isomorphic over those of the triangulated surfaces in exactly one way,
and this is natural in all bordisms. -/
theorem OrbifoldRTTheory.existsUnique_iso {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r}
    (O O' : OrbifoldRTTheory D Z) :
    ∃! e : ∀ S, O.obj S ≅ O'.obj S, (∀ S τ, (e S).hom ≫ O'.incl S τ = O.incl S τ) ∧
      ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S'),
        O.map W ≫ (e S').hom = (e S).hom ≫ O'.map W := by
  have ext (P : OrbifoldRTTheory D Z) {S : ExtendedSurface} {A : ModuleCat.{v} k}
      {f g : A ⟶ P.obj S} (h : ∀ τ, f ≫ P.incl S τ = g ≫ P.incl S τ) : f = g :=
    (P.existsUnique_lift S A (fun τ => g ≫ P.incl S τ) fun τ τ' =>
      ⟨(P.incl_transition S τ τ').1, fun t G hG => (Category.assoc _ _ _).trans
        (congrArg (g ≫ ·) ((P.incl_transition S τ τ').2 t G hG))⟩).unique h fun _ => rfl
  choose f hf _ using fun S => O'.existsUnique_lift S (O.obj S) (O.incl S) (O.incl_transition S)
  choose g hg _ using fun S => O.existsUnique_lift S (O'.obj S) (O'.incl S) (O'.incl_transition S)
  replace hf : ∀ S τ, f S ≫ O'.incl S τ = O.incl S τ := hf
  replace hg : ∀ S τ, g S ≫ O.incl S τ = O'.incl S τ := hg
  refine ⟨fun S => ⟨f S, g S, ext O fun τ => ?_, ext O' fun τ => ?_⟩, ⟨hf, fun {S S'} W => ?_⟩,
    fun e he => funext fun S => Iso.ext (ext O' fun τ => (he.1 S τ).trans (hf S τ).symm)⟩
  · rw [Category.assoc, hg, hf, Category.id_comp]
  · rw [Category.assoc, hf, hg, Category.id_comp]
  · obtain ⟨τ⟩ := nonempty_orderedTriangulation S.surface
    refine ext O' fun τ' => ?_
    obtain ⟨⟨t, G, hG⟩, h⟩ := O.map_incl W τ τ'
    rw [Category.assoc, hf, Category.assoc, h t G hG, (O'.map_incl W τ τ').2 t G hG,
      ← Category.assoc, hf]

end DefectTQFT
