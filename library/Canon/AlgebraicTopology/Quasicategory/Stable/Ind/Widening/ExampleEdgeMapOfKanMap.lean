import Canon.AlgebraicTopology.Quasicategory.Stable.Ind

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

noncomputable section

namespace SSet.StableIndExample

/-- The `1`-simplex of `T∞ = N_Δ(Kan)` of a map `f : K ⟶ L` of Kan complexes: the simplicially
enriched functor on the thickening of `[1]` with objects `K`, `L`, hom component `0 ⟶ 1` constant
at `f`, identities on `0 ⟶ 0` and `1 ⟶ 1` (the hom object `1 ⟶ 0` is empty).
Constructed; no source prints it.
Catalogue: ht-def-ind-category. -/
def edgeOfKanMap {K L : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y}
    (f : K ⟶ L) : kanComplexNerve.{u} _⦋1⦌ where
  obj i := (ComposableArrows.mk₁ f).obj i.as.down
  map i j := if h : i.as.down ≤ j.as.down then
      toUnit _ ≫ eHomEquiv SSet ((ComposableArrows.mk₁ f).map (homOfLE h))
    else
      { app := fun _ => ↾fun x => absurd (SimplicialThickening.Path.le
          ((show ComposableArrows (i ⟶ j) _ from x).obj 0)) h
        naturality := fun _ _ _ => by
          ext x
          exact absurd (SimplicialThickening.Path.le
            ((show ComposableArrows (i ⟶ j) _ from x).obj 0)) h }
  map_id i := by
    rw [dif_pos le_rfl, show homOfLE (le_refl i.as.down) = 𝟙 i.as.down from rfl,
      (ComposableArrows.mk₁ f).map_id, eHomEquiv_id, ← Category.assoc, comp_toUnit,
      toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  map_comp i j k := by
    by_cases h : i.as.down ≤ j.as.down ∧ j.as.down ≤ k.as.down
    · rw [dif_pos (h.1.trans h.2), dif_pos h.1, dif_pos h.2,
        show homOfLE (h.1.trans h.2) = homOfLE h.1 ≫ homOfLE h.2 from rfl,
        (ComposableArrows.mk₁ f).map_comp, eHomEquiv_comp, comp_toUnit_assoc,
        ← tensorHom_comp_tensorHom,
        show toUnit _ ⊗ₘ toUnit _ = toUnit _ ≫ (λ_ (𝟙_ SSet.{u})).inv from
          CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (toUnit_unique _ _),
        Category.assoc, Category.assoc]
    · ext _ ⟨x, y⟩
      exact (h ⟨ULift.down_le.mpr (SimplicialThickening.Path.le
          ((show ComposableArrows (i ⟶ j) _ from x).obj 0)),
        ULift.down_le.mpr (SimplicialThickening.Path.le
          ((show ComposableArrows (j ⟶ k) _ from y).obj 0))⟩).elim

/-- The map of Kan complexes that `SSet.kanComplexNerve.edgeMapOfEdge` reads off the edge of
`T∞` of a map `f : K ⟶ L` is `f`: the value of the construction at the edge of any map of Kan
complexes.
Catalogue: ht-def-ind-category. -/
theorem edgeMapOfEdge_edgeOfKanMap
    {K L : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y} (f : K ⟶ L) :
    kanComplexNerve.edgeMapOfEdge (Edge.mk (edgeOfKanMap f) rfl rfl) = f.hom := by
  have hm : (edgeOfKanMap f).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = toUnit _ ≫ eHomEquiv SSet f := by
    simp only [edgeOfKanMap]
    rfl
  have hv : ∀ x, ((edgeOfKanMap f).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (Opposite.op ⦋0⦌) x =
      SimplicialCategory.homEquiv' K L f := fun x => by
    rw [hm]
    rfl
  unfold kanComplexNerve.edgeMapOfEdge kanComplexNerve.edgeMap
  erw [hv, Equiv.symm_apply_apply]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Non-degeneracy: the construction tells maps apart. Two maps `f`, `g : K ⟶ L` of Kan complexes
whose edges of `T∞` have the same underlying map under `SSet.kanComplexNerve.edgeMapOfEdge` are
equal; so the value is not a constant (an identity or a default map).
Catalogue: ht-def-ind-category. -/
theorem edgeMapOfEdge_edgeOfKanMap_injective
    {K L : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y} (f g : K ⟶ L)
    (h : kanComplexNerve.edgeMapOfEdge (Edge.mk (edgeOfKanMap f) rfl rfl) =
      kanComplexNerve.edgeMapOfEdge (Edge.mk (edgeOfKanMap g) rfl rfl)) :
    f = g := by
  rw [edgeMapOfEdge_edgeOfKanMap, edgeMapOfEdge_edgeOfKanMap] at h
  exact ObjectProperty.hom_ext _ h

end SSet.StableIndExample
