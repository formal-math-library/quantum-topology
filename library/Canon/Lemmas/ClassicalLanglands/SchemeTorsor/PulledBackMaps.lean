import Canon.ClassicalLanglands.TorsorMap

/-!
# Maps between inverse images of torsors

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_pullback_mapOver`: inverse images along maps of the base.
* `AlgebraicGeometry.SchemeTorsor.MapOver.exists_pullback_comp`: the source of a map has the same
  inverse images as its target.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G Y V V' : Over B} [GrpObj G]

/-- Inverse images of a torsor along maps over its base. -/
theorem exists_pullback_mapOver (T : SchemeTorsor G Y) {v : V ⟶ Y} {v' : V' ⟶ Y} {g : V' ⟶ V}
    (h : g ≫ v = v') : ∃ l : MapOver g (T.pullback v') (T.pullback v),
      l.hom ≫ T.pullbackFst v = T.pullbackFst v' :=
  ⟨(MapOver.ofPullback T v).lift (.ofPullback T v') g h, MapOver.lift_hom_fst _ _ _ h⟩

/-- An inverse image of the source of a map is one of its target. -/
theorem MapOver.exists_pullback_comp {Y₀ : Over B} {T : SchemeTorsor G Y} {T₀ : SchemeTorsor G Y₀}
    {q : Y ⟶ Y₀} (θ : MapOver q T T₀) {v : V ⟶ Y} {v₀ : V ⟶ Y₀} (h : v ≫ q = v₀) :
    ∃ l : MapOver (𝟙 V) (T₀.pullback v₀) (T.pullback v),
      l.hom ≫ T.pullbackFst v ≫ θ.hom = T₀.pullbackFst v₀ :=
  ⟨((MapOver.ofPullback T v).compOver θ h).lift (.ofPullback T₀ v₀) (𝟙 V) (Category.id_comp _),
    MapOver.lift_hom_fst _ _ _ (Category.id_comp _)⟩

end AlgebraicGeometry.SchemeTorsor
