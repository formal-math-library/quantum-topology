import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic

/-!
# The v-site of the powers of a space

`ComplementaryLemmas.GroupSite.powers` is the v-site with an affinoid space `X^T`, a point, for every
nonempty set `T`. The maps `X^T → X^S` are given by the maps `S → T`, and every space has the same
functions. The product of `X^S` and `X^T` is `X^(S ⊔ T)`, and its projections are not pro-étale.
-/

open CategoryTheory Opposite Limits Topology

namespace ComplementaryLemmas.GroupSite

open AlgebraicGeometry.Perfectoid

/-- The category of the powers `X^T` of a space `X`, with `T` a nonempty set. -/
abbrev Power : Type 1 := (ObjectProperty.FullSubcategory fun T : Type => Nonempty T)ᵒᵖ

/-- The power `X^T`. -/
abbrev power (T : Type) [Nonempty T] : Power := op ⟨T, inferInstance⟩

/-- The v-site of the powers `X^T`. Each is affinoid with one point and the functions `ℤ`, and the
open immersions are the isomorphisms. -/
def powers : PerfdData.{1, 0, 0} Power where
  space := (Functor.const _).obj (TopCat.of PUnit)
  ring := (Functor.const _).obj (CommRingCat.of ℤ)
  IsAffinoid _ := True
  openImmersion := MorphismProperty.isomorphisms _
  isOpenEmbedding _ _ := by
    simpa using (IsOpenEmbedding.id : IsOpenEmbedding (id : PUnit → PUnit))
  compactSpace _ := inferInstanceAs (CompactSpace PUnit)
  exists_point {X Y Z} f g x y _ := ⟨power PUnit, PUnit.unit,
    Quiver.Hom.op (ObjectProperty.homMk (TypeCat.ofHom fun _ => PUnit.unit)),
    Quiver.Hom.op (ObjectProperty.homMk (TypeCat.ofHom fun _ => PUnit.unit)), rfl, rfl, rfl⟩

end ComplementaryLemmas.GroupSite
