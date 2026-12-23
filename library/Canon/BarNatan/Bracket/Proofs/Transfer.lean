/-
Invariance of the bracket over categories that map fully faithfully to `Cob³/l`.
-/
import Canon.BarNatan.Bracket.Proofs
import Canon.Lemmas.BarNatan.EmbeddedLocal.CubeOver

/-!
# Invariance of the bracket over a category above `Cob³/l`

Let a category have a fully faithful functor to the category `Cob³/l` of smoothings and abstract
cobordisms, such as the category of smoothings and embedded cobordisms modulo the local relations.
A cube in this category that lies over the cube of smoothings and saddles of a tangle diagram
flattens to a formal complex whose homotopy type depends only on the tangle.

## Main results

* `RefinedNotions.nonempty_iso_of_cubes`: the invariance theorem over such a category.
-/

open CategoryTheory BarNatan

namespace RefinedNotions

universe u

variable {A : Type u} [Category.{0} A] [Preadditive A] {s : List Bool} (G : A ⥤ Cob3l s.length)
  [G.Additive] [G.Full] [G.Faithful]

/-- **The invariance theorem for the bracket over a category above `Cob³/l`.**  Let two oriented
tangle diagrams represent the same oriented tangle, and let two cubes lie over the cubes of their
smoothings and saddles.  Then the formal complexes of the two cubes are isomorphic modulo homotopy,
whatever the orders of the crossings and of the states. -/
theorem nonempty_iso_of_cubes {T T' : OrientedTangleDiagram s}
    (h : (Quot.mk _ T : OrientedTangle s) = Quot.mk _ T')
    {X : T.State → A} {e : ∀ t t', X t ⟶ X t'} (he : IsCommCube e)
    (θ : ∀ t, G.obj (X t) ≅ Cob3l.of (T.smoothing t))
    (hθ : ∀ t t', IsCubeEdge t t' →
      G.map (e t t') ≫ (θ t').hom = (θ t).hom ≫ Cob3l.homMk (T.cubeCob t t'))
    {X' : T'.State → A} {e' : ∀ t t', X' t ⟶ X' t'} (he' : IsCommCube e')
    (θ' : ∀ t, G.obj (X' t) ≅ Cob3l.of (T'.smoothing t))
    (hθ' : ∀ t t', IsCubeEdge t t' →
      G.map (e' t t') ≫ (θ' t').hom = (θ' t).hom ≫ Cob3l.homMk (T'.cubeCob t t'))
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (lo' : LinearOrder T'.Crossing)
    (so' : LinearOrder T'.State) :
    Nonempty (Iso (C := KomH (Mat_ A))
      ⟨⟨cubeComplex e he lo so T.numNegative, finiteLength_cubeComplex e he lo so T.numNegative⟩⟩
      ⟨⟨cubeComplex e' he' lo' so' T'.numNegative,
        finiteLength_cubeComplex e' he' lo' so' T'.numNegative⟩⟩) := by
  obtain ⟨a⟩ := nonempty_komMapMat_cubeComplex_iso G T he θ hθ lo so
  obtain ⟨b⟩ := nonempty_komMapMat_cubeComplex_iso G T' he' θ' hθ' lo' so'
  obtain ⟨c⟩ := (nonempty_bracket_iso_of_rMove_proved T).2.2.2 T' _ h rfl lo so lo' so'
  exact (nonempty_komH_iso_iff_komMapMat G).2 ⟨(KomH.quotient _).mapIso a ≪≫ c ≪≫
    (KomH.quotient _).mapIso b.symm⟩

end RefinedNotions
