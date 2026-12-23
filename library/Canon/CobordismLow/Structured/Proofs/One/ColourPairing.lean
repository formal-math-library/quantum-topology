import Canon.CobordismLow.Structured.Proofs.Frames.Orbits
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Canon.CobordismLow.Structured.Proofs.One.FramePairing

/-!
# Continuous framed bordisms and singular colours modulo the orthogonal group of the line

The pairing of continuous framed bordisms and singular colours gives a map out of their orbits.
After restricting smooth families and simplices on extended simplices to topological simplices,
it is the map from framed bordisms and points to bordisms with fields of classes.

## Main definitions

* `CobordismLow.DimensionOne.singColourModObj P`: the singular group acting on singular colours.
* `CobordismLow.DimensionOne.colourPairMap P`: its map out of the orbits.

## Main results

* `CobordismLow.DimensionOne.isModHom_toContBord_app`: restriction of smooth families is
  equivariant.
* `CobordismLow.DimensionOne.map_colourPairMap`: the comparison with `frameFieldMap`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow.DimensionOne

attribute [local instance] framedBordModObj framedBordIsModHom

attribute [local instance] contModObj isModHom_contBord_map

variable (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]

/-- The singular group of the line acts on the singular colours through its constants. -/
noncomputable abbrev singColourModObj : ModObj
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
    (singColourSSet P) :=
  constModObj (singColourAction P)

attribute [local instance] singColourModObj

/-- Restriction of smooth families to topological simplices is equivariant. -/
theorem isModHom_toContBord_app (d : Index) : IsModHom
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
    (toContBord.app d) :=
  (isModHom_iff_smulApp
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
    _ _ _).2 fun c g x => by
    refine (toOfDim_rotate (a := c.unop) g x).trans ?_
    refine congrArg (fun γ => (⟨(FramedTuple.toOfDim (a := c.unop) x).family,
      Framing.changeBy γ (FramedTuple.toOfDim (a := c.unop) x).str⟩ :
        StructuredFamily (framingStructure 1) _ _ c.unop)) ?_
    exact ContinuousMap.ext fun s => apply_eq_signOf g _

/-- The map from the orbits of framed bordisms and singular colours to the bordisms with fields
of classes. -/
noncomputable def colourPairMap :
    PairOrbit.diagram
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
        contBord (singColourSSet P) ⟶
      fieldBord (structureClassType 1 P) :=
  PairOrbit.desc (colourPairing P) (colourPairing_natural P) (colourPairing_invariant P)

attribute [local instance] isModHom_toContBord_app

variable {P} (v : ContinuousMap.yonedaPresheaf extSimplexTop P ⟶ singColourSSet P)
  [IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)) v]

/-- Restricting both arguments to topological simplices turns the pairing of framed bordisms and
points into that of continuous framed bordisms and singular colours. -/
theorem map_colourPairMap
    (hv : ∀ (c : SimplexCategoryᵒᵖ) (u : C(extSimplexTop.obj c.unop, P)),
      v.app c u = stdRestrict u) :
    PairOrbit.map
        (G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
        (F := Functor.uncurry.obj (PBordFrGamma 1 1)) toContBord v ≫
      colourPairMap P = frameFieldMap P :=
  PairOrbit.map_desc toContBord v (smoothPointPairing P) (smoothPointPairing_natural P)
    (smoothPointPairing_invariant P) (colourPairing P) (colourPairing_natural P)
    (colourPairing_invariant P) fun d => by
      ext c ⟨x, u⟩
      exact congrArg (fun w => (colourPairing P d).app c ((toContBord.app d).app c x, w)) (hv c u)

end CobordismLow.DimensionOne
