import Canon.CobordismLow.DimensionOne.Proofs.Circles.Local
import Canon.CobordismLow.Structured.Proofs.One.Circles.Local
import Canon.CobordismLow.Structured.Proofs.One.Colour.Diagonal
import Canon.CobordismLow.Structured.Proofs.One.Colour.Equivalence
import Canon.CobordismLow.Structured.Proofs.One.Colour.Restriction
import Canon.CobordismLow.Structured.Proofs.One.ColourOrbits

/-!
# Framed bordisms and free colours model the bordisms with colours in dimension one

For colours in a principal bundle, the open bordisms with singular colours at representatives are
local in those with classes, and compact pieces can be left out on both sides.  So the orbits of
continuous framed bordisms and singular colours map locally to the bordisms with fields of classes,
and with them those of framed bordisms and points.

## Main results

* `CobordismLow.DimensionOne.isLocal_colourPairMap`: locality for singular colours.
* `CobordismLow.DimensionOne.isLocal_frameFieldMap_one`: locality for points.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow.DimensionOne

open Local

attribute [local instance] framedBordModObj framedBordIsModHom

attribute [local instance] contModObj openModObj isModHom_contBord_map isModHom_openBord_map
  isModHom_openBordι_app singColourModObj isModHom_singColourSSet_id isModHom_toContBord_app

variable {P : Type} [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]
  {X : Type} [TopologicalSpace X] {π : P → X} [T1Space P]

/-- The orbits of continuous framed bordisms and singular colours of a principal bundle map
locally to the bordisms with fields of classes. -/
theorem isLocal_colourPairMap (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin 1) ℝ) π) :
    IsLocal (colourPairMap P) := by
  have hfree : ∀ (g : Matrix.orthogonalGroup (Fin 1) ℝ) (p : P), g • p = p → g = 1 :=
    fun g p => h.eq_one_of_smul_eq
  have := kanComplex_orbitSSet_singColour h
  let G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)
  have hid : IsWeakEquivalence (orbitMap (G := G) (𝟙 (singColourSSet P))) := by
    rw [show orbitMap (G := G) (𝟙 (singColourSSet P)) = 𝟙 _ by ext c ⟨u⟩; rfl]
    exact isWeakEquivalence_of_isIso _
  have hb : IsLocal (PairOrbit.map (G := G) openBordι (𝟙 (singColourSSet P))) := fun C hC =>
    PairOrbit.isWeakEquivalence_precomp_map openBordι (𝟙 _) _
      (smulApp_singColour_injective h) hC.kan (isLocal_openBordι C hC) hid
  have he := isIso_pairToOrbits P
  refine hb.of_comp_left ?_
  rw [map_openBordι_colourPairMap P (colours P) fun q s => orbitι_colours P s]
  exact (isLocal_of_isIso _).comp ((isLocal_diagonal_colours P hfree).comp
    ((isLocal_evalColours (P := P)).comp (FieldCuts.isLocal_openFieldι _)))

/-- **The orbits of framed bordisms and points of a principal bundle map locally to the bordisms
with fields of classes in dimension one.** -/
theorem isLocal_frameFieldMap_one (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin 1) ℝ) π) :
    IsLocal (frameFieldMap (n := 1) P) := by
  have := kanComplex_orbitSSet_singColour h
  have ha : IsLocal (PairOrbit.map
      (G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
      (F := Functor.uncurry.obj (PBordFrGamma 1 1))
      toContBord (restrictColour P)) := fun C hC =>
    PairOrbit.isWeakEquivalence_precomp_map toContBord (restrictColour P) _
      (smulApp_singColour_injective h) hC.kan
      (HigherCat.Bridge.isWeakEquivalence_precomp isWeakEquivalence_toContBord_app
        hC.kan) (isWeakEquivalence_orbitMap_restrictColour h)
  rw [← map_colourPairMap (restrictColour P) fun _ u => restrictColour_app P u]
  exact ha.comp (isLocal_colourPairMap h)

end CobordismLow.DimensionOne
