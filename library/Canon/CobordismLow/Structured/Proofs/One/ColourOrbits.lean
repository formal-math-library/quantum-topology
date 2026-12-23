import Canon.CobordismLow.Structured.Proofs.Local.Orbit
import Canon.CobordismLow.Structured.Proofs.One.Colour.Copies
import Canon.CobordismLow.Structured.Proofs.One.ColourPairing

/-!
# Open framed bordisms and singular colours modulo isometries of the line

The orbits of a simplex of open framed bordisms and a singular colour in the same degree are the
diagonal of the orbit diagram of the colours.  Through this, the pairing of continuous framed
bordisms and colours restricts to evaluation of colours.

## Main definitions

* `CobordismLow.DimensionOne.pairToOrbits P`: the comparison with the diagonal.

## Main results

* `CobordismLow.DimensionOne.isIso_pairToOrbits`: it is an isomorphism.
* `CobordismLow.DimensionOne.map_openBordι_colourPairMap`: the restriction of `colourPairMap`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism

namespace CobordismLow.DimensionOne

open Local

attribute [local instance] contModObj openModObj isModHom_contBord_map isModHom_openBord_map
  isModHom_openBordι_app singColourModObj

variable (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]

/-- The pairs in one degree, as pairs of the orbit diagram of the colours. -/
noncomputable def orbitPairing (d : Index) : openBord.obj d ⊗ singColourSSet P ⟶
    (diagonal.obj (Local.orbitDiagram (singColourAction P) openReversal)).obj d where
  app _ := ↾fun z => Local.Orbits.mk z.2 z.1
  naturality _ _ _ := rfl

/-- The comparison of the orbits with the diagonal of the orbit diagram of the colours. -/
noncomputable def pairToOrbits : PairOrbit.diagram
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
      openBord (singColourSSet P) ⟶
    diagonal.obj (Local.orbitDiagram (singColourAction P) openReversal) :=
  PairOrbit.desc (orbitPairing P) (fun _ _ _ => rfl)
    fun _ _ g x s =>
      Local.Orbits.mk_smul (σ := singColourAction P) (ρ := openReversal) (signOf g) s x

/-- The comparison is an isomorphism. -/
theorem isIso_pairToOrbits : IsIso (pairToOrbits P) := by
  have : ∀ d, IsIso ((pairToOrbits P).app d) := fun d => by
    have : ∀ c, IsIso (((pairToOrbits P).app d).app c) := fun c => by
      refine (isIso_iff_bijective _).2 ⟨fun v w h => ?_, fun z => ?_⟩
      · induction v using Quot.ind with
        | _ v =>
        induction w using Quot.ind with
        | _ w =>
        exact congrArg (Quot.map (ra := Local.OrbitRel (singColourAction P) openReversal c d c)
          (rb := PairOrbit.Rel
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
            openBord (singColourSSet P) d c) Prod.swap fun z _ ⟨g, hg⟩ => by
            obtain ⟨γ, rfl⟩ := signOf_surjective c g
            exact ⟨γ, hg ▸ rfl⟩) h
      · induction z using Quot.ind with
        | _ z => exact ⟨Quot.mk _ (z.2, z.1), rfl⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The identity of the colours is equivariant. -/
theorem isModHom_singColourSSet_id : IsModHom
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
    (𝟙 (singColourSSet P)) :=
  isModHom_id

attribute [local instance] isModHom_singColourSSet_id

/-- On open bordisms the pairing with singular colours is evaluation of a copy coloured by one
singular simplex. -/
theorem map_openBordι_colourPairMap
    (f : Local.orbitDiagram (singColourAction P) openReversal ⟶ singColours P)
    (hf : ∀ (q : SimplexCategoryᵒᵖ) (s : (singColourSSet P).obj q),
      Local.orbitι (singColourAction P) openReversal s ≫ f.app q =
        colourι (S := SingColour P q.unop) s) :
    PairOrbit.map
        (G := ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ))
        openBordι (𝟙 (singColourSSet P)) ≫ colourPairMap P =
      pairToOrbits P ≫ diagonal.map f ≫ evalColours P ≫ openFieldι _ := by
  ext d c ⟨x, s⟩
  refine Eq.trans ?_ (congrArg (fun y => ((evalColours P ≫ openFieldι _).app d).app c y)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (hf c s) d) c) x)).symm
  exact StructuredFamily.eq_of_value_eq rfl fun p hp hp' => rfl

end CobordismLow.DimensionOne
