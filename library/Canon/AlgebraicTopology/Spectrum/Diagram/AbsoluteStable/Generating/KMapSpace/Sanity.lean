import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KMapSpace
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

noncomputable section

namespace WSpace.KMapSpaceSanity

open CategoryTheory PointedTop KTop KTopStar MonoidalCategory Topology OnePoint
open ComplementaryLemmas.WSpaceRepresented WSpace.KWSpace WSpace.FiniteCWSmall

/-- The W-space `W(S¹, -)` in based k-spaces: the represented W-space, levelwise k-ified.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1 (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleK : KWSpace := KWSpace.ofW (representedW (sphereW 1))

/-- The interval `k(I)`, based at `0`: compact Hausdorff, its basepoint not isolated.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def intervalK : KTopStar.Obj.{0} := ofPt (kify unitInterval) (toK (0 : unitInterval))

/-- The tensor `W(S¹, -) ∧ I` (basepoint `0` of `I`), the smash of `circleK` with `intervalK`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleSmashInterval : KWSpace := circleK.smash intervalK

/-- A finite CW complex with uncountably many points injects into `ℕ × (ℕ → ℝ)`: the based circle.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem exists_injective_circle :
    ∃ f : (sphereW 1).obj → ℕ × (ℕ → ℝ), Function.Injective f :=
  exists_injective (sphereW 1)

/-- The object of the small skeleton that represents `S¹`, the image of `sphereW 1` under the
equivalence with the small model.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleSk : SkW := (equivSmallModel.{0} FiniteCW.{0}).functor.obj (sphereW 1)

/-- `S¹` is isomorphic in `W` to its representative `skInc circleSk` in the small skeleton, via
the unit of the equivalence with the small model.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def circleSkIso : sphereW 1 ≅ skInc.obj circleSk :=
  (equivSmallModel.{0} FiniteCW.{0}).unitIso.app (sphereW 1)

/-- `invariant` is an invariant of the isomorphism class and is not empty: `S¹` and its skeleton
representative (a possibly different object of `W`) have the same, inhabited, invariant. Catches an
invariant that reads the object itself (its carrier) rather than its class.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem invariant_circle :
    invariant (sphereW 1) = invariant (skInc.obj circleSk) ∧ (invariant (sphereW 1)).Nonempty := by
  let j : (sphereW 1).obj ≅ (skInc.obj circleSk).obj := (ObjectProperty.ι _).mapIso circleSkIso
  refine ⟨Set.ext fun p => ⟨fun ⟨i⟩ => ⟨j.symm ≪≫ i⟩, fun ⟨i⟩ => ⟨j ≪≫ i⟩⟩, ?_⟩
  obtain ⟨p, hp⟩ := exists_carried_iso (sphereW 1)
  exact ⟨p, hp⟩

/-- The point `j ∈ W(S¹, skInc circleSk)`, `j` the isomorphism `S¹ ≅ skInc circleSk`, is not the
basepoint (the zero map) of the level of `W(S¹, -)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7,
the passage on the basepoint of a level of `W(S¹, -)`, given by the zero map).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem circleSk_point_ne_base :
    (toK ((ObjectProperty.ι _).mapIso circleSkIso).hom :
        (circleK.toFunctor.obj (skInc.obj circleSk)).right) ≠
      base (circleK.toFunctor.obj (skInc.obj circleSk)) := fun h => by
  let j : (sphereW 1).obj ≅ (skInc.obj circleSk).obj := (ObjectProperty.ι _).mapIso circleSkIso
  have h1 := congrArg (fun v : (circleK.toFunctor.obj (skInc.obj circleSk)).right =>
    j.inv.1 ((fromK (T := (sphereW 1).obj ⟶ (skInc.obj circleSk).obj) v).1
      ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)))) h
  have h2 := congrArg (fun f : (sphereW 1).obj ⟶ (sphereW 1).obj =>
    f.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) j.hom_inv_id
  exact coe_ne_infty (0 : Fin 1 → ℝ) (h2.symm.trans (h1.trans j.inv.2))

/-- The points of `DT(X, Y)` are the maps `X → Y`, at a closed instance: the identity of
`W(S¹, -)` is a point of `DT(W(S¹, -), W(S¹, -))` other than the basepoint (its coordinate at the
skeleton object of `S¹` fixes `j`); and the bijection goes back to the identity.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(pp. 7–8, the passage identifying the points of `DT(X, Y)` with the maps `X → Y`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem homEquivDTSet_id_ne_zero :
    homEquivDTSet circleK circleK (𝟙 circleK) ≠ zeroMap circleK circleK ∧
      (homEquivDTSet circleK circleK).symm (homEquivDTSet circleK circleK (𝟙 circleK)) =
        𝟙 circleK := by
  refine ⟨fun h => ?_, Equiv.symm_apply_apply _ _⟩
  have h' := congrArg (fun f => fn (dtComp f circleSk).1
    (toK ((ObjectProperty.ι _).mapIso circleSkIso).hom)) h
  exact circleSk_point_ne_base h'

/-- `[j, 1] ≠ ∗` in `W(S¹, skInc circleSk) ∧ I`, `j` the isomorphism `S¹ ≅ skInc circleSk`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7,
the passage on the levelwise smash product of a diagram with a based space).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smk_circleSk_one_ne_base :
    smk (A := circleK.toFunctor.obj (skInc.obj circleSk)) (B := intervalK)
        (toK ((ObjectProperty.ι _).mapIso circleSkIso).hom) (toK (1 : unitInterval)) ≠
      base (circleSmashInterval.toFunctor.obj (skInc.obj circleSk)) := by
  have hx := circleSk_point_ne_base
  have h1 : (toK (1 : unitInterval) : intervalK.right) ≠ base intervalK := fun h =>
    one_ne_zero (congrArg (fun t : intervalK.right => ((fromK (T := unitInterval) t) : ℝ)) h)
  intro h
  rcases (smashMkEqIff _ _ _ _ _ _).1 h with ⟨ha, _⟩ | ⟨hw, _⟩
  · exact hx ha
  · rcases hw with hw | hw
    · exact hx hw
    · exact h1 hw

/-- (1.2) at a closed instance: the identity of `W(S¹, -) ∧ I`, curried by `smashHomEquivDT`, as
a based map `I → DT(W(S¹, -), W(S¹, -) ∧ I)` (`t ↦ (x ↦ [x, t])`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (p. 7, the
adjunction between smashing with a based space and `DT`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def curriedDT : intervalK ⟶ DT circleK circleSmashInterval :=
  smashHomEquivDT circleK circleSmashInterval intervalK (𝟙 circleSmashInterval)

/-- The point of `DT(W(S¹, -), W(S¹, -) ∧ I)` at `t = 1` of the curried identity.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(pp. 7–8, the passage identifying the points of `DT(X, Y)` with the maps `X → Y`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def curriedDTPoint : DTSet circleK circleSmashInterval :=
  fromK (T := DTSet circleK circleSmashInterval) (ap curriedDT.right (toK (1 : unitInterval)))

/-- The curried identity is not collapsed in `DT`: at the skeleton object of `S¹` the coordinate
of `curriedDT(1)` is the map `x ↦ [x, 1]`, which sends `j` to `[j, 1] ≠ ∗`, so it differs from the
coordinate of the basepoint (the zero map). Catches a `DT(X, Y)` or a (1.2) that collapses to the
zero map, or curries in the wrong variable.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (p. 7, the
adjunction between smashing with a based space and `DT`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem curriedDT_one_ne_zero :
    dtComp curriedDTPoint circleSk ≠ dtComp (zeroMap circleK circleSmashInterval) circleSk := by
  intro h
  have h' := congrArg (fun v => fn v.1 (toK ((ObjectProperty.ι _).mapIso circleSkIso).hom)) h
  exact smk_circleSk_one_ne_base h'

/-- The based map `curriedDT : I → DT(X, Y)` is not the zero map: `curriedDT(1)` is not the
basepoint of `DT(X, Y)`; and `curriedDT(0)` is.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7,
the passage on basepoints given by the zero map).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem curriedDT_ne_base :
    ap curriedDT.right (toK (1 : unitInterval)) ≠ base (DT circleK circleSmashInterval) ∧
      ap curriedDT.right (base intervalK) = base (DT circleK circleSmashInterval) :=
  ⟨fun h => curriedDT_one_ne_zero (congrArg (fun v =>
    dtComp (fromK (T := DTSet circleK circleSmashInterval) v) circleSk) h), ap_base curriedDT⟩

/-- `DT(X, Y)` is the equalizer, at the closed instance: the coordinates of `curriedDT(1)` lie in
the equalizer of `µ̃, ν̃`; the path `t ↦ curriedDT(t)_d` is continuous at the skeleton object of
`S¹`; and a point of `DT` is fixed by its coordinates (`curriedDT(1) ≠ ∗` read off coordinates).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(pp. 7–8, the definition of `DT(X, Y)` as the equalizer of `µ̃` and `ν̃`, with its topology).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem curriedDT_equalizer :
    (∀ {d d' : SkW} (α : d ⟶ d') (x : (circleK.toFunctor.obj (skInc.obj d)).right),
        ap (circleSmashInterval.toFunctor.map (skInc.map α)).right
            (fn (dtComp curriedDTPoint d).1 x) =
          fn (dtComp curriedDTPoint d').1 (ap (circleK.toFunctor.map (skInc.map α)).right x)) ∧
      Continuous (fun t : intervalK.right =>
        dtComp (fromK (T := DTSet circleK circleSmashInterval) (ap curriedDT.right t)) circleSk) ∧
      curriedDTPoint ≠ zeroMap circleK circleSmashInterval :=
  ⟨(mem_range_dtComp _ _ _).1 ⟨curriedDTPoint, rfl⟩, continuous_dtComp_comp curriedDT circleSk,
    fun h => curriedDT_one_ne_zero (congrArg (fun f => dtComp f circleSk) h)⟩

/-- The curried identity over the small skeleton, as a family `SkFamily`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7, pdf p. 7), the adjunction isomorphism currying maps out of a smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def skCurriedId : SkFamily circleK circleSmashInterval intervalK :=
  skSmashEquiv circleK circleSmashInterval intervalK
    (restrictEquiv circleSmashInterval circleSmashInterval (𝟙 circleSmashInterval))

/-- The family `skCurriedId` is not collapsed: at the skeleton object of `S¹` and `t = 1` it is the
map `x ↦ [x, 1]`, not the constant map at the basepoint; and packing it into `DT` (`famAt`) gives a
point with the same coordinate.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7, pdf p. 7), the adjunction isomorphism currying maps out of a smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem skCurriedId_one_ne_base :
    ap (skCurriedId.app circleSk).right (toK (1 : unitInterval)) ≠
      base (FStar (circleK.toFunctor.obj (skInc.obj circleSk))
        (circleSmashInterval.toFunctor.obj (skInc.obj circleSk))) ∧
      dtComp (famAt skCurriedId (toK (1 : unitInterval))) circleSk ≠
        dtComp (zeroMap circleK circleSmashInterval) circleSk := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (fun v : (FStar (circleK.toFunctor.obj (skInc.obj circleSk))
        (circleSmashInterval.toFunctor.obj (skInc.obj circleSk))).right =>
      fn (fromK v).1 (toK ((ObjectProperty.ι _).mapIso circleSkIso).hom)) h
    exact smk_circleSk_one_ne_base h'
  · have h' := congrArg (fun v => fn v.1 (toK ((ObjectProperty.ι _).mapIso circleSkIso).hom))
      ((dtComp_famAt skCurriedId (toK (1 : unitInterval)) circleSk).symm.trans h)
    exact smk_circleSk_one_ne_base h'

/-- The remaining facts of the module at the closed instance: equal invariants give the isomorphism
`S¹ ≅ skInc circleSk` back; the family `skCurriedId` packs into a continuous map `I → DT`; and
points of `DT(W(S¹, -), W(S¹, -) ∧ I)` with the same coordinates are equal.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
pp. 7–8, pdf pp. 7–8), the discussion of functor categories over a small skeleton.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem theorems_at_circle :
    Nonempty (sphereW 1 ≅ skInc.obj circleSk) ∧ Continuous (famAt skCurriedId) ∧
      ∀ f g : DTSet circleK circleSmashInterval, (∀ d, dtComp f d = dtComp g d) → f = g :=
  ⟨iso_of_invariant_eq invariant_circle.1, continuous_famAt skCurriedId,
    fun _ _ h => dtComp_injective _ _ (funext h)⟩

/-- (1.2) is a bijection at the closed instance: uncurrying `curriedDT` gives back the identity of
`W(S¹, -) ∧ I`; and a map out of `W(S¹, -) ∧ I` is fixed by its restriction to the small skeleton
(`restrictEquiv` then its inverse returns the identity).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, (1.2) (printed
p. 7, pdf p. 7), the adjunction isomorphism currying maps out of a smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashHomEquivDT_circle :
    (smashHomEquivDT circleK circleSmashInterval intervalK).symm curriedDT =
        𝟙 circleSmashInterval ∧
      (restrictEquiv circleSmashInterval circleSmashInterval).symm
          (restrictEquiv circleSmashInterval circleSmashInterval (𝟙 circleSmashInterval)) =
        𝟙 circleSmashInterval :=
  ⟨Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _⟩

end WSpace.KMapSpaceSanity
