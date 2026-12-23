/-
The slice presentation of Rouquier's algebra maps to `KacMoody.A`.
-/
import Canon.Bridge.Proofs.KacMoody.RouquierEquiv
import Canon.Bridge.Proofs.Presented.DiagramMap

/-!
# The map of diagrams from the slice presentation of Rouquier's algebra to `KacMoody.A`

For a homomorphism of weights `π` that respects roots and coroots the translation of slices
into layers is a `Canon.TwoPresentation.DiagramMap`, and hence gives maps of 2-categories, of
shifted 2-categories and of their split Grothendieck groups. It respects degrees when those of
the generators agree.

## Main definitions

* `KacMoody.RouquierBridge.diagramMap`: the map of diagrams.

## Main statements

* `KacMoody.RouquierBridge.diagramMap_respectsDegree`: it respects degrees.
-/

universe u v v' w w'

noncomputable section

namespace KacMoody.RouquierBridge

open PresentedBicategory
open Canon (GeneralizedCartanMatrix GeneralizedRootDatum SignedIndex TwoPresentation
  GradedTwoQuiver)

variable {I : Type u} {X : Type v} [AddCommGroup X] {Y : Type v'} [AddCommGroup Y]
  {Γ : Type w'} [AddCommGroup Γ] {k : Type w} [CommRing k]
  {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C Y}
  {deg : Y → Canon.TwoKacMoody.Generator I → Γ}
  {α : I → X} {h : I → X →+ ℤ} {π : Y →+ X} {Q : I → I → MvPolynomial (Fin 2) k}
  (hroot : ∀ i, π (R.root i) = α i) (hco : ∀ i y, h i (π y) = R.coroot i y)
  (hQ0 : ∀ i, Q i i = 0) (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)

variable (deg) in
/-- The translation of slices into layers as a map of diagrams, objects going by `π` and signed
indices to letters. -/
def diagramMap : TwoPresentation.DiagramMap (Canon.TwoKacMoody.presentation R deg Q) (act α)
    (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
    (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) where
  obj := π
  letter := toLetter
  act_obj l y := by
    simpa using wordAct_map_toLetter (deg := deg) hroot [l] y
  hom y := ofOther k R deg α h (π y)
  mem_cells _ _ _ _ ha := ofOther_mem_cells _ ha
  mem_ideal _ _ _ _ ha := ofOther_mem_ideal hroot hco hQ0 hQs ha
  hom_whisker y u v a := by
    rw [ofOther_whisker, wordAct_map_toLetter (deg := deg) hroot]

/-- The map of diagrams respects degrees when those of the generators agree. -/
theorem diagramMap_respectsDegree {deg : Y → Canon.TwoKacMoody.Generator I → ℤ}
    {gdeg : Gen I X (InvGen h) → ℤ}
    (hdeg : ∀ y G, Gen.reg (invReg h) G = π y → deg y (toGenerator h G) = gdeg G) :
    (diagramMap deg hroot hco hQ0 hQs).RespectsDegree gdeg :=
  fun _ _ _ _ _ ha => ofOther_mem_homogeneousPart hroot hdeg ha

end KacMoody.RouquierBridge
