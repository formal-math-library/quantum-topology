/-
The slice presentation of Rouquier's algebra for some of the colours maps to `KacMoody.A`.
-/
import Canon.Bridge.Proofs.KacMoody.Colours
import Canon.Bridge.Proofs.KacMoody.RouquierDiagramMap

/-!
# The slice presentation for some of the colours maps to `KacMoody.A`

For an injective map of colours and a homomorphism of weights that respect roots and coroots,
the translation of slices into layers followed by the relabelling of colours is a map of
diagrams from the slice presentation of Rouquier's algebra to `KacMoody.A`.

## Main definitions

* `KacMoody.RouquierBridge.colourDiagramMap`: the map of diagrams.

## Main statements

* `KacMoody.RouquierBridge.colourDiagramMap_respectsDegree`: it respects degrees.
-/

universe u u' v v' w w'

noncomputable section

namespace KacMoody.RouquierBridge

open PresentedBicategory
open Canon (GeneralizedCartanMatrix GeneralizedRootDatum TwoPresentation)

variable {I : Type u} {J : Type u'} {X : Type v} [AddCommGroup X] {Y : Type v'} [AddCommGroup Y]
  {Γ : Type w'} [AddCommGroup Γ] {k : Type w} [CommRing k] {C : GeneralizedCartanMatrix J}
  {R : GeneralizedRootDatum C Y} {σ : J → I} (hσ : Function.Injective σ) {α : I → X}
  {h : I → X →+ ℤ} {π : Y →+ X} {Q : I → I → MvPolynomial (Fin 2) k}
  (hroot : ∀ j, π (R.root j) = α (σ j)) (hco : ∀ j y, h (σ j) (π y) = R.coroot j y)
  (hQ0 : ∀ i, Q i i = 0) (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)

/-- The translation of slices into layers followed by the relabelling of colours, as a map of
diagrams. -/
def colourDiagramMap (deg : Y → Canon.TwoKacMoody.Generator J → Γ) :
    TwoPresentation.DiagramMap
      (Canon.TwoKacMoody.presentation R deg fun i j => Q (σ i) (σ j)) (act α)
      (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) where
  obj := π
  letter := colourLetter σ ∘ toLetter
  act_obj l y :=
    ((relabelling_colour σ h α).act_eq _ _).trans
      ((diagramMap deg (h := fun j => h (σ j)) hroot hco (fun j => hQ0 (σ j))
        fun i j => hQs (σ i) (σ j)).act_obj l y)
  hom y := (relabel k (colourLetter σ) (colourGen σ h)).comp
    (ofOther k R deg (fun j => α (σ j)) (fun j => h (σ j)) (π y))
  mem_cells y s t a ha := by
    rw [← List.map_map, ← List.map_map]
    exact (relabelling_colour σ h α).relabel_mem_cells (ofOther_mem_cells _ ha)
  mem_ideal y s t a ha := by
    rw [← List.map_map, ← List.map_map]
    exact (relabelling_colour σ h α).relabel_mem_ideal
      (relabel_mem_rel σ h α k Q hσ) (ofOther_mem_ideal hroot hco (fun j => hQ0 (σ j))
        (fun i j => hQs (σ i) (σ j)) ha)
  hom_whisker y u v a := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ofOther_whisker,
      wordAct_map_toLetter (R := R) (deg := deg) hroot, relabel_whisk, List.map_map, List.map_map]

/-- The map of diagrams respects degrees when those of the generators agree. -/
theorem colourDiagramMap_respectsDegree {deg : Y → Canon.TwoKacMoody.Generator J → ℤ}
    {gdeg : Gen I X (InvGen h) → ℤ}
    (hdeg : ∀ y G, Gen.reg (invReg fun j => h (σ j)) G = π y →
      deg y (toGenerator (fun j => h (σ j)) G) = gdeg (colourGen σ h G)) :
    (colourDiagramMap hσ hroot hco hQ0 hQs deg).RespectsDegree gdeg :=
  fun _ _ _ _ _ ha =>
    relabel_mem_homogeneousPart (f := colourLetter σ) (g := colourGen σ h)
      (gdeg := gdeg ∘ colourGen σ h) (fun _ => rfl)
      (ofOther_mem_homogeneousPart hroot hdeg ha)

end KacMoody.RouquierBridge
