/-
The operations of planes and the sites of attachment in the reading of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachSites
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLifts
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMemberPairings

/-!
# Planes and sites in the reading of marked surfaces

Two planes side by side give the product of planes, and a morphism from a marked surface and a
plane to the surface gives a site to which planes attach, once isotopies of associativity, of the
unit and of the loop are given.

* `FactorizationHomology.Bridge.planesMulHom`: two planes multiplied; `besideMulHom`: beside a
  surface.
* `planeOperations`: the operations of planes.
* `markedSite`: the site of an attachment.
-/

universe u w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

/-- The half plane on the left, as a plane. -/
abbrev leftHalf : plane.{u} ⟶ plane :=
  unmarkedFunctor.map (Surface.planeProd IncreasingMap.negExp IncreasingMap.id)

/-- The half plane on the right, as a plane. -/
abbrev rightHalf : plane.{u} ⟶ plane :=
  unmarkedFunctor.map (Surface.planeProd IncreasingMap.exp IncreasingMap.id)

theorem disjoint_halves :
    Disjoint (range (MarkedPointSurface.forget.map leftHalf.{u}))
      (range (MarkedPointSurface.forget.map rightHalf.{u})) :=
  disjoint_unmarked_planeProd fun x y =>
    ((IncreasingMap.negExp_neg x).trans (IncreasingMap.exp_pos y)).ne

/-- Two planes side by side in one. -/
def planesMulHom : markedPair plane.{u} plane ⟶ markedOne plane :=
  pairTo leftHalf rightHalf disjoint_halves fun _ hq => absurd hq (Finset.notMem_empty _)

/-- Two planes multiplied beside a surface. -/
def besideMulHom (X : MarkedPointSurface.{u}) :
    markedTriple X plane plane ⟶ markedPair X plane :=
  joinLast (𝟙 X) leftHalf rightHalf disjoint_halves (hits_id X)
    fun _ hq => absurd hq (Finset.notMem_empty _)

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  (β : Path planesMulHom.{w + 1} (crossHom plane plane ≫ planesMulHom))

/-- The object of the value at no surface. -/
def noMembersPoint : (markedReading 𝔾).obj ⟨noMembers, trivial⟩ :=
  fun i => Fin.elim0 (Fin.cast (card_markedData h ⟨noMembers, trivial⟩) i)

/-- The planes, multiplied side by side and exchanged along an isotopy. -/
def planeOperations : (markedReading 𝔾).DiscOperations where
  disc := ⟨markedOne plane, trivial⟩
  two := ⟨markedPair plane plane, trivial⟩
  pair := pairPairing h hG plane plane
  mulMap := planesMulHom
  swap := crossHom plane plane
  swap_fst := crossHom_inertTo_zero plane plane
  swap_snd := crossHom_inertTo_one plane plane
  braidPath := β
  none := ⟨noMembers, trivial⟩
  point := noMembersPoint h
  pointHom := noMembersHom h
  none_ext := noMembers_hom_ext
  oneMap := emptyTo (Surface.plane false)

variable (X : MarkedPointSurface.{w + 1}) (f : X ⟶ X) (g : plane ⟶ X)
  (hd : Disjoint (range (MarkedPointSurface.forget.map f))
    (range (MarkedPointSurface.forget.map g)))
  (hc : ∀ q ∈ X.marks, q ∈ range (MarkedPointSurface.forget.map f) ∨
    q ∈ range (MarkedPointSurface.forget.map g))

/-- The first of two planes attached, beside the second. -/
abbrev markedAttachBesideHom : markedTriple X plane plane ⟶ markedPair X plane :=
  joinFirst f g (𝟙 plane) hd hc (hits_id _)

variable (α : Path (markedAttachBesideHom X f g hd hc ≫ pairTo f g hd hc)
    (besideMulHom X ≫ pairTo f g hd hc))
  (υ : Path (addEmpty X (Surface.plane false) ≫ pairTo f g hd hc) (𝟙 (markedOne X)))
  (l : Path (pairTo f g hd hc) (pairTo f g hd hc))

/-- A surface to which planes attach by a morphism, with its isotopies. -/
def markedSite : AttachSite (planeOperations h hG β) where
  base := ⟨markedOne X, trivial⟩
  withDisc := ⟨markedPair X plane, trivial⟩
  pair := pairPairing h hG X plane
  attach := pairTo f g hd hc
  withTwo := ⟨markedTriple X plane plane, trivial⟩
  twice := triplePairing h hG X plane plane
  first := markedAttachBesideHom X f g hd hc
  discs := keepLastTwo X plane plane
  product := besideMulHom X
  first_fst := joinFirst_inertTo_zero f g hd hc (hits_id _) hd hc
  first_snd := joinFirst_inertTo_one f g hd hc (hits_id _)
  discs_fst := (keepLastTwo_inertTo_zero X plane plane).trans
    (keepFirstTwo_inertTo_one X plane plane).symm
  discs_snd := keepLastTwo_inertTo_one X plane plane
  product_fst := (joinLast_inertTo_zero leftHalf rightHalf disjoint_halves (hits_id X) _).trans
    (keepFirstTwo_inertTo_zero X plane plane).symm
  product_snd := joinLast_inertTo_one leftHalf rightHalf disjoint_halves (hits_id X) _
    disjoint_halves fun _ hq => absurd hq (Finset.notMem_empty _)
  assocPath := α
  toNone := dropMembers (markedOne X)
  addNone := addEmpty X (Surface.plane false)
  addNone_fst := addEmpty_inertTo_zero X (Surface.plane false)
  addNone_snd := addEmpty_inertTo_one X (Surface.plane false)
  unitPath := υ
  loopPath := l

end FactorizationHomology.Bridge

end
