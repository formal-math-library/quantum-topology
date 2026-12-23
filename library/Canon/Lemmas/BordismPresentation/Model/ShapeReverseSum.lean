/-
The shapes of reversed 2-cells, of disjoint unions and of mapping cylinders.
-/
import Canon.Lemmas.BordismPresentation.Model.Shape
import Canon.Lemmas.BordismPresentation.Model.TimeReverseLaws

/-!
# Shapes of reversals, disjoint unions and mapping cylinders

The time reversal of a 2-cell has the same space with source and target exchanged and the sides
read backwards; a disjoint union of 2-cells has the disjoint union of their spaces; the mapping
cylinder of an isomorphism `p : S ≃ T` has the product `[0, 1] × S`, whose target face is read
through the inverse of `p`.

## Main definitions

* `BordismPresentation.Model.CellShape.reverse Q`, `CellShape.sum Q Q'`.
* `BordismPresentation.Model.cylinderShape g`: the product `[0, 1] × S` with the target face
  read through a map `g` from the target to `S`.

## Main results

* `BordismPresentation.Model.HasShape.timeReverse`, `HasShape.sum`.
* `BordismPresentation.Model.hasShape_ofDiffeo`, `hasShape_id`.
-/

open scoped Manifold ContDiff
open Set Manifold BordismB BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {S T : BordismB M N}
  {S' T' : BordismB M' N'}

/-- The shape `Q` read backwards: the source and the target exchanged and the segment of each side
reflected. -/
def CellShape.reverse (Q : CellShape S T) : CellShape T S where
  carrier := Q.carrier
  src := Q.tgt
  tgt := Q.src
  inSide c := Q.inSide (segmentFlip c.1, c.2)
  outSide c := Q.outSide (segmentFlip c.1, c.2)

/-- The disjoint union of two shapes. -/
def CellShape.sum (Q : CellShape S T) (Q' : CellShape S' T') :
    CellShape (S.sum S') (T.sum T') where
  carrier := Q.carrier ⊕ Q'.carrier
  src := Sum.map Q.src Q'.src
  tgt := Sum.map Q.tgt Q'.tgt
  inSide c := Sum.map (fun x => Q.inSide (c.1, x)) (fun x => Q'.inSide (c.1, x)) c.2
  outSide c := Sum.map (fun y => Q.outSide (c.1, y)) (fun y => Q'.outSide (c.1, y)) c.2

/-- The product `[0, 1] × S` as a shape of a 2-cell from `S` to `T`: the source is `{0} × S`, the
target is `{1} × S` read through `g`, and the sides are the products with the two ends. -/
def cylinderShape (g : T.carrier → S.carrier) : CellShape S T where
  carrier := Icc (0 : ℝ) 1 × S.carrier
  src p := (⟨0, left_mem_Icc.2 zero_le_one⟩, p)
  tgt q := (⟨1, right_mem_Icc.2 zero_le_one⟩, g q)
  inSide c := (c.1, S.inCollar (halfLineMk 0, c.2))
  outSide c := (c.1, S.outCollar (halfLineMk 0, c.2))

/-- The time reversal of a bordism has the reversed shape. -/
theorem IsShapeOf.timeReverse {W : TwoBordism S T} {Q : CellShape S T} (hW : IsShapeOf W Q) :
    IsShapeOf (BordismPresentation.timeReverse W) Q.reverse := by
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := hW
  exact ⟨h, h₂, h₁, fun c => h₃ (segmentFlip c.1, c.2), fun c => h₄ (segmentFlip c.1, c.2)⟩

/-- The time reversal of a class has the reversed shape. -/
theorem HasShape.timeReverse {a : Class S T} {Q : CellShape S T} (ha : HasShape a Q) :
    HasShape (classTimeReverse a) Q.reverse := by
  obtain ⟨W, rfl, hW⟩ := ha
  exact ⟨_, rfl, hW.timeReverse⟩

/-- The disjoint union of two bordisms has the disjoint union of their shapes. -/
theorem IsShapeOf.sum {W : TwoBordism S T} {W' : TwoBordism S' T'} {Q : CellShape S T}
    {Q' : CellShape S' T'} (hW : IsShapeOf W Q) (hW' : IsShapeOf W' Q') :
    IsShapeOf (W.sum W') (Q.sum Q') := by
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := hW
  obtain ⟨h', h₁', h₂', h₃', h₄'⟩ := hW'
  refine ⟨h.sumCongr h', ?_, ?_, ?_, ?_⟩
  · rintro (p | p)
    exacts [congrArg Sum.inl (h₁ p), congrArg Sum.inr (h₁' p)]
  · rintro (q | q)
    exacts [congrArg Sum.inl (h₂ q), congrArg Sum.inr (h₂' q)]
  · rintro ⟨u, x | x⟩
    exacts [congrArg Sum.inl (h₃ (u, x)), congrArg Sum.inr (h₃' (u, x))]
  · rintro ⟨u, y | y⟩
    exacts [congrArg Sum.inl (h₄ (u, y)), congrArg Sum.inr (h₄' (u, y))]

/-- The disjoint union of two classes has the disjoint union of their shapes. -/
theorem HasShape.sum {a : Class S T} {b : Class S' T'} {Q : CellShape S T} {Q' : CellShape S' T'}
    (ha : HasShape a Q) (hb : HasShape b Q') : HasShape (Class.sum a b) (Q.sum Q') := by
  obtain ⟨W, rfl, hW⟩ := ha
  obtain ⟨W', rfl, hW'⟩ := hb
  exact ⟨_, rfl, hW.sum hW'⟩

/-- The collar of the incoming end of a cylinder at `0` is the end `{0} × X`. -/
theorem cylinderInCollar_zero {X : Type} (x : X) :
    cylinderInCollar X (halfLineMk 0, x) = (⟨0, left_mem_Icc.2 zero_le_one⟩, x) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [cylinderInCollar_fst, halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero]

/-- The collar of the outgoing end of a cylinder at `0` is the end `{1} × X`. -/
theorem cylinderOutCollar_zero {X : Type} (x : X) :
    cylinderOutCollar X (halfLineMk 0, x) = (⟨1, right_mem_Icc.2 zero_le_one⟩, x) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [cylinderOutCollar_fst, halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero, sub_zero]

/-- The class of the mapping cylinder of an isomorphism `p : S ≃ T` has the shape `[0, 1] × S`,
with the target read through the inverse of `p`. -/
theorem hasShape_ofDiffeo (p : CollarDiffeo S T) :
    HasShape (Class.ofDiffeo p) (cylinderShape p.symm) :=
  ⟨_, rfl, Homeomorph.refl _, fun s => cylinderInCollar_zero s,
    fun q => cylinderOutCollar_zero (p.symm q), fun _ => rfl, fun _ => rfl⟩

/-- The class of the cylinder over `S` has the shape `[0, 1] × S`. -/
theorem hasShape_id (S : BordismB M N) : HasShape (Class.id S) (cylinderShape (S := S) id) := by
  rw [← Class.ofDiffeo_refl]
  exact hasShape_ofDiffeo (CollarDiffeo.refl S)

end BordismPresentation.Model
