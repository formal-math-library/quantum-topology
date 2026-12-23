import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Signs

/-!
# Deforming straight data to those of the frames of the pairs

Straight folds with aligned oriented frames and labels over each simplex of a simplicial set,
agreeing on faces, give a deformation of labelled bordisms which keeps the intervals and the
critical values and ends with the rotated frames, respectively the four frames, read at chosen
points of the folds.

## Main definitions

* `CobordismLow.Sites.frameSweep`, `signSweep`: the deformations for the two signs.

## Main results

* `CobordismLow.Sites.frameSweep_zero`, `frameSweep_one`, `signSweep_zero`, `signSweep_one`:
  their ends.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {d : Local.Index 2} {K : SSet.{0}}

section One

variable (X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → BirthData
    (Canon.TopologicalSimplex L.unop.len) (fun i ↦ (d.2.unop i).len)
    (Bridge.toCanonGamma.obj d.1).card 1)
  (p q c : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ))
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    IsStraightFold (X x).grid (X x).profile (p x) (q x))
  (hc : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s,
    c x s ∈ spanFold (X x).grid (X x).profile s)
  (hpos : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) r,
    foldTimes 1 (X x).profile r ∈ (X x).grid.span r.2 → 0 < frameDet ((X x).frame r))
  (hX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L), (X (K.map f x)).Agrees
    ((X x).comap (Canon.TopologicalSimplex.map f.unop)))
  (hcX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    c (K.map f x) s = c x (Canon.TopologicalSimplex.map f.unop s))

/-- The deformation to the rotated frames at chosen points of the folds. -/
def frameSweep : Sweep K ((fieldBord labelType).obj d) :=
  Sweep.ofBirthData (fun _ x ↦ (X x).contracted (h x) (c x) (hc x) (hpos x))
    fun _ _ f x _ w ↦ ((X x).contracted_comap (h x) (c x) (hc x) (hpos x) (hX f x)
      (h _) (hc _) (hpos _) (hcX f x)).family_comap_eq (a := ⦋_⦌) _ w

/-- It starts at the families of the data. -/
theorem frameSweep_zero (L : SimplexCategoryᵒᵖ) (x : K.obj L) :
    (frameSweep X p q c h hc hpos hX hcX).value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (X x).family (a := L.unop) (ContinuousMap.id _) :=
  (((X x).contracted_zero (h x) (c x) (hc x) (hpos x)).family_comap_eq
    (a := L.unop) _ (ContinuousMap.id _)).symm

/-- It ends at the families of the rotated frames. -/
theorem frameSweep_one (L : SimplexCategoryᵒᵖ) (x : K.obj L) :
    (frameSweep X p q c h hc hpos hX hcX).value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      (BirthData.ofPair rotatedFrames (Or.inl rfl) (h x) (X x).colour
        ((X x).centreDirection (c x) (hc x) (hpos x))).family (a := L.unop) (ContinuousMap.id _) :=
  (((X x).contracted_one (h x) (c x) (hc x) (hpos x)).family_comap_eq
    (a := L.unop) _ (ContinuousMap.id _)).symm

end One

section Minus

variable (X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → BirthData
    (Canon.TopologicalSimplex L.unop.len) (fun i ↦ (d.2.unop i).len)
    (Bridge.toCanonGamma.obj d.1).card (-1))
  (p q c : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, ℝ))
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
    IsStraightFold (X x).grid (X x).profile (p x) (q x))
  (hc : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s,
    c x s ∈ spanFold (X x).grid (X x).profile s)
  (hpos : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) r,
    foldTimes (-1) (X x).profile r ∈ (X x).grid.span r.2 → 0 < (X x).frame r 1 1)
  (hX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L), (X (K.map f x)).Agrees
    ((X x).comap (Canon.TopologicalSimplex.map f.unop)))

/-- The deformation to the four frames. -/
def signSweep : Sweep K ((fieldBord labelType).obj d) :=
  Sweep.ofBirthData (fun _ x ↦ (X x).signed (h x) (hpos x))
    fun _ _ f x _ w ↦ ((X x).signed_comap (h x) (hpos x) (hX f x) (h _)
      (hpos _)).family_comap_eq (a := ⦋_⦌) _ w

/-- It starts at the families of the data. -/
theorem signSweep_zero (L : SimplexCategoryᵒᵖ) (x : K.obj L) :
    (signSweep X p q h hpos hX).value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (X x).family (a := L.unop) (ContinuousMap.id _) :=
  (((X x).signed_zero (h x) (hpos x)).family_comap_eq
    (a := L.unop) _ (ContinuousMap.id _)).symm

/-- It ends at the families of the four frames. -/
theorem signSweep_one (L : SimplexCategoryᵒᵖ) (x : K.obj L) :
    (signSweep X p q h hpos hX).value x (b := L.unop.len)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      (BirthData.ofPair signFrames (Or.inr rfl) (h x) (X x).colour
        ((X x).centreSigns (c x) (hc x))).family (a := L.unop) (ContinuousMap.id _) :=
  (((X x).signed_one (h x) (c x) (hc x) (hpos x)).family_comap_eq
    (a := L.unop) _ (ContinuousMap.id _)).symm

end Minus

end CobordismLow.Sites
