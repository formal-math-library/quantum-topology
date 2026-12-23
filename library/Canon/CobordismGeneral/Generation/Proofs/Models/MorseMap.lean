import Canon.CobordismGeneral.Generation.Proofs.Models.MorseStraight
import Canon.CobordismGeneral.Sites.Proofs.Patches.Sweep
import Canon.CobordismLow.DimensionOne.Proofs.Open.ArcMap
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Sweep

/-!
# Families of Morse data go straight to those of the standard models

Morse data over each simplex of a simplicial set read in the framings, agreeing on faces, go
linearly to the standard models of the framings read.  These paths form a sweep.

## Main definitions

* `CobordismGeneral.Generation.straightSweep`: the deformation.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

open QuadraticData

variable {n c : ℕ} {d : Local.Index (n + 1)} (β : Fin (Bridge.toCanonGamma.obj d.1).card)
  {θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2} {K : SSet.{0}}
  {R : DimensionOne.SimplexReading K (FramingSpace c (n + 1))}
  {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    QuadraticData n (Canon.TopologicalSimplex L.unop.len) fun r ↦ (d.2.unop r).len}
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), (X x).IsMorseData (R.read x) θ)
  (hX : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : Canon.TopologicalSimplex L'.unop.len),
    (X (K.map f x)).SameAt s (X x) (Canon.TopologicalSimplex.map f.unop s))

/-- The paths to the standard models deform the map. -/
def straightSweep : CobordismLow.Sites.Sweep K ((fieldBord (labelType (n + 1))).obj d) where
  value _ x b w := (h x).isMorseData_toStandard.admissible.family β (a := ⦋b⦌) w
  map_value _ x b b' α w :=
    ((h x).isMorseData_toStandard.admissible.family_comp_map β (a := ⦋b⦌) (b := ⦋b'⦌) w α).symm
  value_map _ _ f x b w :=
    (h (K.map f x)).isMorseData_toStandard.admissible.family_congr
      (h x).isMorseData_toStandard.admissible β (a := ⦋b⦌) w
      (((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id I)).comp w) fun s ↦
      (h (K.map f x)).sameAt_toStandard (h x) (hX f x (w s).1)
        (DFunLike.congr_fun (R.read_map f x) (w s).1) (w s).2

end CobordismGeneral.Generation
