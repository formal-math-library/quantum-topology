import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Setting
import Canon.CobordismLow.Structured.Proofs.Opens.Deform

/-!
# Colours that turn along a piece of curve

The colour of an elbow with a turning colour factors through a coordinate on the elbow, a real
number.  A path of maps of colours gives a natural homotopy between the maps it induces on
coloured curves at its ends, so, as the line contracts, reading real colours along a path of
colours is homotopic to reading all of them as the colour at zero.  Hence in a theory on coloured
curves the value of such an elbow is joined to the value of the plain one by an edge which, at
the ends of the elbow, is the value of the points moved along the path of colours.

## Main definitions

* `CobordismLow.Slices.recolour f`: coloured curves, with the colours read along a map.
* `CobordismLow.Slices.colourHomotopy F`: the natural homotopy of a path of maps of colours.
* `CobordismLow.Slices.colourEdge F c`: the edge it gives from a coloured curve.
* `CobordismLow.Slices.contractLine f`: the contraction of a path to its value at zero.

## Main results

* `CobordismLow.Slices.isHomotopic_precomp_recolour`: restrictions along the ends are homotopic.
* `CobordismLow.Slices.isHomotopic_precomp_recolour_line`: so a path of colours may be replaced
  by its value at zero.
-/

open CategoryTheory Simplicial Opposite Canon.Bordism HigherCat MonoidalCategory
open scoped unitInterval

noncomputable section

namespace CobordismLow.Slices

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Coloured curves, with the colours read along a map. -/
def recolour (f : C(X, Y)) :
    Opens.fieldBord (colouredFrameType X) ⟶ Opens.fieldBord (colouredFrameType Y) :=
  Opens.fieldBordMap
    ⟨fun v ↦ (v.1, f v.2), continuous_fst.prodMk (f.continuous.comp continuous_snd)⟩
    fun _ _ h ↦ ⟨h.1, trivial⟩

variable (F : C(I × X, Y))

/-- The map of colours at a time of a path of them. -/
abbrev colourAt (t : I) : C(X, Y) :=
  F.comp ⟨fun x ↦ (t, x), continuous_const.prodMk continuous_id⟩

/-- A path of maps of colours, on the values of coloured framings. -/
def colourPath : C(I × (colouredFrameType X).Value, (colouredFrameType Y).Value) :=
  ⟨fun z ↦ (z.2.1, F (z.1, z.2.2)), (continuous_fst.comp continuous_snd).prodMk
    (F.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

/-- Changing colours keeps framings admissible. -/
theorem isAdmissible_colourPath (t : I) (W : Submodule ℝ (Ambient 1))
    (x : (colouredFrameType X).Value) (h : (colouredFrameType X).IsAdmissible W x) :
    (colouredFrameType Y).IsAdmissible W (Opens.atTime (colourPath F) t x) :=
  ⟨h.1, trivial⟩

/-- The homotopy of coloured curves given by a path of maps of colours. -/
def colourHomotopy : Opens.fieldBord (colouredFrameType X) ⋙ tensorRight Δ[1] ⟶
    Opens.fieldBord (colouredFrameType Y) where
  app d := Opens.deformMap (colourPath F) (isAdmissible_colourPath F) d
  naturality _ _ u := Opens.map_deformMap (colourPath F) (isAdmissible_colourPath F) u

/-- The homotopy starts at the colours at time zero. -/
theorem ι₀_colourHomotopy (d : Local.Index 1) :
    SSet.ι₀ ≫ (colourHomotopy F).app d = (recolour (colourAt F 0)).app d :=
  Opens.ι₀_deformMap (colourPath F) (isAdmissible_colourPath F) d

/-- The homotopy ends at the colours at time one. -/
theorem ι₁_colourHomotopy (d : Local.Index 1) :
    SSet.ι₁ ≫ (colourHomotopy F).app d = (recolour (colourAt F 1)).app d :=
  Opens.ι₁_deformMap (colourPath F) (isAdmissible_colourPath F) d

/-- **Restrictions along the ends of a path of maps of colours are homotopic.** -/
theorem isHomotopic_precomp_recolour (G : Local.Diagram 1) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (recolour (colourAt F 0)) G)
      (Canon.mapSpace.precomp (recolour (colourAt F 1)) G) :=
  .of_homotopy _ (Canon.mapSpace.ι₀_precompHomotopy (ι₀_colourHomotopy F) G)
    (Canon.mapSpace.ι₁_precompHomotopy (ι₁_colourHomotopy F) G)

/-- The edge from a coloured curve given by a path of maps of colours. -/
def colourEdge {d : Local.Index 1} (c : ((Opens.fieldBord (colouredFrameType X)).obj d) _⦋0⦌) :
    ((Opens.fieldBord (colouredFrameType Y)).obj d) _⦋1⦌ :=
  ((colourHomotopy F).app d).app _
    (((Opens.fieldBord (colouredFrameType X)).obj d).σ 0 c,
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- A path of colours, contracted to its value at zero. -/
def contractLine (f : C(ℝ, Y)) : C(I × ℝ, Y) :=
  f.comp ⟨fun z ↦ (1 - (z.1 : ℝ)) * z.2,
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd⟩

/-- **Real colours read along a path may all be read as its value at zero.** -/
theorem isHomotopic_precomp_recolour_line (f : C(ℝ, Y)) (G : Local.Diagram 1) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (recolour f) G)
      (Canon.mapSpace.precomp (recolour (ContinuousMap.const ℝ (f 0))) G) := by
  have h₀ : colourAt (contractLine f) 0 = f := ContinuousMap.ext fun r ↦
    congrArg f (by simp)
  have h₁ : colourAt (contractLine f) 1 = ContinuousMap.const ℝ (f 0) :=
    ContinuousMap.ext fun r ↦ congrArg f (by simp)
  simpa only [h₀, h₁] using isHomotopic_precomp_recolour (contractLine f) G

end CobordismLow.Slices
