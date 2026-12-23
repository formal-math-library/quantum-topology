import Canon.CobordismGeneral.Values.Proofs.FrameChange.Members
import Canon.CobordismProgram.Host.Proofs.FrameChange.LabelReflection

/-!
# Members at reflected parameters, in a host

When the grid and the profile of a map of models are the same at two parameters and the framing at
the second is the reflection of that at the first, the member at the second parameter is the member
at the first followed by the symmetry of labelled bordisms, also inside a class of critical data
which the symmetry keeps. This is shown here in the classes of a host, for models level in the last
coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherCat

open CobordismLow

open CobordismLow.Local (insertParam)

open CobordismGeneral.Generation

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {d k : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  (B : C(P, FramingSpace k (d + 1))) {kk : Fin (d + 1) → SimplexCategory}
  {D : MovingGrid P fun r ↦ (kk r).len} {μ : (Fin d → ℝ) × P → ℝ} {c : ℕ}
  {X : Local.Diagram (d + 1)} (ρ : X ⟶ Local.corep (Local.Index.mk 1 kk))
  (hρ : ∀ {e : Local.Index (d + 1)} {l : SimplexCategoryᵒᵖ} (x : (X.obj e).obj l),
    IsProfileModel (faceGrid (k := kk) D ((ρ.app e).app l x : Local.Index.mk 1 kk ⟶ e))
      (timedRows B) μ (modelForm B c) (standardFrame d P)
      (colour (k := kk) ((ρ.app e).app l x : Local.Index.mk 1 kk ⟶ e)))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

omit [TopologicalSpace P] [T2Space P] in
/-- A reflected member of the labelled bordisms is one in a class which the reflection keeps. -/
theorem insertParam_reflect_of_comp_ι {Q : ℕ} {j : ℕ} (r : Fin (d + 1)) (hj : j ≠ d + 1)
    (hr : r ≠ Fin.last d) {s s' : S _⦋0⦌}
    {w : X ⋙ tensorRight S ⟶ (criticalSub Q).toDiagram}
    {u : X ⋙ tensorRight S ⟶ Opens.fieldBord (labelType (d + 1))}
    (hw : w ≫ (criticalSub Q).ι = u)
    (h : insertParam X s' ≫ u = (insertParam X s ≫ u) ≫ frameReflection j r) :
    insertParam X s' ≫ w = (insertParam X s ≫ w) ≫ criticalReflection j r hj hr := by
  rw [← cancel_mono (criticalSub Q).ι]
  simp only [Category.assoc, hw, h, criticalReflection_ι]
  rw [← reassoc_of% hw]

end CobordismProgram.Host
