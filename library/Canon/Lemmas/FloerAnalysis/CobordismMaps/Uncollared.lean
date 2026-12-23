/-
Based cobordisms without collars.
-/
import Canon.FloerAnalysis.BasedCobordism
import Canon.Lemmas.Checks.UncollaredBordism

/-!
# Based cobordisms without collars

The four-manifold of a based cobordism carries collars of its two ends.  They are no restriction:
every connected compact oriented four-manifold whose boundary is identified with `-Y ⊔ Y'` and every
path in it between the base points are a based cobordism.

## Main result

* `FloerAnalysis.BasedCobordism.surjective_toUncollared`
-/

open Checks Function

noncomputable section

namespace FloerAnalysis.BasedCobordism

variable {X X' : BasedThreeManifold}

variable (X X') in
/-- The connected compact oriented four-manifolds whose boundary is identified with `-Y ⊔ Y'`, with
a path between the base points. -/
abbrev Uncollared : Type 1 :=
  Σ V : {V : UncollaredBordism X.toClosedOrientedManifold X'.toClosedOrientedManifold //
    ConnectedSpace V.carrier}, Path (V.1.inEnd X.basepoint) (V.1.outEnd X'.basepoint)

/-- A based cobordism without its collars. -/
def toUncollared (W : BasedCobordism X X') : Uncollared X X' :=
  ⟨⟨.ofBordism W.bordism, W.connectedSpace⟩, W.arc⟩

/-- **Every connected cobordism with a path** between the base points has collars. -/
theorem surjective_toUncollared :
    Surjective (toUncollared : BasedCobordism X X' → Uncollared X X') := by
  rintro ⟨⟨V, hV⟩, γ⟩
  obtain ⟨B, rfl⟩ := V.exists_ofBordism_eq
  exact ⟨{ bordism := B, connectedSpace := hV, arc := γ }, rfl⟩

end FloerAnalysis.BasedCobordism
