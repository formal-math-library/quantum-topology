import Canon.FiniteTypeFoundations.JacobiCategory.Space

/-!
# Changes of colours compose

Two changes of colours made one after the other are the change along the composed map, and the
identity map changes nothing, for diagrams and for series.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C C' C'' : Type}

namespace DiagramSpace

/-- Two changes of colours make one. -/
theorem recolour_recolour_apply (u : C → C') (w : C' → C'') (x : DiagramSpace k C) :
    recolour k w (recolour k u x) = recolour k (w ∘ u) x := by
  have h : (recolour k w).toLinearMap.comp (recolour k u).toLinearMap =
      (recolour k (w ∘ u)).toLinearMap :=
    hom_ext fun n L _ _ G col => by simp [Function.comp_assoc]
  exact LinearMap.congr_fun h x

/-- The identity map changes no colour. -/
theorem recolour_id_apply (x : DiagramSpace k C) : recolour k id x = x := by
  have h : (recolour k (id : C → C)).toLinearMap = LinearMap.id :=
    hom_ext fun n L _ _ G col => by simp
  exact LinearMap.congr_fun h x

end DiagramSpace

namespace JacobiSeries

/-- Two changes of colours of a series make one. -/
theorem recolour_recolour_apply (u : C → C') (w : C' → C'') (x : JacobiSeries k C) :
    recolour k w (recolour k u x) = recolour k (w ∘ u) x :=
  GradedCompletion.ext fun d => by
    simp only [recolour, GradedCompletion.component_map, DiagramSpace.recolour_recolour_apply]

/-- The identity map changes no series. -/
theorem recolour_id_apply (x : JacobiSeries k C) : recolour k id x = x :=
  GradedCompletion.ext fun d => by
    simp only [recolour, GradedCompletion.component_map, DiagramSpace.recolour_id_apply]

end JacobiSeries

end FiniteTypeFoundations

end
