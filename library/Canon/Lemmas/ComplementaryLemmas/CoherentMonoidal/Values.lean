import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Cylinder
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Homotopies

/-!
# Values of homotopies at objects

A morphism of diagrams `K ⟶ U` in the underlying infinity-category `U` of a symmetric monoidal
infinity-category has a value at every vertex of `K`, a morphism of the homotopy category of `U`.
The value of the morphism of a homotopy is the class of the edge that the vertex traces.

## Main definitions and results

* `ComplementaryLemmas.CoherentMonoidal.valueHom`: the value of a morphism of diagrams.
* `ComplementaryLemmas.CoherentMonoidal.valueHom_diagramHom`: the value for a homotopy.
* `ComplementaryLemmas.CoherentMonoidal.componentwiseInvertible_toHomotopy`: an isomorphism of diagrams is
  given by a homotopy with invertible components.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

namespace ComplementaryLemmas.CoherentMonoidal

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}

/-- The class of an edge in the homotopy category. -/
noncomputable abbrev cls {x y : (underlyingSSet C) _⦋0⦌} (f : Edge x y) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlyingSSet C)) x ⟶
      Truncated.HomotopyCategory.mk y :=
  Truncated.HomotopyCategory.homMk f.toTruncated

/-- The value of a morphism of diagrams at a vertex. -/
noncomputable def valueHom {p q : K ⟶ underlyingSSet C} (m : diagramColour p ⟶ diagramColour q)
    (z : K _⦋0⦌) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlyingSSet C)) (p.app _ z) ⟶
      Truncated.HomotopyCategory.mk (q.app _ z) :=
  (underlyingToColours C).preimage
    (mapHom (evalFunctor C z) m (colour_eval p z) (colour_eval q z))

theorem valueHom_comp {p q r : K ⟶ underlyingSSet C} (m : diagramColour p ⟶ diagramColour q)
    (n : diagramColour q ⟶ diagramColour r) (z : K _⦋0⦌) :
    valueHom (m ≫ n) z = valueHom m z ≫ valueHom n z :=
  (underlyingToColours C).map_injective (by
    rw [Functor.map_comp]
    simp only [valueHom, Functor.map_preimage]
    exact mapHom_comp _ _ _ _ _ _)

theorem valueHom_id (p : K ⟶ underlyingSSet C) (z : K _⦋0⦌) :
    valueHom (𝟙 (diagramColour p)) z = 𝟙 _ :=
  (underlyingToColours C).map_injective (by
    simp only [valueHom, Functor.map_preimage]
    exact (mapHom_id _ _ _).trans ((underlyingToColours C).map_id _).symm)

/-- The value of the morphism of a homotopy is the class of its component. -/
theorem valueHom_diagramHom {p q : K ⟶ underlyingSSet C} (h : K ⊗ Δ[1] ⟶ underlyingSSet C)
    (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q) (z : K _⦋0⦌) :
    valueHom (diagramHom h h₀ h₁) z = cls (MapEdge.component h h₀ h₁ z) :=
  (underlyingToColours C).map_injective (by
    simp only [valueHom, Functor.map_preimage]
    rw [mapHom, map_eval_diagramHom]
    simp)

/-- An invertible morphism of diagrams is given by homotopies with invertible components. -/
theorem nonempty_invStruct_of_isIso {p q : K ⟶ underlyingSSet C}
    (h : K ⊗ Δ[1] ⟶ underlyingSSet C) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q)
    (hi : IsIso (diagramHom h h₀ h₁)) (z : K _⦋0⦌) :
    Nonempty (MapEdge.component h h₀ h₁ z).InvStruct := by
  have : Quasicategory (underlyingSSet C) := inferInstance
  refine SSet.nonempty_invStruct_of_isIso_homMk _ ?_
  have h' := (isIso_diagramHom_iff h h₀ h₁).1 hi
  exact (MapEdge.isInvertibleTransformation_iff h h₀ h₁).1 h' z

/-- The homotopy chosen for an isomorphism of diagrams has invertible components. -/
theorem componentwiseInvertible_toHomotopy {p q p' q' : K ⟶ underlyingSSet C}
    (i : diagramColour p ≅ diagramColour q) (h₀ : ι₀ ≫ homotopyOf i.hom = p')
    (h₁ : ι₁ ≫ homotopyOf i.hom = q') :
    (toHomotopy (homotopyOf i.hom) h₀ h₁).ComponentwiseInvertible := fun z => by
  obtain rfl := (ι₀_homotopyOf i.hom).symm.trans h₀
  obtain rfl := (ι₁_homotopyOf i.hom).symm.trans h₁
  rw [toHomotopy_component]
  refine nonempty_invStruct_of_isIso _ _ _ ?_ z
  rw [diagramHom_homotopyOf]
  exact i.isIso_hom

end ComplementaryLemmas.CoherentMonoidal
