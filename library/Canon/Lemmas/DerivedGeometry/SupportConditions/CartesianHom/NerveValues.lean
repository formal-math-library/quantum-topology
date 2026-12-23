/-
The functor of values of a map between nerves of categories.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ClassicalPoints
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveEdges

/-!
# Values of maps from nerves to nerves

A map from the nerve of a category to the nerve of a category with smaller sets of maps gives a
functor, and naturally equivalent maps give isomorphic functors.

## Main definitions and results

* `InfinityCat.nerveValues`: the functor.
* `InfinityCat.nonempty_iso_nerveValues`: natural equivalences give isomorphisms.
* `InfinityCat.nonempty_iso_nerveValues_nerveMap`: restriction along functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.NerveEdge

noncomputable section

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C]

/-- A natural equivalence of maps to a nerve has invertible components. -/
theorem isIso_homEquiv_componentEdge {S : SSet.{u + 1}} {F G : S ⟶ nerve C}
    (H : S ⊗ Δ[1] ⟶ nerve C) (h₀ : ι₀ ≫ H = F) (h₁ : ι₁ ≫ H = G)
    (hH : IsInvertibleTransformation H) (s : S _⦋0⦌) :
    IsIso (nerve.homEquiv (componentEdge H h₀ h₁ s)) :=
  (isInvertibleEdge_iff_isIso_homEquiv _).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := componentEdge H h₀ h₁ s)
      (component_eq_app_σ H s) (hH s))

variable {D : Type (u + 1)} [Category.{u + 1} D]

/-- The functor of values of a map from a nerve to a nerve. -/
def nerveValues (F : (nerve D : SSet.{u + 1}) ⟶ nerve C) : D ⥤ C where
  obj d := obj (F.app _ (nerveEquiv.symm d))
  map l := hom ((nerve.edgeMk l).map F)
  map_id d := (congrArg (fun e => hom (Edge.map e F)) (nerve.edgeMk_id d)).trans
    ((congrArg hom (Edge.map_id _ _)).trans (NerveEdge.hom_id _))
  map_comp l l' :=
    (hom_comp (((nerve.nonempty_compStruct_iff l l' (l ≫ l')).2 rfl).some.map F)).symm

/-- Naturally equivalent maps have isomorphic functors of values. -/
theorem nonempty_iso_nerveValues {F G : (nerve D : SSet.{u + 1}) ⟶ nerve C}
    (h : AreNaturallyEquivalent F G) : Nonempty (nerveValues F ≅ nerveValues G) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  exact ⟨NatIso.ofComponents
    (fun d => @asIso _ _ _ _ _ (isIso_homEquiv_componentEdge H h₀ h₁ hH (nerveEquiv.symm d)))
    fun {d d'} l => homEquiv_map_comp_componentEdge H h₀ h₁ (nerve.edgeMk l)⟩

/-- The values of a restriction are the restricted values. -/
theorem nonempty_iso_nerveValues_nerveMap {E : Type (u + 1)} [Category.{u + 1} E] (Φ : E ⥤ D)
    (F : (nerve D : SSet.{u + 1}) ⟶ nerve C) :
    Nonempty (Φ ⋙ nerveValues F ≅ nerveValues (nerveMap Φ ≫ F)) := by
  have h₀ : ∀ e : E, (nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm e) =
      nerveEquiv.symm (Φ.obj e) := fun e => ComposableArrows.ext₀ rfl
  refine ⟨NatIso.ofComponents
    (fun e => eqToIso (congrArg (fun x => obj (F.app _ x)) (h₀ e).symm)) fun {e e'} l => ?_⟩
  have h₁ : (nerve.edgeMk (Φ.map l)).edge =
      (nerveMap Φ).app (op ⦋1⦌) (nerve.edgeMk l).edge :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have key : ∀ {A B A' B' : C} (g : A' ⟶ B') (p p' : A = A') (q : B' = B) (q' : B = B'),
      (eqToHom p ≫ g ≫ eqToHom q) ≫ eqToHom q' = eqToHom p' ≫ g := by
    intro A B A' B' g p p' q q'
    subst p q
    simp
  exact (congrArg
    (· ≫ eqToHom (congrArg (fun x => obj (F.app _ x)) (h₀ e').symm)) (hom_congr ((nerve.edgeMk (Φ.map l)).map F)
    ((nerve.edgeMk l).map (nerveMap Φ ≫ F)) (congrArg (F.app _) (h₀ e).symm)
    (congrArg (F.app _) (h₀ e').symm) (congrArg (F.app _) h₁))).trans (key _ _
      (congrArg (fun x => obj (F.app _ x)) (h₀ e).symm) _ _)

end InfinityCat
