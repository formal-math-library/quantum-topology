import Canon.Lemmas.ComplementaryLemmas.SmallCocomplete.LeastUpperBound
import Canon.Lemmas.InfinityCat.Multilinear.Basic

/-!
# Universal maps of several variables, read off on objects

A map `r` between products of quasicategories is universal among the maps that preserve small
colimits in each variable if restriction along `r` is an equivalence of such maps, to every small
quasicategory with small colimits.  Since the latter are ordered sets up to equivalence, it suffices
to compare values at objects.

## Main results

* `ComplementaryLemmas.SmallCocomplete.isUniversalMultilinear_of_order`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open SSet hiding fullSubcomplex
open InfinityCat

noncomputable section

namespace ComplementaryLemmas.SmallCocomplete

/-- The edges of a full simplicial subset are those of the ambient simplicial set. -/
theorem nonempty_edge_fullSubcomplex {X : SSet.{u}} {P : Set (X _⦋0⦌)}
    {x y : (fullSubcomplex X P : SSet.{u}) _⦋0⦌} (e : Edge (X := X) x.1 y.1) :
    Nonempty (Edge x y) := by
  have h : e.edge ∈ (fullSubcomplex X P).obj (op ⦋1⦌) := fun v => by
    obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
      rw [SimplexCategory.eq_const_of_zero v, SimplexCategory.δ_one_eq_const,
        SimplexCategory.δ_zero_eq_const]
      match v 0 with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    · exact Eq.mpr (congrArg (· ∈ P) e.src_eq) ((vertex_mem_fullSubcomplex_iff _).1 x.2)
    · exact Eq.mpr (congrArg (· ∈ P) e.tgt_eq) ((vertex_mem_fullSubcomplex_iff _).1 y.2)
  exact ⟨Edge.mk ⟨e.edge, h⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {X : ι → SSet.{u}} {Y : κ → SSet.{u}}
  [∀ i, Quasicategory (X i)] [∀ j, Quasicategory (Y j)]

/-- **A criterion for universality**: among multilinear maps to small cocomplete
infinity-categories, all is decided by the order of the values at objects. -/
theorem isUniversalMultilinear_of_order (r : piSSet X ⟶ piSSet Y)
    (h₁ : ∀ (E : SSet.{u}) [Quasicategory E], (∀ K : SSet.{u}, HasColimitsOfShape K E) →
      ∀ f : piSSet Y ⟶ E, PreservesColimitsSeparately.{u} f →
        PreservesColimitsSeparately.{u} (r ≫ f))
    (h₂ : ∀ (E : SSet.{u}) [Quasicategory E], (∀ K : SSet.{u}, HasColimitsOfShape K E) →
      ∀ f f' : piSSet Y ⟶ E, PreservesColimitsSeparately.{u} f →
        PreservesColimitsSeparately.{u} f' →
        (∀ x, Nonempty (Edge ((r ≫ f).app (op ⦋0⦌) x) ((r ≫ f').app (op ⦋0⦌) x))) →
        ∀ y, Nonempty (Edge (f.app (op ⦋0⦌) y) (f'.app (op ⦋0⦌) y)))
    (h₃ : ∀ (E : SSet.{u}) [Quasicategory E], (∀ K : SSet.{u}, HasColimitsOfShape K E) →
      ∀ g : piSSet X ⟶ E, PreservesColimitsSeparately.{u} g →
        ∃ f : piSSet Y ⟶ E, PreservesColimitsSeparately.{u} f ∧ ∀ x,
          Nonempty (Edge ((r ≫ f).app (op ⦋0⦌) x) (g.app (op ⦋0⦌) x)) ∧
          Nonempty (Edge (g.app (op ⦋0⦌) x) ((r ≫ f).app (op ⦋0⦌) x))) :
    IsUniversalMultilinear.{u} r := by
  intro E _ hE'
  have hE : ∀ K : SSet.{u}, HasColimitsOfShape K E := fun K => hE' K fun _ => inferInstance
  let P := multilinearMaps.{u} Y E
  let Q := multilinearMaps.{u} X E
  let t := (fullSubcomplex _ P).ι ≫ (pre r).app E
  have hom_t (v : (fullSubcomplex _ P : SSet.{u}) _⦋0⦌) :
      homOfVertex (t.app _ v) = r ≫ homOfVertex v.1 := homOfVertex_pre r v.1
  have hP (v : (fullSubcomplex _ P : SSet.{u}) _⦋0⦌) :
      PreservesColimitsSeparately.{u} (homOfVertex v.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 v.2
  have ht (v) : t.app _ v ∈ Q := by
    change PreservesColimitsSeparately.{u} (homOfVertex (t.app _ v))
    rw [hom_t]
    exact h₁ E hE _ (hP v)
  refine ⟨Subcomplex.lift t (range_le_fullSubcomplex t ht), Subcomplex.lift_ι _ _,
    isEquivalence_of_order
      (fun K => hasColimitsOfShape_multilinearMaps hE' K fun _ => inferInstance)
      (fun K => hasColimitsOfShape_multilinearMaps hE' K fun _ => inferInstance) _ ?_ ?_⟩
  · rintro x y ⟨e⟩
    have h := (nonempty_edge_iff hE).1 ⟨e.map (fullSubcomplex _ Q).ι⟩
    obtain ⟨e'⟩ := (nonempty_edge_iff hE).2 (h₂ E hE _ _ (hP x) (hP y) fun a => by
      rw [← hom_t, ← hom_t]
      exact h a)
    exact nonempty_edge_fullSubcomplex e'
  · intro z
    obtain ⟨f, hf, hf'⟩ := h₃ E hE (homOfVertex z.1) ((vertex_mem_fullSubcomplex_iff _).1 z.2)
    have hf₁ : diagramVertex f ∈ P := by
      change PreservesColimitsSeparately.{u} (homOfVertex (diagramVertex f))
      rwa [homOfVertex_diagramVertex_eq]
    let x : (fullSubcomplex _ P : SSet.{u}) _⦋0⦌ :=
      ⟨diagramVertex f, (vertex_mem_fullSubcomplex_iff _).2 hf₁⟩
    have hx : homOfVertex (t.app _ x) = r ≫ f := by
      rw [hom_t, homOfVertex_diagramVertex_eq]
    refine ⟨x, ?_, ?_⟩
    · obtain ⟨e⟩ := (nonempty_edge_iff hE (v := t.app _ x) (v' := z.1)).2 fun a => by
        rw [hx]
        exact (hf' a).1
      exact nonempty_edge_fullSubcomplex e
    · obtain ⟨e⟩ := (nonempty_edge_iff hE (v := z.1) (v' := t.app _ x)).2 fun a => by
        rw [hx]
        exact (hf' a).2
      exact nonempty_edge_fullSubcomplex e

end ComplementaryLemmas.SmallCocomplete
