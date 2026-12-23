import Canon.AlgebraicTopology.Quasicategory.Operad.TensK
import Canon.Lemmas.ComplementaryLemmas.EnrichedMapping.InitialSection
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.Transport.UliftColimit

/-!
# The unit algebra is initial

In a planar infinity-operad `q : V ⟶ N(Δᵒᵖ)` the objects over `[0]` are final over the base, so the
fibre over `[0]` is contractible.  As `[0]` is initial in `Δᵒᵖ`, a section that sends every edge to
a coCartesian edge, the unit algebra of a monoidal infinity-category, is initial among all the
sections of `q` (Gepner and Haugseng, *Enriched ∞-categories via nonsymmetric ∞-operads*,
Proposition 3.1.18).

## Main results

* `ComplementaryLemmas.exists_filler_over_zero`: boundaries over `[0]` can be filled.
* `ComplementaryLemmas.isStronglyInitial_unit`: the unit algebra is initial.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat
  Opposite

noncomputable section

namespace ComplementaryLemmas

variable {A V : SSet.{u}} {q : V ⟶ deltaOpNerve.{u}}

/-- In a planar infinity-operad every boundary in the fibre over `[0]` can be filled. -/
theorem exists_filler_over_zero (hq : IsPlanarInfinityOperad q) (n : ℕ)
    (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ V) (hσ : σ ≫ q = SSet.const (deltaOpVertex 0)) :
    ∃ τ : Δ[n + 1] ⟶ V, ∂Δ[n + 1].ι ≫ τ = σ ∧ τ ≫ q = SSet.const (deltaOpVertex 0) := by
  let v := boundaryVertex.{u} n (Fin.last (n + 1))
  have hv : q.app _ (σ.app _ v) = deltaOpVertex 0 :=
    (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ deltaOpNerve => φ.app _ v) hσ).trans
      (const_app_zero _ v)
  obtain ⟨τ, hτ, hτq, -⟩ := hq.2.2.1 0 (σ.app _ v) Fin.elim0 hv (fun i => i.elim0) n σ
    (fun i => i.elim0) (SSet.const (deltaOpVertex 0)) (fun i => i.elim0)
    (fun w hw => congrArg (σ.app _) (Subtype.ext hw)) (fun i => i.elim0) (fun i => i.elim0)
    (by rw [hσ, comp_const]) (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨τ, hτ, hτq⟩

/-- The object `[0]` is initial in `N(Δᵒᵖ)`. -/
theorem isStronglyInitial_deltaOpVertex_zero : IsStronglyInitial (deltaOpVertex.{u} 0) :=
  (isStronglyInitial_ulift_iff _).2 fun n σ hσ =>
    nerve_boundary_extension_of_isInitial (initialOpOfTerminal SimplexCategory.isTerminalZero) n σ
      hσ

/-- **The unit algebra is initial** among the sections of a planar infinity-operad, also when the
base is replaced by an isomorphic simplicial set. -/
theorem isStronglyInitial_unit (hq : IsPlanarInfinityOperad q) {I : deltaOpNerve.{u} ⟶ V}
    (hI : I ≫ q = 𝟙 _) (hc : ∀ e, IsCocartesianEdge q (I.app _ e)) (π : A ⟶ deltaOpNerve.{u})
    [IsIso π] (h : (π ≫ I) ≫ q = π) :
    IsStronglyInitial (vertexOfMap (r := q) (π ≫ I) h) := by
  have : InnerFibration q := ⟨hq.1⟩
  let a : A _⦋0⦌ := (inv π).app _ (deltaOpVertex 0)
  have ha : q.app _ ((π ≫ I).app _ a) = deltaOpVertex 0 := by
    have e : inv π ≫ (π ≫ I) ≫ q = 𝟙 _ := by rw [Category.assoc, IsIso.inv_hom_id_assoc, hI]
    exact congrArg (fun φ : deltaOpNerve.{u} ⟶ deltaOpNerve => φ.app _ (deltaOpVertex 0)) e
  exact isStronglyInitial_vertexOfMap (π ≫ I) h
    ((isStronglyInitial_app_iff_of_isIso (inv π) _).2 isStronglyInitial_deltaOpVertex_zero)
    (fun e => (FoundationalLemmas.LocalizationFibre.isCocartesianEdge_iff q _).1 (hc (π.app _ e)))
    fun n σ hσ _ => by
      rw [ha] at hσ ⊢
      exact exists_filler_over_zero hq n σ hσ

end ComplementaryLemmas
