import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Ind-completions and equivalences of their targets

A functor that exhibits an Ind-completion after an equivalence of the target exhibits one, when
the target has small filtered colimits.

## Main results

* `InfinityCat.IsIndCompletion.of_comp_isEquivalence`.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite
open SSet hiding Homotopy
open scoped Cardinal

namespace InfinityCat

/-- A functor that exhibits an Ind-completion after an equivalence exhibits one itself. -/
theorem IsIndCompletion.of_comp_isEquivalence {C D D' : SSet.{u}} {j : C ⟶ D} {e : D ⟶ D'}
    (h : IsIndCompletion.{w} (j ≫ e)) (he : IsEquivalence e)
    (hD : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ D),
      SSet.IsCardinalFiltered.{w} ℵ₀ K → ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c) :
    IsIndCompletion.{w} j := by
  obtain ⟨_, _, -, hff, hcpt, hgen⟩ := h
  obtain ⟨_, _, (g : D' ⟶ D), h₁, h₂⟩ := he
  have hg : IsEquivalence g := ⟨inferInstance, inferInstance, e, h₂.symm, h₁.symm⟩
  have hv : ∀ x, D.VertexIso (g.app _ (e.app _ x)) x := fun x =>
    vertexIso_app_of_areNaturallyEquivalent h₁.symm x
  refine ⟨inferInstance, inferInstance, hD, ?_, fun a => ?_, fun P hP hcl y => ?_⟩
  · have hj := h₁.comp_left j
    simp only [Category.comp_id, ← Category.assoc] at hj
    have hff' : IsFullyFaithful (j ≫ e) := hff.toInfinityCat
    have hjg : IsFullyFaithful ((j ≫ e) ≫ g) :=
      isFullyFaithful_iff_isHomEquivalence.2 ((isFullyFaithful_iff_isHomEquivalence.1 hff').comp
        (isFullyFaithful_iff_isHomEquivalence.1 hg.isFullyFaithful))
    have hj' : IsFullyFaithful j := IsFullyFaithful.of_areNaturallyEquivalent hjg hj.symm
    exact hj'.toQuasicategory
  · obtain ⟨i⟩ := hv (j.app _ a)
    exact isCardinalCompact_of_vertexIso ⟨i.symm⟩ (hg.isCardinalCompact_app (hcpt a))
  · refine of_vertexIso_of_closed hcl (hv y) (hgen (fun x => P (g.app _ x))
      (fun a => of_vertexIso_of_closed hcl ⟨(hv (j.app _ a)).some.symm⟩ (hP a))
      (fun K hK p c hfil hc hk => ?_) (e.app _ y))
    have := hcl K hK (p ≫ g) ((coconeSpaceMap g p).app _ c) hfil
      ((mapsToColimit_iff _ _).1 ((hg.mapsToColimit_iff c).2 hc)) hk
    rwa [coconeApex_coconeSpaceMap] at this

end InfinityCat
