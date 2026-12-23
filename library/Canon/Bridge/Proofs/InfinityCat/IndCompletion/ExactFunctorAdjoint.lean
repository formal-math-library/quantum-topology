import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndPresentable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactExtension
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactInclusion
import Canon.Lemmas.InfinityCat.Proofs.IndBicocontinuous
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall
import Canon.Lemmas.InfinityCat.Stable.RightAdjointCompact
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Extensions of exact functors to Ind-completions and their right adjoints

Let `j : C ⟶ D` and `j' : C' ⟶ D'` exhibit Ind-completions, with `C` having finite colimits and a
small set of objects up to isomorphism.  The filtered extension of a right exact `f : C ⟶ C'` has
a right adjoint, and when `D` and `D'` are stable this right adjoint preserves small colimits, the
extension keeping the values compact.

See more: Lurie, *Higher topos theory*, Propositions 5.5.1.9 and 5.5.7.2; *Higher algebra*,
Proposition 1.1.4.1.

## Main results

* `InfinityCat.IsIndCompletion.exists_adjunction_of_extension`: the right adjoint.
* `InfinityCat.IsIndCompletion.preservesSmallColimits_adjoint_of_extension`: it preserves colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

variable {C C' : SSet.{u}}

variable {D D' : SSet.QCat.{u}} {j : C ⟶ D.obj} {j' : C' ⟶ D'.obj}

/-- The filtered extension of a right exact functor between Ind-completions has a right
adjoint. -/
theorem IsIndCompletion.exists_adjunction_of_extension (hj : IsIndCompletion.{w} j)
    (hj' : IsIndCompletion.{w} j') (hC : SSet.HasFiniteColimits C)
    (hDc : SSet.IsCocomplete.{w} D.obj) (hD'c : SSet.IsCocomplete.{w} D'.obj)
    (hDs : HasSmallFillers.{w} D.obj) (hD's : HasSmallFillers.{w} D'.obj)
    {f : C ⟶ C'} (hf : SSet.IsRightExact f) (S : Set (C _⦋0⦌)) [Small.{w} S]
    (hS : ∀ c, ∃ s ∈ S, C.VertexIso s c) {F : D ⟶ D'}
    (hF : IsFilteredExtension.{w} j (f ≫ j') F.hom) :
    ∃ G : D' ⟶ D, Nonempty (Adjunction F G) := by
  obtain ⟨hFc, hFe⟩ := hF
  have : Quasicategory C := hj.fst
  have : Quasicategory C' := hj'.fst
  have : Quasicategory D.obj := D.property
  have : Quasicategory D'.obj := D'.property
  have hjx := hj.isRightExact fun N _ =>
    hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_isCocomplete hDc) N
  have hj'x := hj'.isRightExact fun N _ =>
    hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_isCocomplete hD'c) N
  refine hj.exists_adjunction_of_isRightExact hDs hD's hFc hC hjx
    (isRightExact_of_areNaturallyEquivalent (hasFiniteColimits_of_isCocomplete hD'c)
      (isRightExact_comp hf hj'x) hFe.symm) S fun a => ?_
  obtain ⟨s, hs, ⟨i⟩⟩ := hS a
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (a := s) (b := a) i
  exact ⟨s, hs, e.map j, he.map j⟩

/-- Between stable Ind-completions a right adjoint of a filtered extension preserves small
colimits. -/
theorem IsIndCompletion.preservesSmallColimits_adjoint_of_extension (hj : IsIndCompletion.{w} j)
    (hj' : IsIndCompletion.{w} j') (hD : SSet.IsStableCategory D.obj)
    (hD' : SSet.IsStableCategory D'.obj)
    (hDc : SSet.IsCocomplete.{w} D.obj) (hD'c : SSet.IsCocomplete.{w} D'.obj)
    (hDs : HasSmallFillers.{w} D.obj) (hD's : HasSmallFillers.{w} D'.obj)
    {f : C ⟶ C'} (S : Set (C _⦋0⦌)) (hS : ∀ c, ∃ s ∈ S, C.VertexIso s c)
    (S' : Set (C' _⦋0⦌)) [Small.{w} S'] (hS' : ∀ c, ∃ s ∈ S', C'.VertexIso s c)
    {F : D ⟶ D'} (hF : IsFilteredExtension.{w} j (f ≫ j') F.hom) {G : D' ⟶ D}
    (adj : Adjunction F G) : SSet.PreservesSmallColimits.{w} G.hom := by
  have : Quasicategory D.obj := D.property
  have : Quasicategory D'.obj := D'.property
  obtain ⟨_, _, -, -, hcpt, -⟩ := id hj
  obtain ⟨_, _, -, -, hcpt', -⟩ := id hj'
  refine adj.preservesSmallColimits_of_detectsInvertible hD hD' hDc hD'c hDs.locallySmall
    hD's.locallySmall (S := j.app (op ⦋0⦌) '' S) ?_ ?_ (hj.detectsInvertible _ fun a => ?_)
    (j'.app (op ⦋0⦌) '' S') ?_ (hj'.detectsInvertible _ fun a => ?_)
  · rintro _ ⟨s, -, rfl⟩
    exact hcpt s
  · rintro _ ⟨s, -, rfl⟩
    have e : D'.obj.VertexIso (F.hom.app _ (j.app _ s)) (j'.app _ (f.app _ s)) :=
      vertexIso_app_of_areNaturallyEquivalent hF.2 s
    exact isCardinalCompact_of_vertexIso e (hcpt' (f.app _ s))
  · obtain ⟨s, hs, ⟨i⟩⟩ := hS a
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (a := s) (b := a) i
    exact ⟨_, ⟨s, hs, rfl⟩, e.map j, he.map j⟩
  · rintro _ ⟨s, -, rfl⟩
    exact hcpt' s
  · obtain ⟨s, hs, ⟨i⟩⟩ := hS' a
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (a := s) (b := a) i
    exact ⟨_, ⟨s, hs, rfl⟩, e.map j', he.map j'⟩

end InfinityCat
