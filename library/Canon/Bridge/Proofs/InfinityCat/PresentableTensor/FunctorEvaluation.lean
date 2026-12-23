import Canon.Bridge.Proofs.InfinityCat.KanExtensions.Adjunction
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Corepresentable
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.FunctorEvaluation
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Evaluation of functors at a vertex

For a cocomplete quasicategory `E` and a small quasicategory `J`, evaluation of functors from `J`
to `E` at a vertex has a left adjoint, the left Kan extension from that vertex, and it carries
compact objects to compact objects.

See more: Lurie, *Higher topos theory*, Proposition 5.5.3.6.

## Main results

* `InfinityCat.exists_leftAdjoint_evalAt`: left adjoints of evaluations.
* `InfinityCat.exists_small_compact_functors`: a small set of compact functors containing the
  extensions from the vertices of given small compact objects.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J E : SSet.{u}} [Quasicategory E]

/-- Evaluation at a vertex of a small quasicategory has a left adjoint when the target is
cocomplete. -/
theorem exists_leftAdjoint_evalAt [Quasicategory J] (hJ : ∀ n, Small.{w} (J.obj n))
    (hE : IsCocomplete.{w} E) (j : J _⦋0⦌) :
    ∃ F : (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(ihom J).obj E, inferInstance⟩,
      Nonempty (InfinityCat.Adjunction F
        (ObjectProperty.homMk (SSet.evalAt E j) :
          (⟨(ihom J).obj E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩)) := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  have : ∀ n, Small.{w} ((Δ[0] : SSet.{u}).obj n) := fun n => by
    obtain ⟨⟨m⟩⟩ := n
    exact Countable.toSmall _
  obtain ⟨-, -, -, F, adj, -, -⟩ := KanExtensions.exists_leftAdjoint (E := E)
    (SSet.const j : (Δ[0] : SSet.{u}) ⟶ J) fun G =>
      hasColimitsAlong_of_hasColimitsOfShape _ (hasSmallSimplices_of_small (X := J)) (fun K hK =>
        hasColimitsOfShape_of_isCocomplete hE hK) G
  let k : (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨(ihom (Δ[0] : SSet.{u})).obj E, inferInstance⟩ :=
    ObjectProperty.homMk (MonoidalClosed.curry (snd (Δ[0] : SSet.{u}) E))
  let e : (⟨(ihom (Δ[0] : SSet.{u})).obj E, inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨E, inferInstance⟩ :=
    ObjectProperty.homMk (SSet.evalAt E (stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨adj'⟩ := Adjunction.nonempty_comp
    (Adjunction.ofIso k e curry_snd_evalAt_point evalAt_point_curry_snd) adj
  refine ⟨k ≫ F, ?_⟩
  rw [show (ObjectProperty.homMk (SSet.evalAt E j) :
      (⟨(ihom J).obj E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩) =
      KanExtensions.restriction (SSet.const j) ≫ e from
    ObjectProperty.hom_ext _ (pre_const_evalAt j).symm]
  exact ⟨adj'⟩

/-- For a small set `S` of compact objects of `E` there is a small set of compact functors
containing the left extension of each member from each vertex: the value at it of a left adjoint
of evaluation at that vertex. -/
theorem exists_small_compact_functors [Quasicategory J] (hJ : ∀ n, Small.{w} (J.obj n))
    (hE : IsCocomplete.{w} E) {κ : Cardinal.{w}} (S : Set (E _⦋0⦌)) [Small.{w} S]
    (hS : ∀ s ∈ S, IsCardinalCompact.{w} κ s) :
    ∃ T : Set (((ihom J).obj E) _⦋0⦌), Small.{w} T ∧ (∀ t ∈ T, IsCardinalCompact.{w} κ t) ∧
      ∀ j : J _⦋0⦌,
        ∃ (F : (⟨E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨(ihom J).obj E, inferInstance⟩)
          (_ : InfinityCat.Adjunction F (ObjectProperty.homMk (SSet.evalAt E j) :
            (⟨(ihom J).obj E, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨E, inferInstance⟩)),
          ∀ s ∈ S, F.hom.app _ s ∈ T := by
  choose F hF using exists_leftAdjoint_evalAt hJ hE
  have := hJ (op ⦋0⦌)
  refine ⟨Set.range fun q : J _⦋0⦌ × S => (F q.1).hom.app _ q.2.1, small_range _, ?_,
    fun j => ⟨F j, (hF j).some, fun s hs => ⟨(j, ⟨s, hs⟩), rfl⟩⟩⟩
  rintro _ ⟨⟨j, s, hs⟩, rfl⟩
  exact (hF j).some.isCardinalCompact_app
    (fun K hK p c _ hc => preservesSmallColimits_evalAt hE j K hK p c hc) (hS s hs)

end InfinityCat
