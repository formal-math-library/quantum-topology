import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CriterionInputs
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison

/-!
# Small infinity-categories have Ind-completions

A Yoneda embedding of a small quasicategory takes values in the Ind-category, and there it is fully
faithful with compact values that generate under small filtered colimits: the Ind-category is an
Ind-completion in the sense of the predicate.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.3, 5.3.5.5 and 5.3.5.11.

## Main results

* `InfinityCat.exists_isIndCompletion_indCategory`
* `InfinityCat.exists_isIndCompletion`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits Cardinal
open SSet hiding Homotopy
open InfinityFoundations (IsYonedaEmbedding)

namespace InfinityCat

variable {C : SSet.{w + 1}} [Quasicategory C]

/-- A Yoneda embedding exhibits the Ind-category as an Ind-completion, if diagrams of spaces have
colimits along the vertices of the source. -/
theorem exists_isIndCompletion_indCategory_of_hasColimitsAlong {j : C ⟶ presheaves.{w} C}
    (hj : IsYonedaEmbedding j)
    (hcol : ∀ (x : C.op _⦋0⦌) (F : (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w}),
      KanExtensions.HasColimitsAlong (SSet.const x) F) :
    ∃ jI : C ⟶ (indCategory C ℵ₀ isRegular_aleph0 : SSet.{w + 1}),
      jI ≫ (indCategory C ℵ₀ isRegular_aleph0).ι = j ∧ IsIndCompletion.{w} jI := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have hrep : ∀ G, presheaves.IsRepresentable G →
      G ∈ (indCategory C ℵ₀ isRegular_aleph0).obj (op ⦋0⦌) := by
    intro G hG f Q hQ _
    rw [show f = 𝟙 _ from SimplexCategory.isTerminalZero.hom_ext _ _, op_id,
      Functor.map_id_apply]
    exact hQ _ hG
  obtain ⟨P, e, hP, hmin⟩ := exists_indCategory_eq_fullSubcomplex (C := C)
  rw [e] at hrep ⊢
  let jI : C ⟶ (fullSubcomplex (presheaves.{w} C) P : SSet.{w + 1}) :=
    Subcomplex.lift j (range_le_fullSubcomplex j fun c ↦ (vertex_mem_fullSubcomplex_iff _).1
      (hrep _ (InfinityFoundations.isRepresentable_app_of_isYonedaEmbedding hj c)))
  have hjI : jI ≫ (fullSubcomplex (presheaves.{w} C) P).ι = j := Subcomplex.lift_ι _ _
  have hX : HasFilteredColimits.{w} (presheaves.{w} C) :=
    fun K hKs _ p ↦ hasSmallColimits_presheaves C K hKs p
  refine ⟨jI, hjI, inferInstance, quasicategory_fullSubcomplex P,
    fun K hKs p hK ↦ hasFilteredColimits_fullSubcomplex hX hP K hKs hK p, ?_, fun c ↦ ?_, ?_⟩
  · have hff : InfinityCat.IsFullyFaithful (jI ≫ (fullSubcomplex (presheaves.{w} C) P).ι) := by
      rw [hjI]
      exact InfinityFoundations.isFullyFaithful_of_isYonedaEmbedding hj hcol
        fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ
    have : Quasicategory (fullSubcomplex (presheaves.{w} C) P : SSet.{w + 1}) :=
      quasicategory_fullSubcomplex P
    exact (isFullyFaithful_of_fullInclusion
      (D := (fullSubcomplex (presheaves.{w} C) P : SSet.{w + 1}))
      (isFullInclusion_infinityCat_fullSubcomplex P) hff).toQuasicategory
  · refine isCardinalCompact_fullSubcomplex hX hP _ ?_
    exact isCardinalCompact_app_of_hasColimitsAlong hj hcol le_rfl c
  · intro Q hQ hcl
    refine generatesUnderFilteredColimits_fullSubcomplex
      (S := Set.range fun c ↦ jI.app (op ⦋0⦌) c) (fun x hx R hR hRcl ↦ hmin x hx R
        (fun G hG ↦ ?_) hRcl) hP Q (by rintro _ ⟨c, rfl⟩; exact hQ c) hcl
    obtain ⟨c, g, hg⟩ := exists_isInvertibleEdge_of_hasColimitsAlong hj hcol hG
    obtain ⟨d, hd, rfl⟩ := exists_isColimitCocone_point hg
    have : ∀ n, Subsingleton ((Δ[0] : SSet.{w + 1}).obj n) := fun n ↦
      ⟨fun x y ↦ SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
    refine hRcl _ (fun n ↦ inferInstance) _ d (isCardinalFiltered_point _) hd fun k ↦ ?_
    rw [SSet.const_app_vertex]
    exact hR _ ⟨c, rfl⟩

/-- A Yoneda embedding exhibits the Ind-category as an Ind-completion. -/
theorem exists_isIndCompletion_indCategory [∀ n, Small.{w} (C.obj n)] {j : C ⟶ presheaves.{w} C}
    (hj : IsYonedaEmbedding j) :
    ∃ jI : C ⟶ (indCategory C ℵ₀ isRegular_aleph0 : SSet.{w + 1}),
      jI ≫ (indCategory C ℵ₀ isRegular_aleph0).ι = j ∧ IsIndCompletion.{w} jI :=
  exists_isIndCompletion_indCategory_of_hasColimitsAlong hj
    InfinityFoundations.hasColimitsAlong_vertex

/-- Every small quasicategory has an Ind-completion. -/
theorem exists_isIndCompletion (C : SSet.{w + 1}) [Quasicategory C]
    [∀ n, Small.{w} (C.obj n)] :
    ∃ (D : SSet.{w + 1}) (f : C ⟶ D), IsIndCompletion.{w} f := by
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  obtain ⟨jI, -, h⟩ := exists_isIndCompletion_indCategory hj
  exact ⟨_, jI, h⟩

end InfinityCat
