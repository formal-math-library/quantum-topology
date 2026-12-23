import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableCompact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableIso
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Limits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaExistence
import Canon.InfinityFoundations.AccessibleCategory
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.PresentableTensor.FunctorLocallySmall
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Cocomplete accessible infinity-categories are presentable

In `Ind_κ(D)`, for a small quasicategory `D`, the values of a Yoneda embedding are `κ`-compact,
and they detect invertible edges because they generate it under colimits.  So when `Ind_κ(D)` is
cocomplete it is presentable, and presentability passes along equivalences.

See more: Lurie, *Higher topos theory*, Theorem 5.5.1.1.

## Main results

* `InfinityCat.isPresentable_indCategory`: a cocomplete `Ind_κ(D)` is presentable.
* `InfinityCat.isPresentable_of_isAccessible`: a cocomplete accessible category is presentable.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations (IsYonedaEmbedding isRepresentable_app_of_isYonedaEmbedding)

namespace InfinityCat

section IndCategory

variable (D : SSet.{w + 1}) [Quasicategory D] [∀ n, Small.{w} (D.obj n)] (κ : Cardinal.{w})
  (hκ : κ.IsRegular)

/-- A cocomplete `Ind_κ(D)` of a small quasicategory `D` is presentable. -/
theorem isPresentable_indCategory [Quasicategory (SSet.indCategory D κ hκ : SSet.{w + 1})]
    (hC : HasSmallColimits.{w} (SSet.indCategory D κ hκ : SSet.{w + 1})) :
    IsPresentable.{w} (SSet.indCategory D κ hκ : SSet.{w + 1}) := by
  have : kanComplexNerve.{w}.Quasicategory := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory (SSet.presheaves.{w} D) :=
    inferInstanceAs (Quasicategory ((ihom D.op).obj kanComplexNerve.{w}))
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding D
  let F : Set ((SSet.presheaves.{w} D) _⦋0⦌) := fun X =>
    ∀ P : (SSet.presheaves.{w} D) _⦋0⦌ → Prop, (∀ G, SSet.presheaves.IsRepresentable G → P G) →
      (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ SSet.presheaves.{w} D)
        (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
          (∀ k : K _⦋0⦌, P (p.app _ k)) → P (coconeApex c)) → P X
  change IsPresentable.{w} (fullSubcomplex (SSet.presheaves.{w} D) F : SSet.{w + 1})
  have hfull := isFullInclusion_infinityCat_fullSubcomplex (X := SSet.presheaves.{w} D) F
  have hfill : HasSmallFillers.{w} kanComplexNerve.{w} :=
    hasSmallFillers_of_hasSmallSimplices (hasSmallSimplices_simplicialNerve _)
  have hop : ∀ n, Small.{w} (D.op.obj n) := fun n => inferInstanceAs (Small.{w} (D.obj _))
  have hloc := exists_small_homSpace_fullSubcomplex (P := F)
    (exists_small_homSpace_functors_of_hasSmallFillers hop hfill)
  have hjF : ∀ c, j.app _ c ∈ F := fun c P hP _ =>
    hP _ (isRepresentable_app_of_isYonedaEmbedding hj c)
  have hapex : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n))
      (p : K ⟶ SSet.presheaves.{w} D) (d : (coconeSpace p) _⦋0⦌),
      SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone d → (∀ k, p.app _ k ∈ F) →
        coconeApex d ∈ F :=
    fun K hK p d hKf hd hp P hP hcl => hcl K hK p d hKf hd fun k => hp k P hP hcl
  let J : D _⦋0⦌ → (fullSubcomplex (SSet.presheaves.{w} D) F : SSet.{w + 1}) _⦋0⦌ := fun c =>
    ⟨j.app _ c, (vertex_mem_fullSubcomplex_iff _).2 (hjF c)⟩
  refine isPresentableCategory_of_detecting (κ := κ) hC hloc hκ (Set.range J) ?_ ?_
  · rintro _ ⟨c, rfl⟩ K hK p a hKf ha
    obtain ⟨d, hd⟩ := hasSmallColimits_presheaves D K hK
      (p ≫ (fullSubcomplex (SSet.presheaves.{w} D) F).ι)
    exact hfull.isWeakEquivalence_fst_comma (const_comp _ _)
      (coconeHomotopy_coconeSpaceMap _ a).symm _
      (isCardinalCompact_app_of_isYonedaEmbedding hj hκ.aleph0_le c K hK (p ≫ _)
        ((coconeSpaceMap _ p).app _ a) hKf ((mapsToColimit_iff _ a).1
          (mapsToColimit_fullSubcomplex_ι hd (hapex K hK _ d hKf hd fun k =>
            (vertex_mem_fullSubcomplex_iff _).1 (p.app _ k).2) ha)))
  · refine DetectsInvertible.of_closure (fun _ => True) fun Q hQ hcl => ?_
    suffices h : ∀ z ∈ F, z ∈ F ∧ ∀ hz, (⟨z, hz⟩ :
        (fullSubcomplex (SSet.presheaves.{w} D) F : SSet.{w + 1}) _⦋0⦌) ∈ Q from
      fun x => (h x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)).2 x.2
    intro z hz
    refine hz (fun z => z ∈ F ∧ ∀ hz, (⟨z, hz⟩ :
      (fullSubcomplex (SSet.presheaves.{w} D) F : SSet.{w + 1}) _⦋0⦌) ∈ Q) ?_ ?_
    · intro G hG
      refine ⟨fun P hP _ => hP G hG, fun hG' => ?_⟩
      obtain ⟨c, g, hg⟩ := exists_isInvertibleEdge_of_isRepresentable hj hG
      let e : Edge (J c) ⟨G, hG'⟩ := Edge.mk
        ⟨g.edge, mem_fullSubcomplex_of_edge g (hjF c) ((vertex_mem_fullSubcomplex_iff _).1 hG')⟩
        (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)
      have he : IsInvertibleEdge e := (isInvertibleEdge_iff_edge e).2
        ((isInvertibleEdge_iff_edge (Edge.mk' e.edge)).1
          (isInvertibleEdge_fullSubcomplex e.edge ((isInvertibleEdge_iff_edge (Edge.mk' e.edge.1)).2
            ((isInvertibleEdge_iff_edge g).1 hg))))
      refine hcl _ trivial _ _ (isColimitCocone_constEdge_point he) fun k => ?_
      erw [ι₀_constEdge, const_app_zero]
      exact hQ ⟨c, rfl⟩
    · intro K hK p c hKf hc hp
      refine ⟨hapex K hK p c hKf hc fun k => (hp k).1, fun hm => ?_⟩
      obtain ⟨q, rfl⟩ : ∃ q : K ⟶ (fullSubcomplex (SSet.presheaves.{w} D) F : SSet.{w + 1}),
          q ≫ (fullSubcomplex (SSet.presheaves.{w} D) F).ι = p :=
        ⟨Subcomplex.lift p (range_le_fullSubcomplex p fun k => (hp k).1), Subcomplex.lift_ι _ _⟩
      obtain ⟨c', -, hx, hc'⟩ := hfull.exists_isColimitCocone q hc (x := ⟨coconeApex c, hm⟩) rfl
      refine hx ▸ hcl K trivial _ _ (isColimitCocone_of_sset hc') fun k => ?_
      rw [ι₀_coconeCylinder]
      exact (hp k).2 _

end IndCategory

/-- **Cocomplete accessible infinity-categories are presentable.** -/
theorem isPresentable_of_isAccessible {C : SSet.{max u (w + 1)}} [Quasicategory C]
    (hA : IsAccessible.{w} C) (hC : HasSmallColimits.{w} C) : IsPresentable.{w} C := by
  obtain ⟨κ, hκ, D, hD, hsmall, he⟩ := hA
  have : kanComplexNerve.{w}.Quasicategory := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory (SSet.presheaves.{w} D) :=
    inferInstanceAs (Quasicategory ((ihom D.op).obj kanComplexNerve.{w}))
  have : Quasicategory (SSet.indCategory D κ hκ : SSet.{w + 1}) :=
    quasicategory_fullSubcomplex (X := SSet.presheaves.{w} D) fun F =>
      ∀ P : (SSet.presheaves.{w} D) _⦋0⦌ → Prop, (∀ G, SSet.presheaves.IsRepresentable G → P G) →
      (∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ SSet.presheaves.{w} D)
        (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered κ K → SSet.IsColimitCocone c →
          (∀ k : K _⦋0⦌, P (p.app _ k)) → P (coconeApex c)) → P F
  exact (IsEquivalentTo.isPresentable_iff.{w, w + 1, max u (w + 1)} he).2
    (isPresentable_indCategory D κ hκ
      ((IsEquivalentTo.hasSmallColimits_iff.{w, w + 1, max u (w + 1)} he).1 hC))

end InfinityCat
