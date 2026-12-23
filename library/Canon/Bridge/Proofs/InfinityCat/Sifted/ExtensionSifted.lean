import Canon.Bridge.Proofs.InfinityCat.PointwiseColimit.FullPart
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ExtensionCocontinuous
import Canon.Bridge.Proofs.InfinityCat.Sifted.FullPartColimits
import Canon.Bridge.Proofs.InfinityCat.Sifted.RepresentableSlices
import Canon.Bridge.Proofs.InfinityCat.Sifted.Restriction
import Canon.Bridge.Proofs.InfinityCat.Sifted.SpacesCocomplete

/-!
# Extensions from the representables preserve sifted colimits

Let `j' : C ⟶ P_Σ(C)` be a Yoneda embedding with its target restricted.  A map out of the collage
of its lift that is given by colimit cocones at every vertex is a pointwise left extension on
`P_Σ(C)`.  Sifted colimits there are those of presheaves, and the arrows from the representables
into them are those of the whole, so the extension preserves small sifted colimits.  Hence, if
`j'` preserves finite coproducts, restriction along it from the maps preserving small sifted
colimits is an equivalence.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.14 and Proposition 5.5.8.15.

## Main results

* `InfinityCat.preservesSiftedColimits_inclBase_comp`
* `InfinityCat.isEquivalence_restriction_siftedCocompletion`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite MonoidalClosed
open CartesianMonoidalCategory (fst snd lift)
open SSet (mapCollage)
open SSet.mapCollage (IsSource inclBase proj)
open InfinityFoundations (IsYonedaEmbedding)
open InfinityCat.KanExtensions (IsExtendedAt)

universe v w

noncomputable section

namespace InfinityCat

/-- The lifted inclusion of a full part is a full inclusion. -/
theorem isFullInclusion_ulift_fullSubcomplex_ι {X : SSet.{w}} (P : Set (X _⦋0⦌)) :
    SSet.IsFullInclusion (SSet.uliftFunctor.{v, w}.map (fullSubcomplex X P).ι) := by
  refine ⟨inferInstance, fun {T} f hf ↦ ?_⟩
  let S : (SSet.uliftFunctor.{v, w}.obj X).Subcomplex :=
    SSet.Subcomplex.range (SSet.uliftFunctor.{v, w}.map (fullSubcomplex X P).ι)
  have hS : ∀ (n) (σ : (SSet.uliftFunctor.{v, w}.obj X).obj n),
      (∀ e : ⦋0⦌ ⟶ n.unop, (SSet.uliftFunctor.{v, w}.obj X).map e.op σ ∈ S.obj (op ⦋0⦌)) →
        σ ∈ S.obj n := fun n σ h ↦
    ⟨⟨⟨σ.down, fun e ↦ by
      obtain ⟨⟨⟨z, hz⟩⟩, hze⟩ := h e
      have hz' : z = X.map e.op σ.down := congrArg ULift.down hze
      exact hz' ▸ (vertex_mem_fullSubcomplex_iff _).1 hz⟩⟩, rfl⟩
  obtain ⟨g, hg⟩ := (SSet.IsFullInclusion.of_subcomplex S hS).exists_lift f fun t ↦
    let ⟨s, hs⟩ := hf t
    ⟨⟨_, s, rfl⟩, hs⟩
  exact ⟨g ≫ inv (Subfunctor.toRange (SSet.uliftFunctor.{v, w}.map (fullSubcomplex X P).ι)), by
    rw [Category.assoc, ← hg]
    congr 1
    rw [IsIso.inv_comp_eq]
    exact (Subfunctor.toRange_ι _).symm⟩

variable {C : SSet.{w + 1}} [SSet.Quasicategory C] [∀ n, Small.{w} (C.obj n)]
  {j : C ⟶ SSet.presheaves.{w} C} {j' : C ⟶ (siftedCocompletion C : SSet.{w + 1})}
variable [SSet.Quasicategory (SSet.presheaves.{w} C)]
  [SSet.Quasicategory (siftedCocompletion C : SSet.{w + 1})]
  [SSet.Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj C)]
  [SSet.Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C))]
  [SSet.Quasicategory (SSet.uliftFunctor.{v, w + 1}.obj (siftedCocompletion C : SSet.{w + 1}))]
  {D : SSet.{max (w + 1) v}} [SSet.Quasicategory D]

/-- The restriction to the lifted sifted cocompletion of a map out of the collage of the lifted
generators given by colimit cocones at every vertex preserves small sifted colimits. -/
theorem preservesSiftedColimits_inclBase_comp (hj : IsYonedaEmbedding j)
    (h : j' ≫ (siftedCocompletion C).ι = j)
    (K : mapCollage (SSet.uliftFunctor.{v, w + 1}.map j') ⟶ D)
    (hK : ∀ d, IsExtendedAt (IsSource (SSet.uliftFunctor.{v, w + 1}.map j')) K
      ((inclBase (SSet.uliftFunctor.{v, w + 1}.map j')).app _ d)) :
    PreservesSiftedColimits.{w} (inclBase (SSet.uliftFunctor.{v, w + 1}.map j') ≫ K) := by
  refine preservesSiftedColimits_of_isColimitCocone_comp fun A hA hs k x hk ↦ ?_
  have hi : SSet.IsFullInclusion (SSet.uliftFunctor.{v, w + 1}.map (siftedCocompletion C).ι) :=
    isFullInclusion_ulift_fullSubcomplex_ι _
  have hkP := (preservesSiftedColimits_ulift_siftedCocompletion_ι.{w, v}
    isCocomplete_kanComplexNerve).isColimitCocone_comp hA hs hk
  have hf : IsFullyFaithful (SSet.uliftFunctor.{v, w + 1}.map j') :=
    isFullyFaithful_ulift (isFullyFaithful_of_fullInclusion
      (SSet.isFullInclusion_infinityCat_fullSubcomplex _)
      (h.symm ▸ InfinityFoundations.isFullyFaithful_of_isYonedaEmbedding_small hj))
  refine isColimitCocone_iff_isColimitCylinder.2 (SSet.isColimitCylinder_comp_of_pointwise _ _
    hk.choose (KanExtensions.isColimitCylinder_cyl_comp_inclBase hf K hK x)
    (fun z ↦ KanExtensions.isColimitCylinder_cyl_comp_inclBase hf K hK _) fun s ↦ ?_)
  refine SSet.arrowsInto.isWeakEquivalence_vertexFibreMap_of_fullInclusion _ hi _ s ?_
  have hw := InfinityFoundations.isWeakEquivalence_vertexFibreMap_of_isYonedaEmbedding hj hA hkP s
  rw [SSet.cone.desc_comp _ _ hkP.choose]
  subst h
  exact hw

/-- **Restriction to the representables.**  Restriction along the lift of a factorisation of a
Yoneda embedding through `P_Σ(C)` which preserves finite coproducts, from the maps preserving
small sifted colimits to all maps, is an equivalence. -/
theorem isEquivalence_restriction_siftedCocompletion (hC : HasFiniteCoproducts C)
    (hj : IsYonedaEmbedding j) (h : j' ≫ (siftedCocompletion C).ι = j)
    (hj' : PreservesFiniteCoproducts j') (hD : HasSiftedColimits.{w} D) :
    IsEquivalence ((siftedColimitFunctors.{w}
        (SSet.uliftFunctor.{v, w + 1}.obj (siftedCocompletion C : SSet.{w + 1})) D).ι ≫
      (pre (SSet.uliftFunctor.{v, w + 1}.map j')).app D) := by
  refine isEquivalence_restriction_sifted_lifted.{w, v, w + 1}
    (hasSmallSimplices_presheaves C) j'
    (SSet.isFullInclusion_infinityCat_fullSubcomplex _)
    (h.symm ▸ InfinityFoundations.isFullyFaithful_of_isYonedaEmbedding_small hj)
    (fun x ↦ h.symm ▸ InfinityFoundations.isExtendedAt_proj_of_isYonedaEmbedding hj _)
    (fun x ↦ isSifted_comma j' hC hj' x) hD
    fun K hK ↦ preservesSiftedColimits_inclBase_comp hj h K hK

end InfinityCat
