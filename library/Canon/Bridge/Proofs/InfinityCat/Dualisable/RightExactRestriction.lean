import Canon.Bridge.Proofs.InfinityCat.IndCompletion.ExtensionPreserves
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndObjects
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IsIndCompletion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Criterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.RightExactExtension
import Canon.Bridge.Proofs.InfinityCat.Presheaves.YonedaEvaluation
import Canon.Lemmas.InfinityCat.Proofs.IndBicocontinuous
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# Colimit-preserving functors out of an Ind-completion

Let `j : C ⟶ A` exhibit `A` as the Ind-completion of a small infinity-category.  The Ind-category
of `C` has the universal property and maps onto `A` by an equivalence, so restriction along `j` is
an equivalence from the functors preserving filtered colimits to all functors on `C`.  When `C`
has finite colimits and `j` keeps them, a functor preserving filtered colimits preserves all small
ones exactly when its restriction is right exact.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.5.1.9.

## Main results

* `InfinityCat.IsIndCompletion.isEquivalence_restriction`: the universal property.
* `InfinityCat.IsIndCompletion.exists_isEquivalence_rightExact`: the restricted equivalence.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Cardinal SSet
open InfinityFoundations (IsYonedaEmbedding)

namespace InfinityCat

variable {C A E : SSet.{w + 1}}

/-- The Ind-category of a small infinity-category is an Ind-completion with the universal
property. -/
theorem exists_isIndCompletion_restriction [Quasicategory C] [∀ n, Small.{w} (C.obj n)] :
    ∃ (I : SSet.{w + 1}) (k : C ⟶ I), IsIndCompletion.{w} k ∧
      ∀ (E : SSet.{w + 1}) (_ : E.Quasicategory), HasFilteredColimits.{w} E →
        IsEquivalence ((filteredColimitFunctors.{w} I E).ι ≫ (pre k).app E) := by
  have : SSet.Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : SSet.Quasicategory C.op := JoyalHorn.quasicategory_op
  have : SSet.Quasicategory (presheaves.{w} C) := inferInstance
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  obtain ⟨jI, hjI, hIc⟩ := exists_isIndCompletion_indCategory hj
  refine ⟨_, jI, hIc, fun E _ hE => ?_⟩
  obtain ⟨_, hIq, -, hffI, hcpt, -⟩ := hIc
  have : SSet.Quasicategory ((𝟭 SSet).obj (indCategory C ℵ₀ isRegular_aleph0 : SSet.{w + 1})) := hIq
  obtain ⟨φ, -, hφ⟩ := InfinityFoundations.exists_isYonedaEvaluation hj hj.2.choose_spec
  have hi : SSet.IsFullInclusion (indCategory C ℵ₀ isRegular_aleph0).ι := by
    obtain ⟨P, e, -, -⟩ := exists_indCategory_eq_fullSubcomplex (C := C)
    rw [e]
    exact isFullInclusion_infinityCat_fullSubcomplex _
  refine isEquivalence_restriction_preservesFilteredColimits _
    ((hasSmallSimplices_presheaves C).of_fullInclusion hi) (isFullyFaithful_iff.2 hffI)
    (fun x => ?_) (fun x => ?_) hE
    fun K hK => preservesFilteredColimits_inclBase_comp (isFullyFaithful_iff.2 hffI) hcpt K hK
  · subst hjI
    exact (isCardinalFiltered_comma_of_isEquivalenceOver _ hφ
      (presheaves.isCardinalFiltered_elements_op_of_mem x.2)).of_iso
        (@asIso _ _ _ _ _ (isIso_commaMapTarget jI hi x)).symm
  · subst hjI
    exact isExtendedAt_proj_of_fullInclusion jI hi
      (InfinityFoundations.isExtendedAt_proj_of_isYonedaEmbedding hj _)

variable [Quasicategory C] [Quasicategory A] [Quasicategory E] [∀ n, Small.{w} (C.obj n)]
  {j : C ⟶ A}

omit [Quasicategory C] [Quasicategory A] [Quasicategory E] [∀ n, Small.{w} (C.obj n)] in
/-- Composites of functors preserving filtered colimits preserve them. -/
theorem PreservesFilteredColimits.comp {D : SSet.{w + 1}} {F : A ⟶ D} {G : D ⟶ E}
    (hF : PreservesFilteredColimits.{w} F) (hG : PreservesFilteredColimits.{w} G) :
    PreservesFilteredColimits.{w} (F ≫ G) := fun K hK _ c hfil hc =>
  (hF K hK _ c hfil hc).comp fun c₁ hc₁ => hG K hK _ c₁ hfil hc₁

omit [Quasicategory C] [Quasicategory A] [Quasicategory E] [∀ n, Small.{w} (C.obj n)] in
/-- A full part that lies in a larger one is a full part of that. -/
theorem exists_iso_fullSubcomplex_subtype {X : SSet.{w + 1}} {P Q : Set (X _⦋0⦌)}
    (h : ∀ x ∈ P, x ∈ Q) :
    ∃ e : (fullSubcomplex X P : SSet.{w + 1}) ≅
        (fullSubcomplex (fullSubcomplex X Q : SSet.{w + 1}) {x | x.1 ∈ P} : SSet.{w + 1}),
      e.hom ≫ (fullSubcomplex _ _).ι ≫ (fullSubcomplex X Q).ι = (fullSubcomplex X P).ι := by
  let P' : Set ((fullSubcomplex X Q : SSet.{w + 1}) _⦋0⦌) := {x | x.1 ∈ P}
  let f : (fullSubcomplex X P : SSet.{w + 1}) ⟶ (fullSubcomplex X Q : SSet.{w + 1}) :=
    Subcomplex.lift (fullSubcomplex X P).ι (range_le_fullSubcomplex (P := Q) _ fun x =>
      h _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  let φ : (fullSubcomplex X P : SSet.{w + 1}) ⟶ (fullSubcomplex _ P' : SSet.{w + 1}) :=
    Subcomplex.lift f (range_le_fullSubcomplex (P := P') _ fun x =>
      (vertex_mem_fullSubcomplex_iff _).1 x.2)
  let ψ : (fullSubcomplex _ P' : SSet.{w + 1}) ⟶ (fullSubcomplex X P : SSet.{w + 1}) :=
    Subcomplex.lift ((fullSubcomplex _ P').ι ≫ (fullSubcomplex X Q).ι)
      (range_le_fullSubcomplex (P := P) _ fun x => by
        exact (vertex_mem_fullSubcomplex_iff (X := (fullSubcomplex X Q : SSet.{w + 1})) _).1 x.2)
  have hφ : φ ≫ (fullSubcomplex _ P').ι ≫ (fullSubcomplex X Q).ι = (fullSubcomplex X P).ι := by
    rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
  refine ⟨⟨φ, ψ, (cancel_mono (fullSubcomplex X P).ι).1 ?_,
    (cancel_mono ((fullSubcomplex _ P').ι ≫ (fullSubcomplex X Q).ι)).1 ?_⟩, hφ⟩
  · rw [Category.assoc, Subcomplex.lift_ι, hφ, Category.id_comp]
  · rw [Category.assoc, hφ, Subcomplex.lift_ι, Category.id_comp]

omit [Quasicategory A] in
/-- **The universal property of an Ind-completion.**  Restriction is an equivalence from the
functors that preserve filtered colimits to all functors on the small category. -/
theorem IsIndCompletion.isEquivalence_restriction (hj : IsIndCompletion.{w} j)
    (hE : HasFilteredColimits.{w} E) :
    IsEquivalence ((filteredColimitFunctors.{w} A E).ι ≫ (pre j).app E) := by
  obtain ⟨I, k, hk, hkR⟩ := exists_isIndCompletion_restriction (C := C)
  obtain ⟨_, _, hIcol, hkff, hkc, hkg⟩ := hk
  obtain ⟨_, _, hAcol, hjff, hjc, hjg⟩ := hj
  -- the equivalence from the Ind-category
  obtain ⟨-, -, T, -, hT⟩ := hkR A inferInstance fun K hK hfil p => hAcol K hK p hfil
  let F : I ⟶ A := homOfVertex (T.app _ (SSet.diagramVertex j)).1
  have hFf : PreservesFilteredColimits.{w} F :=
    (vertex_mem_fullSubcomplex_iff _).1 (T.app _ (SSet.diagramVertex j)).2
  have hkF : AreNaturallyEquivalent (k ≫ F) j := by
    rw [areNaturallyEquivalent_iff_vertexIso]
    have hv := vertexIso_app_of_areNaturallyEquivalent hT (SSet.diagramVertex j)
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at hv
    have e : ((pre k).app A).app _ ((filteredColimitFunctors.{w} I A).ι.app _
        (T.app _ (SSet.diagramVertex j))) = homVertexEquiv C A (k ≫ F) := by
      rw [← SSet.homOfVertex_pre_app_vertex]
      exact (SSet.diagramVertex_homOfVertex_eq _).symm
    exact e ▸ hv
  have hFe : IsEquivalence F := (isEquivalence_iff_of_isFilteredExtension
    (fun K hK hfil p => hIcol K hK p hfil) (isFullyFaithful_iff.2 hkff) hkc
    (fun P hP hc x => hkg P (fun a => hP _ ⟨a, rfl⟩) hc x) ⟨hFf, hkF⟩).2
      ⟨(isFullyFaithful_iff.2 hjff), hjc, fun P hP hc x => hjg P (fun a => hP _ ⟨a, rfl⟩) hc x⟩
  obtain ⟨-, -, G, h₁, h₂⟩ := id hFe
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, F, h₂.symm, h₁.symm⟩
  have hGf : PreservesFilteredColimits.{w} G :=
    fun K hK p c _ hc => IsEquivalence.preservesSmallColimits hG K hK p c hc
  let VA : SSet.{w + 1} := (filteredColimitFunctors.{w} A E : SSet.{w + 1})
  let VI : SSet.{w + 1} := (filteredColimitFunctors.{w} I E : SSet.{w + 1})
  have : Quasicategory VA := inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{w + 1}))
  have : Quasicategory VI := inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{w + 1}))
  obtain ⟨φ, hφ⟩ : ∃ φ : VA ⟶ VI, φ ≫ (filteredColimitFunctors.{w} I E).ι =
      (filteredColimitFunctors.{w} A E).ι ≫ (pre F).app E :=
    exists_lift_fullSubcomplex _ fun x hx => by
      change PreservesFilteredColimits.{w} _
      rw [SSet.homOfVertex_pre_app_vertex]
      exact hFf.comp hx
  obtain ⟨ψ, hψ⟩ : ∃ ψ : VI ⟶ VA, ψ ≫ (filteredColimitFunctors.{w} A E).ι =
      (filteredColimitFunctors.{w} I E).ι ≫ (pre G).app E :=
    exists_lift_fullSubcomplex _ fun x hx => by
      change PreservesFilteredColimits.{w} _
      rw [SSet.homOfVertex_pre_app_vertex]
      exact hGf.comp hx
  have hφe : IsEquivalence φ := by
    refine ⟨inferInstance, inferInstance, ψ, areNaturallyEquivalent_of_comp_ι ?_,
      areNaturallyEquivalent_of_comp_ι ?_⟩
    · change AreNaturallyEquivalent (𝟙 VA ≫ (filteredColimitFunctors.{w} A E).ι)
        ((φ ≫ ψ) ≫ (filteredColimitFunctors.{w} A E).ι)
      rw [Category.id_comp, Category.assoc, hψ, reassoc_of% hφ,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      have e := (h₂.pre (E := E)).symm.comp_left (filteredColimitFunctors.{w} A E).ι
      rwa [MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id] at e
    · change AreNaturallyEquivalent ((ψ ≫ φ) ≫ (filteredColimitFunctors.{w} I E).ι)
        (𝟙 VI ≫ (filteredColimitFunctors.{w} I E).ι)
      rw [Category.id_comp, Category.assoc, hφ, reassoc_of% hψ,
        ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      have e := (h₁.pre (E := E)).symm.comp_left (filteredColimitFunctors.{w} I E).ι
      rwa [MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id] at e
  refine (hφe.comp (hkR E inferInstance hE)).of_areNaturallyEquivalent ?_
  rw [reassoc_of% hφ, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  exact hkF.pre.comp_left _

/-- **Colimit-preserving functors out of an Ind-completion are the right exact functors on the
small category.** -/
theorem IsIndCompletion.exists_isEquivalence_rightExact (hj : IsIndCompletion.{w} j)
    (hC : SSet.HasFiniteColimits C) (hjr : SSet.IsRightExact j) (hA : HasSmallFillers.{w} A)
    (hE : IsPresentable.{w} E) :
    ∃ R : (fullSubcomplex _ (cocontinuousMaps.{w} A E) : SSet.{w + 1}) ⟶ rightExactFunctors C E,
      R ≫ (rightExactFunctors C E).ι = (fullSubcomplex _ _).ι ≫ (pre j).app E ∧
        IsEquivalence R := by
  have hEf := hasFiniteColimits_of_isCocomplete hE.1
  have hΦ := hj.isEquivalence_restriction (E := E) fun K hK _ p => hE.1 K hK p
  let P : Set ((filteredColimitFunctors.{w} A E : SSet.{w + 1}) _⦋0⦌) :=
    {x | x.1 ∈ cocontinuousMaps.{w} A E}
  have : Quasicategory (filteredColimitFunctors.{w} A E : SSet.{w + 1}) :=
    inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{w + 1}))
  obtain ⟨R₀, hR₀, hR₀e⟩ := exists_isEquivalence_restrict_of_iff hΦ (P := P)
    (Q := {G | SSet.IsRightExact (homOfVertex G)})
    (fun x => by
      change SSet.PreservesSmallColimits.{w} (homOfVertex x.1) ↔ SSet.IsRightExact (homOfVertex _)
      rw [NatTrans.comp_app_apply, SSet.homOfVertex_pre_app_vertex]
      refine ⟨fun h => isRightExact_comp hjr ?_, fun h => ?_⟩
      · exact fun K _ p c hc => h K (fun _ => inferInstance) p c hc
      · exact hj.preservesSmallColimits_of_isRightExact hC hjr hA
          (hasSmallFillers_of_locallySmall hE.2.1) ((vertex_mem_fullSubcomplex_iff _).1 x.2) h)
    (fun a b hab ha => isRightExact_of_areNaturallyEquivalent hEf ha
      (areNaturallyEquivalent_iff_vertexIso.2 (by
        change ((ihom C).obj E).VertexIso (SSet.diagramVertex (homOfVertex a))
          (SSet.diagramVertex (homOfVertex b))
        rwa [SSet.diagramVertex_homOfVertex_eq, SSet.diagramVertex_homOfVertex_eq])))
  obtain ⟨e, he⟩ : ∃ e : (fullSubcomplex _ (cocontinuousMaps.{w} A E) : SSet.{w + 1}) ≅
      (fullSubcomplex _ P : SSet.{w + 1}),
      e.hom ≫ (fullSubcomplex _ P).ι ≫ (filteredColimitFunctors.{w} A E).ι =
        (fullSubcomplex _ (cocontinuousMaps.{w} A E)).ι :=
    exists_iso_fullSubcomplex_subtype fun x (hx : x ∈ cocontinuousMaps.{w} A E) => fun K hK p c _ hc => hx K hK p c hc
  refine ⟨e.hom ≫ R₀, ?_, (isEquivalence_of_isIso_map e.hom).comp hR₀e⟩
  rw [Category.assoc, hR₀, reassoc_of% he]

end InfinityCat
