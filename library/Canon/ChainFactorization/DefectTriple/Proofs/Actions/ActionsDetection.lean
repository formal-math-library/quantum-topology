/-
Actions are detected on their algebra part and at the module colour.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.ActionValues
import Canon.ChainFactorization.DefectTriple.Proofs.SplitRealization
import Canon.InfinityCat.OperadFibration
import Canon.InfinityCat.PreservedRealization
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.FieldTheoryResults.DefectTriple.ColourPairs
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionRestrictionLifts

/-!
# Functors of two variables detected on algebra colours and at the module colour

An edge of actions is invertible when its algebra part and its part at the module colour are, and
a simplicial action whose two parts are split has a colimit, computed value by value and kept by
both restrictions.  Restriction to the algebra part is an isofibration.

See more: Lurie, *Higher algebra*, Corollary 4.2.3.3 and Proposition 3.2.3.1.

## Main results

* `FieldTheoryResults.DefectTriple.isInvertibleEdge_actions`
* `FieldTheoryResults.DefectTriple.exists_isColimitCocone_actions`
* `FieldTheoryResults.DefectTriple.isIsofibration_restrictToAlgebraFamilies`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.LocalizationExistence ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V : SSet.{u}} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

section Restrict

variable {C D : SSet.{u}} {u₀ : C ⟶ NFin.{u}} {v : D ⟶ NFin.{u}}
  {P : Set (((ihom D).obj V) _⦋0⦌)} {Q : Set (((ihom C).obj V) _⦋0⦌)} {a : C ⟶ D}
  {h : a ≫ v = u₀}
  {hPQ : ∀ s ∈ P, (sections q v).obj (op ⦋0⦌) s → ((MonoidalClosed.pre a).app V).app _ s ∈ Q}

/-- The values of restricted sections are values of the sections. -/
theorem restrict_fullSectionsValue_ι (k : C _⦋0⦌) :
    SectionKan.restrict (q := q) a h hPQ ≫ fullSectionsValue q u₀ Q k ≫ (fibre q _).ι =
      fullSectionsValue q v P (a.app _ k) ≫ (fibre q _).ι := by
  rw [fullSectionsValue_ι, fullSectionsValue_ι, ← const_comp k a, comp_lift_assoc, comp_const,
    Category.comp_id]
  have e : C ◁ SectionKan.restrict (q := q) a h hPQ ≫
      MonoidalClosed.uncurry (fullSections q u₀ Q).ι =
        a ▷ _ ≫ MonoidalClosed.uncurry (fullSections q v P).ι := by
    rw [← MonoidalClosed.uncurry_natural_left, SectionKan.restrict_ι,
      MonoidalClosed.uncurry_pre_app]
  have e' := congrArg (lift (SSet.const k) (𝟙 _) ≫ ·) e
  simp only [lift_whiskerLeft_assoc, lift_whiskerRight_assoc, Category.id_comp] at e'
  exact e'

/-- A property of maps to a fibre seen on the values of restricted sections is one of the values
of the sections. -/
theorem value_restrict_iff (motive : ∀ s : NFin.{u} _⦋0⦌,
    ((fullSections q v P : SSet.{u}) ⟶ (fibre q s : SSet.{u})) → Prop) (k : C _⦋0⦌) :
    motive _ (SectionKan.restrict (q := q) a h hPQ ≫ fullSectionsValue q u₀ Q k) ↔
      motive _ (fullSectionsValue q v P (a.app _ k)) := by
  have key : ∀ {s t : NFin.{u} _⦋0⦌} (_ : s = t)
      (A : (fullSections q v P : SSet.{u}) ⟶ (fibre q s : SSet.{u}))
      (B : (fullSections q v P : SSet.{u}) ⟶ (fibre q t : SSet.{u})),
      A ≫ (fibre q s).ι = B ≫ (fibre q t).ι → (motive s A ↔ motive t B) := by
    rintro s _ rfl A B hAB
    rw [(cancel_mono _).1 hAB]
  exact key (congrArg (fun φ : C ⟶ NFin.{u} => φ.app _ k) h).symm _ _
    ((Category.assoc _ _ _).trans (restrict_fullSectionsValue_ι k))

/-- Restriction of sections along a monomorphism is an isofibration when the condition upstairs is
invariant under natural equivalence over the base. -/
theorem isIsofibration_restrict_sections {S : SSet.{u}} [Quasicategory S] {q : V ⟶ S}
    [InnerFibration q] {u₀ : C ⟶ S} {v : D ⟶ S} {A : Set (((ihom D).obj V) _⦋0⦌)}
    {B : Set (((ihom C).obj V) _⦋0⦌)} (i : C ⟶ D) [Mono i] (h : i ≫ v = u₀)
    (hAB : ∀ s ∈ A, (sections q v).obj (op ⦋0⦌) s → ((MonoidalClosed.pre i).app V).app _ s ∈ B)
    (hA : ∀ x y : ((ihom D).obj V) _⦋0⦌, AreNaturallyEquivalentOver q
      ((homVertexEquiv D V).symm x) ((homVertexEquiv D V).symm y) → x ∈ A → y ∈ A) :
    InfinityCat.IsIsofibration (SectionKan.restrict (q := q) i h hAB) := by
  have := SectionKan.quasicategory_fullSections q u₀ B
  have := SectionKan.quasicategory_fullSections q v A
  refine ⟨inferInstance, inferInstance, innerFibration_restrict i h hAB, fun x y f ⟨I⟩ => ?_⟩
  obtain ⟨x', e, he, hef⟩ := exists_invertible_lift i h hAB hA x f
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  exact ⟨x', e, he.nonempty_invStruct, hef⟩

end Restrict

/-- Actions send pairs of coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_actions (x : (FunBitensor moduleEnvelope p q : SSet.{u}) _⦋0⦌) :
    ∀ e ∈ coCartesianEdgePairs p, IsCoCartesianEdge q
      (((homVertexEquiv (nerve ModuleFamily.{u} ⊗ E) V).symm x.1).app _ e) :=
  fun e he => (vertex_mem_fullSubcomplex_iff _).1 x.2.2 e.1 e.2 he.1 he.2

variable (p q) in
/-- The value of functors of two variables at a pair. -/
abbrev bitensorValue {C : SSet.{u}} (r : C ⟶ NFin.{u}) (k : (C ⊗ E) _⦋0⦌) :
    (FunBitensor r p q : SSet.{u}) ⟶ (fibre q ((smashProj r p).app _ k) : SSet.{u}) :=
  fullSectionsValue q (smashProj r p) {x | ∀ (e : C _⦋1⦌) (e' : E _⦋1⦌),
    IsCoCartesianEdge r e → IsCoCartesianEdge p e' →
      IsCoCartesianEdge q (((homVertexEquiv (C ⊗ E) V).symm x).app _ (e, e'))} k

/-- A property of maps to a fibre seen on the algebra part is one of the values of actions. -/
theorem value_algebraPart_iff (motive : ∀ s : NFin.{u} _⦋0⦌,
    ((FunBitensor moduleEnvelope p q : SSet.{u}) ⟶ (fibre q s : SSet.{u})) → Prop)
    (k : (nerve hasNoModulePoint.{u}.FullSubcategory ⊗ E) _⦋0⦌) :
    motive _ (restrictToAlgebraFamilies p q ≫ bitensorValue p q algebraEnvelope k) ↔
      motive _ (bitensorValue p q moduleEnvelope
        ((nerveMap algebraInclusion.{u} ▷ E).app _ k)) :=
  value_restrict_iff motive k

/-- A property of maps to a fibre seen at the module colour is one of the values of actions. -/
theorem value_moduleColour_iff (motive : ∀ s : NFin.{u} _⦋0⦌,
    ((FunBitensor moduleEnvelope p q : SSet.{u}) ⟶ (fibre q s : SSet.{u})) → Prop) (k : E _⦋0⦌) :
    motive _ (restrictToModuleColour p q ≫ valueAt p q k) ↔
      motive _ (bitensorValue p q moduleEnvelope ((moduleInclusion E).app _ k)) :=
  value_restrict_iff motive k

variable [IsSymmetricMonoidal q] [InnerFibration p]

/-- **An edge of actions with invertible algebra part and invertible part at the module colour
is invertible.** -/
theorem isInvertibleEdge_actions {x y : (FunBitensor moduleEnvelope p q : SSet.{u}) _⦋0⦌}
    (ε : Edge x y) (hA : IsInvertibleEdge (ε.map (restrictToAlgebraFamilies p q)))
    (hM : IsInvertibleEdge (ε.map (restrictToModuleColour p q))) : IsInvertibleEdge ε := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have : InnerFibration q := hq.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine isInvertibleEdge_fullSections_of_values ε (forall_modulePairs (q := q) inferInstance
    (fun X c => ?_) (fun c => ?_) (fun φ hφ =>
      isInvertibleEdge_sectionValue_target isCoCartesianEdge_actions hq ε φ hφ)
    fun φ hφ hG hP => ?_)
  · refine (value_algebraPart_iff
      (fun s A => (fibre q s : SSet.{u}).IsInvertibleEdge (A.app _ ε.edge))
      (nerveEquiv.symm X, c)).1 ?_
    have : Quasicategory (FunBitensor algebraEnvelope p q : SSet.{u}) :=
      SectionKan.quasicategory_fullSections _ _ _
    exact isInvertibleEdge_app (bitensorValue p q algebraEnvelope (nerveEquiv.symm X, c))
      ((isInvertibleEdge_iff_edge (ε.map (restrictToAlgebraFamilies p q))).1 hA)
  · refine (value_moduleColour_iff
      (fun s A => (fibre q s : SSet.{u}).IsInvertibleEdge (A.app _ ε.edge)) c).1 ?_
    exact isInvertibleEdge_app (valueAt p q c)
      ((isInvertibleEdge_iff_edge (ε.map (restrictToModuleColour p q))).1 hM)
  · choose G hG' using fun i => hq.exists_isAssociatedFunctor
      ((φ i).map (smashProj moduleEnvelope p))
    exact isInvertibleEdge_sectionValue_of_transports isCoCartesianEdge_actions hq ε φ hφ hG'
      (hG G hG') hP

/-- **Simplicial actions with split parts have colimits, which the restrictions keep.** -/
theorem exists_isColimitCocone_actions
    (U : SimplicialObjectIn (FunBitensor moduleEnvelope p q : SSet.{u}))
    (hA : IsSplitSimplicialObject (U ≫ restrictToAlgebraFamilies p q))
    (hM : IsSplitSimplicialObject (U ≫ restrictToModuleColour p q)) :
    ∃ (g : NDelta.{u} 1 ⊗ Δ[1] ⟶ (FunBitensor moduleEnvelope p q : SSet.{u}))
      (x : (FunBitensor moduleEnvelope p q : SSet.{u}) _⦋0⦌),
      ι₀ ≫ g = U ∧ IsColimitCocone g x ∧
      IsColimitCocone (g ≫ restrictToAlgebraFamilies p q)
        ((restrictToAlgebraFamilies p q).app _ x) ∧
      IsColimitCocone (g ≫ restrictToModuleColour p q)
        ((restrictToModuleColour p q).app _ x) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨WA, hWA⟩ := hA
  obtain ⟨WM, hWM⟩ := hM
  have hall := forall_modulePairs (q := q) (p := p) inferInstance
    (P := fun k => IsSplitSimplicialObject
      (U ≫ fullSectionsValue q (smashProj moduleEnvelope p) _ k))
    (fun X c => (value_algebraPart_iff
      (fun s A => IsSplitSimplicialObject (U ≫ A)) (nerveEquiv.symm X, c)).1
        ⟨WA ≫ _, (Category.assoc _ WA _).symm.trans
          ((congrArg (· ≫ _) hWA).trans (Category.assoc _ _ _))⟩)
    (fun c => (value_moduleColour_iff
      (fun s A => IsSplitSimplicialObject (U ≫ A)) c).1
        ⟨WM ≫ _, (Category.assoc _ WM _).symm.trans
          ((congrArg (· ≫ _) hWM).trans (Category.assoc _ _ _))⟩)
    (fun φ hφ => isSplit_sectionValue_target isCoCartesianEdge_actions hq φ hφ)
    (fun φ hφ hG hP => by
      choose G hG' using fun i => hq.exists_isAssociatedFunctor
        ((φ i).map (smashProj moduleEnvelope p))
      exact isSplit_sectionValue_of_transports isCoCartesianEdge_actions hq φ hφ hG'
        (hG G hG') hP)
  obtain ⟨g, x, hg₀, hg, hgv⟩ := exists_isColimitCocone_fullSections_of_split_values hq
    (p := smashProj moduleEnvelope p) (E := coCartesianEdgePairs p)
    (P := {y | ∀ (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌),
      IsCoCartesianEdge moduleEnvelope e → IsCoCartesianEdge p e' →
        IsCoCartesianEdge q (((homVertexEquiv _ V).symm y).app _ (e, e'))})
    (fun v _ => ⟨fun h e he => h e.1 e.2 he.1 he.2, fun h e e' he he' => h (e, e') ⟨he, he'⟩⟩)
    U hall
  have hs : ∀ k, IsSplitSimplicialObject
      (ι₀ ≫ g ≫ fullSectionsValue q (smashProj moduleEnvelope p) _ k) := fun k => by
    rw [← Category.assoc, hg₀]
    exact hall k
  refine ⟨g, x, hg₀, hg, ?_, ?_⟩
  · refine isColimitCocone_fullSections_of_values hq
      (ι₁_comp_comp_eq_const (restrictToAlgebraFamilies p q) hg.1) (fun k => ?_) fun k => ?_
    · exact (value_algebraPart_iff (fun s A => IsSplitSimplicialObject (ι₀ ≫ g ≫ A)) k).2 (hs _)
    · exact (value_algebraPart_iff (fun s A => IsColimitCocone (g ≫ A) (A.app _ x)) k).2 (hgv _)
  · refine isColimitCocone_fullSections_of_values hq
      (ι₁_comp_comp_eq_const (restrictToModuleColour p q) hg.1) (fun k => ?_) fun k => ?_
    · exact (value_moduleColour_iff (fun s A => IsSplitSimplicialObject (ι₀ ≫ g ≫ A)) k).2 (hs _)
    · exact (value_moduleColour_iff (fun s A => IsColimitCocone (g ≫ A) (A.app _ x)) k).2 (hgv _)

omit [InnerFibration p] in
/-- **Restriction to the algebra part is an isofibration.** -/
theorem isIsofibration_restrictToAlgebraFamilies :
    InfinityCat.IsIsofibration (restrictToAlgebraFamilies p q) := by
  have := mono_algebraFamilies (E := E)
  refine isIsofibration_restrict_sections (q := q) (nerveMap algebraInclusion.{u} ▷ E) _ _ ?_
  intro s t hst hs e e' he he'
  exact (hst.isCoCartesianEdge_app_iff (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
    (e, e')).1 (hs e e' he he')

end FieldTheoryResults.DefectTriple

end
