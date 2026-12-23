/-
Detection of invertible edges and splittings of sections by values.
-/
import Canon.Bridge.Proofs.InfinityCat.CatTransfer.KanLocalization
import Canon.ChainFactorization.DefectTriple.Proofs.SplitValues
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# Sections sending given edges to coCartesian edges, detected on values

An edge of sections is invertible when all its values are.  Along a given edge the value at the
target follows the value at the source, and along given edges whose transports are jointly an
equivalence the value at the source follows those at the targets, both for invertibility and for
splittings of simplicial objects.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19.

## Main results

* `FieldTheoryResults.DefectTriple.isInvertibleEdge_fullSections_of_values`
* `FieldTheoryResults.DefectTriple.isInvertibleEdge_sectionValue_target`
* `FieldTheoryResults.DefectTriple.isInvertibleEdge_sectionValue_of_transports`,
  `FieldTheoryResults.DefectTriple.isSplit_sectionValue_of_transports`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.LocalizationExistence

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C V : SSet.{u}} {p : C ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}
  {P : Set (((ihom C).obj V) _⦋0⦌)}

/-- **An edge of sections is invertible when all its values are.** -/
theorem isInvertibleEdge_fullSections_of_values [InnerFibration q] [Quasicategory V]
    {x y : (fullSections q p P : SSet.{u}) _⦋0⦌} (ε : Edge x y)
    (h : ∀ c : C _⦋0⦌, (fibre q (p.app _ c) : SSet.{u}).IsInvertibleEdge
      ((fullSectionsValue q p P c).app _ ε.edge)) :
    IsInvertibleEdge ε := by
  have hs : ((ihom C).map q).app _ ε.edge.1 =
      ((ihom C).obj NFin.{u}).σ 0 (homVertexEquiv C NFin.{u} p) := by
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 ε.edge.2.1
    rw [← hf]
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => ((ihom C).obj NFin.{u}).map r.op _)
      (Subsingleton.elim _ _)
  refine isInvertibleEdge_subcomplex ((ihom C).map q) (fullSections q p P) ε hs (fun a ha hv =>
    ⟨(Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, ha.symm⟩, fun v => ?_⟩) ?_
  · rcases hv v with e | e
    · exact Eq.mpr (congrArg (· ∈ _) e) ((vertex_mem_fullSubcomplex_iff _).1 x.2.2)
    · exact Eq.mpr (congrArg (· ∈ _) e) ((vertex_mem_fullSubcomplex_iff _).1 y.2.2)
  · refine (isInvertibleEdge_iff_edge _).2
      (isInvertibleEdge_of_components (ε.map (fullSections q p P).ι) fun c => ?_)
    refine cast (congrArg V.IsInvertibleEdge ?_)
      (isInvertibleEdge_app (fibre q (p.app _ c)).ι (h c))
    refine (congrArg (fun φ : (fullSections q p P : SSet.{u}) ⟶ V => φ.app _ ε.edge)
      (fullSectionsValue_ι c)).trans ?_
    rw [MonoidalClosed.uncurry_eq]
    rfl

variable {E : Set (C _⦋1⦌)}
  (hval : ∀ (x : (fullSections q p P : SSet.{u}) _⦋0⦌), ∀ e ∈ E,
    IsCoCartesianEdge q (((homVertexEquiv C V).symm x.1).app _ e))

include hval

/-- **An edge of sections invertible at the source of a given edge is so at its target.** -/
theorem isInvertibleEdge_sectionValue_target [InnerFibration q] (hq : IsCoCartesianFibration q)
    {x y : (fullSections q p P : SSet.{u}) _⦋0⦌} (ε : Edge x y) {c c' : C _⦋0⦌}
    (φ : Edge c c') (hφ : φ.edge ∈ E)
    (h : (fibre q (p.app _ c) : SSet.{u}).IsInvertibleEdge
      ((fullSectionsValue q p P c).app _ ε.edge)) :
    (fibre q (p.app _ c') : SSet.{u}).IsInvertibleEdge
      ((fullSectionsValue q p P c').app _ ε.edge) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := SectionKan.quasicategory_fullSections q p P
  have := quasicategory_fibre q (p.app _ c')
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (φ.map p)
  exact isInvertibleEdge_map_of_areNaturallyEquivalent
    (areNaturallyEquivalent_sectionValue hval hq φ hφ hF) ε (isInvertibleEdge_app F h)

/-- The values along given edges with jointly invertible transports are, after these transports,
the values at the targets. -/
theorem areNaturallyEquivalent_sectionValue_pi (hq : IsCoCartesianFibration q) {K : Type u}
    {c : C _⦋0⦌} {a : K → C _⦋0⦌} (φ : ∀ i, Edge c (a i)) (hφ : ∀ i, (φ i).edge ∈ E)
    {G : ∀ i, (fibre q (p.app _ c) : SSet.{u}) ⟶ fibre q (p.app _ (a i))}
    (hG : ∀ i, IsAssociatedFunctor q ((φ i).map p) (G i)) :
    AreNaturallyEquivalent (fullSectionsValue q p P c ≫ Pi.lift G)
      (Pi.lift fun i => fullSectionsValue q p P (a i)) := by
  rw [show fullSectionsValue q p P c ≫ Pi.lift G =
    Pi.lift fun i => fullSectionsValue q p P c ≫ G i from Pi.hom_ext _ _ fun i => by simp]
  exact AreNaturallyEquivalent.pi_lift fun i =>
    areNaturallyEquivalent_sectionValue hval hq (φ i) (hφ i) (hG i)

/-- **An edge of sections is invertible at a vertex when it is so along jointly invertible
transports.** -/
theorem isInvertibleEdge_sectionValue_of_transports [InnerFibration q]
    (hq : IsCoCartesianFibration q) {K : Type u}
    {x y : (fullSections q p P : SSet.{u}) _⦋0⦌} (ε : Edge x y)
    {c : C _⦋0⦌} {a : K → C _⦋0⦌} (φ : ∀ i, Edge c (a i)) (hφ : ∀ i, (φ i).edge ∈ E)
    {G : ∀ i, (fibre q (p.app _ c) : SSet.{u}) ⟶ fibre q (p.app _ (a i))}
    (hG : ∀ i, IsAssociatedFunctor q ((φ i).map p) (G i)) (hE : IsEquivalence (Pi.lift G))
    (h : ∀ i, (fibre q (p.app _ (a i)) : SSet.{u}).IsInvertibleEdge
      ((fullSectionsValue q p P (a i)).app _ ε.edge)) :
    (fibre q (p.app _ c) : SSet.{u}).IsInvertibleEdge
      ((fullSectionsValue q p P c).app _ ε.edge) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := SectionKan.quasicategory_fullSections q p P
  have := hE.1
  have := hE.2.1
  refine (isInvertibleEdge_iff_edge (ε.map (fullSectionsValue q p P c))).1
    (hE.isInvertibleEdge_of_map (ε.map (fullSectionsValue q p P c)) ?_)
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' ((fullSectionsValue q p P c ≫ Pi.lift G).app _
    ε.edge)) rfl ((isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_map_of_areNaturallyEquivalent
      (areNaturallyEquivalent_sectionValue_pi hval hq φ hφ hG).symm ε ?_))
  refine (isInvertibleEdge_iff_edge (ε.map (Pi.lift fun i => fullSectionsValue q p P (a i)))).1
    (isInvertibleEdge_pi _ fun i => ?_)
  refine isInvertibleEdge_of_edge_eq (f := ε.map (fullSectionsValue q p P (a i)))
    (congrArg (fun ψ : (fullSections q p P : SSet.{u}) ⟶ (fibre q (p.app _ (a i)) : SSet.{u}) =>
      ψ.app _ ε.edge) (Pi.lift_π (fun i => fullSectionsValue q p P (a i)) i).symm) ?_
  have := quasicategory_fibre q (p.app _ (a i))
  exact (isInvertibleEdge_iff_edge _).2 (h i)

variable {U : SimplicialObjectIn (fullSections q p P : SSet.{u})}

/-- **A simplicial object of sections is split at a vertex when it is so along jointly invertible
transports.** -/
theorem isSplit_sectionValue_of_transports (hq : IsCoCartesianFibration q) {K : Type u}
    {c : C _⦋0⦌} {a : K → C _⦋0⦌} (φ : ∀ i, Edge c (a i)) (hφ : ∀ i, (φ i).edge ∈ E)
    {G : ∀ i, (fibre q (p.app _ c) : SSet.{u}) ⟶ fibre q (p.app _ (a i))}
    (hG : ∀ i, IsAssociatedFunctor q ((φ i).map p) (G i)) (hE : IsEquivalence (Pi.lift G))
    (h : ∀ i, IsSplitSimplicialObject (U ≫ fullSectionsValue q p P (a i))) :
    IsSplitSimplicialObject (U ≫ fullSectionsValue q p P c) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hE.1
  have : InnerFibration q := hq.1
  obtain ⟨-, -, G', hG', -⟩ := hE
  let v := fun b => fullSectionsValue q p P b
  choose W hW using h
  have hsplit : IsSplitSimplicialObject (U ≫ v c ≫ Pi.lift G ≫ G') := by
    refine IsSplitSimplicialObject.of_areNaturallyEquivalent
      (U := Pi.lift (fun i => U ≫ v (a i)) ≫ G') ⟨Pi.lift W ≫ G', ?_⟩ ?_
    · exact (Category.assoc _ _ G').symm.trans (congrArg (· ≫ G') (Pi.hom_ext _ _ fun i =>
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π W i))).trans
          ((hW i).trans (Pi.lift_π (fun j => U ≫ v (a j)) i).symm)))
    · have e := ((areNaturallyEquivalent_sectionValue_pi hval hq φ hφ hG).comp_left U).comp_right G'
      rw [show U ≫ (Pi.lift fun i => fullSectionsValue q p P (a i)) =
        Pi.lift fun i => U ≫ v (a i) from Pi.hom_ext _ _ fun i => by simp [v]] at e
      simpa only [v, Category.assoc] using e
  refine hsplit.of_areNaturallyEquivalent ?_
  simpa only [Category.assoc, Category.comp_id] using hG'.comp_left (U ≫ v c)

end FieldTheoryResults.DefectTriple

end
