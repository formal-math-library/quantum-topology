import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.FamilyTensor.ContractibleSections

/-!
# CoCartesian sections over simple base simplicial sets

The coCartesian sections over a simplicial set with an initial vertex are determined by their value
there, and over an empty one there is just one of each length.

## Main results

* `ComplementaryLemmas.exists_memberEvaluation_isEquivalence`: evaluation at an initial vertex.
* `ComplementaryLemmas.isIso_coCartesianSectionsProj_of_isEmpty`: sections over the empty simplicial set.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {S X P : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory (S ⊗ NFin.{u})]

/-- **Evaluation at an initial vertex is an equivalence**, and a trivial fibration, from the
coCartesian sections of a family to the member of the family at the image of that vertex. -/
theorem exists_memberEvaluation_isEquivalence (hq : IsCoCartesianFibration q) (f : P ⟶ S)
    {v : P _⦋0⦌} (hv : IsStronglyInitial v) :
    ∃ e : (underlying (coCartesianSectionsProj q (f ▷ NFin.{u})) : SSet.{u}) ⟶
        (fibre q ((f.app _ v, NFin.pt.{u} 1) : (S ⊗ NFin.{u} : SSet.{u}) _⦋0⦌) : SSet.{u}),
      IsEquivalence e ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp e ∧
        e ≫ (fibre q ((f.app _ v, NFin.pt.{u} 1) : (S ⊗ NFin.{u} : SSet.{u}) _⦋0⦌)).ι =
          (underlying (coCartesianSectionsProj q (f ▷ NFin.{u}))).ι ≫
            coCartesianSectionsEval q (f ▷ NFin.{u}) v := by
  let g : NFin.{u} ⟶ S ⊗ NFin.{u} := lift (SSet.const v) (𝟙 _) ≫ f ▷ NFin.{u}
  have sq : IsPullback (Limits.pullback.fst q g) (Limits.pullback.snd q g) q g :=
    IsPullback.of_hasPullback _ _
  obtain ⟨e, eπ, het, he⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial hv sq
  have hg : g.app _ (NFin.pt.{u} 1) = (f.app _ v, NFin.pt.{u} 1) :=
    Prod.ext (congrArg (f.app _) (SSet.const_app_vertex v (NFin.pt.{u} 1))) rfl
  rw [← hg]
  let e' := fibreMap e eπ (NFin.pt 1) ≫ (fibreIsoOfIsPullback sq (NFin.pt 1)).hom
  have he' : (MorphismProperty.monomorphisms SSet.{u}).rlp e' :=
    MorphismProperty.comp_mem _ _ _ (fun _ _ i hi => fibreMap_rlp eπ he _ i hi)
      (MorphismProperty.rlp_of_isIso _ _)
  have := hq.1
  have : InnerFibration e' :=
    ⟨fun {_ _} i hi => he' i (by cases hi; exact MorphismProperty.monomorphisms.infer_property _)⟩
  have := quasicategory_of_innerFibration e'
  refine ⟨e', isEquivalence_of_trivialFibration e' fun n =>
    he' _ (MorphismProperty.monomorphisms.infer_property _), he', ?_⟩
  rw [Category.assoc, fibreIsoOfIsPullback_hom_ι, ← Category.assoc,
    show fibreMap e eπ (NFin.pt 1) ≫ _ = _ from Subcomplex.lift_ι _ _, Category.assoc, het]
  rfl

omit [Quasicategory (S ⊗ NFin.{u})] in
/-- Over an empty simplicial set there is exactly one coCartesian section for each parameter. -/
theorem isIso_coCartesianSectionsProj_of_isEmpty {T B : SSet.{u}} (hP : ∀ n, IsEmpty (P.obj n))
    (p : X ⟶ B) (g : P ⊗ T ⟶ B) : IsIso (coCartesianSectionsProj p g) := by
  have hext {K Z : SSet.{u}} (a b : P ⊗ K ⟶ Z) : a = b := by
    ext n x
    exact (hP n).elim x.1
  let l : P ⊗ T ⟶ X :=
    { app := fun n => ↾fun x => (hP n).elim x.1
      naturality := fun n _ _ => by ext x; exact (hP n).elim x.1 }
  obtain ⟨h, -, hh⟩ := exists_hom_coCartesianFamilies (q := p) l (𝟙 T) (hext _ _)
    fun e _ => (hP _).elim e
  refine ⟨h, coCartesianFamilies_hom_ext (hext _ _) ?_, hh⟩
  rw [Category.assoc, hh, Category.comp_id, Category.id_comp]

end ComplementaryLemmas

end
