/-
Functors of two variables on split families and their two restrictions.
-/
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.Descent.EdgeModels
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionPairs
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitTracks

/-!
# Functors of two variables on split families

Functors of two variables on pairs of a split family and an object of an operad restrict to the
algebra part and to the module colour, which are disjoint.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.coCartesianPairs`, `FieldTheoryResults.DefectTriple.splitSections`,
  `FieldTheoryResults.DefectTriple.algebraSections`.
* `FieldTheoryResults.DefectTriple.restrictSplitToAlgebra`, `FieldTheoryResults.DefectTriple.restrictSplitToModule`,
  an inner fibration along which invertible edges lift, as a pair.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {E V P : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- The maps on a part of the pairs of a family and an object that send the edges with coCartesian
components to coCartesian edges. -/
def coCartesianPairs (i : P ⟶ nerve ModuleFamily.{u} ⊗ E) : Set (((ihom P).obj V) _⦋0⦌) :=
  {s | ∀ e : P _⦋1⦌, IsCoCartesianEdge moduleEnvelope (i.app _ e).1 →
    IsCoCartesianEdge p (i.app _ e).2 →
      IsCoCartesianEdge q (((homVertexEquiv P V).symm s).app _ e)}

variable (E) in
/-- The split pairs among all pairs. -/
abbrev splitPairs : nerve SplitFamily.{u} ⊗ E ⟶ nerve ModuleFamily.{u} ⊗ E :=
  nerveMap splitInclusion ▷ E

/-- The functors of two variables on split families. -/
abbrev splitSections : ((ihom (nerve SplitFamily.{u} ⊗ E)).obj V).Subcomplex :=
  fullSections q (splitProj p) (coCartesianPairs p q (splitPairs E))

/-- The functors of two variables on split families of algebra colours. -/
abbrev algebraSections : ((ihom (algebraPart E : SSet.{u})).obj V).Subcomplex :=
  fullSections q ((algebraPart E).ι ≫ splitProj p)
    (coCartesianPairs p q ((algebraPart E).ι ≫ splitPairs E))

/-- Restriction to the algebra part. -/
def restrictSplitToAlgebra :
    (splitSections p q : SSet.{u}) ⟶ (algebraSections p q : SSet.{u}) :=
  SectionKan.restrict (q := q) (algebraPart E).ι rfl fun _ hs _ e => hs e.1

variable (E) in
/-- The inclusion at the module colour, into the split pairs. -/
def moduleSplitInclusion : E ⟶ nerve SplitFamily.{u} ⊗ E :=
  lift (SSet.const (nerveEquiv.symm moduleColour)) (𝟙 E)

variable (E) in
/-- Among all pairs it is the inclusion at the module colour. -/
theorem moduleSplitInclusion_splitPairs :
    moduleSplitInclusion E ≫ splitPairs E = moduleInclusion E := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [moduleSplitInclusion, moduleInclusion])
  rw [Category.assoc, whiskerRight_fst, moduleSplitInclusion, lift_fst_assoc]
  refine (const_comp _ _).trans ?_
  rw [moduleInclusion, lift_fst]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- The inclusion at the module colour lies over the operad. -/
theorem moduleSplitInclusion_splitProj : moduleSplitInclusion E ≫ splitProj p = p := by
  rw [splitProj, ← Category.assoc, moduleSplitInclusion_splitPairs,
    moduleInclusion_comp_smashProj]

/-- Restriction to the module colour. -/
def restrictSplitToModule : (splitSections p q : SSet.{u}) ⟶ (FunTensor p q : SSet.{u}) :=
  SectionKan.restrict (q := q) (moduleSplitInclusion E) (moduleSplitInclusion_splitProj p)
    fun s hs hsec => by
      change IsSymMonFunctor p q _
      rw [homVertexEquiv_symm_pre_app]
      refine ⟨?_, fun e he => ?_⟩
      · rw [Category.assoc, ← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 hsec,
          Equiv.symm_apply_apply, moduleSplitInclusion_splitProj]
      · rw [NatTrans.comp_app_apply]
        have hv : (splitPairs E).app _ ((moduleSplitInclusion E).app _ e) =
            ((nerve ModuleFamily.{u}).σ 0 (nerveEquiv.symm ModuleFamily.module), e) := by
          rw [← NatTrans.comp_app_apply, moduleSplitInclusion_splitPairs]
          exact Prod.ext (const_app_one (K := nerve ModuleFamily.{u}) (nerveEquiv.symm ModuleFamily.module.{u}) e) rfl
        refine hs _ ?_ ?_
        · rw [hv]
          have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
          exact isCoCartesianEdge_σ (p := moduleEnvelope.{u}) (innerFibration_nerveMap _) _
        · rwa [hv]

/-- The algebra part and the module colour are disjoint. -/
theorem algebraPart_ne_module (d : SimplexCategoryᵒᵖ) (x : (algebraPart E : SSet.{u}).obj d)
    (y : E.obj d) : (algebraPart E).ι.app d x ≠ (moduleSplitInclusion E).app d y := by
  intro h
  have hz : ((algebraPart E : SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x).1 =
      (moduleSplitInclusion E).app _ (E.map (SimplexCategory.const ⦋0⦌ d.unop 0).op y) := by
    rw [NatTrans.naturality_apply, ← h]
    rfl
  have hv := ((algebraPart E : SSet.{u}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x).2
  rw [hz] at hv
  exact (hv (𝟙 _)) (0 : Fin 1) (Set.mem_univ _)

/-- Conditions on coCartesian values depend only on the section up to equivalence. -/
theorem coCartesianPairs_of_equivalent (hq : IsCoCartesianFibration q)
    (i : P ⟶ nerve ModuleFamily.{u} ⊗ E) (x y : ((ihom P).obj V) _⦋0⦌)
    (h : AreNaturallyEquivalentOver q ((homVertexEquiv P V).symm x) ((homVertexEquiv P V).symm y))
    (hx : x ∈ coCartesianPairs p q i) : y ∈ coCartesianPairs p q i :=
  fun e he he' => (h.isCoCartesianEdge_app_iff hq e).1 (hx e he he')

/-- The two restrictions form an inner fibration. -/
theorem innerFibration_restrictSplit [InnerFibration q] :
    InnerFibration (lift (restrictSplitToAlgebra p q) (restrictSplitToModule p q)) :=
  have : Mono (moduleSplitInclusion E) :=
    ((SplitMono.mk (snd _ _) (lift_snd _ _) : SplitMono (moduleSplitInclusion E))).mono
  innerFibration_restrictPair (q := q) _ _ algebraPart_ne_module rfl
    (moduleSplitInclusion_splitProj p) _ _

/-- Invertible edges lift along the two restrictions. -/
theorem exists_invertible_lift_restrictSplit (hq : IsCoCartesianFibration q)
    (x : (splitSections p q : SSet.{u}) _⦋0⦌)
    {y : ((algebraSections p q : SSet.{u}) ⊗ (FunTensor p q : SSet.{u})) _⦋0⦌}
    (f : Edge ((lift (restrictSplitToAlgebra p q) (restrictSplitToModule p q)).app _ x) y)
    (hf : IsInvertibleEdge f) :
    ∃ (x' : (splitSections p q : SSet.{u}) _⦋0⦌) (e : Edge x x'), IsInvertibleEdge e ∧
      (lift (restrictSplitToAlgebra p q) (restrictSplitToModule p q)).app _ e.edge = f.edge := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Mono (moduleSplitInclusion E) :=
    ((SplitMono.mk (snd _ _) (lift_snd _ _) : SplitMono (moduleSplitInclusion E))).mono
  exact exists_invertible_lift_restrictPair (q := q) _ _ algebraPart_ne_module rfl
    (moduleSplitInclusion_splitProj p) _ _ (coCartesianPairs_of_equivalent p q hq _) x f hf

end FieldTheoryResults.DefectTriple

end
