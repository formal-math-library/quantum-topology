import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Homotopy
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.AlgebraEnds
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.StrictFibre
import Canon.Lemmas.HigherCat.OneFoldSegal

/-!
# Source and target of chains of maps of bimodules

In the uple space of composite algebras the arrows of the first direction are the composite algebras
whose shape begins with an interval, bimodules.  The chains of their maps are a Kan fibration over
the pairs of chains of maps at the two ends.

## Main definitions and results

* `Checks.MoritaMapping.levelShape`: the shapes of the algebras at a level.
* `Checks.MoritaMapping.vertexAt_predUple`
* `Checks.MoritaMapping.fibration_endsAt_predUple`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite HigherCat HigherCat.Bridge InfinityCat
  Limits HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Checks.MoritaMapping

variable {m : ℕ}

/-- The shape of the algebras at a level with first index `a` and other indices `k`. -/
abbrev levelShape (a : SimplexCategory) (k : Fin (m + 1) → SimplexCategory) :
    Fin (m + 1) → SimplexCategory :=
  (initFunctor (m + 1)).obj ((consFunctor (m + 1)).obj (a, k))

/-- The morphism of shapes given by morphisms of the first index and of the others. -/
abbrev levelMap {a a' : SimplexCategory} (f : a ⟶ a') {k k' : Fin (m + 1) → SimplexCategory}
    (g : k ⟶ k') : levelShape a k ⟶ levelShape a' k' :=
  (initFunctor (m + 1)).map ((consFunctor (m + 1)).map ((f, g) :
    ((a, k) : SimplexCategory × (Fin (m + 1) → SimplexCategory)) ⟶ (a', k')))

/-- An end of the interval, in a level. -/
abbrev levelEnd (k : Fin (m + 1) → SimplexCategory) (v : Fin 2) :
    levelShape ⦋0⦌ k ⟶ levelShape ⦋1⦌ k :=
  levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 k)

/-- The ends of the interval are monomorphisms. -/
theorem mono_levelEnd (k : Fin (m + 1) → SimplexCategory) (v : Fin 2) (i : Fin (m + 1)) :
    Mono (levelEnd k v i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨fun _ _ _ => SimplexCategory.isTerminalZero.hom_ext _ _⟩
  · exact inferInstanceAs (Mono (𝟙 (k j.castSucc)))

/-- The ends of the interval are disjoint. -/
theorem levelEnd_ne (k : Fin (m + 1) → SimplexCategory) (x y) :
    levelEnd k 0 0 x ≠ levelEnd k 1 0 y :=
  (zero_ne_one : (0 : Fin 2) ≠ 1)

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} (m + 1)} (h : PredStable p (DeltaAlg.IsComposite p))

/-- The source and the target of a chain of maps of composite algebras. -/
theorem vertexAt_predUple (k : (Fin (m + 1) → SimplexCategory)ᵒᵖ) (v : Fin 2) :
    vertexAt (predUple h).curry (op ⦋1⦌) k v =
      coreMap ((ihom (stdSimplex.{u}.obj (k.unop (Fin.last m)))).map
        (restrAlg h (levelEnd k.unop v))) := by
  have e : ∀ X : SSet.{u},
      (MonoidalClosed.pre (stdSimplex.{u}.map (𝟙 (k.unop (Fin.last m))))).app X = 𝟙 _ :=
    fun X => (congrArg (fun t => (MonoidalClosed.pre t).app X) (stdSimplex.{u}.map_id _)).trans
      (NatTrans.congr_app (MonoidalClosed.pre_id _) X)
  exact congrArg coreMap ((congrArg (_ ≫ ·) (e _)).trans (Category.comp_id _))

variable [InnerFibration p]

/-- Restriction of composite algebras to the ends of the interval is an inner fibration. -/
theorem innerFibration_ends (k : Fin (m + 1) → SimplexCategory) :
    InnerFibration (lift (restrAlg h (levelEnd k 0)) (restrAlg h (levelEnd k 1))) :=
  innerFibration_lift_restrAlg h inferInstance (mono_levelEnd k 0) (mono_levelEnd k 1)
    (levelEnd_ne k)

/-- Equivalences of composite algebras lift along restriction to the ends of the interval. -/
theorem liftsEquivalences_ends (k : Fin (m + 1) → SimplexCategory) :
    LiftsEquivalences (lift (restrAlg h (levelEnd k 0)) (restrAlg h (levelEnd k 1))) := by
  have := mono_overMap.{u} (levelEnd k 0) (mono_levelEnd k 0)
  have := mono_overMap.{u} (levelEnd k 1) (mono_levelEnd k 1)
  have : Quasicategory (NDelta.{u} (m + 1)) := inferInstanceAs (Quasicategory (nerve _))
  have hQ : ∀ K : Fin (m + 1) → SimplexCategory,
      Quasicategory (predAlg p (DeltaAlg.IsComposite p) K : SSet.{u}) := fun K =>
    quasicategory_inf_fullSubcomplex _ _
  have := hQ (levelShape ⦋1⦌ k)
  have := hQ (levelShape ⦋0⦌ k)
  have := quasicategory_tensorObj (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋0⦌ k) : SSet.{u})
    (predAlg p (DeltaAlg.IsComposite p) (levelShape ⦋0⦌ k) : SSet.{u})
  intro x e hx he
  have he' : InfinityCat.IsInvertibleEdge (Edge.mk e hx rfl) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' e) rfl
      ((isInvertibleEdge_iff_isEquivalenceEdge (Edge.mk' e)).2 he)
  obtain ⟨y, s, hs, hse⟩ := FieldTheoryResults.DefectTriple.exists_invertible_lift_restrictPair (q := p)
    (v := NDelta.overProj.{u} (levelShape ⦋1⦌ k)) (u₁ := NDelta.overProj.{u} (levelShape ⦋0⦌ k))
    (u₂ := NDelta.overProj.{u} (levelShape ⦋0⦌ k)) (overMap.{u} (levelEnd k 0))
    (overMap.{u} (levelEnd k 1)) (overMap_app_ne (levelEnd_ne k)) rfl rfl
    (pre_overMap_mem h (levelEnd k 0)) (pre_overMap_mem h (levelEnd k 1))
    (fun M M' hM hC => (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent p _
      hM.areNaturallyEquivalent).1 hC) x (Edge.mk e hx rfl) he'
  exact ⟨s.edge, s.src_eq, hse, (isInvertibleEdge_iff_isEquivalenceEdge _).1
    (isInvertibleEdge_of_edge_eq (f := s) rfl hs)⟩

/-- The source and the target of chains of maps of composite algebras form a Kan fibration. -/
theorem fibration_endsAt_predUple (k : (Fin (m + 1) → SimplexCategory)ᵒᵖ) :
    Fibration (endsAt (predUple h).curry k) := by
  have := innerFibration_ends h k.unop
  have hQ : ∀ I : Fin (m + 1) → SimplexCategory,
      Quasicategory (predAlg p (DeltaAlg.IsComposite p) I : SSet.{u}) := fun I =>
    quasicategory_inf_fullSubcomplex _ _
  have := hQ (levelShape ⦋0⦌ k.unop)
  have := hQ (levelShape ⦋1⦌ k.unop)
  rw [endsAt, vertexAt_predUple, vertexAt_predUple]
  exact fibration_lift_coreMap_ihom_map (liftsEquivalences_ends h k.unop) _

end Checks.MoritaMapping

end
