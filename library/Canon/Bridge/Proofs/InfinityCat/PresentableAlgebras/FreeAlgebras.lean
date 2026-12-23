import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.CorollaInstances
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.StepOneCones
import Canon.Bridge.Proofs.InfinityCat.SectionKan.Forgetful
import Canon.Lemmas.InfinityCat.SectionKan.Detection
import Canon.Lemmas.InfinityCat.SectionKan.LowCellsInstances
import Canon.Lemmas.InfinityCat.SectionKan.LowPairs

/-!
# Free algebras

In a presentably symmetric monoidal infinity-category the forgetful maps of commutative and of
associative algebras have left adjoints: sections over the corolla extend freely to the
semi-inert, respectively cellular, maps and from there to all of the base (Lurie, *Higher
algebra*, Section 3.1.3).

## Main results

* `InfinityCat.exists_adjunction_commutativeAlgebraForget`
* `InfinityCat.exists_adjunction_associativeAlgebraForget`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

open SectionKan

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- No inert map to one point factors through the empty set. -/
theorem FinPtd.not_inertMaps_null (b : FinPtd.{u}) (g : b ⟶ FinPtd.of 0)
    (h : FinPtd.of 0 ⟶ FinPtd.of 1) : ¬ FinPtd.inertMaps (g ≫ h) := fun hf ↦ by
  obtain ⟨i, hi, -⟩ := hf (0 : Fin 1)
  rw [FinPtd.comp_apply] at hi
  rcases hg : g i with _ | j
  · rw [hg] at hi
    exact absurd hi nofun
  · exact Fin.elim0 j

/-- No inert map to one cell factors through the object without cells. -/
theorem Cuts.not_inertMaps_null (b : (DeltaN.{u} 1)ᵒᵖ) (g : b ⟶ Cuts.obj 0)
    (h : Cuts.obj 0 ⟶ Cuts.obj 1) : ¬ Cuts.inertMaps (g ≫ h) := fun hf ↦ by
  have h₁ := Cuts.inertMaps_app_iff.1 hf 1 le_rfl
  simp only [Cuts.app_comp, Nat.le_zero.1 (Cuts.app_le h 0), Nat.le_zero.1 (Cuts.app_le h 1)] at h₁
  omega

/-- The maps to one point are cells with the Segal condition for the semi-inert maps. -/
theorem SymmetricMonoidalInfinityCategory.hasSegalCells
    (C : SymmetricMonoidalInfinityCategory.{u}) :
    HasSegalCells FinPtd.semiInert FinPtd.inertMaps (C.proj : C.total ⟶ nerve FinPtd.{u})
      (FinPtd.of 1) (FinPtd.of 0) := fun b _ _ ↦ by
  obtain ⟨G, hG, hE⟩ := FinPtd.exists_isAssociatedFunctor_rho C.isSymmetricMonoidal b
  exact ⟨Fin b.card, inferInstance, FinPtd.rho b.card, G, FinPtd.isCellFamily_rho b,
    FinPtd.inertMaps_rho b.card, hG, hE⟩

/-- **Free commutative algebras exist.** -/
theorem exists_adjunction_commutativeAlgebraForget (hC : C.IsPresentablySymmetricMonoidal.{w}) :
    ∃ (hX : Quasicategory (commutativeAlgebras C.proj))
      (hC' : Quasicategory (underlying C.proj : SSet.{u}))
      (F : (⟨_, hC'⟩ : QCat.{u}) ⟶ ⟨_, hX⟩),
      Nonempty (Adjunction F (ObjectProperty.homMk (commutativeAlgebraForget C.proj))) := by
  let p : C.total ⟶ nerve FinPtd.{u} := C.proj
  have hs : IsSymmetricMonoidal (C := C.total) C.proj := C.isSymmetricMonoidal
  have hp : IsCoCartesianFibration p := hs.isCoCartesianFibration
  have := hp.1
  have : Quasicategory C.total := quasicategory_of_innerFibration p
  have hcell : HasSegalCells FinPtd.semiInert FinPtd.inertMaps p (FinPtd.of 1) (FinPtd.of 0) :=
    C.hasSegalCells
  refine exists_adjunction_commutativeAlgebraForget_of p (exists_adjunction_evalSection
    (W := FinPtd.semiInert) ?_ ?_)
  · refine FinPtd.isPointedPair.exists_adjunction_evalSub hp C.isFinalOver_zero
      C.exists_vertex_zero (hC.exists_endsCone _) fun a ↦ ?_
    exact FinPtd.isPointedPair.exists_isInitialOver_restrictToLow hp C.isFinalOver_zero hcell
      FinPtd.not_inertMaps_null (fun t ht h ↦ finPtd_sub_mem_cartesianCondition hs t ht h) a
  · exact exists_adjunction_restrictSub (FinPtd.of 1)
      (fun s hsp hs' b hb ↦ exists_cone_symmetric hC s hsp hs' b hb)
      (fun t htp ht₀ htc ↦ isCoCartesianEdge_symmetric t htp ht₀ htc)
      fun t ht h ↦ finPtd_mem_cartesianCondition hs t ht h

/-- **Free associative algebras exist.** -/
theorem exists_adjunction_associativeAlgebraForget (hC : C.IsPresentablySymmetricMonoidal.{w}) :
    ∃ (hX : Quasicategory (algebraObjects (associativeMonoidal C.proj)))
      (hC' : Quasicategory (underlying C.proj : SSet.{u}))
      (F : (⟨_, hC'⟩ : QCat.{u}) ⟶ ⟨_, hX⟩),
      Nonempty (Adjunction F (ObjectProperty.homMk (associativeAlgebraForget C.proj))) := by
  let p := associativeProj C
  have := C.isSymmetricMonoidal
  have hs : IsDeltaMonoidal 1 (C := associativeMonoidalTotal C.proj) (associativeMonoidal C.proj) :=
    isDeltaMonoidal_associativeMonoidal C.proj
  have hp : IsCoCartesianFibration p := hs.isCoCartesianFibration
  have := hp.1
  have : Quasicategory (associativeMonoidalTotal C.proj) := quasicategory_of_innerFibration p
  have hcell : HasSegalCells Cuts.cellular Cuts.inertMaps p (Cuts.obj 1) (Cuts.obj 0) :=
    fun b _ _ ↦ by
      obtain ⟨G, hG, hE⟩ := Cuts.exists_isAssociatedFunctor_cell hs b
      exact ⟨Fin (Cuts.len b), inferInstance, Cuts.cell b, G, Cuts.isCellFamily_cell b,
        Cuts.inertMaps_cell b, hG, hE⟩
  refine exists_adjunction_associativeAlgebraForget_of C.proj (exists_adjunction_evalSection
    (W := Cuts.cellular) ?_ ?_)
  · refine Cuts.isPointedPair.exists_adjunction_evalSub hp C.isFinalOver_associative_zero
      C.exists_vertex_associative_zero (hC.exists_endsCone_associative _) fun a ↦ ?_
    exact Cuts.isPointedPair.exists_isInitialOver_restrictToLow hp C.isFinalOver_associative_zero
      hcell Cuts.not_inertMaps_null (fun t ht h ↦ cuts_sub_mem_cartesianCondition hs t ht h) a
  · exact exists_adjunction_restrictSub (Cuts.obj 1)
      (fun s hsp hs' b hb ↦ exists_cone_associative hC s hsp hs' b hb)
      (fun t htp ht₀ htc ↦ isCoCartesianEdge_associative t htp ht₀ htc)
      fun t ht h ↦ cuts_mem_cartesianCondition hs t ht h

end InfinityCat
