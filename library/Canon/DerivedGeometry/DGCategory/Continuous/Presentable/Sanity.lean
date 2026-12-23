import Canon.DerivedGeometry.DGCategory.Continuous.Presentable
import Canon.DerivedGeometry.DGCategory.Continuous.Sanity
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.Lemmas.AdditionalLemmas.LargeSheaves

/-!
# Tests for the infinity-category of presentable DG categories

* Its objects are the modules over `Vect` in presentable infinity-categories that are stable, and
  its maps are all linear functors between them that preserve small colimits.
* Complexes, the sheaves on the point and the terminal DG category are presentable.
* The sheaves on very many points have all small colimits and are not presentable: they are a DG
  category in the wider sense only.
-/

namespace AdditionalLemmas.PresentableDGCatSanity

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.DGCatContSanity (object morphism IsMap vect)

variable {k : Type u} [CommRing k] {C D : CocompleteDGCategory k}

/-- A DG category belongs to it exactly when its underlying infinity-category is presentable. -/
theorem object_mem_iff_isPresentable (C : CocompleteDGCategory k) :
    object C ∈ (presentableDGCat k).obj (op ⦋0⦌) ↔ ∃ _ : Quasicategory C.underlying.carrier,
      InfinityCat.IsPresentable.{u} C.underlying.carrier :=
  (vertex_mem_fullSubcomplex_iff _).trans
    ⟨fun h => ⟨C.isStableCategory.quasicategory, h⟩, fun ⟨_, h⟩ => h⟩

/-- **Its objects** are the stable modules over `Vect` in presentable infinity-categories. -/
theorem object_mem_iff (C : CocompleteDGCategory k) :
    object C ∈ (presentableDGCat k).obj (op ⦋0⦌) ↔ IsDGCategory k C.toBase C.toVect :=
  (object_mem_iff_isPresentable C).trans C.isDGCategory_iff.symm

/-- Every stable module over `Vect` in presentable infinity-categories is one of its objects. -/
theorem exists_object {M : SSet.{u + 1}} {s : M ⟶ NMarked.{u + 1} Unit}
    {r : M ⟶ (Vect k : SSet.{u + 1})} (h : IsDGCategory k s r) :
    ∃ C : CocompleteDGCategory k, object C ∈ (presentableDGCat k).obj (op ⦋0⦌) ∧
      C.toOver = Over.mk (CartesianMonoidalCategory.lift s r) :=
  ⟨.ofIsDGCategory h, (object_mem_iff _).2 h, rfl⟩

/-- **Its maps** are all linear functors that preserve small colimits. -/
theorem morphism_mem_iff {F : C.total ⟶ D.total} (hF : IsMap F) :
    (morphism hF).edge ∈ (presentableDGCat k).obj (op ⦋1⦌) ↔
      IsDGCategory k C.toBase C.toVect ∧ IsDGCategory k D.toBase D.toVect := by
  rw [← object_mem_iff, ← object_mem_iff]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => edge_mem_fullSubcomplex_of_mem _
    ((vertex_mem_fullSubcomplex_iff _).1 h.1) ((vertex_mem_fullSubcomplex_iff _).1 h.2)⟩
  · rw [← (morphism hF).src_eq]
    exact (presentableDGCat k).map (SimplexCategory.δ 1).op h
  · rw [← (morphism hF).tgt_eq]
    exact (presentableDGCat k).map (SimplexCategory.δ 0).op h

/-- It is an infinity-category. -/
theorem quasicategory : Quasicategory (presentableDGCat k : SSet.{u + 2}) := by
  have := DGCatContSanity.quasicategory (k := k)
  exact quasicategory_fullSubcomplex _

variable [Algebra ℚ k]

/-- **Complexes** are a presentable DG category. -/
theorem vect_mem : object (vect k) ∈ (presentableDGCat k).obj (op ⦋0⦌) :=
  (object_mem_iff _).2 FurtherNotions.PerfectModules.isDGCategory_selfModule

/-- **The point** is a presentable DG category. -/
theorem zero_mem : object (.zero k) ∈ (presentableDGCat k).obj (op ⦋0⦌) := by
  have := (CocompleteDGCategory.zero k).isStableCategory.quasicategory
  have h : IsEquivalence (stdSimplex.isTerminalObj₀.from
      (CocompleteDGCategory.zero k).underlying.carrier) := isEquivalence_toPoint_iff.2
    (isEquivalence_toPoint_functorModule (isSymmetricMonoidal_modProj (groundSemifree k)))
  exact (object_mem_iff_isPresentable _).2 ⟨this, h.isPresentable_iff.2
    PresentableCategorySanity.isPresentable_stdSimplex_zero⟩

/-- The sheaves on a prestack belong to it exactly when they form a presentable
infinity-category. -/
theorem sheaves_mem_iff (Y : Prestack k) :
    object (sheafCategory Y) ∈ (presentableDGCat k).obj (op ⦋0⦌) ↔
      ∃ _ : Quasicategory (QCoh Y : SSet.{u + 1}),
        InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1}) := by
  have hE := LinearSheaves.isEquivalence_functorModuleFamily Y
  have := hE.1
  have := hE.2.1
  exact (object_mem_iff_isPresentable _).trans
    ⟨fun ⟨_, h⟩ => ⟨hE.2.1, hE.isPresentable_iff.1 h⟩,
      fun ⟨_, h⟩ => ⟨hE.1, hE.isPresentable_iff.2 h⟩⟩

/-- **The sheaves on the point** form a presentable DG category. -/
theorem sheaves_point_mem : (CoherentNerve.objVertex (C := (CocompleteDGCategory.subcategory k).Obj)
    (sheafCategory (point k)) : (DGCatCont k) _⦋0⦌) ∈ (presentableDGCat k).obj (op ⦋0⦌) := by
  obtain ⟨hq, hV⟩ := (FurtherNotions.PerfectModules.isPresentablySymmetricMonoidal_modTensorCategory
    (groundSemifree k)).1
  have hE := @FurtherNotions.isEquivalence_of_rlp _ _ hq _ (FurtherNotions.rlp_fibreMap
    (LinearSheaves.rlp_evaluation_point (k := k)) LinearSheaves.isSymMonFunctor_evaluation_point.1
      (NFin.pt.{u + 1} 1))
  exact (sheaves_mem_iff (point k)).2
    ⟨hE.1, (@IsEquivalence.isPresentable_iff _ _ _ hE.1 hq hE).2 hV⟩

/-- **The sheaves on very many points**, one for every set of the universe, are no presentable DG
category. -/
theorem sheaves_notMem [Nontrivial k] :
    object (sheafCategory (disjointUnion fun _ : Type u => point k)) ∉
      (presentableDGCat k).obj (op ⦋0⦌) := fun h => by
  obtain ⟨_, h⟩ := (sheaves_mem_iff _).1 h
  exact LargeSheaves.not_isPresentable_qcoh not_small_type.{u, u} h

/-- So not every DG category with small colimits is presentable. -/
theorem ne_top [Nontrivial k] : presentableDGCat k ≠ ⊤ := fun h =>
  sheaves_notMem (k := k) (h ▸ trivial)

end AdditionalLemmas.PresentableDGCatSanity
