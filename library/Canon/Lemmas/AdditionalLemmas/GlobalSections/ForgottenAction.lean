import Canon.Lemmas.AdditionalLemmas.GlobalSections.Points
import Canon.Lemmas.AdditionalLemmas.GlobalSections.ThroughAugmentation

/-!
# Global sections on two points with a wrong action of the functions

The functions on two points can act on the global sections of all sheaves through their value at one
of the points.  With this action the global sections of the structure sheaf are not the functions as
a module over themselves.

## Main results

* `AdditionalLemmas.exists_ne_restrict_eq`
* `AdditionalLemmas.exists_sections_not_regular`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Prestack
open InfinityCat.SegalFibration (mapHo)
open ZeroOnPoint

namespace AdditionalLemmas

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- Evaluation at the ground ring is faithful on sheaves on the point and on their tuples. -/
theorem faithful_evaluation_ground :
    (mapHo (evaluation (point k) (groundDGPointOfPoint k))).Faithful := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hf := rlp_evaluation_of_isStronglyInitial (isCoCartesianFibration_moduleFamilyProj k)
    (point k) ((isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point
      (groundDGPointOfPoint k)).1 (isStronglyInitial_groundSemifree k))
  have := Operators.quasicategory_total ⟨QCohTensor (point k), qcohProj (point k),
    isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _⟩
  have := Operators.quasicategory_total
    ⟨Mod ((dgPoints.algebra (point k)).app _ (groundDGPointOfPoint k)), modProj _,
      isSymmetricMonoidal_modProj (groundSemifree k)⟩
  exact (isEquivalence_hoFunctor_map (isEquivalence_of_trivialFibration _
    fun n => hf _ (.infer_property _))).faithful

variable [Nontrivial k]

/-- The structure sheaf of two points has different endomorphisms that agree at one of them. -/
theorem exists_ne_restrict_eq :
    ∃ f g : hoObj (structureSheaf (points k 2)) ⟶ hoObj (structureSheaf (points k 2)),
      f ≠ g ∧ (mapHo (underlyingPullback (pointOf k 1))).map f =
        (mapHo (underlyingPullback (pointOf k 1))).map g := by
  let F (i : Fin 2) := mapHo (underlyingPullback (pointOf k i))
  let x := hoObj (structureSheaf (points k 2))
  have h : ∀ y, y = structureSheaf (point k) → ¬ Subsingleton (hoObj y ⟶ hoObj y) := by
    rintro _ rfl
    exact not_subsingleton_end_structureSheaf
  have ex (c : (F 0).obj x ⟶ (F 0).obj x) : ∃ f : x ⟶ x, (F 0).map f = c ∧ (F 1).map f = 𝟙 _ := by
    obtain ⟨f, hf⟩ := FurtherNotions.exists_hom_restrict (x := structureSheaf (points k 2))
      (y := structureSheaf (points k 2)) fun i =>
        Fin.cases (motive := fun i => (F i).obj x ⟶ (F i).obj x) c (fun _ => 𝟙 _) i.down
    exact ⟨f, hf ⟨0⟩, hf ⟨1⟩⟩
  by_contra! hne
  refine h ((underlyingPullback (pointOf k 0)).app _ (structureSheaf (points k 2)))
    (Subtype.ext (pullback_structureSheaf (pointOf k 0))) ⟨fun a b => ?_⟩
  obtain ⟨f, hf, hf'⟩ := ex a
  obtain ⟨g, hg, hg'⟩ := ex b
  refine hf.symm.trans (.trans (congrArg _ ?_) hg)
  by_contra hfg
  exact hne f g hfg (hf'.trans hg'.symm)

/-- **A wrong action on global sections.**  On two points the functions can act on the global
sections of all sheaves in such a way that those of the structure sheaf are not the functions as a
module over themselves. -/
theorem exists_sections_not_regular {s : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    (hs : s = groundDGPointOfPoint k) :
    ∃ (Γ : (QCohTensor (points k 2) : SSet.{u + 1}) ⟶ Mod ((dgPoints.algebra (point k)).app _ s))
      (𝒪 : (commutativeAlgebras (qcohProj (points k 2))) _⦋0⦌)
      (Ψ : (QCoh (points k 2) : SSet.{u + 1}) ⟶
        underlying (commutativeModulesOver.proj (qcohProj (points k 2)) 𝒪))
      (A : (commutativeAlgebras (modProj ((dgPoints.algebra (point k)).app _ s))) _⦋0⦌)
      (Φ : (QCoh (points k 2) : SSet.{u + 1}) ⟶
        underlying (commutativeModulesOver.proj (modProj _) A)),
      (∃ D, IsLeftAdjoint (pullback (toPoint (points k 2))) D ∧ D ≫ evaluation (point k) s = Γ) ∧
      IsOperadMap (qcohProj (points k 2)) (modProj _) Γ ∧
      (∀ e, IsCoCartesianEdge (qcohProj _) ((algebraSection _ 𝒪).app _ e)) ∧
      algebraSection _ 𝒪 ≫ Γ = algebraSection _ A ∧ Ψ ≫ moduleForget _ 𝒪 = 𝟙 _ ∧
      Φ ≫ moduleForget _ A ≫ (underlying (modProj _)).ι = (QCoh _).ι ≫ Γ ∧
      ¬ Nonempty (hoObj (Φ.app _ (structureSheaf (points k 2))) ≅ hoObj (regularModule _ A)) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain rfl := hs
  let X := points k 2
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨QCohTensor (point k), qcohProj (point k), isSymmetricMonoidal_qcohProj hm _⟩
  let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨QCohTensor X, qcohProj X, isSymmetricMonoidal_qcohProj hm _⟩
  let M : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨Mod ((dgPoints.algebra (point k)).app _ (groundDGPointOfPoint k)), modProj _,
      isSymmetricMonoidal_modProj (groundSemifree k)⟩
  have hF : IsSymMonFunctor C.proj D.proj (pullback (toPoint X)) := isSymMonFunctor_pullback hm _
  have hP : pullback (pointOf k 1) ≫ C.proj = D.proj := pullback_proj _
  have hFP : pullback (toPoint X) ≫ pullback (pointOf k 1) = 𝟙 C.total := by
    rw [← pullback_comp, pointOf_toPoint, pullback_id]
  have hV : IsSymMonFunctor C.proj M.proj (evaluation (point k) (groundDGPointOfPoint k)) :=
    isSymMonFunctor_evaluation hm _ _
  have := quasicategory_qcoh (point k)
  have := quasicategory_qcoh X
  obtain ⟨G₀, ⟨adj₀⟩⟩ := exists_adjunction_constantSheaves k 2 (h := ‹_›) (h' := ‹_›)
  have := Operators.quasicategory_total C
  have := Operators.quasicategory_total D
  let F : (⟨C.total, inferInstance⟩ : QCat.{u + 1}) ⟶ ⟨D.total, inferInstance⟩ :=
    ObjectProperty.homMk (pullback (toPoint X))
  obtain ⟨G, adj, hadj⟩ := exists_adjunction_isOver (F := F) C.isSymmetricMonoidal
    D.isSymmetricMonoidal hF adj₀
  have := faithful_evaluation_ground k
  obtain ⟨𝒪, A, Φ, h𝒪, hA, hΦ, hreg⟩ := exists_action_through_augmentation hF hP hFP hV hadj
  have := FurtherNotions.trivialFibrations_moduleForget (C := D) (h𝒪 _)
    (Limits.initial.to (QCoh X : SSet.{u + 1})) (.infer_property _)
  have sq : CommSq (Limits.initial.to _) (Limits.initial.to _) (moduleForget D.proj 𝒪) (𝟙 _) :=
    ⟨Limits.initial.hom_ext _ _⟩
  refine ⟨G.hom ≫ evaluation _ _, 𝒪, sq.lift, A, Φ, ⟨G.hom, adj.isLeftAdjoint, rfl⟩,
    isOperadMap_comp (isOperadMap_rightAdjoint hF hadj) hV, h𝒪, hA, sq.fac_right, hΦ, fun h => ?_⟩
  obtain ⟨f, g, hne, hfg⟩ := exists_ne_restrict_eq k
  exact hne (hreg (structureSheaf X) (isUnitVertex_structureSheaf X) h f g hfg)

end AdditionalLemmas
