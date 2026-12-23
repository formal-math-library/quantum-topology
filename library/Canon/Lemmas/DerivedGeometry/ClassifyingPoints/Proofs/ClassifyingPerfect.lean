import Canon.DerivedGeometry.AmpleQuotient
import Canon.DerivedGeometry.PerfectArtinStack
import Canon.DerivedGeometry.PerfectStack.Proofs
import Canon.Lemmas.DerivedGeometry.AffineOpens
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.DerivedGeometry.PointStack
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.StructureSheafLineBundle
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex
import Canon.Lemmas.InfinityCat.UnitVertexMap

/-!
# The classifying stack of a smooth affine algebraic group is a perfect Artin stack

Every classifying stack `pt/G` is the quotient of the point, linearised by the structure sheaf, so
it is perfect as schemes and their quotient stacks are, and it is an Artin stack.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Corollary 3.22.

## Main results

* `DerivedGeometry.isAmpleQuotientStack_of_isClassifyingStack`: the presentation.
* `DerivedGeometry.isPerfectArtinStack_of_isClassifyingStack`: the theorem.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

attribute [local instance] DivisionRing.toRatAlgebra

namespace Prestack

variable {k : Type u} [CommRing k]

/-- The point is covered by one affine, the ground ring being the initial animated algebra. -/
theorem hasFiniteAffineOpenCover_point_of_isStronglyInitial {A : (animatedAlgebras k) _⦋0⦌}
    (hA : IsStronglyInitial A) :
    HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (point k).proj :=
  ⟨1, fun _ => Set.univ, fun _ => ⟨fun _ => ⟨⊤, fun _ _ =>
      ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩,
    ⟨⟨A, fun _ => trivial⟩, hA.fullSubcomplex (P := Set.univ) _⟩⟩, fun _ _ => ⟨0, trivial⟩⟩

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The classical truncation of the point is affine, corepresented by the ground ring. -/
theorem isAffineSubprestack_univ_classicalDGPoints_point :
    IsAffineSubprestack (X := (classicalDGPoints (point k) : SSet.{u + 1})) Set.univ := by
  have h : IsStronglyInitial (ZeroOnPoint.groundDGPointOfPoint k) :=
    (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point _).1
      (isStronglyInitial_groundSemifree k)
  refine ⟨_, (h.fullSubcomplex (P := {y | ∀ i : ℤ, i ≠ 0 → (DGModule.self (algebraOf
      ((dgPoints.algebra (point k)).app _ y)).1.obj).HomologyVanishes i})
    ((vertex_mem_fullSubcomplex_iff _).2 fun i hi x hx => ?_)).fullSubcomplex (P := Set.univ)
      ((vertex_mem_fullSubcomplex_iff _).2 trivial)⟩
  rw [show x = 0 from eq_zero_of_mem_groundDeg k hi hx.1]
  exact zero_mem _

/-- On an affine classical truncation the structure sheaf is ample: its unit section is an
isomorphism everywhere. -/
theorem isAmpleOnClassicalPoints_structureSheaf_of_isAffine (Y : Prestack k)
    (h : IsAffineSubprestack (X := (classicalDGPoints Y : SSet.{u + 1})) Set.univ) :
    IsAmpleOnClassicalPoints Y (structureSheaf Y) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hm := isCoCartesianFibration_moduleFamilyProj k
  have hu := (isUnitVertex_structureSheaf Y).map (F := classicalRestriction Y)
    ⟨coCartesianSectionsRestrict_proj _ _ _,
      fun e he => isCoCartesianEdge_coCartesianSectionsRestrict hm e he⟩
  have hpow := hu.isTensorOf_const hm.isCoCartesianFibration_familiesProj 1
  obtain ⟨e, he, hc, h0⟩ := hu
  have hev : ∀ y : (classicalDGPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsCoCartesianEdge (moduleFamilyProj k) ((coCartesianSectionsEval (moduleFamilyProj k)
        ((classicalDGPoints Y).ι ▷ NFin.{u + 1} ≫ dgPoints.algebra Y ▷ NFin.{u + 1}) y).app _ e) :=
    fun y => (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
      (congrArg (fun z => (familiesMap (moduleFamilyProj k) _).app _ (z, e))
        (InfinityCat.const_app_one y e))).mpr ((hm.isCoCartesianEdge_familiesProj_iff e).1 hc y)
  exact ⟨isLineBundle_structureSheaf Y, 1, fun _ => 1, fun _ => e,
    fun _ => ⟨one_pos, h0.symm ▸ hpow, he⟩,
    fun _ => (congrArg IsAffineSubprestack (Set.eq_univ_of_forall hev)).mpr h,
    fun y _ => ⟨0, hev y⟩⟩

end Prestack

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **A classifying stack is the quotient of the point with an ample linearisation.** -/
theorem isAmpleQuotientStack_of_isClassifyingStack [Algebra.FiniteType k H]
    (hη : IsClassifyingStack k H η) : Prestack.IsAmpleQuotientStack k H (Prestack.point k) Z := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.obj.hom := Z.property.innerFibration
  have : Quasicategory Z.obj.left := quasicategory_of_innerFibration Z.obj.hom
  let b := η.left.app _ (trivialTorsor k H)
  let F := basePointFibre (𝟙 Z.obj) b
  have hb : SSet.const b ≫ Z.obj.hom =
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) : Δ[0] ⟶ animatedAlgebras k) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl))))
  have hF : SSet.trivialFibrations F.hom := by
    have hw : F.hom = ((pointFibreProduct (𝟙 Z.obj.left) b).ι ≫ snd _ _) ≫
        altSlice.postcomp Z.obj.hom hb ≫ altSlice.forget _ := by
      rw [altSlice.postcomp_forget]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.obj.hom)
        ((Category.comp_id _).symm.trans (isPullback_fibreProduct _ _).w))).trans
          (Category.assoc _ _ _)
    rw [hw]
    exact trivialFibrations_comp
      (trivialFibrations_of_isPullback (isPullback_fibreProduct (𝟙 Z.obj.left) _)
        (trivialFibrations_of_isIso _))
      (trivialFibrations_comp (altSlice.trivialFibrations_postcomp_vertex Z.property b hb)
        (HomInitial.trivialFibrations_forget
          (isStronglyInitial_ofAlgebraFunctor_ground k).isHomInitial))
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations hF
  have : Quasicategory F.left := quasicategory_of_trivialFibrations hF
  let e : (Prestack.point k).obj ⟶ F := Over.homMk s hs
  let q : Prestack.point k ⟶ Z := ObjectProperty.homMk (e ≫ basePointFibre.fst (𝟙 Z.obj) b)
  refine ⟨inferInstance, q, ⟨hη.2.1, Z, η, 𝟙 _, e, hη, isEquivalence_section_of_rlp hF hs, rfl⟩,
    Prestack.structureSheaf Z, Prestack.isLineBundle_structureSheaf Z, ?_⟩
  rw [show (Prestack.underlyingPullback q).app _ (Prestack.structureSheaf Z) = _ from
    Subtype.ext (Prestack.pullback_structureSheaf q)]
  exact Prestack.isAmpleOnClassicalPoints_structureSheaf_of_isAffine _
    Prestack.isAffineSubprestack_univ_classicalDGPoints_point

/-- **The classifying stack of a smooth affine group is a perfect Artin stack.** -/
theorem isPerfectArtinStack_of_isClassifyingStack [Algebra.Smooth k H]
    (hη : IsClassifyingStack k H η) : Prestack.IsPerfectArtinStack Z :=
  have h := (Prestack.schemes_and_quotient_stacks_are_perfect_proved k).2 H (Prestack.point k) Z
    ⟨Prestack.point.isDerivedStack k, Prestack.hasFiniteAffineOpenCover_point_of_isStronglyInitial
      (isStronglyInitial_ofAlgebraFunctor_ground k)⟩
    (isAmpleQuotientStack_of_isClassifyingStack hη)
  ⟨isArtinStack_of_isClassifyingStack hη, h.2.1, h.2.2.1⟩

end DerivedGeometry

end
