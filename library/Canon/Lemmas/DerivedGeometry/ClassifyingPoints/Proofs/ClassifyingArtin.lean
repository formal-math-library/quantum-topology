import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.AffineDescent.EffectiveDescent
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientDiagonal
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothCoverDescent
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteAlgebras
import Canon.Lemmas.DerivedGeometry.UnitLocusQuotient

/-!
# The classifying stack of a smooth affine group is an Artin stack

The classifying stack `pt/G` of a smooth affine group `G = Spec H` over a field of characteristic
zero has affine diagonal, being the quotient of a point, and the trivial torsor is a smooth atlas:
its self-intersection is `G`, and every point is under it after an étale covering.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* I, 2.4.

## Main results

* `DerivedGeometry.hasAffineDiagonal_of_trivialFibrations`: prestacks equivalent to the base.
* `DerivedGeometry.hasAffineDiagonal_of_isClassifyingStack`: affine diagonal.
* `DerivedGeometry.isSmoothPoint_trivialTorsor`: the trivial torsor is a smooth point.
* `DerivedGeometry.isArtinStack_of_isClassifyingStack`: the theorem.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open InfinityCat.LeftLocalization InfinityCat.mappingFibration
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

/-- A prestack equivalent to its base has affine diagonal. -/
theorem hasAffineDiagonal_of_trivialFibrations {Y B : SSet.{u}} [Quasicategory B] {q : Y ⟶ B}
    (hq : SSet.trivialFibrations q) : HasAffineDiagonal q := by
  have hl : leftFibrations q := leftFibrations_of_trivialFibrations hq
  have := quasicategory_of_leftFibrations hl
  have := quasicategory_of_leftFibrations (leftFibrations_diagonalObj hl)
  refine (hasAffineDiagonal_iff hl).2 (isAffineMorphism_of_isEquivalence ?_)
  exact isEquivalence_section_of_rlp
    (trivialFibrations_of_isPullback (IsPullback.of_hasPullback q q) hq) (pullback.diagonal_snd q)

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

section

variable [Algebra.FiniteType k H]

/-- The trivial torsor is an affine map to the classifying stack. -/
theorem isAffineMorphism_forget_trivialTorsor' (hη : IsClassifyingStack k H η) :
    IsAffineMorphism (altSlice.forget
      (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ Z.obj.left)) :=
  isAffineMorphism_forget_trivialTorsor_of_finiteType
    (fun p r => AffineDescent.exists_isStronglyInitial_of_etale (isEquivalence_toAnimated k) p r)
    Z η hη

/-- **A classifying stack has affine diagonal**: it is the quotient of a point. -/
theorem hasAffineDiagonal_of_isClassifyingStack (hη : IsClassifyingStack k H η) :
    HasAffineDiagonal Z.proj := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Z.obj.hom := Z.property.innerFibration
  have : Quasicategory Z.obj.left := quasicategory_of_innerFibration Z.obj.hom
  let b := η.left.app _ (trivialTorsor k H)
  let X : Prestack k := ⟨basePointFibre (𝟙 Z.obj) b, UnitLocusQuotient.leftFibrations_fibre _ _⟩
  have hb : SSet.const b ≫ Z.obj.hom =
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (CommAlgCat.of k k))) : Δ[0] ⟶ animatedAlgebras k) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
        (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl))))
  have hX : SSet.trivialFibrations X.proj := by
    have hw : X.proj = ((pointFibreProduct (𝟙 Z.obj.left) b).ι ≫
        CartesianMonoidalCategory.snd _ _) ≫ altSlice.postcomp Z.obj.hom hb ≫
          altSlice.forget _ := by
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
  have : InnerFibration X.obj.hom := X.property.innerFibration
  have : Quasicategory X.obj.left := quasicategory_of_innerFibration X.obj.hom
  let q : X ⟶ Z := ObjectProperty.homMk (basePointFibre.fst (𝟙 Z.obj) b)
  have hq : IsQuotientStack k H q :=
    ⟨hη.2.1, Z, η, 𝟙 _, 𝟙 _, hη, isEquivalence_of_isIso_map (𝟙 _), Category.id_comp _⟩
  exact hq.hasAffineDiagonal
    (fun BG η' hη' => isAffineMorphism_forget_trivialTorsor' hη')
    (fun p r => AffineDescent.exists_isStronglyInitial_of_etale hT p r)
    (hasAffineDiagonal_of_trivialFibrations hX)

end

open Prestack (isSmooth_δ_one)

/-- The arrows out of the trivial torsor meet each other in a smooth affine over it. -/
theorem isAffineMorphismWith_fst_torsorIntersection [Algebra.Smooth k H]
    (hη : IsClassifyingStack k H η) :
    IsAffineMorphismWith (sliceEnd (torsorVertex H η) ≫ Z.obj.hom)
      {e | animatedAlgebras.IsSmooth e}
      (pullback.fst (sliceEnd (torsorVertex H η)) (sliceEnd (torsorVertex H η))) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations Z.obj.hom := Z.property
  have := hW.innerFibration
  have : Quasicategory Z.obj.left := quasicategory_of_innerFibration Z.obj.hom
  let v := torsorVertex H η
  let r := sliceEnd v ≫ Z.obj.hom
  have hσ : leftFibrations (sliceEnd v) := leftFibrations_sliceEnd v
  have hr : leftFibrations r := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hW
  obtain ⟨w, hw, hwH⟩ := exists_isStronglyInitial_torsorIntersection η hW
    (isInitialOver_torsorArrows_of_finiteType hη _)
  have hid := isStronglyInitial_identityArrow v
  obtain ⟨α⟩ := hid.nonempty_edge ((pullback.fst (sliceEnd v) (sliceEnd v)).app _ w)
  refine isAffineMorphismWith_of_isSmooth hT hr
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) _ _ hσ) hid hw α ?_
  -- the map is that of `k → k ⊗ H`
  have h₀ : r.app _ (identityArrow v) = discreteVertex (CommAlgCat.of k k) := by
    refine (congrArg (Z.obj.hom.app _) (sliceEnd_identityArrow v)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have h₁ : r.app _ ((pullback.fst (sliceEnd v) (sliceEnd v)).app _ w) =
      discreteVertex (CommAlgCat.of k (k ⊗[k] H)) := by
    refine Eq.trans ?_ hwH
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition_assoc (f := sliceEnd v) (g := sliceEnd v) Z.obj.hom) (op ⦋0⦌)) w
  let φ : CommAlgCat.of k k ⟶ CommAlgCat.of k (k ⊗[k] H) :=
    CommAlgCat.ofHom (Algebra.ofId k (k ⊗[k] H))
  have hφ : φ.hom.toRingHom.Smooth :=
    RingHom.smooth_algebraMap.2 (inferInstanceAs (Algebra.Smooth k (k ⊗[k] H)))
  have hk : IsStronglyInitial (discreteVertex (CommAlgCat.of k k)) :=
    Eq.mpr (congrArg IsStronglyInitial (congrArg
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
      (isStronglyInitial_ofAlgebraFunctor_ground k)
  have hd := isSmooth_discreteEdge hφ
  have hi := animatedAlgebras.isSmooth_of_isInvertibleEdge _
    (isInvertibleEdge_id (discreteVertex (CommAlgCat.of k (k ⊗[k] H))))
  let D := (α.map r).ofEq h₀ h₁
  have hD : D.edge = r.app (op ⦋1⦌) α.edge := rfl
  obtain ⟨t⟩ := hk.nonempty_compStruct (discreteEdge φ) (SSet.Edge.id _) D
  have h : animatedAlgebras.IsSmooth D.edge := animatedAlgebras.IsSmooth.comp t hd hi
  rw [hD] at h
  exact h

/-- **The trivial torsor is a smooth point of the classifying stack.** -/
theorem isSmoothPoint_trivialTorsor [Algebra.Smooth k H] (hη : IsClassifyingStack k H η) :
    Prestack.IsSmoothPoint Z (η.left.app _ (trivialTorsor k H)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := animatedAlgebras.quasicategory k
  have hW : leftFibrations Z.obj.hom := Z.property
  have := hW.innerFibration
  have : Quasicategory Z.obj.left := quasicategory_of_innerFibration Z.obj.hom
  let v := torsorVertex H η
  let σ := sliceEnd v
  have hσ : leftFibrations σ := leftFibrations_sliceEnd v
  have := hσ.innerFibration
  have : Quasicategory (slice v) := quasicategory_of_innerFibration σ
  have hr : leftFibrations (σ ≫ Z.obj.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hW
  have hid := isStronglyInitial_identityArrow v
  have hiv := sliceEnd_identityArrow v
  obtain ⟨s₀, hs₀, hs₀v⟩ := exists_slice_vertex v
  have hσa : IsAffineMorphism σ := by
    have h : IsAffineMorphismWith Z.obj.hom Set.univ
        (altSlice.forget (SSet.const v : Δ[0] ⟶ Z.obj.left)) := by
      have ha := isAffineMorphism_forget_trivialTorsor' hη
      have hf : leftFibrations (altSlice.forget (SSet.const v : Δ[0] ⟶ Z.obj.left)) :=
        altSlice.leftFibrations_forget _
      have hfZ := MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hf hW
      refine ⟨animatedAlgebras.quasicategory k, hW, ?_, ?_⟩
      · first
          | exact ha
          | exact hfZ
          | exact hf
      · first
          | (intros; exact Set.mem_univ _)
          | exact (fun y => let ⟨c, hc⟩ := ha y; ⟨c, hc, Set.mem_univ _⟩)
          | exact (fun y => let ⟨c, hc⟩ := isAffineMorphism_iff_forall_underObjects.1 ha y
                            ⟨c, hc, Set.mem_univ _⟩)
          | exact ⟨ha, by intros; exact Set.mem_univ _⟩
    have h' := IsAffineMorphismWith.of_isStronglyInitial (fun _ _ _ => Set.mem_univ _)
      (fun _ _ => Set.mem_univ _) hW h (altSlice.leftFibrations_forget _) hσ hs₀ hid
      (hiv.trans hs₀v.symm)
    first
      | exact h'.3
      | exact (fun y => let ⟨c, hc, _⟩ := h'.4 y; ⟨c, hc⟩)
      | exact isAffineMorphism_iff_forall_underObjects.2
          (fun y => let ⟨c, hc, _⟩ := h'.4 y; ⟨c, hc⟩)
      | exact h'.4.1
      | exact h'.isAffineMorphism
  refine IsAffineMorphismWith.of_isStronglyInitial isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hW
    (isAffineMorphismWith_of_locally_smooth hT hW hσ hσa fun y => ?_) hσ
    (altSlice.leftFibrations_forget _) hid hs₀ (hs₀v.trans hiv.symm)
  obtain ⟨y', e, he, ⟨d⟩⟩ := exists_covering_edge_trivialTorsor hT hη y
  obtain ⟨p, _, hp, -⟩ :=
    SSet.leftFibrations.exists_edge_lift (q := σ) hσ (identityArrow v) (d.ofEq hiv.symm rfl)
  let π := altSlice.forget (SSet.const p : Δ[0] ⟶ slice v)
  obtain ⟨s, hs, hsp⟩ := exists_slice_vertex p
  have hP : leftFibrations (pullback.fst σ σ) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) σ σ hσ
  have := hP.innerFibration
  have : Quasicategory (pullback σ σ) := quasicategory_of_innerFibration (pullback.fst σ σ)
  obtain ⟨v', i, hv', hi⟩ := (isAffineMorphismWith_fst_torsorIntersection hη).exists_edge_pullback
    isSmooth_δ_one animatedAlgebras.isSmooth_of_isInvertibleEdge hr
    (altSlice.leftFibrations_forget (SSet.const p : Δ[0] ⟶ slice v)) hs
  let n := (pullbackRightPullbackFstIso σ σ π).hom
  have hn : (pullback.fst π (pullback.fst σ σ)).app _ v' =
      (pullback.fst (π ≫ σ) σ).app _ (n.app _ v') := by
    rw [show (pullback.fst (π ≫ σ) σ).app _ (n.app _ v') =
      (n ≫ pullback.fst (π ≫ σ) σ).app _ v' from rfl, pullbackRightPullbackFstIso_hom_fst]
  refine ⟨y', e, he, _, π ≫ σ, s,
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (altSlice.leftFibrations_forget _) hσ, hs, (congrArg (σ.app _) hsp).trans hp,
    n.app _ v', i.ofEq rfl hn, (isStronglyInitial_app_iff_of_isIso n _).2 hv', ?_⟩
  exact hi

/-- **The classifying stack of a smooth affine group is an Artin stack**, with the trivial torsor
as atlas. -/
theorem isArtinStack_of_isClassifyingStack [Algebra.Smooth k H] (hη : IsClassifyingStack k H η) :
    Prestack.IsArtinStack Z := by
  refine ⟨hη.2.1, hasAffineDiagonal_of_isClassifyingStack hη, PUnit.{u + 2}, inferInstance,
    fun _ => η.left.app _ (trivialTorsor k H),
    fun _ => isSmoothPoint_trivialTorsor hη, fun y P => ?_⟩
  obtain ⟨y', e, he, ⟨d⟩⟩ := exists_covering_edge_trivialTorsor (isEquivalence_toAnimated k) hη y
  refine ⟨PUnit.unit, y', e, d, ?_⟩
  have h := ((animatedAlgebras.homEquiv_map_piZero_iff (P := fun f => f.FaithfullyFlat)
    RingHom.FaithfullyFlat.respectsIso (e.map Z.proj)).2 he.2.2)
  exact ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective).1 h).2 P

end DerivedGeometry

end
