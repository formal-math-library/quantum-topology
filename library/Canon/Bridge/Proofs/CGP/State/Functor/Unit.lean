/-
The vector of the unit in the two parts of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Graded
import Canon.Bridge.Proofs.CGP.State.RelabelProduct
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.UnitValue

/-!
# The unit through a translation

The disjoint union of an identity cylinder of the empty surface and a unit ball goes, under the
degree isomorphism, to the class of the image of the ball, carried by the cobordism of the
sphere and read beside the empty surface.  So if that image has `β` times the class of a ball of
the other part of the library, the unit vector goes to `β` times the unit of the other part of the library.

## Main results

* `CGP.IsMonoidalTranslation.totalEquiv_unit`: the image of the unit vector.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {A A' B T U : DecoratedSurface r}

/-- Relabelling commutes with entering from another surface without points. -/
theorem isDiffeomorphic_relabel_changeEmptyIn [IsEmpty A.surface.carrier]
    [IsEmpty B.surface.carrier] (M : DecoratedCobordism A T) (L : Relabelling T U) :
    ((M.changeEmptyIn (B := B)).relabel L).IsDiffeomorphic (M.relabel L).changeEmptyIn := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, isEmptyElim, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _, ?_, fun _ ↦ rfl, ?_⟩
  · rintro p (⟨x, -, -⟩ | hp)
    exacts [isEmptyElim x, Or.inr hp]
  · exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_map _ _ _ _ _).symm)

/-- Entering from another surface without points forgets a relabelling of the one left. -/
theorem isDiffeomorphic_relabelIn_changeEmptyIn_changeEmptyIn [IsEmpty A.surface.carrier]
    [IsEmpty A'.surface.carrier] [IsEmpty B.surface.carrier] (M : DecoratedCobordism A T)
    (L : Relabelling A' A) :
    ((M.relabelIn L).changeEmptyIn (B := B)).IsDiffeomorphic M.changeEmptyIn := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, isEmptyElim, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _, ?_, fun _ ↦ rfl, ?_⟩
  · rintro p (⟨x, -, -⟩ | hp)
    exacts [isEmptyElim x, Or.inr hp]
  · exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      (RelativeCohomologyOne.map_map _ _ _ _ _).symm

/-- Entering twice from surfaces without points is entering from the last. -/
theorem isDiffeomorphic_changeEmptyIn_changeEmptyIn [IsEmpty A.surface.carrier]
    [IsEmpty A'.surface.carrier] [IsEmpty B.surface.carrier] (M : DecoratedCobordism A T) :
    ((M.changeEmptyIn (B := A')).changeEmptyIn (B := B)).IsDiffeomorphic M.changeEmptyIn := by
  refine ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, isEmptyElim, fun _ ↦ rfl,
    M.graph.isCarriedBy_id, ContinuousMap.id _, ?_, fun _ ↦ rfl, ?_⟩
  · rintro p (⟨x, -, -⟩ | hp)
    exacts [isEmptyElim x, Or.inr hp]
  · exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      (RelativeCohomologyOne.map_map _ _ _ _ _).symm

end Canon.DecoratedCobordism

namespace CGP.IsMonoidalTranslation

open Canon.DecoratedCobordism (IsComposite isDiffeomorphic_refl)

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther} {P : Canon.StatePairing r}
  (hF : IsMonoidalTranslation F) (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
  {J : ∀ k : ℤ, Canon.DecoratedCobordism (sphere r k).toOther
    (Canon.DecoratedSurface.gradingSphere r (-k))}
  (hJ : ∀ (k : ℤ) (B : Canon.DecoratedSurface r),
    ∃ g : Canon.decoratedStateSpace P (B.disjointUnion (sphere r k).toOther) ≃ₗ[ℂ]
        Canon.decoratedStateSpace P
          (B.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-k))),
      Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum (J k)) g.toLinearMap)

include hF in
/-- The state of the union of an identity cylinder of the empty surface and a filling, read
through the relabelling of the union. -/
theorem isDiffeomorphic_state_union {S : DecoratedSurface r}
    {I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    (hI : I.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞))
    {B : DecoratedCobordism (DecoratedSurface.empty r) S}
    {X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum S)}
    (hX : I.IsDisjointUnion B X)
    [IsEmpty ((DecoratedSurface.empty r).toOther.disjointUnion
      (DecoratedSurface.empty r).toOther).surface.carrier] :
    ((Translation.state F X).relabel ((DecoratedSurface.empty r).toOtherSum S)).IsDiffeomorphic
      (((DecoratedSurface.empty r).toOther.identityCylinder.disjointSum (F B)).changeEmptyIn
        (B := Canon.DecoratedSurface.empty r)) :=
  (Canon.DecoratedCobordism.isDiffeomorphic_relabel_changeEmptyIn _ _).trans
    (((hF.union hX).trans (((hF.identity hI).disjointSum
      (isDiffeomorphic_refl (F B))).relabelIn _)).changeEmptyIn.trans
      (Canon.DecoratedCobordism.isDiffeomorphic_relabelIn_changeEmptyIn_changeEmptyIn _ _))

omit [NeZero r] in
/-- An empty identity cylinder beside a composite out of a surface without points, entered from
the empty surface. -/
theorem isComposite_empty_beside {E S G : Canon.DecoratedSurface r} [IsEmpty E.surface.carrier]
    [IsEmpty (E.disjointUnion E).surface.carrier]
    {W : Canon.DecoratedCobordism E S} {K : Canon.DecoratedCobordism S G}
    {C₀ : Canon.DecoratedCobordism E G} (h : IsComposite W K C₀) :
    IsComposite ((E.identityCylinder.disjointSum W).changeEmptyIn
        (B := Canon.DecoratedSurface.empty r))
      (E.identityCylinder.disjointSum K)
      ((C₀.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel
        (Canon.DecoratedSurface.Relabelling.ofEmptyLeft E G)) :=
  have : IsEmpty E.identityCylinder.Carrier := Prod.isEmpty_left
  ((Canon.DecoratedCobordism.isComposite_identityCylinder E.identityCylinder).disjointUnion h
    (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _)
    (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _)
    (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _)).changeEmptyIn.of_isDiffeomorphic
    (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
    (((Canon.DecoratedCobordism.isDisjointUnion_emptyLeft C₀ E.identityCylinder
        rfl).isDiffeomorphic_disjointSum.symm.changeEmptyIn).trans
      ((Canon.DecoratedCobordism.isDiffeomorphic_changeEmptyIn_changeEmptyIn _).trans
        (Canon.DecoratedCobordism.isDiffeomorphic_relabel_changeEmptyIn C₀ _).symm))

omit [NeZero r] in
/-- The unit of the other part of the library, carried by a relabelling of the empty surface, is the class of
any ball beside the surface. -/
theorem map_unit_eq {E : Canon.DecoratedSurface r} [IsEmpty E.surface.carrier]
    (Z : Canon.DecoratedSurface.Relabelling (Canon.DecoratedSurface.empty r) E)
    {u : ℂ →ₗ[ℂ] Canon.gradedStateSpace P (Canon.DecoratedSurface.empty r)}
    (hu : Canon.IsUnitMap P u)
    {B' : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      (Canon.DecoratedSurface.gradingSphere r (-0))} (hB' : B'.IsUnitBall) {Φ}
    (hΦ : Canon.IsGradedStateSpaceMap P
      ((Canon.DecoratedSurface.empty r).identityCylinder.relabel Z) Φ) :
    Φ (u 1) = DirectSum.lof ℂ ℤ (fun i => Canon.decoratedStateSpace P (E.disjointUnion
      (Canon.DecoratedSurface.gradingSphere r (-i)))) 0 (Canon.universalSpace.vector (P _)
        (B'.relabel (Canon.DecoratedSurface.Relabelling.ofEmptyLeft E
          (Canon.DecoratedSurface.gradingSphere r (-0))))) := by
  have : IsEmpty (Canon.DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (Canon.ClosedOrientedManifold.empty 2).carrier)
  let G := Canon.DecoratedSurface.gradingSphere r (-0)
  let T := Canon.DecoratedSurface.Relabelling.refl G
  obtain ⟨Y, hY⟩ := hu.1
  let L := Canon.DecoratedSurface.Relabelling.emptySum G (Canon.DecoratedSurface.empty r)
    (Canon.leftUnitor _).symm (Canon.isOrientationPreserving_leftUnitor _).symm_diffeomorph
    fun _ ↦ rfl
  have hYB : Y.IsDiffeomorphic (B'.relabel L) := by
    obtain ⟨B₁, C₁, hB₁, hC₁, hcomp⟩ := hY
    exact (hcomp.of_isDiffeomorphic
      ((Canon.DecoratedCobordism.IsUnitBall.isDiffeomorphic_ballArc hB₁).symm.trans
        (Canon.DecoratedCobordism.IsUnitBall.isDiffeomorphic_ballArc hB'))
      (hC₁.isDiffeomorphic ((Canon.DecoratedSurface.isIdentity_identityCylinder G).relabel L))
      (isDiffeomorphic_refl Y)).isDiffeomorphic
        (Canon.DecoratedCobordism.isComposite_relabel_identityCylinder B' L)
  obtain ⟨I', K, f, hI', hK, hf, hΦf⟩ := hΦ 0
  have hK' : K.IsDiffeomorphic (((Canon.DecoratedSurface.empty r).disjointUnion
      G).identityCylinder.relabel (Z.sum T)) :=
    hK.isDiffeomorphic_disjointSum.trans
      (((isDiffeomorphic_refl _).disjointSum
        ((hI'.isDiffeomorphic (Canon.DecoratedSurface.isIdentity_identityCylinder G)).trans
          (Canon.DecoratedCobordism.isDiffeomorphic_relabel_of_eq _ T fun _ => rfl).symm)).trans
        ((Canon.DecoratedCobordism.isDiffeomorphic_disjointSum_relabel _ Z _ T).trans
          ((Canon.DecoratedSurface.isDisjointUnion_identityCylinder
            (Canon.DecoratedSurface.empty r) G).isDiffeomorphic_disjointSum.symm.relabel _)))
  have hYZ : (Y.relabel (Z.sum T)).IsDiffeomorphic
      (B'.relabel (Canon.DecoratedSurface.Relabelling.ofEmptyLeft E G)) :=
    ((hYB.relabel _).trans (Canon.DecoratedCobordism.isDiffeomorphic_relabel_relabel _ _ _)).trans
      (Canon.DecoratedCobordism.isDiffeomorphic_relabel_congr _ fun _ => rfl)
  rw [hu.2 Y hY, hΦf, (hf Y).2 _ ((Canon.DecoratedCobordism.isComposite_relabel_identityCylinder Y
    (Z.sum T)).of_isDiffeomorphic (isDiffeomorphic_refl _) hK'.symm hYZ)]

/-- **The unit through a translation.**  If the image of the unit ball, carried by the cobordism
of the sphere, has `β` times the class of a ball of the other part of the library, then the vector of the
unit goes to `β` times the unit of the other part of the library, read through the relabelling of the empty
surface. -/
theorem totalEquiv_unit {u : ℂ →ₗ[ℂ] Canon.gradedStateSpace P (Canon.DecoratedSurface.empty r)}
    (hu : Canon.IsUnitMap P u)
    {I : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}
    (hI : I.IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) (DecoratedSurface.empty r).surface.carrier ∞))
    {B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}
    {X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((DecoratedSurface.empty r).sum (sphere r 0))}
    (hX : I.IsDisjointUnion B X)
    {C B' : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      (Canon.DecoratedSurface.gradingSphere r (-0))}
    (hC : IsComposite (Translation.state F B) (J 0) C) (hB' : B'.IsUnitBall) {β : ℂ}
    (hβ : Canon.universalSpace.vector (P (Canon.DecoratedSurface.gradingSphere r (-0))) C =
      β • Canon.universalSpace.vector (P (Canon.DecoratedSurface.gradingSphere r (-0))) B')
    {Φ} (hΦ : Canon.IsGradedStateSpaceMap P
      ((Canon.DecoratedSurface.empty r).identityCylinder.relabel
        (DecoratedSurface.empty r).toOtherEmpty.symm) Φ) :
    hF.totalEquiv hP hr hJ (DecoratedSurface.empty r)
        (DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r ((DecoratedSurface.empty r).sum
          (sphere r (-m)))) 0 (StateSpace.of X)) = β • Φ (u 1) := by
  have hZ := Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr
  have : IsEmpty (Canon.DecoratedSurface.empty r).surface.carrier :=
    inferInstanceAs (IsEmpty (Canon.ClosedOrientedManifold.empty 2).carrier)
  have : IsEmpty ((DecoratedSurface.empty r).toOther.disjointUnion
      (DecoratedSurface.empty r).toOther).surface.carrier :=
    inferInstanceAs (IsEmpty ((DecoratedSurface.empty r).toOther.surface.carrier ⊕
      (DecoratedSurface.empty r).toOther.surface.carrier))
  let Λ := Canon.DecoratedSurface.Relabelling.ofEmptyLeft (DecoratedSurface.empty r).toOther
    (Canon.DecoratedSurface.gradingSphere r (-0))
  obtain ⟨C₀, hC₀⟩ := Canon.DecoratedCobordism.exists_isComposite (F B) (J 0)
  have hX' := (isComposite_empty_beside hC₀).of_isDiffeomorphic
    (hF.isDiffeomorphic_state_union hI hX).symm (isDiffeomorphic_refl _)
    ((hC₀.changeEmptyIn.isDiffeomorphic hC).relabel Λ)
  obtain ⟨g, -, hg⟩ := hP.exists_isStateSpaceMap_relabel_equiv hr Λ
  have h : hF.degreeEquiv hP hr hJ (DecoratedSurface.empty r) 0 (StateSpace.of X) =
      β • Canon.universalSpace.vector (P ((DecoratedSurface.empty r).toOther.disjointUnion
        (Canon.DecoratedSurface.gradingSphere r (-0)))) (B'.relabel Λ) := by
    refine (hF.degreeEquiv_mk hP hr hJ (S := DecoratedSurface.empty r) (m := 0) X
      (X := C.relabel Λ) hX').trans ?_
    rw [← hg B', ← map_smul, ← hβ]
    exact (hg C).symm
  refine ((hF.totalEquiv_lof hP hr hJ 0 _).trans (congrArg _ h)).trans ?_
  rw [map_smul]
  exact congrArg (β • ·) (map_unit_eq _ hu hB' hΦ).symm

end CGP.IsMonoidalTranslation

end
