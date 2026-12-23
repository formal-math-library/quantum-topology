import Canon.Lemmas.ClassicalLanglands.KFlatFamily.DerivedTransport.LeftDerived

/-!
# Pushforward in a family of derived categories is derived direct image

In a family of derived categories of quasi-coherent sheaves a right adjoint of the transport along a
morphism of quasi-compact separated schemes induces the right derived functor of the direct image on
the derived categories of quasi-coherent modules.

## Main results

* `MainEquivalence.DerivedTransport.exists_isRightDerivedFunctor_pushforward`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
  AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.DerivedTransport

variable {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S] {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated S)}
  (h : IsDerivedQCohFamily (quasicompactSeparated S) L q)
  {X Y : (quasicompactSeparated S).FullSubcategory}
  [X.obj.left.IsSeparated] [CompactSpace X.obj.left]
  [Y.obj.left.IsSeparated] [CompactSpace Y.obj.left]
  [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]
  [HasDerivedCategory.{u + 1} (qcProp Y.obj.left).FullSubcategory]

/-- **A right adjoint of transport along a morphism of schemes is the right derived functor of the
direct image.** -/
theorem exists_isRightDerivedFunctor_pushforward {f : Y ⟶ X} [QuasiCompact f.hom.left]
    [QuasiSeparated f.hom.left] {F R hX hY} (hF : _)
    (adj : InfinityCat.Adjunction (C := ⟨_, hX⟩) (D := ⟨_, hY⟩)
      (ObjectProperty.homMk F) (ObjectProperty.homMk R)) :
    have _ : ∃ α : DerivedCategory.Q ⋙ onDerived h F ⟶
        (qcPullback f.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q,
      (onDerived h F).IsLeftDerivedFunctor α (HomologicalComplex.quasiIso _ (.up ℤ)) :=
        exists_isLeftDerivedFunctor_pullback h hF
    ∃ β : (qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
        DerivedCategory.Q ⋙ onDerived h R,
      (onDerived h R).IsRightDerivedFunctor β (HomologicalComplex.quasiIso _ (.up ℤ)) := by
  intro _
  obtain ⟨α, hα⟩ := exists_isLeftDerivedFunctor_pullback h hF
  obtain ⟨n, U, hU, hc⟩ := exists_finite_affine_cover X.obj.left
  let hV (i : ULift.{u} (Fin n)) : IsAffineOpen (U i.down) := hU i.down
  have hcov : ⨆ i : ULift.{u} (Fin n), U i.down = ⊤ := Equiv.ulift.iSup_comp.trans hc
  obtain ⟨m, V, hV', hc'⟩ := exists_finite_affine_cover Y.obj.left
  have := quasiCompact_finsetInf_ι V hV'
  have hVf := isAffineOpen_finsetInf_inf_preimage V f.hom.left hV'
  have h₁ := isLeftDerivedFunctor_derivedPullback f.hom.left hV hcov
  have h₂ := isRightDerivedFunctor_derivedPushforward f.hom.left V hVf hc'
  let i : onDerived h F ≅ derivedPullback f.hom.left hV hcov :=
    Functor.leftDerivedUnique _ _ α (derivedPullbackCounit f.hom.left hV hcov)
      (HomologicalComplex.quasiIso _ (.up ℤ))
  let a : onDerived h F ⊣ onDerived h R := (h.homotopyEquivalence X).symm.toAdjunction.comp
    (adj.homotopyCategoryAdjunction.comp (h.homotopyEquivalence Y).toAdjunction)
  let j : derivedPushforward f.hom.left V hVf ≅ onDerived h R :=
    ((derivedPullbackPushforwardAdjunction f.hom.left hV hcov V hVf hc').ofNatIsoLeft
      i.symm).rightAdjointUniq a
  exact ⟨derivedPushforwardUnit f.hom.left V hVf ≫ Functor.whiskerLeft _ j.hom,
    (Functor.isRightDerivedFunctor_iff_of_iso _ _ _ j rfl).1 h₂⟩

end MainEquivalence.DerivedTransport
