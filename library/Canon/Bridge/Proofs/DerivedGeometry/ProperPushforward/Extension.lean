import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.IndExtension
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.RightExactPrecomposition
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Extension of pushforward to ind-coherent sheaves

Let pullback of quasi-coherent sheaves along `f` have a right adjoint that keeps coherent sheaves
coherent.  Between stable infinity-categories this right adjoint is right exact, so its restriction
to coherent sheaves is right exact, the inclusion of these being exact and fully faithful.  So every
extension of the restriction to the Ind-completions that preserves filtered colimits has a right
adjoint preserving all small colimits (Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*
I.4, 5.1; Lurie, *Higher topos theory*, Propositions 5.3.5.10 and 5.5.1.9).

## Main results

* `DerivedGeometry.Prestack.exists_coherentRestriction`: the restriction to coherent sheaves.
* `DerivedGeometry.Prestack.exists_cocontinuous_rightAdjoint`: the right adjoint of an extension.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace InfinityCat

/-- A right adjoint between stable infinity-categories is right exact. -/
theorem Adjunction.isRightExact_of_isStableCategory {C D : SSet.QCat.{u}} {F : C ⟶ D}
    {G : D ⟶ C} (adj : InfinityCat.Adjunction F G) (hC : SSet.IsStableCategory C.obj)
    (hD : SSet.IsStableCategory D.obj) : SSet.IsRightExact G.hom := by
  have := D.property
  obtain ⟨z, hz⟩ := hD.exists_zero
  obtain ⟨z', hz'⟩ := hC.exists_zero
  exact adj.isRightExact_of_pullback_iff_pushout hz hz'
    (isPullbackSquare_iff_isPushoutSquare_of_stable hC)
    (isPullbackSquare_iff_isPushoutSquare_of_stable hD)
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hD) _)

/-- A map into a full subcategory is right exact when it is so followed by the inclusion. -/
theorem isRightExact_of_comp_fullSubcomplex_ι {A B : SSet.{u}} [Quasicategory A] [Quasicategory B]
    {P : Set (B _⦋0⦌)} [Quasicategory (fullSubcomplex B P : SSet.{u})]
    {F : A ⟶ (fullSubcomplex B P : SSet.{u})}
    (h : SSet.IsRightExact (F ≫ (fullSubcomplex B P).ι)) : SSet.IsRightExact F := by
  rw [isRightExact_iff_isColimitCocone] at *
  intro K _ c x hc
  exact isColimitCocone_of_comp_fullSubcomplex_ι _ _ (h K c x hc)

end InfinityCat

namespace DerivedGeometry.Prestack

/-- A map of quasi-coherent sheaves that keeps coherent sheaves coherent restricts to them. -/
theorem exists_coherentRestriction {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : Prestack k}
    {F : (QCoh X : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})}
    (hF : ∀ x ∈ coherentObjects X, F.app _ x ∈ coherentObjects Y) :
    ∃ fc : coherentSheaves X ⟶ coherentSheaves Y,
      fc ≫ coherentSheavesIncl Y = coherentSheavesIncl X ≫ F :=
  ⟨Subcomplex.lift (coherentSheavesIncl X ≫ F)
      (InfinityCat.range_le_fullSubcomplex _ fun x =>
        hF _ ((vertex_mem_fullSubcomplex_iff x.1).1 x.2)),
    Subcomplex.lift_ι _ _⟩

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k} {f : X ⟶ Y}
  {IX IY : SSet.QCat.{u + 1}} {jX : coherentSheaves X ⟶ IX.obj} {jY : coherentSheaves Y ⟶ IY.obj}

/-- **The extension of pushforward to ind-coherent sheaves has a right adjoint**, and this preserves
small colimits. -/
theorem exists_cocontinuous_rightAdjoint (hX : IsSchemeAlmostFiniteType X)
    (hY : IsSchemeAlmostFiniteType Y) (hjX : IsIndCompletion.{u} jX) (hjY : IsIndCompletion.{u} jY)
    {fqc : (⟨(QCoh X : SSet.{u + 1}), quasicategory_qcoh X⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(QCoh Y : SSet.{u + 1}), quasicategory_qcoh Y⟩}
    (adj : InfinityCat.Adjunction (qcohPullback f) fqc) {fc : coherentSheaves X ⟶ coherentSheaves Y}
    (hfc : fc ≫ coherentSheavesIncl Y = coherentSheavesIncl X ≫ fqc.hom) {Ff : IX ⟶ IY}
    (hF : IsFilteredExtension.{u} jX (fc ≫ jY) Ff.hom) :
    (∃ Gf, Nonempty (InfinityCat.Adjunction Ff Gf)) ∧
      ∀ Gf : IY ⟶ IX, ∀ _ : InfinityCat.Adjunction Ff Gf,
        SSet.PreservesSmallColimits.{u} Gf.hom := by
  obtain ⟨hCX, hincl, hsX, S, _, hS⟩ := isStableCategory_coherentSheaves hX
  obtain ⟨hCY, -, hsY, T, _, hT⟩ := isStableCategory_coherentSheaves hY
  have := quasicategory_qcoh X
  have := quasicategory_qcoh Y
  have := hCX.quasicategory
  have := hCY.quasicategory
  refine hjX.exists_cocontinuous_rightAdjoint hjY hCX hCY hsX hsY S hS T hT
    (isRightExact_of_comp_fullSubcomplex_ι ?_) hF
  rw [hfc]
  exact isRightExact_comp hincl
    (adj.isRightExact_of_isStableCategory (isStableCategory_qcoh Y) (isStableCategory_qcoh X))

end DerivedGeometry.Prestack
