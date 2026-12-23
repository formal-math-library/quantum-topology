/-
Simplifications of the inclusions and projections of a third move.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ThirdTransport
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourKeeps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourLifts
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ReversedReadings
import Canon.Bridge.Proofs.ClarkMorrisonWalker.SlideEntries

/-!
# Simplifications of a third move

Between coloured comparisons the allowed inclusion of the retract of a third move in the first
configuration is the formal one, and a map homotopic to the identity factors through that and
fixes it.  In the second configuration the same holds, up to a unit, of the projection of the
complex after the slide.

## Main results

* `Canon.ClarkMorrisonWalker.exists_inclusion_projector`, `exists_projection_projector`;
* `Canon.ClarkMorrisonWalker.hasSimplifications_three`;
* `Canon.ClarkMorrisonWalker.hasUnsimplifications_mirrorThree`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)
open Triangle (ofThree ofMirrorThree HasSimplifications HasUnsimplifications)

section Projector

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive]
  {hD : (ofLinkDiagram D).IsPlanar}

/-- A map homotopic to the identity whose entries pass the formal inclusion of the retract of a
third move and which fixes it. -/
theorem exists_inclusion_projector (hD' : (ofLinkDiagram D').IsPlanar)
    (κ : FormalComparison G hD) (M : ReidemeisterThreeData D D') {h : IsSquareZero R ω D} :
    ∃ (P : disorientedComplex D h ⟶ disorientedComplex D h)
      (w : ∀ A J, StateHom (D := D) (D' := D) R ω A J),
      (∀ A C, mapEntry P A C = ∑ J ∈ Finset.univ.filter (ofThree M).InSummand,
        w A J ≫ κ.entry κ (linkEntry R hD hD J C (M.leftLink J C))) ∧
      Nonempty (Homotopy P (𝟙 _)) ∧
      ∀ J C, (ofThree M).InSummand J →
        ∑ A, κ.entry κ (linkEntry R hD hD J A (M.leftLink J A)) ≫ mapEntry P A C =
          κ.entry κ (linkEntry R hD hD J C (M.leftLink J C)) := by
  obtain ⟨Z, dZ, Q, Q', ⟨hF, -⟩, ⟨hG, -⟩, row, span⟩ := M.exists_retraction_pair R hD hD'
  have hQ : IsDegreeZero R hD hD (Q.f ≫ Q.g) := by
    have := hF.comp hG
    rwa [Category.assoc, ← Category.assoc Q'.g, Q'.g_f, Category.id_comp] at this
  obtain ⟨P, hP⟩ := exists_hom_of_matrix hQ
    (by rw [← Category.assoc, Q.comm_f, Category.assoc, Q.comm_g, Category.assoc])
  have hP' : ∀ r, P.f r = Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D).stateDegree
      (Q.f ≫ Q.g) r r := fun r => Mat_.hom_ext _ _ (hP r)
  obtain ⟨H⟩ : Nonempty (Homotopy P (𝟙 ((ofLinkDiagram D).bracket R hD))) :=
    nonempty_homotopy_of_matrix (G := 𝟙 (allStates R hD)) (H := -Q.h) hP'
      (fun r => (Mat_.block_id (M := allStates R hD) _ r).symm) (by
        conv_rhs => rw [← Q.homotopy]
        rw [Preadditive.comp_neg, Preadditive.neg_comp]
        abel)
  choose c hc using span
  refine ⟨κ.lift κ (h := h) (h' := h) P,
    fun A J => κ.entry κ (∑ z, Q.f A z ≫ c z J), fun A C => ?_,
    ⟨(κ.liftHomotopy κ H).trans (Homotopy.ofEq κ.lift_id)⟩, fun J C hJ => ?_⟩
  rotate_left
  · obtain ⟨u, hu, -⟩ := row J ((three_inSummand_iff M).1 hJ)
    refine ((Finset.sum_congr rfl fun A _ => (congrArg (_ ≫ ·)
      (κ.mapEntry_lift κ hQ hP' A C)).trans (κ.entry_comp κ κ _ _).symm).trans
        (κ.entry_sum κ _ _).symm).trans (congrArg (κ.entry κ) ?_)
    simp only [hu, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_comm]
    simp only [← Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun z _ => congrArg (u z ≫ ·) ?_
    exact (Mat_.comp_apply Q.g (Q.f ≫ Q.g) z C).symm.trans (congrFun (congrFun
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.g) Q.g_f).trans (Category.id_comp _)))
      z) C)
  refine (κ.mapEntry_lift κ hQ hP' A C).trans (Eq.trans ?_ ((κ.entry_sum κ _ fun J =>
    (∑ z, Q.f A z ≫ c z J) ≫ linkEntry R hD hD J C (M.leftLink J C)).trans
      (Finset.sum_congr rfl fun J _ => κ.entry_comp κ κ _ _)))
  refine congrArg (κ.entry κ) ((Mat_.comp_apply Q.f Q.g A C).trans ?_)
  simp only [Preadditive.sum_comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [(hc z).1 C, Preadditive.comp_sum]
  exact Finset.sum_congr (Finset.filter_congr fun J _ => (three_inSummand_iff M).symm)
    fun J _ => (Category.assoc _ _ _).symm

variable {hD' : (ofLinkDiagram D').IsPlanar}

/-- A map homotopic to the identity after the slide whose entries pass the formal projection onto
the retract of a third move and which fixes it. -/
theorem exists_projection_projector (κ : FormalComparison G hD) (κ' : FormalComparison G hD')
    (M : ReidemeisterThreeData D.mirror D'.mirror) {h : IsSquareZero R ω D'} :
    ∃ (P : disorientedComplex D' h ⟶ disorientedComplex D' h)
      (w : ∀ J C, StateHom (D := D) (D' := D') R ω J C),
      (∀ A C, mapEntry P A C = ∑ J ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        κ'.entry κ (mirrorEntry R hD' hD A J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings)))) ≫ w J C) ∧
      Nonempty (Homotopy P (𝟙 _)) ∧
      ∀ A J, (ofMirrorThree M).InSummand J →
        ∑ C, mapEntry P A C ≫ κ'.entry κ (mirrorEntry R hD' hD C J
            (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
              (Cᶜ : Finset (Fin D'.numCrossings)))) =
          κ'.entry κ (mirrorEntry R hD' hD A J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            (Aᶜ : Finset (Fin D'.numCrossings)))) := by
  obtain ⟨Z, dZ, Q, Q', ⟨hF, -⟩, ⟨hG, -⟩, row, span⟩ := M.exists_mirror_retraction_pair R hD hD'
  have hQ : IsDegreeZero R hD' hD' (Q'.f ≫ Q'.g) := by
    have := hG.comp hF
    rwa [Category.assoc, ← Category.assoc Q.g, Q.g_f, Category.id_comp] at this
  obtain ⟨P, hP⟩ := exists_hom_of_matrix hQ
    (by rw [← Category.assoc, Q'.comm_f, Category.assoc, Q'.comm_g, Category.assoc])
  have hP' : ∀ r, P.f r = Mat_.block (ofLinkDiagram D').stateDegree
      (ofLinkDiagram D').stateDegree (Q'.f ≫ Q'.g) r r := fun r => Mat_.hom_ext _ _ (hP r)
  obtain ⟨H⟩ : Nonempty (Homotopy P (𝟙 ((ofLinkDiagram D').bracket R hD'))) :=
    nonempty_homotopy_of_matrix (G := 𝟙 (allStates R hD')) (H := -Q'.h) hP'
      (fun r => (Mat_.block_id (M := allStates R hD') _ r).symm) (by
        conv_rhs => rw [← Q'.homotopy]
        rw [Preadditive.comp_neg, Preadditive.neg_comp]
        abel)
  choose c hc using span
  refine ⟨κ'.lift κ' (h := h) (h' := h) P,
    fun J C => κ.entry κ' (∑ z, c z J ≫ Q'.g z C), fun A C => ?_,
    ⟨(κ'.liftHomotopy κ' H).trans (Homotopy.ofEq κ'.lift_id)⟩, fun A J hJ => ?_⟩
  rotate_left
  · obtain ⟨u, -, hu⟩ := row J ((mirrorThree_inSummand_iff M).1 hJ)
    refine ((Finset.sum_congr rfl fun C _ => (congrArg (· ≫ _)
      (κ'.mapEntry_lift κ' hQ hP' A C)).trans (κ'.entry_comp κ' κ _ _).symm).trans
        (κ'.entry_sum κ _ _).symm).trans (congrArg (κ'.entry κ) ?_)
    simp only [hu, Preadditive.comp_sum, ← Category.assoc]
    rw [Finset.sum_comm]
    simp only [← Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun z _ => congrArg (· ≫ u z) ?_
    exact (Mat_.comp_apply (Q'.f ≫ Q'.g) Q'.f A z).symm.trans (congrFun (congrFun
      ((Category.assoc _ _ _).trans ((congrArg (Q'.f ≫ ·) Q'.g_f).trans (Category.comp_id _)))
      A) z)
  refine (κ'.mapEntry_lift κ' hQ hP' A C).trans (Eq.trans ?_ ((κ'.entry_sum κ' _ fun J =>
    mirrorEntry R hD' hD A J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
      (Aᶜ : Finset (Fin D'.numCrossings))) ≫ ∑ z, c z J ≫ Q'.g z C).trans
      (Finset.sum_congr rfl fun J _ => κ'.entry_comp κ κ' _ _)))
  refine congrArg (κ'.entry κ') ((Mat_.comp_apply Q'.f Q'.g A C).trans ?_)
  simp only [Preadditive.comp_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [(hc z).2 A, Preadditive.sum_comp]
  exact Finset.sum_congr (Finset.filter_congr fun J _ => (mirrorThree_inSummand_iff M).symm)
    fun J _ => Category.assoc _ _ _

end Projector

variable {S S' : LinkDiagram} {k : PointColouring S} {k' : PointColouring S'}

/-- **The inclusions of a third move of the first configuration have simplifications.** -/
theorem hasSimplifications_three (M : ReidemeisterThreeData S S')
    (hS : (ofLinkDiagram S).IsPlanar) (hS' : (ofLinkDiagram S').IsPlanar)
    (hk : S.IsLeftColouring k) (hk' : S'.IsLeftColouring k')
    (h : IsSquareZero GaussianInt gaussianUnitI S) :
    HasSimplifications GaussianInt gaussianUnitI M h := by
  intro g hg hd
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  obtain ⟨κ, hκ⟩ := exists_isComparisonAt hS hk.isCanonicalColour
  obtain ⟨κ', hκ'⟩ := exists_isComparisonAt hS' hk'.isCanonicalColour
  obtain ⟨P, w, hP, hH, hfix⟩ := exists_inclusion_projector hS' κ M (h := h)
  have hl : ∀ B A, (ofThree M).InSummand B →
      g B A = κ.entry κ (linkEntry GaussianInt hS hS B A (M.leftLink B A)) := fun B A hB =>
    κ.eq_entry_leftLink M κ'
      (fun B hB x hx => (FormalComparison.exists_unit_of_isRetractEntry_three M κ
        (fun _ h _ hf hu => exists_unit_ofSurface_leftLink hω hκ.isColouredAt
          hk.isCanonicalColour M hS' h hf hu) hB hx).elim fun u hu => ⟨u, hu⟩)
      (fun B hB c => κ.eq_zero_of_smul_edgeMap (Finset.covBy_insert
        ((three_isStraight_iff M).1 hB).2.2)) hg hd B A hB
  refine ⟨w, P, hH, fun A C => (hP A C).trans (Finset.sum_congr rfl fun J hJ =>
    congrArg (w A J ≫ ·) (hl J C (Finset.mem_filter.1 hJ).2).symm), fun B C hB => ?_⟩
  rw [hl B C hB, ← hfix B C hB]
  exact Finset.sum_congr rfl fun A _ => congrArg (· ≫ _) (hl B A hB)

/-- **The projections of a third move of the second configuration have unsimplifications.** -/
theorem hasUnsimplifications_mirrorThree (M : ReidemeisterThreeData S.mirror S'.mirror)
    (hS : (ofLinkDiagram S).IsPlanar) (hS' : (ofLinkDiagram S').IsPlanar)
    (hk : S.IsLeftColouring k) (hk' : S'.IsLeftColouring k')
    (hkeep : (ReidemeisterMove.mirrorThree M).KeepsColours k k')
    (h : IsSquareZero GaussianInt gaussianUnitI S') :
    HasUnsimplifications GaussianInt gaussianUnitI M h := by
  intro g g' hg hg' hd hd'
  have hω : (gaussianUnitI : GaussianInt) ^ 2 = -1 := by decide
  obtain ⟨κ, hκ⟩ := exists_isComparisonAt hS hk.isCanonicalColour
  obtain ⟨κ', hκ'⟩ := exists_isComparisonAt hS' hk'.isCanonicalColour
  obtain ⟨hl, hr⟩ := mirrorThree_projections hω hκ.isColouredAt hκ'.isColouredAt
    hk.isCanonicalColour hk'.isCanonicalColour M hkeep
  obtain ⟨u, hu⟩ := hr g' hg' fun A J hJ => (hd' A J hJ).trans
    (Finset.sum_congr rfl fun J₁ _ => congrArg (g' A J₁ ≫ ·)
      (Finset.sum_congr rfl fun C _ => congrArg (_ ≫ ·) (hl g hg hd C J hJ)))
  obtain ⟨P, w, hP, hH, hfix⟩ := exists_projection_projector κ κ' M (h := h)
  refine ⟨fun J C => ((u⁻¹ : GaussianIntˣ) : GaussianInt) • w J C, P, hH, fun A C => ?_,
    fun A J hJ => ?_⟩
  · refine (hP A C).trans (Finset.sum_congr rfl fun J hJ => ?_)
    rw [hu A J (Finset.mem_filter.1 hJ).2, Linear.smul_comp, Linear.comp_smul, smul_smul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  · rw [hu A J hJ, ← hfix A J hJ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun C _ =>
      (congrArg (_ ≫ ·) (hu C J hJ)).trans (Linear.comp_smul _ _ _ _ _ _)

end Canon.ClarkMorrisonWalker

end
