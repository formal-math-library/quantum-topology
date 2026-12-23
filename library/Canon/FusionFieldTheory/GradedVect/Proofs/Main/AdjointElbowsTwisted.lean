/-
Adjoint elbows at twisted group categories, from a reading of the model of a target.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.AdjointElbows
import Canon.FusionFieldTheory.Proofs.Pivotal.ReadingTwisted

/-!
# Adjoint elbows at twisted group categories

As at the untwisted `Vec_G`, a map of targets out of the model of a target with duals carries the
Serre twists to endomorphisms that commute with the bimodule categories having lifts adjoint on
both sides. If these include the graphs of the tensor functors from the untwisted categories into
`Vec_G^ω`, the Serre twist of a lift of `Vec_G^ω` is the identity, so there the cup is left
adjoint to the cap.

* `FusionFieldTheory.hasAdjointElbows_twisted_of_reading`: the adjoint elbows at `Vec_G^ω`.
-/

open CategoryTheory Bicategory Simplicial HigherCat HigherBord TensorCat
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast HasAdjointElbows)
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (TCReading)

noncomputable section

namespace FusionFieldTheory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC' : IsSymmetricMonoidalComplete C'}
  {hC : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  (Φ : Functor.curry.obj (model C) ⟶ C')
  {k : Type} [Field k] [IsAlgClosed k] (R : TCReading k (LabelBicat hC' oneLabel))

/-- **Adjoint elbows at `Vec_G^ω`.** Besides the hypotheses at the untwisted categories, the
graph of every tensor functor from a `Vec_H` into `Vec_G^ω` is to have a lift adjoint on both
sides; then at every lift of `Vec_G^ω` the cup is left adjoint to the cap. -/
theorem hasAdjointElbows_twisted_of_reading (hC₀ : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    (hrefl : ∀ {a : LabelBicat hC oneLabel} (S : a ⟶ a),
      Nonempty ((readHom (hC' := hC') Φ a a).obj S ≅ 𝟙 _) → Nonempty (S ≅ 𝟙 a))
    (hsurj : ∀ (H : Type) [Group H] [Finite H]
      (T : R.pt (gradedVect k H) ⟶ R.pt (gradedVect k H)), ∃ Z, Nonempty (R.one Z ≅ T))
    (p : ∀ (H : Type) [Group H] [Finite H], LabelBicat hC oneLabel)
    (e : ∀ (H : Type) [Group H] [Finite H],
      (Extension.targetMap hC hC' Φ oneLabel).obj (p H) ⟶ R.pt (gradedVect k H))
    (he : ∀ (H : Type) [Group H] [Finite H], IsInvertible (e H))
    (p₀ : LabelBicat hC oneLabel)
    (e₀ : (Extension.targetMap hC hC' Φ oneLabel).obj p₀ ⟶ R.pt (FinTensorCat.vect k))
    (he₀ : IsInvertible e₀)
    (hunit : ∀ S, IsSerreTwist p₀ S → Nonempty (S ≅ 𝟙 p₀))
    (hgraph : ∀ {H K : Type} [Group H] [Finite H] [Group K] [Finite K] (f : H →* K),
      HasPartnerLift Φ R (e H) (e K) (homGraph f))
    (hright : ∀ (H : Type) [Group H] [Finite H],
      HasPartnerLift Φ R e₀ (e H) (vectRegular (gradedVect k H)))
    (hleft : ∀ (H : Type) [Group H] [Finite H],
      HasPartnerLift Φ R (e H) e₀ (regularVect (gradedVect k H)))
    {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ)
    (hsurjω : ∀ T : R.pt (VecG.finTensorCat k ω) ⟶ R.pt (VecG.finTensorCat k ω),
      ∃ Z, Nonempty (R.one Z ≅ T))
    (pω : LabelBicat hC oneLabel)
    (eω : (Extension.targetMap hC hC' Φ oneLabel).obj pω ⟶ R.pt (VecG.finTensorCat k ω))
    (heω : IsInvertible eω)
    (hcover : ∀ (H : Type) [Group H] [Finite H]
      (F : (gradedVect k H).carrier ⥤ (VecG.finTensorCat k ω).carrier) [F.Monoidal]
      (hF : IsRightExactLinear k F), IsTensorFunctor k F →
        HasPartnerLift Φ R (e H) eω (graphBimod F hF))
    {x : Bridge.levelPoint (labelCells (model C) 1) 0}
    (hx : SSet.π₀.mk x = SSet.π₀.mk pω.mark) :
    HasAdjointElbows hC x := by
  let hadj : ∀ f : Bridge.levelPoint (labelCells (model C) 1) 1,
      IsAdjointable (labelCells (model C) 1) f := fun f ↦ isAdjointable_model hC₀ hd f
  suffices h : HasAdjointElbows hC pω.mark from fun z _ _ hab hz ↦ h z hab (hz.trans hx)
  have htwist : ∀ a : LabelBicat hC oneLabel, ∃ S, IsSerreTwist a S := fun a ↦ by
    obtain ⟨z, hz⟩ := exists_listTheory_value hC₀ hd.1 a.mark
    exact CobordismLow.Slices.exists_isSerreTwist hC hadj z
      CobordismLow.Slices.sideName_true_ne_false hz
  choose T hT using fun (H : Type) [Group H] [Finite H] ↦ htwist (p H)
  choose e' hi hi' using fun (H : Type) [Group H] [Finite H] ↦ he H
  obtain ⟨e₀', ⟨i₀⟩, ⟨i₀'⟩⟩ := he₀
  obtain ⟨eω', ⟨iω⟩, ⟨iω'⟩⟩ := heω
  obtain ⟨T₀, hT₀⟩ := htwist p₀
  obtain ⟨t₀⟩ := hunit T₀ hT₀
  let c₀ : readingConj Φ R e₀ e₀' T₀ ≅ 𝟙 _ :=
    whiskerLeftIso e₀' (whiskerRightIso ((readHom (hC' := hC') Φ _ _).mapIso t₀ ≪≫
      Extension.targetHomId (hC' := hC') Φ rfl) e₀ ≪≫ λ_ e₀) ≪≫ i₀'
  refine CobordismLow.Slices.hasAdjointElbows_of_isSerreTwist hC hadj fun S hS ↦ hrefl S ?_
  obtain ⟨j⟩ := R.nonempty_iso_id_of_natural_twisted hsurj
    (fun H _ _ ↦ readingConj Φ R (e H) (e' H) (T H))
    (fun {H K} _ _ _ _ f ↦ nonempty_readingConj_comm Φ R hadj (hi' H).some (hi K).some
      (hgraph f) (hT H) (hT K))
    (fun H _ _ ↦ by
      obtain ⟨n⟩ := nonempty_readingConj_comm Φ R hadj i₀' (hi H).some (hright H) hT₀ (hT H)
      exact ⟨whiskerRightIso c₀.symm _ ≪≫ n⟩)
    (fun H _ _ ↦ by
      obtain ⟨n⟩ := nonempty_readingConj_comm Φ R hadj (hi' H).some i₀ (hleft H) (hT H) hT₀
      exact ⟨n ≪≫ whiskerLeftIso _ c₀⟩)
    ω hsurjω (readingConj Φ R eω eω' S)
    fun H _ _ F _ hF hT' ↦
      nonempty_readingConj_comm Φ R hadj (hi' H).some iω (hcover H F hF hT') (hT H) hS
  exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ iω ≪≫ (α_ _ _ _).symm ≪≫ (λ_ _).symm ≪≫
    whiskerRightIso iω _ ≪⊗≫ whiskerLeftIso eω (whiskerRightIso j eω') ≪⊗≫ iω.symm⟩

end FusionFieldTheory
