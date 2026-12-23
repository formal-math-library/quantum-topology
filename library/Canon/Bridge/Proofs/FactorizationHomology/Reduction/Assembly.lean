/-
Endomorphisms as Hamiltonian reductions: assembly from existence and readings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ClosedPointReadings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.InducedEndomorphisms
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedEndomorphisms
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MomentMapCentral
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PuncturedUniversal
import Canon.FactorizationHomology.MarkedPointModule.Statements
import Canon.Lemmas.FactorizationHomology.IntervalModuleAdjoint
import Canon.Lemmas.FactorizationHomology.PunctureLift
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.Comparison
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.LoopLaws
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.LoopedEquivalence
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.MarkedPoint
import Canon.Lemmas.Supplements.AnnulusTensor.Proofs.Universal
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.ProjectionFormula
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.ClosedSurface
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DistinguishedAdjoint
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Monoidal

/-!
# Endomorphisms as Hamiltonian reductions: assembly

The statement is reduced to the existence of the two factorization homologies and to the readings
of the module category of the punctured surface, of the closed surface and of the surface with a
marked point.

* `FactorizationHomology.Bridge.nonempty_end_linearEquiv_reduction_of_readings`
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction PrTensor
  InfinityCat Topology
open Canon (DiscEmbeddings PresentableLinearCategory)
open Supplements

noncomputable section

namespace FactorizationHomology.Bridge

attribute [local instance] endofunctorMonoidalCategory
attribute [local instance] Canon.MarkedInterval.BoundaryAction.monoidal
attribute [local instance 1100] Abelian.hasCoequalizers

/-- A presentable linear category has coequalizers. -/
theorem hasCoequalizers_carrier {k : Type w} [Field k] (D : Pr.{w, w, w+1} k) :
    HasCoequalizers D.carrier := by
  have := D.isLocallyPresentable
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} D.carrier
  have : HasColimitsOfSize.{w, w} D.carrier := IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  have : HasColimitsOfSize.{0, 0} D.carrier := hasColimitsOfSizeShrink.{0, 0, w, w} D.carrier
  infer_instance

/-- The endomorphisms of the distinguished objects and of inserted objects are Hamiltonian
reductions, from existence and from the three readings. -/
theorem nonempty_end_linearEquiv_reduction_of_readings {k : Type w} [Field k]
    (A : Pr.{w, w, w+1} k) [IsLocallyFinitelyPresentable.{w} A.carrier]
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
    [HasCoequalizers A.carrier]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (habelian : ∃ h : Abelian A.carrier, h.toPreadditive = A.preadditive)
    (hrigid : ∀ x : A.carrier, IsFinitelyPresentable.{w} x →
      Nonempty (HasRightDual x) ∧ Nonempty (HasLeftDual x))
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (hθ : TensorCat.IsTwist θ)
    (S : Surface.{w + 1} false) [CompactSpace S] [ConnectedSpace S]
    [BoundarylessManifold S.corners S] (e : Surface.plane.{w + 1} false ⟶ S)
    (S' : Surface.{w + 1} false) (j : S' ⟶ S)
    (c : Surface.plane.{w + 1} false ⟶ S') (hc : Surface.IsPlaneBesidePuncture e j c)
    (hexists : ∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w+1} k)
        (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a) (D : Pr.{w, w, w+1} k)
        (OS : D.carrier),
        IsIntervalModuleOf 𝔽 c A θ M ∧ IsDistinguishedObject 𝔽 S' M O ∧
          IsPunctureMonodromyOf 𝔽 e j c A M Γ ∧ IsDistinguishedObject 𝔽 S D OS)
    (hexists' : ∀ (𝕄 : Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier 𝕄.carrier]
        [Pr.IsRightModuleCategory k A 𝕄]
        (E : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier)
        (φ : 𝟭 𝕄.carrier ≅ 𝟭 𝕄.carrier), E.IsBalancedBy θ φ →
        ∃ (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) (D : Pr.{w, w, w+1} k)
          (i : 𝕄.carrier ⥤ D.carrier),
          IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ ∧ IsPointPushforward 𝔾 e 𝕄 D i)
    (hpuncture : ∀ [BoundarylessManifold S'.corners S'] {M₀ : Type} [TopologicalSpace M₀]
        [T2Space M₀] (h : S ≃ₜ M₀)
        (hp : Surface.IsProperAtEnd c)
        (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w+1} k)
        [MonoidalRightAction A.carrier M.carrier] (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a),
        IsIntervalModuleOf 𝔽 c A θ M → IsDistinguishedObject 𝔽 S' M O →
        IsPunctureMonodromyOf 𝔽 e j c A M Γ →
        Puncture.PunctureReading h hc hp hθ M O fun a b => Γ (O ⊙ᵣ a) b)
    (hclosed : ∀ {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : S ≃ₜ M₀)
        (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w+1} k)
        [MonoidalRightAction A.carrier M.carrier],
        IsIntervalModuleOf 𝔽 c A θ M →
        ∀ (D : Pr.{w, w, w+1} k) (OS : D.carrier), IsDistinguishedObject 𝔽 S D OS →
          ClosedReading hθ h D OS)
    (hmarked : letI := balancedBraided hθ
      ∀ {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : S ≃ₜ M₀)
        (E₀ : PresentableLinearCategory.{w, w, w + 1} k)
        (σ₀ : Canon.DiscCocone k A.carrier E₀.carrier (Puncture.punctured (chartDisc h e))),
        σ₀.IsUniversal →
        ∀ (B : (chartDisc h e).punctureInterval.BoundaryAction σ₀)
          (L : Canon.LoopedAction B.act),
          (∀ {r : ℕ} (x : DiscEmbeddings (Puncture.punctured (chartDisc h e)) r) (a : A.carrier)
            (X : Fin r → A.carrier),
            (L.loop a).hom.app (σ₀.value.obj x X) = (B.insertion.loopIso x a X).hom) →
          ∀ (G : E₀.carrier ⥤ A.carrier), (B.act.flip.obj σ₀.distinguished ⊣ G) →
            ∀ [G.ReflectsIsomorphisms] [PreservesColimitsOfShape WalkingParallelPair G],
          ∀ (𝕄 : Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier 𝕄.carrier]
            [Pr.IsRightModuleCategory k A 𝕄]
            (EM : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier)
            (φ : 𝟭 𝕄.carrier ≅ 𝟭 𝕄.carrier) (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k)
            (D : Pr.{w, w, w+1} k) (i : 𝕄.carrier ⥤ D.carrier),
            IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 EM φ → IsPointPushforward 𝔾 e 𝕄 D i →
            MarkedPointReading L σ₀.distinguished EM D i) :
    (∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w+1} k)
        (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a) (D : Pr.{w, w, w+1} k)
        (OS : D.carrier),
        IsIntervalModuleOf 𝔽 c A θ M ∧ IsDistinguishedObject 𝔽 S' M O ∧
          IsPunctureMonodromyOf 𝔽 e j c A M Γ ∧ IsDistinguishedObject 𝔽 S D OS) ∧
      Nonempty (BraidedCategory.CoendAlgebra A.carrier) ∧
      ∀ (F : BraidedCategory.CoendAlgebra A.carrier)
        (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w+1} k)
        [MonoidalRightAction A.carrier M.carrier] (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a),
        IsIntervalModuleOf 𝔽 c A θ M → IsDistinguishedObject 𝔽 S' M O →
        IsPunctureMonodromyOf 𝔽 e j c A M Γ →
        ∃ (_ : (actionLeft A.carrier O).IsLeftAdjoint) (momentMap : F.toMon ⟶ internalEnd O),
          (∀ momentMap' : F.toMon ⟶ internalEnd O,
              (∃ G : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a,
                IsConjugateAt O Γ G ∧ IsMomentMap F O G momentMap'.hom) ↔ momentMap' = momentMap) ∧
          (∀ (D : Pr.{w, w, w+1} k) (OS : D.carrier), IsDistinguishedObject 𝔽 S D OS →
            ∃ ε : F.toMon ⟶ Mon.trivial A.carrier,
              (∀ ε' : F.toMon ⟶ Mon.trivial A.carrier, F.IsCounit ε' ↔ ε' = ε) ∧
                Bimod.IsHamiltonianReduction k (End OS)ᵐᵒᵖ momentMap ε) ∧
          ∀ (𝕄 : Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier 𝕄.carrier]
            [Pr.IsRightModuleCategory k A 𝕄]
            (E : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier),
            (∃ (D : Pr.{w, w, w+1} k) (T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier),
              Supplements.IsAnnulusTensorProduct k Γ E T) ∧
            (∀ φ, E.IsBalancedBy θ φ → ∃ (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k)
              (D : Pr.{w, w, w+1} k) (i : 𝕄.carrier ⥤ D.carrier),
              IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ ∧ IsPointPushforward 𝔾 e 𝕄 D i) ∧
            (∀ φ (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) (D : Pr.{w, w, w+1} k)
              (i : 𝕄.carrier ⥤ D.carrier), IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ →
              IsPointPushforward 𝔾 e 𝕄 D i → ∃ T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier,
                Supplements.IsAnnulusTensorProduct k Γ E T ∧ Nonempty (T.obj O ≅ i)) ∧
            ∀ N : 𝕄.carrier, ∃ (_ : (actionLeft A.carrier N).IsLeftAdjoint)
              (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N)),
              (∀ ρ' : F.toMon ⟶ Mon.braidedOpposite (internalEnd N),
                  IsMomentMap F N E.aut ρ'.hom ↔ ρ' = ρ) ∧
                ∀ (D : Pr.{w, w, w+1} k) (T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier)
                  (i : 𝕄.carrier ⥤ D.carrier), Supplements.IsAnnulusTensorProduct k Γ E T →
                  Nonempty (T.obj O ≅ i) →
                  IsInducedEnd k (End (i.obj N))ᵐᵒᵖ momentMap ρ ∧
                    (IsActionProjective (A := A.carrier) N →
                      Bimod.IsHamiltonianReduction k (End (i.obj N))ᵐᵒᵖ momentMap ρ) := by
  refine ⟨hexists, nonempty_coendAlgebra hA, ?_⟩
  obtain @⟨carrier, str, pre, lin, pres⟩ := A
  obtain ⟨hab, hab'⟩ : ∃ h : Abelian carrier, h.toPreadditive = pre := habelian
  subst hab'
  have := monoidalPreadditive hA
  have := monoidalLinear hA
  have := isLeftAdjoint_tensorLeft hA
  have hrcg := isRigidCompactlyGenerated hA hrigid
  have := fun X : carrier => (tensorLeft_props hA X).choose_spec.2
  let := balancedBraided hθ
  have hunit := hA.isFinitelyPresentable_tensorUnit
  have hdual : ∀ X : carrier, IsFinitelyPresentable.{w} X → Nonempty (HasRightDual X) :=
    fun X hX => (hrigid X hX).1
  obtain ⟨hR⟩ := Canon.exists_rightDualFamily (C := carrier) hunit
  have : BoundarylessManifold S'.corners S' := ⟨fun x =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hx =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        BoundarylessManifold.isInteriorPoint ((Surface.Hom.isBoundaryPoint_iff j x).2 hx)⟩
  obtain ⟨M₀, _, h, _, _, _, hint⟩ := exists_homeomorph_small S
  have hp : Surface.IsProperAtEnd c := Surface.isProperAtEnd_of_comp_eq hc.1 hc.2
  obtain ⟨E₀, _, _, _, _, σ₀, G, adj₀, hσ₀, hG, hG'⟩ :=
    exists_isUniversal_punctured (k := k) (A := carrier) hint (copyOrientation S h)
      (chartDisc h e)
  let B := Canon.MarkedInterval.shiftBoundaryAction hσ₀
  obtain ⟨adj⟩ := B.exists_adjunction_distinguished adj₀
  let L₀ : Canon.LoopedAction B.act := B.loopedAction hσ₀
  have hL₀ {r : ℕ} (x : DiscEmbeddings (Puncture.punctured (chartDisc h e)) r) (a : carrier)
      (X : Fin r → carrier) :
      (L₀.loop a).hom.app (σ₀.value.obj x X) = (B.insertion.loopIso x a X).hom :=
    B.loopedAction_app hσ₀ x a X
  intro F 𝔽 M _ O Γ hint' hdist hloop
  have hread := hpuncture h hp 𝔽 M O Γ hint' hdist hloop
  obtain ⟨hO, ψ, hψ⟩ := Puncture.exists_loopMomentMap_of_reading hread (fun x hx => (hrigid x hx).2)
    (fun x _ => Canon.isFinitelyPresentable_of_hasRightDual hunit x) hσ₀ B L₀ hL₀ adj F
  let μ₀ := L₀.momentMap adj (coendToOther F)
  have hμ₀ : F.IsQuantumMomentMap (μ₀ ≫ ψ.hom).hom :=
    isQuantumMomentMap_comp_iso (μB := L₀.momentMap adj (coendToOther F)) F
      (isQuantumMomentMap_loopedMomentMap F L₀ adj) ψ
  refine ⟨hO, μ₀ ≫ ψ.hom, hψ, fun D OS hOS => ?_, ?_⟩
  · obtain ⟨ν, hν, ⟨ω⟩⟩ := hclosed h 𝔽 M hint' D OS hOS
    obtain ⟨D₀, τ, hτ, φ, -, hφ⟩ := L₀.exists_isFactorizationHomology_end hunit hdual hint σ₀ hσ₀
      B hL₀ adj (coendToOther F)
    obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_isEquivalence_of_isFactorizationHomology hν hτ
    have i₀ : Φ.functor.obj τ.distinguished ≅ ν.distinguished :=
      carryAt Φ i.hom (DiscEmbeddings.empty _) Fin.elim0
    have := Φ.additive
    have := Φ.linear
    obtain ⟨ε, hε, hred⟩ :=
      exists_counit_isInvariantAlgebra_end F ψ rfl φ hφ Φ.functor (i₀ ≪≫ ω)
    exact ⟨ε, hε, hμ₀, isQuantumMomentMap_trivial F ε, hred⟩
  · obtain ⟨-, -, _, -, -, hΓ', -⟩ := hloop
    have hΓ {m m' : M.carrier} (f : m ⟶ m') (a : carrier) :
        f ⊵ᵣ a ≫ (Γ m' a).hom = (Γ m a).hom ≫ f ⊵ᵣ a := by
      simpa using hΓ' f (𝟙 a)
    have : PreservesColimitsOfShape WalkingParallelPair G := by
      have := preservesSmallestColimits_of_preservesColimits G
      infer_instance
    obtain ⟨Φ, _, hΦ, hΦ', ⟨ω⟩, _, hl⟩ := exists_loopedEquivalence hread hΓ hσ₀ B L₀ hL₀ adj
    have hann := isAnnulusModule_of_loopedAction L₀ hΓ' hl
    intro 𝕄 _ _ EM
    let := leftActionOfRight carrier 𝕄.carrier
    let := loopsOfRight EM
    let φ := actionMap 𝕄.carrier L₀ Γ Φ hl
    have hl := cocontinuous_leftActionOfRight_left (k := k) ⟨carrier⟩ 𝕄
    have hr := cocontinuous_leftActionOfRight_right (k := k) ⟨carrier⟩ 𝕄
    have := fun X => (hl X).choose
    have := fun X => (hl X).choose_spec.1
    have := fun X => (hl X).choose_spec.2
    have := fun m => (hr m).choose
    have := fun m => (hr m).choose_spec.1
    have := fun m => (hr m).choose_spec.2
    have := 𝕄.isLocallyPresentable
    have : HasColimitsOfSize.{w, w} 𝕄.carrier := by
      obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} 𝕄.carrier
      exact IsCardinalLocallyPresentable.toHasColimitsOfSize κ
    have (P : E₀) : PreservesColimitsOfSize.{w, w} (B.act.flip.obj P) :=
      (B.colinear.cocontinuousLinear_right P).preservesColimits
    have (P : E₀) (a : carrier) : IsIso (Canon.RightActionEnd.tau adj P a) :=
      Canon.RightActionEnd.isIso_tau_of_compact adj (fun X hX => (hrigid X hX).2) P a
    have := (B.colinear.cocontinuousLinear_right σ₀.distinguished).additive
    have := (B.colinear.cocontinuousLinear_right σ₀.distinguished).linear
    have : G.Additive := adj.right_adjoint_additive
    have : G.Linear k := Canon.linear_rightAdjoint adj
    have hμ (V : carrier) [HasRightDual V] : (coendToOther F).ι V ≫ μ₀.hom =
        Canon.RightActionEnd.transpose adj (L₀.contraction σ₀.distinguished V) :=
      L₀.ι_momentHom adj (coendToOther F) V
    have hid : Canon.IsCocontinuousLinear k (𝟭 𝕄.carrier) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    have : φ.left.IsEquivalence := hΦ
    have : φ.right.IsEquivalence := inferInstanceAs (𝟭 𝕄.carrier).IsEquivalence
    -- a universal shift for the looped action gives a relative tensor product over the annulus
    have hT {D : Pr.{w, w, w + 1} k} {Q : MarkedShift (moduleAttachments 𝕄.carrier L₀) k D.carrier}
        (hQ : Q.IsUniversal) : ∃ T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier,
          IsAnnulusTensorProduct k Γ EM T ∧
            Nonempty (T.obj (Φ.obj σ₀.distinguished) ≅ Q.functor.obj σ₀.distinguished) := by
      have := D.isLocallyPresentable
      have := hasCoequalizers_carrier D
      obtain ⟨Q', hQ', hQ'', h⟩ := exists_isUniversal_liftsTransformations φ hΦ' hid
        (isNatural_moduleAttachments L₀) (isNatural_actionAttachments hΓ)
        (fun Q hQ => liftsTransformations_of_isUniversal adj (coendToOther F).toCoendCowedge μ₀.hom
          hR hμ hdual hQ) hQ
      exact ⟨Q'.functor, isAnnulusTensorProduct hann hQ' hQ'', h σ₀.distinguished⟩
    refine ⟨?_, hexists' 𝕄 EM, fun ψ 𝔾 D i h𝔾 hi => ?_, fun N => ?_⟩
    · obtain ⟨T, hT, -⟩ := hT (D := toPr (Canon.loopModuleCategory 𝕄.carrier
        (coendToOther F).toCoendCowedge μ₀.hom hR k)) (isUniversal_loopTensorShift adj
          (coendToOther F).toCoendCowedge μ₀.hom hR hμ hdual)
      exact ⟨_, T, hT⟩
    · obtain ⟨Q, hQ, ⟨b⟩⟩ := hmarked h _ σ₀ hσ₀ B L₀ hL₀ G adj 𝕄 EM ψ 𝔾 D i h𝔾 hi
      obtain ⟨T, hT, ⟨t⟩⟩ := hT hQ
      exact ⟨T, hT, ⟨T.mapIso ω.symm ≪≫ t ≪≫ b⟩⟩
    · have hN : (actionLeft carrier N).IsLeftAdjoint :=
        have : PreservesColimitsOfSize.{w, w} (actionLeft carrier N) := (hr N).choose_spec.2
        PrTensor.isLeftAdjoint_of_preservesColimits (C := ⟨carrier⟩) (D := 𝕄) _
      obtain ⟨ρ, hρ⟩ := exists_forall_isMomentMap_iff EM N F
      refine ⟨hN, ρ, hρ, fun D T i hT ⟨b⟩ => ?_⟩
      have := hasCoequalizers_carrier D
      obtain ⟨Q, rfl, hQ⟩ := exists_isUniversal_of_isAnnulusTensorProduct hT
      obtain ⟨g⟩ := MarkedShift.nonempty_algEquiv_end_of_isUniversal hdual adj
        (coendToOther F).toCoendCowedge μ₀.hom hR (fun V _ => hμ V)
        (isUniversal_comap φ hΦ' hid (isNatural_actionAttachments hΓ) hQ) N
        ((Q.functor.mapIso ω).app N ≪≫ b.app N)
      refine ⟨isInducedEnd_of_algEquiv F EM rfl N ρ ((hρ ρ).2 rfl) adj L₀ μ₀ hR
        (fun V _ => hμ V) ψ g, fun (_ : PreservesColimitsOfSize.{w, w} _) => ?_⟩
      obtain ⟨ρ', hρ', hred⟩ := exists_isInvariantAlgebra_end_of_algEquiv adj F μ₀ hR
        (fun V _ => hμ V) EM rfl hdual N g
      obtain rfl := (hρ ρ').1 ((hρ' ρ').2 rfl)
      exact ⟨hμ₀, isQuantumMomentMap_of_isMomentMap EM F ρ' ((hρ ρ').2 rfl),
        isInvariantAlgebra_of_iso ψ (Iso.refl _) rfl (Category.comp_id _) hred⟩

end FactorizationHomology.Bridge

end
