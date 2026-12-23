/-
The reading of a factorization homology at a puncture.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Assembly
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingBalanced
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.TwistedLaws
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureCocone
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureReading

/-!
# The reading at a puncture

The value of a factorization homology at a punctured surface, with the action of attaching along
the collar of the puncture and the monodromy, is joining at the joint of the collar
in a small copy, with the associativity and the loop of the nearer disc up to common twists.

## Main results

* `FactorizationHomology.Bridge.Puncture.punctureReading_of_labels`: the reading from given labels.
* `FactorizationHomology.Bridge.Puncture.punctureReading_of_isPunctureMonodromyOf`: the reading.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve PrTensor
  PrTensor.PrOp.Fam
open scoped MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

variable {k : Type w} [Field k] {A : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
  {M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier M.carrier]
  {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S S' : Surface.{w + 1} false} [BoundarylessManifold S.corners S] [ConnectedSpace S]
  [BoundarylessManifold S'.corners S'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : S ≃ₜ M₀)
  {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{w + 1} false ⟶ S'}
  (hc : Surface.IsPlaneBesidePuncture e j c) (hp : Surface.IsProperAtEnd c)

/-- **The reading at a puncture**, from a balanced multiplication that is the tensor product at
two strips. -/
theorem punctureReading_of_labels
    (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2)
    (hA : IsDiskAlgebra false false (PrOp.proj k) ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
    (hK : IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k) 𝔽)
    (hS : SendsAttachmentsTo 𝔽 c A M) {O : M.carrier} (hO : SendsEmptyTo 𝔽 S' M O)
    {Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (hΓ : IsPunctureMonodromyOf 𝔽 e j c A M Γ)
    {K : PlaneCoordinates (disksReading 𝔽) A.carrier} (Q : PlaneMultiplication K)
    (hQ : letI := balancedBraided hθ; Q.IsBalanced)
    (eB : readObj (diskData ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
      ⟨Disk2Op.planes 1, K.mem 1⟩ = PrOp.Fam.single A)
    (he : (K.one ⋙ oneEval eB).IsEquivalence)
    (hl : Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB))
    (η₁ : (K.ofDisk 𝔽).one ≅ planeIn hS) (η₂ : (K.ofDisk 𝔽).mult 2 ≅ labelsIn hS)
    (hmul : ∀ x : Fin 2 → A.carrier, Q.ofDisk.mul x =
      DiskFunctor.Elements.move ((K.ofDisk 𝔽).ofNatIso (readingMul hS η₁ η₂) x) pairBack) :
    PunctureReading h hc hp hθ M O fun a b => Γ (O ⊙ᵣ a) b := by
  let := balancedBraided hθ
  have := locallyCompactSpace_copy h hc
  let eS : readObj (familiesData 𝔽) ⟨Mfld2Op.single S', trivial⟩ = PrOp.Fam.single M :=
    readObj_single hS
  let ν := valueCocone hA Q hQ eB he hl h hc eS hK
  let κ := readingComparison hA Q hQ eB he hl (copyMap h hc) eS
    (isUniversal_valueRestricted hA h eS j hK).isLinearLeg
  let y₀ : TamePlanes S' 0 := ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  have hact : PrTensor.IsCocontinuousMultilinear k (PrTensor.PrOp.Fam.uncurry₂
      (MonoidalRightAction.curriedAction A.carrier M.carrier).flip) := hS.act
  obtain ⟨ω, P, R, g, hg, p, hpg, hlaws⟩ :=
    exists_twistedLaws hc hp hS h𝔽 η₁ η₂ hmul hΓ hO y₀ ν κ
  exact ⟨isCocontinuousBilinear_curriedAction hact, ν,
    isFactorizationHomology_valueCocone hA Q hQ eB he hl h hc eS hK, ω, _, P, R, g, hg, p, hpg,
    hlaws⟩

/-- **The reading at a puncture** of a factorization homology with the module of attaching along
the collar, the object of the empty surface and the monodromy. -/
theorem punctureReading_of_isPunctureMonodromyOf {O : M.carrier}
    {Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}
    (hM : IsIntervalModuleOf 𝔽 c A θ M) (hO : IsDistinguishedObject 𝔽 S' M O)
    (hΓ : IsPunctureMonodromyOf 𝔽 e j c A M Γ) :
    PunctureReading h hc hp hθ M O fun a b => Γ (O ⊙ᵣ a) b := by
  let := balancedBraided hθ
  obtain ⟨⟨hA, ⟨h𝔽, -⟩, hK⟩, hS, -⟩ := hM
  obtain ⟨K, eB, Q, η₁, η₂, hQ, ⟨he, hl⟩, hmul⟩ :=
    exists_isBalanced_readingMul hS hA fun _ => rfl
  exact punctureReading_of_labels hθ h hc hp h𝔽 hA.1 hK hS hO.2 hΓ Q hQ eB he hl η₁ η₂ hmul

end FactorizationHomology.Bridge.Puncture

end
