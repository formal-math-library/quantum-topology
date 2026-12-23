/-
The reading of a factorization homology at the collar of a gluing pattern.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingTwice
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Assembly
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.PatternCocone
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.SmoothEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.CollarJoining

/-!
# The reading at the collar of a gluing pattern

The disc cocone of the surface of a gluing pattern in a factorization homology, with the action of
attaching along the collar, is joining at the joint of the collar: the joint moves through tidy
joints to the marked interval, the isotopy of associativity runs through steady pairs, and acting
twice is the associator up to automorphisms of the labels.

## Main results

* `FactorizationHomology.Bridge.planesDiscs_tameAssocPath`: the tame path as discs.
* `FactorizationHomology.Bridge.jointReading_of_labels`: the reading of the module and the object.
-/

universe w v u

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam
open scoped MonoidalRightAction
open Canon (DiscConfiguration swapFirst)

noncomputable section

namespace FactorizationHomology.Bridge

section Conjugate

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {E : Type*} [Category E]
  [MonoidalRightAction A E]

/-- Acting twice that is the associator up to twists stays so at an isomorphic object. -/
theorem exists_twists_conj {m m' : E} (v : m ≅ m')
    (T : ∀ a b : A, (m' ⊙ᵣ a) ⊙ᵣ b ≅ m' ⊙ᵣ (a ⊗ b))
    (T₀ : ∀ a b : A, (m ⊙ᵣ a) ⊙ᵣ b ≅ m ⊙ᵣ (a ⊗ b))
    (h : ∀ a b, (v.hom ⊵ᵣ a) ⊵ᵣ b ≫ (T a b).hom = (T₀ a b).hom ≫ v.hom ⊵ᵣ (a ⊗ b))
    (Q : ∀ a : A, m ⊙ᵣ a ⟶ m ⊙ᵣ a) (R : 𝟭 A ≅ 𝟭 A)
    (h₀ : ∀ a b, (T₀ a b).inv = (αᵣ m a b).hom ≫ Q a ⊵ᵣ b ≫ (m ⊙ᵣ a) ⊴ᵣ R.hom.app b) :
    ∃ (Q' : ∀ a : A, m' ⊙ᵣ a ⟶ m' ⊙ᵣ a) (R' : 𝟭 A ≅ 𝟭 A),
      ∀ a b, (T a b).inv = (αᵣ m' a b).hom ≫ Q' a ⊵ᵣ b ≫ (m' ⊙ᵣ a) ⊴ᵣ R'.hom.app b := by
  refine ⟨fun a => v.inv ⊵ᵣ a ≫ Q a ≫ v.hom ⊵ᵣ a, R, fun a b => ?_⟩
  have e : v.hom ⊵ᵣ (a ⊗ b) ≫ (T a b).inv = (T₀ a b).inv ≫ (v.hom ⊵ᵣ a) ⊵ᵣ b := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (h a b).symm
  have e' : (T a b).inv = v.inv ⊵ᵣ (a ⊗ b) ≫ (T₀ a b).inv ≫ (v.hom ⊵ᵣ a) ⊵ᵣ b := by
    rw [← e, ← Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  rw [e', h₀]
  simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.actionHomLeft_tensor,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalRightAction.action_exchange]
  rfl

end Conjugate

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- The tame path of associativity is, as discs, the steady path at the collar. -/
theorem planesDiscs_tameAssocPath
    (g : TamePlanes (GluingPattern.markedInterval.surface.{w + 1} P) 0) (t : unitInterval) :
    collarAssocPath.{w + 1} P t = planesDiscs P 2 (tameAssocPath g
      (GluingPattern.collarHom.{w + 1} P) (GluingPattern.isProperAtEnd_collarHom P) t).planes := by
  refine congrArg (planesDiscs P 2) ?_
  change ((attachPairPath _).trans (attachAssocPlanes _)) t =
    ((tamePairPath g _ _).trans (tameAssocPlanes g _ _) t).planes
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact congrArg (fun e : PlanesInto _ 1 => e.precomp (pairFamily _))
      (planes_attach_zero g _ (GluingPattern.isProperAtEnd_collarHom P)).symm
  · exact (precomp_assocStrips _ _).symm

variable {k : Type w} [Field k] {A : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
  {M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier M.carrier]
  {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k} {P}

/-- **The reading of the module and the distinguished object at the collar**, from a balanced
multiplication that is the tensor product at two strips. -/
theorem jointReading_of_labels [LocallyCompactSpace (ofPattern P).Surface]
    (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2)
    (hA : IsDiskAlgebra false false (PrOp.proj k) ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
    (hF : IsLeftKanExtendedFromDisk2.{w + 1, w} false false (PrOp.proj k) 𝔽)
    (hS : SendsAttachmentsTo 𝔽 (GluingPattern.collarHom.{w + 1} P) A M)
    {O : M.carrier}
    (hO : SendsEmptyTo 𝔽 (GluingPattern.markedInterval.surface.{w + 1} P) M O)
    {K : PlaneCoordinates (disksReading 𝔽) A.carrier} (Q : PlaneMultiplication K)
    (hQ : letI := balancedBraided hθ; Q.IsBalanced)
    (eB : readObj (diskData ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))
      ⟨Disk2Op.planes 1, K.mem 1⟩ = PrOp.Fam.single A)
    (he : (K.one ⋙ oneEval eB).IsEquivalence)
    (hl : Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB))
    (η₁ : (K.ofDisk 𝔽).one ≅ planeIn hS) (η₂ : (K.ofDisk 𝔽).mult 2 ≅ labelsIn hS)
    (hmul : ∀ x : Fin 2 → A.carrier, Q.ofDisk.mul x =
      DiskFunctor.Elements.move ((K.ofDisk 𝔽).ofNatIso (readingMul hS η₁ η₂) x) pairBack) :
    JointReading hθ P M O := by
  let := balancedBraided hθ
  obtain ⟨τ, hτ, hω, ⟨κ⟩⟩ := exists_patternCocone hA hF hS hO Q hQ eB he hl
  let hc := GluingPattern.isProperAtEnd_collarHom.{w + 1} P
  let L := DiscSystem.patternCollarLift.{w + 1} P
  let y₀ : TamePlanes (GluingPattern.markedInterval.surface.{w + 1} P) 0 :=
    ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  obtain ⟨γ₀, hγ₀, R₁, R₂, htensor⟩ :=
    exists_readingTensorAt_inv hS h𝔽 η₁ η₂ hc hmul y₀ L rfl
  have : ∀ r, (FundamentalGroupoid.map (DiscSystem.Map.toMap
      (S := (smoothModel (GluingPattern.markedInterval.surface.{w + 1} P) (K.ofDisk 𝔽).mem).system)
      (DiscSystem.smoothPatternMap.{w + 1} P) r)).IsEquivalence :=
    fun r => isEquivalence_smoothPatternMap P r
  let C := DiscElements.Beside.liftedIso Q.ofDisk (readingBeside hS h𝔽 η₁ hc L.join rfl)
  have hact : PrTensor.IsCocontinuousMultilinear k (PrTensor.PrOp.Fam.uncurry₂
      (MonoidalRightAction.curriedAction A.carrier M.carrier).flip) := hS.act
  refine ⟨isCocontinuousBilinear_curriedAction hact, τ, hτ, hω, collarJoint P, jointPath P,
    C.toJoiningIso τ κ, collarAssocPath.{w + 1} P, isTidy_jointPath P,
    isSteady_collarAssocPath P, ?_⟩
  exact exists_twists_conj (DiscSystem.JoinLift.LiftedIso.valueIso τ κ y₀ Fin.elim0
      (Canon.DiscEmbeddings.ext fun i => i.elim0))
    ((C.toJoiningIso τ κ).tensorIso (collarAssocPath.{w + 1} P))
    (C.tensorAt y₀ γ₀)
    (fun a b => C.tensorIso_square τ κ y₀ γ₀ (collarAssocPath.{w + 1} P)
      (fun t => (planesDiscs_tameAssocPath P y₀ t).trans
        (congrArg ((DiscSystem.smoothPatternMap.{w + 1} P).toMap 2) (hγ₀ t).symm)) a b)
    R₁ R₂ htensor

end FactorizationHomology.Bridge

end
