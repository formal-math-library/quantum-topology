import Canon.CraneYetter.Proofs.ConjectureProofs.Clauses
import Canon.CraneYetter.Proofs.ConjectureProofs.FramedTheory
import Canon.FusionFieldTheory.GradedVect.Proofs.Oriented.TheoryOfFixedPoint
import Canon.Lemmas.FusionFieldTheory.Closed.Manifold

/-!
# Oriented upgrades of the framed field theory of a pre-modular category

In the conjecture of Brochier, Jordan and Snyder an oriented field theory is an upgrade of the
framed field theory of a pre-modular category when it is a field theory of a homotopy fixed point
over it. By the cobordism hypothesis this holds as soon as its value at the point is the object
of the category. So the conjecture follows from, for every pre-modular category, one oriented
field theory with the object of the category as its value at the point and the Crane–Yetter
invariants as its values on closed manifolds; no such theory is constructed here.

## Main results

* `FurtherProofs.CraneYetter.exists_isTheoryOfFixedPoint`: the value at the point makes an
  oriented field theory an upgrade.
* `FurtherProofs.CraneYetter.conjecture_of_exists_orientedTheory`: the conjecture follows from
  oriented field theories with the right values.
-/

open CategoryTheory Simplicial Opposite HigherCat ConjectureProofs.CraneYetter
open scoped Manifold ContDiff

namespace FurtherProofs.CraneYetter

section Upgrade

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {X P : Type} [TopologicalSpace X]
  [TopologicalSpace P] [MulAction (Matrix.rotationGroup n) P]
  [ContinuousSMul (Matrix.rotationGroup n) P] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] {pr : P → X}
  {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}

/-- In positive dimension an oriented field theory whose value at a framed point is equivalent to
the value of a framed field theory is a field theory of a homotopy fixed point over that framed
field theory. -/
theorem exists_isTheoryOfFixedPoint (hn : 1 ≤ n) (hA : IsSymmetricMonoidalComplete A)
    (hφ : Bundle.IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Z : (symmMonoidalFun
      (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (Z₀ : (symmMonoidalFun (HigherBord.PBordFrGamma n n) A).Obj) (q : P)
    (hq : IsEquivalentObj (A.obj (1 : ℕ))
      ((HigherBord.PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle n E).proj (φ q))
        (φ q).snd A).app (op ⦋0⦌) Z)
      ((HigherBord.PBordFrGamma.evalPoint n A).app (op ⦋0⦌) Z₀)) :
    letI := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom n A
      (Matrix.rotationGroup.inclusion n)
    ∃ h : (homotopyFixedPoints
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (symmMonoidalFun (HigherBord.PBordFrGamma n n) A).core) _⦋0⦌,
      HigherBord.PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion n) E hφ Z h ∧
        SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h) =
          SSet.π₀.mk (X := (symmMonoidalFun (HigherBord.PBordFrGamma n n) A).core) Z₀ := by
  let _ := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom n A
    (Matrix.rotationGroup.inclusion n)
  obtain ⟨u⟩ := CobordismGeneral.StructureGroup.nonempty_homotopyFixedPoints_extSing
    (G := Matrix.rotationGroup n) hφ.2.1.1 hφ.2.1.2
  let h := (homotopyFixedPoints.precomp u).app (op ⦋0⦌)
    ((HigherBord.PBordStrGamma.toHomotopyFixedPoints (Matrix.rotationGroup.inclusion n) E hφ).app
      (op ⦋0⦌) Z)
  have hZ : HigherBord.PBordStrGamma.IsTheoryOfFixedPoint (Matrix.rotationGroup.inclusion n) E hφ
      Z h := ⟨u, rfl⟩
  have hc := isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ))
  exact ⟨h, hZ, FusionFieldTheory.π₀_mk_framedTheory_eq_of_isEquivalentObj hn hA _ _
    ((hc _ _).2 ((FusionFieldTheory.π₀_mk_evalPoint_of_isTheoryOfFixedPoint E
      (Matrix.rotationGroup.inclusion n) hφ Z h hZ q).symm.trans ((hc _ _).1 hq)))⟩

end Upgrade

/-- **What is left of the conjecture.** The conjecture follows when every model of `BrFus` has an
identification with `BrFus`, strict at the unit, through which every pre-modular category has, for
every classifying pair of the rotation group, an oriented field theory with these values: at some
framed point the object of the category, and on closed manifolds their state sums. -/
theorem conjecture_of_exists_orientedTheory (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (H : ∀ S : PrTensor.SubBrTens k, S.IsBrFus →
      ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4, IsSymmetricMonoidalComplete B →
        (∃ Q : PrTensor.BrTensPresentation S B,
          PrTensor.BrTensPresentation.IsStrictAtUnit Q) →
        ∃ (Q : PrTensor.BrTensPresentation S B)
          (hQ : PrTensor.BrTensPresentation.IsStrictAtUnit Q),
        ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
          [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C),
          TensorCat.IsPremodular k θ →
        ∀ (X : S.Obj) (I : C ⥤ X.1.carrier) [I.Braided] [I.Additive] [I.Linear k],
          PrTensor.IsIndCompletion I →
        ∀ {Y P : Type} [TopologicalSpace Y] [T2Space Y]
          [Topology.CWComplex (Set.univ : Set Y)] [TopologicalSpace P]
          [MulAction (Matrix.rotationGroup 4) P] [ContinuousSMul (Matrix.rotationGroup 4) P]
          (E : Y → Type) [∀ y, NormedAddCommGroup (E y)] [∀ y, InnerProductSpace ℝ (E y)]
          [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
          [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
          [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E]
          (pr : P → Y) (φ : P → (Bundle.orthonormalFrameBundle 4 E).TotalSpace),
          Bundle.IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
            Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ →
        ∃ Z : (symmMonoidalFun
            (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj,
          (∃ q : P, IsEquivalentObj (B.obj (1 : ℕ))
            ((HigherBord.PBordStrGamma.evalPoint ((Bundle.orthonormalFrameBundle 4 E).proj (φ q))
              (φ q).snd B).app (op ⦋0⦌) Z) (Q.obj X)) ∧
          ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
            [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [CompactSpace M]
            [BoundarylessManifold (𝓡∂ 4) M] (o : Manifold.Orientation (𝓡∂ 4) M)
            (T : TriangulationB M), T.IsOfClass (𝓡∂ 4) 1 →
            ∀ z : k, _root_.CraneYetter.IsStateSum k θ M o T z →
              ∀ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj
                  (1 : ℕ)).obj (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌,
                HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o →
                  PrTensor.BrTensPresentation.IsScalarValue Q hQ Z p z) :
    (∃ S : PrTensor.SubBrTens k, S.IsBrFus) ∧
      (∃ (Y P : Type) (_ : TopologicalSpace Y) (_ : T2Space Y)
          (_ : Topology.CWComplex (Set.univ : Set Y)) (_ : TopologicalSpace P)
          (_ : MulAction (Matrix.rotationGroup 4) P)
          (_ : ContinuousSMul (Matrix.rotationGroup 4) P)
          (E : Y → Type) (_ : ∀ y, NormedAddCommGroup (E y))
          (_ : ∀ y, InnerProductSpace ℝ (E y))
          (_ : TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E))
          (_ : FiberBundle (EuclideanSpace ℝ (Fin 4)) E)
          (_ : VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E)
          (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E)
          (pr : P → Y) (φ : P → (Bundle.orthonormalFrameBundle 4 E).TotalSpace),
          Bundle.IsClassifyingReduction
            (Matrix.rotationGroup.inclusion 4 :
              Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ) ∧
      (∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
          [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C),
        TensorCat.IsPremodular k θ →
          ∃ (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
            (_ : I.Linear k), PrTensor.IsIndCompletion I) ∧
      ∀ S : PrTensor.SubBrTens k, S.IsBrFus →
        (∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4,
          IsSymmetricMonoidalComplete B ∧
            ∃ Q : PrTensor.BrTensPresentation S B,
              PrTensor.BrTensPresentation.IsStrictAtUnit Q) ∧
        ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4, IsSymmetricMonoidalComplete B →
          (∃ Q : PrTensor.BrTensPresentation S B,
            PrTensor.BrTensPresentation.IsStrictAtUnit Q) →
          ∃ (Q : PrTensor.BrTensPresentation S B)
            (hQ : PrTensor.BrTensPresentation.IsStrictAtUnit Q),
          ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
            [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C),
            TensorCat.IsPremodular k θ →
          ∀ (X : PrTensor.BrTensCat k) (I : C ⥤ X.carrier) [I.Braided] [I.Additive]
            [I.Linear k], PrTensor.IsIndCompletion I →
          ∃ (hX : S.obj X) (Z₀ : (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).Obj),
            IsEquivalentObj (B.obj (1 : ℕ))
              ((HigherBord.PBordFrGamma.evalPoint 4 B).app (op ⦋0⦌) Z₀) (Q.obj ⟨X, hX⟩) ∧
            ∀ {Y P : Type} [TopologicalSpace Y] [T2Space Y]
              [Topology.CWComplex (Set.univ : Set Y)] [TopologicalSpace P]
              [MulAction (Matrix.rotationGroup 4) P]
              [ContinuousSMul (Matrix.rotationGroup 4) P]
              (E : Y → Type) [∀ y, NormedAddCommGroup (E y)]
              [∀ y, InnerProductSpace ℝ (E y)]
              [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
              [FiberBundle (EuclideanSpace ℝ (Fin 4)) E]
              [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
              [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E]
              (pr : P → Y) (φ : P → (Bundle.orthonormalFrameBundle 4 E).TotalSpace)
              (hφ : Bundle.IsClassifyingReduction
                (Matrix.rotationGroup.inclusion 4 :
                  Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ),
                letI := HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom 4 B
                  (Matrix.rotationGroup.inclusion 4)
                ∃ Z : (symmMonoidalFun
                    (HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) B).Obj,
                  (∃ h : (homotopyFixedPoints
                        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 4))
                        (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).core) _⦋0⦌,
                      HigherBord.PBordStrGamma.IsTheoryOfFixedPoint
                          (Matrix.rotationGroup.inclusion 4) E hφ Z h ∧
                        SSet.π₀.mk ((homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h) =
                          SSet.π₀.mk
                            (X := (symmMonoidalFun (HigherBord.PBordFrGamma 4 4) B).core) Z₀) ∧
                    ∀ (M : Type) [TopologicalSpace M] [T2Space M]
                      [SecondCountableTopology M]
                      [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
                      [CompactSpace M] [BoundarylessManifold (𝓡∂ 4) M]
                      (o : Manifold.Orientation (𝓡∂ 4) M),
                      (∃ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4
                          4).obj (1 : ℕ)).obj
                            (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌,
                          HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M o) ∧
                        (∃ T₀ : TriangulationB M, T₀.IsOfClass (𝓡∂ 4) 1) ∧
                          ∀ T₀ : TriangulationB M, T₀.IsOfClass (𝓡∂ 4) 1 →
                            (∃ z : k, _root_.CraneYetter.IsStateSum k θ M o T₀ z) ∧
                              ∀ z : k, _root_.CraneYetter.IsStateSum k θ M o T₀ z →
                                ∀ p : (((HigherBord.PBordStrGamma (EuclideanSpace ℝ (Fin 4))
                                    E 4 4).obj (1 : ℕ)).obj
                                      (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌,
                                  HigherBord.PBordStrGamma.IsClosedOrientedManifold pr φ p M
                                      o →
                                    PrTensor.BrTensPresentation.IsScalarValue Q hQ Z p z := by
  refine ⟨exists_isBrFus k, exists_isClassifyingReduction_rotationGroup,
    fun C _ _ _ _ _ _ θ hθ => exists_indCompletion_of_isPremodular k C θ hθ, fun S hS =>
      ⟨exists_model S hS, fun B hB hBQ => ?_⟩⟩
  obtain ⟨Q, hQ, hZ⟩ := H S hS B hB hBQ
  refine ⟨Q, hQ, fun C _ _ _ _ _ _ θ hθ X I _ _ _ hI => ?_⟩
  have : TensorCat.IsFusion k C := hθ.1
  obtain ⟨hX, Z₀, hZ₀, -⟩ := exists_framedTheory hS hB Q X I hI
  refine ⟨hX, Z₀, hZ₀, fun E _ _ _ _ _ _ pr φ hφ => ?_⟩
  obtain ⟨Z, ⟨q, hq⟩, hv⟩ := hZ C θ hθ ⟨X, hX⟩ I hI E pr φ hφ
  have hc := isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 (1 : ℕ))
  refine ⟨Z, exists_isTheoryOfFixedPoint E (by norm_num) hB hφ Z Z₀ q
    ((hc _ _).2 (((hc _ _).1 hq).trans ((hc _ _).1 hZ₀).symm)), fun M _ _ _ _ _ _ _ o => ?_⟩
  obtain ⟨hT, z, hz⟩ := exists_stateSum_forall_iff k θ hθ M o
  exact ⟨FusionFieldTheory.exists_isClosedOrientedManifold hφ o, hT, fun T hT' =>
    ⟨⟨z, (hz T hT' z).2 rfl⟩, fun z' hz' p hp => hv M o T hT' z' hz' p hp⟩⟩

end FurtherProofs.CraneYetter
