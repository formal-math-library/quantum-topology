/-
The inserted objects whose endomorphisms are no Hamiltonian reduction.
-/
import Canon.FactorizationHomology.MarkedPointModule.Proofs
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Counterexample
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Presentable
import Canon.FactorizationHomology.MarkedPointModule.Proofs.RoundSphere
import Canon.Lemmas.FactorizationHomology.PlaneObject

/-!
# Not every inserted object gives a Hamiltonian reduction

The theorem `FactorizationHomology.nonempty_end_linearEquiv_reduction` describes the endomorphisms
of an object `N` inserted at a marked point when `N` is projective over the coefficients.  Without
this hypothesis the description is false, even for compact objects: on the sphere, with
coefficients in the graded vector spaces and in the graded representations of the integers, it
fails for a sum of a character and the group algebra.

* `FactorizationHomology.exists_isEmpty_end_linearEquiv`: the endomorphisms of the inserted object
  are then not even in linear bijection with the invariants.
* `FactorizationHomology.not_forall_isHamiltonianReduction`: the description is false for some
  compact objects.
* `FactorizationHomology.not_nonempty_end_linearEquiv_reduction`: the negation of the whole theorem
  for all objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction PrTensor
  InfinityCat FurtherNotions.ModuliAlgebra

namespace FactorizationHomology

open GradedShift

attribute [local instance] gradedBraided loopsAction

/-- The distinguished object of the plane is not zero and has the scalars as endomorphisms. -/
theorem GradedShift.end_of_isDistinguishedObject {𝔽 : (Mfld2Op.{1} false).1 ⟶ PrOp.{0} ℂ}
    {θ : 𝟭 Graded ≅ 𝟭 Graded} (h : IsDiskAlgebraOf ((Disk2Op.{1} false false).ι ≫ 𝔽) graded θ)
    {M : Pr.{0, 0, 1} ℂ} {O : M.carrier}
    (hO : IsDistinguishedObject 𝔽 (Surface.plane.{1} false) M O) :
    𝟙 O ≠ 0 ∧ ∀ f : O ⟶ O, ∃ z : ℂ, f = z • 𝟙 O := by
  have e := eq_of_isDistinguishedObject_plane h hO
  obtain rfl : M = graded := congrArg Sigma.fst e
  obtain rfl : O = 𝟙_ Graded := eq_of_heq (Sigma.mk.inj e).2
  refine ⟨fun h => one_ne_zero (α := ℂ) (LinearMap.congr_fun (congrArg lin h) (1 : ℂ)), fun f => ?_⟩
  let z : ℂ := lin f (1 : ℂ)
  exact ⟨z, lin_ext (LinearMap.ext_ring (mul_one z).symm)⟩

/-- **The endomorphisms of an inserted object need not be in linear bijection with the invariants**:
on the sphere, with coefficients in the graded vector spaces and with the graded representations of
the integers at the point, for some compact object `N` there is no such bijection. -/
theorem exists_isEmpty_end_linearEquiv (F : BraidedCategory.CoendAlgebra Graded)
    {e : Surface.plane.{1} false ⟶ roundSphere}
    {c : Surface.plane.{1} false ⟶ Surface.plane.{1} false}
    {𝔽 : (Mfld2Op.{1} false).1 ⟶ PrOp.{0} ℂ} {M : Pr.{0, 0, 1} ℂ}
    [MonoidalRightAction Graded M.carrier] {O : M.carrier} {θ : 𝟭 Graded ≅ 𝟭 Graded}
    (hM : IsIntervalModuleOf 𝔽 c graded θ M)
    (hO : IsDistinguishedObject 𝔽 (Surface.plane.{1} false) M O)
    {𝔾 : (Mkd2Op.{1}).1 ⟶ PrOp.{0} ℂ} {D : Pr.{0, 0, 1} ℂ} {i : (Loops ⥤ Graded) ⥤ D.carrier}
    (hi : IsPointPushforward 𝔾 e loops D i) (_ : (actionLeft Graded O).IsLeftAdjoint)
    (momentMap : F.toMon ⟶ internalEnd O) :
    ∃ N : Loops ⥤ Graded, IsFinitelyPresentable.{0} N ∧
      ∀ (_ : (actionLeft Graded N).IsLeftAdjoint)
        (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N)),
        IsMomentMap F N monodromy.aut ρ.hom →
          IsEmpty (End (i.obj N) ≃ₗ[ℂ] (𝟙_ Graded ⟶ (Bimod.relTensor momentMap ρ).X)) := by
  obtain ⟨_, ⟨_, hact, _⟩, _⟩ := hM.2.1
  have hlin := (PrOp.Fam.obj_of_isCocontinuousMultilinear (B := graded) (D := M)
    (curriedAction Graded M.carrier).flip hact O).2.1
  have : (actionLeft Graded O).Linear ℂ := hlin
  obtain ⟨⟨_, _, _⟩, -⟩ := hi
  obtain ⟨hO₁, hO₂⟩ := end_of_isDistinguishedObject hM.1.1 hO
  exact GradedShift.exists_isEmpty_end_linearEquiv hO₁ hO₂ i momentMap

/-- **The endomorphisms of an inserted object are not always a Hamiltonian reduction**: our reading of clause (2)
of Theorem 5.4 of Ben-Zvi, Brochier and Jordan fails in Lean for some compact objects `N` that are not
projective over the coefficients. -/
theorem not_forall_isHamiltonianReduction : ¬ ∀ {k : Type} [Field k] (A : Pr.{0, 0, 1} k)
    [IsLocallyFinitelyPresentable.{0} A.carrier] [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] [HasCoequalizers A.carrier]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{0, 0, 1} k)],
    Nonempty (Abelian A.carrier) → LFPCat.IsRigid (⟨⟨A.carrier⟩⟩ : LFPCat.{0, 0, 1} k) →
    ∀ θ : 𝟭 A.carrier ≅ 𝟭 A.carrier, TensorCat.IsTwist θ →
    ∀ (S : Surface.{1} false) [CompactSpace S] [ConnectedSpace S]
      [BoundarylessManifold S.corners S] (e : Surface.plane.{1} false ⟶ S)
      (S' : Surface.{1} false) (j : S' ⟶ S) (c : Surface.plane.{1} false ⟶ S'),
      Surface.IsPlaneBesidePuncture e j c →
      ∀ (F : BraidedCategory.CoendAlgebra A.carrier)
        (𝔽 : (Mfld2Op.{1} false).1 ⟶ PrOp.{0} k) (M : Pr.{0, 0, 1} k)
        [MonoidalRightAction A.carrier M.carrier] (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a),
        IsDiskAlgebraOf ((Disk2Op.{1} false false).ι ≫ 𝔽) A θ →
        IsIntervalModuleOf 𝔽 c A θ M → IsDistinguishedObject 𝔽 S' M O →
        IsPunctureMonodromyOf 𝔽 e j c A M Γ →
        ∃ (_ : (actionLeft A.carrier O).IsLeftAdjoint) (momentMap : F.toMon ⟶ internalEnd O),
          ∀ (𝕄 : Pr.{0, 0, 1} k) [MonoidalRightAction A.carrier 𝕄.carrier]
            [Pr.IsRightModuleCategory k A 𝕄]
            (E : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier)
            (φ : 𝟭 𝕄.carrier ≅ 𝟭 𝕄.carrier) (𝔾 : (Mkd2Op.{1}).1 ⟶ PrOp.{0} k)
            (D : Pr.{0, 0, 1} k) (i : 𝕄.carrier ⥤ D.carrier),
            IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ → IsPointPushforward 𝔾 e 𝕄 D i →
            ∀ N : 𝕄.carrier, IsFinitelyPresentable.{0} N →
              ∃ (_ : (actionLeft A.carrier N).IsLeftAdjoint)
                (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N)),
                IsMomentMap F N E.aut ρ.hom ∧
                  Bimod.IsHamiltonianReduction k (End (i.obj N))ᵐᵒᵖ momentMap ρ := by
  intro H
  obtain ⟨e, j, c, hc⟩ := exists_isPlaneBesidePuncture_roundSphere.{1}
  obtain ⟨⟨𝔽, M, _, O, Γ, -, -, hM, hO, hΓ, -⟩, ⟨F⟩, -⟩ :=
    nonempty_end_linearEquiv_reduction_proved graded nonempty_abelian_graded isRigid_graded
      (Iso.refl _) isTwist_refl roundSphere e (Surface.plane false) j c hc
  obtain ⟨𝔾, D, i, h𝔾, hi⟩ := Bridge.exists_isMarkedFactorizationHomologyOf graded isTwist_refl e
    loops monodromy turn isBalancedBy_turn
  obtain ⟨h, momentMap, hred⟩ := H graded nonempty_abelian_graded isRigid_graded (Iso.refl _)
    isTwist_refl roundSphere e (Surface.plane false) j c hc F 𝔽 M O Γ hM.1.1 hM hO hΓ
  obtain ⟨N, hN, hN'⟩ := exists_isEmpty_end_linearEquiv F hM hO hi h momentMap
  obtain ⟨h', ρ, hρ, -, -, ε, -⟩ := hred loops monodromy turn 𝔾 D i h𝔾 hi N hN
  exact (hN' h' ρ hρ).false (MulOpposite.opLinearEquiv ℂ ≪≫ₗ ε)

/-- **Our reading of Theorem 5.4 of Ben-Zvi, Brochier and Jordan fails in Lean when asked of all objects `N`**: the negation of
`FactorizationHomology.nonempty_end_linearEquiv_reduction` without the hypothesis that the internal
Hom of `N` is cocontinuous. -/
theorem not_nonempty_end_linearEquiv_reduction : ¬ ∀ {k : Type} [Field k] (A : Pr.{0, 0, 1} k)
    [IsLocallyFinitelyPresentable.{0} A.carrier] [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier] [Pr.IsTensorCategory k A] [HasCoequalizers A.carrier]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : A.carrier, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{0, 0, 1} k)]
    (_ : Nonempty (Abelian A.carrier))
    (_ : LFPCat.IsRigid (⟨⟨A.carrier⟩⟩ : LFPCat.{0, 0, 1} k))
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (_ : TensorCat.IsTwist θ)
    (S : Surface.{1} false) [CompactSpace S] [ConnectedSpace S]
    [BoundarylessManifold S.corners S] (e : Surface.plane.{1} false ⟶ S)
    (S' : Surface.{1} false) (j : S' ⟶ S) (c : Surface.plane.{1} false ⟶ S')
    (_ : Surface.IsPlaneBesidePuncture e j c),
    (∃ (𝔽 : (Mfld2Op.{1} false).1 ⟶ PrOp.{0} k) (M : Pr.{0, 0, 1} k)
        (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a) (D : Pr.{0, 0, 1} k)
        (OS : D.carrier),
        IsIntervalModuleOf 𝔽 c A θ M ∧ IsDistinguishedObject 𝔽 S' M O ∧
          IsPunctureMonodromyOf 𝔽 e j c A M Γ ∧ IsDistinguishedObject 𝔽 S D OS) ∧
      Nonempty (BraidedCategory.CoendAlgebra A.carrier) ∧
      ∀ (F : BraidedCategory.CoendAlgebra A.carrier)
        (𝔽 : (Mfld2Op.{1} false).1 ⟶ PrOp.{0} k) (M : Pr.{0, 0, 1} k)
        [MonoidalRightAction A.carrier M.carrier] (O : M.carrier)
        (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a),
        IsIntervalModuleOf 𝔽 c A θ M → IsDistinguishedObject 𝔽 S' M O →
        IsPunctureMonodromyOf 𝔽 e j c A M Γ →
        ∃ (_ : (actionLeft A.carrier O).IsLeftAdjoint) (momentMap : F.toMon ⟶ internalEnd O),
          (∀ momentMap' : F.toMon ⟶ internalEnd O,
              (∃ G : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a,
                IsConjugateAt O Γ G ∧ IsMomentMap F O G momentMap'.hom) ↔ momentMap' = momentMap) ∧
          (∀ (D : Pr.{0, 0, 1} k) (OS : D.carrier), IsDistinguishedObject 𝔽 S D OS →
            ∃ ε : F.toMon ⟶ Mon.trivial A.carrier,
              (∀ ε' : F.toMon ⟶ Mon.trivial A.carrier, F.IsCounit ε' ↔ ε' = ε) ∧
                Bimod.IsHamiltonianReduction k (End OS)ᵐᵒᵖ momentMap ε) ∧
          ∀ (𝕄 : Pr.{0, 0, 1} k) [MonoidalRightAction A.carrier 𝕄.carrier]
            [Pr.IsRightModuleCategory k A 𝕄]
            (E : TensorCat.BraidedModuleCategory A.carrier 𝕄.carrier),
            (∃ (D : Pr.{0, 0, 1} k) (T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier),
              Supplements.IsAnnulusTensorProduct k Γ E T) ∧
            (∀ φ, E.IsBalancedBy θ φ → ∃ (𝔾 : (Mkd2Op.{1}).1 ⟶ PrOp.{0} k)
              (D : Pr.{0, 0, 1} k) (i : 𝕄.carrier ⥤ D.carrier),
              IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ ∧ IsPointPushforward 𝔾 e 𝕄 D i) ∧
            (∀ φ (𝔾 : (Mkd2Op.{1}).1 ⟶ PrOp.{0} k) (D : Pr.{0, 0, 1} k)
              (i : 𝕄.carrier ⥤ D.carrier), IsMarkedFactorizationHomologyOf 𝔾 A θ 𝕄 E φ →
              IsPointPushforward 𝔾 e 𝕄 D i → ∃ T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier,
                Supplements.IsAnnulusTensorProduct k Γ E T ∧ Nonempty (T.obj O ≅ i)) ∧
            ∀ N : 𝕄.carrier, ∃ (_ : (actionLeft A.carrier N).IsLeftAdjoint)
              (ρ : F.toMon ⟶ Mon.braidedOpposite (internalEnd N)),
              (∀ ρ' : F.toMon ⟶ Mon.braidedOpposite (internalEnd N),
                  IsMomentMap F N E.aut ρ'.hom ↔ ρ' = ρ) ∧
                ∀ (D : Pr.{0, 0, 1} k) (T : M.carrier ⥤ 𝕄.carrier ⥤ D.carrier)
                  (i : 𝕄.carrier ⥤ D.carrier), Supplements.IsAnnulusTensorProduct k Γ E T →
                  Nonempty (T.obj O ≅ i) →
                  Bimod.IsHamiltonianReduction k (End (i.obj N))ᵐᵒᵖ momentMap ρ := by
  intro H
  refine not_forall_isHamiltonianReduction fun A _ _ _ _ _ _ _ _ ha hr θ hθ S _ _ _ e S' j c hc F 𝔽
    M _ O Γ _ hM hO hΓ => ?_
  obtain ⟨h, μ, -, -, hμ⟩ := (H A ha hr θ hθ S e S' j c hc).2.2 F 𝔽 M O Γ hM hO hΓ
  refine ⟨h, μ, fun 𝕄 _ _ E φ 𝔾 D i h𝔾 hi N _ => ?_⟩
  obtain ⟨-, -, hT, hN⟩ := hμ 𝕄 E
  obtain ⟨T, hT, hi⟩ := hT φ 𝔾 D i h𝔾 hi
  obtain ⟨h', ρ, hρ, hred⟩ := hN N
  exact ⟨h', ρ, (hρ ρ).2 rfl, hred D T i hT hi⟩

end FactorizationHomology

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
