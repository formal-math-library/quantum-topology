import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Statements
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Assembly
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Algebra
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Hypotheses
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Fibres
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.JointPath
import Canon.Lemmas.FactorizationHomology.IntervalModuleAdjoint

/-!
# The moduli algebra of the surface of a gluing pattern: assembly

The statement about the moduli algebra of the surface of a gluing pattern is reduced to the
existence of a factorization homology with its interval module and distinguished object, and to
a reading of any such as a disc cocone with an action at a tidy joint.

* `FactorizationHomology.Bridge.ModuleOfPattern`: what is assumed of `𝔽`, `F`, `M` and `O`.
* `FactorizationHomology.Bridge.JointReading`: the reading of `M` and `O` at a tidy joint.
* `FactorizationHomology.Bridge.nonempty_iso_internalEnd_algebra_of_readings`: the assembly.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction PrTensor
  InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open Canon (DiscConfiguration IsCocontinuousBilinear)

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k}
  [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {n : ℕ}

/-- The map `𝔽` with `F` is the factorization homology with coefficients in `(A, θ)`, the
category `M` its module at the marked interval of the surface of the pattern and `O` the
distinguished object of that surface. -/
def ModuleOfPattern (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (P : Surface.GluingPattern n)
    (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
    (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
      (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
    (M : Pr.{w, w, w + 1} k) [MonoidalRightAction A.carrier M.carrier] (O : M.carrier) : Prop :=
  F ≫ (underlying (PrOp.proj k)).ι = (underlying (Mfld2Op false).2).ι ≫ 𝔽 ∧
    IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k)
      ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) F ∧
    IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ ∧
    IsIntervalModuleOf 𝔽 (GluingPattern.markedInterval.{w + 1} P).2 A θ M ∧
    IsDistinguishedObject 𝔽 (GluingPattern.markedInterval.{w + 1} P).1 M O

/-- The category `M` with its action and the object `O` are read as a factorization homology by
disc cocones of the surface of the pattern, the action being joining at a tidy joint with the
associativity law up to automorphisms of the two factors. -/
def JointReading {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
    (P : Surface.GluingPattern n) [LocallyCompactSpace (ofPattern P).Surface]
    (M : Pr.{w, w, w + 1} k) [MonoidalRightAction A.carrier M.carrier] (O : M.carrier) : Prop :=
  letI := balancedBraided hθ
  IsCocontinuousBilinear k (curriedAction A.carrier M.carrier) ∧
    ∃ τ : Canon.DiscCocone k A.carrier (ofPr M).carrier (ofPattern P).orientation,
      τ.IsFactorizationHomology ∧ Nonempty (τ.distinguished ≅ O) ∧
      ∃ (J : Joint (ofPattern P).orientation)
        (Γ : Path J (Joint.ofMarked (ofPattern P).markedInterval))
        (T : JoiningIso J.toDiscJoining τ (curriedAction A.carrier M.carrier))
        (γ : Path ((DiscConfiguration.pair 0).precomp J.toDiscJoining.disc)
          ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
            (J.toDiscJoining.join 1 J.toDiscJoining.disc))),
        (∀ t, IsTidy (ofPattern P) (Γ t)) ∧ (∀ t, IsSteady (ofPattern P) (γ t)) ∧
        ∃ (Q : ∀ x, τ.distinguished ⊙ᵣ x ⟶ τ.distinguished ⊙ᵣ x)
          (R : 𝟭 A.carrier ≅ 𝟭 A.carrier), ∀ x y : A.carrier,
          (T.tensorIso γ x y).inv = (αᵣ τ.distinguished x y).hom ≫
            Q x ⊵ᵣ y ≫ (τ.distinguished ⊙ᵣ x) ⊴ᵣ R.hom.app y

/-- The moduli algebra of the surface of a gluing pattern is the algebra of the pattern, from the
existence of a factorization homology with its module and distinguished object, and from the
readings of all of them at a tidy joint. -/
theorem nonempty_iso_internalEnd_algebra_of_readings
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (habelian : ∃ h : Abelian A.carrier, h.toPreadditive = A.preadditive)
    (hrigid : ∀ x : A.carrier, IsFinitelyPresentable.{w} x →
      Nonempty (HasRightDual x) ∧ Nonempty (HasLeftDual x))
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ) (P : Surface.GluingPattern n)
    (hexists : ∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
      (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
        (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
      (M : Pr.{w, w, w + 1} k) (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier),
      ModuleOfPattern θ P 𝔽 F M O)
    (hread : haveI := locallyCompactSpace_surface P
      ∀ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
        (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
          (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
        (M : Pr.{w, w, w + 1} k) [MonoidalRightAction A.carrier M.carrier] (O : M.carrier),
        ModuleOfPattern θ P 𝔽 F M O → JointReading hθ P M O) :
    Nonempty (BraidedCategory.CoendAlgebra A.carrier) ∧
      (∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
          (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
            (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
          (M : Pr.{w, w, w+1} k) (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier),
        F ≫ (underlying (PrOp.proj k)).ι = (underlying (Mfld2Op false).2).ι ≫ 𝔽 ∧
          IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k)
            ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) F ∧
          IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ ∧
          IsIntervalModuleOf 𝔽 (GluingPattern.markedInterval.{w + 1} P).2 A θ M ∧
          IsDistinguishedObject 𝔽 (GluingPattern.markedInterval.{w + 1} P).1 M O) ∧
      ∀ F_A : BraidedCategory.CoendAlgebra A.carrier,
        ∃ _ : ∀ X : A.carrier, (tensorLeft X).IsLeftAdjoint,
          ∀ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
            (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
              (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
            (M : Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier M.carrier],
            F ≫ (underlying (PrOp.proj k)).ι = (underlying (Mfld2Op false).2).ι ≫ 𝔽 →
            IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k)
              ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) F →
            IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ →
            IsIntervalModuleOf 𝔽 (GluingPattern.markedInterval.{w + 1} P).2 A θ M →
            ∀ O : M.carrier,
              IsDistinguishedObject 𝔽 (GluingPattern.markedInterval.{w + 1} P).1 M O →
              ∃ _ : (MonoidalRightAction.actionLeft A.carrier O).IsLeftAdjoint,
                Nonempty (MonoidalRightAction.internalEnd O ≅ GluingPattern.algebra P F_A) ∧
                  Nonempty (M.carrier ≌ Mod A.carrier (GluingPattern.algebra P F_A).X) ∧
                  Nonempty (Mod A.carrier (GluingPattern.algebra P F_A).X ≌
                    Mod A.carrier (MonoidalRightAction.internalEnd (A := A.carrier) O).X) := by
  refine ⟨nonempty_coendAlgebra hA, hexists, fun F_A => ?_⟩
  obtain @⟨carrier, str, pre, lin, pres⟩ := A
  obtain ⟨h, hh⟩ : ∃ h : Abelian carrier, h.toPreadditive = pre := habelian
  subst hh
  have := monoidalPreadditive hA
  have := monoidalLinear hA
  have := isLeftAdjoint_tensorLeft hA
  have := isRigidCompactlyGenerated hA hrigid
  have := locallyCompactSpace_surface P
  let := balancedBraided hθ
  obtain ⟨G, b, e, hb, hend⟩ := exists_patternAlgebra_endgame k carrier (ofPattern P)
  obtain ⟨i⟩ := nonempty_algebra_iso P F_A hb
  refine ⟨inferInstance, fun 𝔽 F M _ h₁ h₂ h₃ h₄ O h₅ => ?_⟩
  have hadj := h₄.isLeftAdjoint_actionLeft O
  obtain ⟨hc, τ, hτ, ⟨ω⟩, J, Γ, T, γ, hΓ, hγ, htensor⟩ :=
    hread 𝔽 F M O ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨⟨j⟩, ⟨hD⟩, ⟨hB⟩⟩ := hend (D := ofPr M) hτ hc Γ hΓ T γ hγ ω htensor
  exact ⟨hadj, ⟨j ≪≫ i.symm⟩, ⟨hD.trans (nonempty_modEquiv i.symm).some⟩,
    ⟨(nonempty_modEquiv i).some.trans hB⟩⟩

end FactorizationHomology.Bridge
