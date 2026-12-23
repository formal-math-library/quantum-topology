/-
The moduli algebra of the surface of a gluing pattern: the proof.
-/
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Statements
import Canon.Bridge.Proofs.FactorizationHomology.Existence.CoefficientPattern
import Canon.Bridge.Proofs.FactorizationHomology.Existence.CoefficientReadings
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Assembly
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CollarReading

/-!
# The moduli algebra of the surface of a gluing pattern: proof

The proof of `GluingPattern.nonempty_iso_internalEnd_algebra`: a factorization homology exists
with its interval module and distinguished object, and every one of them is read at the collar of
the pattern as a cocone on its discs with the action, where it is compared with the modules over
the algebra of the pattern.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj FactorizationHomology PrTensor
  InfinityCat

namespace GluingPattern

-- the morphisms of simplicial sets as in the statement, whatever the imports
attribute [local instance 10000] CategoryStruct.toQuiver

/-- **The moduli algebra of the surface of a gluing pattern is the algebra of the pattern**
(Ben-Zvi, Brochier and Jordan, Theorem 5.14).

Route: departs from the source, which cuts the surface into a disc and handles, applies excision
(its (5.2)), Proposition 4.15 and Theorem 4.13, and reads the cross relations of the handles from
the braiding.  No excision, no relative tensor product and neither of these results are used here.
The modules over the algebra of the pattern are shown directly to be universal among cocones on the
discs of the surface, with the evaluation of free modules as action
(`Canon.isModuliAlgebra_gluingPattern_proved`).  Existence of factorization homology with
coefficients in `(A, θ)` is the extension from families of planes
(`FactorizationHomology.Bridge.PlanesPseudo.exists_moduleOfPattern`).  Any factorization homology
with its interval module and distinguished object restricts to such a universal cocone with the
action as joining at the collar, up to automorphisms of the two factors
(`FactorizationHomology.Bridge.jointReading_of_moduleOfPattern`), so uniqueness of universal
cocones identifies the internal endomorphisms of the distinguished object with the algebra
(`FactorizationHomology.Bridge.nonempty_iso_internalEnd_algebra_of_readings`). -/
theorem nonempty_iso_internalEnd_algebra_proved {k : Type w} [Field k] (A : Pr.{w, w, w+1} k)
    [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
    [BraidedCategory A.carrier]
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (habelian : ∃ h : Abelian A.carrier, h.toPreadditive = A.preadditive)
    (hrigid : LFPCat.IsRigid (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) (hθ : TensorCat.IsTwist θ) {n : ℕ}
    (P : Surface.GluingPattern n) :
    Nonempty (BraidedCategory.CoendAlgebra A.carrier) ∧
      (∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)
          (F : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
            (underlying (PrOp.proj.{w} k) : SSet.{w + 2}))
          (M : Pr.{w, w, w+1} k) (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier),
        F ≫ (underlying (PrOp.proj k)).ι = (underlying (Mfld2Op false).2).ι ≫ 𝔽 ∧
          IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k)
            ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) F ∧
          IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ ∧
          IsIntervalModuleOf 𝔽 (markedInterval.{w + 1} P).2 A θ M ∧
          IsDistinguishedObject 𝔽 (markedInterval.{w + 1} P).1 M O) ∧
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
            IsIntervalModuleOf 𝔽 (markedInterval.{w + 1} P).2 A θ M →
            ∀ O : M.carrier, IsDistinguishedObject 𝔽 (markedInterval.{w + 1} P).1 M O →
              ∃ _ : (MonoidalRightAction.actionLeft A.carrier O).IsLeftAdjoint,
                Nonempty (MonoidalRightAction.internalEnd O ≅ algebra P F_A) ∧
                  Nonempty (M.carrier ≌ Mod A.carrier (algebra P F_A).X) ∧
                  Nonempty (Mod A.carrier (algebra P F_A).X ≌
                    Mod A.carrier (MonoidalRightAction.internalEnd (A := A.carrier) O).X) := by
  obtain ⟨_, ⟨D⟩⟩ := Bridge.exists_standardReadings_coefficientPlanes hA hθ
  have hduals : ∀ x : A.carrier, IsFinitelyPresentable.{w} x →
      Nonempty (HasRightDual x) ∧ Nonempty (HasLeftDual x) := fun x hx =>
    ⟨(hrigid x hx).1.elim fun y hy => hy.elim fun p => ⟨{ rightDual := y, exact := p }⟩,
      (hrigid x hx).2.elim fun y hy => hy.elim fun p => ⟨{ leftDual := y, exact := p }⟩⟩
  exact Bridge.nonempty_iso_internalEnd_algebra_of_readings hA habelian hduals hθ P
    (Bridge.PlanesPseudo.exists_moduleOfPattern _
      (Bridge.hasSelections_coefficientPlanes hA hθ) D hθ P)
    (Bridge.jointReading_of_moduleOfPattern hθ P)

end GluingPattern
