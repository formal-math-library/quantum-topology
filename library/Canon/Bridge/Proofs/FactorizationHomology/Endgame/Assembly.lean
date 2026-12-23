/-
The moduli algebra of a gluing pattern in any factorization homology with an action at a tidy
joint.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Algebra
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Tidy
import Canon.Other.Proofs.FactorizationHomology.BoundaryAction.Proofs
import Canon.PrTensor.OperadPairs

/-!
# The moduli algebra of a gluing pattern in any factorization homology

* `FactorizationHomology.Bridge.isCocontinuousBilinear_curriedAction`: an action cocontinuous and
  linear as a functor of families is so in each variable.
* `FactorizationHomology.Bridge.exists_patternAlgebra_endgame`: one pattern algebra is the algebra
  of internal endomorphisms of the distinguished object in every factorization homology of the
  surface with an action compared with joining at a tidy joint, and all three categories of modules
  and values are equivalent.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge

open Canon (BalancedBraided DiscConfiguration MarkedInterval PresentableLinearCategory
  IsCocontinuousBilinear IsRigidCompactlyGenerated IsPatternAlgebra)

/-- An action cocontinuous and linear as a functor of families is so in each variable. -/
theorem isCocontinuousBilinear_curriedAction {k : Type w} [CommRing k]
    {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
    [MonoidalRightAction A.carrier M.carrier]
    (h : PrTensor.IsCocontinuousMultilinear k (PrTensor.PrOp.Fam.uncurry₂
      (curriedAction A.carrier M.carrier).flip)) :
    IsCocontinuousBilinear k (curriedAction A.carrier M.carrier) where
  cocontinuousLinear_left a :=
    let ⟨h₁, h₂, h₃⟩ := PrTensor.PrOp.Fam.flip_obj_of_isCocontinuousMultilinear
      (curriedAction A.carrier M.carrier).flip h a
    ⟨h₁, h₂, h₃⟩
  cocontinuousLinear_right m :=
    let ⟨h₁, h₂, h₃⟩ := PrTensor.PrOp.Fam.obj_of_isCocontinuousMultilinear
      (curriedAction A.carrier M.carrier).flip h m
    ⟨h₁, h₂, h₃⟩

/-- The pattern algebra is the algebra of internal endomorphisms of the distinguished object in
every factorization homology of the surface whose action is compared with joining at a tidy
joint. -/
theorem exists_patternAlgebra_endgame (k : Type w) [Field k] (A : Type u) [Category.{v} A]
    [Abelian A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [BraidedCategory A] [BalancedBraided A] [IsRigidCompactlyGenerated k A]
    {n : ℕ} (Q : Canon.GluingPattern n) [LocallyCompactSpace Q.Surface] :
    ∃ (F : Canon.CoendAlgebra A) (a : Mon A)
      (e : Fin n → (({ X := F.pt, mon := F.monObj } : Mon A) ⟶ a)),
      IsPatternAlgebra Q F a e ∧
      ∀ {D : PresentableLinearCategory.{w, v, max u v} k} [MonoidalRightAction A D.carrier]
        {τ : Canon.DiscCocone k A D.carrier Q.orientation}, τ.IsFactorizationHomology →
        IsCocontinuousBilinear k (curriedAction A D.carrier) →
        ∀ {J : Joint Q.orientation} (Γ : Path J (Joint.ofMarked Q.markedInterval)),
          (∀ t, IsTidy Q (Γ t)) →
        ∀ (T : JoiningIso J.toDiscJoining τ (curriedAction A D.carrier))
          (γ : Path ((DiscConfiguration.pair 0).precomp J.toDiscJoining.disc)
            ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
              (J.toDiscJoining.join 1 J.toDiscJoining.disc))), (∀ t, IsSteady Q (γ t)) →
        ∀ {O : D.carrier} (_ : τ.distinguished ≅ O) [(actionLeft A O).IsLeftAdjoint],
          (∃ (P : ∀ x, τ.distinguished ⊙ᵣ x ⟶ τ.distinguished ⊙ᵣ x) (R : 𝟭 A ≅ 𝟭 A),
            ∀ x y : A, (T.tensorIso γ x y).inv = (αᵣ τ.distinguished x y).hom ≫
              P x ⊵ᵣ y ≫ (τ.distinguished ⊙ᵣ x) ⊴ᵣ R.hom.app y) →
          Nonempty (MonoidalRightAction.internalEnd (A := A) O ≅ a) ∧
            Nonempty (D.carrier ≌ Mod A a.X) ∧
            Nonempty (Mod A a.X ≌ Mod A (MonoidalRightAction.internalEnd (A := A) O).X) := by
  obtain ⟨D₀, σ, T₀, B, F, a, e, hσ, hB, ha, ⟨i⟩, ⟨hD₀⟩, -⟩ :=
    Canon.isModuliAlgebra_gluingPattern_proved k A Q
  refine ⟨F, a, e, ha, fun {D} _ {τ} hτ hc {J} Γ hΓ T γ hγ {O} ω _ htensor => ?_⟩
  obtain ⟨T', -, ht⟩ := exists_joinCoconeIso_of_isTidy Γ hΓ T γ hγ
  obtain ⟨⟨j⟩, ⟨hD⟩⟩ := exists_internalEnd_iso_of_isFactorizationHomology hσ T₀ hB hτ hc T' ω
    (by obtain ⟨P, R, h⟩ := htensor; exact ⟨P, R, fun x y => by rw [ht]; exact h x y⟩)
  exact ⟨⟨j ≪≫ i⟩, ⟨hD.trans hD₀⟩, nonempty_modEquiv (j ≪≫ i).symm⟩

end FactorizationHomology.Bridge
