/-
The central Hopf monad of the representations of a Hopf algebra and the Drinfeld double.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Monad
import Canon.CategoryTheory.Monad.CentralHopfMonad.RMatrix
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.CategoryTheory.Monad.HopfMonad.RMatrixHom
import Canon.CategoryTheory.Monoidal.Center.Right
import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Hopf.FDRep.LeftDual

/-!
# Statements on the central Hopf monad of `H`-mod

For a finite-dimensional Hopf algebra `H` the central Hopf monad of `H`-mod, in the convention
of right half-braidings, is `D(H) ⊗_H -`, and the centre of `H`-mod is `D(H)`-mod.
-/

universe u

open TensorProduct

namespace Hopf.DrinfeldDouble

open CategoryTheory MonoidalCategory MonoidalOpposite

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The central Hopf monad of `H`-mod is the Drinfeld double. Right half-braidings
`X ⊗ V ⟶ V ⊗ X` are half-braidings of the monoidal opposite of `H`-mod, where the left dual of
`Y` is the right dual `Y∨` of `H`-mod, so that the coends there are `∫^Y Y ⊗ X ⊗ Y∨`. These
exist; `T = D(H) ⊗_H -` is a quasitriangular Hopf monad whose modules are isomorphic to
`D(H)`-mod as a braided category; the central monad is isomorphic to `T` as a quasitriangular
Hopf monad; and `V ↦ (V|_H, γ)`, `γ_X (x ⊗ v) = ∑ eⁱ v ⊗ eᵢ x`, is a braided isomorphism of
`D(H)`-mod with the centre over vector spaces, compatible with that isomorphism.

Catalogue: qt-thm-w-central-hopf-monad-of-h-mod-is-the-drinfeld-doub
First proved or stated (we believe): Drinfeld (1986), Quantum groups, and Majid (1991), Representations, duals and quantum doubles of monoidal categories (centre as D(H)-mod); Bruguières, Virelizier (2012), Quantum double of Hopf monads and categorical centers (Hopf monad form). -/
theorem centralHopfMonad_iso_doubleMonad :
    letI : LeftRigidCategory (FDRep k H) := FDRep.rigidCategory.toLeftRigidCategory
    letI := MonoidalOpposite.rightRigidCategory (FDRep k H)
    letI := fdRepBraidedCategory k H
    Nonempty (Centralizer (FDRep k H)ᴹᵒᵖ) ∧
    (∃ _ : (doubleMonad k H).IsHopfMonad,
      (doubleMonad k H).IsRMatrix
        (FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H)) ∧
      letI := Monad.Algebra.monoidalCategory (T := doubleMonad k H)
      ∃ b : BraidedCategory (doubleMonad k H).Algebra,
        (∀ M N : (doubleMonad k H).Algebra,
          (b.braiding M N).hom.f =
            FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H) M.A N.A ≫
              (N.a ⊗ₘ M.a)) ∧
        letI := b
        let K : FDRep k (DrinfeldDouble k H) ⥤ (doubleMonad k H).Algebra := Monad.comparison
          (FDRep.induceAdjunction (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))
        (∃ G : (doubleMonad k H).Algebra ⥤ FDRep k (DrinfeldDouble k H),
          K ⋙ G = 𝟭 _ ∧ G ⋙ K = 𝟭 _) ∧
        ∃ _ : K.Braided,
          FDRep.underlyingMap (Functor.LaxMonoidal.ε K).f = LinearMap.id ∧
          ∀ U V, FDRep.underlyingMap (Functor.LaxMonoidal.μ K U V).f = LinearMap.id) ∧
    ∀ Z : Centralizer (FDRep k H)ᴹᵒᵖ, Nonempty (Unique Z.Structure) ∧
      ∀ s : Z.Structure, ∃ (_ : s.toMonad.IsHopfMonad)
        (e : s.toMonad ≅ (doubleMonad k H).mop),
        s.toMonad.IsRMatrix s.rMatrix ∧
        Monad.IsQuasitriangularHom e.hom s.rMatrix
          (fun X Y => (FDRep.inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H)
            Y.unmop X.unmop).mop) ∧
        ∃ (γ : ∀ V, HalfBraiding ((FDRep.restrict
            (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).obj V))
          (hγ : ∀ {V W : FDRep k (DrinfeldDouble k H)} (f : V ⟶ W) (Y : (FDRep k H)ᴹᵒᵖ),
            (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
                mopFunctor _).map f ▷ Y ≫ ((γ W).β Y).hom =
              ((γ V).β Y).hom ≫ Y ◁ (FDRep.restrict
                (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙ mopFunctor _).map f),
          (∀ (n : ℕ) (b : Module.Basis (Fin n) k H) (V : FDRep k (DrinfeldDouble k H))
              (X : (FDRep k H)ᴹᵒᵖ) (x : X.unmop.V) (v : V.V),
            FDRep.underlyingMap ((γ V).β X).hom.unmop (x ⊗ₜ[k] v) =
              ∑ i, V.ρ (dualInclusion k H (b.coord i)) v ⊗ₜ[k] X.unmop.ρ (b i) x) ∧
          (∀ V : FDRep k (DrinfeldDouble k H),
            e.hom.app ((FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H) ⋙
                mopFunctor _).obj V) ≫
              ((Monad.comparison (FDRep.induceAdjunction
                (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H))).obj V).a.mop =
              Z.centerAction ⟨_, γ V⟩) ∧
          let F : FDRep k (DrinfeldDouble k H) ⥤ RightCenter (FDRep k H) :=
            MonoidalOpposite.liftToRightCenter
              (FDRep.restrict (inrBialgHom k H : H →ₐ[k] DrinfeldDouble k H)) γ hγ
          (∃ G : RightCenter (FDRep k H) ⥤ FDRep k (DrinfeldDouble k H),
            F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _) ∧
          ∃ _ : F.Braided,
            FDRep.underlyingMap (Functor.LaxMonoidal.ε F).unmop.f.unmop = LinearMap.id ∧
            ∀ U V,
              FDRep.underlyingMap (Functor.LaxMonoidal.μ F U V).unmop.f.unmop = LinearMap.id := sorry

end Hopf.DrinfeldDouble
