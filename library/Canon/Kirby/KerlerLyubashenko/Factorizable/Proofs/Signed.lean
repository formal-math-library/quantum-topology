/-
Kerler–Lyubashenko functors of factorizable ribbon categories: factorisation.
-/
import Canon.Kirby.KerlerLyubashenko.Factorizable.Statements
import Canon.Kirby.KerlerLyubashenko.Proofs.Existence
import Canon.Kirby.KerlerLyubashenko.Proofs.Invariance
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Functor
import Canon.Lemmas.TensorCat.LyubashenkoEndExistence
import Canon.Lemmas.TensorCat.LyubashenkoEndFactorizing

/-!
# Kerler–Lyubashenko functors of factorizable categories: factorisation

The proof of `Kirby.kerlerLyubashenko_factorsThrough_signedCobordism`: the functor of a factorizing
pair factors through cobordisms with signatures, and through cobordisms up to powers of a scalar.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Kirby

/-- The functor of a factorizing pair factors through cobordisms with signatures.

Route: Kirby's theorem for cobordisms with boundary is `Kirby.boundaryFunctor_map_eq_iff`: two
2-handlebodies have the same front boundary just when their Kirby tangles are front boundary
equivalent.  A morphism of cobordisms with signature is a class of handlebodies, and framed unknots
realise every shift of signature (`Kirby.signedCobordism_fibres`).  The end exists in a finite
category (`CategoryTheory.RibbonCategory.LyubashenkoEnd.nonempty_of_isFiniteAbelian`), with its
integrals (`CategoryTheory.RibbonCategory.LyubashenkoEnd.exists_integral_cointegral`).  Shimizu's
theorem on trivial Müger centres enters as
`CategoryTheory.RibbonCategory.LyubashenkoEnd.copairing_integral_ne_zero` and gives the pair
(`CategoryTheory.RibbonCategory.LyubashenkoEnd.exists_isFactorizingPair`), the functor is
`Kirby.exists_kerlerLyubashenko_of_isTwoSidedIntegral`.  The values of a functor of a factorizing
pair change by powers of one nonzero scalar along equal front boundaries
(`Kirby.IsKerlerLyubashenko.exists_signatureAnomaly`), so it descends uniquely to those classes, and
to cobordisms up to powers of the scalar (`Kirby.IsKerlerLyubashenko.exists_factorisation`).
Departure: the algebraic presentation of both categories by Bobtcheva and Piergallini is not used;
functor and invariance come from diagrams. -/
theorem kerlerLyubashenko_factorsThrough_signedCobordism_proved
    (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [BraidedCategory C] [RightRigidCategory C]
    [RibbonCategory C] (hC : IsUnimodularCategory k C)
    (hF : TensorCat.HasTrivialMugerCenter C) :
    (∃ (_ : BraidedCategory StatementNotions.RelativeCobordismCat)
      (Φ : CobordismCat ⥤ StatementNotions.RelativeCobordismCat) (_ : Φ.Braided),
      Φ.IsEquivalence ∧ StatementNotions.IsFrontBoundary (boundaryFunctor.toFunctor ⋙ Φ) ∧
        ∀ s t : ℕ, FurtherTheory.IsCobordismBraiding s t
          (β_ (StatementNotions.RelativeCobordismCat.of s)
            (StatementNotions.RelativeCobordismCat.of t)).hom) ∧
    (∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
      signedBoundaryFunctor.map W = signedBoundaryFunctor.map W' ↔
        boundaryFunctor.map W = boundaryFunctor.map W' ∧
          HandlebodyCat.signature W = HandlebodyCat.signature W') ∧
    (signedBoundaryFunctor.Full ∧ Nonempty signedBoundaryFunctor.Braided) ∧
    (forgetSignature.Full ∧ signedBoundaryFunctor ⋙ forgetSignature = boundaryFunctor.toFunctor ∧
      ∀ {X Y : HandlebodyCat} (M : boundaryFunctor.obj X ⟶ boundaryFunctor.obj Y) (n : ℤ),
        ∃ W : X ⟶ Y, boundaryFunctor.map W = M ∧ HandlebodyCat.signature W = n) ∧
    Nonempty (RibbonCategory.LyubashenkoEnd C) ∧
    ∀ E : RibbonCategory.LyubashenkoEnd C,
      (∃ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedIntegral l ∧ E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
          E.IsFactorizingPair l L) ∧
      ∀ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedIntegral l → E.IsTwoSidedCointegral L → L ≫ l = 𝟙 (𝟙_ C) →
        E.IsFactorizingPair l L →
          (∃ (J : HandlebodyCat ⥤ C) (_ : J.Braided), IsKerlerLyubashenko J E l L) ∧
          ∀ (J : HandlebodyCat ⥤ C) [J.Braided], IsKerlerLyubashenko J E l L →
            ∃ (J₃ : SignedCobordismCat ⥤ C) (_ : J₃.Braided)
              (h : signedBoundaryFunctor ⋙ J₃ = J),
              NatTrans.IsMonoidal (eqToHom h) ∧
              (∀ G : SignedCobordismCat ⥤ C, signedBoundaryFunctor ⋙ G = J → G = J₃) ∧
              ∃ δ : k, δ ≠ 0 ∧
                (∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
                  boundaryFunctor.map W = boundaryFunctor.map W' →
                    HandlebodyCat.signature W' = HandlebodyCat.signature W + 1 →
                      J₃.map (signedBoundaryFunctor.map W') =
                        δ • J₃.map (signedBoundaryFunctor.map W)) ∧
                ∃ F : CobordismCat ⥤ CategoryTheory.Quotient (scalarPowerRel (C := C) δ),
                  boundaryFunctor.toFunctor ⋙ F =
                    J ⋙ CategoryTheory.Quotient.functor (scalarPowerRel (C := C) δ) :=
  ⟨StatementNotions.exists_equivalence_relativeCobordismCat,
    signedCobordism_fibres.1, signedCobordism_fibres.2.1, signedCobordism_fibres.2.2,
    RibbonCategory.LyubashenkoEnd.nonempty_of_isFiniteAbelian k C,
    fun E => ⟨(E.exists_isFactorizingPair k hC hF).1,
      fun _ _ hl hL hLl hf => ⟨exists_kerlerLyubashenko_of_isTwoSidedIntegral k hl hL hLl,
        fun _ _ hJ => hJ.exists_factorisation k hf⟩⟩⟩

end Kirby
