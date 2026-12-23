/-
Kerler–Lyubashenko functors of factorizable ribbon categories.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoNormalization
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Unimodular
import Canon.FurtherTheory.CobordismBraiding
import Canon.Kirby.KerlerLyubashenko
import Canon.Kirby.SignedCobordismCategory
import Canon.StatementNotions.FrontBoundary
import Canon.TensorCat.Centralizer
import Mathlib.CategoryTheory.Simple
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Kerler–Lyubashenko functors of factorizable categories

When the Müger centre of a unimodular finite ribbon tensor category is trivial, an integral and a
cointegral can be normalised against the copairing of the end.  The Kerler–Lyubashenko functors of
such a pair see the front boundary and the signature only, so they factor through cobordisms with
signatures; forgetting the signature costs powers of one scalar.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Kirby

/-- A Kerler–Lyubashenko functor of a factorizable category sees the front boundary and the
signature only.  Front boundaries are compared as 3-dimensional relative cobordisms up to
homeomorphism: the first clause says that the boundary functor takes each 2-handlebody to its
geometric front boundary, up to a braided equivalence, for the braiding of relative cobordisms in
which two identity cobordisms cross.

For a factorizable unimodular finite ribbon tensor category over an algebraically closed field
the end `E` has an integral and a cointegral with value one that form a factorizing pair.  Every
nonzero integral has a cointegral with value one, and a multiple by a scalar `a ≠ 0` that belongs to
a factorizing pair; it has a Kerler–Lyubashenko functor.  Let `J` be any such functor of any nonzero
integral.  On two 2-handlebodies with the same front boundary and the same signature its values
differ by a power of `a²`.  They are equal for all such 2-handlebodies if the integral itself
belongs to a factorizing pair, and for no other integral.

Catalogue: qt-thm-w-factorizable-kerlerlyubashenko-functors-on-2-han
Convention: equality for every nonzero integral is false: `Checks.KerlerLyubashenko.not_forall_map_eq_of_boundary_of_signature` shows that the claim, as we read and formalise it, fails in Lean, as over complex vector spaces the pair `(2, 1/2)` separates two trades. Equality is claimed exactly when integral and cointegral satisfy axiom `(f)` of a factorizable algebra besides having value one; this fixes a nonzero integral up to sign.
First proved or stated (we believe): Beliakova, De Renzi (2021), Kerler–Lyubashenko functors on 4-dimensional 2-handlebodies [dependence on boundary and signature]; Kerler (1996), Genealogy of nonperturbative quantum-invariants of 3-manifolds: the surgical family [factorizing pair, in dual form]. -/
theorem kerlerLyubashenko_map_eq_of_boundary_of_signature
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
    Nonempty (RibbonCategory.LyubashenkoEnd C) ∧
    ∀ E : RibbonCategory.LyubashenkoEnd C,
      (∃ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedIntegral l ∧ E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
          E.IsFactorizingPair l L) ∧
      (∀ l : E.obj ⟶ 𝟙_ C, E.IsTwoSidedIntegral l → l ≠ 0 →
        ∃ L : 𝟙_ C ⟶ E.obj, E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
          ∃ a : k, a ≠ 0 ∧ E.IsFactorizingPair (a • l) (a⁻¹ • L)) ∧
      ∀ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedIntegral l → E.IsTwoSidedCointegral L → L ≫ l = 𝟙 (𝟙_ C) →
          (∃ (J : HandlebodyCat ⥤ C) (_ : J.Braided), IsKerlerLyubashenko J E l L) ∧
          ∀ (J : HandlebodyCat ⥤ C) [J.Braided], IsKerlerLyubashenko J E l L →
            (∀ a : k, a ≠ 0 → E.IsFactorizingPair (a • l) (a⁻¹ • L) →
              ∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
                boundaryFunctor.map W = boundaryFunctor.map W' →
                  HandlebodyCat.signature W = HandlebodyCat.signature W' →
                    ∃ n : ℤ, J.map W = (a ^ 2) ^ n • J.map W') ∧
            (E.IsFactorizingPair l L ↔ ∀ {X Y : HandlebodyCat} (W W' : X ⟶ Y),
              boundaryFunctor.map W = boundaryFunctor.map W' →
                HandlebodyCat.signature W = HandlebodyCat.signature W' → J.map W = J.map W') :=
  sorry

/-- Factorisation through cobordisms with signatures.  Up to a braided equivalence, `∂` takes each
2-handlebody to its geometric front boundary, a 3-dimensional relative cobordism up to
homeomorphism; the braiding of relative cobordisms is the one in which two identity cobordisms
cross.  A morphism of `3Cob^σ` is the same as a front boundary with a signature; the functor from
2-handlebodies is full and braided monoidal; forgetting the signature is full, with every integer in
the fibre over each cobordism.

For a factorizable unimodular finite ribbon tensor category, a Kerler–Lyubashenko functor `J` is
the composite with a unique functor `J₃`, braided monoidal compatibly; there is an invertible
scalar `δ` by which `J₃` is multiplied when the signature rises by one, and `J` induces a functor
from cobordisms to the category with morphisms up to integer powers of `δ`.

Catalogue: qt-thm-w-factorizable-kerlerlyubashenko-functor-factors-t
Convention: the functor is that of an integral and a cointegral with value one that satisfy axiom `(f)` of a factorizable algebra; such pairs exist, and without `(f)` the functor does not factor.
First proved or stated (we believe): Beliakova, De Renzi (2021), Kerler–Lyubashenko functors on 4-dimensional 2-handlebodies [factorisation]; Kerler, Lyubashenko (2001), Non-semisimple topological quantum field theories for 3-manifolds with corners [functor on 3-dimensional cobordisms]. -/
theorem kerlerLyubashenko_factorsThrough_signedCobordism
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
  sorry

end Kirby
