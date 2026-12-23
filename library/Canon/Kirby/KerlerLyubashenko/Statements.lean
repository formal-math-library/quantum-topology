/-
Kerler–Lyubashenko functors on 4-dimensional 2-handlebodies: existence.
-/
import Canon.CategoryTheory.Monoidal.Rigid.Tensor
import Canon.CategoryTheory.Monoidal.Rigid.Tensor.Unimodular
import Canon.Kirby.KerlerLyubashenko
import Mathlib.CategoryTheory.Simple
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Existence of Kerler–Lyubashenko functors

Every unimodular finite ribbon tensor category gives a braided monoidal functor on 4-dimensional
2-handlebodies up to 2-deformation.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Kirby

/-- Existence of the 4-dimensional Kerler–Lyubashenko functor.  The genus one object of the
category of 2-handlebodies is a BP Hopf algebra.  Let `C` be a unimodular finite ribbon tensor
category over an algebraically closed field.  The end `E = ∫_X X ⊗ X*` with its Hopf algebra
structure exists.  For each such end the two-sided integrals form a line and so do the two-sided
cointegrals: each of them is spanned by a nonzero one, and these may be chosen with
`λ ∘ Λ = 1`.  For every two so normalised there is a braided monoidal functor from 2-handlebodies
to `C` taking `1` to `E` and the structure morphisms of `1` to those of `E`.

Catalogue: qt-thm-w-existence-of-the-4-dimensional-kerlerlyubashenko
First proved or stated (we believe): Beliakova, De Renzi (2021), Kerler–Lyubashenko functors on 4-dimensional 2-handlebodies [existence of the functors]; Bobtcheva, Piergallini (2006), A universal invariant of four-dimensional 2-handlebodies and three-manifolds [Hopf algebra structure]. -/
theorem exists_kerlerLyubashenko
    (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFiniteTensorCategory k C] [Simple (𝟙_ C)] [BraidedCategory C] [RightRigidCategory C]
    [RibbonCategory C] (hC : IsUnimodularCategory k C) :
    (∃ H : BPHopfObj HandlebodyCat.one, H.HasStructureMaps HandlebodyCat.mulHandle
      HandlebodyCat.unitHandle HandlebodyCat.comulHandle HandlebodyCat.counitHandle
      HandlebodyCat.antipodeHandle HandlebodyCat.ribbonHandle HandlebodyCat.integralHandle
      HandlebodyCat.cointegralHandle) ∧
    Nonempty (RibbonCategory.LyubashenkoEnd C) ∧
    ∀ E : RibbonCategory.LyubashenkoEnd C,
      (∃ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedIntegral l ∧ E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
          (∀ l', E.IsTwoSidedIntegral l' → ∃ c : k, l' = c • l) ∧
          (∀ L', E.IsTwoSidedCointegral L' → ∃ c : k, L' = c • L)) ∧
      ∀ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedIntegral l → E.IsTwoSidedCointegral L → L ≫ l = 𝟙 (𝟙_ C) →
          ∃ (J : HandlebodyCat ⥤ C) (_ : J.Braided), IsKerlerLyubashenko J E l L :=
  sorry

end Kirby
