import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.Lemmas.CategoryTheory.FibreFunctor.Neutral
import Canon.Lemmas.CategoryTheory.FibreFunctor.Symmetry

/-!
# The criterion for a neutral Tannakian category

A braided, linear, exact and faithful functor to finite-dimensional vector spaces over a field of
characteristic zero makes an abelian category neutral Tannakian as soon as the objects with
one-dimensional image are invertible (Deligne–Milne): the symmetry, the linearity of the tensor
product and the endomorphisms of the unit follow from faithfulness, the duals from exterior powers.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.FibreFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [CategoryTheory.Linear k C] [MonoidalCategory C] [BraidedCategory C]

/-- A braided fibre functor for which the objects with one-dimensional image are invertible makes
its source a neutral Tannakian category. -/
theorem isNeutralTannakian_of_invertible_lines [CharZero k] (ω : C ⥤ ModuleCat.{w} k) [ω.Braided]
    [ω.Additive] [ω.Linear k] [ω.Faithful] [PreservesFiniteLimits ω] [PreservesFiniteColimits ω]
    [∀ X, _root_.Module.Finite k (ω.obj X)]
    (hline : ∀ L : C, _root_.Module.finrank k (ω.obj L) = 1 →
      ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) :
    ω.IsNeutralTannakian k := by
  have hsymm : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
    symmetry_of_map_braiding ω fun A B => Functor.LaxBraided.braided A B
  let _ : SymmetricCategory C := { symmetry := hsymm }
  have hpre : MonoidalPreadditive C := monoidalPreadditive_of_faithful ω
  refine
    { symmetry := hsymm
      monoidalPreadditive := hpre
      monoidalLinear := MonoidalLinear.ofFaithful k ω
      exists_dual := exists_exactPairing ω hline
      bijective_smul_id_unit := bijective_smul_id_unit_of_faithful ω
      additive := inferInstance
      linear := inferInstance
      preservesFiniteLimits := inferInstance
      preservesFiniteColimits := inferInstance
      faithful := inferInstance
      finite := inferInstance }

end CategoryTheory.FibreFunctor
