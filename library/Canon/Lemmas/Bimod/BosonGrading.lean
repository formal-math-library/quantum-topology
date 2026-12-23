import Canon.Lemmas.Bimod.BosonTwist
import Canon.Lemmas.Bimod.FPdimCat
import Canon.Lemmas.Bimod.Frobenius
import Canon.Lemmas.Bimod.Fusion
import Canon.Lemmas.Bimod.UnitEnd
import Canon.Lemmas.TensorCat.GradingOfTwist

/-!
# The grading of the bimodules over the algebra of a boson

Let `g` be an invertible object of prime order of the Drinfeld centre of a fusion category `C`,
over an algebraically closed field of characteristic zero, whose braiding with itself is the
identity and whose underlying object is not the unit object.  The sum `A` of the powers of the
underlying object is a separable connected algebra of `C`
(`TensorCat.BimodCatB.exists_twist_of_boson`).  Its bimodules form a fusion category
(`TensorCat.BimodCatB.isFusion`) of the Frobenius–Perron dimension of `C`
(`TensorCat.BimodCatB.FPdimCat_eq`), and the twist of the bimodules, the left action of the
object against its right action through the half-braiding, gives a faithful grading of it by a
group of prime order (`TensorCat.exists_grading_of_twist`).

* `TensorCat.BimodCatB.exists_grading_of_boson`: the statement.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (max u v)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- An invertible object `g` of prime order of the Drinfeld centre of a fusion category `C`
whose braiding with itself is the identity and that does not lie over the unit object gives a
separable connected algebra `A` of `C`, the sum of the powers of the object under `g`, whose
bimodules form a fusion category of the Frobenius–Perron dimension of `C` with a faithful
grading by a group of prime order. -/
theorem BimodCatB.exists_grading_of_boson (g : DrinfeldCenter C) (l : ℕ) (hl : l.Prime)
    (hg : IsInvertible g)
    (hgl : Nonempty (BraidRep.tensorPow g l ≅ 𝟙_ (DrinfeldCenter C)))
    (hβ : (β_ g g).hom = 𝟙 (g ⊗ g))
    (hF : IsEmpty ((DrinfeldCenter.forget C).obj g ≅ 𝟙_ C)) :
    ∃ A : Mon C, IsSeparableAlgebra A.X ∧ Module.finrank k (𝟙_ C ⟶ A.X) = 1 ∧
      ∃ (_ : IsFusion k (BimodCatB A)) (l' : ℕ) (_ : l'.Prime) (G : Type) (_ : Group G)
        (_ : Finite G) (γ : Grading G (BimodCatB A)),
        γ.IsFaithful ∧ Nat.card G = l' ∧ FPdimCat k (BimodCatB A) = FPdimCat k C := by
  obtain ⟨A, hsep, hconn, T, hnat, htens, hiso, hne⟩ :=
    BimodCatB.exists_twist_of_boson k g l hl hg hgl hβ hF
  have hfrob : IsSpecialFrobenius A.X := isSpecialFrobenius_of_isSeparableAlgebra k A hsep hconn
  have hfus : IsFusion k (BimodCatB A) :=
    BimodCatB.isFusion k A hfrob (BimodCatB.bijective_algebraMap_end_unit k A hconn)
  obtain ⟨l', hl', G, _, _, γ, hγ, hG⟩ := exists_grading_of_twist k T @hnat htens hiso hne
  exact ⟨A, hsep, hconn, hfus, l', hl', G, inferInstance, inferInstance, γ, hγ, hG,
    BimodCatB.FPdimCat_eq k A⟩

end TensorCat
