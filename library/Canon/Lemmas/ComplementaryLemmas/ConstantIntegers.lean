/-
Constant homomorphisms to the symmetric monoidal bicategory of integers.
-/
import Canon.Lemmas.Bicategory.IntegerModel
import Canon.Lemmas.Bicategory.LocallyDiscreteSymMon

/-!
# Constant homomorphisms to the integers

For a symmetric monoidal category `V`, the data of a symmetric monoidal homomorphism from `V` to
the symmetric monoidal bicategory of integers, constant at the unit, are integers. The data whose
associativity constraint is `w` everywhere, and whose other constraints are `0`, do not satisfy
(HTA1) for `w = 1`: three associativity constraints stand on one side and two on the other.

## Main definitions

* `ComplementaryLemmas.constData V w`: these data.
-/

open CategoryTheory Bicategory LocallyDiscrete IntegerModel
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas

variable (V : Type*) [Category V] [MonoidalCategory V] [SymmetricCategory V]

/-- The homomorphism from `V` to the integers that is constant at the unit. -/
def constInt : LocallyDiscrete V ⥤ᵖ GModel.{0} where
  obj _ := ⟨0⟩
  map _ := oneCell _ 0
  map₂ _ := 𝟙 _
  mapId _ := iso₀ rfl
  mapComp _ _ := iso₀ rfl
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := rfl
  map₂_whisker_right _ _ := rfl
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The tensor comparison of the constant homomorphism. -/
def constChi : Bicategory.Equivalence (((constInt V).prod (constInt V)).comp gS.tensor)
    ((symMonBicat V).monoidal.tensor.comp (constInt V)) :=
  gEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

/-- The data of a monoidal homomorphism on the constant homomorphism, with associativity constraint
`w`. -/
def constMonoidalData (w : ℤ) : MonoidalHomomorphismData (symMonBicat V).monoidal.tensorUnit
    intSym.{0}.monoidal.tensorUnit where
  toPseudofunctor := constInt V
  χ := constChi V
  ι := Bicategory.Equivalence.id _
  ω _ _ _ := isoOfInt rfl w
  ω_naturality _ _ _ := hom₂_ext (show w + 0 = 0 + w by rw [add_comm])
  γ _ := iso₀ rfl
  γ_naturality _ := rfl
  δ _ := iso₀ rfl
  δ_naturality _ := rfl

/-- The data of a symmetric monoidal homomorphism on the constant homomorphism, with
associativity constraint `w`. -/
def constData (w : ℤ) : SyllepticMonoidalHomomorphismData
    (symMonBicat V).sylleptic intSym.{0}.sylleptic where
  toMonoidalHomomorphismData := constMonoidalData V w
  u _ _ := iso₀ rfl
  u_naturality _ _ := rfl
  sha1 _ _ := rfl

/-- (HTA1) fails for the associativity constraint `1`: there are three of them on one side, and two
on the other. -/
theorem hta1_ne (A : (symMonBicat V).carrier) :
    (constMonoidalData V 1).hta1Left intSym.monoidal.pentagonator A A A A ≠
      (constMonoidalData V 1).hta1Right (symMonBicat V).monoidal.pentagonator A A A A := fun h =>
  absurd (show (3 : ℤ) = 2 from congrArg val h) (by decide)

end ComplementaryLemmas
