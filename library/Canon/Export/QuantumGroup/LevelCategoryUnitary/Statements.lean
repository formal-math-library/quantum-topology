/-
Statement: quantum group categories at positive level are unitary.
-/
import Canon.Tilting.QuantumGroupRibbon
import Canon.Tilting.QuantumGroupHighestWeight
import Canon.RootSystem.Highest
import Canon.RootSystem.LevelWeights
import Canon.TensorCat.Modular
import Canon.TensorCat.Simples
import Canon.TensorCat.Unitary

/-!
# The level categories of simple Lie algebras are unitary
-/

namespace Export

open QuantumGroup CategoryTheory MonoidalCategory

/-- Let `C` be the Cartan datum of a simple Lie algebra, `m` its lacing number, `h^∨` its dual
Coxeter number, `κ ≥ h^∨`, `q = exp(πi/(mκ))` and `Q` the category of tilting modules at `q`
modulo the negligible morphisms, with the braiding and the twist `θ` of the R-matrix.  There is
an abelian, rigid, braided fusion category `U` over `ℂ` with bilinear tensor product, a dagger
that makes it unitary modular and a ribbon structure that is unitary, has positive dimensions and
makes it modular, together with a linear braided equivalence `U → Q` that carries this twist
to `θ`.  It has finitely many classes of simple objects, in bijection with the dominant weights
of level at most `κ - h^∨`, each simple object going to the class of an indecomposable tilting
module of that highest weight.  With the integer symmetrizers `d_i` one has
`q_i = q^{d_i} = e^{πi (α_i,α_i)/(2κ)}` in the form with long roots of length² `2`, and fractional
powers of `q` are read through `s`.

Catalogue: qt-thm-w-export-exists-levelcategory-isunitary
Convention: levels and `h^∨` by the form with long roots of length² `2`; `U_q(𝔤)` by that with short roots `2` (Sawin), so `q` is the source's `e^{πi/ℓ}`, `ℓ = mκ`; `s` is a root of `q` of degree the Cartan determinant; weights in fundamental coordinates; realising the level category means such an equivalence. -/
theorem exists_levelCategory_isUnitaryModular {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (κ : ℕ) (hκ : C.dualCoxeterNumber ≤ κ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    ∃ (_ : BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index)))
      (_ : RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
        𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))),
      Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ ∧
      ∃ (U : Type 1) (_ : Category.{0} U) (_ : Abelian U) (_ : Linear ℂ U)
        (_ : MonoidalCategory U) (_ : MonoidalPreadditive U) (_ : MonoidalLinear ℂ U)
        (_ : RigidCategory U) (_ : BraidedCategory U) (_ : TensorCat.IsFusion ℂ U)
        (_ : TensorCat.DaggerCategory U) (η : 𝟭 U ≅ 𝟭 U)
        (F : U ⥤ Tilting.quantumGroupCategory C (s ^ C.index)) (_ : F.Braided),
        TensorCat.IsUnitaryModular U ∧ TensorCat.IsModular ℂ η ∧
        (∀ X : U, TensorCat.DaggerCategory.dagger (η.hom.app X) = η.inv.app X) ∧
        (∀ X : U, Simple X → ∃ d : ℝ, 0 < d ∧ TensorCat.ribbonScalarDim ℂ η X = (d : ℂ)) ∧
        F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
        (∀ X : U, F.map (η.hom.app X) = θ.hom.app (F.obj X)) ∧
        Finite (TensorCat.SimpleClass U) ∧
        ∃ e : TensorCat.SimpleClass U ≃ C.levelWeights (κ - C.dualCoxeterNumber),
          ∀ (X : U) [Simple X], Tilting.quantumGroupCategory.HasHighestWeight C (s ^ C.index)
            (e (TensorCat.SimpleClass.mk X) : I → ℤ) (F.obj X) :=
  sorry

end Export
