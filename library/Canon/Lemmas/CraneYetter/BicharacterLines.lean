/-
The lines among the graded vector spaces whose braiding is a bicharacter.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.CraneYetter.LineStates
import Canon.Lemmas.CraneYetter.StatePointed
import Canon.Lemmas.TensorCat.PointedHomBasis

/-!
# The lines of a bicharacter

A bicharacter on an abelian group `G` is a braiding of the `G`-graded vector spaces. Their simple
objects are the lines, one for each degree, and the morphisms between tensor products of lines are
scalars, as in the pointed category of the bicharacter. So a 4-simplex has the same symbol for both.

## Main definitions and results

* `CraneYetter.line b g`: the line of degree `g`.
* `CraneYetter.lineBasis b p q r s`: the morphism of scalar `1` between products of two lines.
* `CraneYetter.symbol_line`: the symbol of a 4-simplex.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃
open TensorCat TensorCat.VecG PreAbstractSimplicialComplex

namespace CraneYetter

variable {G : Type v} [AddCommGroup G] {k : Type u} [Field k] (b : Bicharacter G k)

/-- The braiding of graded vector spaces by a bicharacter, with trivial associator. -/
def bicharacterCocycle : mulAbelianCocycles₃ (Multiplicative G) kˣ :=
  mulAbelianCocycles₃.ofBicharacter (fun x y => b.toFun x.toAdd y.toAdd)
    (fun _ _ _ => b.map_add_left _ _ _) fun _ _ _ => b.map_add_right _ _ _

/-- The line of degree `g`. -/
abbrev line (g : G) : VecG k (toCocycle (bicharacterCocycle b)) :=
  single k _ (Multiplicative.ofAdd g)

/-- A line has a basis of one vector. -/
local instance (g : G) : Unique (line b g).ι :=
  inferInstanceAs (Unique PUnit)

attribute [local instance] uniqueLineTensor

/-- The morphisms between tensor products of lines are those of the pointed category. -/
def lineEquiv (p q r s : G) : (line b p ⊗ line b q ⟶ line b r ⊗ line b s) ≃ₗ[k]
    ((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ .mk q ⟶ .mk r ⊗ .mk s) where
  toFun f := ⟨lineScalar f, fun h => mat_eq_zero f h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ofMat (Matrix.of fun _ _ => TensorCat.Pointed.scalar f) fun _ _ h =>
    TensorCat.Pointed.scalar_eq_zero f h
  left_inv _ := hom_ext_lineScalar rfl
  right_inv _ := rfl

/-- They keep their scalars. -/
theorem scalar_lineEquiv {p q r s : G} (f : line b p ⊗ line b q ⟶ line b r ⊗ line b s) :
    TensorCat.Pointed.scalar (lineEquiv b p q r s f) = lineScalar f := rfl

/-- The basis of the morphisms between two products of two lines: the morphism of scalar `1` when
the degrees add up to the same, no vector otherwise. -/
noncomputable def lineBasis (p q r s : G) :
    Module.Basis (PLift (p + q = r + s)) k (line b p ⊗ line b q ⟶ line b r ⊗ line b s) :=
  (TensorCat.Pointed.homBasis ((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ .mk q)
    (.mk r ⊗ .mk s)).map (lineEquiv b p q r s).symm

/-- Its vector has the scalar `1`. -/
theorem lineScalar_lineBasis {p q r s : G} (i : PLift (p + q = r + s)) :
    lineScalar (lineBasis b p q r s i) = 1 :=
  (congrArg lineScalar (Module.Basis.map_apply _ _ _)).trans
    (TensorCat.Pointed.scalar_homBasis _ _ _)

section Symbol

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
  {ι : G → G → G → G → Type*}
  (B : ∀ p q r s, Module.Basis (ι p q r s) k (line b p ⊗ line b q ⟶ line b r ⊗ line b s))

/-- The symbol of a 4-simplex is the same for the lines as for the pointed category. -/
theorem symbol_line (l : K.OrdTriangle → G)
    (s : ∀ τ : K.OrdTetrahedron, ι (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0))
    (ξ : K.OrdFourSimplex) (positive : Prop) :
    IsInvariantValue.symbol k (twist (bicharacterCocycle b)) (line b)
        (fun l τ => B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) l s ξ positive =
      IsInvariantValue.symbol k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk
        (fun l τ => (B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)).map
          (lineEquiv b _ _ _ _)) l s ξ positive := by
  let B₁ (l : K.OrdTriangle → G) (τ : K.OrdTetrahedron) :=
    B (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)
  let B₂ (l : K.OrdTriangle → G) (τ : K.OrdTetrahedron) := (B₁ l τ).map (lineEquiv b _ _ _ _)
  have hs (τ : K.OrdTetrahedron) : IsInvariantValue.stateScalar (line b) B₁ l s τ =
      IsInvariantValue.pointedScalar B₂ l s τ := Units.ext (by
    show lineScalar _ = TensorCat.Pointed.scalar (B₂ l τ (s τ))
    rw [Module.Basis.map_apply, scalar_lineEquiv])
  have hc : FurtherTheory.LineStateSum.strandCrossing (bicharacterCocycle b)
      (fun σ => (line b (l σ)).deg default) ξ = IsInvariantValue.labelCrossing b l ξ := rfl
  refine (IsInvariantValue.symbol_line (line b) B₁ l s (fun _ _ _ => rfl) ξ positive).trans
    (Eq.trans ?_ (IsInvariantValue.symbol_pointed B₂ l s
      (TensorCat.Pointed.isRibbon_quadraticTwist b)
      (TensorCat.Pointed.ribbonScalarDim_quadraticTwist b) ξ positive).symm)
  rw [hc]
  simp only [hs]

end Symbol

end CraneYetter
