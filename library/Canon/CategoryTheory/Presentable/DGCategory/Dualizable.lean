import Canon.CategoryTheory.Presentable.DGCategory.Duality
import Canon.CategoryTheory.Presentable.DGCategory.Rigid

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

namespace MonoidalData

variable {C : SSet.{u}} (μ : MonoidalData C)

/-- An *exact pairing* of `X`, `Y` in a monoidal ∞-category: a unit `coev : 𝟙 → X ⊗ Y` and a trace
`ev : Y ⊗ X → 𝟙` with the zig-zags `ρ_X ∘ (X ⊗ ev) ∘ α ∘ (coev ⊗ X) ≃ λ_X` and
`λ_Y ∘ (ev ⊗ Y) ∘ α⁻¹ ∘ (Y ⊗ coev) ≃ ρ_Y`, the latter as `g ∘ α ≃ λ_Y ∘ (ev ⊗ Y)` and
`g ∘ (Y ⊗ coev) ≃ ρ_Y` for some `g`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, Definition 3.3(2).
Catalogue: rt-def-dualizable-object. -/
structure ExactPairing (X Y : C _⦋0⦌) where
  /-- The unit (coevaluation) `𝟙 → X ⊗ Y`. -/
  coev : Edge μ.unit (μ.tensor.app _ (X, Y))
  /-- The trace (evaluation) `Y ⊗ X → 𝟙`. -/
  ev : Edge (μ.tensor.app _ (Y, X)) μ.unit
  zigzag : ∃ h k : C _⦋1⦌, IsComposite ((μ.tensorRight X).app _ coev.edge)
      (μ.associator.component (X, Y, X)).edge h ∧
    IsComposite h ((μ.tensorLeft X).app _ ev.edge) k ∧
    IsComposite k (μ.rightUnitor.component X).edge (μ.leftUnitor.component X).edge
  zigzagDual : ∃ g h : C _⦋1⦌, IsComposite ((μ.tensorRight Y).app _ ev.edge)
      (μ.leftUnitor.component Y).edge h ∧
    IsComposite (μ.associator.component (Y, X, Y)).edge g h ∧
    IsComposite ((μ.tensorLeft Y).app _ coev.edge) g (μ.rightUnitor.component Y).edge

/-- An object `X` of a monoidal ∞-category is *(strongly) dualizable*: some `X^∨` is exactly paired
with it, with unit `1 → X ⊗ X^∨` and trace `X^∨ ⊗ X → 1`.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in derived algebraic
geometry, Definition 3.3(2).
Catalogue: rt-def-dualizable-object. -/
def IsDualizable (X : C _⦋0⦌) : Prop :=
  ∃ Y : C _⦋0⦌, Nonempty (μ.ExactPairing X Y)

/-- `End_O(o)`, the universal associative algebra acting on `o`: an algebra object `E` with a left
module structure on `o` (`E ⊗ o → o`) through which every `v ⊗ o → o` factors as `act ∘ (g ⊗ o)`
for a `g : v → E`, unique up to homotopy.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, Sect. 4.5.3, unnumbered.
Catalogue: rt-def-endomorphism-algebra-dualizable-object. -/
structure EndAlgebra (X : C _⦋0⦌) where
  /-- The algebra `End_O(o)`. -/
  alg : μ.AlgebraObject
  /-- Its action on `o`. -/
  module : μ.LeftModule alg
  module_X : module.X = X
  factor (v : C _⦋0⦌) (f : Edge (μ.tensor.app _ (v, X)) X) :
    ∃ g : Edge v alg.X, IsComposite ((μ.tensorRight X).app _ g.edge) module.act.edge f.edge
  unique (v : C _⦋0⦌) (f : Edge (μ.tensor.app _ (v, X)) X) (g g' : Edge v alg.X) :
    IsComposite ((μ.tensorRight X).app _ g.edge) module.act.edge f.edge →
    IsComposite ((μ.tensorRight X).app _ g'.edge) module.act.edge f.edge →
      IsComposite g.edge (Edge.id alg.X).edge g'.edge

open AdditionalLemmas in
/-- A *right action* of a monoidal ∞-category `C` on `M`, to first order: `M × C → M` with
invertible natural transformations `(m · a) · b → m · (a ⊗ b)` and `m · 𝟙 → m`, which obey Mac
Lane's pentagon and triangle rules for a right action, in the homotopy category of `M`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §D.5.1, unnumbered.
Catalogue: rt-def-dualizable-object-monoidal-category. -/
structure RightAction (M : SSet.{u}) where
  /-- The action `M × C → M`. -/
  act : M ⊗ C ⟶ M
  associator : Homotopy ((α_ M C C).inv ≫ act ▷ C ≫ act) (M ◁ μ.tensor ≫ act)
  unitor : Homotopy (lift (𝟙 M) (const μ.unit) ≫ act) (𝟙 M)
  invertible : associator.ComponentwiseInvertible ∧ unitor.ComponentwiseInvertible
  /-- The two ways from `((m · x) · y) · z` to `m · (x ⊗ (y ⊗ z))` agree. -/
  pentagon (m : M _⦋0⦌) (x y z : C _⦋0⦌) :
    mapClass act (associator.component (m, x, y)) (.id z) ≫
        edgeClass (associator.component (m, μ.tensor.app (op ⦋0⦌) (x, y), z)) ≫
          mapClass act (.id m) (μ.associator.component (x, y, z)) =
      edgeClass (associator.component (act.app (op ⦋0⦌) (m, x), y, z)) ≫
        edgeClass (associator.component (m, x, μ.tensor.app (op ⦋0⦌) (y, z)))
  /-- The two ways from `(m · 𝟙) · x` to `m · x` agree. -/
  triangle (m : M _⦋0⦌) (x : C _⦋0⦌) :
    edgeClass (associator.component (m, (const μ.unit : C ⟶ C).app (op ⦋0⦌) x, x)) ≫
        mapClass act (.id m) (μ.leftUnitor.component x) =
      mapClass act (unitor.component m) (.id x)

end MonoidalData

end SSet
