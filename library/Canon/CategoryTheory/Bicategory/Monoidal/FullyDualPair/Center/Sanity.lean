import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair.Center
import Canon.Models.GradedIntBicat

namespace CategoryTheory.Bicategory.MonoidalBicategory.CenterSanity

open CategoryTheory Bicategory Canon.Models.GradedIntBicat

section Printed

variable {B : Type*} [Bicategory B] {M : MonoidalBicategory B} {P : M.DualPair}

/-- Reading of Remark 3.2.5: the unit of the centre is the unit of `e_L ⊣ e` (the first disc of
Table 4). -/
theorem center_one (A : P.LeftAdjoints) :
    (A.centerMonObj).one = A.evAdj.unit := rfl

/-- Reading of Remark 3.2.5: the counit of the cocentre is the counit of `c_L ⊣ c` (the last disc
of Table 4). -/
theorem cocenter_counit (A : P.LeftAdjoints) :
    (A.cocenterComonObj).counit = A.coevAdj.counit := rfl

end Printed

/-- The twice graded bicategory of `ℤ` as a monoidal bicategory. -/
def gM : MonoidalBicategory GModel.{0} :=
  ⟨gS, gπ, gπ_associahedron, gU, gν, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The object `1`. -/
def one' : GModel.{0} := ⟨1⟩

/-- The object `-1`. -/
def negOne : GModel.{0} := ⟨-1⟩

/-- The evaluation `1 + (-1) → 0`, of degree `2`. -/
def ev2 : gM.tensorObj one' negOne ⟶ gM.tensorUnit.unit := GCell₁.mk (by decide) 2

/-- The coevaluation `0 → (-1) + 1`, of degree `-2`. -/
def coev2 : gM.tensorUnit.unit ⟶ gM.tensorObj negOne one' := GCell₁.mk (by decide) (-2)

/-- The dual pair `⟨1, -1⟩` with evaluation of degree `2` and coevaluation of degree `-2`; the
cusp isomorphisms have value `0`. -/
def pair : gM.DualPair where
  left := one'
  right := negOne
  ev := ev2
  coev := coev2
  cuspLeft := iso₀ (by decide)
  cuspRight := iso₀ (by decide)

/-- The left adjoint of the evaluation, of degree `-2`. -/
def evL2 : gM.tensorUnit.unit ⟶ gM.tensorObj one' negOne := GCell₁.mk (by decide) (-2)

/-- The left adjoint of the coevaluation, of degree `2`. -/
def coevL2 : gM.tensorObj negOne one' ⟶ gM.tensorUnit.unit := GCell₁.mk (by decide) 2

/-- The adjunction `e_L ⊣ e` with unit of value `3` and counit of value `-3`. -/
def evAdj3 : Bicategory.Adjunction evL2 ev2 where
  unit := cell (by decide) 3
  counit := cell (by decide) (-3)
  left_triangle := hom₂_ext (by decide)
  right_triangle := hom₂_ext (by decide)

/-- The adjunction `c_L ⊣ c` with unit of value `5` and counit of value `-5`. -/
def coevAdj5 : Bicategory.Adjunction coevL2 coev2 where
  unit := cell (by decide) 5
  counit := cell (by decide) (-5)
  left_triangle := hom₂_ext (by decide)
  right_triangle := hom₂_ext (by decide)

/-- The chosen left adjoints of the pair `⟨1, -1⟩`. -/
def adjs : pair.LeftAdjoints where
  evL := evL2
  coevL := coevL2
  evAdj := evAdj3
  coevAdj := coevAdj5

/-- The centre `e_L ≫ e` of the model pair is a 1-cell of degree `0` on the unit object. -/
theorem deg_center : deg adjs.center = 0 := by decide

/-- The unit of the centre has value `3` (the unit of `e_L ⊣ e`), not `5` (the unit of
`c_L ⊣ c`). -/
theorem val_center_one : val (adjs.centerMonObj).one = 3 := by decide

/-- The multiplication of the centre has value `-3`: the counit of `e_L ⊣ e`, carried through
the associators and unitors of the composite. -/
theorem val_center_mul : val (adjs.centerMonObj).mul = -3 := by decide

/-- The counit of the cocentre has value `-5` (the counit of `c_L ⊣ c`). -/
theorem val_cocenter_counit : val (adjs.cocenterComonObj).counit = -5 := by decide

/-- The coproduct of the cocentre has value `5`: the unit of `c_L ⊣ c`, carried through the
unitors and associators of the composite. -/
theorem val_cocenter_comul : val (adjs.cocenterComonObj).comul = 5 := by decide

/-- The centre's multiplication and the cocentre's coproduct differ: they come from different
adjunctions (`-3` against `5`). -/
theorem val_center_mul_ne_cocenter_comul :
    val (adjs.centerMonObj).mul ≠ val (adjs.cocenterComonObj).comul := by
  rw [val_center_mul, val_cocenter_comul]; decide

/-- The trace `c ≫ b ≫ e` of the model pair, in the symmetric structure of the model, is a
1-cell of degree `0`: `-2` from the coevaluation, `0` from the symmetry, `2` from the
evaluation. It does not separate the trace from the centre or the cocentre: all three have degree
`0` here. -/
theorem deg_trace : deg (pair.trace (M := gM) gSm) = 0 := by decide

end CategoryTheory.Bicategory.MonoidalBicategory.CenterSanity
