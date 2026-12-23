/-
Transformation data between the pairings of `ℤ/4`, with the 2-cochains of `ℤ/4` for cells `Π`.
-/
import Canon.Lemmas.Bicategory.DeloopFourPairing

/-!
# Cochains: transformation data between pairings

The homomorphism data `pairingHomData` from the discrete symmetric monoidal bicategory of `ℤ/4`
to the double delooping of `ℤ/4` have zero cells, and the identity transformation of their
underlying homomorphism has the object for every component. Monoidal transformation data on it
are a function `c : ℤ/4 → ℤ/4 → ℤ/4`, the cells `Π_{a,b} = c a b`, and an element `e`, the cell
`M`; no condition is asked of `c`, since the 1-cells of the source are identities.

* `cochainTransData c e`: these data.
* (MBTA1) is the cocycle condition `c a b + c (a + b) d = c b d + c a (b + d)`
  (`cochain_mbta1_iff`); (MBTA2) is `c 0 a = e` and (MBTA3) is `c a 0 = e`
  (`cochain_mbta2_iff`, `cochain_mbta3_iff`).
* `cochainBraidedTransData t c hc e`: for symmetric `c` the data satisfy (BTA1) between two
  copies of `pairingData t`.
* `deltaCochain`, with `c 1 1 = 1` and all other values zero, is symmetric and vanishes when
  an argument is zero, and is not a cocycle (`deltaCochain_not_cocycle`); the bilinear forms
  `bilinearCochain s` are symmetric cocycles vanishing when an argument is zero.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- Monoidal transformation data on the identity transformation of `constPt`, from
`pairingHomData` to itself, with `Π_{a,b} = c a b` and `M = e`. -/
def cochainTransData (c : Disc → Disc → ZMod 4) (e : ZMod 4) :
    MonoidalTransformationData pairingHomData pairingHomData where
  toStrongTrans := Pseudofunctor.StrongTrans.id _
  tensorMod A B := isoOf (c A.as B.as)
  tensorMod_naturality {A B A' B'} f g := by
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    obtain ⟨a'⟩ := A'
    obtain ⟨b'⟩ := B'
    have ha : a = a' := ThinModel.le_of_hom f
    have hb : b = b' := ThinModel.le_of_hom g
    subst ha hb
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    change val _ = val _
    beta_reduce
    generalize c a b = x
    revert a b x
    decide +kernel
  unitMod := isoOf e

/-- The first side of (MBTA1) at `(a, b, d)` has value `Π_{a,b} + Π_{a+b,d}`. -/
theorem cochain_mbta1a_val (c : Disc → Disc → ZMod 4) (e : ZMod 4) (a b d : Disc) :
    val ((cochainTransData c e).mbta1a ⟨a⟩ ⟨b⟩ ⟨d⟩).hom = c a b + c (a + b) d := by
  simp only [MonoidalTransformationData.mbta1a, TensorComparison.mbta1a, TensorComparison.splitTensorMod,
    cochainTransData]
  change _ = c a b + c ((ThinModel.tensorAssociator Disc).tensorObj ⟨a⟩ ⟨b⟩).as d
  generalize c a b = x
  generalize c ((ThinModel.tensorAssociator Disc).tensorObj ⟨a⟩ ⟨b⟩).as d = y
  revert a b d x y
  decide +kernel

/-- The second side of (MBTA1) at `(a, b, d)` has value `Π_{b,d} + Π_{a,b+d}`. -/
theorem cochain_mbta1b_val (c : Disc → Disc → ZMod 4) (e : ZMod 4) (a b d : Disc) :
    val ((cochainTransData c e).mbta1b ⟨a⟩ ⟨b⟩ ⟨d⟩).hom = c b d + c a (b + d) := by
  simp only [MonoidalTransformationData.mbta1b, TensorComparison.mbta1b, TensorComparison.splitTensorMod,
    cochainTransData]
  change _ = c b d + c a ((ThinModel.tensorAssociator Disc).tensorObj ⟨b⟩ ⟨d⟩).as
  generalize c b d = x
  generalize c a ((ThinModel.tensorAssociator Disc).tensorObj ⟨b⟩ ⟨d⟩).as = y
  revert a b d x y
  decide +kernel

/-- The first side of (MBTA2) at `a` has value `Π_{0,a}`. -/
theorem cochain_mbta2a_val (c : Disc → Disc → ZMod 4) (e : ZMod 4) (a : Disc) :
    val ((cochainTransData c e).mbta2a ⟨a⟩).hom = c 0 a := by
  simp only [MonoidalTransformationData.mbta2a, TensorComparison.mbta2a, TensorComparison.splitTensorMod,
    cochainTransData]
  change _ = c (ThinModel.tensorUnit Disc).unit.as a
  generalize c (ThinModel.tensorUnit Disc).unit.as a = x
  revert a x
  decide +kernel

/-- The second side of (MBTA2) at `a` has value `M`. -/
theorem cochain_mbta2b_val (c : Disc → Disc → ZMod 4) (e : ZMod 4) (a : Disc) :
    val ((cochainTransData c e).mbta2b ⟨a⟩).hom = e := by
  simp only [MonoidalTransformationData.mbta2b, TensorComparison.mbta2b, cochainTransData]
  revert a e
  decide +kernel

/-- The first side of (MBTA3) at `a` has value `Π_{a,0}`. -/
theorem cochain_mbta3a_val (c : Disc → Disc → ZMod 4) (e : ZMod 4) (a : Disc) :
    val ((cochainTransData c e).mbta3a ⟨a⟩).hom = c a 0 := by
  simp only [MonoidalTransformationData.mbta3a, TensorComparison.mbta3a, TensorComparison.splitTensorMod,
    cochainTransData]
  change _ = c a (ThinModel.tensorUnit Disc).unit.as
  generalize c a (ThinModel.tensorUnit Disc).unit.as = x
  revert a x
  decide +kernel

/-- The second side of (MBTA3) at `a` has value `M`. -/
theorem cochain_mbta3b_val (c : Disc → Disc → ZMod 4) (e : ZMod 4) (a : Disc) :
    val ((cochainTransData c e).mbta3b ⟨a⟩).hom = e := by
  simp only [MonoidalTransformationData.mbta3b, TensorComparison.mbta3b, cochainTransData]
  revert a e
  decide +kernel

/-- (MBTA1) holds exactly when `c` is a 2-cocycle. -/
theorem cochain_mbta1_iff (c : Disc → Disc → ZMod 4) (e : ZMod 4) :
    (cochainTransData c e).MBTA1 ↔ ∀ a b d : Disc, c a b + c (a + b) d = c b d + c a (b + d) := by
  refine ⟨fun h a b d => ?_, fun h A B C => ?_⟩
  · rw [← cochain_mbta1a_val c e a b d, ← cochain_mbta1b_val c e a b d]
    exact congrArg val (h ⟨a⟩ ⟨b⟩ ⟨d⟩)
  · obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    obtain ⟨d⟩ := C
    exact (cochain_mbta1a_val c e a b d).trans ((h a b d).trans (cochain_mbta1b_val c e a b d).symm)

/-- (MBTA2) holds exactly when `c 0 a = e` for all `a`. -/
theorem cochain_mbta2_iff (c : Disc → Disc → ZMod 4) (e : ZMod 4) :
    (cochainTransData c e).MBTA2 ↔ ∀ a : Disc, c 0 a = e := by
  refine ⟨fun h a => ?_, fun h A => ?_⟩
  · rw [← cochain_mbta2a_val c e a, ← cochain_mbta2b_val c e a]
    exact congrArg val (h ⟨a⟩)
  · obtain ⟨a⟩ := A
    exact (cochain_mbta2a_val c e a).trans ((h a).trans (cochain_mbta2b_val c e a).symm)

/-- (MBTA3) holds exactly when `c a 0 = e` for all `a`. -/
theorem cochain_mbta3_iff (c : Disc → Disc → ZMod 4) (e : ZMod 4) :
    (cochainTransData c e).MBTA3 ↔ ∀ a : Disc, c a 0 = e := by
  refine ⟨fun h a => ?_, fun h A => ?_⟩
  · rw [← cochain_mbta3a_val c e a, ← cochain_mbta3b_val c e a]
    exact congrArg val (h ⟨a⟩)
  · obtain ⟨a⟩ := A
    exact (cochain_mbta3a_val c e a).trans ((h a).trans (cochain_mbta3b_val c e a).symm)

/-- Braided monoidal transformation data on `cochainTransData c e`, between two copies of
`pairingData t`, for symmetric `c`: the two sides of (BTA1) at `(a, b)` have values
`u_{a,b} + Π_{a,b}` and `Π_{b,a} + u_{a,b}`. -/
def cochainBraidedTransData (t : ZMod 4) (c : Disc → Disc → ZMod 4) (hc : ∀ a b, c a b = c b a)
    (e : ZMod 4) : BraidedMonoidalTransformationData (pairingData t) (pairingData t) where
  toMonoidalTransformationData := cochainTransData c e
  bta1 A B := by
    obtain ⟨a⟩ := A
    obtain ⟨b⟩ := B
    change val _ = val _
    simp only [cochainTransData]
    rw [hc b a]
    generalize c a b = x
    revert t a b x
    decide +kernel

/-- The function on `ℤ/4 × ℤ/4` with value `1` at `(1, 1)` and `0` elsewhere. -/
def deltaCochain (a b : Disc) : ZMod 4 :=
  if a.toZMod = 1 ∧ b.toZMod = 1 then 1 else 0

/-- `deltaCochain` is symmetric. -/
theorem deltaCochain_symm : ∀ a b : Disc, deltaCochain a b = deltaCochain b a := by
  decide

/-- `deltaCochain` vanishes when an argument is zero. -/
theorem deltaCochain_zero : ∀ a : Disc, deltaCochain 0 a = 0 ∧ deltaCochain a 0 = 0 := by
  decide

/-- `deltaCochain` is not a cocycle: at `(1, 1, 2)` the two sides of the cocycle condition are
`1` and `0`. -/
theorem deltaCochain_not_cocycle :
    ¬ ∀ a b d : Disc,
      deltaCochain a b + deltaCochain (a + b) d = deltaCochain b d + deltaCochain a (b + d) := by
  decide

/-- The bilinear form `(a, b) ↦ s·a·b` on `ℤ/4`. -/
def bilinearCochain (s : ZMod 4) (a b : Disc) : ZMod 4 :=
  s * a.toZMod * b.toZMod

/-- `bilinearCochain s` is symmetric. -/
theorem bilinearCochain_symm (s : ZMod 4) (a b : Disc) :
    bilinearCochain s a b = bilinearCochain s b a :=
  mul_right_comm s a.toZMod b.toZMod

/-- `bilinearCochain s` vanishes when an argument is zero. -/
theorem bilinearCochain_zero (s : ZMod 4) (a : Disc) :
    bilinearCochain s 0 a = 0 ∧ bilinearCochain s a 0 = 0 := by
  revert s a
  decide

/-- `bilinearCochain s` is a cocycle. -/
theorem bilinearCochain_cocycle (s : ZMod 4) (a b d : Disc) :
    bilinearCochain s a b + bilinearCochain s (a + b) d =
      bilinearCochain s b d + bilinearCochain s a (b + d) := by
  revert s a b d
  decide

end CategoryTheory.Bicategory.DeloopFour
