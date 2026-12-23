import Canon.AlgebraicTopology.TQFT.Spin
import Mathlib.Algebra.Field.ZMod


open CategoryTheory

namespace SpinWidening.Boundary

local instance neZero_two_zmod_three : NeZero (2 : ZMod 3) := ⟨by decide⟩

def BoundaryObj : Type := Unit

instance : Category BoundaryObj where
  Hom _ _ := ZMod 3 × ZMod 3
  id _ := (1 : ZMod 3 × ZMod 3)
  comp f g := (show ZMod 3 × ZMod 3 from f) * (show ZMod 3 × ZMod 3 from g)
  id_comp f := one_mul (show ZMod 3 × ZMod 3 from f)
  comp_id f := mul_one (show ZMod 3 × ZMod 3 from f)
  assoc f g h :=
    mul_assoc (show ZMod 3 × ZMod 3 from f) (show ZMod 3 × ZMod 3 from g)
      (show ZMod 3 × ZMod 3 from h)

instance : Preadditive BoundaryObj where
  homGroup _ _ := (inferInstance : AddCommGroup (ZMod 3 × ZMod 3))
  add_comp _ _ _ f f' g :=
    add_mul (show ZMod 3 × ZMod 3 from f) (show ZMod 3 × ZMod 3 from f')
      (show ZMod 3 × ZMod 3 from g)
  comp_add _ _ _ f g g' :=
    mul_add (show ZMod 3 × ZMod 3 from f) (show ZMod 3 × ZMod 3 from g)
      (show ZMod 3 × ZMod 3 from g')

instance : Linear (ZMod 3) BoundaryObj where
  homModule _ _ := (inferInstance : Module (ZMod 3) (ZMod 3 × ZMod 3))
  smul_comp _ _ _ r f g :=
    smul_mul_assoc r (show ZMod 3 × ZMod 3 from f) (show ZMod 3 × ZMod 3 from g)
  comp_smul _ _ _ f r g :=
    mul_smul_comm r (show ZMod 3 × ZMod 3 from f) (show ZMod 3 × ZMod 3 from g)

def boundaryThree : SpinBoundaryCategory (ZMod 3) BoundaryObj where
  grading _ _ := (LinearEquiv.prodComm (ZMod 3) (ZMod 3) (ZMod 3)).toLinearMap
  traceMap _ := LinearMap.fst (ZMod 3) (ZMod 3) (ZMod 3) + LinearMap.snd (ZMod 3) (ZMod 3) (ZMod 3)
  finite _ _ := (inferInstance : Module.Finite (ZMod 3) (ZMod 3 × ZMod 3))
  grading_grading _ := rfl
  grading_comp _ _ := rfl
  traceMap_grading f := add_comm (show ZMod 3 × ZMod 3 from f).2 f.1
  traceMap_comm f g := by
    change (show ZMod 3 × ZMod 3 from f).1 * (show ZMod 3 × ZMod 3 from g).1 + f.2 * g.2 =
      g.1 * f.1 + g.2 * f.2
    ring
  nondegenerate {a b} f h := by
    have h1 := h ((1, 0) : ZMod 3 × ZMod 3)
    have h2 := h ((0, 1) : ZMod 3 × ZMod 3)
    change (show ZMod 3 × ZMod 3 from f).1 * 1 + f.2 * 0 = 0 at h1
    change (show ZMod 3 × ZMod 3 from f).1 * 0 + f.2 * 1 = 0 at h2
    simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2

def eta (a : BoundaryObj) : a ⟶ a := ((1, -1) : ZMod 3 × ZMod 3)

theorem boundaryThree_eta (a : BoundaryObj) :
    boundaryThree.grading a a (eta a) = -eta a ∧ boundaryThree.grading a a (eta a) ≠ eta a ∧
      eta a ≫ eta a = 𝟙 a ∧ boundaryThree.traceMap a (𝟙 a) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (((-1 : ZMod 3), (1 : ZMod 3)) : ZMod 3 × ZMod 3) = -((1, -1) : ZMod 3 × ZMod 3)
    decide
  · change (((-1 : ZMod 3), (1 : ZMod 3)) : ZMod 3 × ZMod 3) ≠ ((1, -1) : ZMod 3 × ZMod 3)
    decide
  · change ((1 : ZMod 3) * 1, (-1 : ZMod 3) * -1) = ((1, 1) : ZMod 3 × ZMod 3)
    decide
  · change (1 : ZMod 3) + 1 = 2
    decide

theorem not_charZero_zmod_three : ¬ CharZero (ZMod 3) := by
  intro h
  have h3 : ((3 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3) := by decide
  exact absurd (Nat.cast_injective h3) (by decide)

theorem widening :
    Nonempty (SpinBoundaryCategory (ZMod 3) BoundaryObj) ∧ ¬ CharZero (ZMod 3) :=
  ⟨⟨boundaryThree⟩, not_charZero_zmod_three⟩

end SpinWidening.Boundary
