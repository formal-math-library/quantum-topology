/-
The differential given by a quadratic form is a Hamiltonian vector field.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian

/-!
# The Hamiltonian vector field of a quadratic function

The odd bracket of two functions `f` and `g` on an odd symplectic space is the defect of the BV
Laplacian to be a derivation, `Δ (f g) - Δ f g ∓ f Δ g`. A vector field is the Hamiltonian vector
field of a function `S` when it acts on functions as the bracket with `S`.

* `BVBFV.quadraticFunction Q B`: the function `½ Q (y, y)`;
* `BVBFV.isFormDifferential_iff_laplacian`: the differential given by `Q` is the Hamiltonian vector
  field of this function.
-/

noncomputable section

namespace BVBFV

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The quadratic function `½ Q (y, y)` of a graded symmetric form `Q`, as a formal function: its
coefficient on two vectors is the value of `Q`, and it does not depend on the parameters `B`. -/
def quadraticFunction (Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (B : GradedSpace.{0}) :
    List ((GradedSpace.ofDegrees V).prod B).Point → ℝ
  | [⟨Sum.inl g, v⟩, ⟨Sum.inl h, w⟩] => Q g.down h.down v w
  | _ => 0

variable {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Q : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}
  {D : ∀ g k, V g →ₗ[ℝ] V k}

/-- **The differential given by a quadratic form is a Hamiltonian vector field.** Let `Δ` be the
Laplacian of an odd symplectic space, let `z = b (x, ·)` be a linear function and `S` the quadratic
function `½ Q (y, y)`. As `Δ z = 0`, the odd bracket of `z` and `S` is `Δ (z S) ∓ z Δ S`. The linear
maps `D` are the differential given by `Q` exactly when they lower the degree by one and, for every
`x`, this bracket is the linear function `b (D x, ·)`. -/
theorem isFormDifferential_iff_laplacian (hb : IsOddSymplectic b) (B : GradedSpace.{0}) :
    IsFormDifferential b (fun g h v w => Q g h v w) D ↔
      (∀ g k, k ≠ g - 1 → D g k = 0) ∧ ∀ (g : ℤ) (x : V g),
        laplacian b (mul (pairingFunctional b B x) (quadraticFunction Q B)) -
            koszulSign ℝ 1 (-1 - g) •
              mul (pairingFunctional b B x) (laplacian b (quadraticFunction Q B)) =
          pairingFunctional b B (D g (g - 1) x) := by
  have hG : ∀ g, IsLinearMap ℝ fun v : V g => insertion (leftPoint B v) (quadraticFunction Q B) :=
    fun g => by
      constructor
      · intro v v'
        funext l
        rcases l with _ | ⟨⟨i | i, w⟩, _ | ⟨y, l⟩⟩
        · exact (add_zero 0).symm
        · exact (Q g i.down).map_add₂ v v' w
        all_goals exact (add_zero 0).symm
      · intro c v
        funext l
        rcases l with _ | ⟨⟨i | i, w⟩, _ | ⟨y, l⟩⟩
        · exact (smul_zero c).symm
        · exact (Q g i.down).map_smul₂ c v w
        all_goals exact (smul_zero c).symm
  refine and_congr_right fun _ => forall_congr' fun g => ?_
  simp only [laplacian_pairingFunctional_mul hb _ hG, add_sub_cancel_right]
  constructor
  · intro h x
    funext l
    rcases l with _ | ⟨⟨i | i, w⟩, _ | ⟨y, l⟩⟩
    · rfl
    · exact (h i.down x w).symm
    all_goals rfl
  · intro h k x w
    exact (congrFun (h x) [leftPoint B w]).symm

end BVBFV
