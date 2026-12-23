/-
The unitary surface theory of rank one given by the Euler characteristic.
-/
import Canon.Bordism.UnitarySurfaceTheory
import Canon.Lemmas.Bordism.SurfaceWeight

/-!
# The rank-one theory of the Euler characteristic

For a real number `κ` the weights `exp (κ * (χ(S) - χ(∂S) / 2))` of the Euler characteristic
theory are the partition functions of a unitary topological quantum field theory in two
dimensions in the form of Durhuus and Jonsson, all of whose spaces are the complex line: their
theory with one colour and `N₁ = exp κ`.
-/

open scoped TensorProduct ComplexConjugate

namespace BordismB

open ClosedOrientedManifold

namespace UnitarySurfaceTheory

/-- The theory of rank one with parameter `κ`: every space is the complex line, with the product
as form and the complex conjugation as `*`, every `U f` is the identity, and the partition
function of a surface `S` is `exp (κ * (χ(S) - χ(∂S) / 2))`. -/
noncomputable def euler (κ : ℝ) : UnitarySurfaceTheory where
  H _ := ℂ
  unit := LinearIsometryEquiv.refl ℂ ℂ
  Z s := s.eulerWeight κ (1 / 2)
  U _ _ := LinearIsometryEquiv.refl ℂ ℂ
  pairing _ := LinearMap.mul ℂ ℂ
  star _ := conj
  tensor _ _ := TensorProduct.lid ℂ ℂ
  U_trans _ _ _ _ _ := rfl
  U_Z f _ S₁ S₂ ψ _ _ := eulerWeight_eq_of_diffeomorph f S₁ S₂ ψ
  pairing_left_injective M x h := by simpa using h 1
  pairing_right_injective M y h := by simpa using h 1
  pairing_symm M x y := mul_comm x y
  pairing_U _ _ _ _ := rfl
  pairing_star M x y := by simp
  star_star M x := by simp
  Z_opposite s := by
    rw [Hom.eulerWeight_opposite]
    exact (Hom.conj_eulerWeight_half κ s).symm
  inner_tensor M N x x' y y' := by
    simp
    ring
  pairing_tensor M N x y x' y' := by
    simp
    ring
  U_sumCongr _ _ _ _ _ _ := rfl
  U_sumComm M N x y := by simp [mul_comm]
  U_sumAssoc M N P x y z := by simp [mul_assoc]
  U_sumEmpty M x c := by simp [mul_comm]
  Z_glueAlong s₁ s₂ := by
    rw [Hom.eulerWeight_glueAlong]
    simp [tensorContract]
  Z_cylinder M x := by
    have h : Hom.eulerWeight (κ : ℂ) (1 / 2) (Hom.mk (cylinder M).bendIn) = 1 :=
      eulerWeight_bendIn_cylinder M
    simp only [h]
    simp

/-- The partition function of the rank-one theory with parameter `κ` is the weight of the Euler
characteristic theory with parameters `κ` and `1 / 2`. -/
theorem euler_Z (κ : ℝ) {M : ClosedOrientedManifold 1} (s : Hom (empty 1) M) :
    (euler κ).Z s = s.eulerWeight κ (1 / 2) :=
  rfl

end UnitarySurfaceTheory

end BordismB
