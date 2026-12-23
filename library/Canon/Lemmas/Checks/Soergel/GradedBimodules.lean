import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Basic
import Canon.Algebra.GradedBimod.GradedHom
import Canon.Lemmas.Soergel.PolynomialAction

/-!
# The category of graded bimodules over a polynomial ring

The graded bimodules over `R = k[x_1, …, x_n]`, whose variables have degree two, with the bimodule
maps of degree zero form a preadditive category `Checks.GradedBimodule k n`.  They are written in
the way of Mathlib, with an action of `R` and one of its opposite ring that commute.
-/

open CategoryTheory MulOpposite Soergel

noncomputable section

namespace Checks.SoergelComplexes

variable (k : Type) [CommRing k] (n : ℕ)

/-- A graded bimodule over the polynomial ring `R = k[x_1, …, x_n]` whose variables have degree
two: a module with commuting actions of `R` from the left and from the right, over which the ground
ring is central, and a decomposition into parts such that a polynomial of degree `a` raises the
degree by `a` on either side. -/
structure GradedBimodule where
  /-- The underlying module. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [left : Module (MvPolynomial (Fin n) k) carrier]
  [right : Module (MvPolynomial (Fin n) k)ᵐᵒᵖ carrier]
  [leftTower : IsScalarTower k (MvPolynomial (Fin n) k) carrier]
  [rightTower : IsScalarTower k (MvPolynomial (Fin n) k)ᵐᵒᵖ carrier]
  [smulComm : SMulCommClass (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)ᵐᵒᵖ carrier]
  /-- The part of degree `a`. -/
  piece : ℤ → Submodule k carrier
  isInternal : DirectSum.IsInternal piece
  smul_mem : ∀ {a b : ℤ} {f : MvPolynomial (Fin n) k} {m : carrier}, f ∈ polyPiece k n a →
    m ∈ piece b → f • m ∈ piece (b + a)
  op_smul_mem : ∀ {a b : ℤ} {f : MvPolynomial (Fin n) k} {m : carrier}, f ∈ polyPiece k n a →
    m ∈ piece b → op f • m ∈ piece (b + a)

namespace GradedBimodule

variable {k n}

instance (M : GradedBimodule k n) : AddCommGroup M.carrier := M.addCommGroup

instance (M : GradedBimodule k n) : Module k M.carrier := M.module

instance (M : GradedBimodule k n) : Module (MvPolynomial (Fin n) k) M.carrier := M.left

instance (M : GradedBimodule k n) : Module (MvPolynomial (Fin n) k)ᵐᵒᵖ M.carrier := M.right

instance (M : GradedBimodule k n) : IsScalarTower k (MvPolynomial (Fin n) k) M.carrier :=
  M.leftTower

instance (M : GradedBimodule k n) : IsScalarTower k (MvPolynomial (Fin n) k)ᵐᵒᵖ M.carrier :=
  M.rightTower

instance (M : GradedBimodule k n) :
    SMulCommClass (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)ᵐᵒᵖ M.carrier :=
  M.smulComm

/-- The parts of a graded bimodule as additive subgroups. -/
abbrev part (M : GradedBimodule k n) (a : ℤ) : AddSubgroup M.carrier :=
  (M.piece a).toAddSubgroup

instance : Category (GradedBimodule k n) where
  Hom M N := GradedBimod.Hom (MvPolynomial (Fin n) k) M.part N.part
  id M := ⟨AddMonoidHom.id _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩
  comp f g := ⟨g.1.comp f.1, fun r m => by simp [f.2.1 r m, g.2.1 r],
    fun r m => by simp [f.2.2.1 r m, g.2.2.1 r], fun j m hm => g.2.2.2 j _ (f.2.2.2 j m hm)⟩

instance (M N : GradedBimodule k n) : AddCommGroup (M ⟶ N) :=
  inferInstanceAs (AddCommGroup (GradedBimod.Hom (MvPolynomial (Fin n) k) M.part N.part))

instance : Preadditive (GradedBimodule k n) where
  add_comp _ _ _ f f' g := Subtype.ext (AddMonoidHom.ext fun m => map_add g.1 (f.1 m) (f'.1 m))
  comp_add _ _ _ _ _ _ := rfl

/-- A bimodule map is linear over the ground ring. -/
def linear {M N : GradedBimodule k n} (f : M ⟶ N) : M.carrier →ₗ[k] N.carrier where
  toFun := f.1
  map_add' := map_add f.1
  map_smul' c m := by
    rw [← algebraMap_smul (MvPolynomial (Fin n) k) c m, f.2.1, algebraMap_smul, RingHom.id_apply]

/-- The left multiplication by a variable on a graded bimodule. -/
def mulLeft (M : GradedBimodule k n) (i : Fin n) : M.carrier →ₗ[k] M.carrier :=
  Algebra.lsmul k k M.carrier (MvPolynomial.X i : MvPolynomial (Fin n) k)

/-- The right multiplication by a variable on a graded bimodule. -/
def mulRight (M : GradedBimodule k n) (i : Fin n) : M.carrier →ₗ[k] M.carrier :=
  Algebra.lsmul k k M.carrier (op (MvPolynomial.X i : MvPolynomial (Fin n) k))

/-- The left multiplications by the variables commute. -/
theorem mulLeft_comm (M : GradedBimodule k n) (i j : Fin n) :
    M.mulLeft i ∘ₗ M.mulLeft j = M.mulLeft j ∘ₗ M.mulLeft i :=
  LinearMap.ext fun m => smul_comm (MvPolynomial.X i : MvPolynomial (Fin n) k)
    (MvPolynomial.X j : MvPolynomial (Fin n) k) m

/-- The right multiplications by the variables commute. -/
theorem mulRight_comm (M : GradedBimodule k n) (i j : Fin n) :
    M.mulRight i ∘ₗ M.mulRight j = M.mulRight j ∘ₗ M.mulRight i :=
  LinearMap.ext fun m => smul_comm (op (MvPolynomial.X i : MvPolynomial (Fin n) k))
    (op (MvPolynomial.X j : MvPolynomial (Fin n) k)) m

/-- The left and the right multiplications by the variables commute. -/
theorem mulLeft_mulRight_comm (M : GradedBimodule k n) (i j : Fin n) :
    M.mulLeft i ∘ₗ M.mulRight j = M.mulRight j ∘ₗ M.mulLeft i :=
  LinearMap.ext fun m => smul_comm (MvPolynomial.X i : MvPolynomial (Fin n) k)
    (op (MvPolynomial.X j : MvPolynomial (Fin n) k)) m

/-- A bimodule map commutes with the left multiplications by the variables. -/
theorem linear_mulLeft {M N : GradedBimodule k n} (f : M ⟶ N) (i : Fin n) :
    linear f ∘ₗ M.mulLeft i = N.mulLeft i ∘ₗ linear f :=
  LinearMap.ext fun m => f.2.1 (MvPolynomial.X i) m

/-- A bimodule map commutes with the right multiplications by the variables. -/
theorem linear_mulRight {M N : GradedBimodule k n} (f : M ⟶ N) (i : Fin n) :
    linear f ∘ₗ M.mulRight i = N.mulRight i ∘ₗ linear f :=
  LinearMap.ext fun m => f.2.2.1 (MvPolynomial.X i) m

/-- A map of graded bimodules is given by a linear map that commutes with the multiplications by
the variables and preserves the degrees. -/
def homMk {M N : GradedBimodule k n} (f : M.carrier →ₗ[k] N.carrier)
    (hl : ∀ i m, f (M.mulLeft i m) = N.mulLeft i (f m))
    (hr : ∀ i m, f (M.mulRight i m) = N.mulRight i (f m))
    (hp : ∀ a, ∀ m ∈ M.piece a, f m ∈ N.piece a) : M ⟶ N :=
  ⟨f.toAddMonoidHom, fun r m => by
    change f (r • m) = r • f m
    induction r using MvPolynomial.induction_on generalizing m with
    | C c => rw [← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
    | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
    | mul_X p i hp => rw [mul_smul, hp, mul_smul]; exact congrArg _ (hl i m), fun r m => by
    change f (op r • m) = op r • f m
    induction r using MvPolynomial.induction_on generalizing m with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← MulOpposite.algebraMap_apply, algebraMap_smul,
        algebraMap_smul, map_smul]
    | add p q hp hq => rw [op_add, add_smul, add_smul, map_add, hp, hq]
    | mul_X p i hp =>
      rw [mul_comm, op_mul, mul_smul, hp, mul_smul]
      exact congrArg _ (hr i m), hp⟩

end GradedBimodule

end Checks.SoergelComplexes
