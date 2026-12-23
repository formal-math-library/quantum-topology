/-
Free modules over the algebra with one odd generator of square one.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-!
# Free modules over `K[η]`, `η ^ 2 = 1`

The category of the free modules of finite rank over the commutative algebra `K[η]` with one
generator `η` of square `1`.  A morphism is a matrix over `K[η]`, written `f + g η` with two
matrices `f` and `g` over `K`.  With `η` odd this is the category of boundary conditions of the
two-dimensional spin theory that takes the values `1` and `-1` on even and odd spin structures.

## Main definitions

* `ComplementaryLemmas.EtaModule`: a free module over `K[η]`, given by its rank.
* `ComplementaryLemmas.EtaModule.parity`: the involution `f + g η ↦ f - g η` of the morphisms.
* `ComplementaryLemmas.EtaModule.evenTrace`, `ComplementaryLemmas.EtaModule.oddTrace`: the traces of `f` and `g`.
-/

open CategoryTheory Matrix

universe u

namespace ComplementaryLemmas

/-- A free module over `K[η]`, `η ^ 2 = 1`, given by its rank. -/
structure EtaModule (K : Type u) where
  /-- The rank of the module. -/
  rank : ℕ

namespace EtaModule

variable {K : Type u} [Field K]

/-- A morphism is a matrix `f + g η` over `K[η]`; morphisms compose as matrices do, the first one
on the left. -/
instance : Category (EtaModule K) where
  Hom a b := Matrix (Fin a.rank) (Fin b.rank) K × Matrix (Fin a.rank) (Fin b.rank) K
  id a := (1, 0)
  comp f g := (f.1 * g.1 + f.2 * g.2, f.1 * g.2 + f.2 * g.1)
  id_comp f := by simp
  comp_id f := by simp
  assoc f g h := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Prod.mk.injEq]
    constructor <;> abel

variable {a b c : EtaModule K}

theorem id_def (a : EtaModule K) : 𝟙 a = ((1, 0) : Matrix _ _ K × Matrix _ _ K) := rfl

theorem comp_def (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = (f.1 * g.1 + f.2 * g.2, f.1 * g.2 + f.2 * g.1) := rfl

instance : Preadditive (EtaModule K) where
  homGroup a b := inferInstanceAs
    (AddCommGroup (Matrix (Fin a.rank) (Fin b.rank) K × Matrix (Fin a.rank) (Fin b.rank) K))
  add_comp a b c f f' g := by
    change ((f.1 + f'.1) * g.1 + (f.2 + f'.2) * g.2, (f.1 + f'.1) * g.2 + (f.2 + f'.2) * g.1) =
      (f.1 * g.1 + f.2 * g.2 + (f'.1 * g.1 + f'.2 * g.2),
        f.1 * g.2 + f.2 * g.1 + (f'.1 * g.2 + f'.2 * g.1))
    simp only [Matrix.add_mul, Prod.mk.injEq]
    constructor <;> abel
  comp_add a b c f g g' := by
    change (f.1 * (g.1 + g'.1) + f.2 * (g.2 + g'.2), f.1 * (g.2 + g'.2) + f.2 * (g.1 + g'.1)) =
      (f.1 * g.1 + f.2 * g.2 + (f.1 * g'.1 + f.2 * g'.2),
        f.1 * g.2 + f.2 * g.1 + (f.1 * g'.2 + f.2 * g'.1))
    simp only [Matrix.mul_add, Prod.mk.injEq]
    constructor <;> abel

instance : Linear K (EtaModule K) where
  homModule a b := inferInstanceAs
    (Module K (Matrix (Fin a.rank) (Fin b.rank) K × Matrix (Fin a.rank) (Fin b.rank) K))
  smul_comp a b c r f g := by
    change (r • f.1 * g.1 + r • f.2 * g.2, r • f.1 * g.2 + r • f.2 * g.1) =
      (r • (f.1 * g.1 + f.2 * g.2), r • (f.1 * g.2 + f.2 * g.1))
    simp only [Matrix.smul_mul, smul_add]
  comp_smul a b c f r g := by
    change (f.1 * r • g.1 + f.2 * r • g.2, f.1 * r • g.2 + f.2 * r • g.1) =
      (r • (f.1 * g.1 + f.2 * g.2), r • (f.1 * g.2 + f.2 * g.1))
    simp only [Matrix.mul_smul, smul_add]

/-- The spaces of morphisms are finite-dimensional. -/
theorem finite_hom (a b : EtaModule K) : Module.Finite K (a ⟶ b) :=
  inferInstanceAs (Module.Finite K
    (Matrix (Fin a.rank) (Fin b.rank) K × Matrix (Fin a.rank) (Fin b.rank) K))

/-- The involution `f + g η ↦ f - g η`, for which `η` is odd. -/
def parity (a b : EtaModule K) : (a ⟶ b) →ₗ[K] (a ⟶ b) :=
  (LinearMap.prodMap LinearMap.id (-LinearMap.id) :
    Matrix (Fin a.rank) (Fin b.rank) K × Matrix (Fin a.rank) (Fin b.rank) K →ₗ[K]
      Matrix (Fin a.rank) (Fin b.rank) K × Matrix (Fin a.rank) (Fin b.rank) K)

theorem parity_apply (f : a ⟶ b) : parity a b f = (f.1, -f.2) := rfl

theorem parity_parity (f : a ⟶ b) : parity a b (parity a b f) = f :=
  Prod.ext rfl (neg_neg f.2)

theorem parity_comp (f : a ⟶ b) (g : b ⟶ c) :
    parity a c (f ≫ g) = parity a b f ≫ parity b c g := by
  simp only [parity_apply, comp_def, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_add]

/-- The trace `f + g η ↦ tr f`, which is even. -/
def evenTrace (a : EtaModule K) : (a ⟶ a) →ₗ[K] K :=
  (traceLinearMap (Fin a.rank) K K ∘ₗ LinearMap.fst K _ _ :
    Matrix (Fin a.rank) (Fin a.rank) K × Matrix (Fin a.rank) (Fin a.rank) K →ₗ[K] K)

theorem evenTrace_apply (f : a ⟶ a) : evenTrace a f = f.1.trace := rfl

theorem evenTrace_comm (f : a ⟶ b) (g : b ⟶ a) : evenTrace a (f ≫ g) = evenTrace b (g ≫ f) := by
  simp only [evenTrace_apply, comp_def, trace_add]
  rw [trace_mul_comm f.1, trace_mul_comm f.2]

theorem eq_zero_of_evenTrace (f : a ⟶ b) (h : ∀ g : b ⟶ a, evenTrace a (f ≫ g) = 0) : f = 0 := by
  refine Prod.ext (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => ?_)
  · have h1 := h (single j i 1, 0)
    simpa [evenTrace_apply, comp_def, trace_mul_single] using h1
  · have h1 := h (0, single j i 1)
    simpa [evenTrace_apply, comp_def, trace_mul_single] using h1

/-- The linear form `f + g η ↦ tr g`, which is odd. -/
def oddTrace (a : EtaModule K) : (a ⟶ a) →ₗ[K] K :=
  (traceLinearMap (Fin a.rank) K K ∘ₗ LinearMap.snd K _ _ :
    Matrix (Fin a.rank) (Fin a.rank) K × Matrix (Fin a.rank) (Fin a.rank) K →ₗ[K] K)

theorem oddTrace_apply (f : a ⟶ a) : oddTrace a f = f.2.trace := rfl

theorem oddTrace_comm (f : a ⟶ b) (g : b ⟶ a) : oddTrace a (f ≫ g) = oddTrace b (g ≫ f) := by
  simp only [oddTrace_apply, comp_def, trace_add]
  rw [trace_mul_comm f.1, trace_mul_comm f.2, add_comm]

theorem eq_zero_of_oddTrace (f : a ⟶ b) (h : ∀ g : b ⟶ a, oddTrace a (f ≫ g) = 0) : f = 0 := by
  refine Prod.ext (Matrix.ext fun i j => ?_) (Matrix.ext fun i j => ?_)
  · have h1 := h (0, single j i 1)
    simpa [oddTrace_apply, comp_def, trace_mul_single] using h1
  · have h1 := h (single j i 1, 0)
    simpa [oddTrace_apply, comp_def, trace_mul_single] using h1

end EtaModule

end ComplementaryLemmas
