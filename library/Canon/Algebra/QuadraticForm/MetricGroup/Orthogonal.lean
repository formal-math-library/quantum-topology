import Canon.Algebra.QuadraticForm.MetricGroup.Lagrangian
import Canon.CategoryTheory.Monoidal.Action.VecG
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.QuadraticForm.Basic

universe u v

namespace QuadraticMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The orthogonal group `O(E, q)`: the automorphisms `g` of `E` preserving the quadratic form,
`q(g x) = q(x)` for all `x`. Defined for a quadratic map on any module; a metric group is the case
`R = ℤ`, `E` finite and `q` non-degenerate.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.4, unnumbered, p. 8.
Catalogue: rt-def-orthogonal-group. -/
def orthogonalGroup (Q : QuadraticMap R M N) : Subgroup (M ≃ₗ[R] M) where
  carrier := {g | ∀ x, Q (g x) = Q x}
  one_mem' := by intro x; rfl
  mul_mem' := by
    intro g h hg hh x
    exact (hg (h x)).trans (hh x)
  inv_mem' := by
    intro g hg x
    exact (hg (g⁻¹ x)).symm.trans (congrArg Q (g.apply_symm_apply x))

end QuadraticMap

namespace LinearEquiv

variable {E : Type*} [AddCommGroup E] [Finite E]

/-- The determinant-type invariant `det(g) ∈ ℚ×_{>0}/(ℚ×_{>0})²` of an automorphism `g` of a
finite abelian group `E`: the square class of the order `|(g - 1)E|` of the image of `g - 1`.
The source defines it for `g ∈ O(E, q)`; the formula makes sense for every automorphism.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.6, unnumbered
(p. 10).
Catalogue: rt-con-determinant-type-invariant-orthogonal-transformation-metric-. -/
noncomputable def squareClassDet (g : E ≃ₗ[ℤ] E) : NNRat.SquareClass :=
  QuotientGroup.mk (Units.mk0 (Nat.card (LinearMap.range ((g : E →ₗ[ℤ] E) - LinearMap.id)) : ℚ≥0)
    (Nat.cast_ne_zero.2 Nat.card_pos.ne'))

end LinearEquiv

namespace QuadraticMap

variable {E N : Type*} [AddCommGroup E] [Finite E] [AddCommMonoid N] [Module ℤ N]

/-- The special orthogonal group `SO(E, q)` of a finite metric group: the kernel of the
determinant `det : O(E, q) → ℚ×_{>0}/(ℚ×_{>0})²`, i.e. the `g ∈ O(E, q)` with `det(g) = 1`. It is
a set of automorphisms; it is a subgroup once `det` is known to be a homomorphism.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, Definition 2.9.
Catalogue: rt-def-special-orthogonal-group. -/
def metricSpecialOrthogonalGroup (Q : QuadraticMap ℤ E N) : Set (E ≃ₗ[ℤ] E) :=
  {g | g ∈ Q.orthogonalGroup ∧ g.squareClassDet = 1}

end QuadraticMap

namespace LinearMap.BilinForm

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- The orthogonal group `O(W)` (written `O_n`, `n = dim W`) of a bilinear form `( , )` on `W`:
the linear automorphisms `g` with `(g x, g y) = (x, y)` for all `x, y`. The source takes `W` an
`n`-dimensional complex vector space and `( , )` symmetric and nondegenerate.
See more: Beilinson, Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, 4.3.1, unnumbered (p. 148).
Catalogue: rt-not-orthogonal-group-special-orthogonal-group. -/
def orthogonalGroup (B : LinearMap.BilinForm R W) : Subgroup (W ≃ₗ[R] W) where
  carrier := {g | ∀ x y, B (g x) (g y) = B x y}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro g h hg hh x y
    exact (hg (h x) (h y)).trans (hh x y)
  inv_mem' := by
    intro g hg x y
    exact (hg (g⁻¹ x) (g⁻¹ y)).symm.trans
      (by rw [LinearEquiv.coe_inv, g.apply_symm_apply, g.apply_symm_apply])

/-- The special orthogonal group `SO(W)` (written `SO_n`): the elements of `O(W)` of determinant
one.
See more: Beilinson, Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, 4.3.1, unnumbered (p. 148).
Catalogue: rt-not-orthogonal-group-special-orthogonal-group. -/
noncomputable def detSpecialOrthogonalGroup (B : LinearMap.BilinForm R W) : Subgroup (W ≃ₗ[R] W) :=
  B.orthogonalGroup ⊓ (LinearEquiv.det : (W ≃ₗ[R] W) →* Rˣ).ker

end LinearMap.BilinForm

namespace Group

variable {N : Type*} [Group N] {M : Type*} [CommGroup M]

/-- The group `Z(N, ω)`, for a 3-cocycle `ω` on `N` with values in `M` (the source's `k×`): the
kernel of `z ↦ [c_z]`, `Z(N) → H²(N, M)`, where `c_z(a, b) = ω(z, a, b) ω(a, b, z) ω(a, z, b)⁻¹`.
So `z` is central in `N` and `c_z = ∂r` is a coboundary, `c_z(a, b) = r(a) r(b) r(ab)⁻¹` for some
`r : N → M`; equivalently `V_z` carries a structure of a central object of `Vec_{N,ω}`. Defined as
a set for any function `ω`; it is a subgroup when `ω` is a 3-cocycle.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §11.3, unnumbered.
Catalogue: rt-def-group-z. -/
def twistedCenter (ω : N → N → N → M) : Set N :=
  {z | z ∈ Subgroup.center N ∧
    ∃ r : N → M, ∀ a b : N, r a * r b / r (a * b) = ω z a b * ω a b z / ω a z b}

end Group

namespace CategoryTheory.VecGModule

variable (k : Type u) [Field k] {H : Type v} [Group H] [DecidableEq H]

/-- The simple object `V_h` of `Vec_{H,ω}`, `h ∈ H`: the line `k` placed in degree `h`. Objects of
`Vec_{H,ω}` are the finite-dimensional `H`-graded spaces whatever `ω` is (`ω` twists only the
associator), realised as `M(1, 1) = VecGModule k ⊥ 1`, `Vec_H` as a module over itself.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §11.1, unnumbered.
Catalogue: rt-not-simple-objects-vec-h. -/
def single (h : H) : VecGModule k (⊥ : Subgroup H) 1 where
  carrier := k
  grading g := if g = h then ⊤ else ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun i => by
      by_cases hi : i = h
      · subst hi
        exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => (if_neg hj).le)
      · exact disjoint_bot_left.mono_left (if_neg hi).le)
    (eq_top_iff.2 (le_iSup_of_le h (if_pos rfl).ge))
  act _ := LinearEquiv.refl k k
  act_mem b a v hv := by
    have hb : ((⊥ : Subgroup H).subtype b) = 1 := Subgroup.mem_bot.1 b.2
    rw [hb, mul_one]
    exact hv
  act_mul _ _ v := by
    simp only [LinearEquiv.refl_apply, Pi.one_apply, Units.val_one, smul_eq_mul, one_mul]

end CategoryTheory.VecGModule
