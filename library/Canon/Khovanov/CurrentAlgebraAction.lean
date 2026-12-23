/-
The action of the exterior current algebra of sl₂ on the sutured annular chain complex.
-/
import Canon.Khovanov.AnnularHomology
import Canon.Khovanov.LeePhi
import Canon.LieSuper.ExteriorCurrent
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The action of `sl₂(∧)` on the sutured annular complex

Each essential circle of a resolution carries the defining representation `V` of `sl₂` or its
dual, according to the sign of the circle, and each trivial circle a trivial representation.
The odd generators act by the parts of the Khovanov differential and of Lee's deformation that
change the annular grading.

## Main definitions

* `KhovanovB.circleEntry`: the matrices of `V` and of its dual.
* `KhovanovB.evenOperator`: the tensor product action on the chains.
* `KhovanovB.slTwoWedge`: the exterior current algebra of `sl₂(ℂ)`, on the pairs `(a, b)` standing
  for `a ⊗ 1 + b ⊗ ω`.
* `KhovanovB.lowerOperator`, `KhovanovB.raiseOperator`: the operators `∂₋` and `∂₊^Lee`.
* `FurtherTheory.AnnularCurrent.GradedLieSuperalgebra`: Lie superalgebras graded by the integers.
* `FurtherTheory.AnnularCurrent.slTwoWedgeDg`: the graded Lie superalgebra `sl₂(∧)_dg`.
* `KhovanovB.chainAction`: the action `Φ` of `sl₂(∧)_dg` on the chains.
* `KhovanovB.currentOperator`: the restriction of `Φ` to the elements of `sl₂(∧)`.
* `KhovanovB.IsAnnularAction`: a representation on homology induced by these operators.
-/

noncomputable section

namespace KhovanovB

open Diagram

universe u

/-- The index of a label in the basis `v₊`, `v₋` of the defining representation: `v₊` is `0` and
`v₋` is `1`. -/
def labelIndex (b : Bool) : Fin 2 := bif b then 1 else 0

variable (R : Type u) [CommRing R]

/-- The entry at the labels `(b, a)`, the coefficient of `b` in the image of `a`, of the matrix by
which `M` acts on an essential circle of sign `ε`: for `ε = 1` on `V` with basis `v₊`, `v₋`, where
it is `M`; otherwise on the dual of `V` with the basis `v̄₊`, `v̄₋` in which `v̄₊` is dual to `v₋`
and `v̄₋` to `v₊`, where it is minus the transpose. -/
def circleEntry (ε : ℤ) (b a : Bool) : Matrix (Fin 2) (Fin 2) R →ₗ[R] R :=
  if ε = 1 then Matrix.entryLinearMap R R (labelIndex b) (labelIndex a)
  else -Matrix.entryLinearMap R R (labelIndex !a) (labelIndex !b)

/-- The matrix of the action of `M` on the chains: the coefficient of `y` in the image of `x` is
the sum, over the essential circles `C` of `x` and the labels `b` for which `y` is `x` with `C`
relabelled by `b`, of the entry at `(b, label of C)` of the matrix of `C`. -/
def evenMatrix (A : AnnularPD) :
    Matrix (Fin 2) (Fin 2) R →ₗ[R] Matrix (EnhancedState A.toPD) (EnhancedState A.toPD) R where
  toFun M := Matrix.of fun x y => ∑ C : A.toPD.Circle x.state, ∑ b : Bool,
    if A.IsEssential x.state C ∧ y = ⟨x.state, Function.update x.label C b⟩ then
      circleEntry R (A.circleSign x.state C) b (x.label C) M
    else 0
  map_add' M N := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib, map_add]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  map_smul' r M := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, map_smul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp

/-- The action of a `2 × 2` matrix `M` on the sutured annular chains through the tensor product of
the defining representation `V` on the labels of every essential circle of sign `ε = 1` and of its
dual on every essential circle of sign `-1`, trivial on the labels of trivial circles: the sum
over the essential circles of the action of `M` on that circle, the other labels kept.

See more: glw-annular-khovanov-homology p.12
See more: glw-annular-khovanov-homology p.11
Convention: V has basis v₊, v₋ in this order and the dual has v̄₊ dual to v₋ and v̄₋ dual to v₊, so that both labels v± have weight ±1; the formula is stated for all of gl₂ over any commutative ring, as the source remarks for gl₂. -/
def evenOperator (A : AnnularPD) :
    Matrix (Fin 2) (Fin 2) R →ₗ[R] Module.End R (EnhancedState A.toPD → R) where
  toFun M := Matrix.vecMulLinear (evenMatrix R A M)
  map_add' M N := by
    refine LinearMap.ext fun v => ?_
    simp
  map_smul' r M := by
    refine LinearMap.ext fun v => ?_
    simp

/-- The exterior current Lie superalgebra `sl₂(∧) = sl₂(ℂ) ⊗ ℂ[ω]/(ω²)`.

See more: glw-annular-khovanov-homology p.8 -/
def slTwoWedge : LieSuperalgebraB ℂ
    (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :=
  LieSuperalgebraB.exteriorCurrent ℂ _

end KhovanovB

namespace FurtherTheory.AnnularCurrent

open KhovanovB

/-- A Lie superalgebra graded by the integers: the space is the direct sum of the parts of degree
`n`, the bracket adds degrees, and an element of degree `n` has the parity of `n`.

See more: glw-annular-khovanov-homology p.18 -/
structure GradedLieSuperalgebra (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    extends LieSuperalgebraB R L where
  /-- The part of degree `n`. -/
  degree : ℤ → Submodule R L
  /-- The space is the direct sum of the parts of all degrees. -/
  isInternal : DirectSum.IsInternal degree
  /-- An element of degree `n` is homogeneous of parity `n`. -/
  degree_le_part : ∀ n : ℤ, degree n ≤ part n
  /-- The bracket adds degrees. -/
  bracket_mem_degree : ∀ (m n : ℤ) (x y : L), x ∈ degree m → y ∈ degree n →
    bracket x y ∈ degree (m + n)

/-- The space of `sl₂(∧)_dg`: an element `(p, δ, Δ, ξ)` is `p + δ d + Δ D + ξ x`, where `p` is an
element of `sl₂(∧)`, standing for its lift to the span of `e`, `f`, `h`, `v₂`, `v₋₂`, `ṽ₀`. -/
abbrev DgSpace : Type :=
  (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) × ℂ × ℂ × ℂ

/-- The bracket of `sl₂(∧)_dg`.  On the elements `p` it is that of `sl₂(∧)` plus a multiple of `x`;
two odd elements `b + δ d + Δ D` and `b' + δ' d + Δ' D` have the bracket
`(tr (b b') - δ Δ' - Δ δ') x`; and `x` is central. -/
def dgBracket : DgSpace →ₗ[ℂ] DgSpace →ₗ[ℂ] DgSpace :=
  LinearMap.mk₂ ℂ
    (fun u v => (slTwoWedge.bracket u.1 v.1, 0, 0,
      Matrix.trace (u.1.2.1 * v.1.2.1) - u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1))
    (fun u u' v => by simp [add_mul]; ring)
    (fun r u v => by simp; ring)
    (fun u v v' => by simp [mul_add]; ring)
    (fun r u v => by simp; ring)

/-- The parts of `sl₂(∧)_dg`: `e`, `f`, `h`, `x` are even, and `v₂`, `v₋₂`, `ṽ₀`, `d`, `D` odd. -/
def dgPart (i : ZMod 2) : Submodule ℂ DgSpace :=
  if i = 0 then (slTwoWedge.part 0).prod (Submodule.prod ⊥ (Submodule.prod ⊥ ⊤))
  else (slTwoWedge.part 1).prod (Submodule.prod ⊤ (Submodule.prod ⊤ ⊥))

/-- A homogeneous element of `sl₂(∧)_dg` is `a + ξ x` in degree `0` and `b + δ d + Δ D` in
degree `1`. -/
theorem exists_of_mem_dgPart {i : ZMod 2} {u : DgSpace} (hu : u ∈ dgPart i) :
    (i = 0 ∧ ∃ a ξ, u = ((a, 0), 0, 0, ξ)) ∨ (i = 1 ∧ ∃ b δ Δ, u = ((0, b), δ, Δ, 0)) := by
  obtain ⟨p, δ, Δ, ξ⟩ := u
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
  · simp only [dgPart, if_true, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top,
      and_true] at hu
    obtain ⟨hp, rfl, rfl⟩ := hu
    rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ _ hp with ⟨-, a, rfl⟩ | ⟨h, -⟩
    · exact .inl ⟨rfl, a, ξ, rfl⟩
    · exact absurd h (by decide)
  · simp only [dgPart, one_ne_zero, if_false, Submodule.mem_prod, Submodule.mem_bot,
      Submodule.mem_top, true_and] at hu
    obtain ⟨hp, rfl⟩ := hu
    rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ _ hp with ⟨h, -⟩ | ⟨-, b, rfl⟩
    · exact absurd h (by decide)
    · exact .inr ⟨rfl, b, δ, Δ, rfl⟩

/-- The degrees of `sl₂(∧)_dg`: `e`, `f`, `h` have degree `0`; `v₂`, `v₋₂`, `ṽ₀`, `d`, `D` have
degree `1`; and `x` has degree `2`. -/
def dgDegree (n : ℤ) : Submodule ℂ DgSpace :=
  if n = 0 then (slTwoWedge.part 0).prod ⊥
  else if n = 1 then (slTwoWedge.part 1).prod (Submodule.prod ⊤ (Submodule.prod ⊤ ⊥))
  else if n = 2 then (⊥ : Submodule ℂ _).prod (Submodule.prod ⊥ (Submodule.prod ⊥ ⊤))
  else ⊥

/-- An element of degree `n` is `a` in degree `0`, `b + δ d + Δ D` in degree `1`, `ξ x` in
degree `2`, and `0` in every other degree. -/
theorem exists_of_mem_dgDegree {n : ℤ} {u : DgSpace} (hu : u ∈ dgDegree n) :
    (n = 0 ∧ ∃ a, u = ((a, 0), 0, 0, 0)) ∨ (n = 1 ∧ ∃ b δ Δ, u = ((0, b), δ, Δ, 0)) ∨
      (n = 2 ∧ ∃ ξ, u = ((0, 0), 0, 0, ξ)) ∨ u = 0 := by
  obtain ⟨p, δ, Δ, ξ⟩ := u
  rw [dgDegree] at hu
  split_ifs at hu with h0 h1 h2 <;>
    simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, true_and, and_true,
      Prod.mk_eq_zero] at hu
  · obtain ⟨hp, rfl, rfl, rfl⟩ := hu
    rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ _ hp with ⟨-, a, rfl⟩ | ⟨h, -⟩
    · exact .inl ⟨h0, a, rfl⟩
    · exact absurd h (by decide)
  · obtain ⟨hp, rfl⟩ := hu
    rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ _ hp with ⟨h, -⟩ | ⟨-, b, rfl⟩
    · exact absurd h (by decide)
    · exact .inr (.inl ⟨h1, b, δ, Δ, rfl⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := hu
    exact .inr (.inr (.inl ⟨h2, ξ, rfl⟩))
  · exact .inr (.inr (.inr (by simpa using hu)))

/-- The space is the direct sum of the degrees. -/
theorem isInternal_dgDegree : DirectSum.IsInternal dgDegree := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun n => Submodule.disjoint_def.2 fun u hu hu' => ?_, Submodule.eq_top_iff'.2 fun u => ?_⟩
  · rcases exists_of_mem_dgDegree hu with ⟨rfl, a, rfl⟩ | ⟨rfl, b, δ, Δ, rfl⟩ |
      ⟨rfl, ξ, rfl⟩ | rfl
    · have h : (⨆ (m : ℤ) (_ : m ≠ 0), dgDegree m) ≤
          LinearMap.ker ((LinearMap.fst ℂ _ _).comp (LinearMap.fst ℂ _ _)) :=
        iSup₂_le fun m hm v hv => by
          rcases exists_of_mem_dgDegree hv with ⟨rfl, -⟩ | ⟨-, _, _, _, rfl⟩ | ⟨-, _, rfl⟩ | rfl <;>
            simp_all
      simpa using h hu'
    · have h : (⨆ (m : ℤ) (_ : m ≠ 1), dgDegree m) ≤
          LinearMap.ker (((LinearMap.snd ℂ _ _).comp (LinearMap.fst ℂ _ _)).prod
            (((LinearMap.fst ℂ _ _).comp (LinearMap.snd ℂ _ _)).prod
              ((LinearMap.fst ℂ _ _).comp
                ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _))))) :=
        iSup₂_le fun m hm v hv => by
          rcases exists_of_mem_dgDegree hv with ⟨-, _, rfl⟩ | ⟨rfl, -⟩ | ⟨-, _, rfl⟩ | rfl <;>
            simp_all
      have h' := h hu'
      simp only [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, Prod.mk_eq_zero] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      rfl
    · have h : (⨆ (m : ℤ) (_ : m ≠ 2), dgDegree m) ≤
          LinearMap.ker ((LinearMap.snd ℂ _ _).comp
            ((LinearMap.snd ℂ _ _).comp (LinearMap.snd ℂ _ _))) :=
        iSup₂_le fun m hm v hv => by
          rcases exists_of_mem_dgDegree hv with ⟨-, _, rfl⟩ | ⟨-, _, _, _, rfl⟩ | ⟨rfl, -⟩ | rfl <;>
            simp_all
      simpa using h hu'
    · rfl
  · obtain ⟨⟨a, b⟩, δ, Δ, ξ⟩ := u
    have h0 : (((a, 0), 0, 0, 0) : DgSpace) ∈ dgDegree 0 := by
      simp [dgDegree, slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]
    have h1 : (((0, b), δ, Δ, 0) : DgSpace) ∈ dgDegree 1 := by
      simp [dgDegree, slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]
    have h2 : (((0, 0), 0, 0, ξ) : DgSpace) ∈ dgDegree 2 := by simp [dgDegree]
    have h := add_mem (add_mem (Submodule.mem_iSup_of_mem 0 h0) (Submodule.mem_iSup_of_mem 1 h1))
      (Submodule.mem_iSup_of_mem 2 h2)
    simpa using h

/-- The parity of an element of degree `n` is that of `n`. -/
theorem dgDegree_le_dgPart (n : ℤ) : dgDegree n ≤ dgPart n := by
  intro u hu
  rcases exists_of_mem_dgDegree hu with ⟨rfl, a, rfl⟩ | ⟨rfl, b, δ, Δ, rfl⟩ | ⟨rfl, ξ, rfl⟩ | rfl
  all_goals first
    | exact zero_mem _
    | simp [dgPart, slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart,
        (by decide : (2 : ZMod 2) = 0)]

/-- The bracket adds degrees. -/
theorem dgBracket_mem_dgDegree (m n : ℤ) (u v : DgSpace) (hu : u ∈ dgDegree m)
    (hv : v ∈ dgDegree n) : dgBracket u v ∈ dgDegree (m + n) := by
  rcases exists_of_mem_dgDegree hu with
    ⟨rfl, a, rfl⟩ | ⟨rfl, b, δ, Δ, rfl⟩ | ⟨rfl, ξ, rfl⟩ | rfl <;>
    rcases exists_of_mem_dgDegree hv with ⟨rfl, a', rfl⟩ | ⟨rfl, b', δ', Δ', rfl⟩ |
      ⟨rfl, ξ', rfl⟩ | rfl <;>
    first
    | simp only [map_zero, LinearMap.zero_apply, zero_mem]
    | simp [dgDegree, dgBracket, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
        LieSuperalgebraB.currentBracket, LieSuperalgebraB.currentPart]

/-- The ℤ-graded Lie superalgebra `sl₂(∧)_dg`, with even generators `e`, `f`, `h` and odd generators
`v₂`, `v₋₂`, `d`, `D`, given on its basis `e`, `f`, `h`, `v₂`, `v₋₂`, `ṽ₀ = [e, v₋₂]`, `d`, `D`,
`x = [v₂, v₋₂] = -[d, D]`, whose degrees are `0` for `e`, `f`, `h`, `2` for `x` and `1` for the
others: modulo the line of the central element `x`, it is the sum of `sl₂(∧)` and an abelian algebra
on `d` and `D`.

See more: glw-annular-khovanov-homology p.19
See more: glw-annular-khovanov-homology p.18
Convention: it is given by the brackets on the source's basis instead of by generators and relations, the pairs of sl₂(∧) standing for e, f, h and for v₂, v₋₂, ṽ₀ as e ⊗ ω, f ⊗ ω, h ⊗ ω. -/
def slTwoWedgeDg : GradedLieSuperalgebra ℂ DgSpace where
  part := dgPart
  isCompl := by
    have h := slTwoWedge.isCompl
    refine IsCompl.of_eq ?_ ?_
    · rw [dgPart, if_pos rfl, dgPart, if_neg (by decide), Submodule.prod_inf_prod, h.inf_eq_bot]
      simp [Submodule.prod_inf_prod]
    · rw [dgPart, if_pos rfl, dgPart, if_neg (by decide), Submodule.prod_sup_prod, h.sup_eq_top]
      simp [Submodule.prod_sup_prod]
  bracket := dgBracket
  bracket_mem := by
    intro i j u v hu hv
    rcases exists_of_mem_dgPart hu with ⟨rfl, a, ξ, rfl⟩ | ⟨rfl, b, δ, Δ, rfl⟩ <;>
      rcases exists_of_mem_dgPart hv with ⟨rfl, a', ξ', rfl⟩ | ⟨rfl, b', δ', Δ', rfl⟩ <;>
      simp [dgPart, dgBracket, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
        LieSuperalgebraB.currentBracket, LieSuperalgebraB.currentPart,
        (by decide : (1 : ZMod 2) + 1 = 0)]
  bracket_skew := by
    intro i j u v hu hv
    rcases exists_of_mem_dgPart hu with ⟨rfl, a, ξ, rfl⟩ | ⟨rfl, b, δ, Δ, rfl⟩ <;>
      rcases exists_of_mem_dgPart hv with ⟨rfl, a', ξ', rfl⟩ | ⟨rfl, b', δ', Δ', rfl⟩ <;>
      simp [dgBracket, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
        LieSuperalgebraB.currentBracket]
    rw [Matrix.trace_mul_comm, show ((1 : ZMod 2).val : ℕ) = 1 from rfl]
    ring
  jacobi := by
    intro i j k u v w hu hv hw
    have hp : ∀ {i : ZMod 2} {u : DgSpace}, u ∈ dgPart i → u.1 ∈ slTwoWedge.part i := fun h => by
      rcases exists_of_mem_dgPart h with ⟨rfl, a, ξ, rfl⟩ | ⟨rfl, b, δ, Δ, rfl⟩ <;>
        simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]
    have h1 := slTwoWedge.jacobi i j k _ _ _ (hp hu) (hp hv) (hp hw)
    refine Prod.ext (by simpa [dgBracket] using h1) (Prod.ext (by simp [dgBracket])
      (Prod.ext (by simp [dgBracket]) ?_))
    -- only the coefficient of `x` is left: the invariance of the trace form
    rcases exists_of_mem_dgPart hu with ⟨rfl, a, ξ, rfl⟩ | ⟨rfl, b, δ, Δ, rfl⟩ <;>
      rcases exists_of_mem_dgPart hv with ⟨rfl, a', ξ', rfl⟩ | ⟨rfl, b', δ', Δ', rfl⟩ <;>
      rcases exists_of_mem_dgPart hw with ⟨rfl, a'', ξ'', rfl⟩ | ⟨rfl, b'', δ'', Δ'', rfl⟩ <;>
      simp [dgBracket, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
        LieSuperalgebraB.currentBracket, Ring.lie_def, Matrix.trace_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, show ((1 : ZMod 2).val : ℕ) = 1 from rfl] <;>
      ring
  degree := dgDegree
  isInternal := isInternal_dgDegree
  degree_le_part := dgDegree_le_dgPart
  bracket_mem_degree := dgBracket_mem_dgDegree

/-- The space on which a graded Lie superalgebra lives. -/
abbrev Carrier {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (_ : GradedLieSuperalgebra R L) : Type _ := L

end FurtherTheory.AnnularCurrent

namespace KhovanovB

open Diagram

/-- The matrix of an element of `sl₂(ℂ)`. -/
def slMatrix : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun a := a.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The entry of the matrix of an element of `sl₂(ℂ)`, as a linear form: the coordinates with
respect to `e`, `f` and `h` are the entries at `(0, 1)`, `(1, 0)` and `(0, 0)`. -/
def slEntry (p q : Fin 2) : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) →ₗ[ℂ] ℂ :=
  (Matrix.entryLinearMap ℂ ℂ p q).comp slMatrix

/-- The operator `∂₋`: the part of the Khovanov differential that lowers the annular grading, by
`2`.  It is the operator of `v₋₂ = f ⊗ ω`.

See more: glw-annular-khovanov-homology p.9
Convention: given as the component of annular degree -2, the only negative degree that occurs, with complex coefficients. -/
def lowerOperator (A : AnnularPD) : Module.End ℂ (EnhancedState A.toPD → ℂ) :=
  kComponent ℂ mulCoeff comulCoeff A (-2)

/-- The operator `∂₊^Lee`: the part of Lee's deformation that raises the annular grading, by `2`.
It is the operator of `v₂ = e ⊗ ω`.

See more: glw-annular-khovanov-homology p.10
Convention: Lee's deformation is Lee's map Φ, the deforming term, with the signs of the Khovanov differential; its part of annular degree 2, the only positive degree that occurs, with complex coefficients. -/
def raiseOperator (A : AnnularPD) : Module.End ℂ (EnhancedState A.toPD → ℂ) :=
  kComponent ℂ phiMulCoeff phiComulCoeff A 2

/-- The operator `v₀ = [e, v₋₂]`, where `e` is the raising matrix of `sl₂`. -/
def middleOperator (A : AnnularPD) : Module.End ℂ (EnhancedState A.toPD → ℂ) :=
  evenOperator ℂ A !![0, 1; 0, 0] * lowerOperator A -
    lowerOperator A * evenOperator ℂ A !![0, 1; 0, 0]

/-- The values of `Φ` at `e`, `f`, `h`, `v₂`, `v₋₂`, `ṽ₀`: a pair `(a, b)` goes to the tensor
product action of `a` plus the combination `b₀₁ ∂₊^Lee + b₁₀ ∂₋ + b₀₀ [e, ∂₋]`. -/
abbrev currentAssignment (A : AnnularPD) :
    (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) →ₗ[ℂ]
      Module.End ℂ (EnhancedState A.toPD → ℂ) :=
  LinearMap.coprod ((evenOperator ℂ A).comp slMatrix)
    ((slEntry 0 1).smulRight (raiseOperator A) + (slEntry 1 0).smulRight (lowerOperator A) +
      (slEntry 0 0).smulRight (middleOperator A))

/-- The map `Φ` by which Grigsby, Licata and Wehrli let the dg Lie superalgebra `sl₂(∧)_dg` act on
the sutured annular chains: `e`, `f`, `h` act through `V` and its dual, `v₂` by `∂₊^Lee`, `v₋₂`
by `∂₋`, `d` by `∂₀`, `D` by `∂₀^Lee`, and so `ṽ₀ = [e, v₋₂]` by the commutator and
`x = [v₂, v₋₂]` by the anticommutator of the operators of these generators.

See more: glw-annular-khovanov-homology p.19
See more: glw-annular-khovanov-homology p.12
Convention: Φ is the linear map given by these values on the basis of sl₂(∧)_dg; that it is a homomorphism of Lie superalgebras is the source's theorem, not part of it; Lee's deformation is Lee's Φ with the signs of the differential. -/
def chainAction (A : AnnularPD) :
    FurtherTheory.AnnularCurrent.Carrier FurtherTheory.AnnularCurrent.slTwoWedgeDg →ₗ[ℂ]
      Module.End ℂ (EnhancedState A.toPD → ℂ) :=
  LinearMap.coprod (currentAssignment A)
    (LinearMap.coprod (LinearMap.id.smulRight (annularDifferential ℂ A))
      (LinearMap.coprod (LinearMap.id.smulRight (kComponent ℂ phiMulCoeff phiComulCoeff A 0))
        (LinearMap.id.smulRight
          (raiseOperator A * lowerOperator A + lowerOperator A * raiseOperator A))))

/-- The operators by which the elements of `sl₂(∧)` act on the sutured annular chains: the
restriction of `Φ` to the span of `e`, `f`, `h`, `v₂`, `v₋₂`, `ṽ₀`, so that `a ⊗ 1` acts through
`V` and its dual and `e ⊗ ω`, `f ⊗ ω`, `h ⊗ ω` act by `∂₊^Lee`, `∂₋`, `[e, ∂₋]`.

See more: glw-annular-khovanov-homology p.19
See more: glw-annular-khovanov-homology p.12
See more: glw-annular-khovanov-homology p.4
Convention: this is the restriction of Φ to the lifts of the elements of sl₂(∧), v₂, v₋₂, v₀ being e ⊗ ω, f ⊗ ω, h ⊗ ω; Φ itself, with the values at d, D and x, is chainAction; as the relations of sl₂(∧) hold only up to homotopy, it is just a linear map. -/
def currentOperator (A : AnnularPD) :
    (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) →ₗ[ℂ]
      Module.End ℂ (EnhancedState A.toPD → ℂ) :=
  ((chainAction A).comp (LinearMap.inl ℂ _ _)).copy (currentAssignment A)
    (congrArg DFunLike.coe (LinearMap.coprod_inl _ _).symm)

/-- The even and the odd part of sutured annular Khovanov homology: the classes of homological
degree even, and odd. -/
def skhParity (A : AnnularPD) (o : A.toPD.Orientation) (a : ZMod 2) : Submodule ℂ (SKh ℂ A) :=
  ⨆ (i : ℤ) (_ : (i : ZMod 2) = a) (j : ℤ) (k : ℤ), skhPiece ℂ A o i j k

/-- The linear map `ρ` is the action of `sl₂(∧)` of Grigsby, Licata and Wehrli on the sutured
annular Khovanov homology of the oriented diagram: a representation on the super vector space
graded by the parity of the homological degree in which every element acts by the map induced by
its chain operator, sending the class of a cycle `z` to the class of the cycle `currentOperator A x z`.

See more: glw-annular-khovanov-homology p.18
See more: glw-annular-khovanov-homology p.19
See more: glw-annular-khovanov-homology p.20
Convention: being the map on homology induced by the chain operators, a condition fixing ρ as every class is a cycle's; that some ρ meets it, and functoriality, are theorems, not part of it; v₂, v₀, v₋₂ are e ⊗ ω, h ⊗ ω, f ⊗ ω, acting by ∂₊^Lee, [e, v₋₂], ∂₋, as the source's lift does. -/
def IsAnnularAction (A : AnnularPD) (o : A.toPD.Orientation)
    (ρ : (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) →ₗ[ℂ]
      Module.End ℂ (SKh ℂ A)) : Prop :=
  slTwoWedge.IsModuleRepresentation (skhParity A o) ρ ∧
    ∀ x (z : ↥(LinearMap.ker (annularDifferential ℂ A))),
      ∃ h : currentOperator A x z.1 ∈ LinearMap.ker (annularDifferential ℂ A),
        ρ x (SKh.class ℂ A z) = SKh.class ℂ A ⟨currentOperator A x z.1, h⟩

end KhovanovB
