/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Gauge.Connection
import Canon.KTheory.MatrixGroup
import Canon.KTheory.ThomClass
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Twisted `K`-theory of a group acting on itself by conjugation

For a compact group `G` of unitary matrices acting on itself by conjugation: multiplicative
twistings, the orientations of push-forwards to `G`, and the maps that the push-forward along the
multiplication goes through.

## Main definitions

* `KTheory.Conjugation`, `KTheory.MatrixConj`, `KTheory.AdjointSpace`: the three actions.
* `KTheory.MultiplicationIso`: an isomorphism of the exterior square of a twisting with its
  pull-back along the group law.
* `KTheory.ConjugationTwisting.SpinOrientation`: spinors orienting the push-forwards.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- The group as a space on which it acts by conjugation.

See more: teleman-five-lectures-tft p.11
Convention: the type carries the action `g • h = g * h * g⁻¹` as an instance, the same as that of Mathlib's `ConjAct G` on `G` (proved), and the topology of `G`. -/
def Conjugation (G : Type*) : Type _ :=
  G

namespace Conjugation

variable {G : Type*}

/-- The point of the space given by an element of the group. -/
def mk (g : G) : Conjugation G :=
  g

/-- The element of the group given by a point of the space. -/
def out (h : Conjugation G) : G :=
  h

instance [t : TopologicalSpace G] : TopologicalSpace (Conjugation G) :=
  t

instance [TopologicalSpace G] [T2Space G] : T2Space (Conjugation G) :=
  inferInstanceAs (T2Space G)

variable [Group G]

instance : MulAction G (Conjugation G) where
  smul g h := mk (g * h.out * g⁻¹)
  one_smul h := by
    change (1 : G) * h.out * (1 : G)⁻¹ = h.out
    rw [one_mul, inv_one, mul_one]
  mul_smul g g' h := by
    change g * g' * h.out * (g * g')⁻¹ = g * (g' * h.out * g'⁻¹) * g⁻¹
    rw [mul_inv_rev]
    simp only [mul_assoc]

instance [TopologicalSpace G] [IsTopologicalGroup G] : ContinuousSMul G (Conjugation G) :=
  ⟨show Continuous fun q : G × G => q.1 * q.2 * q.1⁻¹ by fun_prop⟩

/-- The identity element is fixed. -/
theorem smul_one_mk (g : G) : g • mk (1 : G) = mk (1 : G) := by
  change g * 1 * g⁻¹ = 1
  rw [mul_one, mul_inv_cancel]

/-- The multiplication `G × G → G`, equivariant for conjugation. -/
def mulMap [TopologicalSpace G] [IsTopologicalGroup G] :
    EquivariantMap G (Conjugation G × Conjugation G) (Conjugation G) :=
  ⟨⟨fun q => mk (q.1.out * q.2.out),
    show Continuous fun q : G × G => q.1 * q.2 by fun_prop⟩, fun g q => by
    change g * q.1.out * g⁻¹ * (g * q.2.out * g⁻¹) = g * (q.1.out * q.2.out) * g⁻¹
    group⟩

/-- The inclusion of the identity element, as a map from a space with trivial action. -/
def oneMap (Y : Type*) [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace G] :
    EquivariantMap G Y (Conjugation G) :=
  ⟨ContinuousMap.const Y (mk 1), fun g _ => (smul_one_mk g).symm⟩

end Conjugation

section multiplication

variable {G H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P]

/-- An **isomorphism over the multiplication** for a twisting `τ` of a group acting on itself by
conjugation: an isomorphism of the exterior square of `τ` with its pull-back along the
multiplication, which exhibits the class of `τ` as primitive and through which products of
classes are pushed along the multiplication.  Over a compact, simply connected group each such
isomorphism is compatible with the products of three elements, coherently on four factors, and any
two are isomorphic.

See more: standard textbooks
See more: fht-consistent-orientation-moduli p.6
Convention: this is the isomorphism alone, not a multiplicative structure, which would add an associativity isomorphism and its coherence: both exist for each `μ` on a compact, simply connected group; on a simply connected group two such isomorphisms differ by a line bundle on `G × G`, which is trivial. -/
abbrev MultiplicationIso (τ : CompactOperatorBundle G (Conjugation G) H P) : Type _ :=
  CompactOperatorBundle.Pairing τ τ τ Conjugation.mulMap

end multiplication

section matrixGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ))

/-- The matrices, on which a group of unitary matrices acts by conjugation. -/
def MatrixConj (_G : Subgroup (Matrix.unitaryGroup n ℂ)) : Type _ :=
  Matrix n n ℂ

namespace MatrixConj

variable {G}

/-- The point of the space given by a matrix. -/
def mk (A : Matrix n n ℂ) : MatrixConj G :=
  A

/-- The matrix given by a point of the space. -/
def out (A : MatrixConj G) : Matrix n n ℂ :=
  A

instance : AddCommGroup (MatrixConj G) :=
  (inferInstance : AddCommGroup (Matrix n n ℂ))

instance : Module ℝ (MatrixConj G) :=
  (inferInstance : Module ℝ (Matrix n n ℂ))

instance : TopologicalSpace (MatrixConj G) :=
  (inferInstance : TopologicalSpace (Matrix n n ℂ))

instance : T2Space (MatrixConj G) :=
  inferInstanceAs (T2Space (Matrix n n ℂ))

instance : MulAction G (MatrixConj G) where
  smul g A := mk (toMatrix G g * A.out * star (toMatrix G g))
  one_smul A := by
    change (1 : Matrix n n ℂ) * A.out * star (1 : Matrix n n ℂ) = A.out
    rw [star_one, one_mul, mul_one]
  mul_smul g g' A := by
    change toMatrix G g * toMatrix G g' * A.out * star (toMatrix G g * toMatrix G g') =
      toMatrix G g * (toMatrix G g' * A.out * star (toMatrix G g')) * star (toMatrix G g)
    simp only [star_mul, mul_assoc]

instance : ContinuousSMul G (MatrixConj G) := by
  have h : Continuous fun q : G × MatrixConj G => toMatrix G q.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  exact ⟨(h.mul continuous_snd).mul h.star⟩

/-- The sum of the squares of the absolute values of the entries. -/
def form (A : MatrixConj G) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A.out i j)

end MatrixConj

/-- The Lie algebra of a group of unitary matrices, as a real space of matrices. -/
def adjointSubspace : Submodule ℝ (MatrixConj G) :=
  Submodule.span ℝ {A : MatrixConj G | A.out ∈ Gauge.lieAlgebra (matrixSubmonoid G)}

/-- Conjugation by the group preserves its Lie algebra. -/
theorem smul_mem_adjointSubspace (g : G) {A : MatrixConj G} (hA : A ∈ adjointSubspace G) :
    g • A ∈ adjointSubspace G := by
  let f : MatrixConj G →ₗ[ℝ] MatrixConj G :=
    { toFun := fun B => g • B
      map_add' := fun B C => by
        change toMatrix G g * (B.out + C.out) * star (toMatrix G g) = _
        rw [mul_add, add_mul]
        rfl
      map_smul' := fun c B => by
        change toMatrix G g * (c • B.out) * star (toMatrix G g) = _
        rw [mul_smul_comm, smul_mul_assoc]
        rfl }
  have hle : (adjointSubspace G).map f ≤ adjointSubspace G := by
    rw [adjointSubspace, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨B, hB, rfl⟩ t
    have hu : toMatrix G g * star (toMatrix G g) = 1 :=
      Matrix.mem_unitaryGroup_iff.1 (g : Matrix.unitaryGroup n ℂ).2
    have hinv : (toMatrix G g)⁻¹ = star (toMatrix G g) := Matrix.inv_eq_right_inv hu
    have he : t • (f B).out = toMatrix G g * (t • B.out) * (toMatrix G g)⁻¹ := by
      rw [hinv, mul_smul_comm, smul_mul_assoc]
      rfl
    rw [he, Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ hu), hinv]
    obtain ⟨b, hb, hb'⟩ := Submonoid.mem_map.1 (hB t)
    refine Submonoid.mem_map.2
      ⟨(g : Matrix.unitaryGroup n ℂ) * b * star (g : Matrix.unitaryGroup n ℂ), ?_, ?_⟩
    · exact G.mul_mem (G.mul_mem g.2 hb) (G.inv_mem g.2)
    · change toMatrix G g * (b : Matrix n n ℂ) * star (toMatrix G g) = _
      exact congrArg (fun M => toMatrix G g * M * star (toMatrix G g)) hb'
  exact hle ⟨A, hA, rfl⟩

/-- The Lie algebra of a group of unitary matrices with the adjoint action. -/
def AdjointSpace : Type _ :=
  ↥(adjointSubspace G)

namespace AdjointSpace

variable {G}

/-- The matrix of an element of the Lie algebra. -/
def out (A : AdjointSpace G) : MatrixConj G :=
  Subtype.val A

instance : AddCommGroup (AdjointSpace G) :=
  (inferInstance : AddCommGroup ↥(adjointSubspace G))

instance : Module ℝ (AdjointSpace G) :=
  (inferInstance : Module ℝ ↥(adjointSubspace G))

instance : TopologicalSpace (AdjointSpace G) :=
  (inferInstance : TopologicalSpace ↥(adjointSubspace G))

instance : T2Space (AdjointSpace G) :=
  inferInstanceAs (T2Space ↥(adjointSubspace G))

instance : MulAction G (AdjointSpace G) where
  smul g A := ⟨g • A.out, smul_mem_adjointSubspace G g A.2⟩
  one_smul A := Subtype.ext (one_smul G A.out)
  mul_smul g g' A := Subtype.ext (mul_smul g g' A.out)

instance : ContinuousSMul G (AdjointSpace G) :=
  ⟨Continuous.subtype_mk (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)) _⟩

end AdjointSpace

/-- The Lie algebra with adjoint action times `ℝ^d` with trivial action. -/
abbrev ThomSpace (d : ℕ) : Type _ :=
  AdjointSpace G × WithTrivialAction G (EuclideanSpace ℝ (Fin d))

variable {G}

/-- The square length on the Lie algebra times `ℝ^d`. -/
def thomForm {d : ℕ} (v : ThomSpace G d) : ℝ :=
  MatrixConj.form v.1.out + ‖WithTrivialAction.out v.2‖ ^ 2

namespace ConjugationTwisting

variable (G) in
/-- The **orientation data** for push-forwards in degree `-d` on a group of matrices acting on
itself by conjugation: equivariant spinors of its Lie algebra times `ℝ^d`, which orient the group
with the shift of degree, and of the space of all matrices, in which the group is embedded.

See more: standard textbooks
Convention: a `K`-theory orientation is given by irreducible equivariant spinors; those of the matrices occur on both sides of the push-forward along the multiplication. -/
structure SpinOrientation (d : ℕ) where
  /-- The spinors of the Lie algebra times `ℝ^d`. -/
  lie : SpinorModule G (ThomSpace G d) thomForm
  /-- The spinors of the matrices. -/
  matrices : SpinorModule G (MatrixConj G) MatrixConj.form

variable {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G (Conjugation G) H P)

/-- A point fixed by the group. -/
abbrev FixedPoint (G : Subgroup (Matrix.unitaryGroup n ℂ)) : Type :=
  WithTrivialAction G PUnit.{1}

/-- The twisting of a point that `τ` gives at the identity element. -/
abbrev fibreTwisting : CompactOperatorBundle G (FixedPoint G) H
    (τ.PullbackFrames (Conjugation.oneMap (FixedPoint G))) :=
  τ.pullback (Conjugation.oneMap (FixedPoint G))

variable (G) in
/-- The space `G × ℝ^d` squared. -/
abbrev PairSpace (d : ℕ) : Type _ :=
  Suspended G (Conjugation G) d × Suspended G (Conjugation G) d

/-- The multiplication on pairs of suspended points. -/
def pairMul (d : ℕ) : EquivariantMap G (PairSpace G d) (Conjugation G) :=
  ⟨Conjugation.mulMap.1.comp ⟨fun y => (y.1.1, y.2.1), by fun_prop⟩,
    fun g y => Conjugation.mulMap.2 g (y.1.1, y.2.1)⟩

/-- The product of the points of `(G × ℝ^d)² × M`, `M` the matrices. -/
abbrev sourceMap (d : ℕ) : EquivariantMap G (PairSpace G d × MatrixConj G) (Conjugation G) :=
  CompactOperatorBundle.compFst (pairMul d)

/-- The first point of `G × ℝ^d × M`, `M` the matrices. -/
abbrev baseMap (d : ℕ) : EquivariantMap G (Suspended G (Conjugation G) d × MatrixConj G)
    (Conjugation G) :=
  CompactOperatorBundle.compFst EquivariantMap.fst

/-- The first point of `G × ℝ^d × M × 𝔤 × ℝ^d`. -/
abbrev targetMap (d : ℕ) :
    EquivariantMap G ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d)
      (Conjugation G) :=
  CompactOperatorBundle.compFst (baseMap d)

end ConjugationTwisting

end matrixGroup

end KTheory
