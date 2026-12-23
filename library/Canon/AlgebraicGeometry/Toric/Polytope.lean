import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Exposed
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.HahnSeries.Addition

universe u

open Polynomial
open scoped Pointwise

namespace Polynomial

/-- The h-polynomial `(t-1)^d + f_0 (t-1)^{d-1} + ⋯ + f_{d-1}` of a face vector `f`, eq. (19).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1.1, eq. (19) (p. 51).
Catalogue: rt-def-h-polynomial-simplicial-polytope. -/
noncomputable def hOfFVector (d : ℕ) (f : ℕ → ℕ) : ℤ[X] :=
  (X - 1) ^ d + ∑ i ∈ Finset.range d, (f i : ℤ[X]) * (X - 1) ^ (d - 1 - i)

/-- The g-polynomial `Σ_{l ≤ ⌊d/2⌋} (h_l - h_{l-1}) t^l` of `h` (eq. (20)), truncating `(1-t)h`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1.1, eq. (20) (p. 52).
Catalogue: rt-def-g-polynomial-simplicial-polytope. -/
noncomputable def gOfH (d : ℕ) (h : ℤ[X]) : ℤ[X] :=
  ∑ l ∈ Finset.range (d / 2 + 1), monomial l (((1 - X) * h).coeff l)

end Polynomial

namespace Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- A simplicial polytope: a polytope (the convex hull of a finite set) each of whose proper
nonempty faces is a simplex, i.e. has affinely independent vertices (extreme points).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-def-simplicial-polytope. -/
def IsSimplicialPolytope (P : Set E) : Prop :=
  (∃ s : Finset E, P = convexHull ℝ (s : Set E)) ∧ ∀ F : Set E, IsExposed ℝ P F → F.Nonempty →
    F ≠ P → AffineIndependent ℝ ((↑) : F.extremePoints ℝ → E)

/-- The dimension of a face `F`: the dimension of its affine span, `finrank (vectorSpan F)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-not-face-vector-polytope. -/
noncomputable def faceDim (F : Set E) : ℕ := Module.finrank ℝ (vectorSpan ℝ F)

/-- The face vector `f_i(P)`: the number of nonempty `i`-dimensional (exposed) faces of `P`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-not-face-vector-polytope. -/
noncomputable def faceNumber (P : Set E) (i : ℕ) : ℕ :=
  Nat.card {F : Set E // IsExposed ℝ P F ∧ F.Nonempty ∧ F.faceDim = i}

/-- The h-polynomial `h(P,t) = Σ_{i=-1}^{d-1} f_i (t-1)^{d-1-i}` of a simplicial `d`-polytope.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1.1, eq. (19) (p. 51).
Catalogue: rt-def-h-polynomial-simplicial-polytope. -/
noncomputable def simplicialHPolynomial (P : Set E) : ℤ[X] := hOfFVector P.faceDim P.faceNumber

/-- Stanley's recursion, fuel `n`: `h(P) = (t-1)^d + Σ_{∅ ≠ F < P} g(F) (t-1)^{d-1-dim F}`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 4.1.5 (p. 53).
Catalogue: rt-def-combinatorial-h-polynomial-polytope. -/
noncomputable def toricHPolynomialAux : ℕ → Set E → ℤ[X]
  | 0, _ => 1
  | n + 1, P => (X - 1) ^ P.faceDim + ∑ᶠ (F : Set E) (_ : IsExposed ℝ P F ∧ F.Nonempty ∧ F ≠ P),
      gOfH F.faceDim (toricHPolynomialAux n F) * (X - 1) ^ (P.faceDim - 1 - F.faceDim)

/-- The toric h-polynomial `h(P,t)`; the g-polynomial is `gOfH (faceDim P) (toricHPolynomial P)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, Definition 4.1.5 (p. 53).
Catalogue: rt-def-combinatorial-h-polynomial-polytope. -/
noncomputable def toricHPolynomial (P : Set E) : ℤ[X] := toricHPolynomialAux (P.faceDim + 1) P

variable {d : ℕ}

/-- A rational polytope in `ℝ^d`: the convex hull of finitely many points of `ℚ^d`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-con-projective-toric-variety-x-p-associated-polytope. -/
def IsRationalPolytope (P : Set (Fin d → ℝ)) : Prop :=
  ∃ s : Finset (Fin d → ℚ), P = convexHull ℝ ((fun q i ↦ (q i : ℝ)) '' (s : Set (Fin d → ℚ)))

/-- The lattice points `{(m, n) ∈ ℤ^d × ℕ | m ∈ n • P}` of the cone over `P × {1}`, with `(0, 0)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-con-projective-toric-variety-x-p-associated-polytope. -/
def latticeCone (P : Set (Fin d → ℝ)) (hP : Convex ℝ P) : AddSubmonoid ((Fin d → ℤ) × ℕ) where
  carrier := {p | p = 0 ∨ (fun i ↦ (p.1 i : ℝ)) ∈ (p.2 : ℝ) • P}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ha
    · simpa using hb
    rcases hb with rfl | hb
    · simpa using Or.inr ha
    have h := Set.add_mem_add ha hb
    rw [← hP.add_smul (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h
    exact Or.inr (by convert h using 2 <;> simp)

/-- The grading of `k[C(P) ∩ (ℤ^d × ℕ)]` by the height `n` of a lattice point `(m, n)`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-con-projective-toric-variety-x-p-associated-polytope. -/
abbrev polytopeGrading (k : Type u) [CommRing k] (P : Set (Fin d → ℝ)) (hP : Convex ℝ P) :
    ℕ → Submodule k (AddMonoidAlgebra k (latticeCone P hP)) :=
  AddMonoidAlgebra.gradeBy k ((AddMonoidHom.snd (Fin d → ℤ) ℕ).comp (latticeCone P hP).subtype)

/-- The lattice points `(m, n) ∈ ℤ^d × ℕ` with `⟨m, v⟩ ≥ -n` for all `v ∈ P`. If `0` lies inside
`P`, those of height `n` are the lattice points of `n` times the polar dual of `P`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-con-projective-toric-variety-x-p-associated-polytope. -/
def _root_.ComplementaryLemmas.polarLatticeCone (P : Set (Fin d → ℝ)) :
    AddSubmonoid ((Fin d → ℤ) × ℕ) where
  carrier := {p | ∀ v ∈ P, -(p.2 : ℝ) ≤ ∑ i, (p.1 i : ℝ) * v i}
  zero_mem' := by simp
  add_mem' {a b} ha hb v hv := by
    have h := add_le_add (ha v hv) (hb v hv)
    simpa [add_mul, Finset.sum_add_distrib, neg_add_rev, add_comm] using h

/-- The projective toric variety `X_P` of a rational polytope `P` with `0` in its interior: the one
whose fan consists of the cones over the proper faces of `P`. It is the projective spectrum of the
semigroup algebra of the lattice points `(m, n)` with `m ≥ -n` on `P`, graded by `n`.

The source introduces `X_P` by a moment map with image `P`. What it says of `X_P` afterwards (finite
quotient singularities exactly for simplicial `P`, the Betti numbers, products of projective lines
for the square and the octahedron) is true of the cones over the faces of `P`, as here. The variety
with moment polytope `P` is `ComplementaryLemmas.toricVarietyOfMomentPolytope`; passing to the polar dual
of `P` exchanges the two. For other sets `P` the formula is kept, without this meaning.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-con-projective-toric-variety-x-p-associated-polytope. -/
noncomputable def toricVarietyOfPolytope (k : Type u) [Field k] (P : Set (Fin d → ℝ)) :
    AlgebraicGeometry.Scheme.{u} :=
  AlgebraicGeometry.Proj (AddMonoidAlgebra.gradeBy k
    ((AddMonoidHom.snd (Fin d → ℤ) ℕ).comp (ComplementaryLemmas.polarLatticeCone P).subtype))

/-- The projective toric variety `Proj k[C(P) ∩ (ℤ^d × ℕ)]` whose moment polytope is the rational
polytope `P`: its fan is the normal fan of `P`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-con-projective-toric-variety-x-p-associated-polytope. -/
noncomputable def _root_.ComplementaryLemmas.toricVarietyOfMomentPolytope (k : Type u) [Field k]
    (P : Set (Fin d → ℝ)) (hP : P.IsRationalPolytope) : AlgebraicGeometry.Scheme.{u} :=
  AlgebraicGeometry.Proj (polytopeGrading k P (hP.elim fun _ hs ↦ hs ▸ convex_convexHull ℝ _))

end Set

namespace LinearTorusAction

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- The moment map `μ(z) = Σ_i |z_i|² w_i / Σ_i |z_i|²` of `(S^1)^d` acting on `ℂ^ι` with
weights `w_i ∈ ℤ^d`, normalised so that `μ(ℙ(ℂ^ι))` is the convex hull of the weights.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-con-moment-map-toric-variety. -/
noncomputable def momentMap (w : ι → Fin d → ℤ) (z : ι → ℂ) : Fin d → ℝ :=
  (∑ i, ‖z i‖ ^ 2)⁻¹ • ∑ i, ‖z i‖ ^ 2 • fun j ↦ (w i j : ℝ)

/-- The moment image `μ(Z)` of a subset `Z ⊆ ℂ^ι`; for `X_P ⊆ ℙ(ℂ^{P∩M})` the image `μ(X_P)` is `P`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §4.1, unnumbered (p. 51).
Catalogue: rt-con-moment-map-toric-variety. -/
noncomputable def momentPolytope (w : ι → Fin d → ℤ) (Z : Set (ι → ℂ)) : Set (Fin d → ℝ) :=
  momentMap w '' Z

end LinearTorusAction

namespace LieAlgebra

variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g]

/-- The moment map `m : Conn_𝔤 → 𝔫((t))^*` of the gauge action of `N((t))`: the connection
`∂_t + A(t)` goes to `x ↦ Res_{t=0} κ(A(t), x(t)) dt = Σ_m κ(A_m, x_{-1-m})` on `𝔫((t))`.
See more: Frenkel, Langlands correspondence for loop groups, §8.3.2, unnumbered (p. 247).
Catalogue: rt-con-moment-map-gauge-action-n-conn-g. -/
noncomputable def gaugeMomentMap (κ : LinearMap.BilinForm k g) (n : LieSubalgebra k g)
    (A : HahnSeries ℤ g) : HahnSeries ℤ n →ₗ[k] k :=
  have hfin : ∀ x : HahnSeries ℤ n,
      (Function.support fun m : ℤ ↦ κ (A.coeff m) (x.coeff (-1 - m))).Finite := fun x ↦
    (Set.finite_Icc A.order (-1 - x.order)).subset fun m hm ↦ by
      rw [Function.mem_support] at hm
      by_contra h; rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · exact hm (by rw [HahnSeries.coeff_eq_zero_of_lt_order h, map_zero, LinearMap.zero_apply])
      · exact hm (by rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega : -1 - m < x.order)]; simp)
  { toFun := fun x ↦ ∑ᶠ m : ℤ, κ (A.coeff m) (x.coeff (-1 - m))
    map_add' := fun x y ↦ by
      have h (m : ℤ) : κ (A.coeff m) ((x + y).coeff (-1 - m)) =
          κ (A.coeff m) (x.coeff (-1 - m)) + κ (A.coeff m) (y.coeff (-1 - m)) := by
        simp [HahnSeries.coeff_add]
      simp_rw [h]
      exact finsum_add_distrib (hfin x) (hfin y)
    map_smul' := fun c x ↦ by
      have h (m : ℤ) : κ (A.coeff m) ((c • x).coeff (-1 - m)) =
          c * κ (A.coeff m) (x.coeff (-1 - m)) := by simp [HahnSeries.coeff_smul]
      simp_rw [h, RingHom.id_apply, smul_eq_mul]
      exact (mul_finsum' _ c (hfin x)).symm }

end LieAlgebra
