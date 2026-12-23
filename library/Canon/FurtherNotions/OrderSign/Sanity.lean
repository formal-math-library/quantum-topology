/-
Tests of the signs of ordered tetrahedra.
-/
import Canon.Lemmas.FurtherNotions.OrderSign
import Canon.Lemmas.FurtherNotions.UnorderedGluing.Branching
import Canon.FurtherNotions.ShapedTriangulation.Sanity

/-!
# Tests of the signs of ordered tetrahedra

* `orderSign_eq`: the sign is that of the permutation which leads to the order from one that orients
  the tetrahedron as the manifold.
* `orderSign_swap_mul`: exchanging two vertices changes the sign.
* `orderSign_mul_neg_one_pow`: if the orders agree on common faces, the tetrahedra with their signs
  are a cycle.
* `exists_orderSign_figureEight`: the signs of the two tetrahedra of the figure-eight knot complement
  are different.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold

namespace FurtherNotions.OrderSignSanity

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}
  {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  (K : ShapedTriangulation.{u, v} o ρ) {b b' : K.tri.Tet → Equiv.Perm (Fin 4)} {t : K.tri.Tet}

/-- **The sign of a permutation.**  The vertices of a tetrahedron of `K` in the order `0, 1, 3, 2`
orient it as the manifold, and any other order has the sign of the permutation. -/
theorem orderSign_eq : K.orderSign b t = Equiv.Perm.sign (b t * Equiv.swap 2 3) :=
  K.orderSign_eq b t

/-- **Exchanging two vertices** changes the sign. -/
theorem orderSign_swap_mul {i j : Fin 4} (hij : i ≠ j) (h : b' t = Equiv.swap i j * b t) :
    K.orderSign b' t = -K.orderSign b t := by
  rw [K.orderSign_eq, K.orderSign_eq, h, mul_assoc, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
  simp

/-- **A cycle.**  If the orders agree on common faces, then on a face, opposite to the `i`-th vertex
of one tetrahedron and to the `j`-th vertex of the next, the signs `ε (-1)ⁱ` and `ε' (-1)ʲ` are
opposite: the faces cancel in the boundary of `∑ ε Δ`. -/
theorem orderSign_mul_neg_one_pow (hb : QuantumHyperbolic.IsBranching K.tri b) (a : Fin 4) :
    K.orderSign b (K.tri.neighbourSide t a).1 *
        (-1) ^ (b (K.tri.neighbourSide t a).1 (K.tri.neighbourSide t a).2 : ℕ) =
      -(K.orderSign b t * (-1) ^ (b t a : ℕ)) := by
  have h := UnorderedGluing.sign_mul_of_isBranching hb K.isOrientedIdeal t (b t a)
  rw [Equiv.symm_apply_apply] at h
  rw [K.orderSign_eq, K.orderSign_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide)]
  push_cast
  linear_combination -h

/-- Six regular tetrahedra lie around each edge of the figure-eight knot complement. -/
theorem isRegular_figureEight : RegularGluing.IsRegular IdealExamples.figureEight where
  oriented := ⟨fun _ _ => trivial, by decide⟩
  six := by
    unfold RegularGluing.cross neighbourSide gluingPerm
    decide +kernel
  two := by
    unfold RegularGluing.cross neighbourSide gluingPerm
    decide +kernel
  three := by
    unfold RegularGluing.cross neighbourSide gluingPerm
    decide +kernel

/-- Orders of the vertices of its two tetrahedra. -/
@[reducible] def figureEightOrder (t : Bool) : Equiv.Perm (Fin 4) :=
  if t then Equiv.swap 0 2 else Equiv.swap 1 2 * Equiv.swap 2 3

/-- They agree on the common faces. -/
theorem isBranching_figureEightOrder :
    QuantumHyperbolic.IsBranching IdealExamples.figureEight figureEightOrder := by
  unfold QuantumHyperbolic.IsBranching
  decide +kernel

/-- **The figure-eight knot complement.**  Its two regular tetrahedra have orders of their vertices
that agree on the common faces, and one of them is oriented as the manifold, the other is not. -/
theorem exists_orderSign_figureEight :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
        (IdealDeveloping.InteriorSpace IdealExamples.figureEight))
      (_ : IsManifold (𝓡 3) 1 (IdealDeveloping.InteriorSpace IdealExamples.figureEight))
      (o : Manifold.Orientation (𝓡 3) (IdealDeveloping.InteriorSpace IdealExamples.figureEight))
      (S : Hyperbolic.CompleteStructure (IdealDeveloping.InteriorSpace IdealExamples.figureEight))
      (x : _) (ρ : FundamentalGroup (IdealDeveloping.InteriorSpace IdealExamples.figureEight) x →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (K : ShapedTriangulation.{0, 0} o ρ) (b : K.tri.Tet → Equiv.Perm (Fin 4)) (t t' : K.tri.Tet),
      S.IsPositive o ∧ S.IsHolonomy ρ ∧ Fintype.card K.tri.Tet = 2 ∧
        QuantumHyperbolic.IsBranching K.tri b ∧ K.orderSign b t = 1 ∧ K.orderSign b t' = -1 := by
  obtain ⟨h₀, h₁, o, S, x, ρ, ho, -, hρ, ⟨N, T, h₂, φ, h₃, z, h₄, h₅⟩, h⟩ :=
    ShapedTriangulationSanity.exists_of_isRegular isRegular_figureEight (t₀ := false) (by decide)
  cases h
  refine ⟨h₀, h₁, o, S, x, ρ, ⟨_, IdealExamples.figureEight, h₂, _, h₃, _, h₄, h₅⟩,
    figureEightOrder, true, false, ho, hρ, rfl, isBranching_figureEightOrder, ?_, ?_⟩
  · rw [ShapedTriangulation.orderSign_eq]
    decide +kernel
  · rw [ShapedTriangulation.orderSign_eq]
    decide +kernel

end FurtherNotions.OrderSignSanity

end
