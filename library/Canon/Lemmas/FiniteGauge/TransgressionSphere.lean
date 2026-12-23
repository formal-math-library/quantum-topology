/-
Values of the transgression phase over a trivialised bundle and on the `2`-sphere.
-/
import Canon.FiniteGauge.Transgression
import Canon.Lemmas.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.SectionsColouring
import Canon.Lemmas.Triangulation.SimplexBoundaryOrientation

/-!
# The transgression phase over a trivialised bundle

Let `P` be a principal bundle with a continuous section `S`.  Every choice of a point in every
fibre is `S` moved by a function `h` to the structure group, and the transgression phase between
two such choices is an explicit product over the triangles of the oriented triangulation.

## Main results

* `FiniteGauge.PrincipalBundleB.transgressionPhase_movePoints_of_continuous`: the phase between
  `S` moved by `h` and `S` moved by `k`;
  `FiniteGauge.PrincipalBundleB.transgressionPhase_movePoints_right_of_continuous`: the phase
  between `S` and `S` moved by `h`.
* `FiniteGauge.PrincipalBundleB.exists_transgressionPhase_simplexBoundary_eq_neg_one`: on the
  boundary of the `3`-simplex, for the non-trivial `3`-cocycle of the group of order two, a phase
  equal to `-1`; the constant function is not an element of the line of a trivial bundle.
-/

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

open MulOpposite CategoryTheory Simplicial

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

/-- The choice of points obtained from the choice `S` by moving the point over `x` by the group
element `h x`. -/
def movePoints (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) (h : X → Γ) :
    ∀ x, P.proj ⁻¹' {x} :=
  fun x => ⟨op (h x) • (S x : P.TotalSpace),
    (P.isQuotientCoveringMap.map_smul _).trans (S x).2⟩

/-- Two choices of points moved from the same one differ by the quotient of the two moves. -/
theorem gaugeDiff_movePoints_movePoints (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (h k : X → Γ) (x : X) :
    P.gaugeDiff (P.movePoints S h) (P.movePoints S k) x = (h x)⁻¹ * k x := by
  rw [gaugeDiff_eq_iff]
  show op ((h x)⁻¹ * k x) • (op (h x) • (S x : P.TotalSpace)) = op (k x) • (S x : P.TotalSpace)
  rw [← mul_smul, ← op_mul, mul_inv_cancel_left]

/-- The transport relative to a continuous section moved by `h`, along a path from `x` to `y`,
is `(h x)⁻¹ * h y`. -/
theorem transport_movePoints_of_continuous (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x})
    (hS : Continuous fun x => (S x : P.TotalSpace)) (h : X → Γ) {x y : X} (γ : Path x y) :
    P.transport (P.movePoints S h) γ = (h x)⁻¹ * h y :=
  P.transport_smul_of_continuous S hS h γ

/-- The weight of the prism over a singular triangle with vertices `x₀`, `x₁`, `x₂` between a
continuous section moved by `h` and the same section moved by `k`. -/
theorem prismWeight_movePoints_of_continuous (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    (S : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace)) (h k : X → Γ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    P.prismWeight ω (P.movePoints S h) (P.movePoints S k) σ =
      ω ((h (SingularSimplex.toMap σ (stdSimplex.vertex 0)))⁻¹ *
            k (SingularSimplex.toMap σ (stdSimplex.vertex 0)))
          ((k (SingularSimplex.toMap σ (stdSimplex.vertex 0)))⁻¹ *
            k (SingularSimplex.toMap σ (stdSimplex.vertex 1)))
          ((k (SingularSimplex.toMap σ (stdSimplex.vertex 1)))⁻¹ *
            k (SingularSimplex.toMap σ (stdSimplex.vertex 2))) *
        (ω ((h (SingularSimplex.toMap σ (stdSimplex.vertex 0)))⁻¹ *
            h (SingularSimplex.toMap σ (stdSimplex.vertex 1)))
          ((h (SingularSimplex.toMap σ (stdSimplex.vertex 1)))⁻¹ *
            k (SingularSimplex.toMap σ (stdSimplex.vertex 1)))
          ((k (SingularSimplex.toMap σ (stdSimplex.vertex 1)))⁻¹ *
            k (SingularSimplex.toMap σ (stdSimplex.vertex 2))))⁻¹ *
        ω ((h (SingularSimplex.toMap σ (stdSimplex.vertex 0)))⁻¹ *
            h (SingularSimplex.toMap σ (stdSimplex.vertex 1)))
          ((h (SingularSimplex.toMap σ (stdSimplex.vertex 1)))⁻¹ *
            h (SingularSimplex.toMap σ (stdSimplex.vertex 2)))
          ((h (SingularSimplex.toMap σ (stdSimplex.vertex 2)))⁻¹ *
            k (SingularSimplex.toMap σ (stdSimplex.vertex 2))) := by
  unfold prismWeight
  rw [P.gaugeDiff_movePoints_movePoints, P.gaugeDiff_movePoints_movePoints,
    P.gaugeDiff_movePoints_movePoints, P.transport_movePoints_of_continuous S hS h,
    P.transport_movePoints_of_continuous S hS h, P.transport_movePoints_of_continuous S hS k,
    P.transport_movePoints_of_continuous S hS k]


/-- **The transgression phase over a trivialised bundle.**  Between a continuous section moved
by `h` and the same section moved by `k`, the transgression phase is the product over the
triangles, with vertices `0 < 1 < 2` and the values `hᵢ`, `kᵢ` of `h` and `k` at the vertex
`i`, of
`ω (h₀⁻¹ k₀, k₀⁻¹ k₁, k₁⁻¹ k₂) * ω (h₀⁻¹ h₁, h₁⁻¹ k₁, k₁⁻¹ k₂)⁻¹ * ω (h₀⁻¹ h₁, h₁⁻¹ h₂, h₂⁻¹ k₂)`,
raised to the sign of the triangle. -/
theorem transgressionPhase_movePoints_of_continuous (P : PrincipalBundleB Γ X)
    (ω : Γ → Γ → Γ → Circle) {T : TriangulationB X} (o : T.Orientation 2)
    (S : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace)) (h k : X → Γ) :
    P.transgressionPhase ω o (P.movePoints S h) (P.movePoints S k) =
      ∏ᶠ s : T.Simplex 2,
        (ω ((h (T.toHomeomorph (T.complex.vertex (s.vertex 0))))⁻¹ *
              k (T.toHomeomorph (T.complex.vertex (s.vertex 0))))
            ((k (T.toHomeomorph (T.complex.vertex (s.vertex 0))))⁻¹ *
              k (T.toHomeomorph (T.complex.vertex (s.vertex 1))))
            ((k (T.toHomeomorph (T.complex.vertex (s.vertex 1))))⁻¹ *
              k (T.toHomeomorph (T.complex.vertex (s.vertex 2)))) *
          (ω ((h (T.toHomeomorph (T.complex.vertex (s.vertex 0))))⁻¹ *
              h (T.toHomeomorph (T.complex.vertex (s.vertex 1))))
            ((h (T.toHomeomorph (T.complex.vertex (s.vertex 1))))⁻¹ *
              k (T.toHomeomorph (T.complex.vertex (s.vertex 1))))
            ((k (T.toHomeomorph (T.complex.vertex (s.vertex 1))))⁻¹ *
              k (T.toHomeomorph (T.complex.vertex (s.vertex 2)))))⁻¹ *
          ω ((h (T.toHomeomorph (T.complex.vertex (s.vertex 0))))⁻¹ *
              h (T.toHomeomorph (T.complex.vertex (s.vertex 1))))
            ((h (T.toHomeomorph (T.complex.vertex (s.vertex 1))))⁻¹ *
              h (T.toHomeomorph (T.complex.vertex (s.vertex 2))))
            ((h (T.toHomeomorph (T.complex.vertex (s.vertex 2))))⁻¹ *
              k (T.toHomeomorph (T.complex.vertex (s.vertex 2))))) ^
          ((o.sign s : ℤˣ) : ℤ) := by
  unfold transgressionPhase
  refine finprod_congr fun s => congrArg (· ^ ((o.sign s : ℤˣ) : ℤ)) ?_
  rw [P.prismWeight_movePoints_of_continuous ω S hS h k, toMap_toSSet_vertex,
    toMap_toSSet_vertex, toMap_toSSet_vertex]

/-- A choice of points is itself moved by the constant function `1`. -/
theorem movePoints_one (P : PrincipalBundleB Γ X) (S : ∀ x, P.proj ⁻¹' {x}) :
    P.movePoints S (fun _ => 1) = S :=
  funext fun _ => Subtype.ext (one_smul _ _)

/-- The transgression phase between a continuous section and the same section moved by `h`: the
product over the triangles, with vertices `0 < 1 < 2` and the values `hᵢ` of `h` at the vertex
`i`, of `ω (h₀, h₀⁻¹ h₁, h₁⁻¹ h₂) * ω (1, h₁, h₁⁻¹ h₂)⁻¹ * ω (1, 1, h₂)`, raised to the sign of
the triangle. -/
theorem transgressionPhase_movePoints_right_of_continuous (P : PrincipalBundleB Γ X)
    (ω : Γ → Γ → Γ → Circle) {T : TriangulationB X} (o : T.Orientation 2)
    (S : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace)) (h : X → Γ) :
    P.transgressionPhase ω o S (P.movePoints S h) =
      ∏ᶠ s : T.Simplex 2,
        (ω (h (T.toHomeomorph (T.complex.vertex (s.vertex 0))))
            ((h (T.toHomeomorph (T.complex.vertex (s.vertex 0))))⁻¹ *
              h (T.toHomeomorph (T.complex.vertex (s.vertex 1))))
            ((h (T.toHomeomorph (T.complex.vertex (s.vertex 1))))⁻¹ *
              h (T.toHomeomorph (T.complex.vertex (s.vertex 2)))) *
          (ω 1 (h (T.toHomeomorph (T.complex.vertex (s.vertex 1))))
            ((h (T.toHomeomorph (T.complex.vertex (s.vertex 1))))⁻¹ *
              h (T.toHomeomorph (T.complex.vertex (s.vertex 2)))))⁻¹ *
          ω 1 1 (h (T.toHomeomorph (T.complex.vertex (s.vertex 2))))) ^
          ((o.sign s : ℤˣ) : ℤ) := by
  have key := P.transgressionPhase_movePoints_of_continuous ω o S hS (fun _ => 1) h
  rw [P.movePoints_one S] at key
  rw [key]
  refine finprod_congr fun s => ?_
  simp only [inv_one, one_mul]

/-- If the transgression phase between two choices of points is `-1`, the constant function `1`
is not an element of `L_P`. -/
theorem one_notMem_transgressionLine (P : PrincipalBundleB Γ X) (ω : Γ → Γ → Γ → Circle)
    {T : TriangulationB X} (o : T.Orientation 2) (S S' : ∀ x, P.proj ⁻¹' {x})
    (h : P.transgressionPhase ω o S S' = -1) :
    (fun _ => (1 : ℂ)) ∉ P.transgressionLine ω o := by
  intro hl
  have h2 := hl S S'
  rw [h, Circle.coe_neg, Circle.coe_one, mul_one] at h2
  norm_num at h2

/-- The points of the vertices of a triangulation are distinct. -/
theorem _root_.TriangulationB.toHomeomorph_vertex_injective {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) :
    Function.Injective fun i : Fin T.numVertices => T.toHomeomorph (T.complex.vertex i) := by
  intro i j hij
  have h1 : T.complex.vertex i = T.complex.vertex j := T.toHomeomorph.injective hij
  have h2 : T.complex.vertex j ∈ T.complex.openStarB i := by
    rw [← h1]
    exact (AbstractSimplicialComplex.vertex_mem_openStar_iff _).2 rfl
  exact (AbstractSimplicialComplex.vertex_mem_openStar_iff _).1 h2

/-- A function on a triangulated space with prescribed values at the vertices. -/
theorem _root_.TriangulationB.exists_apply_vertex_eq {X : Type*} [TopologicalSpace X]
    (T : TriangulationB X) {Γ : Type*} [Inhabited Γ] (f : Fin T.numVertices → Γ) :
    ∃ h : X → Γ, ∀ i, h (T.toHomeomorph (T.complex.vertex i)) = f i := by
  classical
  refine ⟨fun x => if hx : ∃ i, T.toHomeomorph (T.complex.vertex i) = x then f hx.choose
    else default, fun i => ?_⟩
  have hx : ∃ j, T.toHomeomorph (T.complex.vertex j) = T.toHomeomorph (T.complex.vertex i) :=
    ⟨i, rfl⟩
  show (if hx : ∃ j, T.toHomeomorph (T.complex.vertex j) =
    T.toHomeomorph (T.complex.vertex i) then f hx.choose else default) = f i
  rw [dif_pos hx]
  exact congrArg f (T.toHomeomorph_vertex_injective hx.choose_spec)

/-! ### The boundary of the `3`-simplex -/

section Sphere

open TriangulationB.simplexBoundaryB

/-- A product over the triangles of the boundary of the `3`-simplex has four factors. -/
theorem finprod_simplexBoundary_two {M : Type*} [CommMonoid M]
    (F : (TriangulationB.simplexBoundaryB 2).Simplex 2 → M) :
    ∏ᶠ s, F s = F (facet 0) * F (facet 1) * F (facet 2) * F (facet 3) := by
  rw [finprod_eq_prod_of_fintype, ← (facetEquiv 2).prod_comp]
  exact Fin.prod_univ_four fun a => F (facet a)

variable (P : PrincipalBundleB (Multiplicative (ZMod 2))
  (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization)

/-- **A value of the transgression phase on the `2`-sphere.**  On the boundary of the
`3`-simplex, for the group of order two with generator `g` and a function `ω` that is `1` as
soon as one argument is `1` and has `ω (g, g, g) = -1` (the non-trivial normalised `3`-cocycle),
the transgression phase between a continuous section and the same section moved by `g` over the
vertices `0` and `2` (and not moved over the vertices `1` and `3`) is `-1`: only the triangle
`0 1 2` contributes. -/
theorem transgressionPhase_simplexBoundary_eq_neg_one
    (ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Circle)
    (hω : ∀ a b c, a = 1 ∨ b = 1 ∨ c = 1 → ω a b c = 1)
    (hg : ω (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = -1)
    (S : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace))
    (h : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization → Multiplicative (ZMod 2))
    (h0 : h ((TriangulationB.simplexBoundaryB 2).toHomeomorph
      ((TriangulationB.simplexBoundaryB 2).complex.vertex (0 : Fin 4))) = Multiplicative.ofAdd 1)
    (h1 : h ((TriangulationB.simplexBoundaryB 2).toHomeomorph
      ((TriangulationB.simplexBoundaryB 2).complex.vertex (1 : Fin 4))) = 1)
    (h2 : h ((TriangulationB.simplexBoundaryB 2).toHomeomorph
      ((TriangulationB.simplexBoundaryB 2).complex.vertex (2 : Fin 4))) = Multiplicative.ofAdd 1)
    (h3 : h ((TriangulationB.simplexBoundaryB 2).toHomeomorph
      ((TriangulationB.simplexBoundaryB 2).complex.vertex (3 : Fin 4))) = 1) :
    P.transgressionPhase ω (orientation 2) S (P.movePoints S h) = -1 := by
  rw [P.transgressionPhase_movePoints_right_of_continuous ω (orientation 2) S hS h,
    finprod_simplexBoundary_two]
  simp only [facet_vertex, orientation_sign_facet]
  have e00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := rfl
  have e01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have e02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have e10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have e11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have e12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have e20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have e21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have e22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have e30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have e31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have e32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := rfl
  rw [e00, e01, e02, e10, e11, e12, e20, e21, e22, e30, e31, e32, h0, h1, h2, h3]
  have hinv : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by
    decide
  have hgg : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
    decide
  have w1 : ∀ b c, ω 1 b c = 1 := fun b c => hω 1 b c (Or.inl rfl)
  have w2 : ∀ a c, ω a 1 c = 1 := fun a c => hω a 1 c (Or.inr (Or.inl rfl))
  have w3 : ∀ a b, ω a b 1 = 1 := fun a b => hω a b 1 (Or.inr (Or.inr rfl))
  have e3 : (((-1 : ℤˣ) ^ ((3 : Fin (2 + 2)) : ℕ) : ℤˣ) : ℤ) = -1 := by decide
  simp only [hinv, hgg, inv_one, one_mul, mul_one, w1, w2, w3, hg, one_zpow]
  rw [e3, zpow_neg_one, inv_neg_one]

/-- The function of three elements of the group of order two that is `-1` when all three are
the generator and `1` otherwise is a `3`-cocycle: the non-trivial normalised one. -/
theorem isMulCocycle₃_zmodTwo :
    groupCohomology.IsMulCocycle₃B
      (fun a b c : Multiplicative (ZMod 2) =>
        if a = 1 ∨ b = 1 ∨ c = 1 then (1 : Circle) else -1) := by
  have hx : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  intro g₁ g₂ g₃ g₄
  rcases hx g₁ with rfl | rfl <;> rcases hx g₂ with rfl | rfl <;>
    rcases hx g₃ with rfl | rfl <;> rcases hx g₄ with rfl | rfl <;>
    simp (config := { decide := true })

/-- **The line of a trivial bundle over the `2`-sphere does not consist of constants.**  For
the non-trivial normalised `3`-cocycle of the group of order two and a bundle with a continuous
section over the boundary of the `3`-simplex, some two choices of a point in every fibre have
the transgression phase `-1`, and the constant function `1` is not an element of the line
`L_P`, although the bundle is trivial and the sphere is simply connected. -/
theorem exists_transgressionPhase_simplexBoundary_eq_neg_one
    (S : ∀ x, P.proj ⁻¹' {x}) (hS : Continuous fun x => (S x : P.TotalSpace)) :
    (∃ S' : ∀ x, P.proj ⁻¹' {x}, P.transgressionPhase
      (fun a b c : Multiplicative (ZMod 2) => if a = 1 ∨ b = 1 ∨ c = 1 then (1 : Circle) else -1)
      (orientation 2) S S' = -1) ∧
    (fun _ => (1 : ℂ)) ∉ P.transgressionLine
      (fun a b c : Multiplicative (ZMod 2) => if a = 1 ∨ b = 1 ∨ c = 1 then (1 : Circle) else -1)
      (orientation 2) := by
  obtain ⟨h, hh⟩ := (TriangulationB.simplexBoundaryB 2).exists_apply_vertex_eq
    (Γ := Multiplicative (ZMod 2)) ![Multiplicative.ofAdd 1, 1, Multiplicative.ofAdd 1, 1]
  have key := P.transgressionPhase_simplexBoundary_eq_neg_one
    (fun a b c : Multiplicative (ZMod 2) => if a = 1 ∨ b = 1 ∨ c = 1 then (1 : Circle) else -1)
    (fun a b c habc => if_pos habc) (if_neg (by decide)) S hS h (hh (0 : Fin 4))
    (hh (1 : Fin 4)) (hh (2 : Fin 4)) (hh (3 : Fin 4))
  exact ⟨⟨_, key⟩, P.one_notMem_transgressionLine _ _ S _ key⟩

end Sphere

end PrincipalBundleB

end FiniteGauge
