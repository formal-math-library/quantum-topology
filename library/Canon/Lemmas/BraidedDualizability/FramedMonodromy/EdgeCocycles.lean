/-
Functions on edges at a vertex that turn triangles into products.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.LoopFamilies
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.PlanarVertices

/-!
# Functions on edges that are multiplicative on triangles

A function on the edges of the framed bordisms that sends the degenerate edge at a vertex to one
and the long edge of every triangle at the vertex to the product of the other two takes equal
values on two opposite sides of a square whose other sides are degenerate.

## Main results

* `BraidedDualizability.FFT.IsEdgeCocycle.square`: the statement on squares of a planar family.
-/

open CategoryTheory Opposite Bundle Set Function HigherBord HigherCat
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace BraidedDualizability.FFT

variable {n : ℕ} [NeZero n] {K : Fin n → SimplexCategory}

/-- A function on edges with values in a monoid is one on the degenerate edge at `p` and
multiplicative on the triangles with all corners at `p`. -/
structure IsEdgeCocycle {G : Type*} [Monoid G]
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (μ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌ → G) : Prop where
  map_degenerate : μ (StableStrTuple.spatial (fun _ : Fin 2 => (0 : Fin 1)) p) = 1
  map_triangle : ∀ τ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋2⦌,
    (∀ i : Fin 3, StableStrTuple.spatial (fun _ : Fin 1 => i) τ = p) →
      μ (StableStrTuple.spatial (Fin.succAbove (1 : Fin 3)) τ) =
        μ (StableStrTuple.spatial (Fin.succAbove (0 : Fin 3)) τ) *
          μ (StableStrTuple.spatial (Fin.succAbove (2 : Fin 3)) τ)

/-- The map of a triangle to the half square below the diagonal. -/
abbrev lowerHalf : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod
    ((ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) + ContinuousLinearMap.proj 2)
    (ContinuousLinearMap.proj 2)

/-- The map of a triangle to the half square above the diagonal. -/
abbrev upperHalf : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)
    ((ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) + ContinuousLinearMap.proj 2)

/-- The map of the interval to the top of the square. -/
abbrev topLine : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)
    ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) + ContinuousLinearMap.proj 1)

/-- The map of the interval to the right side of the square. -/
abbrev rightLine : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod
    ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) + ContinuousLinearMap.proj 1)
    (ContinuousLinearMap.proj 1)

/-- The map of the interval to the left side of the square. -/
abbrev leftLine : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
  (0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.proj 1)

/-- The map of the interval to the diagonal. -/
abbrev diagLine : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)
    (ContinuousLinearMap.proj 1)

omit [NeZero n] in
/-- The sides of the two halves of the square. -/
theorem lowerHalf_comp :
    lowerHalf.comp (ExtSimplex.pushforward (Fin.succAbove (2 : Fin 3))) = timeLine ∧
      lowerHalf.comp (ExtSimplex.pushforward (Fin.succAbove (0 : Fin 3))) = rightLine ∧
      lowerHalf.comp (ExtSimplex.pushforward (Fin.succAbove (1 : Fin 3))) = diagLine ∧
      upperHalf.comp (ExtSimplex.pushforward (Fin.succAbove (2 : Fin 3))) = leftLine ∧
      upperHalf.comp (ExtSimplex.pushforward (Fin.succAbove (0 : Fin 3))) = topLine ∧
      upperHalf.comp (ExtSimplex.pushforward (Fin.succAbove (1 : Fin 3))) = diagLine := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine ContinuousLinearMap.ext fun s => ?_
    simp [ExtSimplex.pushforward, Fin.succAbove, Finset.sum_filter, Fin.sum_univ_two]

variable {R r : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}

/-- A family is the marked vertex at a point of the plane: the intervals there are those of the
vertex and the embedding there is the marking after a diffeomorphism that carries the framings to
each other. -/
def PlanarFamily.IsVertexAt (D : PlanarFamily n R (fun i => (K i).len) M)
    (F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x)
    (p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (j : M → (Fin r → ℝ) × (Fin n → ℝ)) (q : ℝ × ℝ) : Prop :=
  (∀ a b, D.lo a b q = (p.1.1 a).a b (ExtSimplex.vertex 0)) ∧
  (∀ a b, D.hi a b q = (p.1.1 a).b b (ExtSimplex.vertex 0)) ∧
  ∃ g : M → M, Surjective g ∧ MDifferentiable (𝓡∂ n) (𝓡∂ n) g ∧
    (∀ x, extendZeroProd R n (D.map (q, x)) = extendZeroProd r n (j (g x))) ∧
    ∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) g x (F x ((D.matrix (q, x)).val v)) = F (g x) v

variable (hp : PBordFrGamma.IsClosedFramedManifold p M F)
  (h : PBordFrGamma.IsMarking p M F j) (hF : Manifold.IsTangentFraming F)

include hp h in
/-- A corner at a point where a family is the marked vertex is that vertex. -/
theorem PlanarFamily.IsVertexAt.corner_eq {D : PlanarFamily n R (fun i => (K i).len) M}
    {q : ℝ × ℝ} (hv : D.IsVertexAt F p j q) {l : ℕ} {P : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ}
    {i : Fin (l + 1)} (hq : P (Pi.single i 1) = q) :
    StableStrTuple.spatial (fun _ : Fin 1 => i) (D.simplex hF P) = p := by
  obtain ⟨hlo, hhi, g, hg, hgs, hpt, hmat⟩ := hv
  exact D.corner_eq hp h hF hq g hg hgs hlo hhi hpt hmat

include hp h in
/-- A segment on which a family is the marked vertex gives a degenerate simplex. -/
theorem PlanarFamily.simplex_eq_degenerate (D : PlanarFamily n R (fun i => (K i).len) M) {l : ℕ}
    (P : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ)
    (hv : ∀ s : ExtSimplex l, D.IsVertexAt F p j (P s.1)) :
    D.simplex hF P = StableStrTuple.spatial (fun _ => 0) p := by
  refine Eq.trans ?_ (simplex_markingFamily_eq_spatial hp h hF)
  choose hlo hhi g hg hgs hpt hmat using hv
  exact simplex_eq_simplex hF g hg hgs hlo hhi hpt hmat

include hp h in
/-- A multiplicative function takes equal values on the bottom and the top of a square whose
two other sides are degenerate. -/
theorem IsEdgeCocycle.square {G : Type*} [Monoid G]
    {μ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌ → G} (hμ : IsEdgeCocycle p μ)
    (D : PlanarFamily n R (fun i => (K i).len) M)
    (hside : ∀ t s : ℝ, t = 0 ∨ t = 1 → D.IsVertexAt F p j (t, s)) :
    μ (D.simplex hF timeLine) = μ (D.simplex hF topLine) := by
  have hl : D.simplex hF leftLine = StableStrTuple.spatial (fun _ => 0) p :=
    D.simplex_eq_degenerate hp h hF _ fun s => hside _ _ (Or.inl rfl)
  have hr : D.simplex hF rightLine = StableStrTuple.spatial (fun _ => 0) p :=
    D.simplex_eq_degenerate hp h hF _ fun s => hside _ _ (Or.inr (by
      simpa [Fin.sum_univ_two] using s.2))
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := lowerHalf_comp
  have hlow := hμ.map_triangle (D.simplex hF lowerHalf) fun i =>
    (hside _ _ (by fin_cases i <;> simp)).corner_eq hp h hF (q := lowerHalf (Pi.single i 1))
      rfl
  have hupp := hμ.map_triangle (D.simplex hF upperHalf) fun i =>
    (hside _ _ (by fin_cases i <;> simp)).corner_eq hp h hF (q := upperHalf (Pi.single i 1))
      rfl
  simp only [D.spatial_simplex hF, e₁, e₂, e₃, hr, hμ.map_degenerate, one_mul] at hlow
  simp only [D.spatial_simplex hF, e₄, e₅, e₆, hl, hμ.map_degenerate, mul_one] at hupp
  exact hlow.symm.trans hupp

end BraidedDualizability.FFT
