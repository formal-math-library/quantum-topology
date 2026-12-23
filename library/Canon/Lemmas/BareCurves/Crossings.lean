/-
Generic paths of perturbations: their solutions are embedded but for finitely many nodal curves.
-/
import Canon.Lemmas.BareCurves.Index
import Canon.Lemmas.BareCurves.Nodes

/-!
# Generic paths of perturbations

## Main definitions

* `BareCurves.HasModel`: near a solution the branches are almost complex structures of the target
  with finitely many parameters.
* `BareCurves.IsCrossing`: a curve with a node, at which curves of another topology branch off.
* `BareCurves.IsGenericPath`: paths with finitely many crossings, and no other singular solutions.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Solutions are holomorphic at their boundary, as the perturbations vanish near the threefold. -/
theorem isEdgeHolomorphic_of_mem_solutions {T : Type} [TopologicalSpace T]
    {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L : Set X}
    {Λ : Family σ J J₀ L} {𝒜 : Set (relativeHomology ℤ (univ : Set X) L (subset_univ L) 2)} {n : ℤ}
    {t : T} {J₁ : EndoField E X} (hJ : ∀ x ∈ L, J₀ t x = J₁ x) {u : BareMap L}
    (hu : u ∈ Λ.solutions 𝒜 n t) : IsEdgeHolomorphic J₁ u.toFun := by
  obtain ⟨⟨k, hu⟩, -⟩ := hu
  obtain ⟨K, -, hK, h⟩ := Λ.exists_support
  refine ⟨hu.1, fun p hp => ?_⟩
  have h1 := hu.2 p
  rwa [h t u k p _ fun hp' => disjoint_left.1 hK hp' (u.mapsTo_boundary hp),
    hJ _ (u.mapsTo_boundary hp)] at h1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} (closes : C(Circle, OrientedFrameBundle o) → Prop)
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X}

/-- Near the solution `u` at the time `t` the branches that it solves belong to smooth families of
almost complex structures of `X` with finitely many parameters, which depend continuously on the
map. -/
def HasModel (Λ : Family σ J J₀ (range i)) (t : ℝ) (u : BareMap (range i)) : Prop :=
  ∃ (N : ℕ) (J' : Fin Λ.number → (Fin N → ℝ) → EndoField E X)
    (b : ℝ × BareMap (range i) → Fin N → ℝ),
    (∀ k, u.IsHolomorphic (Λ.branch t u k) → IsSmoothFamily (J' k) (b (t, u)) ∧
      (σ t).IsTamed (J' k (b (t, u))) ∧ u.IsHolomorphic fun _ => J' k (b (t, u))) ∧
    Tendsto b (nearbyAt σ J t u) (𝓝 (b (t, u))) ∧
    ∀ᶠ q in nearbyAt σ J t u, ∃ π : Equiv.Perm (Fin Λ.number), ∀ k,
      u.IsHolomorphic (Λ.branch t u k) →
        ∀ p, Λ.branch q.1 q.2 (π k) p (q.2.toFun p) = J' k (b q) (q.2.toFun p)

/-- The solution `u` at the time `t` is **a crossing**: near it the branches that it solves are
smooth paths of almost complex structures of `X`, equal to `J₀` near the threefold.  For each of
them `u` is immersed, cut out transversally and moves through a hyperbolic or an elliptic node, and
the curves that branch off at the node do not stay at this time. -/
def IsCrossing (Λ : Family σ J J₀ (range i)) (t : ℝ) (u : BareMap (range i)) : Prop :=
  ∃ J' : Fin Λ.number → ℝ → EndoField E X, Λ.IsFrozenNear t u J' ∧
    (∃ K, IsClosed K ∧ Disjoint K (range i) ∧ ∀ k s, ∀ x ∉ K, J' k s x = J₀ s x) ∧
    (∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) ∧
    ∀ k, u.IsHolomorphic (Λ.branch t u k) → IsSmoothFamily (J' k) t ∧
      (∀ᶠ s in 𝓝 t, (σ s).IsTamed (J' k s)) ∧
      (∃ ε, HasSignFor (J' k t) i closes u.toFun ε) ∧ ∃ w, IsMotion (J' k) t u w ∧
        (IsHyperbolic E t u w ∧ (∀ B : Band (J' k) i t u,
            (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' k (B.time r)) →
              deriv B.time 0 ≠ 0) ∨
          IsElliptic E t u w ∧ ∀ B : Hole (J' k) i t u,
            (∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' k (B.time r)) →
              deriv B.time 0 ≠ 0)

/-- **A generic path** of perturbations: all solutions are clean, up to crossings at finitely many
times. -/
structure IsGenericPath (Λ : Family σ J J₀ (range i))
    (𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)) (n : ℤ) : Prop where
  isClean_or_isCrossing : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Λ.solutions 𝒜 n t,
    (IsClean E u ∧ HasModel Λ t u) ∨ (t ∈ Ioo (0 : ℝ) 1 ∧ IsCrossing closes Λ t u)
  finite : {t ∈ Icc (0 : ℝ) 1 | ∃ u ∈ Λ.solutions 𝒜 n t, ¬ IsClean E u}.Finite

end BareCurves
