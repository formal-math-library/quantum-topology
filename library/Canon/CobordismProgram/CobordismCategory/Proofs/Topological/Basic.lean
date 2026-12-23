import Canon.AlgebraicTopology.Bordism.GMTW.Cobordism
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.SmoothCuts
import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.ScanTower
import Canon.Lemmas.CobordismProgram.StrictLifts.FrameSpace

/-!
# Long manifolds with collared cuts and strings of embedded bordisms

A `θ`-structure on a submanifold, a bundle map from its tangent bundle to `θ*γ_d`, is the same as
a strict lift of its Gauss map through the space of isomorphisms of the planes `θ x` with planes
of `ℝ^∞`.  A long manifold in `ℝ^(N+1)` with a `θ`-structure and with cuts gives the part between
the first and the last cut, with this lift.  When the manifold is a product near the cuts, this
part is a string of morphisms of the topological cobordism category.  It determines the long
manifold when that is a product beyond the outer cuts too.

## Main definitions

* `CobordismProgram.Topological.cutGraph θ`: the part between the outer cuts.
* `CobordismProgram.Topological.collaredClass D d p`: continuous families of long manifolds in
  `ℝ^(N+1)` with `p + 1` cuts that are collared at the cuts.
* `CobordismProgram.Topological.straightClass D d p`: those straight beyond the outer cuts.
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.CutsResolution
open CobordismProgram.Stages CobordismProgram.Theta
open scoped Topology

noncomputable section

namespace CobordismProgram.Topological

variable {d N p : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The points of a member in `ℝ^∞`, with their tangent planes and structures. -/
def memberGraph (μ : Member (kind θ N)) : Set ((ℕ →₀ ℝ) × FrameSpace θ) :=
  {z | ∃ (e : EuclideanSpace ℝ (Fin N)) (y : X × (ℕ → EuclideanSpace ℝ (Fin N))),
    μ e = some y ∧ z.1 = TopCat.finiteCoordinates N e ∧ z.2.1.1 = y.1 ∧
      z.2.1.2.1.1 = (tangentSpan (carrier μ) e).map (TopCat.finiteCoordinates N) ∧
        ∀ m, z.2.1.2.2 m = ⇑(TopCat.finiteCoordinates N (y.2 m))}

/-- The cuts and the part between the outer cuts of a long manifold. -/
def cutGraph (x : (Fin (p + 1) → ℝ) × Member (kind θ N)) :
    (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ) :=
  (x.1, GMTW.restrict (memberGraph θ x.2) (x.1 0) (x.1 (Fin.last p)))

variable {D : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))}

/-- The member is invariant under translations in time within distance `ε` of each cut. -/
def IsCollared (ε : ℝ) (x : (Fin (p + 1) → ℝ) × Member D) : Prop :=
  ∀ i (e : EuclideanSpace ℝ (Fin (N + 1))) (c : ℝ), |e 0 - x.1 i| < ε → |e 0 + c - x.1 i| < ε →
    x.2 (e + EuclideanSpace.single 0 c) = x.2 e

/-- The member is invariant under translations in time before the first and after the last cut. -/
def IsStraight (x : (Fin (p + 1) → ℝ) × Member D) : Prop :=
  ∀ (e : EuclideanSpace ℝ (Fin (N + 1))) (c : ℝ),
    (e 0 ≤ x.1 0 ∧ e 0 + c ≤ x.1 0) ∨ (x.1 (Fin.last p) ≤ e 0 ∧ x.1 (Fin.last p) ≤ e 0 + c) →
      x.2 (e + EuclideanSpace.single 0 c) = x.2 e

/-- Collared members are collared with smaller width. -/
theorem IsCollared.anti {ε ε' : ℝ} {x : (Fin (p + 1) → ℝ) × Member D} (h : IsCollared ε' x)
    (hε : ε ≤ ε') : IsCollared ε x :=
  fun i e c h₁ h₂ ↦ h i e c (h₁.trans_le hε) (h₂.trans_le hε)

/-- The continuous families of long manifolds with regular cuts that are collared at the cuts,
locally uniformly in the parameter. -/
def collaredClass (D : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))) (d p : ℕ) :
    FamilyClass ((Fin (p + 1) → ℝ) × Member D) where
  IsMember v := (cutsClass (confinedClass D d 1) HasRegularLevel p).IsMember v ∧
    ∀ s₀, ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, IsCollared ε (v s)
  comp h φ := ⟨(cutsClass _ _ p).comp h.1 φ, fun s₀ ↦ by
    obtain ⟨ε, hε, h⟩ := h.2 (φ s₀)
    exact ⟨ε, hε, φ.continuous.continuousAt.eventually h⟩⟩
  glue {P ι _ _ v} C hC hcov h := by
    refine ⟨(cutsClass _ _ p).glue C hC hcov fun k ↦ (h k).1, fun s₀ ↦ ?_⟩
    classical
    have hk : ∀ k, ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, s ∈ C k → IsCollared ε (v s) := fun k ↦ by
      by_cases hs : s₀ ∈ C k
      · obtain ⟨ε, hε, h⟩ := (h k).2 ⟨s₀, hs⟩
        rw [nhds_subtype_eq_comap, eventually_comap] at h
        exact ⟨ε, hε, h.mono fun s hs hsC ↦ hs ⟨s, hsC⟩ rfl⟩
      · exact ⟨1, one_pos, eventually_of_mem ((hC k).isOpen_compl.mem_nhds hs)
          fun s hs hsC ↦ absurd hsC hs⟩
    choose ε hε hev using hk
    obtain ⟨k₀, -⟩ := hcov s₀
    have : Nonempty ι := ⟨k₀⟩
    obtain ⟨k₁, hk₁⟩ := Finite.exists_min ε
    refine ⟨ε k₁, hε k₁, (eventually_all.2 hev).mono fun s hs ↦ ?_⟩
    obtain ⟨k, hk⟩ := hcov s
    exact (hs k hk).anti (hk₁ k)

/-- The collared families whose members are straight beyond the outer cuts. -/
def straightClass (D : FieldKind (EuclideanSpace ℝ (Fin (N + 1)))) (d p : ℕ) :
    FamilyClass ((Fin (p + 1) → ℝ) × Member D) :=
  (collaredClass D d p).sub IsStraight

end CobordismProgram.Topological
