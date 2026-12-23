import Canon.Geometry.Orbifold.Topological

/-!
# The isotropy group of a point of an orbifold

For an atlas `A` of an orbifold and a point `x` of the underlying space, a chart of `A` about `x`
and a point `x̃` of its open set `Ũ` over `x` are chosen; the isotropy group `A.isotropyGroup x`
is the stabilizer of `x̃` in the group of the chart, in which two elements count as equal when they
act in the same way near `x̃`.  It depends, up to isomorphism, on the orbifold and the point alone.
-/

open TopologicalSpace Topology

universe u

namespace ComplementaryLemmas.OrbifoldIsotropy

open TopologicalOrbifold MulAction

variable {n : ℕ} {X : Type u} [TopologicalSpace X]

/-- For a chart `c` with group `Γ` acting on `Ũ` and a point `y` of `Ũ`: the elements of the
stabilizer of `y` that fix every point near `y`.  They form a normal subgroup of the stabilizer. -/
def fixingNear (c : Chart n X) (y : c.cover) : Subgroup (stabilizer c.Γ y) where
  carrier := {γ | ∀ᶠ z in 𝓝 y, γ • z = z}
  one_mem' := .of_forall fun z => one_smul _ z
  mul_mem' ha hb := by
    filter_upwards [ha, hb] with z h₁ h₂
    rw [mul_smul, h₂, h₁]
  inv_mem' ha := by
    filter_upwards [ha] with z h
    rw [inv_smul_eq_iff, h]

instance normal_fixingNear (c : Chart n X) (y : c.cover) : (fixingNear c y).Normal where
  conj_mem γ hγ δ := by
    have h : Filter.Tendsto (fun z : c.cover => δ⁻¹ • z) (𝓝 y) (𝓝 y) := by
      have h' := (continuous_const_smul (δ⁻¹ : c.Γ)).tendsto y
      rwa [show (δ⁻¹ : c.Γ) • y = y from (δ⁻¹).2] at h'
    filter_upwards [h.eventually hγ] with z hz
    rw [mul_smul, mul_smul, hz, smul_inv_smul]

end ComplementaryLemmas.OrbifoldIsotropy

namespace TopologicalOrbifold

namespace Atlas

variable {n : ℕ} {X : Type u} [TopologicalSpace X]

/-- The lifts of the point `x` in the charts of the atlas `A`: the pairs of a chart `c` of `A`
and a point of `Ũ_c` whose image in the space is `x`. -/
def liftsAt (A : Atlas n X) (x : X) : Set (Σ c : Chart n X, c.cover) :=
  {p | p.1 ∈ A.charts ∧ p.1.proj p.2 = x}

theorem liftsAt_nonempty (A : Atlas n X) (x : X) : (A.liftsAt x).Nonempty := by
  obtain ⟨c, hc, hx⟩ := A.exists_mem_domain x
  obtain ⟨y, hy⟩ := Quotient.exists_rep (c.φ ⟨x, hx⟩)
  refine ⟨⟨c, y⟩, hc, ?_⟩
  change ((c.φ.symm (Quotient.mk _ y) : c.domain) : X) = x
  rw [hy, Homeomorph.symm_apply_apply]

/-- The lifts of the point `x` in the charts of the atlas `A` about `x` whose group has the least
order. -/
def minimalLiftsAt (A : Atlas n X) (x : X) : Set (Σ c : Chart n X, c.cover) :=
  {p | p ∈ A.liftsAt x ∧ ∀ q ∈ A.liftsAt x, Nat.card p.1.Γ ≤ Nat.card q.1.Γ}

theorem minimalLiftsAt_nonempty (A : Atlas n X) (x : X) : (A.minimalLiftsAt x).Nonempty := by
  obtain ⟨p, hp, hmin⟩ := WellFounded.has_min
    (measure fun p : Σ c : Chart n X, c.cover => Nat.card p.1.Γ).wf _ (A.liftsAt_nonempty x)
  exact ⟨p, hp, fun q hq => not_lt.1 (hmin q hq)⟩

/-- A lift of the point `x` in a chart of the atlas about `x` whose group has the least order,
chosen once and for all. -/
noncomputable def liftAt (A : Atlas n X) (x : X) : Σ c : Chart n X, c.cover :=
  (A.minimalLiftsAt_nonempty x).some

/-- The isotropy group `Γ_x` of the point `x` of the orbifold with atlas `A`: for a chart of `A`
about `x`, with group `Γ` acting on `Ũ`, and a point `x̃` of `Ũ` over `x`, the stabilizer
`{γ ∈ Γ | γ • x̃ = x̃}`, in which two elements count as equal when they act in the same way near
`x̃`.  When only the identity of `Γ` fixes an open set pointwise, no two elements do, and `Γ_x` is
the stabilizer, as in the source.  The charts of this library may also have elements that act
trivially, which do not count here.  As it is defined here, `Γ_x` depends on the orbifold and on `x`
alone, up to isomorphism.
Convention: among the charts about `x`, one whose group has the least order is used.
Convention: elements of the stabilizer that act in the same way near `x̃` are identified.
See more: standard textbooks -/
def isotropyGroup (A : Atlas n X) (x : X) : Type :=
  MulAction.stabilizer (A.liftAt x).1.Γ (A.liftAt x).2 ⧸
    ComplementaryLemmas.OrbifoldIsotropy.fixingNear (A.liftAt x).1 (A.liftAt x).2

noncomputable instance (A : Atlas n X) (x : X) : Group (A.isotropyGroup x) :=
  inferInstanceAs (Group (_ ⧸ ComplementaryLemmas.OrbifoldIsotropy.fixingNear _ _))

end Atlas

end TopologicalOrbifold
