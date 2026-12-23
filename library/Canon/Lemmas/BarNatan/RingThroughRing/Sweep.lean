/-
The integer at the end of a vertical ray, along the surface swept out by a family of links.
-/
import Canon.Knot.Movie
import Canon.Lemmas.BarNatan.RingThroughRing.Angle
import Canon.Lemmas.BarNatan.RingThroughRing.Highest

/-!
# Vertical rays along a swept surface

A part of a surface in `ℝ³ × ℝ` is swept out by a family of links, and one component of these links
sweeps the second part of an angle.  As long as this component lies over the others, the rays that
go up from it are free, and the integer at their ends stays the same.  A Reidemeister move does not
change it either, if a point of the component stays outside the disc of the move.

## Main definitions and results

* `AdditionalLemmas.IsSwept`: the surface is swept out between two heights.
* `AdditionalLemmas.Angle.Splits`: one component of a level lies on the second part, the others on the
  first.
* `AdditionalLemmas.Angle.Splits.sweep`, `AdditionalLemmas.Angle.endsAt_iff_of_isotopy`,
  `AdditionalLemmas.Angle.endsAt_iff_of_disc`.
-/

open Set Filter Diagram
open scoped Manifold ContDiff Topology

noncomputable section

namespace AdditionalLemmas

variable {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}

/-- The level of the surface `C` at the height `s` is the link `L`. -/
def IsLevel (C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) (s : ℝ)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ x, (x, s) ∈ C ↔ x ∈ L.carrier

namespace Angle

variable (D : Angle C)

/-- At the height `s` the component `i` of the link `L` lies on the second part, and the other
components lie on the first. -/
def Splits (s : ℝ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : Prop :=
  (∀ θ, (L i θ, s) ∈ D.b) ∧ ∀ j ≠ i, ∀ θ, (L j θ, s) ∈ D.a

variable {D} {s : ℝ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {i : Fin n} {ε : ℝ}

/-- A point of the first part lies on another component. -/
theorem Splits.exists_of_mem_a (h : D.Splits s L i) (hs : IsLevel C s L)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : (x, s) ∈ D.a) : ∃ j ≠ i, ∃ θ, L j θ = x := by
  obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 ((hs x).1 (D.union ▸ Or.inl hx))
  exact ⟨j, fun hj => disjoint_left.1 D.disjoint hx (hj ▸ h.1 θ), θ, rfl⟩

theorem vertProj_add_upward (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    vertProj (x + r • upward) = vertProj x := by
  ext k
  fin_cases k <;> simp [vertProj, upward]

theorem add_upward_apply_two (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    (x + r • upward) 2 = x 2 + r := by
  simp [upward]

/-- A component on a vertical ray does not lie below its foot. -/
theorem not_lt_of_eq_add (hε : |ε| = 1) {r : ℝ} (hr : 0 < r) {x y : EuclideanSpace ℝ (Fin 3)}
    (h : y = x + (ε * r) • upward) : ¬ ε * y 2 < ε * x 2 := by
  have h2 : ε * ε = 1 := by
    rw [← abs_mul_abs_self, hε, one_mul]
  rw [h, add_upward_apply_two, mul_add, ← mul_assoc, h2, one_mul]
  linarith

/-- **The rays from the highest component are free.** -/
theorem Splits.free (h : D.Splits s L i) (hs : IsLevel C s L) (hε : |ε| = 1)
    (hi : IsHighest ε L i) (θ : ℝ) {r : ℝ} (hr : 0 < r) : (L i θ + (ε * r) • upward, s) ∉ D.a := by
  intro hx
  obtain ⟨j, hj, θ', hθ'⟩ := h.exists_of_mem_a hs hx
  exact not_lt_of_eq_add hε hr hθ' (hi j hj θ' θ (by rw [hθ', vertProj_add_upward]))

/-- Along the highest component the integer at the end of the rays is the same. -/
theorem Splits.endsAt_iff (h : D.Splits s L i) (hs : IsLevel C s L) (hε : |ε| = 1)
    (hi : IsHighest ε L i) (θ θ' : ℝ) {k : ℝ} :
    D.EndsAt ε (L i θ, s) k ↔ D.EndsAt ε (L i θ', s) k := by
  have hc : Continuous (L i) := (L.contMDiff i).continuous
  have key := D.endsAt_iff_of_path hε (γ := fun u => (L i (θ + u * (θ' - θ)), s)) (k := k)
    (by fun_prop) (fun u _ => h.1 _) (fun u _ r hr => h.free hs hε hi _ hr)
  simpa using key

/-- The surface `C` is swept out by the family `Φ` between the heights `s₀` and `s₁`. -/
def _root_.AdditionalLemmas.IsSwept (C : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) (s₀ s₁ : ℝ)
    (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, IsLevel C (s₀ + t * (s₁ - s₀)) (Φ t)

variable {s₀ s₁ : ℝ} {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The components of the levels stay on their parts. -/
theorem Splits.sweep (h : D.Splits s₀ (Φ 0) i) (hC : IsSwept C s₀ s₁ Φ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : D.Splits (s₀ + t * (s₁ - s₀)) (Φ t) i := by
  have key : ∀ j, (∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, (Φ t j θ, s₀ + t * (s₁ - s₀)) ∈ D.a) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, (Φ t j θ, s₀ + t * (s₁ - s₀)) ∈ D.b := fun j => by
    have hc : Continuous fun p : ℝ × ℝ => (Φ p.1 j p.2, s₀ + p.1 * (s₁ - s₀)) :=
      (hC.1 j).continuous.prodMk (by fun_prop)
    have hpre : IsPreconnected ((fun p : ℝ × ℝ => (Φ p.1 j p.2, s₀ + p.1 * (s₁ - s₀))) ''
        (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      (isPreconnected_Icc.prod isPreconnected_univ).image _ hc.continuousOn
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre D.a D.b D.isClosed_a D.isClosed_b
      ?_ ?_).imp (fun h t ht θ => h ⟨(t, θ), ⟨ht, mem_univ _⟩, rfl⟩)
      fun h t ht θ => h ⟨(t, θ), ⟨ht, mem_univ _⟩, rfl⟩
    · rintro _ ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      rw [D.union]
      exact (hC.2 t ht _).2 (mem_iUnion.2 ⟨j, θ, rfl⟩)
    · rw [D.disjoint.inter_eq, inter_empty]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have e : s₀ + 0 * (s₁ - s₀) = s₀ := by ring
  refine ⟨(key i).resolve_left (fun h' => ?_) t ht,
    fun j hj => (key j).resolve_right (fun h' => ?_) t ht⟩
  · exact disjoint_left.1 D.disjoint (e ▸ h' 0 h0 0) (h.1 0)
  · exact disjoint_left.1 D.disjoint (h.2 j hj 0) (e ▸ h' 0 h0 0)

/-- **If one point of the component has free rays all the time, the integer at their ends stays the
same**, from any point of the component at the beginning to any point at the end. -/
theorem endsAt_iff_of_free (h : D.Splits s₀ (Φ 0) i) (hC : IsSwept C s₀ s₁ Φ) (hε : |ε| = 1)
    (h0 : IsHighest ε (Φ 0) i) (h1 : IsHighest ε (Φ 1) i) {θ₀ : ℝ}
    (hfree : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r > 0,
      (Φ t i θ₀ + (ε * r) • upward, s₀ + t * (s₁ - s₀)) ∉ D.a) (θ θ' : ℝ) {k : ℝ} :
    D.EndsAt ε (Φ 0 i θ, s₀) k ↔ D.EndsAt ε (Φ 1 i θ', s₁) k := by
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e0 : s₀ + 0 * (s₁ - s₀) = s₀ := by ring
  have e1 : s₀ + 1 * (s₁ - s₀) = s₁ := by ring
  have hc : Continuous fun t : ℝ => (Φ t i θ₀, s₀ + t * (s₁ - s₀)) :=
    ((hC.1 i).continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, θ₀))).prodMk (by fun_prop)
  have key := D.endsAt_iff_of_path hε hc.continuousOn (fun t ht => (h.sweep hC ht).1 θ₀) hfree
    (k := k)
  simp only [e0, e1] at key
  have h0' := hC.2 0 hm0
  have h1' := hC.2 1 hm1
  have h2 := h.sweep hC hm1
  rw [e0] at h0'
  rw [e1] at h1' h2
  exact (h.endsAt_iff h0' hε h0 θ θ₀).trans (key.trans (h2.endsAt_iff h1' hε h1 θ₀ θ'))

/-- **Along an isotopy in general position the integer stays the same.** -/
theorem endsAt_iff_of_isotopy (h : D.Splits s₀ (Φ 0) i) (hC : IsSwept C s₀ s₁ Φ) (hε : |ε| = 1)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ t))
    (h0 : IsHighest ε (Φ 0) i) (θ θ' : ℝ) {k : ℝ} :
    D.EndsAt ε (Φ 0 i θ, s₀) k ↔ D.EndsAt ε (Φ 1 i θ', s₁) k := by
  have hε' : ε ≠ 0 := fun h => by simp [h] at hε
  have hh : ∀ t ∈ Icc (0 : ℝ) 1, IsHighest ε (Φ t) i := fun t ht => h0.family hC.1 hD hε' ht
  exact endsAt_iff_of_free h hC hε h0 (hh 1 (right_mem_Icc.2 zero_le_one)) (θ₀ := 0)
    (fun t ht r hr => (h.sweep hC ht).free (hC.2 t ht) hε (hh t ht) 0 hr) θ θ'

/-- **A change inside a vertical cylinder does not change the integer**, if a point of the component
lies outside. -/
theorem endsAt_iff_of_disc (h : D.Splits s₀ (Φ 0) i) (hC : IsSwept C s₀ s₁ Φ) (hε : |ε| = 1)
    {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j θ, (Φ 0 j θ ∉ Knot.vertCylinder U → Φ t j θ = Φ 0 j θ) ∧
      (Φ 0 j θ ∈ Knot.vertCylinder U → Φ t j θ ∈ Knot.vertCylinder U))
    {θ₀ : ℝ} (hθ₀ : Φ 0 i θ₀ ∉ Knot.vertCylinder U)
    (h0 : IsHighest ε (Φ 0) i) (h1 : IsHighest ε (Φ 1) i) (θ θ' : ℝ) {k : ℝ} :
    D.EndsAt ε (Φ 0 i θ, s₀) k ↔ D.EndsAt ε (Φ 1 i θ', s₁) k := by
  refine endsAt_iff_of_free h hC hε h0 h1 (θ₀ := θ₀) (fun t ht r hr hx => ?_) θ θ'
  obtain ⟨j, hj, u, hu⟩ := (h.sweep hC ht).exists_of_mem_a (hC.2 t ht) hx
  rw [(hU t ht i θ₀).1 hθ₀] at hu
  have hp : vertProj (Φ t j u) = vertProj (Φ 0 i θ₀) := by rw [hu, vertProj_add_upward]
  have hju : Φ 0 j u ∉ Knot.vertCylinder U := fun h' => hθ₀ (by
    have := (hU t ht j u).2 h'
    rwa [Knot.vertCylinder, mem_preimage, hp] at this)
  rw [(hU t ht j u).1 hju] at hu hp
  exact not_lt_of_eq_add hε hr hu (h0 j hj u θ₀ hp)

end Angle

end AdditionalLemmas

end
