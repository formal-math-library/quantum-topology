/-
Tests for the Dijkgraaf–Witten invariant as a state sum of 6j-symbols.
-/
import Canon.FiniteGauge.DijkgraafWittenInvariant
import Canon.FiniteGauge.StateSum.Sanity
import Canon.GroupCohomology.DijkgraafWittenSymbol.Sanity
import Canon.Lemmas.FiniteGauge.SymbolStateSum
import Canon.Lemmas.FiniteGauge.SymbolStateSumExamples

/-!
# Tests for the Dijkgraaf–Witten invariant as a state sum of 6j-symbols

The symbol of a tetrahedron:

* on flat colours it is the value of `α` for a positive tetrahedron and its complex conjugate for
  a negative one, a complex number of norm `1`; it is `0` as soon as one of the three relations
  between the colours fails;
* for a `3`-cocycle it is the Dijkgraaf–Witten 6j-symbol `DijkgraafWitten.sixJSymbol` of the
  cocycle for a positive tetrahedron and of the inverse cocycle for a negative one;
* for the generating `3`-cocycle of the cyclic group of order three, the symbol of the colours
  `1, 1, 2, 2, 0, 1` is `exp (2 π i / 3)`.

On an arbitrary oriented triangulation:

* the opposite orientation gives the complex conjugate;
* when there is no tetrahedron the value is `|G| ^ e / |G| ^ v` for `e` edges and `v` vertices;
  on the boundary of a triangle and on a filled triangle it is `1`, while the sum over the flat
  colourings of the filled triangle is `1 / |G|`.

On an oriented triangulation in which every triangle lies on a tetrahedron, such as a
triangulated closed `3`-manifold:

* the invariant is the Dijkgraaf–Witten state sum `TriangulationB.dijkgraafWitten` over the flat
  colourings;
* on the boundary of the `4`-simplex, a triangulated `3`-sphere, it is `1 / |G|` for a
  `3`-cocycle and `c / |G|` for the constant function `c`;
* for a `3`-cocycle it is the sum over the isomorphism classes of principal bundles of the phase
  of the bundle divided by the number of its automorphisms, and it does not change when the
  cocycle is multiplied by a coboundary;
* for the trivial cocycle on a triangulated connected `3`-manifold `M` it is
  `#Hom(π₁(M), G) / |G|`;
* on a triangulated lens space `L(3, 1)` the invariant of the cyclic group of order three is `1`
  for the trivial cocycle and `i / √3` for the generating `3`-cocycle.

On a closed oriented `3`-manifold:

* for a `3`-cocycle the invariant does not depend on the triangulation, among the oriented
  triangulations whose chains `∑ sign Δ • Δ` are fundamental cycles of the manifold;
* on the sphere `S³` it is `1 / |G|`.
-/

namespace TriangulationB

namespace dijkgraafWittenInvariant

section Symbol

variable {G : Type*} [Group G]

/-- On flat colours the symbol of a positive tetrahedron is the value of `α` on the colours of
the edges `01`, `12`, `23`. -/
theorem symbol_one_of_flat (α : G → G → G → Circle) (g₁ g₂ g₃ : G) :
    symbol α 1 g₁ g₂ g₃ (g₁ * g₂) (g₂ * g₃) (g₁ * g₂ * g₃) = α g₁ g₂ g₃ := by
  rw [symbol, if_pos ⟨rfl, rfl, rfl⟩, Units.val_one, zpow_one]

/-- On flat colours the symbol of a negative tetrahedron is the inverse of the value of `α`, its
complex conjugate. -/
theorem symbol_neg_one_of_flat (α : G → G → G → Circle) (g₁ g₂ g₃ : G) :
    symbol α (-1) g₁ g₂ g₃ (g₁ * g₂) (g₂ * g₃) (g₁ * g₂ * g₃) =
      (starRingEnd ℂ) (α g₁ g₂ g₃) := by
  rw [symbol, if_pos ⟨rfl, rfl, rfl⟩, Units.val_neg, Units.val_one, zpow_neg_one,
    Circle.coe_inv_eq_conj]

/-- On flat colours the symbol is a complex number of norm `1`. -/
theorem norm_symbol_of_flat (α : G → G → G → Circle) (ε : ℤˣ) (g₁ g₂ g₃ : G) :
    ‖symbol α ε g₁ g₂ g₃ (g₁ * g₂) (g₂ * g₃) (g₁ * g₂ * g₃)‖ = 1 := by
  rw [symbol, if_pos ⟨rfl, rfl, rfl⟩]
  exact Circle.norm_coe _

/-- The symbol vanishes when the colour of the edge `02` is not the product of the colours of
the edges `01` and `12`. -/
theorem symbol_eq_zero_of_ne_left (α : G → G → G → Circle) (ε : ℤˣ) {g₁ g₂ g₁₂ : G}
    (h : g₁₂ ≠ g₁ * g₂) (g₃ g₂₃ g₁₂₃ : G) : symbol α ε g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ = 0 :=
  if_neg fun h' => h h'.1

/-- The symbol vanishes when the colour of the edge `13` is not the product of the colours of
the edges `12` and `23`. -/
theorem symbol_eq_zero_of_ne_right (α : G → G → G → Circle) (ε : ℤˣ) {g₂ g₃ g₂₃ : G}
    (h : g₂₃ ≠ g₂ * g₃) (g₁ g₁₂ g₁₂₃ : G) : symbol α ε g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ = 0 :=
  if_neg fun h' => h h'.2.1

/-- The symbol vanishes when the colour of the edge `03` is not the product of the colours of
the edges `01`, `12` and `23`. -/
theorem symbol_eq_zero_of_ne_long (α : G → G → G → Circle) (ε : ℤˣ) {g₁ g₂ g₃ g₁₂₃ : G}
    (h : g₁₂₃ ≠ g₁ * g₂ * g₃) (g₁₂ g₂₃ : G) : symbol α ε g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ = 0 :=
  if_neg fun h' => h h'.2.2

/-- The symbol of a positive tetrahedron is the Dijkgraaf–Witten 6j-symbol: if `β` is the
`3`-cocycle with values in the nonzero complex numbers given by `α`, the two agree at all
colours. -/
theorem symbol_one_eq_sixJSymbol [DecidableEq G] (α : G → G → G → Circle)
    (β : groupCohomology.mulCocycles₃ G ℂˣ)
    (h : ∀ a b c : G, ((β.1 a b c : ℂˣ) : ℂ) = α a b c) (g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ : G) :
    symbol α 1 g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ = DijkgraafWitten.sixJSymbol β g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ := by
  rw [DijkgraafWitten.SixJSymbolSanity.sixJSymbol_eq_ite]
  unfold symbol
  by_cases hc : g₁₂ = g₁ * g₂ ∧ g₂₃ = g₂ * g₃ ∧ g₁₂₃ = g₁ * g₂ * g₃
  · rw [if_pos hc, if_pos hc, Units.val_one, zpow_one, h]
  · rw [if_neg hc, if_neg hc]

/-- The symbol of a negative tetrahedron is the Dijkgraaf–Witten 6j-symbol of the inverse
cocycle. -/
theorem symbol_neg_one_eq_sixJSymbol_inv [DecidableEq G] (α : G → G → G → Circle)
    (β : groupCohomology.mulCocycles₃ G ℂˣ)
    (h : ∀ a b c : G, ((β.1 a b c : ℂˣ) : ℂ) = α a b c) (g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ : G) :
    symbol α (-1) g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ =
      DijkgraafWitten.sixJSymbol β⁻¹ g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ := by
  rw [DijkgraafWitten.SixJSymbolSanity.sixJSymbol_eq_ite]
  unfold symbol
  by_cases hc : g₁₂ = g₁ * g₂ ∧ g₂₃ = g₂ * g₃ ∧ g₁₂₃ = g₁ * g₂ * g₃
  · rw [if_pos hc, if_pos hc, Units.val_neg, Units.val_one, zpow_neg_one, Circle.coe_inv, ← h]
    exact (Units.val_inv_eq_inv_val _).symm
  · rw [if_neg hc, if_neg hc]

/-- For the generating `3`-cocycle `(a, b, c) ↦ ζ ^ (a * ⌊(b + c) / 3⌋)` of the cyclic group of
order three, `ζ = exp (2 π i / 3)`, the symbol of a positive tetrahedron with the colours
`1, 1, 2` on the edges `01, 12, 23` and `2, 0, 1` on the edges `02, 13, 03` is `ζ`. -/
theorem symbol_cocycle_zmod_three :
    symbol LensThreeOne.cocycle 1 (Multiplicative.ofAdd (1 : ZMod 3)) (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 0)
        (Multiplicative.ofAdd 1) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [symbol, if_pos ⟨by decide, by decide, by decide⟩, Units.val_one, zpow_one,
    ← LensThreeOne.coe_toCircle_one]
  rfl

end Symbol

end dijkgraafWittenInvariant

section Generic

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [Finite G]

/-- Reversing the orientation replaces the invariant by its complex conjugate: the opposite
orientation gives the opposite sign to every tetrahedron. -/
theorem dijkgraafWittenInvariant_neg (T : TriangulationB X) (o : T.Orientation 3)
    (α : G → G → G → Circle) :
    T.dijkgraafWittenInvariant o.neg α = (starRingEnd ℂ) (T.dijkgraafWittenInvariant o α) :=
  dijkgraafWittenInvariant.neg T o α

/-- On a triangulation with `v` vertices, `e` edges and no tetrahedron the state sum is
`|G| ^ e / |G| ^ v` for every function `α`: every colouring of the edges has the weight `1`. -/
theorem dijkgraafWittenInvariant_of_isEmpty (T : TriangulationB X) (o : T.Orientation 3)
    [IsEmpty (T.Simplex 3)] (α : G → G → G → Circle) :
    T.dijkgraafWittenInvariant o α =
      ((Nat.card G : ℂ)⁻¹) ^ T.numVertices * (Nat.card G : ℂ) ^ Nat.card (T.Simplex 1) :=
  dijkgraafWittenInvariant.eq_of_isEmpty T o α

/-- On a complex with three vertices in which every pair of vertices is an edge, such as the
boundary of a triangle, a triangulated circle, or a filled triangle, the state sum is `1` for
every function `α`: three vertices, three edges and no tetrahedron. -/
theorem dijkgraafWittenInvariant_of_three_vertices (K : AbstractSimplicialComplex (Fin 3))
    (hK : ∀ s : Finset (Fin 3), s.card = 2 → s ∈ K.faces) (e : K.stdRealization ≃ₜ X)
    (o : (TriangulationB.ofHomeomorph K e).Orientation 3) (α : G → G → G → Circle) :
    (TriangulationB.ofHomeomorph K e).dijkgraafWittenInvariant o α = 1 := by
  have := isEmpty_simplex_three_of_three K e
  rw [dijkgraafWittenInvariant.eq_of_isEmpty, natCard_simplex_one_of_three K hK e]
  change ((Nat.card G : ℂ)⁻¹) ^ 3 * (Nat.card G : ℂ) ^ 3 = 1
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  field_simp

/-- The state sum of the symbols runs over all the colourings of the edges, not only the flat
ones: on a filled triangle, a triangulated disc, it is `1`, while the Dijkgraaf–Witten state sum
over the flat colourings is `1 / |G|`.  The triangle of the disc lies on no tetrahedron. -/
theorem dijkgraafWittenInvariant_of_filledTriangle (K : AbstractSimplicialComplex (Fin 3))
    (hK : ∀ s : Finset (Fin 3), s ∈ K.faces ↔ s.Nonempty) (e : K.stdRealization ≃ₜ X)
    (o : (TriangulationB.ofHomeomorph K e).Orientation 3) (α : G → G → G → Circle) :
    (TriangulationB.ofHomeomorph K e).dijkgraafWittenInvariant o α = 1 ∧
      (TriangulationB.ofHomeomorph K e).dijkgraafWitten o α = (Nat.card G : ℂ)⁻¹ :=
  ⟨dijkgraafWittenInvariant_of_three_vertices K
    (fun s hs => (hK s).2 (Finset.card_pos.1 (hs ▸ Nat.succ_pos 1))) e o α,
    dijkgraafWitten_of_filledTriangle K hK e o G α⟩

end Generic

section Pure

universe u v

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] [Finite G]

/-- **The state sum of the symbols is the sum over the flat colourings.**  On an oriented
triangulation in which every triangle lies on a tetrahedron, as in a triangulated closed
`3`-manifold, the invariant is the Dijkgraaf–Witten state sum
`|G| ^ (-v) * ∑_g ∏_Δ α (g₀₁, g₁₂, g₂₃) ^ ε(Δ)` over the flat colourings `g`: the colourings with
a non-zero weight are the flat ones. -/
theorem dijkgraafWittenInvariant_eq_dijkgraafWitten (T : TriangulationB X) (o : T.Orientation 3)
    (hT : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1) (α : G → G → G → Circle) :
    T.dijkgraafWittenInvariant o α = T.dijkgraafWitten o α :=
  dijkgraafWittenInvariant.eq_dijkgraafWitten hT o α

/-- The invariant of the boundary of the `4`-simplex, a triangulated `3`-sphere with five
vertices and five tetrahedra, for a `3`-cocycle `α` of a finite group `G` is `1 / |G|`. -/
theorem dijkgraafWittenInvariant_of_simplexBoundary (K : AbstractSimplicialComplex (Fin 5))
    (hK : ∀ s : Finset (Fin 5), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) (o : (TriangulationB.ofHomeomorph K e).Orientation 3)
    (ho : ∀ (a : Fin 5) (s : (TriangulationB.ofHomeomorph K e).Simplex 3),
      a ∉ s.1 → o.sign s = (-1) ^ (a : ℕ))
    (α : G → G → G → Circle)
    (hα : ∀ g₁ g₂ g₃ g₄ : G,
      α (g₁ * g₂) g₃ g₄ * α g₁ g₂ (g₃ * g₄) = α g₁ g₂ g₃ * α g₁ (g₂ * g₃) g₄ * α g₂ g₃ g₄) :
    (TriangulationB.ofHomeomorph K e).dijkgraafWittenInvariant o α = (Nat.card G : ℂ)⁻¹ := by
  rw [dijkgraafWittenInvariant.eq_dijkgraafWitten (simplexBoundaryB.exists_subset_simplex hK e)]
  exact dijkgraafWitten_of_simplexBoundary K hK e o ho α hα

/-- The invariant of the boundary of the `4`-simplex for the constant function `c` is `c / |G|`:
with the orientation in which the tetrahedron omitting the vertex `a` has the sign `(-1) ^ a`,
three tetrahedra contribute `c` and two contribute `c⁻¹` to the weight of each flat colouring. -/
theorem dijkgraafWittenInvariant_const_of_simplexBoundary
    (K : AbstractSimplicialComplex (Fin 5))
    (hK : ∀ s : Finset (Fin 5), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) (o : (TriangulationB.ofHomeomorph K e).Orientation 3)
    (ho : ∀ (a : Fin 5) (s : (TriangulationB.ofHomeomorph K e).Simplex 3),
      a ∉ s.1 → o.sign s = (-1) ^ (a : ℕ))
    (G : Type v) [Group G] [Finite G] (c : Circle) :
    (TriangulationB.ofHomeomorph K e).dijkgraafWittenInvariant o (fun _ _ _ : G => c) =
      (Nat.card G : ℂ)⁻¹ * c := by
  rw [dijkgraafWittenInvariant.eq_dijkgraafWitten (simplexBoundaryB.exists_subset_simplex hK e)]
  exact dijkgraafWitten_const_of_simplexBoundary K hK e o ho G c

/-- The boundary of the `4`-simplex exists as an oriented triangulation of its realisation, in
which the tetrahedron omitting the vertex `a` has the sign `(-1) ^ a` and every triangle lies on
a tetrahedron; its invariant for every `3`-cocycle of a finite group `G` is `1 / |G|`. -/
theorem exists_dijkgraafWittenInvariant_simplexBoundary_eq (G : Type v) [Group G] [Finite G] :
    ∃ (K : AbstractSimplicialComplex (Fin 5))
      (o : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).Orientation 3),
      (∀ s : Finset (Fin 5), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) ∧
      (∀ (a : Fin 5)
          (s : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).Simplex 3),
        a ∉ s.1 → o.sign s = (-1) ^ (a : ℕ)) ∧
      (∀ t : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).Simplex 2,
        ∃ s : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).Simplex 3,
          t.1 ⊆ s.1) ∧
      ∀ α : G → G → G → Circle,
        (∀ g₁ g₂ g₃ g₄ : G,
          α (g₁ * g₂) g₃ g₄ * α g₁ g₂ (g₃ * g₄) =
            α g₁ g₂ g₃ * α g₁ (g₂ * g₃) g₄ * α g₂ g₃ g₄) →
        (TriangulationB.ofHomeomorph K
          (Homeomorph.refl K.stdRealization)).dijkgraafWittenInvariant o α =
          (Nat.card G : ℂ)⁻¹ := by
  obtain ⟨K, o, hK, ho, -, -, -⟩ := exists_dijkgraafWitten_simplexBoundary_eq G
  exact ⟨K, o, hK, ho, simplexBoundaryB.exists_subset_simplex hK _,
    fun α hα => dijkgraafWittenInvariant_of_simplexBoundary K hK _ o ho α hα⟩

/-- The invariant as a sum over principal bundles: for a finite group `G` and a `3`-cocycle `α`,
on an oriented triangulation in which every triangle lies on a tetrahedron, the invariant is the
partition function of the gauge theory twisted by `α`, the sum over the isomorphism classes of
principal `G`-bundles `P` of the phase of `P` on the fundamental class of the triangulation
divided by the number of automorphisms of `P`. -/
theorem dijkgraafWittenInvariant_eq_twistedPartitionFunction (T : TriangulationB X)
    (o : T.Orientation 3) (hT : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1)
    (α : G → G → G → Circle) (hα : groupCohomology.IsMulCocycle₃B α) :
    T.dijkgraafWittenInvariant o α =
      FiniteGauge.twistedPartitionFunction (fun g : Fin 3 → G => α (g 0) (g 1) (g 2))
        hα.isMulCocycleOf o := by
  rw [dijkgraafWittenInvariant.eq_dijkgraafWitten hT]
  exact dijkgraafWitten_eq_twistedPartitionFunction_of_finite T o α hα

/-- The invariant depends only on the cohomology class of the cocycle: multiplying a `3`-cocycle
`α` by the coboundary of a function `β` of two group elements does not change it. -/
theorem dijkgraafWittenInvariant_mul_coboundary (T : TriangulationB X) (o : T.Orientation 3)
    (hT : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1) (α : G → G → G → Circle)
    (hα : ∀ g₁ g₂ g₃ g₄ : G,
      α (g₁ * g₂) g₃ g₄ * α g₁ g₂ (g₃ * g₄) = α g₁ g₂ g₃ * α g₁ (g₂ * g₃) g₄ * α g₂ g₃ g₄)
    (β : G → G → Circle) :
    T.dijkgraafWittenInvariant o
        (fun a b c => α a b c * (β b c * (β (a * b) c)⁻¹ * β a (b * c) * (β a b)⁻¹)) =
      T.dijkgraafWittenInvariant o α := by
  rw [dijkgraafWittenInvariant.eq_dijkgraafWitten hT,
    dijkgraafWittenInvariant.eq_dijkgraafWitten hT]
  exact dijkgraafWitten_mul_coboundary T o α hα β

/-- For the trivial cocycle the invariant counts the homomorphisms from the fundamental group:
on a triangulated connected `3`-manifold `M` with a base point `x` and a finite group `G` it is
`#Hom(π₁(M, x), G) / |G|`. -/
theorem dijkgraafWittenInvariant_one_eq_card_monoidHom_div_card [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (T : TriangulationB X) (o : T.Orientation 3)
    (hT : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1) (x : X) :
    T.dijkgraafWittenInvariant o (fun _ _ _ : G => (1 : Circle)) =
      (Nat.card (FundamentalGroup X x →* G) : ℂ) / (Nat.card G : ℂ) := by
  rw [dijkgraafWittenInvariant.eq_dijkgraafWitten hT]
  exact dijkgraafWitten_one_eq_card_monoidHom_div_card T o x

/-- On the triangulated lens space `L(3, 1)` with `12` vertices and `54` tetrahedra the invariant
of the cyclic group of order three for the trivial cocycle is `1`: three homomorphisms from the
fundamental group, divided by the order of the group. -/
theorem dijkgraafWittenInvariant_lensThreeOne_one :
    LensThreeOne.triangulation.dijkgraafWittenInvariant LensThreeOne.orientation
      (fun _ _ _ : Multiplicative (ZMod 3) => (1 : Circle)) = 1 := by
  rw [dijkgraafWittenInvariant.eq_dijkgraafWitten
    (ofFacets.exists_subset_simplex LensThreeOne.facet_strictMono)]
  exact dijkgraafWitten_lensThreeOne_one

/-- On the triangulated lens space `L(3, 1)` the invariant of the generating `3`-cocycle of the
cyclic group of order three is `i / √3`, the Gauss sum `(1 + 2 * exp (2 * π * i / 3)) / 3`: the
twist gives a value that is not real. -/
theorem dijkgraafWittenInvariant_lensThreeOne :
    LensThreeOne.triangulation.dijkgraafWittenInvariant LensThreeOne.orientation
      LensThreeOne.cocycle = Complex.I / (Real.sqrt 3 : ℝ) := by
  rw [dijkgraafWittenInvariant.eq_dijkgraafWitten
    (ofFacets.exists_subset_simplex LensThreeOne.facet_strictMono)]
  exact dijkgraafWitten_lensThreeOne

end Pure

section ClosedManifold

universe v

open AlgebraicTopology
open scoped Manifold

variable {G : Type v} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M]

/-- **The invariant does not depend on the triangulation.**  For a finite group and a
`3`-cocycle, two oriented triangulations of a closed manifold, with any numbers and orders of
vertices, in which every triangle lies on a tetrahedron and whose chains `∑ sign Δ • Δ` are
fundamental cycles of the manifold for the same orientation, have the same invariant. -/
theorem dijkgraafWittenInvariant_eq_of_isFundamentalCycle (oM : Manifold.Orientation I M)
    (T T' : TriangulationB M) (o : T.Orientation 3) (o' : T'.Orientation 3)
    (hT : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1)
    (hT' : ∀ t : T'.Simplex 2, ∃ s : T'.Simplex 3, t.1 ⊆ s.1)
    (h : Manifold.IsFundamentalCycle oM
      (∑ s : T.Simplex 3, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)))
    (h' : Manifold.IsFundamentalCycle oM
      (∑ s : T'.Simplex 3, Finsupp.single s.toSSet ((o'.sign s : ℤˣ) : ℤ)))
    (α : G → G → G → Circle)
    (hα : ∀ g₁ g₂ g₃ g₄ : G,
      α (g₁ * g₂) g₃ g₄ * α g₁ g₂ (g₃ * g₄) = α g₁ g₂ g₃ * α g₁ (g₂ * g₃) g₄ * α g₂ g₃ g₄) :
    T.dijkgraafWittenInvariant o α = T'.dijkgraafWittenInvariant o' α := by
  rw [dijkgraafWittenInvariant.eq_dijkgraafWitten hT,
    dijkgraafWittenInvariant.eq_dijkgraafWitten hT']
  exact dijkgraafWitten_eq_of_isFundamentalCycle oM T T' o o' h h' α hα

/-- **The `3`-sphere.**  The unit sphere of `ℝ⁴` with its standard orientation has an oriented
triangulation in which every triangle lies on a tetrahedron and whose chain is a fundamental
cycle, and the invariant of every oriented triangulation of the sphere in which every triangle
lies on a tetrahedron, for a finite group `G` and a `3`-cocycle, is `1 / |G|`. -/
theorem dijkgraafWittenInvariant_sphere :
    (∃ (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (o : T.Orientation 3), (∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1) ∧
        Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3)
          (∑ s : T.Simplex 3, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ))) ∧
      ∀ (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (o : T.Orientation 3), (∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1) →
        ∀ α : G → G → G → Circle,
        (∀ g₁ g₂ g₃ g₄ : G,
          α (g₁ * g₂) g₃ g₄ * α g₁ g₂ (g₃ * g₄) =
            α g₁ g₂ g₃ * α g₁ (g₂ * g₃) g₄ * α g₂ g₃ g₄) →
        T.dijkgraafWittenInvariant o α = (Nat.card G : ℂ)⁻¹ := by
  refine ⟨⟨Manifold.sphereTriangulation 3, Manifold.sphereTriangulationOrientation 3,
    Manifold.sphereTriangulation_exists_subset_simplex,
    Manifold.isFundamentalCycle_sphereTriangulation 3⟩, fun T o hT α hα => ?_⟩
  rw [dijkgraafWittenInvariant.eq_dijkgraafWitten hT]
  exact (dijkgraafWitten_sphere (G := G)).2 T o α hα

end ClosedManifold

end TriangulationB
