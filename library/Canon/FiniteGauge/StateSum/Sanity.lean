/-
Tests for flat colourings and the Dijkgraaf–Witten state sum.
-/
import Canon.FiniteGauge.Action.Sanity
import Canon.FiniteGauge.StateSum
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.FiniteGauge.LensSpace
import Canon.Lemmas.FiniteGauge.LensStateSum
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.StateSum
import Canon.Lemmas.FiniteGauge.StateSumWeight
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.FundamentalCycleClass
import Canon.Lemmas.Triangulation.SimplexBoundaryColouring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp

/-!
# Tests for flat colourings and the Dijkgraaf–Witten state sum

On an arbitrary triangulation:

* the colouring by the identity is flat, a gauge transformation of a flat colouring is flat, and a
  constant colouring other than the identity is not flat as soon as there is a triangle;
* for a finite group the state sum is a finite sum of finite products; for the function `1` it
  counts the flat colourings; the opposite orientation gives the complex conjugate; for an
  infinite group and a non-empty triangulation the value is `0`.

On the boundary of a triangle, a triangulated circle:

* every assignment of group elements to the three edges is a flat colouring, and it is a pure
  gauge exactly when its holonomy `g₀₁ * g₁₂ * g₀₂⁻¹` is trivial; so for a non-trivial group
  there are flat colourings that are not pure gauges;
* the state sum of a finite group is `1` for every function `ω`.

On a filled triangle, a triangulated disc:

* the state sum is `1 / |G|` for every function `ω`: there is no tetrahedron, and the flat
  colourings are given by the colours of two edges.

On the boundary of the `4`-simplex, a triangulated `3`-sphere with five vertices and five
tetrahedra:

* the flat colourings are the pure gauges, one for each potential that is `1` at the vertex `0`,
  so there are `|G| ^ 4` of them;
* every flat colouring has weight `1` for a `3`-cocycle, and the state sum is `1 / |G|`;
* for the constant function `c` the state sum is `c / |G|`: three tetrahedra are positive and
  two are negative.

Through the classification of principal bundles by flat colourings:

* for a finite group and a `3`-cocycle the state sum is the sum over the isomorphism classes of
  principal bundles of the phase of the bundle on the fundamental class divided by the number of
  its automorphisms; so it is the same for two oriented triangulations of a space with the same
  fundamental class, and for cohomologous cocycles, and the state sum of a disjoint union is the
  product of the state sums;
* for the trivial cocycle the state sum of a triangulated connected `3`-manifold `M` is
  `#Hom(π₁(M), G) / |G|`, and the flat colourings are `|G| ^ (v - 1)` times as many as the
  homomorphisms;
* on a triangulated lens space `L(3, 1)` with `12` vertices the cyclic group of order three has
  `3 ^ 12` flat colourings, the state sum of the trivial cocycle is `1`, the state sum of the
  generating `3`-cocycle is `i / √3`, and the state sum of the disjoint union with the mirror
  image is `1 / 3`.

On a closed oriented `3`-manifold:

* for a finite group and a `3`-cocycle the state sum does not depend on the triangulation: it is
  the same for all oriented triangulations whose chains `∑ sign Δ • Δ` are fundamental cycles of
  the manifold, an invariant of the oriented manifold;
* on the sphere `S³` it is `1 / |G|`.
-/

namespace TriangulationB

section Generic

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- Giving the identity to every edge is a flat colouring. -/
theorem FlatColouring.exists_forall_apply_eq_one (T : TriangulationB X) (G : Type*) [Group G] :
    ∃ g : T.FlatColouring G, ∀ t : T.Simplex 1, g t = 1 :=
  ⟨⟨fun _ => 1, fun _ => mul_one 1⟩, fun _ => rfl⟩

/-- A gauge transformation of a flat colouring is flat: for group elements `φ a` at the
vertices, replacing the colour `g_ab` of every edge `a < b` by `φ a⁻¹ * g_ab * φ b` gives a flat
colouring again. -/
theorem FlatColouring.exists_forall_apply_eq_inv_mul_mul {T : TriangulationB X}
    (g : T.FlatColouring G) (φ : Fin T.numVertices → G) :
    ∃ g' : T.FlatColouring G, ∀ t : T.Simplex 1,
      g' t = (φ (t.vertex 0))⁻¹ * g t * φ (t.vertex 1) := by
  refine ⟨⟨fun t => (φ (t.vertex 0))⁻¹ * g t * φ (t.vertex 1), fun s => ?_⟩, fun _ => rfl⟩
  beta_reduce
  rw [(s.vertex_edge 0 1 (by decide)).1, (s.vertex_edge 0 1 (by decide)).2,
    (s.vertex_edge 1 2 (by decide)).1, (s.vertex_edge 1 2 (by decide)).2,
    (s.vertex_edge 0 2 (by decide)).1, (s.vertex_edge 0 2 (by decide)).2, ← g.flat s]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- The pure gauges are flat: every potential `φ` on the vertices gives the flat colouring
`g_ab = φ a⁻¹ * φ b`. -/
theorem FlatColouring.exists_forall_apply_eq_inv_mul (T : TriangulationB X)
    (φ : Fin T.numVertices → G) :
    ∃ g : T.FlatColouring G, ∀ t : T.Simplex 1, g t = (φ (t.vertex 0))⁻¹ * φ (t.vertex 1) := by
  obtain ⟨g₀, h₀⟩ := FlatColouring.exists_forall_apply_eq_one T G
  obtain ⟨g, hg⟩ := g₀.exists_forall_apply_eq_inv_mul_mul φ
  exact ⟨g, fun t => by rw [hg, h₀, mul_one]⟩

/-- On a triangulation with a triangle, a flat colouring that gives the same element `c` to
every edge has `c = 1`: a constant colouring other than the identity is not flat. -/
theorem FlatColouring.eq_one_of_forall_apply_eq {T : TriangulationB X} (s : T.Simplex 2)
    (g : T.FlatColouring G) (c : G) (h : ∀ t : T.Simplex 1, g t = c) : c = 1 := by
  have hs := g.flat s
  rw [h, h, h] at hs
  exact mul_left_cancel (hs.trans (mul_one c).symm)

/-- A flat colouring is determined by the colours of the edges. -/
theorem FlatColouring.eq_of_forall_apply_eq {T : TriangulationB X} {g g' : T.FlatColouring G}
    (h : ∀ t : T.Simplex 1, g t = g' t) : g = g' := by
  cases g
  cases g'
  congr
  exact funext h

/-- A triangulation has finitely many flat colourings by a finite group. -/
theorem FlatColouring.finite (T : TriangulationB X) (G : Type*) [Group G] [Finite G] :
    Finite (T.FlatColouring G) :=
  Finite.of_injective (fun g : T.FlatColouring G => g.1) fun _ _ h =>
    FlatColouring.eq_of_forall_apply_eq (congrFun h)

/-- The sum of a constant over a type is the constant times the number of elements. -/
theorem finsum_const_eq_natCard_mul (α : Type*) (z : ℂ) : ∑ᶠ _ : α, z = (Nat.card α : ℂ) * z := by
  rcases finite_or_infinite α with hα | hα
  · have := Fintype.ofFinite α
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, zero_mul]
    rcases eq_or_ne z 0 with rfl | hz
    · exact finsum_zero
    · refine finsum_of_infinite_support ?_
      rw [Function.support_const hz]
      exact Set.infinite_univ

/-- For a finite group the state sum is the finite sum over the flat colourings of the finite
products of the weights of the tetrahedra, divided by `|G| ^ v`. -/
theorem dijkgraafWitten_eq_sum_prod (T : TriangulationB X) (o : T.Orientation 3) [Fintype G]
    [Fintype (T.FlatColouring G)] (ω : G → G → G → Circle) :
    T.dijkgraafWitten o ω = ((Fintype.card G : ℂ)⁻¹) ^ T.numVertices *
      ∑ g : T.FlatColouring G, ∏ s : T.Simplex 3,
        (ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide)))
          (g (s.edge 2 3 (by decide))) : ℂ) ^ ((o.sign s : ℤˣ) : ℤ) := by
  rw [dijkgraafWitten, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [finprod_eq_prod_of_fintype]
  exact (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun s _ => Circle.coe_zpow _ _)

/-- For the function that is constantly `1` the state sum counts the flat colourings: it is
their number divided by `|G| ^ v`. -/
theorem dijkgraafWitten_const_one (T : TriangulationB X) (o : T.Orientation 3) (G : Type*)
    [Group G] :
    T.dijkgraafWitten o (fun _ _ _ : G => (1 : Circle)) =
      ((Nat.card G : ℂ)⁻¹) ^ T.numVertices * (Nat.card (T.FlatColouring G) : ℂ) := by
  rw [dijkgraafWitten]
  simp only [one_zpow, finprod_one, Circle.coe_one]
  rw [finsum_const_eq_natCard_mul, mul_one]

/-- Reversing the orientation replaces the state sum by its complex conjugate: the opposite
orientation gives the opposite sign to every tetrahedron. -/
theorem dijkgraafWitten_neg (T : TriangulationB X) (o : T.Orientation 3)
    (ω : G → G → G → Circle) :
    T.dijkgraafWitten o.neg ω = (starRingEnd ℂ) (T.dijkgraafWitten o ω) := by
  rw [dijkgraafWitten, dijkgraafWitten, map_mul, map_pow, map_inv₀, Complex.conj_natCast]
  congr 1
  have hinj : Function.Injective ((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →+ ℂ) :=
    (starRingEnd ℂ).injective
  refine Eq.trans ?_ (AddMonoidHom.map_finsum_of_injective _ hinj _).symm
  refine finsum_congr fun g => ?_
  change _ = (starRingEnd ℂ) _
  rw [← Circle.coe_inv_eq_conj, ← finprod_inv_distrib]
  refine congrArg _ (finprod_congr fun s => ?_)
  rw [Orientation.neg_sign, Units.val_neg, zpow_neg]

/-- For an infinite group the state sum of a triangulation with at least one vertex is `0`. -/
theorem dijkgraafWitten_eq_zero_of_infinite (T : TriangulationB X) (o : T.Orientation 3)
    [Infinite G] (hT : 0 < T.numVertices) (ω : G → G → G → Circle) :
    T.dijkgraafWitten o ω = 0 := by
  rw [dijkgraafWitten, Nat.card_eq_zero_of_infinite, Nat.cast_zero, inv_zero,
    zero_pow (Nat.pos_iff_ne_zero.mp hT), zero_mul]

end Generic

section HollowTriangle

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- On the boundary of a triangle, a triangulated circle with three edges and no triangle, every
assignment of group elements to the edges is a flat colouring. -/
theorem FlatColouring.exists_forall_apply_eq_of_hollowTriangle
    (K : AbstractSimplicialComplex (Fin 3))
    (hK : ∀ s : Finset (Fin 3), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) (c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G) :
    ∃ g : (TriangulationB.ofHomeomorph K e).FlatColouring G, ∀ t, g t = c t := by
  refine ⟨⟨c, fun s => absurd ?_ ((hK s.1).1 s.2.1).2⟩, fun _ => rfl⟩
  exact Finset.eq_univ_of_card s.1 (s.2.2.trans (Fintype.card_fin 3).symm)

/-- The holonomy of a flat colouring around a triangle: on a triangulation with the three
vertices `0, 1, 2` and the three edges between them, a flat colouring `g` is a pure gauge,
`g_ab = φ a⁻¹ * φ b` for a potential `φ` on the vertices, exactly when `g₀₁ * g₁₂ = g₀₂`. -/
theorem FlatColouring.exists_potential_iff_of_hollowTriangle
    (K : AbstractSimplicialComplex (Fin 3)) (e : K.stdRealization ≃ₜ X)
    (g : (TriangulationB.ofHomeomorph K e).FlatColouring G)
    (e₀₁ e₁₂ e₀₂ : (TriangulationB.ofHomeomorph K e).Simplex 1) (h₀₁ : e₀₁.1 = {0, 1})
    (h₁₂ : e₁₂.1 = {1, 2}) (h₀₂ : e₀₂.1 = {0, 2}) :
    (∃ φ : Fin 3 → G, ∀ t : (TriangulationB.ofHomeomorph K e).Simplex 1,
      g t = (φ (t.vertex 0))⁻¹ * φ (t.vertex 1)) ↔ g e₀₁ * g e₁₂ = g e₀₂ := by
  have hv : ∀ (t : (TriangulationB.ofHomeomorph K e).Simplex 1) (a b : Fin 3), a < b →
      t.1 = {a, b} → t.vertex 0 = a ∧ t.vertex 1 = b := by
    intro t a b hab ht
    have hmono : StrictMono ![a, b] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact hab | exact absurd hij (by decide)
    have hmem : ∀ i, ![a, b] i ∈ t.1 := by
      intro i
      rw [ht]
      fin_cases i <;> simp
    exact ⟨t.vertex_eq_of_strictMono _ hmono hmem 0, t.vertex_eq_of_strictMono _ hmono hmem 1⟩
  have h01 := hv e₀₁ 0 1 (by decide) h₀₁
  have h12 := hv e₁₂ 1 2 (by decide) h₁₂
  have h02 := hv e₀₂ 0 2 (by decide) h₀₂
  constructor
  · rintro ⟨φ, hφ⟩
    rw [hφ e₀₁, hφ e₁₂, hφ e₀₂, h01.1, h01.2, h12.1, h12.2, h02.1, h02.2, mul_assoc,
      mul_inv_cancel_left]
  · intro hol
    refine ⟨![1, g e₀₁, g e₀₂], fun t => ?_⟩
    have hcases : ∀ s : Finset (Fin 3), s.card = 2 → s = {0, 1} ∨ s = {1, 2} ∨ s = {0, 2} := by
      decide
    rcases hcases t.1 t.2.2 with ht | ht | ht
    · obtain rfl : t = e₀₁ := Subtype.ext (ht.trans h₀₁.symm)
      rw [h01.1, h01.2]
      simp
    · obtain rfl : t = e₁₂ := Subtype.ext (ht.trans h₁₂.symm)
      rw [h12.1, h12.2, ← hol]
      simp
    · obtain rfl : t = e₀₂ := Subtype.ext (ht.trans h₀₂.symm)
      rw [h02.1, h02.2]
      simp

/-- A flat colouring with non-trivial holonomy: on the boundary of a triangle, for every
element `x ≠ 1` of the group there is a flat colouring that is not a pure gauge, the one that
gives `x` to the edge `01` and `1` to the edges `12` and `02`. -/
theorem FlatColouring.exists_not_exists_potential_of_hollowTriangle
    (K : AbstractSimplicialComplex (Fin 3))
    (hK : ∀ s : Finset (Fin 3), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) (x : G) (hx : x ≠ 1) :
    ∃ g : (TriangulationB.ofHomeomorph K e).FlatColouring G,
      ¬ ∃ φ : Fin 3 → G, ∀ t : (TriangulationB.ofHomeomorph K e).Simplex 1,
        g t = (φ (t.vertex 0))⁻¹ * φ (t.vertex 1) := by
  classical
  obtain ⟨g, hg⟩ := FlatColouring.exists_forall_apply_eq_of_hollowTriangle K hK e
    (fun t : (TriangulationB.ofHomeomorph K e).Simplex 1 => if t.1 = {0, 1} then x else 1)
  have hf : ∀ s : Finset (Fin 3), s.card = 2 → s ∈ K.faces := fun s hs =>
    (hK s).2 ⟨Finset.card_pos.1 (by rw [hs]; exact Nat.succ_pos 1), fun h => by
      rw [h, Finset.card_univ, Fintype.card_fin] at hs
      exact absurd hs (by decide)⟩
  have c01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have c12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have c02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have n12 : ¬ ({1, 2} : Finset (Fin 3)) = {0, 1} := by decide
  have n02 : ¬ ({0, 2} : Finset (Fin 3)) = {0, 1} := by decide
  refine ⟨g, fun h => hx ?_⟩
  have hol := (FlatColouring.exists_potential_iff_of_hollowTriangle K e g
    ⟨{0, 1}, hf _ c01, c01⟩ ⟨{1, 2}, hf _ c12, c12⟩ ⟨{0, 2}, hf _ c02, c02⟩ rfl rfl rfl).1 h
  rw [hg, hg, hg, if_pos rfl, if_neg n12, if_neg n02, mul_one] at hol
  exact hol

/-- On the boundary of a triangle, a triangulated circle with three vertices, three edges, no
triangle and no tetrahedron, the state sum of a finite group is `1` for every function `ω`: all
the `|G| ^ 3` assignments of group elements to the edges are flat colourings, and each has the
weight `1`. -/
theorem dijkgraafWitten_of_hollowTriangle (K : AbstractSimplicialComplex (Fin 3))
    (hK : ∀ s : Finset (Fin 3), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ)
    (e : K.stdRealization ≃ₜ X) (o : (TriangulationB.ofHomeomorph K e).Orientation 3) [Finite G]
    (ω : G → G → G → Circle) :
    (TriangulationB.ofHomeomorph K e).dijkgraafWitten o ω = 1 := by
  have h3 : IsEmpty ((TriangulationB.ofHomeomorph K e).Simplex 3) :=
    ⟨fun s => absurd (s.2.2 ▸ (Finset.card_le_univ s.1).trans_eq (Fintype.card_fin 3))
      (by decide)⟩
  have hcard1 : Nat.card ((TriangulationB.ofHomeomorph K e).Simplex 1) = 3 := by
    let ψ : (TriangulationB.ofHomeomorph K e).Simplex 1 ≃ {s : Finset (Fin 3) // s.card = 2} :=
      ⟨fun t => ⟨t.1, t.2.2⟩, fun s => ⟨s.1, (hK s.1).2 ⟨Finset.card_pos.1 (by
        rw [s.2]
        exact Nat.succ_pos 1), fun h => by
        have h2 := s.2
        rw [h, Finset.card_univ, Fintype.card_fin] at h2
        exact absurd h2 (by decide)⟩, s.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr ψ, Nat.card_eq_fintype_card]
    decide
  have hcard : Nat.card ((TriangulationB.ofHomeomorph K e).FlatColouring G) = Nat.card G ^ 3 := by
    obtain ⟨φ, -⟩ : ∃ φ : (TriangulationB.ofHomeomorph K e).FlatColouring G ≃
        ((TriangulationB.ofHomeomorph K e).Simplex 1 → G), True :=
      ⟨⟨fun g t => g t, fun c =>
        (FlatColouring.exists_forall_apply_eq_of_hollowTriangle K hK e c).choose,
        fun g => FlatColouring.eq_of_forall_apply_eq
          (FlatColouring.exists_forall_apply_eq_of_hollowTriangle K hK e _).choose_spec,
        fun c => funext
          (FlatColouring.exists_forall_apply_eq_of_hollowTriangle K hK e c).choose_spec⟩,
        trivial⟩
    rw [Nat.card_congr φ, Nat.card_fun, hcard1]
  rw [dijkgraafWitten]
  simp only [finprod_of_isEmpty, Circle.coe_one]
  rw [finsum_const_eq_natCard_mul, mul_one, hcard]
  change ((Nat.card G : ℂ)⁻¹) ^ 3 * _ = _
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  push_cast
  field_simp

/-- The boundary of a triangle exists as a triangulation of its realisation, a triangulated
circle.  For every element `x ≠ 1` of a finite group it carries a flat colouring that is not a
pure gauge, and its state sum is `1` for every function `ω`; counting the pure gauges alone
would give `1 / |G|`. -/
theorem exists_dijkgraafWitten_hollowTriangle_eq (G : Type*) [Group G] [Finite G] :
    ∃ K : AbstractSimplicialComplex (Fin 3),
      (∀ s : Finset (Fin 3), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) ∧
      (∀ x : G, x ≠ 1 →
        ∃ g : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).FlatColouring G,
          ¬ ∃ φ : Fin 3 → G,
            ∀ t : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).Simplex 1,
              g t = (φ (t.vertex 0))⁻¹ * φ (t.vertex 1)) ∧
      ∀ (o : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).Orientation 3)
        (ω : G → G → G → Circle),
        (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).dijkgraafWitten o ω =
          1 :=
  ⟨AbstractSimplicialComplex.simplexBoundaryB 1, fun _ => Iff.rfl,
    fun x hx =>
      FlatColouring.exists_not_exists_potential_of_hollowTriangle _ (fun _ => Iff.rfl) _ x hx,
    fun o ω => dijkgraafWitten_of_hollowTriangle _ (fun _ => Iff.rfl) _ o ω⟩

end HollowTriangle

section FilledTriangle

variable {X : Type*} [TopologicalSpace X]

/-- On a filled triangle, a triangulated disc with three vertices, three edges, one triangle and
no tetrahedron, the state sum is `1 / |G|` for every function `ω`: the flat colourings are given
by the colours of the edges `01` and `12`, and each has the weight `1`. -/
theorem dijkgraafWitten_of_filledTriangle (K : AbstractSimplicialComplex (Fin 3))
    (hK : ∀ s : Finset (Fin 3), s ∈ K.faces ↔ s.Nonempty) (e : K.stdRealization ≃ₜ X)
    (o : (TriangulationB.ofHomeomorph K e).Orientation 3) (G : Type*) [Group G]
    (ω : G → G → G → Circle) :
    (TriangulationB.ofHomeomorph K e).dijkgraafWitten o ω = (Nat.card G : ℂ)⁻¹ := by
  have := filledTriangle.isEmpty_simplex_three (K := K) e
  have hcard : Nat.card ((TriangulationB.ofHomeomorph K e).FlatColouring G) = Nat.card G ^ 2 := by
    let φ : (TriangulationB.ofHomeomorph K e).FlatColouring G ≃
        {c : (TriangulationB.ofHomeomorph K e).Simplex 1 → G //
          ∀ s : (TriangulationB.ofHomeomorph K e).Simplex 2,
            c (s.edge 0 1 (by decide)) * c (s.edge 1 2 (by decide)) =
              c (s.edge 0 2 (by decide))} :=
      ⟨fun g => ⟨fun t => g t, fun s => g.flat s⟩, fun c => ⟨c.1, c.2⟩, fun _ => rfl,
        fun _ => rfl⟩
    rw [Nat.card_congr (φ.trans (filledTriangle.flatEquiv hK e)), Nat.card_prod, sq]
  rw [dijkgraafWitten]
  simp only [finprod_of_isEmpty, Circle.coe_one]
  rw [finsum_const_eq_natCard_mul, mul_one, hcard]
  change ((Nat.card G : ℂ)⁻¹) ^ 3 * _ = _
  push_cast
  rcases eq_or_ne (Nat.card G : ℂ) 0 with h | h
  · rw [h]
    simp
  · field_simp

end FilledTriangle

section SimplexBoundary

open simplexBoundaryB

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- The complex `K` on the five vertices `0, …, 4` is the boundary of the `4`-simplex: its faces
are the nonempty proper sets of vertices. -/
abbrev IsFourSimplexBoundary (K : AbstractSimplicialComplex (Fin 5)) : Prop :=
  ∀ s : Finset (Fin 5), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ

/-- On the boundary of the `4`-simplex every flat colouring is a pure gauge, for exactly one
potential `φ` on the five vertices with `φ 0 = 1`: the colour of the edge `a < b` is
`φ a⁻¹ * φ b`. -/
theorem FlatColouring.existsUnique_potential_of_simplexBoundary
    (K : AbstractSimplicialComplex (Fin 5))
    (hK : IsFourSimplexBoundary K)
    (e : K.stdRealization ≃ₜ X) (g : (TriangulationB.ofHomeomorph K e).FlatColouring G) :
    ∃! φ : Fin 5 → G, φ 0 = 1 ∧ ∀ t : (TriangulationB.ofHomeomorph K e).Simplex 1,
      g t = (φ (t.vertex 0))⁻¹ * φ (t.vertex 1) := by
  refine ⟨edgeVal hK e g.1 0, ⟨edgeVal_self hK e g.1 0, fun t => ?_⟩, ?_⟩
  · rw [apply_eq_edgeVal hK e g.1 t,
      edgeVal_eq_inv_mul hK e g.1 g.flat (t.vertex.strictMono (by decide))]
  · rintro φ ⟨h0, hφ⟩
    funext b
    rcases eq_or_lt_of_le (Fin.zero_le b) with hb | hb
    · rw [← hb, h0]
      exact (edgeVal_self hK e g.1 0).symm
    · have h := hφ (edgeOf hK e 0 b hb)
      rw [(vertex_edgeOf hK e 0 b hb).1, (vertex_edgeOf hK e 0 b hb).2, h0, inv_one,
        one_mul] at h
      rw [← h]
      exact (edgeVal_of_lt hK e g.1 hb).symm

/-- The boundary of the `4`-simplex has `|G| ^ 4` flat colourings, one for each choice of the
colours of the four edges at the vertex `0`. -/
theorem FlatColouring.natCard_of_simplexBoundary (K : AbstractSimplicialComplex (Fin 5))
    (hK : IsFourSimplexBoundary K)
    (e : K.stdRealization ≃ₜ X) (G : Type*) [Group G] :
    Nat.card ((TriangulationB.ofHomeomorph K e).FlatColouring G) = Nat.card G ^ 4 := by
  exact (Nat.card_congr (flatEquiv hK e)).trans (by rw [Nat.card_fun, Nat.card_fin])

/-- The weight of a flat colouring `g` of the boundary of the `4`-simplex, oriented so that the
tetrahedron omitting the vertex `a` has the sign `(-1) ^ a`: with `g₁, g₂, g₃, g₄` the colours
of the edges `01, 12, 23, 34`, it is
`ω (g₂, g₃, g₄) * ω (g₁ g₂, g₃, g₄)⁻¹ * ω (g₁, g₂ g₃, g₄) * ω (g₁, g₂, g₃ g₄)⁻¹ * ω (g₁, g₂, g₃)`,
the value of the coboundary of `ω` at `(g₁, g₂, g₃, g₄)`. -/
theorem FlatColouring.finprod_zpow_sign_of_simplexBoundary
    (K : AbstractSimplicialComplex (Fin 5))
    (hK : IsFourSimplexBoundary K)
    (e : K.stdRealization ≃ₜ X) (o : (TriangulationB.ofHomeomorph K e).Orientation 3)
    (ho : ∀ (a : Fin 5) (s : (TriangulationB.ofHomeomorph K e).Simplex 3),
      a ∉ s.1 → o.sign s = (-1) ^ (a : ℕ))
    (ω : G → G → G → Circle) (g : (TriangulationB.ofHomeomorph K e).FlatColouring G)
    (e₁ e₂ e₃ e₄ : (TriangulationB.ofHomeomorph K e).Simplex 1) (h₁ : e₁.1 = {0, 1})
    (h₂ : e₂.1 = {1, 2}) (h₃ : e₃.1 = {2, 3}) (h₄ : e₄.1 = {3, 4}) :
    ∏ᶠ s : (TriangulationB.ofHomeomorph K e).Simplex 3,
      ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide)))
        (g (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) =
      ω (g e₂) (g e₃) (g e₄) * (ω (g e₁ * g e₂) (g e₃) (g e₄))⁻¹ * ω (g e₁) (g e₂ * g e₃) (g e₄) *
        (ω (g e₁) (g e₂) (g e₃ * g e₄))⁻¹ * ω (g e₁) (g e₂) (g e₃) := by
  obtain rfl : e₁ = edgeOf hK e 0 1 (by decide) := Subtype.ext h₁
  obtain rfl : e₂ = edgeOf hK e 1 2 (by decide) := Subtype.ext h₂
  obtain rfl : e₃ = edgeOf hK e 2 3 (by decide) := Subtype.ext h₃
  obtain rfl : e₄ = edgeOf hK e 3 4 (by decide) := Subtype.ext h₄
  have hsign : ∀ a : Fin 5, o.sign (facetOf hK e a) = (-1) ^ (a : ℕ) := fun a =>
    ho a _ (Finset.notMem_erase a Finset.univ)
  have hv : ∀ (a : Fin 5) (i j : Fin 4) (h : i < j),
      g ((facetOf hK e a).edge i j h) =
        edgeVal hK e g.1 (a.succAbove i) (a.succAbove j) := fun a i j h =>
    apply_edge_facetOf hK e g.1 a i j h
  have hg : ∀ (a b : Fin 5) (h : a < b), g (edgeOf hK e a b h) = edgeVal hK e g.1 a b :=
    fun a b h => (edgeVal_of_lt hK e g.1 h).symm
  have h0 : (((-1 : ℤˣ) ^ ((0 : Fin 5) : ℕ) : ℤˣ) : ℤ) = 1 := by decide
  have h1 : (((-1 : ℤˣ) ^ ((1 : Fin 5) : ℕ) : ℤˣ) : ℤ) = -1 := by decide
  have h2 : (((-1 : ℤˣ) ^ ((2 : Fin 5) : ℕ) : ℤˣ) : ℤ) = 1 := by decide
  have h3 : (((-1 : ℤˣ) ^ ((3 : Fin 5) : ℕ) : ℤˣ) : ℤ) = -1 := by decide
  have h4 : (((-1 : ℤˣ) ^ ((4 : Fin 5) : ℕ) : ℤˣ) : ℤ) = 1 := by decide
  rw [finprod_eq_prod_facetOf hK e, Fin.prod_univ_five]
  simp only [hsign, hv, hg, succAbove_eq_table, Matrix.cons_val, h0, h1, h2, h3, h4, zpow_one,
    zpow_neg]
  rw [← edgeVal_mul hK e g.1 g.flat (a := 0) (b := 1) (d := 2) (by decide) (by decide),
    ← edgeVal_mul hK e g.1 g.flat (a := 1) (b := 2) (d := 3) (by decide) (by decide),
    ← edgeVal_mul hK e g.1 g.flat (a := 2) (b := 3) (d := 4) (by decide) (by decide)]

/-- The state sum of the boundary of the `4`-simplex, a triangulated `3`-sphere, for a
`3`-cocycle `ω` of any group `G` is `1 / |G|`: every flat colouring has weight `1`, and there
are `|G| ^ 4` of them on `5` vertices. -/
theorem dijkgraafWitten_of_simplexBoundary (K : AbstractSimplicialComplex (Fin 5))
    (hK : IsFourSimplexBoundary K)
    (e : K.stdRealization ≃ₜ X) (o : (TriangulationB.ofHomeomorph K e).Orientation 3)
    (ho : ∀ (a : Fin 5) (s : (TriangulationB.ofHomeomorph K e).Simplex 3),
      a ∉ s.1 → o.sign s = (-1) ^ (a : ℕ))
    (ω : G → G → G → Circle)
    (hω : ∀ g₁ g₂ g₃ g₄ : G,
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄) :
    (TriangulationB.ofHomeomorph K e).dijkgraafWitten o ω = (Nat.card G : ℂ)⁻¹ := by
  have hW : ∀ g : (TriangulationB.ofHomeomorph K e).FlatColouring G,
      ∏ᶠ s : (TriangulationB.ofHomeomorph K e).Simplex 3,
        ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide)))
          (g (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) = 1 := by
    intro g
    rw [FlatColouring.finprod_zpow_sign_of_simplexBoundary K hK e o ho ω g
      (edgeOf hK e 0 1 (by decide)) (edgeOf hK e 1 2 (by decide)) (edgeOf hK e 2 3 (by decide))
      (edgeOf hK e 3 4 (by decide)) rfl rfl rfl rfl]
    generalize g (edgeOf hK e 0 1 (by decide)) = g₁
    generalize g (edgeOf hK e 1 2 (by decide)) = g₂
    generalize g (edgeOf hK e 2 3 (by decide)) = g₃
    generalize g (edgeOf hK e 3 4 (by decide)) = g₄
    have h := hω g₁ g₂ g₃ g₄
    have key : ω g₂ g₃ g₄ * (ω (g₁ * g₂) g₃ g₄)⁻¹ * ω g₁ (g₂ * g₃) g₄ *
        (ω g₁ g₂ (g₃ * g₄))⁻¹ * ω g₁ g₂ g₃ =
        ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄ *
          (ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄))⁻¹ := by
      rw [mul_inv]
      ac_rfl
    rw [key, ← h, mul_inv_cancel]
  rw [dijkgraafWitten]
  simp only [hW, Circle.coe_one]
  rw [finsum_const_eq_natCard_mul, mul_one, FlatColouring.natCard_of_simplexBoundary K hK e G]
  change ((Nat.card G : ℂ)⁻¹) ^ 5 * ((Nat.card G ^ 4 : ℕ) : ℂ) = _
  rw [Nat.cast_pow]
  rcases eq_or_ne (Nat.card G : ℂ) 0 with h | h
  · rw [h, inv_zero]
    norm_num
  · field_simp

/-- The state sum of the boundary of the `4`-simplex for the constant function `c` is `c / |G|`:
with the orientation in which the tetrahedron omitting the vertex `a` has the sign `(-1) ^ a`,
three tetrahedra contribute `c` and two contribute `c⁻¹` to the weight of each of the `|G| ^ 4`
flat colourings. -/
theorem dijkgraafWitten_const_of_simplexBoundary (K : AbstractSimplicialComplex (Fin 5))
    (hK : IsFourSimplexBoundary K)
    (e : K.stdRealization ≃ₜ X) (o : (TriangulationB.ofHomeomorph K e).Orientation 3)
    (ho : ∀ (a : Fin 5) (s : (TriangulationB.ofHomeomorph K e).Simplex 3),
      a ∉ s.1 → o.sign s = (-1) ^ (a : ℕ))
    (G : Type*) [Group G] (c : Circle) :
    (TriangulationB.ofHomeomorph K e).dijkgraafWitten o (fun _ _ _ : G => c) =
      (Nat.card G : ℂ)⁻¹ * c := by
  have hW : ∀ _ : (TriangulationB.ofHomeomorph K e).FlatColouring G,
      ∏ᶠ s : (TriangulationB.ofHomeomorph K e).Simplex 3, c ^ ((o.sign s : ℤˣ) : ℤ) = c := by
    intro g
    refine (FlatColouring.finprod_zpow_sign_of_simplexBoundary K hK e o ho (fun _ _ _ : G => c) g
      (edgeOf hK e 0 1 (by decide)) (edgeOf hK e 1 2 (by decide)) (edgeOf hK e 2 3 (by decide))
      (edgeOf hK e 3 4 (by decide)) rfl rfl rfl rfl).trans ?_
    rw [mul_inv_cancel, one_mul, mul_inv_cancel, one_mul]
  rw [dijkgraafWitten, finsum_congr fun g => congrArg (fun z : Circle => (z : ℂ)) (hW g),
    finsum_const_eq_natCard_mul, FlatColouring.natCard_of_simplexBoundary K hK e G]
  change ((Nat.card G : ℂ)⁻¹) ^ 5 * (((Nat.card G ^ 4 : ℕ) : ℂ) * (c : ℂ)) = _
  rw [Nat.cast_pow]
  rcases eq_or_ne (Nat.card G : ℂ) 0 with h | h
  · rw [h, inv_zero]
    norm_num
  · field_simp

/-- The boundary of the `4`-simplex exists as an oriented triangulation of its realisation: there
is a complex on five vertices whose faces are the nonempty proper sets of vertices, with an
orientation in which the tetrahedron omitting the vertex `a` has the sign `(-1) ^ a`.  Each of
its flat colourings is a pure gauge, there are `|G| ^ 4` of them, and its state sum for every
`3`-cocycle is `1 / |G|`. -/
theorem exists_dijkgraafWitten_simplexBoundary_eq (G : Type*) [Group G] :
    ∃ (K : AbstractSimplicialComplex (Fin 5))
      (o : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).Orientation 3),
      (∀ s : Finset (Fin 5), s ∈ K.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) ∧
      (∀ (a : Fin 5)
          (s : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).Simplex 3),
        a ∉ s.1 → o.sign s = (-1) ^ (a : ℕ)) ∧
      (∀ g : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).FlatColouring G,
        ∃ φ : Fin 5 → G,
          ∀ t : (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).Simplex 1,
            g t = (φ (t.vertex 0))⁻¹ * φ (t.vertex 1)) ∧
      Nat.card
          ((TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).FlatColouring G) =
        Nat.card G ^ 4 ∧
      ∀ ω : G → G → G → Circle,
        (∀ g₁ g₂ g₃ g₄ : G,
          ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
            ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄) →
        (TriangulationB.ofHomeomorph K (Homeomorph.refl K.stdRealization)).dijkgraafWitten o ω =
          (Nat.card G : ℂ)⁻¹ := by
  have hK : ∀ s : Finset (Fin 5), s ∈ (AbstractSimplicialComplex.simplexBoundaryB 3).faces ↔
      s.Nonempty ∧ s ≠ Finset.univ := fun _ => Iff.rfl
  have ho : ∀ (a : Fin 5)
      (s : (TriangulationB.ofHomeomorph (AbstractSimplicialComplex.simplexBoundaryB 3)
        (Homeomorph.refl _)).Simplex 3), a ∉ s.1 → (orientation 3).sign s = (-1) ^ (a : ℕ) := by
    intro a s hs
    rw [eq_facetOf_of_notMem hK (Homeomorph.refl _) hs]
    exact orientation_sign_facet a
  exact ⟨AbstractSimplicialComplex.simplexBoundaryB 3, orientation 3, hK, ho,
    fun g => (FlatColouring.existsUnique_potential_of_simplexBoundary _ hK _ g).exists.imp
      fun _ h => h.2,
    FlatColouring.natCard_of_simplexBoundary _ hK _ G,
    fun ω hω => dijkgraafWitten_of_simplexBoundary _ hK _ _ ho ω hω⟩

end SimplexBoundary

section Bundles

universe u v

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The state sum as a sum over principal bundles: for a finite group `G` and a `3`-cocycle `ω`,
the state sum of an oriented triangulation is the partition function of the gauge theory twisted
by `ω`, the sum over the isomorphism classes of principal `G`-bundles `P` of the phase of `P` on
the fundamental class of the triangulation divided by the number of automorphisms of `P`. -/
theorem dijkgraafWitten_eq_twistedPartitionFunction_of_finite [Finite G] (T : TriangulationB X)
    (o : T.Orientation 3) (ω : G → G → G → Circle) (hω : groupCohomology.IsMulCocycle₃B ω) :
    T.dijkgraafWitten o ω =
      FiniteGauge.twistedPartitionFunction (fun g : Fin 3 → G => ω (g 0) (g 1) (g 2))
        hω.isMulCocycleOf o :=
  FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ T o hω

/-- The state sum is a topological invariant: for a finite group and a `3`-cocycle, two
oriented triangulations of the same space, with any numbers and orders of vertices, that have
the same fundamental class have the same state sum. -/
theorem dijkgraafWitten_eq_of_fundamentalClass_eq [Finite G] (T T' : TriangulationB X)
    (o : T.Orientation 3) (o' : T'.Orientation 3) (ω : G → G → G → Circle)
    (hω : ∀ g₁ g₂ g₃ g₄ : G,
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (h : T.fundamentalClass o = T'.fundamentalClass o') :
    T.dijkgraafWitten o ω = T'.dijkgraafWitten o' ω := by
  rw [FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ T o hω,
    FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ T' o' hω]
  simp only [FiniteGauge.twistedPartitionFunction, FiniteGauge.PrincipalBundleB.action, h]

/-- The state sum depends only on the cohomology class of the cocycle: for a finite group,
multiplying a `3`-cocycle `ω` by the coboundary of a function `β` of two group elements does not
change the state sum. -/
theorem dijkgraafWitten_mul_coboundary [Finite G] (T : TriangulationB X) (o : T.Orientation 3)
    (ω : G → G → G → Circle)
    (hω : ∀ g₁ g₂ g₃ g₄ : G,
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (β : G → G → Circle) :
    T.dijkgraafWitten o
        (fun a b c => ω a b c * (β b c * (β (a * b) c)⁻¹ * β a (b * c) * (β a b)⁻¹)) =
      T.dijkgraafWitten o ω := by
  have hδ := FiniteGauge.PrincipalBundleB.isMulCocycle₃_coboundary β
  rw [FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ T o hω]
  refine FiniteGauge.dijkgraafWitten_eq_finsum_isoClass T o
    (ω := fun a b c => ω a b c * (β b c * (β (a * b) c)⁻¹ * β a (b * c) * (β a b)⁻¹))
    (groupCohomology.IsMulCocycle₃B.mul hω hδ) _ fun P => ?_
  have e := P.charClass_mul (groupCohomology.IsMulCocycle₃B.isMulCocycleOf hω) hδ.isMulCocycleOf
  rw [P.charClass_coboundary β, add_zero] at e
  exact congrArg (fun c => ((Additive.toMul (AlgebraicTopology.singularCohomologyB.kronecker ℤ X
    (Additive Circle) 3 c (T.fundamentalClass o)) : Circle) : ℂ) /
      (Nat.card (CategoryTheory.Aut P) : ℂ)) e.symm

/-- The state sum sees only the simplicial complex and the signs of the tetrahedra: moving an
oriented triangulation along a homeomorphism onto another space does not change it. -/
theorem dijkgraafWitten_mapHomeomorph {Y : Type u} [TopologicalSpace Y] (T : TriangulationB X)
    (o : T.Orientation 3) (e : X ≃ₜ Y) (ω : G → G → G → Circle) :
    (T.mapHomeomorph e).dijkgraafWitten (o.mapHomeomorph e) ω = T.dijkgraafWitten o ω :=
  rfl

/-- The state sum is multiplicative: for a finite group and a `3`-cocycle, the state sum of the
disjoint union of two oriented triangulations is the product of their state sums. -/
theorem dijkgraafWitten_sum [Finite G] {Y : Type u} [TopologicalSpace Y] (T : TriangulationB X)
    (o : T.Orientation 3) (T' : TriangulationB Y) (o' : T'.Orientation 3)
    (ω : G → G → G → Circle) (hω : groupCohomology.IsMulCocycle₃B ω) :
    (T.sum T').dijkgraafWitten (o.sum o') ω = T.dijkgraafWitten o ω * T'.dijkgraafWitten o' ω := by
  rw [FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ _ (o.sum o') hω,
    FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ T o hω,
    FiniteGauge.dijkgraafWitten_eq_twistedPartitionFunction_orientation₃ T' o' hω]
  exact FiniteGauge.twistedPartitionFunction_orientation_sum hω.isMulCocycleOf o o'

/-- The twist is seen on a lens space: on a triangulation of the lens space `L(3, 1)` with `12`
vertices and `54` tetrahedra, the state sum of the cyclic group of order three for the generating
`3`-cocycle differs from the state sum for the trivial cocycle, because one flat colouring has
the weight `exp (2 π i / 3)`. -/
theorem dijkgraafWitten_lensThreeOne_ne :
    LensThreeOne.triangulation.dijkgraafWitten LensThreeOne.orientation LensThreeOne.cocycle ≠
      LensThreeOne.triangulation.dijkgraafWitten LensThreeOne.orientation
        (fun _ _ _ : Multiplicative (ZMod 3) => (1 : Circle)) :=
  dijkgraafWitten_ne_dijkgraafWitten_one _ _ _ LensThreeOne.colouring
    (LensThreeOne.prod_cocycle_colouring.trans_ne LensThreeOne.toCircle_one_ne_one)

open FiniteGauge in
/-- For the trivial cocycle the state sum counts the homomorphisms from the fundamental group:
on a triangulated connected `3`-manifold `M` with a base point `x` and a finite group `G` it is
`#Hom(π₁(M, x), G) / |G|`. -/
theorem dijkgraafWitten_one_eq_card_monoidHom_div_card [Finite G] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (T : TriangulationB X) (o : T.Orientation 3)
    (x : X) :
    T.dijkgraafWitten o (fun _ _ _ : G => (1 : Circle)) =
      (Nat.card (FundamentalGroup X x →* G) : ℂ) / (Nat.card G : ℂ) := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hX : SemilocallySimplyConnected X :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) X
  have h : T.dijkgraafWitten o (1 : G → G → G → Circle) =
      twistedPartitionFunction (fun _ : Fin 3 → G => (1 : Circle))
        (groupCohomology.isMulCocycleOf_const_one 1 3) o :=
    dijkgraafWitten_eq_twistedPartitionFunction_of_finite T o
      (1 : G → G → G → Circle) groupCohomology.isMulCocycle₃_one
  rw [twistedPartitionFunction_one, partitionFunction_eq_card_div_card hX x] at h
  rw [show (fun _ _ _ : G => (1 : Circle)) = 1 from rfl, h]
  push_cast
  rfl

/-- The flat colourings of a triangulated connected `3`-manifold with `v` vertices by a finite
group `G` are `|G| ^ (v - 1)` times as many as the homomorphisms from the fundamental group to
`G`: `#colourings * |G| = |G| ^ v * #Hom(π₁(M, x), G)`. -/
theorem FlatColouring.natCard_mul_natCard [Finite G] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (T : TriangulationB X) (o : T.Orientation 3)
    (x : X) :
    Nat.card (T.FlatColouring G) * Nat.card G =
      Nat.card G ^ T.numVertices * Nat.card (FundamentalGroup X x →* G) := by
  have h := dijkgraafWitten_one_eq_card_monoidHom_div_card (G := G) T o x
  rw [dijkgraafWitten_const_one] at h
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h' : (Nat.card (T.FlatColouring G) : ℂ) * (Nat.card G : ℂ) =
      (Nat.card G : ℂ) ^ T.numVertices * (Nat.card (FundamentalGroup X x →* G) : ℂ) := by
    rw [inv_pow] at h
    field_simp at h
    linear_combination h
  exact_mod_cast h'

/-- The triangulated lens space `L(3, 1)` with twelve vertices has `3 ^ 12` flat colourings by
the cyclic group of order three. -/
theorem FlatColouring.natCard_lensThreeOne :
    Nat.card (LensThreeOne.triangulation.FlatColouring (Multiplicative (ZMod 3))) = 3 ^ 12 :=
  LensThreeOne.natCard_flatColouring

/-- On the triangulated lens space `L(3, 1)` the state sum of the cyclic group of order three
for the trivial cocycle is `1`: three homomorphisms from the fundamental group, divided by the
order of the group. -/
theorem dijkgraafWitten_lensThreeOne_one :
    LensThreeOne.triangulation.dijkgraafWitten LensThreeOne.orientation
      (fun _ _ _ : Multiplicative (ZMod 3) => (1 : Circle)) = 1 :=
  LensThreeOne.dijkgraafWitten_one

/-- On the triangulated lens space `L(3, 1)` the state sum of the generating `3`-cocycle of the
cyclic group of order three is `i / √3`, the Gauss sum `(1 + 2 * exp (2 * π * i / 3)) / 3`. -/
theorem dijkgraafWitten_lensThreeOne :
    LensThreeOne.triangulation.dijkgraafWitten LensThreeOne.orientation LensThreeOne.cocycle =
      Complex.I / (Real.sqrt 3 : ℝ) :=
  LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt

/-- The twist gives values that are not real: there are an oriented triangulation and a
`3`-cocycle of the cyclic group of order three for which the state sum is `i / √3`, while the
state sum of the trivial cocycle on the same triangulation is `1`. -/
theorem exists_dijkgraafWitten_eq_I_div_sqrt :
    ∃ (X : Type) (_ : TopologicalSpace X) (T : TriangulationB X) (o : T.Orientation 3)
      (ω : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Circle),
      groupCohomology.IsMulCocycle₃B ω ∧
      T.dijkgraafWitten o ω = Complex.I / (Real.sqrt 3 : ℝ) ∧
      T.dijkgraafWitten o (fun _ _ _ : Multiplicative (ZMod 3) => (1 : Circle)) = 1 :=
  ⟨_, _, LensThreeOne.triangulation, LensThreeOne.orientation, LensThreeOne.cocycle,
    LensThreeOne.isMulCocycle₃_cocycle, dijkgraafWitten_lensThreeOne,
    dijkgraafWitten_lensThreeOne_one⟩

/-- The disjoint union of the triangulated lens space `L(3, 1)` and of the same space with the
opposite orientation has the state sum `(i / √3) * (-i / √3) = 1 / 3` for the generating
`3`-cocycle of the cyclic group of order three. -/
theorem dijkgraafWitten_lensThreeOne_sum_neg :
    (LensThreeOne.triangulation.sum LensThreeOne.triangulation).dijkgraafWitten
      (LensThreeOne.orientation.sum LensThreeOne.orientation.neg) LensThreeOne.cocycle = 1 / 3 := by
  rw [dijkgraafWitten_sum _ _ _ _ _ LensThreeOne.isMulCocycle₃_cocycle, dijkgraafWitten_neg,
    dijkgraafWitten_lensThreeOne, map_div₀, Complex.conj_I, Complex.conj_ofReal,
    div_mul_div_comm, mul_neg, Complex.I_mul_I, neg_neg, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

end Bundles

section ClosedManifold

universe v

open AlgebraicTopology
open scoped Manifold

variable {G : Type v} [Group G] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M]

/-- **The state sum is an invariant of the closed oriented `3`-manifold.**  For a finite group
and a `3`-cocycle, two oriented triangulations of a closed manifold, with any numbers and orders
of vertices, whose chains `∑ sign Δ • Δ` are fundamental cycles of the manifold for the same
orientation have the same state sum. -/
theorem dijkgraafWitten_eq_of_isFundamentalCycle [Finite G] (oM : Manifold.Orientation I M)
    (T T' : TriangulationB M) (o : T.Orientation 3) (o' : T'.Orientation 3)
    (h : Manifold.IsFundamentalCycle oM
      (∑ s : T.Simplex 3, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ)))
    (h' : Manifold.IsFundamentalCycle oM
      (∑ s : T'.Simplex 3, Finsupp.single s.toSSet ((o'.sign s : ℤˣ) : ℤ)))
    (ω : G → G → G → Circle)
    (hω : ∀ g₁ g₂ g₃ g₄ : G,
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄) :
    T.dijkgraafWitten o ω = T'.dijkgraafWitten o' ω :=
  dijkgraafWitten_eq_of_fundamentalClass_eq T T' o o' ω hω
    (fundamentalClass_eq_of_isFundamentalCycle_singularChain h h')

/-- **The `3`-sphere.**  The unit sphere of `ℝ⁴` with its standard orientation has an oriented
triangulation whose chain is a fundamental cycle, and the state sum of every oriented
triangulation of it, for a finite group `G` and a `3`-cocycle, is `1 / |G|`. -/
theorem dijkgraafWitten_sphere [Finite G] :
    (∃ (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (o : T.Orientation 3), Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3)
        (∑ s : T.Simplex 3, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ))) ∧
      ∀ (T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (o : T.Orientation 3) (ω : G → G → G → Circle),
        (∀ g₁ g₂ g₃ g₄ : G,
          ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) =
            ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄) →
        T.dijkgraafWitten o ω = (Nat.card G : ℂ)⁻¹ := by
  refine ⟨⟨Manifold.sphereTriangulation 3, Manifold.sphereTriangulationOrientation 3,
    Manifold.isFundamentalCycle_sphereTriangulation 3⟩, fun T o ω hω => ?_⟩
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  rw [dijkgraafWitten_eq_twistedPartitionFunction_of_finite T o ω hω,
    FiniteGauge.twistedPartitionFunction_of_simplyConnectedSpace (n := 2) _ o, one_div]

end ClosedManifold

end TriangulationB
