/-
The Dijkgraaf–Witten state sum of a cocycle against that of the trivial cocycle.
-/
import Canon.FiniteGauge.StateSum
import Canon.Lemmas.FiniteGauge.Colouring
import Canon.Lemmas.FiniteGauge.Evaluation

/-!
# The state sum detects a colouring of non-trivial weight

The weight of a flat colouring in the Dijkgraaf–Witten state sum is a complex number of modulus
one, and it is `1` for the trivial cocycle.  Hence the state sum of a cocycle is at most the
state sum of the trivial cocycle in real part, and the two differ as soon as one flat colouring
has a weight other than `1`.

For a `3`-cocycle the weight is invariant under gauge transformations of the colouring at the
vertices (`FiniteGauge.PrincipalBundleB.prod_cocycle_eq_of_gauge`): the two colourings belong to
the same bundle, with other points chosen over the vertices
(`FiniteGauge.PrincipalBundleB.colouring_smul`).
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- The state sum of the trivial cocycle counts the flat colourings: it is their number divided
by `|G| ^ v`. -/
theorem dijkgraafWitten_one_eq_card [Finite G] (T : TriangulationB X) (o : T.Orientation 3) :
    T.dijkgraafWitten o (1 : G → G → G → Circle) =
      ((Nat.card G : ℂ)⁻¹) ^ T.numVertices * (Nat.card (T.FlatColouring G) : ℂ) := by
  have := Fintype.ofFinite (T.FlatColouring G)
  rw [dijkgraafWitten, finsum_eq_sum_of_fintype]
  congr 1
  trans ∑ _g : T.FlatColouring G, (1 : ℂ)
  · refine Finset.sum_congr rfl fun g _ => ?_
    rw [finprod_eq_prod_of_fintype]
    simp
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]

/-- If some flat colouring has a weight other than `1`, the state sum of the cocycle differs
from the state sum of the trivial cocycle. -/
theorem dijkgraafWitten_ne_dijkgraafWitten_one [Finite G] (T : TriangulationB X)
    (o : T.Orientation 3) (ω : G → G → G → Circle) (g₀ : T.FlatColouring G)
    (h : ∏ s : T.Simplex 3,
      ω (g₀ (s.edge 0 1 (by decide))) (g₀ (s.edge 1 2 (by decide)))
        (g₀ (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) ≠ 1) :
    T.dijkgraafWitten o ω ≠ T.dijkgraafWitten o (1 : G → G → G → Circle) := by
  have := Fintype.ofFinite (T.FlatColouring G)
  intro heq
  have key : ∀ z : Circle, z ≠ 1 → (z : ℂ).re < 1 := by
    intro z hz
    have hn : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
    refine lt_of_le_of_ne ((Complex.re_le_norm _).trans hn.le) fun h => hz ?_
    have h0 : (z : ℂ).re = ‖(z : ℂ)‖ := h.trans hn.symm
    rw [Complex.re_eq_norm] at h0
    apply Circle.ext
    rw [Circle.coe_one, ← Complex.norm_of_nonneg' h0, hn]
    simp
  have hG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G)).ne'
  rw [dijkgraafWitten_one_eq_card, dijkgraafWitten, finsum_eq_sum_of_fintype] at heq
  have h1 := mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hG)) heq
  have h2 := congrArg Complex.re h1
  rw [Complex.re_sum, Complex.natCast_re, Nat.card_eq_fintype_card] at h2
  have hlt : ∑ g : T.FlatColouring G,
      ((∏ᶠ s : T.Simplex 3, ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide)))
        (g (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) : Circle) : ℂ).re <
      ∑ _g : T.FlatColouring G, (1 : ℝ) := by
    refine Finset.sum_lt_sum (fun g _ => ?_) ⟨g₀, Finset.mem_univ _, ?_⟩
    · exact (Complex.re_le_norm _).trans (Circle.norm_coe _).le
    · rw [finprod_eq_prod_of_fintype]
      exact key _ h
  rw [h2] at hlt
  simp at hlt

end TriangulationB

open MulOpposite AlgebraicTopology

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι] {K : AbstractSimplicialComplex ι} {E : Type*}
  [TopologicalSpace E] {G : Type*} [Group G] [MulAction G E] {p : E → K.stdRealization}

/-- The edge holonomy after the chosen points over the vertices are moved by group elements:
if the new point over the vertex `i` is `a i • s i`, the holonomy along the segment from `i` to
`j` becomes `a i * g * (a j)⁻¹`. -/
theorem edgeHolonomy_smul (hp : IsQuotientCoveringMap p G) (s s' : ∀ i, p ⁻¹' {K.vertex i})
    (a : ι → G) (hs : ∀ i, (s' i : E) = a i • (s i : E)) (i j : ι)
    (h : ∀ t : unitInterval, (1 - (t : ℝ)) • (K.vertex i : ι → ℝ) +
      (t : ℝ) • (K.vertex j : ι → ℝ) ∈ K.stdRealization) :
    K.edgeHolonomy hp s' i j = a i * K.edgeHolonomy hp s i j * (a j)⁻¹ := by
  classical
  choose v hv using K.exists_mem_openStar
  have hS := K.sectionOfVertices_vertex hp s v hv
  have hS' := K.sectionOfVertices_vertex hp s' v hv
  have hk : ∀ i, hp.fiberEquivGroup (K.sectionOfVertices hp s v hv (K.vertex i))
      (K.sectionOfVertices hp s' v hv (K.vertex i)) = a i := fun i => by
    rw [hp.fiberEquivGroup_eq_iff, hS, hS', hs]
  rw [K.edgeHolonomy_eq_pathTransport hp s' _ hS' i j h,
    K.edgeHolonomy_eq_pathTransport hp s _ hS i j h,
    hp.pathTransport_eq_gauge (K.sectionOfVertices hp s v hv) (K.sectionOfVertices hp s' v hv),
    PathTransport.gauge_toFun, hk, hk, inv_inv]

end AbstractSimplicialComplex

namespace FiniteGauge

namespace PrincipalBundleB

universe u v w

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] (T : TriangulationB X)

/-- Moving the chosen points over the vertices changes the flat colouring of a bundle by a gauge
transformation: if the new point over the vertex `i` is the old one moved by `a i`, the colour
`g` of an edge from `i` to `j` becomes `(a i)⁻¹ * g * a j`. -/
theorem colouring_smul (P : PrincipalBundleB Γ X)
    (t t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) (a : Fin T.numVertices → Γ)
    (ht : ∀ i, (t' i : P.TotalSpace) = op (a i) • (t i : P.TotalSpace)) (e : T.Simplex 1) :
    P.colouring T t' e = (a (e.vertex 0))⁻¹ * P.colouring T t e * a (e.vertex 1) := by
  rw [colouring_apply, colouring_apply,
    T.complex.edgeHolonomy_smul (P.isQuotientCoveringMap_realization T) (P.vertexFraming T t)
      (P.vertexFraming T t') (fun i => op (a i)) ht (e.vertex 0) (e.vertex 1)
      (T.complex.lineMap_vertex_vertex_mem_realization e.2.1
        (Finset.orderEmbOfFin_mem e.1 e.2.2 0) (Finset.orderEmbOfFin_mem e.1 e.2.2 1))]
  simp [mul_assoc]

variable {A : Type w} [CommGroup A]

/-- **Gauge invariance of the Dijkgraaf–Witten weight.** For a finite group and a `3`-cocycle
`ω`, two flat colourings that differ by a gauge transformation at the vertices have the same
weight: the products over the tetrahedra of `ω` at the colours of the edges `01`, `12`, `23`,
raised to the signs of an orientation, agree. -/
theorem prod_cocycle_eq_of_gauge [Finite Γ] (o : T.Orientation 3) {ω : Γ → Γ → Γ → A}
    (hω : groupCohomology.IsMulCocycle₃B ω) (g g' : T.FlatColouring Γ)
    (a : Fin T.numVertices → Γ)
    (h : ∀ e : T.Simplex 1, g' e = (a (e.vertex 0))⁻¹ * g e * a (e.vertex 1)) :
    ∏ s : T.Simplex 3,
        ω (g' (s.edge 0 1 (by decide))) (g' (s.edge 1 2 (by decide)))
          (g' (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) =
      ∏ s : T.Simplex 3,
        ω (g (s.edge 0 1 (by decide))) (g (s.edge 1 2 (by decide)))
          (g (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) := by
  obtain ⟨P, t, ht⟩ := exists_colouring_eq T g
  let t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)} := fun i =>
    ⟨op (a i) • (t i : P.TotalSpace), (P.isQuotientCoveringMap.map_smul _).trans (t i).2⟩
  have ht' : P.colouring T t' = g' := TriangulationB.FlatColouring.ext' fun e => by
    rw [P.colouring_smul T t t' a (fun i => rfl) e, ht, h e]
  rw [← ht, ← ht', ← P.toMul_kronecker_charClass_fundamentalClass₃ T o hω t,
    ← P.toMul_kronecker_charClass_fundamentalClass₃ T o hω t']

end PrincipalBundleB

end FiniteGauge
