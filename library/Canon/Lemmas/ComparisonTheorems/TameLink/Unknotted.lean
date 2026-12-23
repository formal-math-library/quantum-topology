/-
Points at which the complement of a set is locally commutative, and links made of edges.
-/
import Canon.Lemmas.ComparisonTheorems.TameLink.OpenSimplices
import Canon.Lemmas.FundamentalGroup.Commute

/-!
# Knotted points of a union of edges

A subset of a space is unknotted at a point if loops of its complement that stay near the point
commute up to homotopy.  In a union of edges of a triangulation all inner points of one edge are
alike.  So if infinitely many points are knotted, they are not all limits of unknotted ones.

## Main definitions

* `ComparisonTheorems.TameLink.IsUnknottedAt K x`: loops off `K` near `x` commute.

## Main results

* `ComparisonTheorems.TameLink.IsUnknottedAt.of_homeomorph`: invariance under homeomorphisms.
* `ComparisonTheorems.TameLink.iUnion_edges_ne`: a set with infinitely many isolated knotted points is no
  union of edges.
-/

open Set Topology AbstractSimplicialComplex

namespace ComparisonTheorems.TameLink

variable {X : Type*} [TopologicalSpace X] {K : Set X} {x y : X}

/-- The set `K` is **unknotted** at the point `x` if `x` has a neighbourhood in which any two loops
of the complement of `K` at a common base point commute up to homotopy off `K`. -/
def IsUnknottedAt (K : Set X) (x : X) : Prop :=
  ∃ O ∈ 𝓝 x, ∀ (y : ↥Kᶜ) (a b : Path y y), (∀ s, (a s).1 ∈ O) → (∀ s, (b s).1 ∈ O) →
    (a.trans b).Homotopic (b.trans a)

/-- Loops commute if they are the images of loops that do. -/
theorem homotopic_trans_comm_of_map {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Z, Y)) {z : Z} {α β : Path z z} (h : (α.trans β).Homotopic (β.trans α)) {y : Y}
    {a b : Path y y} (ha : ∀ s, g (α s) = a s) (hb : ∀ s, g (β s) = b s) :
    (a.trans b).Homotopic (b.trans a) := by
  have hy : y = g z := by simpa using (ha 0).symm
  subst hy
  obtain rfl : α.map g.continuous = a := Path.ext (funext ha)
  obtain rfl : β.map g.continuous = b := Path.ext (funext hb)
  rw [← Path.map_trans, ← Path.map_trans]
  exact h.map g

/-- A homeomorphism that preserves the set carries unknotted points to unknotted points. -/
theorem IsUnknottedAt.of_homeomorph (g : X ≃ₜ X) (hg : g '' K = K) (h : IsUnknottedAt K (g x)) :
    IsUnknottedAt K x := by
  obtain ⟨O, hO, h⟩ := h
  have hK (z : X) : z ∈ K ↔ g z ∈ K := by
    conv_rhs => rw [← hg]
    exact g.injective.mem_set_image.symm
  let f : C(↥Kᶜ, ↥Kᶜ) := ⟨fun z => ⟨g z, fun hz => z.2 ((hK _).2 hz)⟩, by fun_prop⟩
  let f' : C(↥Kᶜ, ↥Kᶜ) := ⟨fun z => ⟨g.symm z, fun hz => z.2 (by simpa using (hK _).1 hz)⟩,
    by fun_prop⟩
  have hf (z) : f' (f z) = z := Subtype.ext (g.symm_apply_apply _)
  exact ⟨g ⁻¹' O, g.continuous.continuousAt.preimage_mem_nhds hO, fun y a b ha hb =>
    homotopic_trans_comm_of_map f' (h (f y) (a.map f.continuous) (b.map f.continuous) ha hb)
      (fun s => hf _) fun s => hf _⟩

/-- **Isolated knotted points.** A set with infinitely many knotted points that are limits of
unknotted points of the set is no union of edges of a triangulation. -/
theorem iUnion_edges_ne {T : TriangulationB X} {P : Finset (Finset (Fin T.numVertices))}
    (hP : ∀ e ∈ P, e.card = 2) {E : Set X} (hE : E.Infinite) (hEK : E ⊆ K)
    (h : ∀ x ∈ E, ¬ IsUnknottedAt K x ∧ x ∈ closure {y ∈ K | IsUnknottedAt K y}) :
    ⋃ e ∈ P, T.simplex e ≠ K := by
  classical
  rintro rfl
  -- the simplex that contains a point in its interior
  let σ (z : X) : Finset (Fin T.numVertices) := {i | (T.toHomeomorph.symm z).1 i ≠ 0}
  have hσ {z i} : i ∉ σ z ↔ (T.toHomeomorph.symm z).1 i = 0 := by simp [σ]
  have hstd (z : X) := T.complex.realization_subset_stdSimplex (T.toHomeomorph.symm z).2
  have hK {z} (hz : z ∈ ⋃ e ∈ P, T.simplex e) : ∃ e ∈ P, σ z ⊆ e := by
    obtain ⟨e, he, z', hz', rfl⟩ := mem_iUnion₂.1 hz
    refine ⟨e, he, fun i hi => by_contra fun hi' => (hσ.not_right.1 hi) ?_⟩
    rw [T.toHomeomorph.symm_apply_apply]
    exact hz'.2 i hi'
  obtain ⟨x, hx, x', -, hne, hxx'⟩ :=
    hE.exists_ne_map_eq_of_mapsTo (f := σ) (fun z _ => mem_univ _) finite_univ
  have h2 : 1 < (σ x).card := by
    by_contra! h1
    refine hne (T.toHomeomorph.symm.injective (Subtype.ext (funext fun j => ?_)))
    by_cases hj : j ∈ σ x
    · have h0 {i} (hi : i ≠ j) : i ∉ σ x := fun hi' => hi (Finset.card_le_one.1 h1 i hi' j hj)
      have e1 := (hstd x).2
      have e2 := (hstd x').2
      rw [Fintype.sum_eq_single j fun i hi => hσ.1 (h0 hi)] at e1
      rw [Fintype.sum_eq_single j fun i hi => hσ.1 (hxx' ▸ h0 hi)] at e2
      rw [e1, e2]
    · rw [hσ.1 hj, hσ.1 (hxx' ▸ hj)]
  -- nearby points of the set lie on the same edge
  have hO : ∀ᶠ z in 𝓝 x, ∀ i ∈ σ x, (T.toHomeomorph.symm z).1 i ≠ 0 :=
    (Filter.eventually_all_finset _).2 fun i hi => ((continuous_apply i).comp
      (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)).continuousAt.eventually_ne
        (hσ.not_right.1 hi)
  obtain ⟨y, hy, hyK, hyu⟩ := mem_closure_iff_nhds.1 (h x hx).2 _ hO
  have hyx : σ y = σ x := by
    obtain ⟨e, he, hye⟩ := hK hyK
    have hxy : σ x ⊆ σ y := fun i hi => by simpa [σ] using hy i hi
    exact (Finset.eq_of_subset_of_card_le hxy ((Finset.card_le_card hye).trans
      ((hP e he).trans_le h2))).symm
  obtain ⟨g, rfl, hg⟩ := exists_homeomorph_of_forall_eq_zero_iff (T := T) (x := x) (y := y)
    fun i => by rw [← hσ, ← hσ, hyx]
  exact (h x hx).1 (.of_homeomorph g (by rw [image_iUnion₂, iUnion₂_congr fun e _ => hg e]) hyu)

end ComparisonTheorems.TameLink
