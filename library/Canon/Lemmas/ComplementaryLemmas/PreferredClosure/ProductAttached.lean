/-
The exterior of a knot with the product of a punctured torus and a circle attached.
-/
import Canon.Lemmas.Knot.TubeTopology
import Canon.Surface.Basic
import Canon.TopManifold.Boundary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Products attached to the exterior of a knot

The product of a punctured torus and a circle is attached to the exterior of a knot in a 3-manifold,
the circles to the meridians and the boundary of the punctured torus to the longitudes.

## Main definition

* `ComplementaryLemmas.PreferredClosure.IsProductAttached`: a space consists of the exterior and such a
  product.
-/

open Set Topology
open scoped Manifold

namespace ComplementaryLemmas.PreferredClosure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1}

/-- The space `Y` consists of the exterior of the tube `T` of a knot and of `S × S¹`, for a surface
`S` of genus one with the boundary circle `δ`.  They meet in their boundaries alone: the circles
`{p} × S¹` are attached to the meridians of the tube and the circles `δ × {q}` to its longitudes. -/
structure IsProductAttached (T : Knot.Tube K) {Y S : Type*} [TopologicalSpace Y]
    [TopologicalSpace S] (δ : Circle → S) (i : T.exterior → Y) (k : S × Circle → Y) : Prop where
  isOfType : Surface.IsOfType S 1 1 0
  isEmbedding_boundary : IsEmbedding δ
  range_boundary : range δ = TopManifold.boundary 2 S
  isEmbedding_exterior : IsEmbedding i
  isEmbedding_product : IsEmbedding k
  range_union : range i ∪ range k = univ
  range_inter : range i ∩ range k = k '' (range δ ×ˢ univ)
  attached : ∀ t (z : Circle) h, i ⟨T 0 (t, z), h⟩ = k (δ (Circle.exp t), z)

namespace IsProductAttached

variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {T : Knot.Tube K} {δ : Circle → S}
  {i : T.exterior → Y} {k : S × Circle → Y}

/-- Where the exterior and the product meet. -/
theorem eq_iff (h : IsProductAttached T δ i k) {x : T.exterior} {p : S} {z : Circle} :
    i x = k (p, z) ↔ ∃ t, x.1 = T 0 (t, z) ∧ p = δ (Circle.exp t) := by
  have hm (t : ℝ) : T 0 (t, z) ∈ T.exterior := T.apply_mem_exterior_iff.2 (Circle.norm_coe z).ge
  constructor
  · intro e
    obtain ⟨⟨_, z'⟩, ⟨⟨w, rfl⟩, -⟩, e'⟩ := h.range_inter.le ⟨⟨x, rfl⟩, _, e.symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.isEmbedding_product.injective (e'.trans e))
    refine ⟨Complex.arg w, ?_, by rw [Circle.exp_arg]⟩
    have h1 := h.attached (Complex.arg w) z' (hm _)
    rw [Circle.exp_arg, e'] at h1
    exact congrArg Subtype.val (h.isEmbedding_exterior.injective h1).symm
  · rintro ⟨t, hx, rfl⟩
    rw [← h.attached t z (hm t)]
    exact congrArg i (Subtype.ext hx)

/-- Homeomorphic spaces have the same parts. -/
theorem comp_homeomorph {Y' : Type*} [TopologicalSpace Y'] (h : IsProductAttached T δ i k)
    (e : Y ≃ₜ Y') : IsProductAttached T δ (e ∘ i) (e ∘ k) where
  isOfType := h.isOfType
  isEmbedding_boundary := h.isEmbedding_boundary
  range_boundary := h.range_boundary
  isEmbedding_exterior := e.isEmbedding.comp h.isEmbedding_exterior
  isEmbedding_product := e.isEmbedding.comp h.isEmbedding_product
  range_union := by
    rw [range_comp, range_comp, ← image_union, h.range_union, image_univ, e.surjective.range_eq]
  range_inter := by
    rw [range_comp, range_comp, ← image_inter e.injective, h.range_inter, image_comp]
  attached t z hz := congrArg e (h.attached t z hz)

end IsProductAttached

end ComplementaryLemmas.PreferredClosure
