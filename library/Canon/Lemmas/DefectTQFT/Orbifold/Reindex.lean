/-
Renumbering the vertices of a triangulation.
-/
import Canon.Lemmas.Triangulation.ClassMap
import Canon.Lemmas.Triangulation.FundamentalClassMap

/-!
# Renumbering the vertices of a triangulation

A permutation of the vertices of a triangulation gives a triangulation of the same space with the
same simplices; it changes the order of the vertices only, and keeps the class.

## Main definitions

* `DefectTQFT.reindex T σ`: the renumbered triangulation.
* `DefectTQFT.exists_perm_strictMono`: a permutation which sorts by a given key.
-/

open Set AbstractSimplicialComplex
open scoped Manifold

universe u

noncomputable section

namespace DefectTQFT

variable {X : Type u} [TopologicalSpace X] (T : TriangulationB X) {n : ℕ}
  (σ : Fin T.numVertices ≃ Fin n)

/-- The complex of a triangulation with the vertices renumbered. -/
def reindexComplex : AbstractSimplicialComplex (Fin n) where
  faces := {s | s.map σ.symm.toEmbedding ∈ T.faces}
  isRelLowerSet_faces := fun {s} hs =>
    ⟨Finset.map_nonempty.1 (T.nonempty_of_mem _ hs), fun r hr hne =>
      T.down_closed _ hs _ (Finset.map_subset_map.2 hr) hne.map⟩
  singleton_mem := fun v => by
    show Finset.map _ {v} ∈ T.faces
    rw [Finset.map_singleton]
    exact T.singleton_mem _

/-- Coordinates in the old numbering of a point in a renumbered closed face. -/
theorem comp_mem_closedFace {s : Finset (Fin n)} {x : Fin n → ℝ} (hx : x ∈ closedFace s) :
    x ∘ σ ∈ closedFace (s.map σ.symm.toEmbedding) := by
  refine ⟨⟨fun i => hx.1.1 _, (Equiv.sum_comp σ x).trans hx.1.2⟩, fun i hi => hx.2 _ fun h => hi ?_⟩
  exact Finset.mem_map.2 ⟨σ i, h, σ.symm_apply_apply i⟩

/-- Coordinates in the new numbering of a point of the realisation. -/
theorem comp_symm_mem (y : T.complex.stdRealization) :
    (y : Fin T.numVertices → ℝ) ∘ σ.symm ∈ (reindexComplex T σ).stdRealization := by
  obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
  refine mem_iUnion₂.2 ⟨s.map σ.toEmbedding, ?_, ⟨fun i => hy.1.1 _, ?_⟩, fun i hi => hy.2 _ ?_⟩
  · show (s.map σ.toEmbedding).map σ.symm.toEmbedding ∈ T.faces
    rw [Finset.map_map, ← Equiv.trans_toEmbedding, Equiv.self_trans_symm, Equiv.refl_toEmbedding,
      Finset.map_refl]
    exact hs
  · exact (Equiv.sum_comp σ.symm y.1).trans hy.1.2
  · exact fun h => hi (Finset.mem_map.2 ⟨σ.symm i, h, σ.apply_symm_apply i⟩)

/-- Coordinates in the old numbering of a point of the renumbered realisation. -/
theorem comp_mem (x : (reindexComplex T σ).stdRealization) :
    (x : Fin n → ℝ) ∘ σ ∈ T.complex.stdRealization := by
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
  exact mem_iUnion₂.2 ⟨_, hs, comp_mem_closedFace T σ hx⟩

/-- The renumbering of coordinates. -/
def reindexHomeomorph : (reindexComplex T σ).stdRealization ≃ₜ T.complex.stdRealization where
  toFun x := ⟨(x : Fin n → ℝ) ∘ σ, comp_mem T σ x⟩
  invFun y := ⟨(y : Fin T.numVertices → ℝ) ∘ σ.symm, comp_symm_mem T σ y⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.1 (σ.apply_symm_apply i))
  right_inv y := Subtype.ext (funext fun i => congrArg y.1 (σ.symm_apply_apply i))
  continuous_toFun := ((Pi.continuous_precomp _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((Pi.continuous_precomp _).comp continuous_subtype_val).subtype_mk _

/-- The triangulation with the vertices renumbered by a permutation. -/
def reindex : TriangulationB X :=
  .ofHomeomorph (reindexComplex T σ) ((reindexHomeomorph T σ).trans T.toHomeomorph)

/-- The simplices of a renumbered triangulation. -/
theorem mem_reindex_faces {t : Finset (Fin T.numVertices)} :
    t.image σ ∈ (reindex T σ).faces ↔ t ∈ T.faces := by
  show (t.image σ).map σ.symm.toEmbedding ∈ T.faces ↔ _
  rw [Finset.map_eq_image, Finset.image_image,
    show (σ.symm.toEmbedding ∘ σ) = id from funext σ.symm_apply_apply, Finset.image_id]

/-- Every simplex of a renumbered triangulation is the image of one of the triangulation. -/
theorem exists_of_mem_reindex_faces {s : Finset (Fin n)} (hs : s ∈ (reindex T σ).faces) :
    ∃ t ∈ T.faces, t.image σ = s :=
  ⟨_, hs, by
    rw [Finset.map_eq_image, Finset.image_image,
      show (σ ∘ σ.symm.toEmbedding) = id from funext σ.apply_symm_apply, Finset.image_id]⟩

/-- A point with the renumbered coordinates gives the same point of the space. -/
theorem reindex_apply (y : T.complex.stdRealization)
    (y' : (reindex T σ).complex.stdRealization)
    (h : ∀ v, (y' : Fin (reindex T σ).numVertices → ℝ) (σ v) = (y : Fin T.numVertices → ℝ) v) :
    (reindex T σ).toHomeomorph y' = T.toHomeomorph y :=
  congrArg T.toHomeomorph (Subtype.ext (funext h))

/-- A permutation which puts the elements in the order of an injective key. -/
theorem exists_perm_strictMono {α : Type*} [LinearOrder α] {n : ℕ} (key : Fin n → α)
    (hkey : Function.Injective key) :
    ∃ σ : Fin n ≃ Fin n, ∀ a b, key a < key b → σ a < σ b := by
  classical
  have hc : (Finset.univ.image key).card = n := by
    rw [Finset.card_image_of_injective _ hkey, Finset.card_univ, Fintype.card_fin]
  let o : Fin n ≃o (Finset.univ.image key : Finset α) := (Finset.univ.image key).orderIsoOfFin hc
  let e : Fin n → (Finset.univ.image key : Finset α) := fun a =>
    ⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩
  have hbij : Function.Bijective (fun a => o.symm (e a)) :=
    Finite.injective_iff_bijective.1 fun a b h =>
      hkey (congrArg Subtype.val (o.symm.injective h))
  exact ⟨Equiv.ofBijective _ hbij, fun a b h => o.symm.strictMono (show e a < e b from h)⟩

end DefectTQFT
