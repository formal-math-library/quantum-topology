/-
Exact cochains on images of embeddings.
-/
import Canon.Lemmas.CassonGordon.StarFilling.Loops
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.SmallCochains

/-!
# Exact cochains on images of embeddings

A closed cochain on the image of a set under an embedding is exact if its pull-back is exact on the
set, and a cochain of the source is the pull-back of one closed on the image when it is closed.

## Main results

* `CassonGordon.mem_coboundariesOn_image_of_isEmbedding`, `CassonGordon.cocyclesOn_range_le`.
* `CassonGordon.exists_mem_cocyclesOn_range_map_eq`.
-/

open Set Function Topology AlgebraicTopology

noncomputable section

namespace CassonGordon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A cochain of the source of an embedding is a pull-back. -/
theorem exists_singularCochainMap_eq (f : C(Y, X)) (hf : IsEmbedding f) {k : ℕ}
    (u : singularCochain Y ℚ k) : ∃ ψ, singularCochainMap ℚ ℚ k f ψ = u := by
  let e : C(range f, Y) := ⟨hf.toHomeomorph.symm, hf.toHomeomorph.symm.continuous⟩
  refine ⟨extendByZero (range f) (singularCochainMap ℚ ℚ k e u), funext fun τ => ?_⟩
  have e1 : singularSimplexMap k f τ = singularSimplexMap k (subsetInclusion (range f))
      (singularSimplexMap k (mapInto (S := range f) f mem_range_self) τ) :=
    SingularSimplex.ext_toMap fun _ => rfl
  show extendByZero (range f) _ (singularSimplexMap k f τ) = u τ
  rw [e1, extendByZero_singularSimplexMap]
  exact congrArg u (SingularSimplex.ext_toMap fun t => hf.toHomeomorph.symm_apply_apply _)

/-- A closed cochain of the source is the pull-back of one closed on the range. -/
theorem exists_mem_cocyclesOn_range_map_eq (f : C(Y, X)) (hf : IsEmbedding f) {k : ℕ}
    {u : singularCochain Y ℚ k} (hu : u ∈ singularCocyclesB ℚ Y ℚ k) :
    ∃ ψ ∈ cocyclesOn (range f) k, singularCochainMap ℚ ℚ k f ψ = u := by
  obtain ⟨ψ, hψ⟩ := exists_singularCochainMap_eq f hf u
  refine ⟨ψ, fun σ hσ => ?_, hψ⟩
  let e : C(range f, Y) := ⟨hf.toHomeomorph.symm, hf.toHomeomorph.symm.continuous⟩
  have hτσ : singularSimplexMap (k + 1) f (singularSimplexMap (k + 1) e (restrictSimplex σ hσ)) =
      σ := SingularSimplex.ext_toMap fun t =>
    (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply _)).trans (toMap_restrictSimplex σ hσ t)
  have h0 : singularCochainMap ℚ ℚ (k + 1) f (singularCoboundary ℚ X ℚ k ψ) = 0 := by
    rw [singularCochainMap_singularCoboundary, hψ]
    exact mem_singularCocycles_iff.1 hu
  rw [← hτσ]
  exact congrFun h0 _

/-- **The image under an embedding**: a cochain whose pull-back is exact on the set is exact on the
image. -/
theorem mem_coboundariesOn_image_of_isEmbedding (f : C(Y, X)) (hf : IsEmbedding f) {S : Set Y}
    {k : ℕ} {η : singularCochain X ℚ (k + 1)}
    (h : singularCochainMap ℚ ℚ (k + 1) f η ∈ coboundariesOn S (k + 1)) :
    η ∈ coboundariesOn (f '' S) (k + 1) := by
  obtain ⟨u, hu⟩ := mem_coboundariesOn_succ.1 h
  let e : C(range f, Y) := ⟨hf.toHomeomorph.symm, hf.toHomeomorph.symm.continuous⟩
  obtain ⟨ψ, hψ⟩ := exists_singularCochainMap_eq f hf u
  refine mem_coboundariesOn_succ.2 ⟨ψ, fun σ hσ => ?_⟩
  have hr : ∀ t, SingularSimplex.toMap σ t ∈ range f := fun t => image_subset_range _ _ (hσ t)
  let τ := singularSimplexMap (k + 1) e (restrictSimplex σ hr)
  have hfe : ∀ y : range f, f (e y) = y := fun y =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply y)
  have hτσ : singularSimplexMap (k + 1) f τ = σ := SingularSimplex.ext_toMap fun t =>
    (hfe _).trans (toMap_restrictSimplex σ hr t)
  have hτS : ∀ t, SingularSimplex.toMap τ t ∈ S := fun t => by
    obtain ⟨y, hy, e'⟩ := hσ t
    have : SingularSimplex.toMap τ t = y := hf.injective
      (((congrArg (fun q => SingularSimplex.toMap q t) hτσ)).trans e'.symm)
    rwa [this]
  have h0 := hu τ hτS
  rw [Pi.sub_apply, ← hψ, ← singularCochainMap_singularCoboundary] at h0
  rw [← hτσ]
  exact h0

/-- The range of an embedding of a space without cohomology. -/
theorem cocyclesOn_range_le (f : C(Y, X)) (hf : IsEmbedding f) {k : ℕ}
    (h : ∀ φ ∈ singularCocyclesB ℚ Y ℚ (k + 1), ∃ b, φ = singularCoboundary ℚ Y ℚ k b) :
    cocyclesOn (range f) (k + 1) ≤ coboundariesOn (range f) (k + 1) := fun η hη => by
  obtain ⟨b, hb⟩ := h _ (singularCochainMap_mem_cocyclesB f mem_range_self hη)
  rw [← image_univ]
  refine mem_coboundariesOn_image_of_isEmbedding f hf (mem_coboundariesOn_succ.2 ⟨b, ?_⟩)
  rw [hb, sub_self]
  exact isVanishingOn_zero _ _

end CassonGordon
