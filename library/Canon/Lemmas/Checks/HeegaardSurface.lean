/-
A Heegaard splitting is given by its surface.
-/
import Canon.Lemmas.Manifold3.HandlebodyInteriorConnected
import Canon.Lemmas.Manifold3.SmoothHeegaard

/-!
# Heegaard splittings and their surfaces

A Heegaard surface cuts the manifold into two connected open parts, whose closures are the two
handlebodies.  So a splitting is given by its surface, up to the order of the handlebodies.

## Main results

* `Checks.HeegaardSurface.eq_or_eq`: two splittings with the same surface have the same pieces.
* `Checks.HeegaardSurface.isHeegaardSurface_iff`: a Heegaard surface bounds a handlebody on each of
  its two sides.
-/

open Set
open scoped Manifold ContDiff

namespace Checks.HeegaardSurface

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {g : ℕ}

/-- The interior of an embedded handlebody is connected. -/
theorem isConnected_interior {H : Set M} (h : IsSmoothHandlebody g H) :
    IsConnected (interior H) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_handlebody
  have hcl : IsClosed H := h.isCompact.isClosed
  have hmem (x : H) : (x : M) ∈ interior H ↔ (e x : ℂ × ℝ) ∈ interior (handlebody g) := by
    rw [← not_iff_not]
    have h₁ : (x : M) ∉ interior H ↔ (x : M) ∈ frontier H := by
      rw [hcl.frontier_eq]
      exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
    have h₂ : (e x : ℂ × ℝ) ∉ interior (handlebody g) ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g) :=
      ⟨fun h => ⟨subset_closure (e x).2, h⟩, fun h => h.2⟩
    rw [h₁, h₂, he]
  have himage : interior H =
      (fun y : handlebody g => (e.symm y : M)) '' (Subtype.val ⁻¹' interior (handlebody g)) := by
    ext x
    constructor
    · intro hx
      exact ⟨e ⟨x, interior_subset hx⟩, (hmem ⟨x, interior_subset hx⟩).1 hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hmem (e.symm y)).2 (by simpa using hy)
  have hcon : IsConnected (Subtype.val ⁻¹' interior (handlebody g) : Set (handlebody g)) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy⟩ := interior_handlebody_nonempty g
      exact ⟨⟨y, interior_subset hy⟩, hy⟩
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
        image_preimage_eq_of_subset (by simpa using interior_subset)]
      exact isPreconnected_interior_handlebody g
  rw [himage]
  exact hcon.image _ (continuous_subtype_val.comp e.symm.continuous).continuousOn

variable {H₁ H₂ K₁ K₂ : Set M}

/-- The surface cuts the manifold into the interiors of the two pieces. -/
theorem interior_union_interior (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    interior H₁ ∪ interior H₂ = (H₁ ∩ H₂)ᶜ := by
  refine subset_antisymm (union_subset ?_ ?_) fun x hx => ?_
  · rw [h.inter_eq_frontier_fst]
    exact fun x hx hf => hf.2 hx
  · rw [h.inter_eq_frontier_snd]
    exact fun x hx hf => hf.2 hx
  · have hH : x ∈ H₁ ∪ H₂ := h.union_eq_univ ▸ mem_univ x
    refine hH.imp (fun h₁ => ?_) fun h₂ => ?_
    · by_contra hi
      exact hx (h.inter_eq_frontier_fst ▸ ⟨subset_closure h₁, hi⟩)
    · by_contra hi
      exact hx (h.inter_eq_frontier_snd ▸ ⟨subset_closure h₂, hi⟩)

/-- The interiors of the two pieces are disjoint. -/
theorem disjoint_interior (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    Disjoint (interior H₁) (interior H₂) := by
  refine disjoint_left.2 fun x h₁ h₂ => ?_
  have hx : x ∈ H₁ ∩ H₂ := ⟨interior_subset h₁, interior_subset h₂⟩
  exact (h.inter_eq_frontier_fst ▸ hx).2 h₁

/-- The second piece is the complement of the first together with the surface. -/
theorem snd_eq (h : IsSmoothHeegaardSplitting g H₁ H₂) : H₂ = H₁ᶜ ∪ H₁ ∩ H₂ := by
  ext x
  have hx : x ∈ H₁ ∪ H₂ := h.union_eq_univ ▸ mem_univ x
  constructor
  · exact fun h₂ => (em (x ∈ H₁)).symm.imp id fun h₁ => ⟨h₁, h₂⟩
  · exact fun h' => h'.elim (fun h₁ => hx.resolve_left h₁) And.right

/-- A piece is its interior together with the surface. -/
theorem fst_eq (h : IsSmoothHeegaardSplitting g H₁ H₂) : H₁ = interior H₁ ∪ H₁ ∩ H₂ := by
  rw [h.inter_eq_frontier_fst, ← closure_eq_interior_union_frontier]
  exact h.isSmoothHandlebody_fst.isCompact.isClosed.closure_eq.symm

/-- **A splitting is given by its surface**: two splittings with the same surface have the same
two pieces. -/
theorem eq_or_eq {g' : ℕ} (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (k : IsSmoothHeegaardSplitting g' K₁ K₂) (hS : H₁ ∩ H₂ = K₁ ∩ K₂) :
    K₁ = H₁ ∧ K₂ = H₂ ∨ K₁ = H₂ ∧ K₂ = H₁ := by
  have key : ∀ {H₁ H₂ : Set M}, IsSmoothHeegaardSplitting g H₁ H₂ → H₁ ∩ H₂ = K₁ ∩ K₂ →
      interior K₁ ⊆ interior H₁ → K₁ = H₁ ∧ K₂ = H₂ := by
    intro H₁ H₂ h hS hsub
    have hint : interior H₁ ⊆ interior K₁ := by
      have hcon := isConnected_interior h.isSmoothHandlebody_fst
      refine (hcon.isPreconnected.subset_or_subset isOpen_interior isOpen_interior
        (disjoint_interior k) ?_).resolve_right fun hK => ?_
      · rw [interior_union_interior k, ← hS, ← interior_union_interior h]
        exact subset_union_left
      · obtain ⟨x, hx⟩ := (isConnected_interior k.isSmoothHandlebody_fst).nonempty
        exact disjoint_left.1 (disjoint_interior k) hx (hK (hsub hx))
    have h₁ : K₁ = H₁ := by
      rw [fst_eq k, fst_eq h, subset_antisymm hsub hint, hS]
    exact ⟨h₁, by rw [snd_eq k, snd_eq h, ← hS, h₁]⟩
  refine ((isConnected_interior k.isSmoothHandlebody_fst).isPreconnected.subset_or_subset
    isOpen_interior isOpen_interior (disjoint_interior h) ?_).imp (key h hS)
      (key h.symm (inter_comm H₂ H₁ ▸ hS))
  rw [interior_union_interior h, hS, ← interior_union_interior k]
  exact subset_union_left

/-- **The two sides of a Heegaard surface**: a Heegaard surface of genus `g` is a set whose
complement consists of two disjoint connected open sets, each with the surface as its frontier and
a handlebody of genus `g` as its closure. -/
theorem isHeegaardSurface_iff {S : Set M} : IsHeegaardSurface g S ↔
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      U ∪ V = Sᶜ ∧ frontier U = S ∧ frontier V = S ∧
        IsSmoothHandlebody g (closure U) ∧ IsSmoothHandlebody g (closure V) := by
  constructor
  · rintro ⟨H₁, H₂, h, rfl⟩
    have hcl : ∀ {H₁ H₂ : Set M}, IsSmoothHeegaardSplitting g H₁ H₂ →
        closure (interior H₁) = H₁ := by
      intro H₁ H₂ h
      have hc : IsClosed H₁ := h.isSmoothHandlebody_fst.isCompact.isClosed
      refine subset_antisymm (closure_minimal interior_subset hc) fun x hx => ?_
      by_cases hi : x ∈ interior H₁
      · exact subset_closure hi
      have hf : x ∈ frontier H₂ := by
        rw [← h.inter_eq_frontier_snd, h.inter_eq_frontier_fst]
        exact ⟨subset_closure hx, hi⟩
      rw [← frontier_compl] at hf
      refine closure_mono (interior_maximal (fun y hy => ?_) ?_) hf.1
      · exact (h.union_eq_univ ▸ mem_univ y : y ∈ H₁ ∪ H₂).resolve_right hy
      · exact h.isSmoothHandlebody_snd.isCompact.isClosed.isOpen_compl
    have hfr : ∀ {H₁ H₂ : Set M}, IsSmoothHeegaardSplitting g H₁ H₂ →
        frontier (interior H₁) = H₁ ∩ H₂ := by
      intro H₁ H₂ h
      rw [isOpen_interior.frontier_eq, hcl h, h.inter_eq_frontier_fst,
        h.isSmoothHandlebody_fst.isCompact.isClosed.frontier_eq]
    exact ⟨interior H₁, interior H₂, isOpen_interior, isOpen_interior,
      isConnected_interior h.isSmoothHandlebody_fst, isConnected_interior h.isSmoothHandlebody_snd,
      disjoint_interior h, interior_union_interior h, hfr h, inter_comm H₁ H₂ ▸ hfr h.symm,
      (hcl h).symm ▸ h.isSmoothHandlebody_fst, (hcl h.symm).symm ▸ h.isSmoothHandlebody_snd⟩
  · rintro ⟨U, V, -, -, -, -, hUV, hS, hfU, hfV, hHU, hHV⟩
    have hcl : ∀ {U V : Set M}, Disjoint U V → U ∪ V = Sᶜ → frontier U = S →
        closure U = Vᶜ := by
      intro U V hUV hS hf
      rw [closure_eq_self_union_frontier, hf]
      ext x
      have h₁ : x ∈ U ∨ x ∈ V ↔ x ∉ S := by rw [← mem_union, hS, mem_compl_iff]
      have h₂ : x ∈ U → x ∉ V := fun h => disjoint_left.1 hUV h
      simp only [mem_union, mem_compl_iff]
      tauto
    have hU := hcl hUV hS hfU
    have hV := hcl hUV.symm (union_comm V U ▸ hS) hfV
    have hinter : closure U ∩ closure V = S := by
      rw [hU, hV, ← compl_union, union_comm, hS, compl_compl]
    refine ⟨closure U, closure V, ⟨hHU, hHV, ?_, ?_, ?_⟩, hinter⟩
    · rw [hU, hV, ← compl_inter, inter_comm, hUV.inter_eq, compl_empty]
    · rw [hinter, hU, frontier_compl, hfV]
    · rw [hinter, hV, frontier_compl, hfU]

end Checks.HeegaardSurface
