/-
A complex structure on a Heegaard surface determines the two handlebodies.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SurfaceCrossing
import Canon.Lemmas.Manifold3.HandlebodyInteriorConnected
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# A complex structure on a Heegaard surface determines the splitting

The complement of a Heegaard surface consists of the interiors of the two handlebodies, which are
connected, so the surface determines the two pieces up to their order.  Exchanging the pieces
exchanges the two circles of every crossing and so reverses the sign of a frame, and every
complex surface has a crossing: an oriented surface determines the order as well.

## Main results

* `FloerAnalysis.isConnected_fst_diff_snd`: each open side of a splitting is connected.
* `FloerAnalysis.eq_or_eq_swap_of_inter_eq`: the surface determines the pieces up to order.
* `FloerAnalysis.splitting_eq_of_isSurfaceComplexStructure`: with a complex structure, in order.
-/

open Set Function Manifold3
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g g' : ℕ} {H₁ H₂ K₁ K₂ : Set M}

/-- The part of a handlebody of a splitting off the other one is connected. -/
theorem isConnected_fst_diff_snd (h : IsHeegaardSplitting g H₁ H₂) : IsConnected (H₁ \ H₂) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_fst
  have hset : H₁ \ H₂ =
      (Subtype.val ∘ e.symm) '' (Subtype.val ⁻¹' interior (handlebody g)) := by
    have hiff : ∀ x : H₁, (x : M) ∉ H₂ ↔ (e x : ℂ × ℝ) ∈ interior (handlebody g) := fun x => by
      rw [he, (isCompact_handlebody g).isClosed.frontier_eq]
      simp [(e x).2]
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨e ⟨x, h1⟩, (hiff ⟨x, h1⟩).1 h2, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(e.symm y).2, (hiff _).2 ?_⟩
      rwa [e.apply_symm_apply]
  rw [hset]
  refine IsConnected.image ⟨?_, ?_⟩ _ (continuous_subtype_val.comp e.symm.continuous).continuousOn
  · obtain ⟨y, hy⟩ := interior_handlebody_nonempty g
    exact ⟨⟨y, interior_subset hy⟩, hy⟩
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 interior_subset]
    exact isPreconnected_interior_handlebody g

/-- The surface of a Heegaard splitting determines the two pieces up to their order. -/
theorem eq_or_eq_swap_of_inter_eq (h : IsHeegaardSplitting g H₁ H₂)
    (h' : IsHeegaardSplitting g' K₁ K₂) (he : K₁ ∩ K₂ = H₁ ∩ H₂) :
    (K₁ = H₁ ∧ K₂ = H₂) ∨ (K₁ = H₂ ∧ K₂ = H₁) := by
  have hA : IsOpen (H₁ \ H₂) := by
    rw [show H₁ \ H₂ = H₂ᶜ from (sdiff_subset_compl _ _).antisymm fun x hx =>
      ⟨(h.union_eq_univ.ge (mem_univ x)).resolve_right hx, hx⟩]
    exact h.isClosed_snd.isOpen_compl
  have hB : IsOpen (H₂ \ H₁) := by
    rw [show H₂ \ H₁ = H₁ᶜ from (sdiff_subset_compl _ _).antisymm fun x hx =>
      ⟨(h.union_eq_univ.ge (mem_univ x)).resolve_left hx, hx⟩]
    exact h.isClosed_fst.isOpen_compl
  have hcov : ∀ P Q : Set M, P ∩ Q = H₁ ∩ H₂ → P \ Q ⊆ H₁ \ H₂ ∪ H₂ \ H₁ := by
    intro P Q hPQ x hx
    have hn : x ∉ H₁ ∩ H₂ := fun hm => hx.2 (hPQ.ge hm).2
    rcases h.union_eq_univ.ge (mem_univ x) with h1 | h2
    · exact Or.inl ⟨h1, fun h2 => hn ⟨h1, h2⟩⟩
    · exact Or.inr ⟨h2, fun h1 => hn ⟨h1, h2⟩⟩
  have hd : Disjoint (H₁ \ H₂) (H₂ \ H₁) :=
    disjoint_left.2 fun _ hx hy => hy.2 hx.1
  have key : ∀ P Q : Set M, IsHeegaardSplitting g' P Q → P ∩ Q = H₁ ∩ H₂ →
      P ⊆ H₁ ∨ P ⊆ H₂ := by
    intro P Q hP hPQ
    rcases (isConnected_fst_diff_snd hP).isPreconnected.subset_or_subset hA hB hd
      (hcov P Q hPQ) with hs | hs
    · exact Or.inl fun x hx => by_cases (fun hq => (hPQ.le ⟨hx, hq⟩).1) fun hq => (hs ⟨hx, hq⟩).1
    · exact Or.inr fun x hx => by_cases (fun hq => (hPQ.le ⟨hx, hq⟩).2) fun hq => (hs ⟨hx, hq⟩).1
  obtain ⟨a, -, ha⟩ := (isConnected_fst_diff_snd h).nonempty
  obtain ⟨b, -, hb⟩ := (isConnected_fst_diff_snd h.symm).nonempty
  have hu : ∀ x, x ∈ K₁ ∨ x ∈ K₂ := fun x => h'.union_eq_univ.ge (mem_univ x)
  rcases key K₁ K₂ h' he with h1 | h1 <;>
    rcases key K₂ K₁ h'.symm (by rw [inter_comm, he]) with h2 | h2
  · exact (hb ((hu b).elim (fun hk => h1 hk) fun hk => h2 hk)).elim
  · refine Or.inl ⟨h1.antisymm fun x hx => ?_, h2.antisymm fun x hx => ?_⟩
    · exact (hu x).elim id fun hk => (he.ge ⟨hx, h2 hk⟩).1
    · exact (hu x).elim (fun hk => (he.ge ⟨h1 hk, hx⟩).2) id
  · refine Or.inr ⟨h1.antisymm fun x hx => ?_, h2.antisymm fun x hx => ?_⟩
    · exact (hu x).elim id fun hk => (he.ge ⟨h2 hk, hx⟩).1
    · exact (hu x).elim (fun hk => (he.ge ⟨hx, h1 hk⟩).2) id
  · exact (ha ((hu a).elim (fun hk => h1 hk) fun hk => h2 hk)).elim

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] [Nonempty S]
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}

/-- A complex structure on a Heegaard surface determines the two handlebodies. -/
theorem splitting_eq_of_isSurfaceComplexStructure
    (h : HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂ ι)
    (h' : HeegaardFloer.IsSurfaceComplexStructure o g' K₁ K₂ ι) : K₁ = H₁ ∧ K₂ = H₂ := by
  refine (eq_or_eq_swap_of_inter_eq h.isHeegaardSplitting h'.isHeegaardSplitting
    (h'.range_eq.symm.trans h.range_eq)).resolve_right ?_
  rintro ⟨rfl, rfl⟩
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨ψ, hψ, hψi, hψo, -, -, hψ1, hψ2⟩ := exists_ball_at_surface h x Filter.univ_mem
  obtain ⟨κ, hκ, hκd, hne⟩ := MOV.exists_planeLift h hψ hψ1 hψ2
  obtain ⟨c, c', hc, hc', hx⟩ :=
    MOV.exists_isHeegaardCrossing_of_ball h hψ hψi hψo hψ1 hψ2 hκ hκd
  have hv : HeegaardFloer.velocity c 1 ≠ 0 := by rw [hc]; exact hne 1 one_ne_zero
  have hv' : HeegaardFloer.velocity c' 1 ≠ 0 := by rw [hc']; exact hne _ Complex.I_ne_zero
  have h1 := h.frame c c' 1 1 1 hv hv' hx
  have h2 := h'.frame c' c 1 1 1 hv' hv hx.symm
  simp only [Units.val_one, Int.cast_one, one_mul, Complex.mul_im, Complex.conj_re,
    Complex.conj_im] at h1 h2
  linarith

end FloerAnalysis
