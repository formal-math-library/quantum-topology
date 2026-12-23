/-
The pairs of pants of the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Manifold3.HeegaardMove
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Data.Fintype.EquivFin

/-!
# Pants of a handleslide in the two parts of the library

A subset of a surface that is a disc with two holes, with boundary three given connected sets,
gives after an embedding a map of the standard pants that sends the three boundary circles to
the images of the three sets, in some order.

## Main results

* `Bridge.exists_pantsMap`.
-/

open Set Metric Topology

noncomputable section

namespace Bridge

/-- Three connected sets with the same union as three disjoint non-empty closed sets are these
sets, in some order. -/
theorem insert_triple_eq_of_iUnion_eq {X : Type*} [TopologicalSpace X] (A G : Fin 3 → Set X)
    (hA : ∀ l, IsConnected (A l)) (hGc : ∀ k, IsClosed (G k)) (hGn : ∀ k, (G k).Nonempty)
    (hGd : Pairwise fun k k' => Disjoint (G k) (G k')) (h : ⋃ l, A l = ⋃ k, G k) :
    ({A 0, A 1, A 2} : Set (Set X)) = {G 0, G 1, G 2} := by
  classical
  have hone : ∀ l, ∃ k, A l ⊆ G k := fun l => by
    obtain ⟨x, hx⟩ := (hA l).nonempty
    obtain ⟨k, hk⟩ := mem_iUnion.1 (h ▸ mem_iUnion_of_mem l hx)
    refine ⟨k, ?_⟩
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 (hA l).isPreconnected (G k)
      (⋃ k', ⋃ _ : k' ≠ k, G k') (hGc k)
      (isClosed_iUnion_of_finite fun k' => isClosed_iUnion_of_finite fun _ => hGc k')
      (fun y hy => ?_) ?_).resolve_right fun hr => ?_
    · obtain ⟨k', hk'⟩ := mem_iUnion.1 (h ▸ mem_iUnion_of_mem l hy)
      by_cases he : k' = k
      · exact Or.inl (he ▸ hk')
      · exact Or.inr (mem_iUnion.2 ⟨k', mem_iUnion.2 ⟨he, hk'⟩⟩)
    · rw [eq_empty_iff_forall_notMem]
      rintro y ⟨-, hy, hy'⟩
      obtain ⟨k', hk''⟩ := mem_iUnion.1 hy'
      obtain ⟨he, hy''⟩ := mem_iUnion.1 hk''
      exact disjoint_left.1 (hGd he) hy'' hy
    · obtain ⟨k', hk''⟩ := mem_iUnion.1 (hr hx)
      obtain ⟨he, hx'⟩ := mem_iUnion.1 hk''
      exact disjoint_left.1 (hGd he) hx' hk
  choose σ hσ using hone
  have hσs : Function.Surjective σ := fun k => by
    obtain ⟨x, hx⟩ := hGn k
    obtain ⟨l, hl⟩ := mem_iUnion.1 (h.symm ▸ mem_iUnion_of_mem k hx)
    exact ⟨l, by_contra fun he => disjoint_left.1 (hGd he) (hσ l hl) hx⟩
  have hσi : Function.Injective σ := Finite.injective_iff_surjective.2 hσs
  have heq : A = G ∘ σ := funext fun l => (hσ l).antisymm fun x hx => by
    obtain ⟨l', hl'⟩ := mem_iUnion.1 (h.symm ▸ mem_iUnion_of_mem (σ l) hx)
    by_cases he : σ l' = σ l
    · exact hσi he ▸ hl'
    · exact absurd hx (disjoint_left.1 (hGd he) (hσ l' hl'))
  have hrange : ∀ B : Fin 3 → Set X, ({B 0, B 1, B 2} : Set (Set X)) = range B := fun B => by
    ext y
    simp [Fin.exists_fin_succ, eq_comm]
  rw [hrange, hrange, heq, hσs.range_comp]

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- A disc with two holes in `X`, with boundary three connected sets, gives a map of the standard
pants onto its image under an embedding. -/
theorem exists_pantsMap {ι : X → M} (hι : IsEmbedding ι) {P a b c : Set X}
    (φ : P ≃ₜ Canon.discWithHoles 2)
    (hbd : Subtype.val '' Canon.manifoldBoundary 2 P = a ∪ b ∪ c) (ha : IsConnected a)
    (hb : IsConnected b) (hc : IsConnected c) :
    ∃ Q : C(Manifold3.discWithHoles 2, M), IsEmbedding Q ∧ range Q = ι '' P ∧
      ({Q '' {z | ‖(z : ℂ)‖ = 3}, Q '' {z | ‖(z : ℂ)‖ = 1 / 4},
          Q '' {z | ‖(z : ℂ) - 1‖ = 1 / 4}} : Set (Set M)) = {ι '' a, ι '' b, ι '' c} := by
  obtain ⟨F, hF⟩ := exists_planeHomeomorph_discWithHoles 2
  let e : Manifold3.discWithHoles 2 ≃ₜ Canon.discWithHoles 2 := F.subtype fun z => (hF z).symm
  let ψ : Manifold3.discWithHoles 2 ≃ₜ P := e.trans φ.symm
  let j : Manifold3.discWithHoles 2 → X := fun z => ψ z
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp ψ.isEmbedding
  have hjr : range j = P := by
    rw [show j = Subtype.val ∘ ψ from rfl, range_comp, ψ.surjective.range_eq, image_univ,
      Subtype.range_coe]
  refine ⟨⟨ι ∘ j, hι.continuous.comp hj.continuous⟩, hι.comp hj, ?_, ?_⟩
  · show range (ι ∘ j) = _
    rw [range_comp, hjr]
  let C : Fin 3 → Set (Manifold3.discWithHoles 2) :=
    ![{z | ‖(z : ℂ)‖ = 3}, {z | ‖(z : ℂ)‖ = 1 / 4}, {z | ‖(z : ℂ) - 1‖ = 1 / 4}]
  have hmb : Canon.manifoldBoundary 2 (Manifold3.discWithHoles 2) = ⋃ l, C l := by
    ext z
    rw [← Subtype.val_injective.mem_set_image, Canon.image_manifoldBoundary_eq_frontier
      (n := 2) Complex.finrank_real_complex (Manifold3.isClosed_discWithHoles 2),
      Manifold3.frontier_discWithHoles]
    simp only [mem_ofPred_eq, mem_iUnion, C, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.cast_ofNat]
    constructor
    · rintro ⟨-, h | ⟨k, hk, h⟩⟩
      · exact Or.inl (h.trans (by norm_num))
      · interval_cases k
        · exact Or.inr (Or.inl (by simpa using h))
        · exact Or.inr (Or.inr (by simpa using h))
    · rintro (h | h | h)
      · exact ⟨z.2, Or.inl (h.trans (by norm_num))⟩
      · exact ⟨z.2, Or.inr ⟨0, by norm_num, by simpa using h⟩⟩
      · exact ⟨z.2, Or.inr ⟨1, by norm_num, by simpa using h⟩⟩
  have hPb : Subtype.val '' Canon.manifoldBoundary 2 P = ⋃ l, j '' C l := by
    rw [← Canon.image_manifoldBoundary (n := 2) ψ, hmb, image_iUnion, image_iUnion]
    simp only [image_image]
    rfl
  have habc : ∀ A : Set X, A ⊆ a ∪ b ∪ c → A ⊆ P := fun A hA x hx => by
    obtain ⟨y, -, rfl⟩ := hbd.symm ▸ hA hx
    exact y.2
  -- the three circles are disjoint compact sets
  have hcomp : CompactSpace (Manifold3.discWithHoles 2) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_discWithHoles 2)
  have hGd : Pairwise fun k k' => Disjoint (C k) (C k') := by
    intro k k' hkk'
    refine disjoint_left.2 fun z hz hz' => ?_
    have h1 := norm_sub_norm_le (z : ℂ) 1
    have h2 := norm_sub_norm_le (1 : ℂ) (z : ℂ)
    rw [norm_sub_rev (1 : ℂ) (z : ℂ)] at h2
    simp only [norm_one] at h1 h2
    fin_cases k <;> fin_cases k' <;> simp [C] at hz hz' hkk' <;> linarith
  have hCc : ∀ k, IsClosed (C k) := fun k => by
    fin_cases k <;> exact isClosed_eq (by fun_prop) continuous_const
  have hCn : ∀ k, (C k).Nonempty := fun k => by
    fin_cases k
    · exact ⟨⟨3, by norm_num, fun k hk => by interval_cases k <;> norm_num⟩, by simp [C]⟩
    · exact ⟨⟨-(1 / 4), by norm_num, fun k hk => by interval_cases k <;> norm_num⟩,
        by simp [C]⟩
    · exact ⟨⟨5 / 4, by norm_num, fun k hk => by interval_cases k <;> norm_num⟩,
        by simp [C]; norm_num⟩
  -- compare inside the compact set `range j`
  let A : Fin 3 → Set (Manifold3.discWithHoles 2) := ![j ⁻¹' a, j ⁻¹' b, j ⁻¹' c]
  have hpre : ∀ B : Set X, B ⊆ a ∪ b ∪ c → IsConnected B → IsConnected (j ⁻¹' B) :=
    fun B hB hBc => by
      refine ⟨?_, ?_⟩
      · obtain ⟨x, hx⟩ := hBc.nonempty
        obtain ⟨z, rfl⟩ := hjr.symm ▸ habc B hB hx
        exact ⟨z, hx⟩
      · rw [← hj.toIsInducing.isPreconnected_image,
          image_preimage_eq_of_subset (hjr.symm ▸ habc B hB)]
        exact hBc.isPreconnected
  have hAconn : ∀ l, IsConnected (A l) := fun l => by
    fin_cases l
    · exact hpre a (fun x hx => Or.inl (Or.inl hx)) ha
    · exact hpre b (fun x hx => Or.inl (Or.inr hx)) hb
    · exact hpre c (fun x hx => Or.inr hx) hc
  have hcover : ⋃ l, A l = ⋃ k, C k := by
    have h1 : ⋃ l, A l = j ⁻¹' (a ∪ b ∪ c) := by
      ext z
      simp [A, Fin.exists_fin_succ, or_assoc]
    rw [h1, ← hbd, hPb, ← image_iUnion, preimage_image_eq _ hj.injective]
  have key := insert_triple_eq_of_iUnion_eq A C hAconn hCc hCn hGd hcover
  have himg : ∀ B : Set X, B ⊆ a ∪ b ∪ c → (ι ∘ j) '' (j ⁻¹' B) = ι '' B := fun B hB => by
    rw [image_comp, image_preimage_eq_of_subset (hjr.symm ▸ habc B hB)]
  have := congrArg (fun s : Set (Set (Manifold3.discWithHoles 2)) => (fun B => (ι ∘ j) '' B) '' s)
    key.symm
  simp only [image_insert_eq, image_singleton, A, C, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at this
  rw [himg a (fun x hx => Or.inl (Or.inl hx)), himg b (fun x hx => Or.inl (Or.inr hx)),
    himg c fun x hx => Or.inr hx] at this
  exact this

end Bridge

end
