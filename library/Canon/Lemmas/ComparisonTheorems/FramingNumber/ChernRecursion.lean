/-
The existence of the Chern classes of a complex vector bundle.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernInvariance
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexThom

/-!
# The existence of the Chern classes

A complex vector bundle over a space that is covered by countably many of its trivialisations, for
instance over a compact space, has exactly one Chern class in every degree.  The canonical bundle
over its nonzero vectors has a countable cover too, so the Chern classes exist by induction on the
rank.

## Main results

* `ComparisonTheorems.FramingNumber.HasCountableCover.of_compactSpace`: the cover of a compact space.
* `ComparisonTheorems.FramingNumber.HasCountableCover.canonicalQuotient`: the cover of the nonzero
  vectors.
* `ComparisonTheorems.FramingNumber.existsUnique_isChernClass`: the Chern classes exist.
-/

open AlgebraicTopology Bundle Bundle.canonicalQuotient Module Set TopologicalSpace

namespace ComparisonTheorems.FramingNumber

section Cover

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

omit [NormedSpace ℂ F] [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] in
/-- A countable nonempty family of trivialisations that covers the base. -/
theorem HasCountableCover.of_family {ι : Type*} [Countable ι] [Nonempty ι]
    (e : ι → Trivialization F (π F V)) (he : ∀ i, MemTrivializationAtlas (e i))
    (h : ∀ b, ∃ i, b ∈ (e i).baseSet) : HasCountableCover F V := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  refine ⟨fun n => e (f n), fun n => he _, eq_univ_of_forall fun b => ?_⟩
  obtain ⟨i, hi⟩ := h b
  obtain ⟨n, rfl⟩ := hf i
  exact mem_iUnion.2 ⟨n, hi⟩

omit [NormedSpace ℂ F] [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] in
/-- Finitely many trivialisations of a bundle cover a compact space. -/
theorem HasCountableCover.of_compactSpace [CompactSpace B] [Nonempty B] :
    HasCountableCover F V := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun b => (trivializationAt F V b).baseSet) fun b _ =>
      (trivializationAt F V b).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V b)
  have h : ∀ b : B, ∃ i : t, b ∈ (trivializationAt F V i.1).baseSet := fun b => by
    obtain ⟨y, hy, hb⟩ := mem_iUnion₂.1 (ht.2 (mem_univ b))
    exact ⟨⟨y, hy⟩, hb⟩
  have : Nonempty t := ⟨(h (Classical.arbitrary B)).choose⟩
  exact .of_family (fun i : t => trivializationAt F V i.1) (fun i => inferInstance) h

variable [FiniteDimensional ℂ F] [VectorBundle ℂ F V]

/-- The canonical bundle over the nonzero vectors of a bundle with a countable cover has a
countable cover: finitely or countably many splittings of the model fibre suffice. -/
theorem HasCountableCover.canonicalQuotient (h : HasCountableCover F V) (hF : 0 < finrank ℂ F) :
    HasCountableCover (ModelFiber F) (Fiber F V) := by
  obtain ⟨e, he, hcov⟩ := h
  have : ProperSpace F := FiniteDimensional.proper ℂ F
  obtain ⟨T, hT, hTcov⟩ := isOpen_iUnion_countable
    (fun Ψ : F ≃L[ℂ] ℂ × ModelFiber F => {w : F | (Ψ w).1 ≠ 0}) fun Ψ =>
      isOpen_ne.preimage (continuous_fst.comp Ψ.continuous)
  have hsplit : ∀ w : F, w ≠ 0 → ∃ Ψ : T, (Ψ.1 w).1 ≠ 0 := fun w hw => by
    obtain ⟨Ψ, hΨ⟩ := exists_splitting hw
    obtain ⟨Ψ', hT', h'⟩ := mem_iUnion₂.1 (hTcov.ge (mem_iUnion.2 ⟨Ψ, hΨ⟩))
    exact ⟨⟨Ψ', hT'⟩, h'⟩
  have : Countable T := hT.to_subtype
  have : Nonempty T := by
    have := finrank_pos_iff.1 hF
    obtain ⟨w, hw⟩ := exists_ne (0 : F)
    exact ⟨(hsplit w hw).choose⟩
  refine .of_family (ι := ℕ × T)
    (fun i => (Bundle.canonicalQuotient F V).trivializationOfMemPretrivializationAtlas
      (e := pretrivialization (e i.1) i.2.1) ⟨e i.1, he i.1, i.2.1, rfl⟩)
    (fun i => ⟨_, ⟨e i.1, he i.1, i.2.1, rfl⟩, rfl⟩) fun v => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ v.1.proj))
  obtain ⟨Ψ, hΨ⟩ := hsplit _ (chartVec_ne_zero (e i) hi)
  exact ⟨(i, Ψ), hi, hΨ⟩

end Cover

/-- **The Chern classes exist**, for a given difference `k` of the rank and `i`. -/
theorem exists_isChernClassOfCorank : ∀ (k : ℕ) {B : Type} [TopologicalSpace B] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V] {i : ℕ},
    HasCountableCover F V → finrank ℂ F = i + k → ∃ c, IsChernClassOfCorank k F V i c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, hF => exists_isTopChernClass h hF
  | k + 1, _, _, F, _, _, _, V, _, _, _, _, _, _, i, h, hF => by
    obtain ⟨c₀, hc₀⟩ := exists_isChernClassOfCorank k (i := i) (h.canonicalQuotient (by omega))
      (by rw [finrank_euclideanSpace_fin]; omega)
    obtain ⟨c, hc⟩ := (bijective_map_nonzeroProjection h (m := 2 * i) (by omega)).2 c₀
    refine ⟨c, c₀, hc₀, fun x => ?_⟩
    rw [← hc]
    exact (bijective_map_nonzeroProjection h (by omega)).1.eq_iff

/-- **A complex vector bundle with a countable cover by trivialisations has exactly one Chern class
`c_i`** for every `i`. -/
theorem existsUnique_isChernClass {B : Type} [TopologicalSpace B] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {V : B → Type}
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
    (h : HasCountableCover F V) (i : ℕ) : ∃! c, IsChernClass F V i c := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ => IsChernClass.unique
  rcases le_or_gt i (finrank ℂ F) with hi | hi
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨c, hc⟩ := exists_isChernClassOfCorank k h hk
    exact ⟨c, Or.inl ⟨k, hk, hc⟩⟩
  · exact ⟨0, Or.inr ⟨hi, rfl⟩⟩

end ComparisonTheorems.FramingNumber
