/-
The two-sided collar of a seam of two bounding manifolds.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Bordism.BoundingRestrict

/-!
# The two-sided collar of a seam

Let maps `k`, `k'` carry two bounding manifolds into a space, injectively and openly on their
interiors, and let them agree exactly at corresponding boundary points.  If the two-sided collar
is open at the seam it is an open embedding of `ℝ × P`.

## Main results

* `BordismB.Bounding.isOpenEmbedding_seamBicollar`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {P' : Type} [TopologicalSpace P'] [ChartedSpace H P']
  [IsManifold I ∞ P'] {o' : Manifold.Orientation I P'}
  (W : Bounding I P o) (W' : Bounding I P' o') (φ : P ≃ₜ P') {V : Type} [TopologicalSpace V]
  (k : W.carrier → V) (k' : W'.carrier → V)

/-- The interior of a bounding manifold. -/
abbrev core : Set W.carrier := (((𝓡∂ 1).prod I).boundary W.carrier)ᶜ

/-- The points of the collar at positive height are in the interior. -/
theorem collar_mem_core {t : ℝ} (ht : 0 < t) (x : P) :
    W.collar (Manifold.halfLineMk t, x) ∈ W.core := fun h => by
  rw [W.collar_mem_boundary_iff, Manifold.halfLineCoord_mk_of_nonneg ht.le] at h
  exact ht.ne' h

/-- **The two-sided collar of a seam is an open embedding.** -/
theorem isOpenEmbedding_seamBicollar (hk : Continuous k) (hk' : Continuous k')
    (hki : Injective k) (hki' : Injective k')
    (hagree : ∀ a b, k a = k' b ↔ ∃ y : P, a = W.collar (Manifold.halfLineMk 0, y) ∧
      b = W'.collar (Manifold.halfLineMk 0, φ y))
    (hko : ∀ A ⊆ W.core, IsOpen A → IsOpen (k '' A))
    (hko' : ∀ A ⊆ W'.core, IsOpen A → IsOpen (k' '' A))
    (h0 : ∀ x : P, 𝓝 (seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k' (0, x)) ≤
      map (seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k') (𝓝 (0, x))) :
    Topology.IsOpenEmbedding (seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k') := by
  set β := seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k' with hβ
  have hneg : ∀ (t : ℝ) (x : P), t ≤ 0 → β (t, x) = k (W.collar (Manifold.halfLineMk (-t), x)) :=
    fun t x ht => if_pos ht
  have hpos : ∀ (t : ℝ) (x : P), 0 < t →
      β (t, x) = k' (W'.collar (Manifold.halfLineMk t, φ x)) := fun t x ht => if_neg ht.not_ge
  refine .of_continuous_injective_isOpenMap ?_ ?_ (IsOpenMap.of_nhds_le ?_)
  · refine Continuous.if_le ?_ ?_ continuous_fst continuous_const fun p hp => ?_
    · exact hk.comp (W.isOpenEmbedding_collar.continuous.comp
        ((Manifold.continuous_halfLineMk.comp continuous_fst.neg).prodMk continuous_snd))
    · exact hk'.comp (W'.isOpenEmbedding_collar.continuous.comp
        ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk
          (φ.continuous.comp continuous_snd)))
    · rw [hp, neg_zero]
      exact (hagree _ _).2 ⟨p.2, rfl, rfl⟩
  · rintro ⟨s, x⟩ ⟨t, y⟩ h
    have inj : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → Manifold.halfLineMk a = Manifold.halfLineMk b →
        a = b := fun ha hb hab => by
      rw [← Manifold.halfLineCoord_mk_of_nonneg ha, hab, Manifold.halfLineCoord_mk_of_nonneg hb]
    have mixed : ∀ {s t : ℝ} {x y : P}, s ≤ 0 → 0 < t → β (s, x) ≠ β (t, y) := by
      intro s t x y hs ht h
      rw [hneg _ _ hs, hpos _ _ ht] at h
      obtain ⟨z, -, hz⟩ := (hagree _ _).1 h
      exact ht.ne' (inj ht.le le_rfl (congrArg Prod.fst (W'.injective_collar hz)))
    rcases le_or_gt s 0 with hs | hs <;> rcases le_or_gt t 0 with ht | ht
    · rw [hneg _ _ hs, hneg _ _ ht] at h
      have h1 := Prod.ext_iff.1 (W.injective_collar (hki h))
      exact Prod.ext (neg_injective (inj (neg_nonneg.2 hs) (neg_nonneg.2 ht) h1.1)) h1.2
    · exact absurd h (mixed hs ht)
    · exact absurd h.symm (mixed ht hs)
    · rw [hpos _ _ hs, hpos _ _ ht] at h
      have h1 := Prod.ext_iff.1 (W'.injective_collar (hki' h))
      exact Prod.ext (inj hs.le ht.le h1.1) (φ.injective h1.2)
  · rintro ⟨t, x⟩ G hG
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · obtain ⟨A, hA, hAo, htA⟩ := mem_nhds_iff.1 (mem_map.1 hG)
      set T := {q : EuclideanHalfSpace 1 × P | 0 < Manifold.halfLineCoord q.1 ∧
        (-Manifold.halfLineCoord q.1, q.2) ∈ A}
      have hT : IsOpen T := (isOpen_lt continuous_const
        (Manifold.continuous_halfLineCoord.comp continuous_fst)).inter (hAo.preimage
          ((Manifold.continuous_halfLineCoord.comp continuous_fst).neg.prodMk continuous_snd))
      have hsub : W.collar '' T ⊆ W.core := by
        rintro _ ⟨⟨q, y⟩, ⟨hq, -⟩, rfl⟩
        rw [← Manifold.halfLineMk_coord q]
        exact W.collar_mem_core hq y
      refine mem_of_superset ((hko _ hsub (W.isOpenEmbedding_collar.isOpenMap _ hT)).mem_nhds
        ⟨_, ⟨(Manifold.halfLineMk (-t), x), ?_, rfl⟩, (hneg _ _ ht.le).symm⟩) ?_
      · show 0 < Manifold.halfLineCoord _ ∧ _
        rw [Manifold.halfLineCoord_mk_of_nonneg (neg_nonneg.2 ht.le), neg_neg]
        exact ⟨neg_pos.2 ht, htA⟩
      · rintro _ ⟨_, ⟨⟨q, y⟩, ⟨hq, hqA⟩, rfl⟩, rfl⟩
        have h := hA hqA
        rwa [mem_preimage, hneg _ _ (neg_nonpos.2 hq.le), neg_neg, Manifold.halfLineMk_coord] at h
    · exact h0 x hG
    · obtain ⟨A, hA, hAo, htA⟩ := mem_nhds_iff.1 (mem_map.1 hG)
      set T := {q : EuclideanHalfSpace 1 × P' | 0 < Manifold.halfLineCoord q.1 ∧
        (Manifold.halfLineCoord q.1, φ.symm q.2) ∈ A}
      have hT : IsOpen T := (isOpen_lt continuous_const
        (Manifold.continuous_halfLineCoord.comp continuous_fst)).inter (hAo.preimage
          ((Manifold.continuous_halfLineCoord.comp continuous_fst).prodMk
            (φ.symm.continuous.comp continuous_snd)))
      have hsub : W'.collar '' T ⊆ W'.core := by
        rintro _ ⟨⟨q, y⟩, ⟨hq, -⟩, rfl⟩
        rw [← Manifold.halfLineMk_coord q]
        exact W'.collar_mem_core hq y
      refine mem_of_superset ((hko' _ hsub (W'.isOpenEmbedding_collar.isOpenMap _ hT)).mem_nhds
        ⟨_, ⟨(Manifold.halfLineMk t, φ x), ?_, rfl⟩, (hpos _ _ ht).symm⟩) ?_
      · show 0 < Manifold.halfLineCoord _ ∧ _
        rw [Manifold.halfLineCoord_mk_of_nonneg ht.le, φ.symm_apply_apply]
        exact ⟨ht, htA⟩
      · rintro _ ⟨_, ⟨⟨q, y⟩, ⟨hq, hqA⟩, rfl⟩, rfl⟩
        have h := hA hqA
        rwa [mem_preimage, hpos _ _ hq, φ.apply_symm_apply, Manifold.halfLineMk_coord] at h

end BordismB.Bounding
