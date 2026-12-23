/-
A thin open set about given pieces of surfaces in which they are joined.
-/
import Canon.Lemmas.DiscEmbedding.Good.JoinNullOpen
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# Joining what lies off a body

In a four-manifold let `W` be open, connected and off a closed set `G`, both `G` and a compact
`T` covered by surfaces, and let `T` lie in an open set `M₀` which off `G` is inside `W` and has
loops there dying in `W`.  If `T` off `G` consists of finitely many connected pieces, then the
finitely many components of `M₀` about `T` join, less `G`, into one open subset of `W` with null
loops which holds all the pieces in one path component.

## Main results

* `DiscEmbedding.exists_isOpen_join_diff`: the open sets.
-/

open Set Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  [LocallyPathConnectedSpace M]

/-- **Joining the pieces off a body.**  A thin open set about `T`, less the body `G`, lies in an
open subset of `W` whose loops die in `W`, and there the pieces of `T` off `G` lie in one path
component. -/
theorem exists_isOpen_join_diff (hdim : finrank ℝ EM = 4) {W G M₀ T : Set M} (hW : IsOpen W)
    (hWc : IsPathConnected W) (hWi : W ⊆ J.interior M) (hWG : Disjoint W G) (hG : IsClosed G)
    (hGs : IsSurfaceCovered J G) (hM₀ : IsOpen M₀) (hM₀i : M₀ ⊆ J.interior M)
    (hM₀W : M₀ \ G ⊆ W) (hloops : ∀ γ : C(Circle, ↥W), (∀ z, (γ z : M) ∈ M₀) → γ.Nullhomotopic)
    (hT : IsCompact T) (hTs : IsSurfaceCovered J T) (hTM₀ : T ⊆ M₀)
    (hpieces : ∃ (m : ℕ) (C : Fin m → Set M), (∀ k, IsPreconnected (C k)) ∧ T \ G = ⋃ k, C k) :
    ∃ N V k₀, IsOpen N ∧ T ⊆ N ∧ N ⊆ M₀ ∧ IsOpen V ∧ V ⊆ W ∧ N \ G ⊆ V ∧ k₀ ∈ V ∧
      T \ G ⊆ pathComponentIn V k₀ ∧
        ∀ (x : ↥W) (c : Path x x), (∀ t, (c t : M) ∈ V) → c.Homotopic (Path.refl x) := by
  classical
  obtain ⟨m, C, hC, hCeq⟩ := hpieces
  obtain ⟨F, hF, hTF⟩ : ∃ F : Finset M, ↑F ⊆ T ∧ T ⊆ ⋃ a ∈ F, pathComponentIn M₀ a := by
    obtain ⟨F, hF⟩ := hT.elim_finite_subcover (fun a : T => pathComponentIn M₀ (a : M))
      (fun a => hM₀.pathComponentIn _)
      fun a ha => mem_iUnion.2 ⟨⟨a, ha⟩, mem_pathComponentIn_self (hTM₀ ha)⟩
    refine ⟨F.map (Function.Embedding.subtype _), by simp, fun p hp => ?_⟩
    obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (hF hp)
    exact mem_iUnion₂.2 ⟨a, Finset.mem_map.2 ⟨a, ha, rfl⟩, hpa⟩
  -- one point in each component
  obtain ⟨r, A, hA⟩ := (F.finite_toSet.image fun a => pathComponentIn M₀ a).fin_embedding
  have hAN : ∀ a, A a ⊆ M₀ ∧ IsOpen (A a) ∧ IsPathConnected (A a) ∧
      ∀ p ∈ A a, pathComponentIn M₀ p = A a := fun a => by
    obtain ⟨q, hq, hqa⟩ : A a ∈ (fun a => pathComponentIn M₀ a) '' (F : Set M) :=
      hA ▸ mem_range_self a
    rw [← hqa]
    exact ⟨pathComponentIn_subset, hM₀.pathComponentIn _,
      isPathConnected_pathComponentIn (hTM₀ (hF hq)), fun p hp => pathComponentIn_congr hp⟩
  have hTA : T ⊆ ⋃ a, A a := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hTF hp)
    obtain ⟨a, ha⟩ : pathComponentIn M₀ q ∈ range A := hA ▸ ⟨q, hq, rfl⟩
    exact mem_iUnion.2 ⟨a, ha ▸ hpq⟩
  have hAd : Pairwise fun a b => Disjoint (A a) (A b) := fun a b hab =>
    disjoint_left.2 fun p hp hp' => hab (A.injective
      (((hAN a).2.2.2 p hp).symm.trans ((hAN b).2.2.2 p hp')))
  obtain ⟨Sf, _, hSo, hSm, hSG⟩ := hGs.exists_family
  have hOc : ∀ a, IsPathConnected (A a \ G) := fun a =>
    isPathConnected_diff_surfaces (by omega) hSo hSm hG hSG (hAN a).2.1
      (fun p hp => hM₀i ((hAN a).1 hp)) (hAN a).2.2.1
  have hQc : ∀ a, IsCompact (T ∩ A a) := fun a => by
    have he : T ∩ A a = T \ ⋃ b : {b // b ≠ a}, A b := by
      ext p
      refine ⟨fun hp => ⟨hp.1, fun hu => ?_⟩, fun hp => ?_⟩
      · obtain ⟨b, hb⟩ := mem_iUnion.1 hu
        exact disjoint_left.1 (hAd b.2) hb hp.2
      · obtain ⟨b, hb⟩ := mem_iUnion.1 (hTA hp.1)
        exact ⟨hp.1, (eq_or_ne b a).elim (fun e => e ▸ hb)
          fun e => absurd (mem_iUnion.2 ⟨⟨b, e⟩, hb⟩) hp.2⟩
    exact he ▸ hT.diff (isOpen_iUnion fun b => (hAN b.1).2.1)
  have hTW : ∀ {p}, p ∈ T → (p ∈ W ↔ p ∉ G) := fun {p} hp =>
    ⟨fun h => disjoint_left.1 hWG h, fun h => hM₀W ⟨hTM₀ hp, h⟩⟩
  -- a piece lies in one component
  have hcomp : ∀ a k, (C k ∩ A a).Nonempty → C k ⊆ A a := fun a k hne =>
    IsPreconnected.subset_left_of_subset_union (hAN a).2.1
      (isOpen_iUnion fun b : {b // b ≠ a} => (hAN b.1).2.1)
      (disjoint_iUnion_right.2 fun b => hAd b.2.symm)
      (fun p hp => by
        obtain ⟨b, hb⟩ := mem_iUnion.1 (hTA (hCeq.symm.subset (mem_iUnion.2 ⟨k, hp⟩)).1)
        exact (eq_or_ne b a).elim (fun e => Or.inl (e ▸ hb))
          fun e => Or.inr (mem_iUnion.2 ⟨⟨b, e⟩, hb⟩)) hne (hC k)
  obtain ⟨N, V, k₀, hN, hV, hVW, hQN, hNV, hk₀, hQk, hVloops⟩ :=
    exists_isOpen_join_loops_null hdim hW hWc hWi (O := fun a => A a \ G)
      (Q := fun a => T ∩ A a) (fun a => (hAN a).2.1.sdiff hG) hOc
      (fun a => (sdiff_subset_sdiff_left (hAN a).1).trans hM₀W)
      (fun a x c hc => by
        obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_circleMap c
        obtain rfl : γ 1 = x := by simpa using hγ 0
        rw [← show FundamentalGroup.circleLoop γ = c from Path.ext (funext hγ)]
        refine (FundamentalGroup.circleLoop_homotopic_refl_iff γ).2 (hloops γ fun z => ?_)
        obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
        rw [hγ t]
        exact (hAN a).1 (hc t).1)
      (fun a b hab => (hAd hab).mono sdiff_subset sdiff_subset) hQc
      (fun a => hTs.mono inter_subset_left)
      (fun a p hp => ⟨hp.1.2, (hTW hp.1.1).1 hp.2⟩)
      fun a => ⟨m, fun k => {p ∈ C k | C k ⊆ A a}, fun k => by
        by_cases hk : C k ⊆ A a
        · simpa [hk] using hC k
        · simpa [hk] using isPreconnected_empty, by
        ext p
        simp only [mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hpT, hpA⟩, hpW⟩
          obtain ⟨k, hk⟩ := mem_iUnion.1 (hCeq.subset ⟨hpT, (hTW hpT).1 hpW⟩)
          exact ⟨k, hk, hcomp a k ⟨p, hk, hpA⟩⟩
        · rintro ⟨k, hp, hk⟩
          have hp' := hCeq.symm.subset (mem_iUnion.2 ⟨k, hp⟩)
          exact ⟨⟨hp'.1, hk hp⟩, (hTW hp'.1).2 hp'.2⟩⟩
  refine ⟨N ∩ ⋃ a, A a, V, k₀, hN.inter (isOpen_iUnion fun a => (hAN a).2.1), fun p hp => ?_,
    fun p hp => ?_, hV, hVW, fun p hp => ?_, hk₀, fun p hp => ?_, hVloops⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hTA hp)
    exact ⟨hQN (mem_iUnion.2 ⟨a, hp, ha⟩), mem_iUnion.2 ⟨a, ha⟩⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hp.2
    exact (hAN a).1 ha
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hp.1.2
    exact hNV a ⟨hp.1.1, ha, hp.2⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hTA hp.1)
    exact hQk ⟨mem_iUnion.2 ⟨a, hp.1, ha⟩, (hTW hp.1).2 hp.2⟩

end DiscEmbedding
