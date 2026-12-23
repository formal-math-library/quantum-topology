/-
Disjoint topological simple closed curves of a closed surface are moved to smooth ones together.
-/
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.Intersection

/-!
# Smoothing disjoint simple closed curves together

## Main results

* `Surface.exists_homeomorph_forall_image_eq_range`: finitely many disjoint simple closed curves of
  a closed smooth surface are carried to smooth curves by a homeomorphism that moves every set by
  an isotopy.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M]

/-- Finitely many disjoint curves are made smooth together by a homeomorphism that moves every
set by an isotopy. -/
theorem exists_homeomorph_forall_image_eq_range {n : ℕ} {a : Fin n → Set M}
    (ha : ∀ i, IsSimpleClosedCurve (a i)) (hd : Pairwise (Disjoint on a)) :
    ∃ (F : M ≃ₜ M) (x : Fin n → Canon.SimpleClosedCurve (𝓡 2) M),
      (∀ K, IsotopicWithCompactSupport K (F '' K)) ∧ ∀ i, F '' a i = (x i).range := by
  classical
  suffices H : ∀ A : Finset (Fin n), ∃ F : M ≃ₜ M, (∀ K, IsotopicWithCompactSupport K (F '' K)) ∧
      ∀ i ∈ A, ∃ x : Canon.SimpleClosedCurve (𝓡 2) M, F '' a i = x.range by
    obtain ⟨F, hF, hA⟩ := H Finset.univ
    choose x hx using fun i => hA i (Finset.mem_univ i)
    exact ⟨F, x, hF, hx⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨.refl M, fun K => by simpa using IsotopicWithCompactSupport.refl K, by simp⟩
  | @insert p A _ ih =>
    obtain ⟨F, hF, hA⟩ := ih
    have hclosed : IsClosed (⋃ i ∈ {i | i ≠ p}, F '' a i) :=
      (Set.toFinite _).isClosed_biUnion fun i _ => by
        obtain ⟨η, hη, hr⟩ := (ha i).image F.isEmbedding
        exact hr ▸ (isCompact_range hη.continuous).isClosed
    have hdisj : Disjoint (F '' a p) (⋃ i ∈ {i | i ≠ p}, F '' a i) :=
      disjoint_iUnion₂_right.2 fun i hi => (disjoint_image_iff F.injective).2 (hd hi).symm
    obtain ⟨x, G, hG, h0, hfix, h1⟩ :=
      exists_isotopy_image_eq_smooth hclosed ((ha p).image F.isEmbedding) hdisj
    refine ⟨F.trans (G 1), fun K => ?_, fun i hi => ?_⟩
    · rw [show ⇑(F.trans (G 1)) = ⇑(G 1) ∘ ⇑F from rfl, image_comp]
      exact (hF K).trans (IsotopicWithCompactSupport.of_family G hG h0 isCompact_univ
        (fun _ y hy => absurd trivial hy) _)
    · rw [show ⇑(F.trans (G 1)) = ⇑(G 1) ∘ ⇑F from rfl, image_comp]
      rcases eq_or_ne i p with rfl | hne
      · exact ⟨x, h1⟩
      · obtain ⟨y, hy⟩ := hA i ((Finset.mem_insert.1 hi).resolve_left hne)
        refine ⟨y, Eq.trans ?_ hy⟩
        exact (EqOn.image_eq (f₂ := id) fun z hz =>
          hfix 1 z (mem_biUnion (s := {i | i ≠ p}) hne hz)).trans (image_id _)

end Surface

end
