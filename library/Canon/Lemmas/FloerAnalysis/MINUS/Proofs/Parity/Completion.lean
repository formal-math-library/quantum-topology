/-
Cut systems through given points and a given curve.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Value
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Cut systems with given incidences

A curve which does not separate a connected surface is a circle of a cut system, and a cut system
is moved, keeping a closed set which does not separate, until its circles pass through given
points.

## Main results

* `FloerAnalysis.MinusParity.exists_isCutSystem_range_eq`
* `FloerAnalysis.MinusParity.exists_isCutSystem_subset`
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MinusParity

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ} {σ : Fin n → SimpleClosedCurve (𝓡 2) F}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A circle has infinitely many points. -/
theorem infinite_range (g : SimpleClosedCurve (𝓡 2) F) : g.range.Infinite :=
  ((Ico_infinite (lt_add_one (0 : ℝ))).image (g.injOn_Ico 0)).mono (image_subset_range _ _)

/-- A curve which does not separate is the circle at any given place of a cut system. -/
theorem exists_isCutSystem_range_eq [PreconnectedSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (hσ : IsCutSystem σ) (i : Fin n) {L : SimpleClosedCurve (𝓡 2) F}
    (hL : IsPreconnected L.rangeᶜ) :
    ∃ θ : Fin n → SimpleClosedCurve (𝓡 2) F, IsCutSystem θ ∧ (θ i).range = L.range := by
  have h1 : IsPreconnected (univ \ (σ i).range) := by
    simpa [sdiff_eq] using hσ.isPreconnected_compl {i}
  obtain ⟨T, hT, -, him⟩ := isTwistEquivalentIn_of_isPreconnected_diff o isOpen_univ
    isPreconnected_univ (subset_univ (σ i).range) (subset_univ L.range) h1
    (by rwa [← compl_eq_univ_sdiff])
  obtain ⟨θ, hθ⟩ := exists_range_eq_image hT σ
  exact ⟨θ, isCutSystem_image hT hσ hθ, (hθ i).trans him⟩

/-- A cut system moved, keeping a closed set which does not separate, through given points. -/
theorem exists_isCutSystem_subset (hσ : IsCutSystem σ) {L : Set F} (hLc : IsClosed L)
    (hL : IsPreconnected Lᶜ) {P : Fin n → Set F} (hP : ∀ j, (P j).Finite)
    (hPd : Pairwise fun i j => Disjoint (P i) (P j)) (hPL : ∀ j, Disjoint (P j) L)
    (hσL : ∀ j, (P j).Nonempty → Disjoint (σ j).range L) :
    ∃ (θ : Fin n → SimpleClosedCurve (𝓡 2) F) (h : F → F), IsCutSystem θ ∧
      IsTwistGenerated (𝓡 2) h ∧ EqOn h id L ∧ (∀ j, (θ j).range = h '' (σ j).range) ∧
      ∀ j, P j ⊆ (θ j).range := by
  have hfin : {x : Fin n × F | x.2 ∈ P x.1}.Finite :=
    (finite_iUnion fun j => (hP j).image (Prod.mk j)).subset
      fun x hx => mem_iUnion.2 ⟨x.1, x.2, hx, rfl⟩
  suffices H : ∀ s : Finset (Fin n × F), (∀ x ∈ s, x.2 ∈ P x.1) →
      ∃ h : F → F, IsTwistGenerated (𝓡 2) h ∧ EqOn h id L ∧
        ∀ x ∈ s, x.2 ∈ h '' (σ x.1).range by
    obtain ⟨h, hh, hfix, hmem⟩ := H hfin.toFinset fun x hx => (Finite.mem_toFinset hfin).1 hx
    obtain ⟨θ, hθ⟩ := exists_range_eq_image hh σ
    exact ⟨θ, h, isCutSystem_image hh hσ hθ, hh, hfix, hθ, fun j q hq =>
      (hθ j).symm ▸ hmem (j, q) ((Finite.mem_toFinset hfin).2 hq)⟩
  classical
  intro s hs
  induction s using Finset.induction with
  | empty => exact ⟨id, .id, fun x _ => rfl, by simp⟩
  | insert a s has ih =>
    obtain ⟨h, hh, hfix, hmem⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨j, q⟩ := a
    have hq : q ∈ P j := hs (j, q) (Finset.mem_insert_self _ _)
    set S : Set F := Prod.snd '' (s : Set (Fin n × F)) with hS
    have hSfin : S.Finite := s.finite_toSet.image _
    have hqS : q ∉ S := by
      rintro ⟨⟨k, q'⟩, hk, rfl⟩
      rcases eq_or_ne k j with rfl | hkj
      · exact has hk
      · exact disjoint_left.1 (hPd hkj) (hs (k, q') (Finset.mem_insert_of_mem hk)) hq
    have hdis : Disjoint (h '' (σ j).range) L := disjoint_left.2 fun x ⟨y, hy, e⟩ hx =>
      disjoint_left.1 (hσL j ⟨q, hq⟩) hy ((hh.bijective.1 (e.trans (hfix hx).symm)) ▸ hx)
    obtain ⟨y, hy, hyS⟩ := (((infinite_range (σ j)).image hh.bijective.1.injOn)
      ).exists_notMem_finite hSfin
    obtain ⟨g, hg, hgy⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2)
      (hLc.isOpen_compl.sdiff hSfin.isClosed)
      (isPreconnected_diff_finite (E := EuclideanSpace ℝ (Fin 2))
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
        hLc.isOpen_compl hL hSfin)
      (x := y) (y := q) ⟨disjoint_left.1 hdis hy, hyS⟩ ⟨disjoint_left.1 (hPL j) hq, hqS⟩
    refine ⟨g ∘ h, (IsTwistGenerated.of_isotopy hg.isCompactlyIsotopicToId).comp hh,
      fun x hx => ?_, fun x hx => ?_⟩
    · show g (h x) = x
      rw [hfix hx]
      exact hg.apply_of_notMem fun h' => h'.1 hx
    · rw [image_comp]
      rcases Finset.mem_insert.1 hx with rfl | hxs
      · exact ⟨y, hy, hgy⟩
      · exact ⟨x.2, hmem x hxs, hg.apply_of_notMem fun h' => h'.2 ⟨x, hxs, rfl⟩⟩

/-- A cut system of a connected surface through given points. -/
theorem exists_isCutSystem_mem [PreconnectedSpace F] (hσ : IsCutSystem σ) {P : Fin n → Set F}
    (hP : ∀ j, (P j).Finite) (hPd : Pairwise fun i j => Disjoint (P i) (P j)) :
    ∃ θ : Fin n → SimpleClosedCurve (𝓡 2) F, IsCutSystem θ ∧ ∀ j, P j ⊆ (θ j).range := by
  obtain ⟨θ, -, hθ, -, -, -, hmem⟩ := exists_isCutSystem_subset hσ isClosed_empty
    (by rw [compl_empty]; exact isPreconnected_univ) hP hPd (fun _ => disjoint_empty _)
    fun _ _ => disjoint_empty _
  exact ⟨θ, hθ, hmem⟩

end FloerAnalysis.MinusParity
