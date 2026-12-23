/-
Discs on framed circles, built one circle after another.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Radii
import Canon.Lemmas.DiscEmbedding.Grope.DiscUnion
import Canon.Lemmas.DiscEmbedding.Grope.StageStep
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction
import Canon.Lemmas.DiscEmbedding.Proofs.Good.RimTwist

/-!
# Discs crossing only themselves on given framed circles

Let each of finitely many framed circles in a closed set `X` bound a plumbed disc with dual torus
off `X` and any compact set negligible there which meets `X` in the other circles only.  Then the
circles bound discs one after another, each made negligible off the earlier ones: together they
cross only themselves and are negligible off `X`.

## Main results

* `DiscEmbedding.exists_selfDiscs_of_step`: the discs.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  [T2Space M] [LocallyPathConnectedSpace M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

omit [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M] [T2Space M]
  [LocallyPathConnectedSpace M] in
/-- Discs attached to a set meet it in their rims only. -/
theorem PlumbedDiscs.AttachedTo.support_inter_subset {ι : Type*} {D : PlumbedDiscs J M ι}
    {X : Set M} (h : D.AttachedTo X) : D.support ∩ X ⊆ ⋃ i, D.rim i := by
  rintro y ⟨hy, hyX⟩
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
  exact mem_iUnion.2 ⟨i, x, mem_sphere_zero_iff_norm.2 ((h i x hx).1 hyX), rfl⟩

/-- **Discs one after another.**  Each circle bounding a disc with dual torus off `X` and what is
negligible there, meeting `X` in the other circles only, the circles bound discs which cross only
themselves and are negligible off `X`.  The collars are the frames `T k j` along the circles, `j`
a turn number. -/
theorem exists_selfDiscs_of_step (hdim : Module.finrank ℝ EM = 4) {X : Set M} (hXc : IsClosed X)
    (hc : IsPathConnected (J.interior M \ X)) {κ : Type*} [Finite κ] {C : κ → ℂ × ℂ → M}
    (hline : ∀ k (s : ℝ), C k ((s : ℂ), 0) ∈ X)
    (hdisj : Pairwise fun k l => ∀ s t : ℝ, C k ((s : ℂ), 0) ≠ C l ((t : ℂ), 0))
    (T : κ → ℤ → ℂ × ℂ → M) (hT : ∀ k j (s : ℝ), T k j ((s : ℂ), 0) = C k ((s : ℂ), 0))
    (step : ∀ k (E : Set M), IsCompact E → IsNegligible (J.interior M \ X) E →
      IsPathConnected (J.interior M \ (X ∪ E)) →
      E ∩ X ⊆ ⋃ l ∈ ({k}ᶜ : Set κ), range (fun s : ℝ => C l ((s : ℂ), 0)) →
      ∃ (D : PlumbedDiscs J M PUnit) (j : ℤ), D.AttachedTo (X ∪ E) ∧
        D.HasCollar () (T k j) ∧ D.PreservesOrientation ν o ∧
        Nonempty (DualTori J (X ∪ E) D)) :
    ∃ (D : PlumbedDiscs J M κ) (j : κ → ℤ), (∀ pq ∈ D.pairs, pq.1.1 = pq.2.1) ∧
      D.AttachedTo X ∧ D.PreservesOrientation ν o ∧
      (∀ k, D.HasCollar k (T k (j k))) ∧
      IsNegligible (J.interior M \ X) D.support ∧
      IsPathConnected ((J.interior M \ X) \ D.support) := by
  classical
  -- the discs of finitely many circles
  suffices ∀ t : Finset κ, ∃ (D : κ → PlumbedDiscs J M PUnit) (j : κ → ℤ),
      (∀ k ∈ t, (D k).AttachedTo X ∧ (D k).HasCollar () (T k (j k)) ∧
        (D k).PreservesOrientation ν o) ∧
      (∀ k ∈ t, ∀ l ∈ t, k ≠ l → Disjoint (D k).support (D l).support) ∧
      IsNegligible (J.interior M \ X) (⋃ k ∈ t, (D k).support) ∧
      IsPathConnected ((J.interior M \ X) \ ⋃ k ∈ t, (D k).support) by
    cases nonempty_fintype κ
    obtain ⟨D, j, hD, hd, hneg, hpc⟩ := this Finset.univ
    simp only [Finset.mem_univ, iUnion_true, true_implies] at hD hd hneg hpc
    have hd' : Pairwise fun k l => Disjoint (D k).support (D l).support := fun k l h => hd k l h
    obtain ⟨E, hE, hEr, hEs, -⟩ := PlumbedDiscs.exists_iUnion D hd'
    rw [← hEs] at hneg hpc
    refine ⟨E, j, fun pq hpq => ?_, fun k x hx => ?_, fun k p hp => ?_, fun k => ?_, hneg, hpc⟩
    · by_contra hne
      have he := E.plumbed pq hpq 0 0 (by simpa using E.radius_pos) (by simpa using E.radius_pos)
      rw [add_zero, sheetFlip_zero, add_zero, hE, hE] at he
      obtain ⟨h1, h2⟩ := E.norm_pairs pq hpq
      exact disjoint_left.1 (hd' hne)
        (mem_iUnion.2 ⟨(), pq.1.2, mem_closedBall_zero_iff.2 (by linarith [E.radius_pos]), rfl⟩)
        (mem_iUnion.2 ⟨(), pq.2.2, mem_closedBall_zero_iff.2 (by linarith [E.radius_pos]),
          he.symm⟩)
    · rw [hE]
      exact (hD k).1 () x hx
    · rw [hE]
      exact (hD k).2.2 () p ⟨hp.1, ball_subset_ball (hEr k) hp.2⟩
    · obtain ⟨δ, hδ, h⟩ := (hD k).2.1
      exact ⟨δ, hδ, by rw [hE]; exact h⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have : ∀ k, ∃ (D : PlumbedDiscs J M PUnit) (j : ℤ),
        D.HasCollar () (T k j) := fun k => by
      obtain ⟨D, j, -, h, -⟩ := step k ∅ isCompact_empty (isNegligible_empty _)
        (by simpa using hc) (by simp)
      exact ⟨D, j, h⟩
    choose D j _ using this
    exact ⟨D, j, by simp, by simp, by simpa using isNegligible_empty _, by simpa using hc⟩
  | @insert k t hk ih =>
    obtain ⟨D, j, hD, hd, hneg, hpc⟩ := ih
    set E : Set M := ⋃ l ∈ t, (D l).support
    have hEc : IsCompact E := t.finite_toSet.isCompact_biUnion fun l _ => (D l).isCompact_support
    have hrim : ∀ {D₀ : PlumbedDiscs J M PUnit} {l : κ} {i : ℤ},
        D₀.HasCollar () (T l i) →
        (⋃ u, D₀.rim u) = range fun s : ℝ => C l ((s : ℂ), 0) := fun {D₀ l i} h => by
      rw [show (⋃ u, D₀.rim u) = D₀.rim () from subset_antisymm (iUnion_subset fun _ => subset_rfl)
        (subset_iUnion D₀.rim ()), h.rim_eq]
      simp [hT]
    have hEX : E ∩ X ⊆ ⋃ l ∈ ({k}ᶜ : Set κ), range (fun s : ℝ => C l ((s : ℂ), 0)) := by
      rintro y ⟨hy, hyX⟩
      obtain ⟨l, hl, hy⟩ := mem_iUnion₂.1 hy
      refine mem_iUnion₂.2 ⟨l, fun e : l = k => hk (e ▸ hl), ?_⟩
      rw [← hrim (hD l hl).2.1]
      exact (hD l hl).1.support_inter_subset ⟨hy, hyX⟩
    have hYE : (J.interior M \ X) \ E = J.interior M \ (X ∪ E) := Set.sdiff_sdiff
    rw [hYE] at hpc
    obtain ⟨D₀, i, hX₀, hC₀, ho₀, ⟨DT⟩⟩ := step k E hEc hneg hpc hEX
    obtain ⟨D₁, K, -, -, hmove, hX₁, ho₁, -, -, hneg₁⟩ :=
      DT.exists_isNegligible_moved hdim ho₀ (hXc.union hEc.isClosed) hX₀ hpc
    have hC₁ : D₁.HasCollar () (T k i) := hmove.hasCollar hC₀
    have hrimX : ∀ y ∈ ⋃ u, D₁.rim u, y ∈ X ∧ y ∉ E := by
      rw [hrim hC₁]
      rintro _ ⟨s, rfl⟩
      refine ⟨hline k s, fun hm => ?_⟩
      obtain ⟨l, hl, r, hr⟩ := mem_iUnion₂.1 (hEX ⟨hm, hline k s⟩)
      exact hdisj hl r s hr
    have hX₁' : D₁.AttachedTo X := fun u x hx => ⟨fun h => (hX₁ u x hx).1 (Or.inl h), fun h =>
      (hrimX _ (mem_iUnion.2 ⟨u, x, mem_sphere_zero_iff_norm.2 h, rfl⟩)).1⟩
    have hoff : Disjoint D₁.support E := disjoint_left.2 fun y hy hyE =>
      (hrimX y (hX₁.support_inter_subset ⟨hy, Or.inr hyE⟩)).2 hyE
    have hoff' : ∀ l ∈ t, Disjoint D₁.support (D l).support := fun l hl =>
      hoff.mono_right (subset_biUnion_of_mem (u := fun l => (D l).support) hl)
    have hupd : ∀ l ∈ t, update D k D₁ l = D l ∧ update j k i l = j l := fun l hl =>
      have hne : l ≠ k := fun e => hk (e ▸ hl)
      ⟨update_of_ne hne .., update_of_ne hne ..⟩
    have hE' : ⋃ l ∈ insert k t, (update D k D₁ l).support = E ∪ D₁.support := by
      rw [Finset.set_biUnion_insert, update_self, union_comm]
      exact congrArg (· ∪ _) (iUnion₂_congr fun l hl => by rw [(hupd l hl).1])
    refine ⟨update D k D₁, update j k i, fun l hl => ?_, fun l hl l' hl' hne => ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.1 hl with e | hl
      · rw [e, update_self, update_self]
        exact ⟨hX₁', hC₁, ho₁⟩
      · rw [(hupd l hl).1, (hupd l hl).2]
        exact hD l hl
    · rcases Finset.mem_insert.1 hl with e | hl <;>
        rcases Finset.mem_insert.1 hl' with e' | hl'
      · exact (hne (e.trans e'.symm)).elim
      · rw [e, update_self, (hupd _ hl').1]
        exact hoff' _ hl'
      · rw [e', update_self, (hupd _ hl).1]
        exact (hoff' _ hl).symm
      · rw [(hupd _ hl).1, (hupd _ hl').1]
        exact hd _ hl _ hl' hne
    · rw [hE']
      rw [← hYE] at hneg₁
      exact hneg.union hneg₁
    · rw [hE', show (J.interior M \ X) \ (E ∪ D₁.support) =
        (J.interior M \ (X ∪ E)) \ D₁.support by simp only [Set.sdiff_sdiff, union_assoc]]
      exact D₁.isPathConnected_diff_support_of_isOpen
        ((J.isOpen_interior (n := ∞) (by simp)).sdiff (hXc.union hEc.isClosed))
        hX₁.rim_notMem hpc

end DiscEmbedding
