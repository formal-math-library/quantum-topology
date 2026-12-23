/-
The splitting number is the minimum of changes of mixed crossings in one diagram.
-/
import Canon.Lemmas.Checks.Splitting.CommonDiagram
import Canon.Lemmas.Checks.Splitting.OneDiagram
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Vassiliev.ResolutionDiagram

/-!
# The second form of the splitting number

The splitting number of a link is defined by sequences of changes of mixed crossings with isotopies
in between.  All changes of such a sequence can be made in one diagram of the link, so the splitting
number is also the minimum, over all diagrams of the link, of the number of mixed crossings whose
change produces a completely split link.

## Main results

* `Checks.SplittingNumber.exists_crossingChanges_of_sequence`: a sequence of changes can be made in
  one diagram.
* `Checks.SplittingNumber.splittingNumber_eq_iInf_crossingChanges`: the second form of the splitting
  number.
-/

open scoped Manifold
open Metric Diagram Knot Knot.Link

namespace Checks.SplittingNumber

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ} {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The mixed crossings of a code are those at the mixed crossings of its plane diagram. -/
theorem isMixedCrossing_iff_mem (hm : P.IsMarking o D comp par) (c : P.Crossing) :
    P.IsMixedCrossing c ↔ D (comp (c, 0)) (par (c, 0)) ∈ mixedCrossings D := by
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  rw [isMixedCrossing_iff, ← e.injective.ne_iff, he, he]
  refine ⟨fun h => ⟨_, _, _, _, rfl, (hm.apply_eq c).symm, h⟩,
    fun ⟨i, j, s, t, h1, h2, hij⟩ h => ?_⟩
  have h3 := D.sameParam_or_sameParam (hm.apply_eq c) h1 (hm.not_sameParam c)
  have h4 := D.sameParam_or_sameParam (hm.apply_eq c) h2 (hm.not_sameParam c)
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> apply hij <;> rw [h3.1, h4.1]
  · exact h
  · exact h.symm

/-- Changing mixed crossings of a plane diagram is changing mixed crossings of its code. -/
theorem exists_crossingChanges {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X ⊆ mixedCrossings D) :
    ∃ (P : PD) (o : P.Orientation) (S : Finset P.Crossing), P.Presents o D ∧
      (P.crossingChanges S).Presents (o.crossingChanges S) (D.switch X) ∧
        (∀ c ∈ S, P.IsMixedCrossing c) ∧ S.card = X.ncard := by
  classical
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_marking D
  have hmark : P.IsMarking o D comp par := hm
  let S : Finset P.Crossing := Finset.univ.filter fun c => D (comp (c, 0)) (par (c, 0)) ∈ X
  have hS : ∀ c, c ∈ S ↔ D (comp (c, 0)) (par (c, 0)) ∈ X := fun c => by simp [S]
  refine ⟨P, o, S, ⟨comp, par, hmark⟩, ⟨comp, par, hmark.crossingChanges (D' := D.switch X)
    (fun _ _ => rfl) S fun c => ?_⟩,
    fun c hc => (isMixedCrossing_iff_mem hmark c).2 (hX ((hS c).1 hc)), ?_⟩
  · rw [PlaneDiagram.switch_isOver_iff, hS, hmark.apply_eq c]
    exact and_iff_right (hmark.mem_crossings (c, 1))
  · have h1 : (fun c : P.Crossing => D (comp (c, 0)) (par (c, 0))) '' (S : Set P.Crossing) = X := by
      ext x
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨c, hc, rfl⟩
        exact (hS c).1 hc
      · obtain ⟨c, -, rfl⟩ := hmark.bijOn.surjOn (mixedCrossings_subset D (hX hx))
        exact ⟨c, (hS c).2 hx, rfl⟩
    rw [← h1, Set.InjOn.ncard_image (hmark.bijOn.injOn.mono (Set.subset_univ _)),
      Set.ncard_coe_finset]

/-- **One change of a mixed crossing** in terms of plane diagrams: a plane diagram of `K` gives,
with one mixed crossing changed, a diagram of `K'` up to the numbering of the components. -/
theorem exists_switch_of_isMixedCrossingChange (h : IsMixedCrossingChange K K') :
    ∃ (D : PlaneDiagram n) (q : EuclideanSpace ℝ (Fin 2))
      (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (τ : Equiv.Perm (Fin n)),
      q ∈ mixedCrossings D ∧ K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧
        (D.switch {q}).IsDiagramOf L' ∧ K'.IsotopicB (L'.reindex τ).toSphere := by
  obtain ⟨P, o, c, hc, ⟨L, hKL, D, ⟨comp, par, hm⟩, hDL⟩, ⟨L₁, hKL₁, h1⟩⟩ := h
  obtain ⟨D', hcurve, hov, hm'⟩ := hm.exists_crossingChange c
  have hD' : D' = D.switch {D (comp (c, 0)) (par (c, 0))} := by
    refine PlaneDiagram.ext (fun i t => hcurve i t) fun i t => ?_
    rw [PlaneDiagram.switch_isOver_iff, hov, Set.mem_singleton_iff]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    by_cases h2 : D i t = D (comp (c, 0)) (par (c, 0))
    · rw [h2]
      exact hm.mem_crossings (c, 0)
    · obtain ⟨j, u, h3, h4⟩ := D.isOver_crossing (h.2 h2)
      exact D.mem_crossings h3 h4
  obtain ⟨L', hL'⟩ := D'.exists_isProjectionOf
  have h2 : (P.crossingChange c).IsDiagramOf (o.crossingChange c) L' :=
    ⟨D', ⟨comp, par, hm'⟩, hL'.isDiagramOf⟩
  obtain ⟨τ, hτ⟩ := h2.equivalent h1
  exact ⟨D, _, L, L', τ, (isMixedCrossing_iff_mem hm c).1 hc, hKL, hDL, hD' ▸ hL'.isDiagramOf,
    hKL₁.trans hτ.toSphere.symm⟩

/-- Changing crossings commutes with renumbering the components. -/
theorem switch_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin 2))) : (D.switch X).reindex σ = (D.reindex σ).switch X :=
  PlaneDiagram.ext (fun _ _ => rfl) fun i t => by
    rw [PlaneDiagram.switch_isOver_iff, D.crossings_reindex]
    rfl

/-- **A sequence of changes in one plane diagram.**  The first and the last link of a sequence of
`b` changes of mixed crossings have plane diagrams that differ by changes of at most `b` mixed
crossings. -/
theorem exists_switch_of_sequence (b : ℕ)
    (f : Fin (b + 1) → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hf : ∀ i : Fin b, IsMixedCrossingChange (f i.castSucc) (f i.succ)) :
    ∃ (F : PlaneDiagram n) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (σ : Equiv.Perm (Fin n)),
      X ⊆ mixedCrossings F ∧ X.ncard ≤ b ∧ (f 0).IsotopicB L.toSphere ∧ F.IsDiagramOf L ∧
        (F.switch X).IsDiagramOf L' ∧ (f (Fin.last b)).IsotopicB (L'.reindex σ).toSphere := by
  induction b with
  | zero =>
    obtain ⟨L, hL⟩ := exists_isotopic_toSphere (f 0)
    obtain ⟨F, hF⟩ := L.exists_isDiagramOf
    exact ⟨F, ∅, L, L, 1, Set.empty_subset _, by simp, hL, hF, by rwa [F.switch_empty], hL⟩
  | succ b ih =>
    obtain ⟨F, X, L, L', σ, hX, hXb, hL, hF, hF', hL'⟩ :=
      ih (fun i => f i.castSucc) fun i => hf i.castSucc
    obtain ⟨D, q, M, M', τ, hq, hM, hD, hD', hM'⟩ :=
      exists_switch_of_isMixedCrossingChange (hf (Fin.last b))
    have h1 : (M.reindex σ⁻¹).IsotopicB L' := by
      have h2 := (isotopic_of_isotopic_toSphere_both hM hL').reindex σ⁻¹
      rwa [reindex_reindex, mul_inv_cancel, reindex_one] at h2
    have h2 : (D.reindex σ⁻¹).IsDiagramOf L' := by
      obtain ⟨N, hN, hN'⟩ := hD.reindex σ⁻¹
      exact ⟨N, h1.symm.trans hN, hN'⟩
    have h3 : {q} ⊆ mixedCrossings (D.reindex σ⁻¹) := by
      obtain ⟨i, j, s, t, h4, h5, hij⟩ := hq
      refine Set.singleton_subset_iff.2 ⟨σ i, σ j, s, t, ?_, ?_, σ.injective.ne hij⟩
      · exact (congrFun (congrArg D (σ.symm_apply_apply i)) s).trans h4
      · exact (congrFun (congrArg D (σ.symm_apply_apply j)) t).trans h5
    obtain ⟨F', X', hX', hb, h4, h5⟩ :=
      exists_common_diagram (D := F.switch X) (P := X) hF' h2 hX h3
    refine ⟨F', X', L, M'.reindex σ⁻¹, σ * τ, hX', ?_, hL, h4 L ?_, h5 _ ?_, ?_⟩
    · rw [Set.ncard_singleton] at hb
      exact hb.trans (Nat.succ_le_succ hXb)
    · rwa [F.switch_switch_self]
    · rw [← switch_reindex]
      exact hD'.reindex σ⁻¹
    · rwa [reindex_reindex, inv_mul_cancel_left]

/-- **A sequence of changes in one diagram.**  A sequence of `b` changes of mixed crossings, with
isotopies in between, leads from `K` to `K'` only if some diagram of `K` with at most `b` mixed
crossings changed is a diagram of `K'`. -/
theorem exists_crossingChanges_of_sequence (b : ℕ)
    (f : Fin (b + 1) → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hf : ∀ i : Fin b, IsMixedCrossingChange (f i.castSucc) (f i.succ)) :
    ∃ (P : PD) (o : P.Orientation) (S : Finset P.Crossing), (∀ c ∈ S, P.IsMixedCrossing c) ∧
      S.card ≤ b ∧ P.IsDiagramOfSphere o (f 0) ∧
        (P.crossingChanges S).IsDiagramOfSphere (o.crossingChanges S) (f (Fin.last b)) := by
  obtain ⟨F, X, L, L', σ, hX, hb, hL, hF, hF', hL'⟩ := exists_switch_of_sequence b f hf
  obtain ⟨P, o, S, h1, h2, h3, h4⟩ := exists_crossingChanges hX
  have h5 : (P.crossingChanges S).IsDiagramOf (o.crossingChanges S) L' := ⟨_, h2, hF'⟩
  exact ⟨P, o, S, h3, h4.trans_le hb, ⟨L, hL, F, h1, hF⟩, L'.reindex σ, hL', h5.reindex σ⟩

/-- **The second form of the splitting number.**  The splitting number of `K` is the minimum, over
all diagrams of `K`, of the number of changes of mixed crossings in the diagram that produce a
completely split link. -/
theorem splittingNumber_eq_iInf_crossingChanges
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.splittingNumber = ⨅ (P : PD) (o : P.Orientation) (S : Finset P.Crossing)
      (_ : P.IsDiagramOfSphere o K) (_ : ∀ c ∈ S, P.IsMixedCrossing c)
      (_ : ∃ K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
        (P.crossingChanges S).IsDiagramOfSphere (o.crossingChanges S) K' ∧
          ∃ k, K'.IsSplitUnionOfKnots k), (S.card : ℕ∞) := by
  refine le_antisymm ?_ (le_iInf₂ fun b hb => ?_)
  · simp only [le_iInf_iff]
    rintro P o S h hS ⟨K', h', k, hk⟩
    exact le_card_of_crossingChanges S hS h h' hk
  · obtain ⟨f, rfl, hf, σ, hσ⟩ := hb
    obtain ⟨P, o, S, hS, hb, h, h'⟩ := exists_crossingChanges_of_sequence b f hf
    refine le_trans ?_ (Nat.cast_le.2 hb)
    exact iInf_le_of_le P <| iInf_le_of_le o <| iInf_le_of_le S <| iInf_le_of_le h <|
      iInf_le_of_le hS <| iInf_le_of_le ⟨_, h', _, hσ⟩ le_rfl

end Checks.SplittingNumber
