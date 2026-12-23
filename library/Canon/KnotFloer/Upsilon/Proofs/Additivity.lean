/-
The levels that define Υ add under connected sums.
-/
import Canon.KnotFloer.Upsilon.Proofs.LevelClass
import Canon.Lemmas.Grid.ConnectedSum.LevelClass
import Canon.Lemmas.Grid.ConnectedSum.Merge
import Canon.Lemmas.Grid.TauFunction
import Canon.Lemmas.GridConcordance.Kunneth.BlockSumPresentation

/-!
# Levels and connected sums

A connected sum of two knots is presented by the corner sum of diagrams of the two, on which the
classes of the generators multiply.  So for `0 < t ≤ 2` weights at which the two knots have the
class of the generator add up to one at which the connected sum has it.

## Main results

* `Grid.exists_isCornerSum_presents`: the presentation.
* `Grid.hasLevelClass_of_isSphereConnectedSum`: the weights.
-/

open scoped Manifold

namespace Grid

open GridConcordance Grid.Diagram

variable {t : ℝ}

/-- The levels are kept by labelled grid moves between knot diagrams. -/
theorem hasLevelClass_iff_of_lMoveEquiv (ht : 0 < t) (ht2 : t ≤ 2) {n n' : ℕ} {G : Diagram n}
    {G' : Diagram n'} (hm : G.LMoveEquiv (fun _ => (0 : Fin 1)) G' (fun _ => 0))
    (hc : Fintype.card G.Component = 1) (μ : Fin n) (μ' : Fin n') (s : ℝ) :
    G.HasLevelClass μ t s ↔ G'.HasLevelClass μ' t s := by
  rw [show s = s + t / 2 * (0 : ℤ) by simp, Diagram.hasLevelClass_iff ht,
    Diagram.hasLevelClass_iff ht]
  refine exists_congr fun p => ?_
  have hj := levelOffset_add_one_le ht ht2 s p
  have key := (isFamilyKind_hasWeightFamily p hj).lMove hm (Fintype.equivFinOfCardEq hc)
    (fun c => Subsingleton.elim _ _) (m := fun _ => μ) (fun i => Subsingleton.elim _ _)
    (m' := fun _ => μ') (fun i => Subsingleton.elim _ _) (fun _ => 0) (0 + 1)
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · simpa using (key.1 (hz.hasWeightFamily hj _)).hasWeightCycle hj
  · simpa using (key.2 (hz.hasWeightFamily hj _)).hasWeightCycle hj

/-- A connected sum is presented by a corner sum of diagrams that move to presentations of the
two knots. -/
theorem exists_isCornerSum_presents
    {K K₁ K₂ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsSphereConnectedSum K₁ K₂ K) :
    ∃ (o k : ℕ) (_ : NeZero k) (G : Diagram (o + 1 + k)) (G₁ : Diagram (o + 1)) (g : Diagram k)
      (G₂ : Diagram (k + 1)), G.IsCornerSum G₁ g ∧ G.Presents K ∧ G₁.Presents K₁ ∧
        G₂.Presents K₂ ∧ g.LMoveEquiv (fun _ => (0 : Fin 1)) G₂ (fun _ => 0) := by
  obtain ⟨k₁, k₂, k', i₁, i₂, i, hs⟩ := hK
  have hK' : Knot.IsSphereConnectedSum K₁.reverse K₂.reverse K.reverse :=
    ⟨k₁.reverse, k₂.reverse, k'.reverse, i₁.reverse, i₂.reverse, i.reverse, hs.reverse⟩
  obtain ⟨n, G, -, hG⟩ := exists_presents_of_smooth le_rfl K₁.reverse
  obtain ⟨start, hst⟩ := presents_iff_exists_presentsAt.1 hG
  rw [show start = ![start 0] from funext fun j => by rw [Subsingleton.elim j 0]; rfl] at hst
  obtain ⟨o, F₁, c₁, hb₁, hF₁⟩ := hst.exists_isBlockLeft
  obtain ⟨n', G', -, hG'⟩ := exists_presents_of_smooth le_rfl K₂.reverse
  obtain ⟨m, rfl⟩ := hG'.exists_add_two
  obtain ⟨start', hst'⟩ := presents_iff_exists_presentsAt.1 hG'
  rw [show start' = ![start' 0] from funext fun j => by rw [Subsingleton.elim j 0]; rfl] at hst'
  obtain ⟨F₂, c₂, hb₂, hF₂⟩ := hst'.exists_isBlockRight
  have hP₁ : (swapMarks F₁).Presents K₁ := by simpa using presents_swapMarks hF₁.presents
  have hP₂ : (swapMarks F₂).Presents K₂ := by simpa using presents_swapMarks hF₂.presents
  obtain ⟨g, h0, hO, hX, hm⟩ :=
    exists_merge (G := swapMarks F₂) hb₂ (by omega) hP₂.comp_eq
  refine ⟨o, m + 2, inferInstance, _, swapMarks F₁, g, swapMarks F₂,
    isCornerSum_swapMarks_blockSum (G₁ := swapMarks F₁) (G₂ := swapMarks F₂) hb₁ hb₂ h0 hO hX,
    ?_, hP₁, hP₂, hm⟩
  have h := presents_swapMarks
    (presents_blockSum_of_isSphereConnectedSum hb₁ hb₂ hF₁.presents hF₂.presents hK')
  rwa [Knot.Link.reverse_reverse] at h

/-- **The weights of the classes of the generator add under connected sums.** -/
theorem hasLevelClass_of_isSphereConnectedSum (ht : 0 < t) (ht2 : t ≤ 2)
    {K K₁ K₂ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsSphereConnectedSum K₁ K₂ K) {n n₁ n₂ : ℕ} {H : Diagram n} {H₁ : Diagram n₁}
    {H₂ : Diagram n₂} (hH : H.Presents K) (hH₁ : H₁.Presents K₁) (hH₂ : H₂.Presents K₂)
    (μ : Fin n) (μ₁ : Fin n₁) (μ₂ : Fin n₂) {s₁ s₂ : ℝ} (h₁ : H₁.HasLevelClass μ₁ t s₁)
    (h₂ : H₂.HasLevelClass μ₂ t s₂) : H.HasLevelClass μ t (s₁ + s₂) := by
  obtain ⟨o, k, hk, G, G₁, g, G₂, hG, hP, hP₁, hP₂, hm⟩ := exists_isCornerSum_presents hK
  obtain ⟨e, -⟩ := hm.symm.exists_equiv (Fintype.equivFinOfCardEq hP₂.card_eq)
    fun c => Subsingleton.elim _ _
  have hg : Fintype.card g.Component = 1 := (Fintype.card_congr e).trans (Fintype.card_fin 1)
  refine (hasLevelClass_iff_of_presents ht ht2 hP hH _ μ _).1
    (hG.hasLevelClass hP.card_eq hP₁.card_eq hg ht.le ht2
      ((hasLevelClass_iff_of_presents ht ht2 hH₁ hP₁ μ₁ _ _).1 h₁)
      ((hasLevelClass_iff_of_lMoveEquiv ht ht2 hm hg 0 0 _).2
        ((hasLevelClass_iff_of_presents ht ht2 hH₂ hP₂ μ₂ 0 _).1 h₂)))

end Grid
