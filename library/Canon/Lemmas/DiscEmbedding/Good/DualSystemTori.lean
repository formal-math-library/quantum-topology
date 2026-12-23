/-
Dual systems from dual tori.
-/
import Canon.Lemmas.DiscEmbedding.Good.DualSystem

/-!
# Dual systems from dual tori

The dual tori of attached discs, moved down to a deep enough level, are punctured dual tori in any
set off the discs and off what lies below them which holds these levels away from the periods, as
soon as their curves are null-homotopic there.  The tori may be repeated, one for each crossing.

## Main results

* `DiscEmbedding.DualTori.exists_dualSystem_of_subset`: in a set which holds the deep levels.
* `DiscEmbedding.DualTori.exists_dualSystem`: in the whole complement.
-/

open Set Complex
open scoped Manifold

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] {ι κ : Type*} {X : Set M} {D : PlumbedDiscs J M ι}

/-- **Dual systems from dual tori**: in a set off the discs and off what lies below them which
holds the deep levels off the periods, with both curves null-homotopic. -/
theorem DualTori.exists_dualSystem_of_subset (T : DualTori J X D) (g : κ → ι) {W : Set M}
    (hW : W ⊆ (J.interior M \ X) \ D.support) (N : ℝ)
    (hmem : ∀ i z w, w.re ≤ N → z ∉ gaussLattice → T.torus i (z, w) ∈ W)
    (hnull : ∀ i w, w.re ≤ N → IsNullIn W (T.torus i) (I / 2) 1 w ∧
      IsNullIn W (T.torus i) (1 / 2) I w) :
    ∃ (S : DualSystem J W κ) (N' : ℝ), N' ≤ 0 ∧
      ∀ k z w, S.torus k (z, w) = T.torus (g k) (z, w + N') := by
  have hlow : ∀ w : ℂ, w.re ≤ 0 →
      (w + (min N 0 : ℝ)).re ≤ 0 ∧ (w + (min N 0 : ℝ)).re ≤ N := fun w hw => by
    rw [add_re, ofReal_re]
    constructor <;> linarith [min_le_left N 0, min_le_right N 0]
  refine ⟨{
    torus := fun k p => T.torus (g k) (p.1, (min N 0 : ℝ) + p.2)
    isTube := fun k => (T.isTube (g k)).translate_snd _
    mem_iff := fun k z w hw => ?_
    thin := fun K hK hKc => ?_
    eq_or_ne := fun i k => ?_
    null_fst := fun k w hw => ?_
    null_snd := fun k w hw => ?_ }, min N 0, min_le_right _ _, fun k z w => by rw [add_comm w]⟩
  · rw [add_comm]
    refine ⟨fun h hz => (hW h).2 ?_, hmem _ z _ (hlow w hw).2⟩
    rw [((T.isTube (g k)).eq_iff (z, w + (min N 0 : ℝ)) (0, w + (min N 0 : ℝ))).2
      ⟨rfl, by simpa using gaussLattice.neg_mem hz⟩]
    exact mem_iUnion.2 ⟨g k, T.mem_disc _ _ (hlow w hw).1⟩
  · obtain ⟨N₁, hN₁⟩ := T.thin K (fun x hx => (hW (hK hx)).1) hKc
    refine ⟨N₁ - min N 0, fun k z w hw => hN₁ _ z _ ?_⟩
    rw [add_re, ofReal_re]
    linarith
  · by_cases h : g i = g k
    · exact Or.inl (by rw [h])
    · exact Or.inr fun p q hp => T.disjoint _ _ h _ _ (by rw [add_comm]; exact (hlow p.2 hp).1)
  · obtain ⟨γ, hγ, hn⟩ := (hnull (g k) _ (hlow w hw).2).1
    exact ⟨γ, fun s => by rw [hγ, add_comm w], hn⟩
  · obtain ⟨γ, hγ, hn⟩ := (hnull (g k) _ (hlow w hw).2).2
    exact ⟨γ, fun s => by rw [hγ, add_comm w], hn⟩

/-- **Dual systems from dual tori** in the complement of the discs and of what lies below them. -/
theorem DualTori.exists_dualSystem (T : DualTori J X D) (g : κ → ι) (N : ℝ)
    (hnull : ∀ i w, w.re ≤ N →
      IsNullIn ((J.interior M \ X) \ D.support) (T.torus i) (I / 2) 1 w ∧
      IsNullIn ((J.interior M \ X) \ D.support) (T.torus i) (1 / 2) I w) :
    ∃ (S : DualSystem J ((J.interior M \ X) \ D.support) κ) (N' : ℝ), N' ≤ 0 ∧
      ∀ k z w, S.torus k (z, w) = T.torus (g k) (z, w + N') :=
  T.exists_dualSystem_of_subset g subset_rfl (min N 0)
    (fun i z w hw hz => ⟨⟨(T.isTube i).mem_interior _, T.notMem i _⟩, fun h =>
      hz (T.mem_support i z w (hw.trans (min_le_right _ _)) h)⟩)
    fun i w hw => hnull i w (hw.trans (min_le_left _ _))

end DiscEmbedding

end
