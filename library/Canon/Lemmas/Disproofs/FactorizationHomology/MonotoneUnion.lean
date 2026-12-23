import Canon.Lemmas.Disproofs.FactorizationHomology.RadialHomeomorph

/-!
# Increasing unions of open cells

A space that is the union of an increasing sequence of open subspaces, each homeomorphic to a
finite-dimensional normed space `E`, is homeomorphic to `E`.  This is a theorem of Morton Brown.

## Main results

* `Disproofs.nonempty_homeomorph_of_isOpenEmbedding`: the theorem for open embeddings of `E`.
* `Disproofs.nonempty_homeomorph_iUnion`: the theorem for subspaces.
-/

open Set Metric Filter Topology

namespace Disproofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {X : Type*} [TopologicalSpace X]

/-- An open embedding in a space exhausted by open cells can be changed outside a ball so that the
image of a larger ball contains a given compact set. -/
theorem exists_isOpenEmbedding_eqOn_closedBall {h : ℕ → E → X} (hh : ∀ i, IsOpenEmbedding (h i))
    (hm : Monotone fun i => range (h i)) (hX : ⋃ i, range (h i) = univ) {e : E → X}
    (he : IsOpenEmbedding e) {m : ℕ} (hem : range e ⊆ range (h m)) {r r' : ℝ} (hr : 0 < r)
    (hrr' : r < r') {C : Set X} (hC : IsCompact C) :
    ∃ (e' : E → X) (m' : ℕ), IsOpenEmbedding e' ∧ range e' ⊆ range (h m') ∧
      EqOn e' e (closedBall 0 r) ∧ C ⊆ e' '' ball 0 r' := by
  obtain ⟨m₁, hm₁⟩ := hC.elim_directed_cover _ (fun i => (hh i).isOpen_range)
    (hX ▸ subset_univ C) hm.directed_le
  let m' := max m m₁
  have hC' : C ⊆ range (h m') := hm₁.trans (hm (le_max_right _ _))
  choose j hj using fun x => hm (le_max_left m m₁) (hem ⟨x, rfl⟩)
  have hj' : h m' ∘ j = e := funext hj
  have hje : IsOpenEmbedding j := .of_comp _ (hh m') (hj' ▸ he)
  obtain ⟨ψ, hψ, hψC⟩ := exists_homeomorph_eqOn_closedBall hje hr hrr'
    ((hh m').isInducing.isCompact_preimage_iff hC' |>.2 hC)
  refine ⟨h m' ∘ ψ ∘ j, m', (hh m').comp (ψ.isOpenEmbedding.comp hje), range_comp_subset_range _ _,
    fun x hx => ?_, fun y hy => ?_⟩
  · exact (congrArg (h m') (hψ x hx)).trans (hj x)
  · obtain ⟨v, rfl⟩ := hC' hy
    obtain ⟨x, hx, hxv⟩ := hψC hy
    exact ⟨x, hx, congrArg (h m') hxv⟩

omit [NormedSpace ℝ E] [ProperSpace E] in
/-- A sequence of open embeddings of `E`, each equal to the previous one on a ball, whose images
exhaust the space, gives a homeomorphism. -/
theorem nonempty_homeomorph_of_seq {e : ℕ → E → X} (he : ∀ i, IsOpenEmbedding (e i))
    (hs : ∀ i : ℕ, EqOn (e (i + 1)) (e i) (closedBall 0 (i + 1)))
    (hX : ∀ y, ∃ i : ℕ, y ∈ e i '' closedBall 0 (i + 1)) : Nonempty (E ≃ₜ X) := by
  have key {i j : ℕ} (hij : i ≤ j) : EqOn (e j) (e i) (closedBall 0 (i + 1)) := by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j hij ih =>
      exact fun x hx => (hs j (closedBall_subset_closedBall (by gcongr) hx)).trans (ih hx)
  let f : E → X := fun x => e ⌈‖x‖⌉₊ x
  have hf {i : ℕ} : EqOn f (e i) (closedBall 0 (i + 1)) := fun x hx => by
    have hx' := mem_closedBall_zero_iff.1 hx
    rcases le_total i ⌈‖x‖⌉₊ with h | h
    · exact key h hx
    · exact (key h (mem_closedBall_zero_iff.2 ((Nat.le_ceil _).trans (by linarith)))).symm
  have hn (x : E) : f =ᶠ[𝓝 x] e ⌈‖x‖⌉₊ := by
    refine hf.eventuallyEq_of_mem (mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall)
    exact mem_ball_zero_iff.2 ((Nat.le_ceil ‖x‖).trans_lt (by linarith))
  have hfo : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_iff_continuousAt.2 fun x =>
        ((he _).continuous.continuousAt).congr (hn x).symm
    · intro x y hxy
      have hz {z : E} {i : ℕ} (h : ⌈‖z‖⌉₊ ≤ i) : z ∈ closedBall (0 : E) (i + 1) :=
        mem_closedBall_zero_iff.2 ((Nat.ceil_le.1 h).trans (by linarith))
      rw [hf (hz (le_max_left _ ⌈‖y‖⌉₊)), hf (hz (le_max_right ⌈‖x‖⌉₊ _))] at hxy
      exact (he _).injective hxy
    · rw [isOpenMap_iff_nhds_le]
      intro x
      rw [map_congr (hn x), (he _).map_nhds_eq]
  refine ⟨hfo.isEmbedding.toHomeomorphOfSurjective fun y => ?_⟩
  obtain ⟨i, x, hx, rfl⟩ := hX y
  exact ⟨x, hf hx⟩

/-- **An increasing union of open cells is an open cell**, the cells given by open embeddings. -/
theorem nonempty_homeomorph_of_isOpenEmbedding {g : ℕ → E → X} (hg : ∀ i, IsOpenEmbedding (g i))
    (hm : Monotone fun i => range (g i)) (hX : ⋃ i, range (g i) = univ) : Nonempty (E ≃ₜ X) := by
  let K (i : ℕ) : Set X := ⋃ m ∈ Finset.range (i + 1), g m '' closedBall 0 i
  have hK (i : ℕ) : IsCompact (K i) := (Finset.range (i + 1)).isCompact_biUnion fun m _ =>
    (isCompact_closedBall 0 _).image (hg m).continuous
  let P := {e : E → X // IsOpenEmbedding e ∧ ∃ m, range e ⊆ range (g m)}
  have step (i : ℕ) (e : P) : ∃ e' : P, EqOn e'.1 e.1 (closedBall 0 (i + 1)) ∧
      K i ⊆ e'.1 '' ball 0 (i + 1 + 1) := by
    obtain ⟨m, hem⟩ := e.2.2
    obtain ⟨e', m', h₁, h₂, h₃, h₄⟩ := exists_isOpenEmbedding_eqOn_closedBall hg hm hX e.2.1 hem
      (r := i + 1) (r' := i + 1 + 1) (by positivity) (by linarith) (hK i)
    exact ⟨⟨e', h₁, m', h₂⟩, h₃, h₄⟩
  choose F hF hFK using step
  let e : ℕ → P := fun i => Nat.rec ⟨g 0, hg 0, 0, subset_rfl⟩ F i
  refine nonempty_homeomorph_of_seq (e := fun i => (e i).1) (fun i => (e i).2.1)
    (fun i => hF i (e i)) fun y => ?_
  obtain ⟨m, v, rfl⟩ : ∃ m, y ∈ range (g m) := mem_iUnion.1 (hX ▸ mem_univ y)
  let i := max m ⌈‖v‖⌉₊
  refine ⟨i + 1, ?_⟩
  have hy : g m v ∈ K i := mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2
    (Nat.lt_succ_of_le (le_max_left _ _)))) ⟨v, mem_closedBall_zero_iff.2
      (Nat.ceil_le.1 (le_max_right _ _)), rfl⟩
  refine image_mono ?_ (hFK i (e i) hy)
  rw [Nat.cast_add_one]
  exact ball_subset_closedBall

/-- **An increasing union of open cells is an open cell.** -/
theorem nonempty_homeomorph_iUnion {U : ℕ → Set X} (hU : ∀ i, IsOpen (U i)) (hm : Monotone U)
    (h : ∀ i, Nonempty (E ≃ₜ U i)) : Nonempty (E ≃ₜ (⋃ i, U i : Set X)) := by
  let g (i : ℕ) : E → (⋃ i, U i : Set X) := inclusion (subset_iUnion U i) ∘ (h i).some
  have hg (i : ℕ) : range (g i) = Subtype.val ⁻¹' U i := by
    rw [range_comp, (h i).some.surjective.range_eq, image_univ, range_inclusion]
    rfl
  refine nonempty_homeomorph_of_isOpenEmbedding (g := g) (fun i => ?_) ?_ ?_
  · exact .of_comp _ (isOpen_iUnion hU).isOpenEmbedding_subtypeVal
      ((hU i).isOpenEmbedding_subtypeVal.comp (h i).some.isOpenEmbedding)
  · simp only [hg]
    exact fun i j hij => preimage_mono (hm hij)
  · simp only [hg, ← preimage_iUnion, Subtype.coe_preimage_self]

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
