/-
Thin balls cut along a normal fibred submanifold and normal product discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.FrontierPieces
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.SquareArcs
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Vertical.SquarePieces
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Transport

/-!
# The cutting along a submanifold and squares in it

In thin slabs the frontier of a normal fibred submanifold and normal product discs inside it are
products over chords, and in the balls they fall into walls.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsNormalFibred.exists_cutting`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] {P C : Set X} {m : ℕ}
  {D : DiscSystem P m}

/-- **The cutting.**  In thin slabs a normal fibred submanifold is a product up to height two,
its frontier and squares in its interior are products of chords, and in the balls these fall into
walls. -/
theorem IsNormalFibred.exists_cutting (hX : IsPared P) (hD : D.IsPrime)
    (hC : D.IsNormalFibred C) {l : ℕ} {q : Fin l → C(I × I, X)}
    (hq : IsBandFamily P (fun i : Fin 0 => i.elim0) q) (hn : ∀ j, IsNormalSquare D (q j))
    (hqC : ∀ j, range (q j) ⊆ interior C)
    (hqA : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1))) :
    ∃ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1),
      (∀ i z (t : ℝ), |t| ≤ 2 →
        ((D.thin h0 h1).slab i (z, t) ∈ C ↔ z ∈ D.middleTrace C i)) ∧
      ∃ K : Chords (D.thin h0 h1) (frontier C ∪ ⋃ j, range (q j)), Nonempty (Walls K) := by
  classical
  obtain ⟨k₀, a, H, hfr⟩ := exists_isBandFamily_frontier hX.subset_boundary hC.isFibred hq hqC
  choose η₀ J₀ using fun j => (hn j).exists_squareCrossings
  -- one width for all
  obtain ⟨ε, h0, h4, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ j, 2 * ε ≤ η₀ j := by
    have hev : ∀ᶠ ε : ℝ in 𝓝 0, ε ≤ 1 / 4 ∧ ∀ j, 2 * ε ≤ η₀ j := by
      refine (eventually_le_nhds (by norm_num)).and (Filter.eventually_all.2 fun j => ?_)
      have hpos := (J₀ j).some.width_pos
      filter_upwards [eventually_le_nhds (half_pos hpos)] with ε hε
      linarith
    obtain ⟨ε, hε, hpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨ε, hpos, hε.1, hε.2⟩
  have h1 : ε < 1 := by linarith
  have habs : ∀ t : ℝ, |t| ≤ 2 → |ε * t| ≤ 2 * ε := fun t ht => by
    rw [abs_mul, abs_of_pos h0]
    nlinarith
  refine ⟨ε, h0, h1, fun i z t ht => hC.thin_slab_mem_iff h0 h1 i z (by nlinarith), ?_⟩
  let J := fun j => (J₀ j).some
  have hk : ∀ i, D.sides i ≠ 0 := fun i => by have := hD.two_le_sides i; omega
  -- the chords of the frontier
  let T : Fin m → Set (closedBall (0 : ℂ) 1) := D.middleTrace (frontier C)
  let κ₁ := Σ i, ↥(connectedComponentIn (T i) '' T i)
  let κ := κ₁ ⊕ Σ j, (J j).times
  have : ∀ i, Finite ↥(connectedComponentIn (T i) '' T i) := fun i =>
    (hC.finite_chords i).to_subtype
  have : ∀ j, Finite (J j).times := fun j => (J j).finite.to_subtype
  have harc : ∀ k : κ₁, ∃ β : C(I, closedBall (0 : ℂ) 1), IsEmbedding β ∧ range β = k.2.1 ∧
      β 0 ∈ D.edges k.1 ∧ β 1 ∈ D.edges k.1 ∧
      β 1 ∉ connectedComponentIn (D.edges k.1) (β 0) ∧
      ∀ s, ‖(β s : ℂ)‖ = 1 → s = 0 ∨ s = 1 := by
    rintro ⟨i, _, z, hz, rfl⟩
    exact hC.chord i z hz
  choose β hβ hβr hβ0 hβ1 hβne hβrim using harc
  have hβT : ∀ k u, D.slab k.1 (β k u, 0) ∈ frontier C := fun k u => by
    obtain ⟨z, hz, e⟩ := k.2.2
    exact connectedComponentIn_subset (T k.1) z (((hβr k).trans e.symm).subset (mem_range_self u))
  let di : κ → Fin m := Sum.elim (fun k => k.1) fun k => (J k.1).disc k.2
  let α : κ → C(I, closedBall (0 : ℂ) 1) := Sum.elim β fun k => (J k.1).chord k.2
  have hw := fun j => (J j).apply_times
  have hsquare : ∀ i z (t : ℝ), |t| ≤ 2 → ((D.thin h0 h1).slab i (z, t) ∈ ⋃ j, range (q j) ↔
      ∃ k : Σ j, (J j).times, (J k.1).disc k.2 = i ∧ z ∈ range ((J k.1).chord k.2)) := by
    intro i z t ht
    show D.slab i (z, ε * t) ∈ _ ↔ _
    simp only [mem_iUnion, (J _).slab_mem_range_iff ((habs t ht).trans (hεη _))]
    exact ⟨fun ⟨j, w, h⟩ => ⟨⟨j, w⟩, h⟩, fun ⟨⟨j, w⟩, h⟩ => ⟨j, w, h⟩⟩
  have hfront : ∀ i z (t : ℝ), |t| ≤ 2 → ((D.thin h0 h1).slab i (z, t) ∈ frontier C ↔
      ∃ k : κ₁, k.1 = i ∧ z ∈ range (β k)) := by
    intro i z t ht
    refine (hC.slab_mem_frontier_iff i z (lt_of_le_of_lt (habs t ht) (by linarith))).trans ?_
    constructor
    · intro hz
      refine ⟨⟨i, _, z, hz, rfl⟩, rfl, ?_⟩
      rw [hβr]
      exact mem_connectedComponentIn hz
    · rintro ⟨k, rfl, u, rfl⟩
      exact hβT k u
  -- the chords are apart
  have hsub : ∀ j, range (q j) ⊆ (frontier C)ᶜ := fun j x hx hfx => hfx.2 (hqC j hx)
  have hdis : Pairwise fun k k' => di k = di k' → Disjoint (range (α k)) (range (α k')) := by
    rintro (k | ⟨j, w⟩) (k' | ⟨j', w'⟩) hne e <;> rw [disjoint_left] <;>
      rintro z ⟨u, rfl⟩ ⟨v, hv⟩
    · obtain ⟨i, Q, z, hz, rfl⟩ := k
      obtain ⟨i', Q', z', hz', rfl⟩ := k'
      obtain rfl : i = i' := e
      refine hne (congrArg Sum.inl ?_)
      congr 1
      refine Subtype.ext ?_
      have h1 := (hβr ⟨i, _, z, hz, rfl⟩).subset (mem_range_self u)
      have h2 := (hβr ⟨i, _, z', hz', rfl⟩).subset ⟨v, hv⟩
      exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    · refine hsub j' ⟨(_, v), hw j' w' v⟩ ?_
      have := hβT k u
      simp only [di, Sum.elim_inl, Sum.elim_inr, α] at e hv this
      rwa [← e, hv]
    · refine hsub j ⟨(_, u), hw j w u⟩ ?_
      have := hβT k' v
      simp only [di, Sum.elim_inl, Sum.elim_inr, α] at e hv this
      rwa [e, ← hv]
    · refine disjoint_left.1 ((J j).disjoint_range_chord hq (J j') (fun h h' => ?_) e)
        (mem_range_self u) ⟨v, hv⟩
      subst h
      exact hne (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext h'))))
  have him : ∀ k u, u = 0 ∨ u = 1 → 0 < ((α k u : ℂ) ^ D.sides (di k)).im := by
    rintro (k | ⟨j, w⟩) u hu
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hfr.symm.subset (hβT k u))
      obtain ⟨p, hp⟩ := hi
      have hP : D.slab k.1 (β k u, 0) ∈ P := (D.slab_mem_iff _ _).2 (by
        rcases hu with rfl | rfl
        exacts [hβ0 k, hβ1 k])
      refine im_pow_pos_of_slab_mem (hk _) (t := 0) ⟨hP, ?_⟩
      show D.slab k.1 (β k u, 0) ∉ parabolic P
      rw [← hp] at hP ⊢
      exact (H.annulus_end i (((H.annulus i).2.2 p).1 hP)).2
    · exact (J j).im_pow_chord_pos hq w (hk _) hu
  have hemb : ∀ k, IsEmbedding (α k) := by
    rintro (k | ⟨j, w⟩)
    · exact hβ k
    · exact (J j).isEmbedding_chord (hq.square j).1.injective w
  have hrim : ∀ k u, ‖(α k u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1 := by
    rintro (k | ⟨j, w⟩) u
    · refine ⟨hβrim k u, ?_⟩
      rintro (rfl | rfl)
      exacts [(hβ0 k).1, (hβ1 k).1]
    · exact (J j).norm_chord_eq_one_iff hq w u
  obtain ⟨K⟩ := exists_straight_chords (D.thin h0 h1)
    (S := frontier C ∪ ⋃ j, range (q j)) di α hemb hrim hdis (fun i z t ht => by
      rw [mem_union, hfront i z t ht, hsquare i z t ht]
      exact (Sum.exists (p := fun k : κ => di k = i ∧ z ∈ range (α k))).symm)
    (fun k u hu => him k u hu) (by
      rintro (k | ⟨j, w⟩)
      exacts [hβne k, (J j).notMem_component w])
  refine ⟨K, ?_⟩
  -- the squares in the balls
  have hQ : ∀ j, IsClosed (range (q j)) := fun j => (isCompact_range (q j).continuous).isClosed
  have hQd : ∀ j j', j ≠ j' → Disjoint (range (q j)) (range (q j')) := fun j j' h =>
    hq.disjoint (i := Sum.inr j) (j := Sum.inr j') fun h' => h (Sum.inr_injective h')
  have hQF : Disjoint (frontier C) (⋃ j, range (q j)) := disjoint_iUnion_right.2 fun j =>
    disjoint_right.2 fun x hx => hsub j hx
  obtain ⟨n₁, c₁, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := hC.exists_frontier_pieces hX H hfr h0 h1 h4
    (isClosed_iUnion_of_finite hQ) rfl hQF K
  have hpieces : ∀ j, ∃ (n : ℕ) (c : Fin n → C(I × I, X)), (∀ p, IsEmbedding (c p)) ∧
      (∀ p x, c p x ∈ P ↔ x.2 = 0 ∨ x.2 = 1) ∧
      (⋃ p, range (c p)) = range (q j) ∩ (D.thin h0 h1).cut ∧
      (Pairwise fun p p' => Disjoint (range (c p)) (range (c p'))) ∧
      (∀ p x i b z, c p x = (D.thin h0 h1).side i b z → x.1 = 0 ∨ x.1 = 1) ∧
      (∀ p x, c p x ∈ parabolic P → x.1 = 0 ∨ x.1 = 1) ∧
      (∀ p u, u = 0 ∨ u = 1 → K.IsRawEnd (c p) u) ∧
      ∀ p, ∃ d : closedBall (0 : ℂ) 1 × ℝ → X, IsEmbedding d ∧ range d ⊆ (D.thin h0 h1).cut ∧
        IsOpen (Subtype.val ⁻¹' range d : Set (D.thin h0 h1).cut) ∧
        (range fun z => d (z, 0)) = range (c p) := fun j => by
    refine (J j).exists_pieces hX hq (hqA j) h0 h1 (hεη j)
      (R := frontier C ∪ ⋃ j' ∈ {j' | j' ≠ j}, range (q j'))
      (isClosed_frontier.union ((toFinite _).isClosed_biUnion fun j' _ => hQ j')) ?_ ?_ K
    · ext x
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro (h | ⟨j', h⟩)
        · exact Or.inr (Or.inl h)
        · by_cases e : j' = j
          · exact Or.inl (e ▸ h)
          · exact Or.inr (Or.inr ⟨j', e, h⟩)
      · rintro (h | h | ⟨j', -, h⟩)
        exacts [Or.inr ⟨j, h⟩, Or.inl h, Or.inr ⟨j', h⟩]
    · refine disjoint_union_right.2 ⟨(hQF.mono_right (subset_iUnion _ j)).symm, ?_⟩
      exact disjoint_iUnion₂_right.2 fun j' hj' => hQd j j' (Ne.symm hj')
  choose n c b1 b2 b3 b4 b5 b6 b7 b8 using hpieces
  let ι := Fin n₁ ⊕ Σ j, Fin (n j)
  let e := (Finite.equivFin ι).symm
  let cc : ι → C(I × I, X) := Sum.elim c₁ fun p => c p.1 p.2
  refine K.nonempty_walls (fun p => cc (e p)) (fun p => ?_) (fun p x => ?_) ?_ ?_
    (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · rcases e p with p' | p'
    exacts [a1 p', b1 _ p'.2]
  · rcases e p with p' | p'
    exacts [a2 p' x, b2 _ p'.2 x]
  · rw [e.surjective.iUnion_comp fun p => range (cc p), iUnion_sum, union_inter_distrib_right,
      iUnion_inter]
    simp only [cc, Sum.elim_inl, Sum.elim_inr, a3]
    rw [iUnion_sigma]
    simp only [b3]
  · intro p p' hne
    have hne' : e p ≠ e p' := e.injective.ne hne
    show Disjoint (range (cc (e p))) (range (cc (e p')))
    generalize e p = x, e p' = y at hne'
    rcases x with x | ⟨j, x⟩ <;> rcases y with y | ⟨j', y⟩
    · exact a4 fun h => hne' (congrArg Sum.inl h)
    · exact hQF.mono ((subset_iUnion _ x).trans (a3.subset.trans inter_subset_left))
        ((subset_iUnion _ y).trans ((b3 j').subset.trans
          (inter_subset_left.trans (subset_iUnion (fun j => range (q j)) j'))))
    · exact (hQF.mono ((subset_iUnion _ y).trans (a3.subset.trans inter_subset_left))
        ((subset_iUnion _ x).trans ((b3 j).subset.trans
          (inter_subset_left.trans (subset_iUnion (fun j => range (q j)) j))))).symm
    · by_cases hj : j = j'
      · subst hj
        exact b4 j fun h => hne' (congrArg Sum.inr (congrArg (Sigma.mk j) h))
      · exact (hQd j j' hj).mono ((subset_iUnion _ x).trans ((b3 j).subset.trans inter_subset_left))
          ((subset_iUnion _ y).trans ((b3 j').subset.trans inter_subset_left))
  · rcases e p with p' | p'
    exacts [a5 p', b5 _ p'.2]
  · rcases e p with p' | p'
    exacts [a6 p', b6 _ p'.2]
  · rcases e p with p' | p'
    exacts [a7 p', b7 _ p'.2]
  · rcases e p with p' | p'
    exacts [a8 p', b8 _ p'.2]

end SkeinStructure.Guts.DiscSystem

end
