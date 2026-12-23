import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Clasper.YTreeCompare
import Canon.Manifold3.FiniteType

/-!
# Y-graphs as embedded copies of the flat Y-clasper

A Y-graph with an atlas of star charts, whatever its twists, is the image of the flat Y-clasper
under an embedding of the region covered by its charts; the solid tori of the atlas are the images
of those of the flat Y-clasper, some of them run backwards.  Conversely every embedding of that
region carries the flat Y-clasper to a Y-graph.

## Main definitions and results

* `Clasper.flatYDomain`: the region covered by the charts of the flat Y-clasper.
* `Clasper.flatYTube c`: its solid torus at the node (`c.1 = false`) or around the leaf
  (`c.1 = true`) at the slot `c.2`, extended to all of `ℝ × ℂ`.
* `Clasper.GraphClasper.IsSurgeryTube.exists_flatYModel`: every Y-graph is an embedded copy.
* `Clasper.exists_isYGraph_isSurgeryTube`: every embedded copy is a Y-graph.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- The region covered by the star charts of the flat Y-clasper. -/
def flatYDomain : Set (ℝ × ℂ) := ⋃ c, flatYChart c '' chartDomain c

/-- The place of the flat Y-clasper with a given kind (`false` for the node, `true` for a leaf)
and slot. -/
def flatYPlace : Bool × Fin 3 ≃ Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 :=
  (Equiv.prodComm _ _).trans flatYEnds.symm

/-- The solid torus of the flat Y-clasper at a place, extended to the whole of `ℝ × ℂ` by the
radial compression of the disc coordinate. -/
def flatYTube (c : Bool × Fin 3) : ℝ × ℂ → ℝ × ℂ :=
  placeTube flatYChart discCompress (flatYPlace c)

/-- The extended solid tori lie in the region covered by the charts. -/
theorem flatYTube_mem_flatYDomain (c : Bool × Fin 3) (p : ℝ × ℂ) :
    flatYTube c p ∈ flatYDomain :=
  mem_iUnion.2 ⟨endConstituent (flatYPlace c),
    mem_image_of_mem _ (slotRot_stdTube_discMap_mem isDiscCompression_discCompress _ _)⟩

/-- The region covered by the charts of the flat Y-clasper is open. -/
theorem isOpen_flatYDomain : IsOpen flatYDomain :=
  IsAtlas.isOpen_iUnion_image (isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) (fun _ _ => id))

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Every Y-graph is an embedded copy of the flat Y-clasper.**  For a system of solid tori of a
Y-graph in the neighbourhood `U` there is a map which embeds the region covered by the charts of
the flat Y-clasper onto `U`, preserving orientation, and carries the solid tori of the flat
Y-clasper, numbered by `σ` and run backwards where `s` says so, to the given ones. -/
theorem GraphClasper.IsSurgeryTube.exists_flatYModel {γ : Set M} {G : GraphClasper o γ}
    (hY : G.IsYGraph) {U : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : G.IsSurgeryTube U κ) :
    ∃ (J : ℝ × ℂ → M) (σ : Bool × Fin 3 ≃ Fin G.numEdges × Bool) (s : Bool × Fin 3 → Bool),
      InjOn J flatYDomain ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J flatYDomain ∧
        (∀ y ∈ flatYDomain, stdOr.PreservesAt o J y) ∧ J '' flatYDomain = U ∧
        ∀ c t (w : ℂ), ‖w‖ ≤ 1 → κ (σ c) (t, w) = J (flatYTube c (Clasper.turn (s c) (t, w))) := by
  obtain ⟨hn, hl, hd, hc⟩ := hY
  obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, hat⟩ := G
  dsimp only at hn hl hd κ hκ ⊢
  subst hn hl hd
  have hne : ne = 3 := by
    obtain ⟨ends, -, -, -⟩ := hat
    have := Fintype.card_congr ends
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    omega
  subst hne
  obtain ⟨ends, twist, χ, hχ, rfl, hκf⟩ := hκ
  have hconn := hχ.connected_incidenceGraph hc
  -- the slot at the far end of the edge at each leaf
  have hr : ∀ l : Fin 3, ∃ k : Fin 3,
      (ends (Sum.inr (Sum.inr (0, k)))).1 = (ends (Sum.inl l)).1 := by
    intro l
    let y := ends.symm ((ends (Sum.inl l)).1, !(ends (Sum.inl l)).2)
    have hy1 : (ends y).1 = (ends (Sum.inl l)).1 := by simp [y]
    have hyne : y ≠ Sum.inl l := fun e => by
      have := congrArg (fun z => (ends z).2) e
      simp [y] at this
    obtain ⟨v, k, hvk⟩ := exists_node_of_connected_incidenceGraph hconn rfl Nat.one_pos l hy1 hyne
    obtain rfl : v = 0 := Subsingleton.elim _ _
    exact ⟨k, hvk ▸ hy1⟩
  choose r hr using hr
  have hrinj : Function.Injective r := fun l l' e => by
    have h2 : (ends (Sum.inl l')).1 = (ends (Sum.inl l)).1 := by rw [← hr l', ← e, hr l]
    rcases eq_or_eq_of_ends_fst_eq
      (a := Sum.inl l) (b := Sum.inr (Sum.inr (0, r l))) (by simp) (hr l) h2 with h | h
    · simpa using h.symm
    · exact absurd h (by simp)
  let πl : Fin 3 ≃ Fin 3 := (Equiv.ofBijective r (Finite.injective_iff_bijective.1 hrinj)).symm
  have hπ : ∀ k, r (πl k) = k := fun k =>
    (Equiv.ofBijective r (Finite.injective_iff_bijective.1 hrinj)).apply_symm_apply k
  have hinj : Function.Injective fun k : Fin 3 => (ends (Sum.inr (Sum.inr (0, k)))).1 := by
    intro k k' e
    obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.1 hrinj) k
    rcases eq_or_eq_of_ends_fst_eq (x := Sum.inr (Sum.inr ((0 : Fin 1), k')))
      (a := Sum.inl l) (b := Sum.inr (Sum.inr (0, r l))) (by simp) (hr l) (e.symm.trans (hr l))
      with h | h
    · exact absurd h (by simp)
    · simpa using h.symm
  -- the edge at a renumbered place
  have hg : ∀ x : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3,
      (ends (Sum.map πl (Sum.map (Equiv.refl (Fin 0)) (Prod.map (Equiv.refl (Fin 1)) id)) x)).1 =
        (ends (Sum.inr (Sum.inr (0, (flatYEnds x).1)))).1 := by
    rintro (k | d | ⟨v, k⟩)
    · show (ends (Sum.inl (πl k))).1 = (ends (Sum.inr (Sum.inr (0, k)))).1
      rw [← hr, hπ]
    · exact d.elim0
    · obtain rfl : v = 0 := Subsingleton.elim _ _
      rfl
  have hrel := hχ.relabel πl (Equiv.refl _) (Equiv.refl _)
    (edge' := fun e => edge (ends (Sum.inr (Sum.inr (0, e)))).1) (ends' := flatYEnds)
    (twist' := fun e => twist (ends (Sum.inr (Sum.inr (0, e)))).1)
    (fun x y => by rw [hg, hg]; exact hinj.eq_iff.symm) (fun x => by rw [hg])
    (fun x => by rw [hg])
  -- the flat Y-clasper with the same twists
  let S : Fin 3 ⊕ Fin 0 ⊕ Fin 1 → Bool :=
    Sum.elim (fun k => twist (ends (Sum.inr (Sum.inr (0, k)))).1) fun _ => false
  have hA := (isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) (fun _ _ => id)).turn S
  have hplace : (turnPlace S).trans flatYEnds = flatYEnds := by
    refine Equiv.ext fun x => ?_
    rcases x with l | d | ⟨v, k⟩
    · rfl
    · exact d.elim0
    · rfl
  have htw : turnTwist flatYEnds (fun _ => false) S =
      fun e => twist (ends (Sum.inr (Sum.inr (0, e)))).1 := by
    funext e
    show xor false (xor false (twist (ends (Sum.inr (Sum.inr (0, e)))).1)) = _
    simp
  rw [hplace, htw] at hA
  have : Nonempty M := ⟨χ (Sum.inr (Sum.inr 0)) 0⟩
  obtain ⟨J, hJ, hJinj, hJsm, hJor⟩ := hA.exists_comparison hrel
  have hdom : (⋃ c, (flatYChart c ∘ Clasper.turn (S c)) '' chartDomain c) = flatYDomain :=
    iUnion_congr fun c => by rw [image_comp, turn_image_chartDomain]
  rw [hdom] at hJinj hJsm hJor
  let πp : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 ≃ Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 :=
    Equiv.sumCongr πl (Equiv.refl _)
  refine ⟨J, flatYPlace.trans (πp.trans ends), fun c => S (endConstituent (flatYPlace c)), hJinj,
    fun y hy => (hJsm y hy).contMDiffWithinAt, hJor, ?_, ?_⟩
  · rw [← hdom, image_iUnion,
      ← (Equiv.sumCongr πl (Equiv.refl (Fin 0 ⊕ Fin 1))).surjective.iUnion_comp
        (fun c => χ c '' chartDomain c)]
    refine iUnion_congr fun c => ?_
    rcases c with k | d | v
    · rw [image_image]
      exact image_congr fun p hp => hJ (Sum.inl k) p hp
    · exact d.elim0
    · rw [image_image]
      exact image_congr fun p hp => hJ (Sum.inr (Sum.inr v)) p hp
  · intro c t w hw
    have hw' : ‖(Clasper.turn (S (endConstituent (flatYPlace c))) (t, w)).2‖ ≤ 1 := by
      rw [norm_turn_snd]
      exact hw
    show κ (ends (πp (flatYPlace c))) (t, w) = J (flatYTube c _)
    rw [hκf _ t w hw, flatYTube, placeTube, discMap, discCompress_of_norm_le_one hw']
    have hmem := slotRot_stdTube_mem_chartDomain_of_norm_le_two
      (flatYPlace c) t (hw.trans one_le_two)
    beta_reduce
    revert hmem
    generalize flatYPlace c = x
    rcases x with k | d | ⟨v, k⟩
    · intro hmem
      refine (hJ (Sum.inl k) _ hmem).symm.trans (congrArg J (congrArg (flatYChart _) ?_))
      show Clasper.turn (S (Sum.inl k)) (slotRot 0 (stdTube (t, w))) = _
      have h0 : ∀ p : ℝ × ℂ, slotRot 0 p = p := fun p => by simp [slotRot, slotDir]
      rw [h0, turn_stdTube]
      exact (h0 _).symm
    · exact d.elim0
    · exact fun hmem => (hJ (Sum.inr (Sum.inr v)) _ hmem).symm

omit [T2Space M] in
/-- **An embedded copy of the flat Y-clasper is a Y-graph.**  An orientation-preserving embedding
of the region covered by the charts of the flat Y-clasper gives a Y-graph for the empty link with
the images of its extended solid tori as a system of solid tori in the image of the region. -/
theorem exists_isYGraph_isSurgeryTube {J : ℝ × ℂ → M} (hinj : InjOn J flatYDomain)
    (hJ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J flatYDomain)
    (hor : ∀ y ∈ flatYDomain, stdOr.PreservesAt o J y) :
    ∃ (G : GraphClasper o (∅ : Set M)) (σ : Fin G.numEdges × Bool ≃ Bool × Fin 3),
      G.IsYGraph ∧ G.IsSurgeryTube (J '' flatYDomain) fun x => J ∘ flatYTube (σ x) := by
  have h₀ := isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) (fun _ _ => id)
  have hsub : ∀ c, ∀ p ∈ chartDomain c, flatYChart c p ∈ flatYDomain := fun c p hp =>
    mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩
  have h := h₀.mapOn (γ' := (∅ : Set M)) hsub
    (fun x hx => hJ.contMDiffAt (isOpen_flatYDomain.mem_nhds hx)) hinj hor
    (fun x _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) fun _ _ => Iff.rfl
  refine ⟨⟨3, 0, 1, 3, _, _, _, _, ⟨_, _, _, h⟩⟩, (Equiv.prodComm _ _), ⟨rfl, rfl, rfl, ?_⟩,
    flatYEnds, fun _ => false, fun c => J ∘ flatYChart c, h, ?_, fun x t w hw => ?_⟩
  · have hcar : (flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) (fun _ _ => id)).carrier ⊆
        flatYDomain := by
      refine Eq.trans_subset h₀.iUnion_image_stdStar.symm ?_
      exact iUnion_subset fun c => (image_mono (stdStar_subset_chartDomain c)).trans
        (subset_iUnion (fun c => flatYChart c '' chartDomain c) c)
    have himg := isConnected_flatY_carrier.image J (hJ.continuousOn.mono hcar)
    simp only [GraphClasper.carrier, image_union, image_iUnion] at himg ⊢
    exact himg
  · show J '' flatYDomain = _
    rw [flatYDomain, image_iUnion]
    exact iUnion_congr fun c => (image_comp J (flatYChart c) _).symm
  · show J (placeTube flatYChart discCompress (flatYEnds.symm (flatYEnds x)) (t, w)) = _
    rw [Equiv.symm_apply_apply, placeTube_of_norm_le_one _ isDiscCompression_discCompress x t hw]
    rfl

end Clasper

end
