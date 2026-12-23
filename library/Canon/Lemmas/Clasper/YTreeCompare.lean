/-
Renumbering the pieces of an atlas of star charts; surgery on a connected clasper with one node
and three disk-leaves does not depend on the solid tori.
-/
import Canon.Lemmas.Clasper.AtlasCompare
import Canon.Lemmas.Clasper.YTree
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Clasper.IncidenceGraph

/-!
# Surgery on a node with three disk-leaves is independent of the solid tori

An atlas of star charts stays an atlas when the constituents and the edges are renumbered.
Together with the comparison of atlases of `Clasper.IsAtlas.exists_comparison` this reduces the
surgery along the solid tori of any atlas of a connected clasper with one node and three
disk-leaves to the surgery on the standard Y-tree in `ℝ × ℂ`, with its charts of disk-leaves
turned over where an edge is twisted; there the surgery is realised by the map of
`Clasper.exists_slotSurgery`.

## Main results

* `Clasper.IsAtlas.relabel`: renumbering the constituents and the edges of an atlas.
* `Clasper.exists_isAtlas_isTubeExchange_yTree`: the standard Y-tree with prescribed twists,
  its solid tori and a map realising the surgery along them.
* `Clasper.IsAtlas.slot_edge_injective`: in a connected surface with one node and three
  disk-leaves the three slots of the node carry three different edges.
* `Clasper.GraphClasper.IsSurgeryTube.exists_isTubeExchange_of_isTree`: strict tree claspers
  with at most one node are tame, in every oriented Hausdorff manifold; the surgery along every
  system of solid tori is realised inside the manifold.
* `Clasper.GraphClasper.isSurgeryResult_iff_of_numNodes_eq_one`: the results of surgery on a
  connected graph clasper with one node, three disk-leaves and no leaves are the copies of the
  manifold, for every system of solid tori.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

section Relabel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge edge' : Fin ne → Set M}
  {ends ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist twist' : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **Renumbering an atlas of star charts.**  Let the leaves, the disk-leaves and the nodes of a
surface with an atlas of star charts be renumbered by `πl`, `πd` and `πn`, the slots of the
nodes being kept.  Let `ends'`, `twist'` and `edge'` be incidences, twists and edges such that
two places have the same edge under `ends'` exactly when the renumbered places have the same
edge under `ends`, and such that the twist and the edge at a place under `ends'` are the twist
and the edge at the renumbered place.  Then the renumbered charts form an atlas of the
renumbered surface with the incidences `ends'` and the twists `twist'`. -/
theorem IsAtlas.relabel (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (πl : Fin nl ≃ Fin nl) (πd : Fin nd ≃ Fin nd) (πn : Fin nn ≃ Fin nn)
    (he : ∀ x y, (ends' x).1 = (ends' y).1 ↔
      (ends (Sum.map πl (Sum.map πd (Prod.map πn id)) x)).1 =
        (ends (Sum.map πl (Sum.map πd (Prod.map πn id)) y)).1)
    (ht : ∀ x, twist' (ends' x).1 =
      twist (ends (Sum.map πl (Sum.map πd (Prod.map πn id)) x)).1)
    (hedge : ∀ x, edge' (ends' x).1 =
      edge (ends (Sum.map πl (Sum.map πd (Prod.map πn id)) x)).1) :
    IsAtlas o γ (fun l => leaf (πl l)) (fun d => diskLeaf (πd d)) (fun v => node (πn v)) edge'
      ends' twist' (fun c => χ (Sum.map πl (Sum.map πd πn) c)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hdom : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn,
      chartDomain (Sum.map πl (Sum.map πd πn) c) = chartDomain c := by
    rintro (l | d | v) <;> rfl
  have hcon : ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      endConstituent (Sum.map πl (Sum.map πd (Prod.map πn id)) x) =
        Sum.map πl (Sum.map πd πn) (endConstituent x) := by
    rintro (l | d | ⟨v, k⟩) <;> rfl
  have hslot : ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3,
      endSlot (Sum.map πl (Sum.map πd (Prod.map πn id)) x) = endSlot x := by
    rintro (l | d | ⟨v, k⟩) <;> rfl
  have hcinj : Function.Injective (Sum.map πl (Sum.map πd πn)) :=
    πl.injective.sumMap (πd.injective.sumMap πn.injective)
  have hpinj : Function.Injective (Sum.map πl (Sum.map πd (Prod.map πn (id : Fin 3 → Fin 3)))) :=
    πl.injective.sumMap (πd.injective.sumMap (πn.injective.prodMap Function.injective_id))
  have hpsurj : Function.Surjective
      (Sum.map πl (Sum.map πd (Prod.map πn (id : Fin 3 → Fin 3)))) :=
    πl.surjective.sumMap (πd.surjective.sumMap (πn.surjective.prodMap Function.surjective_id))
  refine ⟨fun c => ?_, fun c p hp => ?_, fun l => h3 (πl l), fun d => h4 (πd d),
    fun v => h5 (πn v), fun x => ?_, fun c c' p p' hp hp' => ?_, fun l p hp => h8 (πl l) p hp,
    fun v p hp => h9 (πn v) p hp, fun d => h10 (πd d)⟩
  · rw [← hdom c]
    exact h1 _
  · rw [← hdom c] at hp
    exact h2 _ p hp
  · rw [hedge x, h6, hcon, hslot]
  · rw [← hdom c] at hp
    rw [← hdom c'] at hp'
    rw [h7 _ _ p p' hp hp']
    refine or_congr (and_congr_left fun _ => hcinj.eq_iff) ⟨?_, ?_⟩
    · rintro ⟨x, y, hxy, hee, hx, hy, q, hq, hp1, hp2⟩
      obtain ⟨x', rfl⟩ := hpsurj x
      obtain ⟨y', rfl⟩ := hpsurj y
      refine ⟨x', y', fun e => hxy (by rw [e]), (he x' y').2 hee,
        hcinj (by rw [← hcon, hx]), hcinj (by rw [← hcon, hy]), q, hq, ?_, ?_⟩
      · rw [hp1, hslot]
      · rw [hp2, hslot, ht]
    · rintro ⟨x', y', hxy, hee, rfl, rfl, q, hq, hp1, hp2⟩
      refine ⟨_, _, fun e => hxy (hpinj e), (he x' y').1 hee, hcon x', hcon y', q, hq, ?_, ?_⟩
      · rw [hp1, hslot]
      · rw [hp2, hslot, ← ht]

end Relabel

/-! ### The standard Y-tree with prescribed twists -/

section YModel

/-- **The standard Y-tree with prescribed twists.**  For every choice `tw` of twists of the
three edges there is an atlas of star charts of a node joined to three disk-leaves in `ℝ × ℂ`,
with the incidences `Clasper.yEnds` and the twists `tw`, together with its six solid tori, a map
that realises the surgery along them, and a compact subset of the neighbourhood covered by the
atlas outside which the map is the identity.  The charts are those of the flat Y-tree, the chart
of the disk-leaf at a twisted edge being turned over; the map is the one of
`Clasper.exists_slotSurgery`. -/
theorem exists_isAtlas_isTubeExchange_yTree (tw : Fin 3 → Bool) :
    ∃ (leaf₀ : Fin 0 → Set (ℝ × ℂ)) (diskLeaf₀ : Fin 3 → Set (ℝ × ℂ))
      (node₀ : Fin 1 → Set (ℝ × ℂ)) (edge₀ : Fin 3 → Set (ℝ × ℂ))
      (χ₀ : Fin 0 ⊕ Fin 3 ⊕ Fin 1 → ℝ × ℂ → ℝ × ℂ) (κ₀ ν₀ : Fin 3 × Bool → ℝ × ℂ → ℝ × ℂ)
      (f₀ : ℝ × ℂ → ℝ × ℂ) (K : Set (ℝ × ℂ)),
      IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
          (∅ : Set (ℝ × ℂ)) leaf₀ diskLeaf₀ node₀ edge₀ yEnds tw χ₀ ∧
        (∀ x t w, ‖w‖ ≤ 1 → κ₀ (yEnds x) (t, w) =
          χ₀ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) ∧
        IsTubeExchange
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
          κ₀ ν₀ f₀ ∧ IsCompact K ∧ K ⊆ ⋃ c, χ₀ c '' chartDomain c ∧
        ∀ p, p ∉ K → f₀ p = p := by
  have hA₀ := isAtlas_hexLattice (∅ : Set (ℝ × ℂ)) yEnds yDir yRe yIm (by decide)
    (fun l => l.elim0) (fun _ _ _ => notMem_empty _)
    (fun _ => ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => by simp⟩)
  let S : Fin 0 ⊕ Fin 3 ⊕ Fin 1 → Bool := Sum.elim (fun _ => false) (Sum.elim tw fun _ => false)
  have hA := hA₀.turn S
  have hplace : (turnPlace S).trans yEnds = yEnds := by
    refine Equiv.ext fun x => ?_
    rcases x with l | d | ⟨v, k⟩
    · exact l.elim0
    · rfl
    · rfl
  have htw : turnTwist yEnds (fun _ => false) S = tw := by
    funext e
    show xor false (xor (S (endConstituent (yEnds.symm (e, false))))
      (S (endConstituent (yEnds.symm (e, true))))) = tw e
    have e1 : yEnds.symm (e, false) = Sum.inr (Sum.inr (0, e)) := rfl
    have e2 : yEnds.symm (e, true) = Sum.inr (Sum.inl e) := rfl
    rw [e1, e2]
    show xor false (xor false (tw e)) = tw e
    simp
  rw [hplace, htw] at hA
  obtain ⟨f, hfS, hfout, hex⟩ := exists_slotSurgery
  obtain ⟨K, hK, hKN, hKid⟩ := exists_isCompact_slotSurgery
  have hex' : IsTubeExchange
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      slotTube slotNu f := isTubeRegluing_of_t2 hex
  let s : Fin 3 × Bool → Bool := fun z => z.2 && tw z.1
  refine ⟨_, _, _, _, _, _, _, f, ⋃ k : Fin 3, slotRot k '' K, hA, fun x t w _ => ?_,
    hex'.turn s, isCompact_iUnion fun k => hK.image
      (continuous_iff_continuousAt.2 fun z => (smoothPosAt_slotRot k z).continuousAt), ?_, ?_⟩
  · rcases x with l | d | ⟨v, k⟩
    · exact l.elim0
    · show slotTube (d, true) (Clasper.turn (true && tw d) (t, w)) =
        hexChart (yDir (Sum.inr (Sum.inl d))) (yRe (Sum.inr (Sum.inl d)))
          (yIm (Sum.inr (Sum.inl d))) (Clasper.turn (tw d) (slotRot 0 (stdTube (t, w))))
      rw [slotRot_zero, turn_stdTube, Bool.true_and, yChart_diskLeaf]
      rfl
    · show slotTube (k, false) (Clasper.turn (false && tw k) (t, w)) =
        hexChart (yDir (Sum.inr (Sum.inr v))) (yRe (Sum.inr (Sum.inr v)))
          (yIm (Sum.inr (Sum.inr v))) (Clasper.turn false (slotRot k (stdTube (t, w))))
      rw [yChart_node]
      rfl
  · intro p hp
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    have h1 := slotRot_image_subset_yTree_nhd k (image_mono hKN hk)
    rw [yTree_nhd] at h1
    obtain ⟨c, hc⟩ := mem_iUnion.1 h1
    refine mem_iUnion.2 ⟨c, ?_⟩
    rw [image_comp, turn_image_chartDomain]
    exact hc
  · intro p hp
    by_cases h : ∃ k, p ∈ slotRot k '' claspSupport
    · obtain ⟨k, hk⟩ := h
      rw [hfS k p hk]
      exact hKid k p fun h' => hp (mem_iUnion.2 ⟨k, h'⟩)
    · exact hfout p fun k hk => h ⟨k, hk⟩

end YModel

/-! ### The incidences of a connected surface with one node and three disk-leaves -/

section Incidences

/-- An edge has two ends: of three places with the same edge, two coincide. -/
theorem eq_or_eq_or_eq_of_edge_eq {nl nd nn ne : ℕ}
    (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    {x y z : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hxy : (ends x).1 = (ends y).1)
    (hyz : (ends y).1 = (ends z).1) : x = y ∨ y = z ∨ x = z := by
  have key : ∀ a b, (ends a).1 = (ends b).1 → (ends a).2 = (ends b).2 → a = b :=
    fun a b h1 h2 => ends.injective (Prod.ext h1 h2)
  rcases hx : (ends x).2 with _ | _ <;> rcases hy : (ends y).2 with _ | _ <;>
    rcases hz : (ends z).2 with _ | _
  all_goals first
    | exact Or.inl (key x y hxy (hx.trans hy.symm))
    | exact Or.inr (Or.inl (key y z hyz (hy.trans hz.symm)))
    | exact Or.inr (Or.inr (key x z (hxy.trans hyz) (hx.trans hz.symm)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {leaf : Fin 0 → Set M} {diskLeaf : Fin 3 → Set M} {node : Fin 1 → Set M}
  {edge : Fin 3 → Set M} {ends : Fin 0 ⊕ Fin 3 ⊕ Fin 1 × Fin 3 ≃ Fin 3 × Bool}
  {twist : Fin 3 → Bool} {χ : Fin 0 ⊕ Fin 3 ⊕ Fin 1 → ℝ × ℂ → M}

/-- **The shape of a connected surface with one node and three disk-leaves.**  If a surface with
an atlas of star charts, in a Hausdorff manifold, has one node, three disk-leaves, no leaves and
three edges, and is connected, then the three slots of the node carry three different edges: no
edge joins the node to itself, and each edge joins the node to a disk-leaf. -/
theorem IsAtlas.slot_edge_injective [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hc : IsConnected ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e)) :
    Function.Injective fun k : Fin 3 => (ends (Sum.inr (Sum.inr (0, k)))).1 := by
  have hconn := h.connected_incidenceGraph hc
  -- the edge at a disk-leaf has its other end at the node
  have hstep : ∀ d : Fin 3, ∃ k : Fin 3,
      (ends (Sum.inr (Sum.inl d))).1 = (ends (Sum.inr (Sum.inr (0, k)))).1 := by
    intro d
    obtain ⟨y, hy⟩ : ∃ y, y = ends.symm ((ends (Sum.inr (Sum.inl d))).1,
        !(ends (Sum.inr (Sum.inl d))).2) := ⟨_, rfl⟩
    have hy1 : (ends y).1 = (ends (Sum.inr (Sum.inl d))).1 := by rw [hy]; simp
    have hy2 : (ends y).2 = !(ends (Sum.inr (Sum.inl d))).2 := by rw [hy]; simp
    have hyx : y ≠ Sum.inr (Sum.inl d) := fun e => by
      rw [e] at hy2
      exact absurd hy2 (by simp)
    rcases y with l | d' | ⟨v, k⟩
    · exact l.elim0
    · exfalso
      -- the two disk-leaves are joined to each other only
      have hplaces : ∀ z, (ends z).1 = (ends (Sum.inr (Sum.inl d))).1 →
          z = Sum.inr (Sum.inl d) ∨ z = Sum.inr (Sum.inl d') := by
        intro z hz
        rcases eq_or_eq_or_eq_of_edge_eq ends hz hy1.symm with e | e | e
        · exact Or.inl e
        · exact absurd e.symm hyx
        · exact Or.inr e
      have hP : ∀ c c', (incidenceGraph ends).Adj c c' →
          (c = Sum.inr (Sum.inl d) ∨ c = Sum.inr (Sum.inl d')) →
          (c' = Sum.inr (Sum.inl d) ∨ c' = Sum.inr (Sum.inl d')) := by
        rintro c c' ⟨-, a, b, ha, hb, hab⟩ hcP
        have ha' : a = Sum.inr (Sum.inl d) ∨ a = Sum.inr (Sum.inl d') := by
          rcases a with l | d₁ | ⟨v, k⟩
          · exact l.elim0
          · rcases hcP with rfl | rfl
            · have hd : d₁ = d := by simpa [endConstituent] using ha
              exact Or.inl (by rw [hd])
            · have hd : d₁ = d' := by simpa [endConstituent] using ha
              exact Or.inr (by rw [hd])
          · rcases hcP with rfl | rfl
            · exact absurd ha (by simp [endConstituent])
            · exact absurd ha (by simp [endConstituent])
        have hb' : b = Sum.inr (Sum.inl d) ∨ b = Sum.inr (Sum.inl d') := by
          refine hplaces b ?_
          rcases ha' with rfl | rfl
          · exact hab.symm
          · exact hab.symm.trans hy1
        rw [← hb]
        rcases hb' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hwalk : ∀ u c, (incidenceGraph ends).Walk u c →
          (u = Sum.inr (Sum.inl d) ∨ u = Sum.inr (Sum.inl d')) →
          (c = Sum.inr (Sum.inl d) ∨ c = Sum.inr (Sum.inl d')) := by
        intro u c w
        induction w with
        | nil => exact id
        | cons hadj _ ih => exact fun hu => ih (hP _ _ hadj hu)
      obtain ⟨w⟩ := hconn.preconnected (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inr 0))
      rcases hwalk _ _ w (Or.inl rfl) with e | e
      · exact absurd e (by simp)
      · exact absurd e (by simp)
    · have hv : v = 0 := Subsingleton.elim _ _
      subst hv
      exact ⟨k, hy1.symm⟩
  choose r hr using hstep
  -- different disk-leaves are joined to different slots
  have hrinj : Function.Injective r := by
    intro d d' hdd
    have h1 : (ends (Sum.inr (Sum.inl d))).1 = (ends (Sum.inr (Sum.inr (0, r d)))).1 := hr d
    have h2 : (ends (Sum.inr (Sum.inr (0, r d)))).1 = (ends (Sum.inr (Sum.inl d'))).1 := by
      rw [hdd]
      exact (hr d').symm
    rcases eq_or_eq_or_eq_of_edge_eq ends h1 h2 with e | e | e
    · exact absurd e (by simp)
    · exact absurd e (by simp)
    · simpa using e
  have hrsurj : Function.Surjective r := Finite.injective_iff_surjective.1 hrinj
  intro k k' hkk
  obtain ⟨d, rfl⟩ := hrsurj k
  obtain ⟨d', rfl⟩ := hrsurj k'
  have h1 : (ends (Sum.inr (Sum.inr (0, r d)))).1 = (ends (Sum.inr (Sum.inr (0, r d')))).1 := hkk
  have h2 : (ends (Sum.inr (Sum.inr (0, r d')))).1 = (ends (Sum.inr (Sum.inl d'))).1 :=
    (hr d').symm
  rcases eq_or_eq_or_eq_of_edge_eq ends h1 h2 with e | e | e
  · simpa using e
  · exact absurd e (by simp)
  · exact absurd e (by simp)

end Incidences

/-! ### Surgery on a node with three disk-leaves -/

section YExchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- **Surgery along any system of solid tori of a node with three disk-leaves is realised
inside the manifold.**  For every atlas of star charts of a node joined to three disk-leaves by
three edges, in an oriented manifold, some map of the manifold, the identity outside a compact
subset of the neighbourhood covered by the atlas, realises the surgery along the six solid tori
of the atlas: after renumbering the disk-leaves and the edges by the slots of the node, the
atlas has the incidences and the twists of a standard Y-tree, whose surgery map is carried over
by the comparison of the atlases. -/
theorem IsAtlas.exists_isTubeExchange_of_yTree {leaf : Fin 0 → Set M} {diskLeaf : Fin 3 → Set M}
    {node : Fin 1 → Set M} {edge : Fin 3 → Set M}
    {ends : Fin 0 ⊕ Fin 3 ⊕ Fin 1 × Fin 3 ≃ Fin 3 × Bool} {twist : Fin 3 → Bool}
    {χ : Fin 0 ⊕ Fin 3 ⊕ Fin 1 → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hinj : Function.Injective fun k : Fin 3 => (ends (Sum.inr (Sum.inr (0, k)))).1)
    {κ : Fin 3 × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    ∃ (f : M → M) (ν : Fin 3 × Bool → ℝ × ℂ → M),
      (∃ K, IsCompact K ∧ K ⊆ ⋃ c, χ c '' chartDomain c ∧ ∀ p, p ∉ K → f p = p) ∧
        IsTubeExchange o κ ν f := by
  -- the disk-leaf at the other end of the edge at each slot of the node
  have hd : ∀ k : Fin 3, ∃ d : Fin 3,
      (ends (Sum.inr (Sum.inl d))).1 = (ends (Sum.inr (Sum.inr (0, k)))).1 := by
    intro k
    obtain ⟨y, hy⟩ : ∃ y, y = ends.symm ((ends (Sum.inr (Sum.inr (0, k)))).1,
        !(ends (Sum.inr (Sum.inr (0, k)))).2) := ⟨_, rfl⟩
    have hy1 : (ends y).1 = (ends (Sum.inr (Sum.inr (0, k)))).1 := by rw [hy]; simp
    have hy2 : (ends y).2 = !(ends (Sum.inr (Sum.inr (0, k)))).2 := by rw [hy]; simp
    rcases y with l | d | ⟨v, k'⟩
    · exact l.elim0
    · exact ⟨d, hy1⟩
    · exfalso
      have hv : v = 0 := Subsingleton.elim _ _
      subst hv
      have hk : k' = k := hinj hy1
      rw [hk] at hy2
      exact absurd hy2 (by simp)
  choose δ hδ using hd
  have hδinj : Function.Injective δ := fun k k' e => hinj (by
    show (ends (Sum.inr (Sum.inr (0, k)))).1 = (ends (Sum.inr (Sum.inr (0, k')))).1
    rw [← hδ k, ← hδ k', e])
  let πd : Fin 3 ≃ Fin 3 := Equiv.ofBijective δ (Finite.injective_iff_bijective.1 hδinj)
  -- the edge at a renumbered place
  have hg : ∀ x : Fin 0 ⊕ Fin 3 ⊕ Fin 1 × Fin 3,
      (ends (Sum.map (Equiv.refl (Fin 0)) (Sum.map πd (Prod.map (Equiv.refl (Fin 1)) id)) x)).1 =
        (ends (Sum.inr (Sum.inr (0, (yEnds x).1)))).1 := by
    rintro (l | d | ⟨v, k⟩)
    · exact l.elim0
    · exact hδ d
    · have hv : v = 0 := Subsingleton.elim _ _
      subst hv
      rfl
  have hrel := h.relabel (Equiv.refl _) πd (Equiv.refl _)
    (edge' := fun e => edge (ends (Sum.inr (Sum.inr (0, e)))).1) (ends' := yEnds)
    (twist' := fun e => twist (ends (Sum.inr (Sum.inr (0, e)))).1)
    (fun x y => by rw [hg, hg]; exact hinj.eq_iff.symm) (fun x => by rw [hg])
    (fun x => by rw [hg])
  obtain ⟨leaf₀, diskLeaf₀, node₀, edge₀, χ₀, κ₀, ν₀, f₀, K, hA₀, hκ₀, hex, hK, hKN, hfK⟩ :=
    exists_isAtlas_isTubeExchange_yTree fun e => twist (ends (Sum.inr (Sum.inr (0, e)))).1
  let πp : Fin 0 ⊕ Fin 3 ⊕ Fin 1 × Fin 3 ≃ Fin 0 ⊕ Fin 3 ⊕ Fin 1 × Fin 3 :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr πd (Equiv.refl _))
  let θ : Fin 3 × Bool ≃ Fin 3 × Bool := yEnds.symm.trans (πp.trans ends)
  have hκ' : ∀ x t w, ‖w‖ ≤ 1 → κ (θ (yEnds x)) (t, w) =
      χ (Sum.map (Equiv.refl (Fin 0)) (Sum.map πd (Equiv.refl (Fin 1))) (endConstituent x))
        (slotRot (endSlot x) (stdTube (t, w))) := by
    intro x t w hw
    have e : θ (yEnds x) = ends (πp x) := by simp [θ]
    rw [e, hκ (πp x) t w hw]
    rcases x with l | d | ⟨v, k⟩ <;> rfl
  obtain ⟨f, ν, ⟨K', hK', hK'N, hfK'⟩, hex', -⟩ := hA₀.exists_isTubeExchange_of_isAtlas hrel
    (Sum.inr (Sum.inl 0)) hκ₀ hex hK hKN hfK (κ := fun z => κ (θ z)) hκ'
  refine ⟨f, fun z => ν (θ.symm z), ⟨K', hK', fun y hy => ?_, hfK'⟩, ?_⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 (hK'N hy)
    refine mem_iUnion.2 ⟨Sum.map (Equiv.refl (Fin 0)) (Sum.map πd (Equiv.refl (Fin 1))) c, q,
      ?_, rfl⟩
    rcases c with l | d | v
    · exact hq
    · exact hq
    · exact hq
  · have h1 := hex'.reindex θ.symm
    simpa using h1

/-- **A node joined to three disk-leaves is a tame clasper, for every system of solid tori.**
Let `G` be a connected graph clasper with one node, three disk-leaves and no leaves, and let `κ`
be any system of solid tori of `G`, in the neighbourhood `N` of `G`.  Then some map of the
manifold which is the identity outside a compact subset of `N` realises the surgery along
`κ`. -/
theorem GraphClasper.IsSurgeryTube.exists_isTubeExchange_of_numNodes_eq_one
    {G : GraphClasper o γ} (hc : IsConnected G.carrier) (hl : G.numLeaves = 0)
    (hd : G.numDiskLeaves = 3) (hn : G.numNodes = 1)
    {N : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube N κ) :
    ∃ (f : M → M) (ν : Fin G.numEdges × Bool → ℝ × ℂ → M),
      (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧ IsTubeExchange o κ ν f := by
  obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, hat⟩ := G
  dsimp only at hl hd hn κ hκ ⊢
  subst hl hd hn
  have hne : ne = 3 := by
    obtain ⟨ends, -, -, -⟩ := hat
    have := Fintype.card_congr ends
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
    omega
  subst hne
  obtain ⟨ends, twist, χ, hχ, rfl, hκf⟩ := hκ
  exact hχ.exists_isTubeExchange_of_yTree (hχ.slot_edge_injective hc) hκf

/-- **A strict tree clasper with at most one node is tame, for every system of solid tori.**
Let `G` be a strict tree clasper with at most one node, in an oriented Hausdorff manifold: an
edge between two disk-leaves or a node joined to three disk-leaves.  For every system `κ` of
solid tori of `G`, in the neighbourhood `N` of `G`, some map of the manifold which is the
identity outside a compact subset of `N` realises the surgery along `κ`. -/
theorem GraphClasper.IsSurgeryTube.exists_isTubeExchange_of_isTree {G : GraphClasper o γ}
    (hT : G.IsTree) (hS : G.IsStrict) (hn : G.numNodes ≤ 1)
    {N : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (hκ : G.IsSurgeryTube N κ) :
    ∃ (f : M → M) (ν : Fin G.numEdges × Bool → ℝ × ℂ → M),
      (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧ IsTubeExchange o κ ν f := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with h0 | h1
  · exact hκ.exists_isTubeExchange_of_numEdges_eq_one hS.2 h0
      (G.numEdges_eq_one_of_numNodes_eq_zero hT.1 h0).2
  · have h3 := hT.numDiskLeaves_eq hS
    exact hκ.exists_isTubeExchange_of_numNodes_eq_one hT.1 hS.2 (by omega) h1

end YExchange

section YSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {γ : Set M} {oN : Manifold.Orientation (𝓡 3) N}

/-- **Surgery on a node with three disk-leaves gives the manifold back, whatever the solid
tori.**  Let `G` be a connected graph clasper with one node, three disk-leaves and no leaves,
so that it consists of a node joined to three disk-leaves by three edges.  Then the results of
surgery on `G` are exactly the oriented manifolds related to `(M, oM)` by an
orientation-preserving diffeomorphism: for every system of solid tori of `G`, the surgery along
it is realised inside `M`. -/
theorem GraphClasper.isSurgeryResult_iff_of_numNodes_eq_one (G : GraphClasper oM γ)
    (hc : IsConnected G.carrier) (hl : G.numLeaves = 0) (hd : G.numDiskLeaves = 3)
    (hn : G.numNodes = 1) : G.IsSurgeryResult oN ↔ oM.Diffeomorphic oN := by
  constructor
  · rintro ⟨U, κ, hκ, hS⟩
    obtain ⟨f, ν, -, hex⟩ := hκ.exists_isTubeExchange_of_numNodes_eq_one hc hl hd hn
    exact hS.diffeomorphic_of_isTubeExchange hex
  · intro hdiff
    obtain ⟨U, κ, hκ, -⟩ := GraphClasper.exists_isSurgeryTube_tube G
    obtain ⟨f, ν, -, hex⟩ := hκ.exists_isTubeExchange_of_numNodes_eq_one hc hl hd hn
    exact (hκ.isSurgeryResult_of_isTubeExchange hex).congr_right hdiff

/-- **Surgery on a strict tree clasper with at most one node gives the manifold back, whatever
the solid tori.**  A strict tree clasper with at most one node is an edge between two
disk-leaves or a node joined to three disk-leaves; the results of surgery on it are exactly the
oriented manifolds related to `(M, oM)` by an orientation-preserving diffeomorphism. -/
theorem GraphClasper.IsTree.isSurgeryResult_iff_of_numNodes_le_one {G : GraphClasper oM γ}
    (hT : G.IsTree) (hS : G.IsStrict) (hn : G.numNodes ≤ 1) :
    G.IsSurgeryResult oN ↔ oM.Diffeomorphic oN := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with h0 | h1
  · exact G.isSurgeryResult_iff_of_numEdges_eq_one hS.2 h0
      (G.numEdges_eq_one_of_numNodes_eq_zero hT.1 h0).2
  · have h3 := hT.numDiskLeaves_eq hS
    exact G.isSurgeryResult_iff_of_numNodes_eq_one hT.1 hS.2 (by omega) h1

end YSurgery

end Clasper
