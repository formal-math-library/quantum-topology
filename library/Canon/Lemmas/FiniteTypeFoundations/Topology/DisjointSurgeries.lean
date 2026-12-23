/-
Surgeries along two disjoint claspers of a cobordism, done in either order.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphSurgeries

/-!
# Two disjoint claspers in a cobordism

Surgeries along claspers in disjoint pieces of a cobordism may be done in either order: the two
results have further surgeries along the other clasper with one common result.  So a surgery of
degree `k` is carried over one of degree `m` which avoids it, up to degree `m`.

## Main results

* `Clasper.GraphClasper.isAllowable_iff_of_connected`.
* `FiniteTypeFoundations.Cobordism.IsSurgeryAlong.exists_isYkSurgery`: one more clasper.
* `FiniteTypeFoundations.Cobordism.exists_isYkSurgery_of_disjoint`: the two orders.
-/

open Set Metric Topology TopManifold TopologicalSpace Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A connected graph clasper is allowable when it has a node and no disk-leaf. -/
theorem isAllowable_iff_of_connected {G : GraphClasper o γ} (hc : IsConnected G.carrier) :
    G.IsAllowable ↔ G.numDiskLeaves = 0 ∧ 0 < G.numNodes := by
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨x, hx⟩ := hc.nonempty
    obtain ⟨i, -⟩ := h x hx
    exact ⟨h0, i.pos⟩
  · rintro ⟨h0, hn⟩
    refine ⟨h0, fun x hx => ⟨⟨0, hn⟩, ?_⟩⟩
    rw [hc.isPreconnected.connectedComponentIn hx]
    exact fun y hy => Or.inl (Or.inr (mem_iUnion.2 ⟨⟨0, hn⟩, hy⟩))

end Clasper.GraphClasper

namespace FiniteTypeFoundations.Cobordism

variable {g f : ℕ} {M R : Cobordism g f} {P : M.InteriorPiece} {ι : Type}
  {κ : ι → ℝ × ℂ → P.space.carrier}

/-- **One more clasper**: if `R` is the surgery of `M` along `κ`, the surgery along one more
connected allowable clasper, disjoint from the solid tori `κ`, is a surgery of `R` of the degree
of this clasper. -/
theorem IsSurgeryAlong.exists_isYkSurgery (h : M.IsSurgeryAlong P κ R)
    (hκ : IsFramedTubes P.space.orientation κ)
    {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hc : IsConnected G.carrier) (ha : G.IsAllowable)
    {U : Set P.space.carrier} {κG : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hκG : G.IsSurgeryTube U κG)
    (hd : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ∉ U) :
    ∃ R' : Cobordism g f,
      R.IsYkSurgery G.numNodes R' ∧ M.IsSurgeryAlong P (Sum.elim κ κG) R' := by
  obtain ⟨-, -, φ, ν, hφ, hm⟩ := h
  have hUO := subset_coresFree hκ hd
  have : Nonempty (coresFree hκ) :=
    hc.nonempty.elim fun w hw => ⟨⟨w, hUO (hκG.carrier_subset_tube hw)⟩⟩
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  let Q : R.InteriorPiece := P.reglue hκ hφ hm
  have hres := hκG.restrictOpens (U := coresFree hκ) hUO
  let κQ : Fin G.numEdges × Bool → ℝ × ℂ → Q.space.carrier :=
    fun x => opensLift (coresFree hκ) (κG x)
  have hc' : IsConnected
      (G.restrictOpens (coresFree hκ) (hκG.exists_isAtlas_of_subset hUO)).carrier := by
    rw [GraphClasper.carrier_restrictOpens]
    exact hc.preimage_of_isOpenMap Subtype.val_injective
      (coresFree hκ).isOpen.isOpenMap_subtype_val
      fun y hy => ⟨⟨y, hUO (hκG.carrier_subset_tube hy)⟩, rfl⟩
  obtain ⟨R', hR'⟩ := R.exists_isSurgeryAlong Q (κ := κQ) hres.isFramedTubes
  exact ⟨R', ⟨Q, _, hc', (GraphClasper.isAllowable_iff_of_connected hc').2
      ((GraphClasper.isAllowable_iff_of_connected hc).1 ha), rfl, _, κQ, hres, hR'⟩,
    IsSurgeryAlong.sum_reglue hκ hφ hm hκG.isFramedTubes
      (fun x y q hq q' hq' e => hd x q hq (e ▸ hκG.apply_mem y q'.1
        (mem_ball_zero_iff.1 hq'.2).le)) hR'⟩

variable {N L : Cobordism g f}

/-- **Surgeries along claspers in disjoint pieces commute**: each of the two results has a
surgery along the other clasper, and the two have one class. -/
theorem exists_isYkSurgery_of_disjoint {Q : M.InteriorPiece}
    (hd : Disjoint (range P.map) (range Q.map))
    {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hc : IsConnected G.carrier) (ha : G.IsAllowable) {U : Set P.space.carrier}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} (hκ : G.IsSurgeryTube U κ)
    (hN : M.IsSurgeryAlong P κ N)
    {G' : GraphClasper Q.space.orientation (∅ : Set Q.space.carrier)}
    (hc' : IsConnected G'.carrier) (ha' : G'.IsAllowable) {U' : Set Q.space.carrier}
    {κ' : Fin G'.numEdges × Bool → ℝ × ℂ → Q.space.carrier} (hκ' : G'.IsSurgeryTube U' κ')
    (hL : M.IsSurgeryAlong Q κ' L) :
    ∃ N₁ N₂ : Cobordism g f, L.IsYkSurgery G.numNodes N₁ ∧ N.IsYkSurgery G'.numNodes N₂ ∧
      N₁.Equivalent N₂ := by
  let T := P.sum Q hd
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 Q.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 T.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hint : ∀ x : P.space.carrier,
      (Sum.inl x : T.space.carrier) ∈ (𝓡 3).interior T.space.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  have hint' : ∀ x : Q.space.carrier,
      (Sum.inr x : T.space.carrier) ∈ (𝓡 3).interior T.space.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]; trivial
  let G₁ := G.map T.space.orientation ∅ Sum.inl ContMDiff.inl Sum.inl_injective
    (Manifold.Orientation.preserves_inl _ _) hint fun _ => Iff.rfl
  let G₂ := G'.map T.space.orientation ∅ Sum.inr ContMDiff.inr Sum.inr_injective
    (Manifold.Orientation.preserves_inr _ _) hint' fun _ => Iff.rfl
  have h₁ : G₁.IsSurgeryTube (Sum.inl '' U) fun x => Sum.inl ∘ κ x :=
    GraphClasper.IsSurgeryTube.map ContMDiff.inl Sum.inl_injective
      (Manifold.Orientation.preserves_inl _ _) hint (fun _ => Iff.rfl) hκ
  have h₂ : G₂.IsSurgeryTube (Sum.inr '' U') fun x => Sum.inr ∘ κ' x :=
    GraphClasper.IsSurgeryTube.map ContMDiff.inr Sum.inr_injective
      (Manifold.Orientation.preserves_inr _ _) hint' (fun _ => Iff.rfl) hκ'
  have hc₁ : IsConnected G₁.carrier := by
    have e : G₁.carrier = Sum.inl '' G.carrier := by
      simp only [GraphClasper.carrier, image_union, image_iUnion]
      rfl
    exact e ▸ hc.image _ continuous_inl.continuousOn
  have hc₂ : IsConnected G₂.carrier := by
    have e : G₂.carrier = Sum.inr '' G'.carrier := by
      simp only [GraphClasper.carrier, image_union, image_iUnion]
      rfl
    exact e ▸ hc'.image _ continuous_inr.continuousOn
  have ha₁ : G₁.IsAllowable := (GraphClasper.isAllowable_iff_of_connected hc₁).2
    ((GraphClasper.isAllowable_iff_of_connected hc).1 ha)
  have ha₂ : G₂.IsAllowable := (GraphClasper.isAllowable_iff_of_connected hc₂).2
    ((GraphClasper.isAllowable_iff_of_connected hc').1 ha')
  have hN' : M.IsSurgeryAlong T (fun x => Sum.inl ∘ κ x) N := hN
  have hL' : M.IsSurgeryAlong T (fun x => Sum.inr ∘ κ' x) L := hL
  obtain ⟨N₂, hY₂, hS₂⟩ := hN'.exists_isYkSurgery h₁.isFramedTubes hc₂ ha₂ h₂
    fun x q hq hU => by
      obtain ⟨u, -, e⟩ := hU
      exact Sum.inr_ne_inl e
  obtain ⟨N₁, hY₁, hS₁⟩ := hL'.exists_isYkSurgery h₂.isFramedTubes hc₁ ha₁ h₁
    fun x q hq hU => by
      obtain ⟨u, -, e⟩ := hU
      exact Sum.inl_ne_inr e
  have hframed : IsFramedTubes T.space.orientation
      (Sum.elim (fun x => Sum.inl ∘ κ x) fun x => Sum.inr ∘ κ' x :
        (Fin G.numEdges × Bool) ⊕ (Fin G'.numEdges × Bool) → ℝ × ℂ → T.space.carrier) := by
    have hp := h₁.isFramedTubes
    have hq := h₂.isFramedTubes
    have := hp.1
    have := hq.1
    refine ⟨inferInstance, fun x => ?_, fun x => ?_, ?_⟩
    · cases x <;> [exact hp.2.1 _; exact hq.2.1 _]
    · cases x <;> [exact hp.2.2.1 _; exact hq.2.2.1 _]
    · rintro (x | x) (y | y) a haT b hb
      · exact (hp.2.2.2 x y a haT b hb).trans
          (and_congr_left' Sum.inl_injective.eq_iff.symm)
      · exact iff_of_false (fun e => Sum.inl_ne_inr e) fun e => Sum.inl_ne_inr e.1
      · exact iff_of_false (fun e => Sum.inr_ne_inl e) fun e => Sum.inr_ne_inl e.1
      · exact (hq.2.2.2 x y a haT b hb).trans
          (and_congr_left' Sum.inr_injective.eq_iff.symm)
  have hS₁' : M.IsSurgeryAlong T (Sum.elim (fun x => Sum.inl ∘ κ x) fun x => Sum.inr ∘ κ' x) N₁ := by
    have h := IsSurgeryRelBoundary.reindex
      (Equiv.sumComm (Fin G.numEdges × Bool) (Fin G'.numEdges × Bool)) hS₁
    unfold IsSurgeryAlong
    convert h using 2 with x
    rcases x with x | x <;> rfl
  exact ⟨N₁, N₂, hY₁, hY₂, hS₁'.equivalent_of_isFramedTubes hframed hS₂⟩

end FiniteTypeFoundations.Cobordism

end
