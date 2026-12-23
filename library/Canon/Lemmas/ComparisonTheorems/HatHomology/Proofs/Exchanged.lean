/-
Placed diagrams of a link with the basepoints and the further points exchanged.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedKnotSides
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor

/-!
# The diagram of the reversed link

A diagram of a link becomes one of the reversed link when the basepoints and the further points are
exchanged.

## Main definitions

* `ComparisonTheorems.HatHomology.exchange`: the diagram with the two kinds of points exchanged.

## Main results

* `ComparisonTheorems.HatHomology.isPlacedFor_exchange`: it is placed for the reversed link.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

open Canon FloerAnalysis FloerAnalysis.Link FloerAnalysis.BP

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- If every basepoint has a point `z` in its component off the circles of one family, then each
component holds one of these points. -/
private theorem existsUnique_mem_component {C : Set P.D.Surface} {z : Fin k → P.D.Surface}
    (hw : ∀ p ∉ C, ∃! m, P.D.w m ∈ connectedComponentIn Cᶜ p)
    (hz : ∀ i, z i ∈ connectedComponentIn Cᶜ (P.w i)) :
    ∀ p ∉ C, ∃! i, z i ∈ connectedComponentIn Cᶜ p := fun p hp => by
  have hiff (i : Fin k) : z i ∈ connectedComponentIn Cᶜ p ↔ P.w i ∈ connectedComponentIn Cᶜ p := by
    have h0 : P.w i ∈ connectedComponentIn Cᶜ (P.w i) :=
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hz i⟩)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rwa [connectedComponentIn_eq h, ← connectedComponentIn_eq (hz i)]
    · rw [connectedComponentIn_eq h]
      exact hz i
  obtain ⟨m, hm, hu⟩ := hw p hp
  obtain ⟨i, hi⟩ := P.range_w.ge (mem_range_self m)
  refine ⟨i, (hiff i).2 (by rwa [hi]), fun j hj => P.w_injective ?_⟩
  obtain ⟨m', hm'⟩ := P.range_w.le (mem_range_self j)
  rw [hi, ← hm', hu m' (by simpa [hm'] using (hiff j).1 hj)]

/-- The further points of a placed diagram are a second family of basepoints. -/
theorem isFamily_z (hP : P.IsPlacedFor L comp U e) :
    (∀ i, P.z i ∉ (⋃ l, range (P.D.lower l)) ∪ ⋃ l, range (P.D.upper l)) ∧
    (∀ p ∉ ⋃ l, range (P.D.lower l),
      ∃! i, P.z i ∈ connectedComponentIn (⋃ l, range (P.D.lower l))ᶜ p) ∧
    ∀ p ∉ ⋃ l, range (P.D.upper l),
      ∃! i, P.z i ∈ connectedComponentIn (⋃ l, range (P.D.upper l))ᶜ p := by
  have hlo (i : Fin k) : P.z i ∈ connectedComponentIn (⋃ l, range (P.D.lower l))ᶜ (P.w i) := by
    obtain ⟨θ, θ', -, hz, hw, -, h⟩ := hP.lower_arc i
    exact (h.mem_component hP.isEmbedding.injective hz hw).1
  obtain ⟨π, hπ, -⟩ := hP.exists_successor
  have hup (i : Fin k) : P.z (π i) ∈ connectedComponentIn (⋃ l, range (P.D.upper l))ᶜ (P.w i) := by
    obtain ⟨θ, θ', -, hz, hw, -, h⟩ := hπ i
    exact (h.mem_component hP.isEmbedding.injective hw hz).2
  refine ⟨fun i => ?_, existsUnique_mem_component P.D.lower_component hlo, fun p hp =>
    (π.existsUnique_congr fun _ => Iff.rfl).1
      (existsUnique_mem_component P.D.upper_component hup p hp)⟩
  rw [mem_union, not_or]
  refine ⟨connectedComponentIn_subset _ _ (hlo i), ?_⟩
  have h := connectedComponentIn_subset _ _ (hup (π.symm i))
  rwa [π.apply_symm_apply] at h

/-- The diagram with the basepoints and the further points exchanged. -/
abbrev exchange (hP : P.IsPlacedFor L comp U e) : LinkPointed k where
  D := { P.D with
    k := k
    d_add_one := P.D.d_add_one.trans (by rw [P.k_eq])
    w := P.z
    w_injective := hP.z_injective
    w_notMem := (isFamily_z hP).1
    lower_component := (isFamily_z hP).2.1
    upper_component := (isFamily_z hP).2.2 }
  w := P.z
  z := P.w
  w_injective := hP.z_injective
  range_w := rfl

/-- The reversed link runs backwards. -/
private theorem toCircle_reverse_exp (L : Knot.Link (𝓡 3) M.carrier r) (j : Fin r) (t : ℝ) :
    L.reverse.toCircle j (Circle.exp t) = L.toCircle j (Circle.exp (-t)) := by
  rw [Knot.Link.toCircle_exp, Knot.Link.toCircle_exp]
  rfl

/-- The components of the reversed link are those of the link, as sets. -/
private theorem range_toCircle_reverse (L : Knot.Link (𝓡 3) M.carrier r) (j : Fin r) :
    range (L.reverse.toCircle j) = range (L.toCircle j) := by
  rw [L.reverse.range_toCircle, L.range_toCircle]
  exact (Equiv.neg ℝ).surjective.range_comp (L j)

/-- An arc of a link, run backwards, is one of the reversed link. -/
private theorem hasShadow_reverse {c : Fin r} {V : Set M.carrier} {avoid : Set P.D.Surface}
    {θ θ' : ℝ} (h : HasShadow (L.toCircle c) (V ∩ offOthers L c) e avoid θ θ') :
    HasShadow (L.reverse.toCircle c) (V ∩ offOthers L.reverse c) e avoid (-θ') (-θ) := by
  obtain ⟨σ, G, hσ, hG, hav, he, hc, hGA, hoff⟩ := h.reverse
  refine ⟨σ, G, hσ, hG, hav, fun s hs => ⟨(he s hs).1, (he s hs).2.trans ?_⟩,
    fun t ht => ?_, ?_, ?_⟩
  · rw [toCircle_reverse_exp]
    congr 2
    ring
  · rw [toCircle_reverse_exp, toCircle_reverse_exp, neg_neg, neg_neg]
    exact hc t ht
  · simpa only [offOthers, range_toCircle_reverse] using hGA
  · simpa only [range_toCircle_reverse] using hoff

/-- **The diagram of the reversed link.**  When the basepoints and the further points are exchanged,
a placed diagram becomes one that is placed for the reversed link. -/
theorem isPlacedFor_exchange (hP : P.IsPlacedFor L comp U e) :
    (exchange hP).IsPlacedFor L.reverse comp U e := by
  have hc (j : Fin r) (θ u : ℝ) :
      L.reverse.toCircle j (Circle.exp (-θ + u)) = L.toCircle j (Circle.exp (θ - u)) ∧
        L.reverse.toCircle j (Circle.exp (-θ - u)) = L.toCircle j (Circle.exp (θ + u)) := by
    rw [toCircle_reverse_exp, toCircle_reverse_exp]
    constructor <;> congr 2 <;> ring
  have hn (j : Fin r) (θ : ℝ) :
      L.reverse.toCircle j (Circle.exp (-θ)) = L.toCircle j (Circle.exp θ) := by
    rw [toCircle_reverse_exp, neg_neg]
  obtain ⟨π, hπ, hπc, -⟩ := hP.exists_successor
  refine
    { isEmbedding := hP.isEmbedding
      contMDiff := hP.contMDiff
      injective_mfderiv := hP.injective_mfderiv
      range_eq := hP.range_eq
      oriented := hP.oriented
      lower_null := L.carrier_reverse ▸ hP.lower_null
      upper_null := L.carrier_reverse ▸ hP.upper_null
      isSide := hP.isSide
      crossesOut := fun i => ?_
      crossesIn := fun i => ?_
      inter_eq := by rw [L.carrier_reverse, hP.inter_eq, union_comm]
      z_injective := P.w_injective
      lower_arc := fun i => ?_
      upper_arc := fun i => ?_ }
  · obtain ⟨θ, hθ, hev⟩ := hP.crossesIn i
    exact ⟨-θ, (hn _ θ).trans hθ,
      hev.mono fun u hu => by rwa [(hc _ θ u).1, (hc _ θ u).2, and_comm]⟩
  · obtain ⟨θ, hθ, hev⟩ := hP.crossesOut i
    exact ⟨-θ, (hn _ θ).trans hθ,
      hev.mono fun u hu => by rwa [(hc _ θ u).1, (hc _ θ u).2, and_comm]⟩
  · obtain ⟨θ, θ', hlt, hz, hw, hin, h⟩ := hP.lower_arc i
    exact ⟨-θ', -θ, neg_lt_neg hlt, (hn _ θ').trans hw, (hn _ θ).trans hz, fun s hs =>
      (toCircle_reverse_exp L _ s) ▸ hin _ ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      hasShadow_reverse h⟩
  · obtain ⟨θ, θ', hlt, hz, hw, hin, h⟩ := hπ (π.symm i)
    rw [π.apply_symm_apply] at hz
    have hci : comp (π.symm i) = comp i := by rw [← hπc, π.apply_symm_apply]
    rw [hci] at hz hw hin h
    exact ⟨-θ', -θ, neg_lt_neg hlt, (hn _ θ).trans hw ▸ ⟨_, mem_range_self _, rfl⟩,
      (hn _ θ').trans hz, fun s hs =>
      (toCircle_reverse_exp L _ s) ▸ hin _ ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      hasShadow_reverse h⟩

end ComparisonTheorems.HatHomology
