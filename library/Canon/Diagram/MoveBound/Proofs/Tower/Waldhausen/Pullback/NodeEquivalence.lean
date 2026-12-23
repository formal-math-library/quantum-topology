/-
The collapsed list over the old one, up to edge paths.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.NodeChoice
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.PieceEquivalence
import Canon.Lemmas.LowDimensionalTopology.Tower.RetractedFaces

/-!
# Nodes and edge paths

With twins identified the list of a collapsed cut subdivides the old list, so the labels of the
vertices of its nodes, moved along tracks, give an equivalence of edge paths with the target.

## Main results

* `LowDimensionalTopology.Tower.IsNodeChoice.edge_paths`: the clauses on edge paths of a pulled cut.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern
open NormalSurfaces.Knottedness.Simplicial (apex far)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d dY : ℕ × List (List ℕ)} {Vd v : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x₀ x : Fin (tetraList d).length × Fin 10 → ℕ} {h : IsStageData v}
  {P : h.simplicialComplex.Pattern} {s : Point P.count → Bool}
  {node : Fin ((cutChains d x₀).1 + 1) → P.SplitNode}

/-- **The clauses on edge paths.** -/
theorem IsNodeChoice.edge_paths (H : IsRenamed d Vd v x₀ x)
    (hcount : ∀ e, P.count e + 1 = dartGaps x e)
    (harc : ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
      j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
      ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
        (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
          ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
    (hn : IsNodeChoice H s node) {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
    {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))} {L A L₁ A₁ B : ℕ}
    {f₁ : Fin ((cutChains d x₀).1 + 1) → Fin (dY.1 + 1)}
    {π₁ : Fin ((cutChains d x₀).1 + 1) → Fin ((cutChains d x₀).1 + 1) → List (Fin (dY.1 + 1))}
    {T : Fin ((cutChains d x₀).1 + 1) → List (Fin (dY.1 + 1))}
    (hπ : IsWalkMap (listFace d) (listFace dY) L A f π)
    (he : IsPathEquivalence (listFace d) (listFace dY) f π)
    (hmap : IsWalkMap (twinFace (cutChains d x₀) H.collapse) (listFace dY) L₁ A₁ f₁ π₁)
    (hT : ∀ a, IsTrack (listFace dY) B (T a) (f₁ a)
      (f (h.vertexLabel (P.nodeVertex (node a)))))
    (hnear : ∀ a b, twinFace (cutChains d x₀) H.collapse a a b →
      ∃ n, MovesWithin (listFace dY) n (π₁ a b) (T a ++
        π (h.vertexLabel (P.nodeVertex (node a))) (h.vertexLabel (P.nodeVertex (node b))) ++
          (T b).reverse)) :
    (∀ (a : Fin ((cutChains d x₀).1 + 1)) (l : List (Fin ((cutChains d x₀).1 + 1))),
      (a :: l).IsChain (fun u z => listFace (cutChains d x₀) u u z ∨
        IsTwin H.collapse u z ∧ (z : ℕ) ∈ (cutChains d x₀).2.flatten) →
      (a :: l).getLast? = some a → IsNullPath dY (walkImage f₁ π₁ (a :: l)) →
      ∃ n, MovesWithin (twinFace (cutChains d x₀) H.collapse) n (a :: l) [a]) ∧
    (∀ (a b : Fin ((cutChains d x₀).1 + 1)) (z : List (Fin (dY.1 + 1))),
      (a : ℕ) ∈ (cutChains d x₀).2.flatten → (b : ℕ) ∈ (cutChains d x₀).2.flatten →
      (f₁ a :: z).IsChain (fun u t => listFace dY u u t) →
      (f₁ a :: z).getLast? = some (f₁ b) →
      ∃ l, (a :: l).IsChain (fun u t => listFace (cutChains d x₀) u u t ∨
          IsTwin H.collapse u t ∧ (t : ℕ) ∈ (cutChains d x₀).2.flatten) ∧
        (a :: l).getLast? = some b ∧
        ∃ n, MovesWithin (listFace dY) n (walkImage f₁ π₁ (a :: l)) (f₁ a :: z)) ∧
    ∀ y : Fin (dY.1 + 1), (y : ℕ) ∈ dY.2.flatten →
      ∃ (a : Fin ((cutChains d x₀).1 + 1)) (z : List (Fin (dY.1 + 1))),
        (a : ℕ) ∈ (cutChains d x₀).2.flatten ∧
        (f₁ a :: z).IsChain (fun u t => listFace dY u u t) ∧
        (f₁ a :: z).getLast? = some y := by
  classical
  have hG : IsFaceRel (twinFace (cutChains d x₀) H.collapse) :=
    { swap := fun ⟨a', b', c', ha, hb, hc, hf⟩ =>
        ⟨b', a', c', hb, ha, hc, isFaceRel_listFace.swap hf⟩
      rot := fun ⟨a', b', c', ha, hb, hc, hf⟩ =>
        ⟨a', c', b', ha, hc, hb, isFaceRel_listFace.rot hf⟩
      dup := fun ⟨a', b', _, ha, hb, _, hf⟩ =>
        ⟨a', a', b', ha, ha, hb, isFaceRel_listFace.dup hf⟩ }
  have hF : IsFaceRel (listFace dY) := isFaceRel_listFace
  have hrefl : ∀ a : Fin ((cutChains d x₀).1 + 1), (a : ℕ) ∈ (cutChains d x₀).2.flatten →
      twinFace (cutChains d x₀) H.collapse a a a := fun a ha =>
    ⟨a, a, a, rfl, rfl, rfl, listFace_self_iff.2 ha⟩
  have hflat : ∀ a : Fin ((cutChains d x₀).1 + 1), twinFace (cutChains d x₀) H.collapse a a a →
      (a : ℕ) ∈ (cutChains d x₀).2.flatten := fun a ⟨a', _, _, ha, _, _, m, hm, hma, _⟩ =>
    H.mem_flatten_of_twin (List.mem_flatten.2 ⟨m, hm, hma⟩) ha.symm
  -- the vertices of the nodes on the identified list
  let ψ : Fin ((cutChains d x₀).1 + 1) → Fin (d.1 + 1) := fun a =>
    h.vertexLabel (P.nodeVertex (node a))
  have hψ : ∀ z : Fin ((cutChains d x₀).1 + 1), (z : ℕ) ∈ H.identifiedList.2.flatten →
      H.collapse (Pi.single z 1) (ψ z) ≠ 0 := by
    intro z hz
    obtain ⟨l, hl, hzl⟩ := List.mem_flatten.1 hz
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (show l ∈ List.map _ _ from hl)
    obtain ⟨a, ha, rfl⟩ := (H.mem_image_iff hm).1 hzl
    exact hn.collapse_pos H hcount harc
      (H.mem_flatten_of_twin (List.mem_flatten.2 ⟨m, hm, ha⟩) (H.collapse_rep a).symm)
  obtain ⟨hc, ec⟩ := (H.isSubdividedTarget (le_max_left _ _) (le_max_right _ _)).collapse hψ
  have hwalk := hc.comp hπ
  have ecomp := ec.comp isFaceRel_listFace isFaceRel_listFace hF hc he hπ
  obtain ⟨hwalk', e'⟩ := IsPathEquivalence.of_retract
    (G := twinFace (cutChains d x₀) H.collapse) (G' := listFace H.identifiedList) (r := H.rep)
    isFaceRel_listFace ecomp hwalk H.twinFace_iff H.rep_rep
    fun a ha => H.rep_eq_self (listFace_self_iff.1 ha)
  have hrep : ∀ a, ψ (H.rep a) = ψ a := fun a =>
    congrArg h.vertexLabel (hn.vertex _ _ (H.collapse_rep a))
  -- moved along the tracks
  have hused : ∀ a, twinFace (cutChains d x₀) H.collapse a a a →
      listFace dY (f₁ a) (f₁ a) (f₁ a) := by
    intro a ha
    have hend : listFace dY (f (ψ a)) (f (ψ a)) (f (ψ a)) := by
      simpa [hrep] using e'.maps_vertex a ha
    obtain ⟨t, ht⟩ := exists_eq_cons (hT a).head
    cases t with
    | nil =>
      have := (hT a).last
      rw [ht] at this
      rwa [show f₁ a = f (ψ a) by simpa [ψ] using this]
    | cons z t =>
      have := (hT a).chain
      rw [ht] at this
      exact hF.dup (hF.rot (List.isChain_cons_cons.1 this).1.1)
  choose! N hN using hnear
  have e : IsPathEquivalence (twinFace (cutChains d x₀) H.collapse) (listFace dY) f₁ π₁ := by
    refine e'.of_tracks hG hF hwalk' hmap (τ := T) (B := B)
      (K := Finset.univ.sup fun p : Fin ((cutChains d x₀).1 + 1) ×
        Fin ((cutChains d x₀).1 + 1) => N p.1 p.2) (fun a => ?_) hused fun a b hab => ?_
    · simpa [hrep] using hT a
    · refine MovesWithin.mono ?_ (Finset.le_sup (f := fun p : Fin ((cutChains d x₀).1 + 1) ×
        Fin ((cutChains d x₀).1 + 1) => N p.1 p.2) (Finset.mem_univ (a, b)))
      have hpair : ∀ i j : Fin ((cutChains d x₀).1 + 1),
          walkImage f π (if i = j then [ψ i] else [ψ i, ψ j]) = π (ψ i) (ψ j) := by
        intro i j
        split_ifs with hij
        · subst hij
          exact (hπ.self _).symm
        · simp [walkImage]
      have := hpair (H.rep a) (H.rep b)
      rw [hrep, hrep] at this
      simpa [hrep, this] using hN a b hab
  have hstep : ∀ u z, (listFace (cutChains d x₀) u u z ∨
      IsTwin H.collapse u z ∧ (z : ℕ) ∈ (cutChains d x₀).2.flatten) →
      twinFace (cutChains d x₀) H.collapse u u z := by
    rintro u z (hf | ⟨ht, hz⟩)
    exacts [⟨u, u, z, rfl, rfl, rfl, hf⟩, ⟨z, z, z, ht, ht, rfl, listFace_self_iff.2 hz⟩]
  refine ⟨fun a l hl hlast hnull => ?_, fun a b z ha hb hz hlast => ?_, fun y hy => ?_⟩
  · obtain ⟨u, hu, hk⟩ := hnull
    obtain rfl : f₁ a = u := by simpa [hmap.head?_walkImage a l] using hu
    exact e.null a _ _ (IsTrack.of_edges hG rfl hlast (hl.imp hstep)) hk
  · obtain ⟨_, w, hw, n, hn'⟩ :=
      e.preimage a b _ _ (hrefl a ha) (hrefl b hb) (isTrack_of_isChain rfl hlast hz)
    obtain ⟨l, hl, hlast', m, hm⟩ := H.exists_chain_of_track hw
    exact ⟨l, hl, hlast', _, (hmap.movesWithin hm).trans hn'⟩
  · obtain ⟨a, _, z, ha, hz⟩ := e.path_to y (listFace_self_iff.2 hy)
    obtain ⟨z, rfl⟩ := exists_eq_cons hz.head
    exact ⟨a, z, hflat a ha, hz.edges hF, hz.last⟩

end LowDimensionalTopology.Tower
