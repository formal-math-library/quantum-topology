/-
Walks between the nodes of a collapsed cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.LakeNodes
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitSlides

/-!
# Walks between nodes

The labels of a collapsed cut go to the values of their nodes.  A member edge goes straight when
both of its nodes are over one lake and otherwise along a short walk of nodes, off the marked
surface, two twins go across it, and every other edge goes along the tracks.  With twins
identified this is a map by walks near the one of the vertices of the nodes.

## Main results

* `LowDimensionalTopology.Tower.IsNodeChoice.exists_nodeMap`: the map.
* `LowDimensionalTopology.Tower.IsNodeChoice.exists_nodeSlide`: its walks along the surface.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern
open NormalSurfaces.Knottedness.Simplicial (apex far)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A walk of steps inside a set stays in it. -/
theorem forall_mem_of_isChain {α : Type*} {R : α → α → Prop} {p : α → Prop}
    (hR : ∀ {a b}, R a b → p b) :
    ∀ {l : List α} {u : α}, l.head? = some u → p u → l.IsChain R → ∀ z ∈ l, p z
  | [], _, h, _, _ => by simp at h
  | [z], u, h, hu, _ => by
    obtain rfl : z = u := by simpa using h
    simpa using hu
  | z :: z' :: l, u, h, hu, hl => by
    obtain rfl : z = u := by simpa using h
    obtain ⟨hzz, hl'⟩ := List.isChain_cons_cons.1 hl
    exact List.forall_mem_cons.2 ⟨hu, forall_mem_of_isChain (R := R) (p := p) (fun h => hR h)
      (l := z' :: l) rfl (hR hzz) hl'⟩

variable {d : ℕ × List (List ℕ)} {Vd v : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x₀ x : Fin (tetraList d).length × Fin 10 → ℕ} {h : IsStageData v}
  {P : h.simplicialComplex.Pattern} {s : Point P.count → Bool}
  {node : Fin ((cutChains d x₀).1 + 1) → P.SplitNode} {H : IsRenamed d Vd v x₀ x}

/-- With twins identified faces may be permuted and repeated. -/
theorem IsRenamed.isFaceRel_twinFace (H : IsRenamed d Vd v x₀ x) :
    IsFaceRel (twinFace (cutChains d x₀) H.collapse) :=
  ⟨fun ⟨a, b, c, ha, hb, hc, hf⟩ => ⟨b, a, c, hb, ha, hc, isFaceRel_listFace.swap hf⟩,
    fun ⟨a, b, c, ha, hb, hc, hf⟩ => ⟨a, c, b, ha, hc, hb, isFaceRel_listFace.rot hf⟩,
    fun ⟨a, b, _, ha, hb, _, hf⟩ => ⟨a, a, b, ha, ha, hb, isFaceRel_listFace.dup hf⟩⟩

/-- A member is a face with twins identified. -/
theorem IsRenamed.twinFace_of_listFace (H : IsRenamed d Vd v x₀ x)
    {a b c : Fin ((cutChains d x₀).1 + 1)} (hf : listFace (cutChains d x₀) a b c) :
    twinFace (cutChains d x₀) H.collapse a b c :=
  ⟨a, b, c, rfl, rfl, rfl, hf⟩

variable (hx : IsLabelledNumbers v x) (hcount : ∀ e, P.count e + 1 = dartGaps x e)
  (hinj : Injective h.vertexLabel) (hn : IsNodeChoice H s node)
include hcount hn

/-- The vertices of the nodes of a face are in one tetrahedron. -/
theorem IsNodeChoice.exists_range {a b c : Fin ((cutChains d x₀).1 + 1)}
    (hf : twinFace (cutChains d x₀) H.collapse a b c) :
    ∃ t, h.vertexLabel (P.nodeVertex (node a)) ∈ range (v t) ∧
      h.vertexLabel (P.nodeVertex (node b)) ∈ range (v t) ∧
      h.vertexLabel (P.nodeVertex (node c)) ∈ range (v t) := by
  obtain ⟨a', b', c', ha, hb, hc, hf⟩ := hf
  obtain ⟨cl, hcl, -⟩ := H.exists_cell_of_listFace hf
  obtain ⟨m, hm, hma, hmb, hmc⟩ := hf
  rw [hn.vertex _ _ ha, hn.vertex _ _ hb, hn.vertex _ _ hc]
  exact ⟨cl.1, hn.vertex_mem H hcount (List.mem_flatten.2 ⟨m, hm, hma⟩) (hcl a' (by simp)),
    hn.vertex_mem H hcount (List.mem_flatten.2 ⟨m, hm, hmb⟩) (hcl b' (by simp)),
    hn.vertex_mem H hcount (List.mem_flatten.2 ⟨m, hm, hmc⟩) (hcl c' (by simp))⟩

include hinj

/-- The vertices of the nodes of a face are a face. -/
theorem IsNodeChoice.cellFill {a b c : Fin ((cutChains d x₀).1 + 1)}
    (hf : twinFace (cutChains d x₀) H.collapse a b c) :
    h.simplicialComplex.CellFill (P.nodeVertex (node a)) (P.nodeVertex (node b))
      (P.nodeVertex (node c)) :=
  let ⟨t, ha, hb, hc⟩ := hn.exists_range hcount hf
  cellFill_of_range hinj t ha hb hc

variable {α : Type*} {F : α → α → α → Prop} {X pos : α → α → Prop} {B K : ℕ}
  {g : Fin (d.1 + 1) → α} {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List α}
  {f' : h.simplicialComplex.Vertex → α}
  {π' : h.simplicialComplex.Vertex → h.simplicialComplex.Vertex → List α}
  {θ : h.simplicialComplex.Vertex → List α} {r : Point P.count → α × α}
  {τ : Point P.count → List α}
  (hr : P.IsRelativeSplitMap F X pos (g ∘ h.vertexLabel)
    (fun a b => π (h.vertexLabel a) (h.vertexLabel b)) B f' π' θ s r τ)
  (hX : IsMarking F X) (hrefl : ∀ a, F a a a) (hedge : ∀ a b, X a b → F a a b)
  (hlake : ∀ e, h.simplicialComplex.kind e ≠ .glued →
    let a := v (dartEquiv h e).1 (dartEquiv h e).2.1
    let b := v (dartEquiv h e).1 (far (dartEquiv h e).2)
    P.count e ≤ 1 ∧ (P.count e = 1 ↔ X (g a) (g b)) ∧ π a b = [g a, g b])
  (hpoint : ∀ p : Point P.count, h.simplicialComplex.kind p.1 ≠ .glued →
    let a := g (v (dartEquiv h p.1).1 (dartEquiv h p.1).2.1)
    let b := g (v (dartEquiv h p.1).1 (far (dartEquiv h p.1).2))
    r p = (if s p then (a, b) else (b, a)) ∧ MovesWithin F B (τ p) [(r p).1, a])
  (hs : P.IsCoorientation s) (hC : IsTriangular h.simplicialComplex)
  (harc : ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
    j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
    ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
      (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
        ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
  (hK : Nat.card P.SplitNode ≤ K)
include hr hX hrefl hedge hlake hpoint hx hs hC harc hK

/-- **The map on the labels.** -/
theorem IsNodeChoice.exists_nodeMap :
    ∃ π₁, IsWalkMap (twinFace (cutChains d x₀) H.collapse) F (60 * (B + 1) * (K + 1))
        (7 * (60 * (B + 1) * (K + 1))) (fun a => sideValue f' r (node a)) π₁ ∧
      (∀ a b, twinFace (cutChains d x₀) H.collapse a a b →
        MovesWithin F (60 * (B + 1) * (K + 1)) (π₁ a b) (sideTrack f' r τ (node a) ++
          (π' (P.nodeVertex (node a)) (P.nodeVertex (node b)) ++
            (sideTrack f' r τ (node b)).reverse))) ∧
      (∀ a b, listFace (cutChains d x₀) a a b → IsFlat X (π₁ a b)) ∧
      (∀ a b, a ≠ b → IsTwin H.collapse a b →
        X (sideValue f' r (node a)) (sideValue f' r (node b)) ∧
          π₁ a b = [sideValue f' r (node a), sideValue f' r (node b)]) ∧
      ∀ a b, a ≠ b → listFace (cutChains d x₀) a a b →
        (∃ e, h.simplicialComplex.kind e ≠ .glued ∧ InFace h e (nodePlace x s (node a)) ∧
          InFace h e (nodePlace x s (node b))) →
        π₁ a b = [sideValue f' r (node a), sideValue f' r (node b)] := by
  classical
  have : Finite h.simplicialComplex.Vertex := Quotient.finite _
  have : Fintype P.SplitNode := Fintype.ofFinite _
  set G := twinFace (cutChains d x₀) H.collapse with hGdef
  set f₁ := fun a => sideValue f' r (node a) with hf₁
  set T := fun a => sideTrack f' r τ (node a) with hTdef
  set M := 60 * (B + 1) * (K + 1) with hMdef
  have hM : 60 * (B + 1) ≤ M := Nat.le_mul_of_pos_right _ (Nat.succ_pos K)
  let conj := fun a b =>
    T a ++ (π' (P.nodeVertex (node a)) (P.nodeVertex (node b)) ++ (T b).reverse)
  have hT : ∀ a, IsTrack F (B + 1) (T a) (f₁ a) (f' (P.nodeVertex (node a))) := fun a =>
    hr.toIsSplitMap.isTrack_node hX hedge _
  have hjoin : ∀ a b, G a a b → IsTrack F (3 * B + 3) (conj a b) (f₁ a) (f₁ b) := fun a b hab => by
    have hw := hr.walkMap.walk _ _ (hn.cellFill hcount hinj hab)
    have hmid : IsTrack F (B + 1) (π' (P.nodeVertex (node a)) (P.nodeVertex (node b)))
        (f' (P.nodeVertex (node a))) (f' (P.nodeVertex (node b))) :=
      ⟨(hr.walkMap.ends _ _).1, (hr.walkMap.ends _ _).2,
        hw.1.imp fun _ _ e => IsWalkMap.track_step hX.isFaceRel e, hw.2⟩
    exact (((hT a).append (hmid.append (hT b).reverse (hrefl _)) (hrefl _))).mono (by omega)
  have hedgeMap : ∀ {u w : α}, (u = w ∨ F u u w) →
      List.IsChain (fun p q => F p p q) [u, w] := fun {u w} e =>
    List.isChain_cons_cons.2 ⟨e.elim (fun e => e ▸ hrefl u) id, List.isChain_singleton _⟩
  have key : ∀ a b, ∃ m : List α, m.head? = some (f₁ a) ∧ m.getLast? = some (f₁ b) ∧
      (a = b → m = [f₁ a]) ∧
      (G a a b → m.IsChain (fun p q => F p p q) ∧ m.length ≤ M + 1 ∧
        MovesWithin F M m (conj a b)) ∧
      (listFace (cutChains d x₀) a a b → IsFlat X m) ∧
      (a ≠ b → IsTwin H.collapse a b → X (f₁ a) (f₁ b) ∧ m = [f₁ a, f₁ b]) ∧
      (a ≠ b → listFace (cutChains d x₀) a a b →
        (∃ e, h.simplicialComplex.kind e ≠ .glued ∧ InFace h e (nodePlace x s (node a)) ∧
          InFace h e (nodePlace x s (node b))) → m = [f₁ a, f₁ b]) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      refine ⟨[f₁ a], rfl, rfl, fun _ => rfl, fun _ => ⟨List.isChain_singleton _, by simp, ?_⟩,
        fun _ => List.isChain_singleton _, fun e => (e rfl).elim, fun e => (e rfl).elim⟩
      simp only [conj, hr.walkMap.self]
      exact ((hT a).moves_append_reverse.symm.trans
        (MovesWithin.repeat_join (hT a).last _)).mono (by omega)
    by_cases htw : IsTwin H.collapse a b
    · have ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten := by
        by_cases h0 : (a : ℕ) = 0
        · exact H.mem_flatten_of_twin
            (H.mem_flatten fun e => hab (Fin.ext (h0.trans e.symm))) htw.symm
        · exact H.mem_flatten h0
      obtain ⟨p, β, hpa, hpb⟩ := hn.twin a b ha hab htw
      have hcross : X (f₁ a) (f₁ b) := by
        have hc := (hr.cross p).1
        cases β
        · simpa [hf₁, hpa, hpb, sideValue] using hc
        · simpa [hf₁, hpa, hpb, sideValue] using hX.symm hc
      refine ⟨[f₁ a, f₁ b], rfl, rfl, fun e => (hab e).elim,
        fun _ => ⟨hedgeMap (Or.inr (hedge _ _ hcross)), (show 2 ≤ M + 1 by omega), ?_⟩,
        fun e => absurd (H.eq_of_twin_member htw e) hab, fun _ _ => ⟨hcross, rfl⟩,
        fun _ _ _ => rfl⟩
      have := hr.toIsSplitMap.moves_two_sides hr.walkMap p β
      simp only [conj, hf₁, hTdef, hpa, hpb]
      exact this.mono (by omega)
    by_cases hlist : listFace (cutChains d x₀) a a b
    · by_cases hlk : ∃ e, h.simplicialComplex.kind e ≠ .glued ∧
          InFace h e (nodePlace x s (node a)) ∧ InFace h e (nodePlace x s (node b))
      · obtain ⟨e, he, hina, hinb⟩ := hlk
        obtain ⟨hoff, hadj, hmove⟩ := moves_lakePair hr hinj hlake hX hedge hpoint hx hcount hs hC
          hn (fun t _ _ _ => cellFill_of_range hinj t) hlist he hina hinb
        exact ⟨[f₁ a, f₁ b], rfl, rfl, fun e => (hab e).elim,
          fun _ => ⟨hedgeMap hadj, (show 2 ≤ M + 1 by omega), hmove.mono (by omega)⟩,
          fun _ => List.isChain_cons_cons.2 ⟨hoff, List.isChain_singleton _⟩,
          fun _ e => (htw e).elim, fun _ _ _ => rfl⟩
      · obtain ⟨t, ht, hpath⟩ := hn.exists_path H hcount hs hinj hC harc
          (isFaceRel_listFace.rot hlist)
        obtain ⟨l, hl₀, hl₁, hl, hlen⟩ :=
          exists_chain_length_le_card (fun _ _ e => NodeStep.symm e) hpath
        rw [← Nat.card_eq_fintype_card] at hlen
        have hlS := forall_mem_of_isChain
          (p := fun w => h.vertexLabel (P.nodeVertex w) ∈ range (v t)) (fun e => e.2.2) hl₀
          (ht a (by simp)) hl
        obtain ⟨m, hm₀, hm₁, hm, hmlen, hmove⟩ := hr.toIsSplitMap.exists_flatWalk_in hX hedge
          hr.walkMap (S := {u | h.vertexLabel u ∈ range (v t)})
          (fun _ ha _ hb _ hc => cellFill_of_range hinj t ha hb hc) hrefl hr.reverse hl₀ hl₁
          (hl.imp fun _ _ e => e.1) hlS (hlen.trans hK)
        exact ⟨m, hm₀, hm₁, fun e => (hab e).elim,
          fun _ => ⟨hm.imp fun _ _ e => e.1, hmlen.trans (Nat.le_succ _), hmove⟩,
          fun _ => hm.imp fun _ _ e => e.2, fun _ e => (htw e).elim,
          fun _ _ e => (hlk e).elim⟩
    · have hh : (conj a b).head? = some (f₁ a) := by
        simp only [conj]
        rw [List.head?_append, (hT a).head]
        rfl
      have hl : (conj a b).getLast? = some (f₁ b) := by
        simp only [conj]
        rw [List.getLast?_append, List.getLast?_append, (hT b).reverse.last]
        rfl
      exact ⟨conj a b, hh, hl, fun e => (hab e).elim,
        fun hG => ⟨(hjoin a b hG).chain.imp fun _ _ e => hX.isFaceRel.rot e.1,
          (hjoin a b hG).length_le.trans (by omega), .refl _ _⟩,
        fun e => (hlist e).elim, fun _ e => (htw e).elim, fun _ e => (hlist e).elim⟩
  choose π₁ h₀ h₁ hself hG hflat htwin hlk using key
  have hbase : IsWalkMap G F B B (fun a => f' (P.nodeVertex (node a)))
      (fun a b => π' (P.nodeVertex (node a)) (P.nodeVertex (node b))) :=
    ⟨fun a => hr.walkMap.self _, fun a b => hr.walkMap.ends _ _,
      fun a b hab => hr.walkMap.walk _ _ (hn.cellFill hcount hinj hab),
      fun a b c habc => hr.walkMap.face _ _ _ (hn.cellFill hcount hinj habc)⟩
  refine ⟨π₁, (hbase.of_tracks H.isFaceRel_twinFace hT (fun a => hself a a rfl)
      (fun a b => ⟨h₀ a b, h₁ a b⟩) (fun a b hab => ⟨(hG a b hab).1, (hG a b hab).2.1⟩)
      (K := M) (fun a b hab => by
        simpa [conj, List.append_assoc] using (hG a b hab).2.2)).mono le_rfl (by omega),
    fun a b hab => (hG a b hab).2.2, hflat, htwin, hlk⟩

omit hx hrefl hlake hpoint in
/-- **The walks along the surface.** -/
theorem IsNodeChoice.exists_nodeSlide {a a' b b' : Fin ((cutChains d x₀).1 + 1)} (ha : a ≠ a')
    (ht : IsTwin H.collapse a a') (ht' : IsTwin H.collapse b b') (hb : b ≠ b')
    (hab : listFace (cutChains d x₀) a a b)
    (hband : H.collapse (Pi.single a 1) ∈ placedBand v x {0} ∧
      H.collapse (Pi.single b 1) ∈ placedBand v x {0}) :
    ∃ (k : ℕ) (l l' : List α), k ≤ 60 * (B + 1) * (K + 1) ∧
      SlideWalk F X (sideValue f' r (node a), sideValue f' r (node a'))
        (sideValue f' r (node b), sideValue f' r (node b')) k l l' ∧
      MovesWithin F (60 * (B + 1) * (K + 1)) l (sideTrack f' r τ (node a) ++
        (π' (P.nodeVertex (node a)) (P.nodeVertex (node b)) ++
          (sideTrack f' r τ (node b)).reverse)) ∧
      MovesWithin F (60 * (B + 1) * (K + 1)) l' (sideTrack f' r τ (node a') ++
        (π' (P.nodeVertex (node a')) (P.nodeVertex (node b')) ++
          (sideTrack f' r τ (node b')).reverse)) := by
  classical
  have : Finite h.simplicialComplex.Vertex := Quotient.finite _
  have : Fintype P.SplitNode := Fintype.ofFinite _
  obtain ⟨m, hm, hma, -, hmb⟩ := hab
  obtain ⟨t, p, q, β, hpa, hqb, hpath, hpm, hqm⟩ :=
    hn.exists_surfacePath H hcount hs hinj hC harc ⟨m, hm, hma, hma, hmb⟩ hband.1 hband.2
  have other : ∀ {u u' : Fin ((cutChains d x₀).1 + 1)} {p : Point P.count},
      (u : ℕ) ∈ (cutChains d x₀).2.flatten → u ≠ u' → IsTwin H.collapse u u' →
      node u = .inl (p, β) → node u' = .inl (p, !β) := fun hu hne htw e => by
    obtain ⟨p', β', h₁, h₂⟩ := hn.twin _ _ hu hne htw
    rw [h₁, Sum.inl.injEq, Prod.mk.injEq] at e
    rw [h₂, e.1, e.2]
  have hpa' := other (List.mem_flatten.2 ⟨m, hm, hma⟩) ha ht hpa
  have hqb' := other (List.mem_flatten.2 ⟨m, hm, hmb⟩) hb ht' hqb
  obtain ⟨z, hz₀, hz₁, hz, hzlen⟩ :=
    exists_chain_length_le_card (fun _ _ e => PointStep.symm e) hpath
  have hzS := forall_mem_of_isChain
    (p := fun w => h.vertexLabel (pointVertex w) ∈ range (v t)) (fun e => e.2.2) hz₀ hpm hz
  have hle : Fintype.card (Point P.count) ≤ Nat.card P.SplitNode :=
    Nat.card_eq_fintype_card (α := Point P.count) ▸
      Nat.card_le_card_of_injective (fun p => (.inl (p, false) : P.SplitNode)) fun p q e =>
        congrArg Prod.fst (Sum.inl.inj e)
  obtain ⟨k, l, l', hk, hwalk, hl, hl'⟩ := hr.toIsSplitMap.exists_slideWalk_in hX hedge
    hr.walkMap (S := {u | h.vertexLabel u ∈ range (v t)})
    (fun _ ha _ hb _ hc => cellFill_of_range hinj t ha hb hc) hz₀ hz₁
    (hz.imp fun _ _ e => e.1) hzS (hzlen.trans (hle.trans hK))
  cases β
  · exact ⟨k, l, l', hk, by simpa [hpa, hpa', hqb, hqb', sideValue] using hwalk,
      by simpa [hpa, hqb, nodeVertex] using hl, by simpa [hpa', hqb', nodeVertex] using hl'⟩
  · exact ⟨k, l', l, hk, by simpa [hpa, hpa', hqb, hqb', sideValue, Prod.swap] using hwalk.swap hX,
      by simpa [hpa, hqb, nodeVertex] using hl', by simpa [hpa', hqb', nodeVertex] using hl⟩

end LowDimensionalTopology.Tower
