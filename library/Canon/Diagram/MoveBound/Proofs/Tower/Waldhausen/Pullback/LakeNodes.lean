/-
Nodes over the old lakes of a collapsed cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.NodeChoice
import Canon.Lemmas.LowDimensionalTopology.Tower.LakeEdges
import Canon.Lemmas.LowDimensionalTopology.Tower.RetractedFaces
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitMap
import Canon.Lemmas.LowDimensionalTopology.Tower.StillFaces

/-!
# Nodes over the lakes

On an old lake an edge has one point at most, its track is straight and the map is simplicial.  A
node whose mark lies there has as value the image of the end next to it, and two such nodes of
one cell are joined by an edge off the marked surface.

## Main results

* `LowDimensionalTopology.Tower.exists_lakeEnd`: the end next to a node on a lake.
* `LowDimensionalTopology.Tower.moves_lakePair`: two nodes on a lake are joined straight.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern
open NormalSurfaces.Knottedness.Simplicial (apex far)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A corner of a face is the tail of one of its darts. -/
theorem exists_face_tail : ∀ (z : Simplicial.EdgeDart) (c : Fin 4), c ≠ apex z →
    ∃ z' : Simplicial.EdgeDart, apex z' = apex z ∧ z'.1 = c := by decide +kernel

/-- Two corners of a face are the ends of one of its darts. -/
theorem exists_face_edge : ∀ (z : Simplicial.EdgeDart) (a b : Fin 4),
    a ≠ apex z → b ≠ apex z → a ≠ b →
    ∃ z' : Simplicial.EdgeDart, apex z' = apex z ∧
      (z'.1 = a ∧ far z' = b ∨ z'.1 = b ∧ far z' = a) := by
  have key : ∀ (z : Simplicial.EdgeDart) (a b : Fin 4), a = apex z ∨ b = apex z ∨ a = b ∨
      ∃ z' : Simplicial.EdgeDart, apex z' = apex z ∧
        (z'.1 = a ∧ far z' = b ∨ z'.1 = b ∧ far z' = a) := by decide +kernel
  exact fun z a b ha hb hab => (((key z a b).resolve_left ha).resolve_left hb).resolve_left hab

variable {d : ℕ × List (List ℕ)} {Vd v : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x₀ x : Fin (tetraList d).length × Fin 10 → ℕ} {h : IsStageData v}

/-- Weights carried by the face of a dart. -/
def InFace (h : IsStageData v) (e : Fin h.simplicialComplex.size)
    (z : Fin (d.1 + 1) → ℝ) : Prop :=
  ∀ i, z i ≠ 0 → ∃ c, c ≠ apex (dartEquiv h e).2 ∧ v (dartEquiv h e).1 c = i

/-- A dart with the face of a lake dart is on a lake. -/
theorem kind_ne_glued_of_face {e e' : Fin h.simplicialComplex.size}
    (he : h.simplicialComplex.kind e ≠ .glued) (ht : (dartEquiv h e').1 = (dartEquiv h e).1)
    (ha : apex (dartEquiv h e').2 = apex (dartEquiv h e).2) :
    h.simplicialComplex.kind e' ≠ .glued := fun hk => by
  obtain ⟨q, hq, -⟩ := exists_matched_glue hk
  rw [ht, ha] at hq
  exact he (kind_of_matched hq)

variable {α : Type*} {F : α → α → α → Prop} {X : α → α → Prop} {pos : α → α → Prop} {B : ℕ}
  {P : h.simplicialComplex.Pattern} {s : Point P.count → Bool}
  {g : Fin (d.1 + 1) → α} {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List α}
  {f' : h.simplicialComplex.Vertex → α}
  {π' : h.simplicialComplex.Vertex → h.simplicialComplex.Vertex → List α}
  {θ : h.simplicialComplex.Vertex → List α} {r : Point P.count → α × α}
  {τ : Point P.count → List α}
  (hr : P.IsRelativeSplitMap F X pos (g ∘ h.vertexLabel)
    (fun a b => π (h.vertexLabel a) (h.vertexLabel b)) B f' π' θ s r τ)
  (hinj : Injective h.vertexLabel)
  (hlake : ∀ e, h.simplicialComplex.kind e ≠ .glued →
    let a := v (dartEquiv h e).1 (dartEquiv h e).2.1
    let b := v (dartEquiv h e).1 (far (dartEquiv h e).2)
    P.count e ≤ 1 ∧ (P.count e = 1 ↔ X (g a) (g b)) ∧ π a b = [g a, g b])
include hr hinj

omit hinj in
/-- A label of a lake face is a vertex where the map is the first one. -/
theorem exists_lakeVertex {e : Fin h.simplicialComplex.size}
    (he : h.simplicialComplex.kind e ≠ .glued) {c : Fin 4} (hc : c ≠ apex (dartEquiv h e).2) :
    ∃ w, h.vertexLabel w = v (dartEquiv h e).1 c ∧ f' w = g (v (dartEquiv h e).1 c) ∧
      θ w = [f' w] := by
  obtain ⟨z, hza, hz⟩ := exists_face_tail (dartEquiv h e).2 c hc
  set e' := (dartEquiv h).symm ((dartEquiv h e).1, z) with he'
  have hd : dartEquiv h e' = ((dartEquiv h e).1, z) := (dartEquiv h).apply_symm_apply _
  have hk := kind_ne_glued_of_face he (by rw [hd]) (by rw [hd]; exact hza)
  have hlab : h.vertexLabel (h.simplicialComplex.vertexOf e') = v (dartEquiv h e).1 c := by
    show v (dartEquiv h e').1 (dartEquiv h e').2.1 = _
    rw [hd, hz]
  obtain ⟨hθ, -⟩ := hr.boundary e' hk
  have hhead := (hr.track_base (h.simplicialComplex.vertexOf e')).head
  rw [hθ, List.head?_cons, Option.some.injEq] at hhead
  refine ⟨_, hlab, ?_, by rw [hθ, hhead]⟩
  rw [← hhead, comp_apply, hlab]

include hlake

/-- Two labels of a lake face are joined straight, either way. -/
theorem lakeWalk {e : Fin h.simplicialComplex.size} (he : h.simplicialComplex.kind e ≠ .glued)
    {a b : h.simplicialComplex.Vertex} (hne : a ≠ b)
    (ha : ∃ c, c ≠ apex (dartEquiv h e).2 ∧ v (dartEquiv h e).1 c = h.vertexLabel a)
    (hb : ∃ c, c ≠ apex (dartEquiv h e).2 ∧ v (dartEquiv h e).1 c = h.vertexLabel b) :
    π' a b = [f' a, f' b] := by
  obtain ⟨ca, hca, hva⟩ := ha
  obtain ⟨cb, hcb, hvb⟩ := hb
  have hcab : ca ≠ cb := fun e' => hne (hinj (by rw [← hva, ← hvb, e']))
  obtain ⟨z, hza, hz⟩ := exists_face_edge (dartEquiv h e).2 ca cb hca hcb hcab
  set e' := (dartEquiv h).symm ((dartEquiv h e).1, z) with he'
  have hd : dartEquiv h e' = ((dartEquiv h e).1, z) := (dartEquiv h).apply_symm_apply _
  have hk := kind_ne_glued_of_face he (by rw [hd]) (by rw [hd]; exact hza)
  have htail : h.vertexLabel (h.simplicialComplex.vertexOf e') = v (dartEquiv h e).1 z.1 := by
    show v (dartEquiv h e').1 (dartEquiv h e').2.1 = _
    rw [hd]
  have hhead : h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e')) =
      v (dartEquiv h e).1 (far z) := by
    rw [h.vertexLabel_vertexOf_flip]
    show v (dartEquiv h e').1 (far (dartEquiv h e').2) = _
    rw [hd]
  have hf : ∀ w : h.simplicialComplex.Vertex, ∀ c, c ≠ apex (dartEquiv h e).2 →
      v (dartEquiv h e).1 c = h.vertexLabel w → f' w = g (h.vertexLabel w) := fun w c hc hvc => by
    obtain ⟨w', h₁, h₂, -⟩ := exists_lakeVertex hr he hc
    obtain rfl : w' = w := hinj (h₁.trans hvc)
    rw [h₂, hvc]
  obtain ⟨-, -, hπ⟩ := hlake e' hk
  have hbd := (hr.boundary e' hk).2
  simp only [hd] at hπ
  simp only [htail, hhead] at hbd
  rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : a = h.simplicialComplex.vertexOf e' := hinj (by rw [← hva, htail])
    obtain rfl : b = h.simplicialComplex.vertexOf (h.simplicialComplex.flip e') :=
      hinj (by rw [← hvb, hhead])
    rw [hbd, hπ, hf _ _ hca hva, hf _ _ hcb hvb, ← hva, ← hvb]
  · obtain rfl : b = h.simplicialComplex.vertexOf e' := hinj (by rw [← hvb, htail])
    obtain rfl : a = h.simplicialComplex.vertexOf (h.simplicialComplex.flip e') :=
      hinj (by rw [← hva, hhead])
    rw [hr.reverse, hbd, hπ, hf _ _ hca hva, hf _ _ hcb hvb, ← hva, ← hvb]
    rfl

variable (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
  (hpoint : ∀ p : Point P.count, h.simplicialComplex.kind p.1 ≠ .glued →
    let a := g (v (dartEquiv h p.1).1 (dartEquiv h p.1).2.1)
    let b := g (v (dartEquiv h p.1).1 (far (dartEquiv h p.1).2))
    r p = (if s p then (a, b) else (b, a)) ∧ MovesWithin F B (τ p) [(r p).1, a])
  (hx : IsLabelledNumbers v x) (hcount : ∀ e, P.count e + 1 = dartGaps x e)
  (hs : P.IsCoorientation s) (hC : IsTriangular h.simplicialComplex)
  {H : IsRenamed d Vd v x₀ x} {node : Fin ((cutChains d x₀).1 + 1) → P.SplitNode}
  (hn : IsNodeChoice H s node)
include hX hedge hpoint hx hcount hs hC hn

/-- **The end next to a node on a lake.** -/
theorem exists_lakeEnd {a : Fin ((cutChains d x₀).1 + 1)}
    (ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten) {e : Fin h.simplicialComplex.size}
    (he : h.simplicialComplex.kind e ≠ .glued) (hin : InFace h e (nodePlace x s (node a))) :
    ∃ we : h.simplicialComplex.Vertex,
      (∃ c, c ≠ apex (dartEquiv h e).2 ∧ v (dartEquiv h e).1 c = h.vertexLabel we) ∧
      (∃ c, c ≠ apex (dartEquiv h e).2 ∧
        v (dartEquiv h e).1 c = h.vertexLabel (P.nodeVertex (node a))) ∧
      f' we = g (h.vertexLabel we) ∧
      sideValue f' r (node a) = f' we ∧
      1 / 2 < nodePlace x s (node a) (h.vertexLabel we) ∧
      (∀ t b b', v t b = h.vertexLabel we → b' ≠ b → nodePlace x s (node a) (v t b') ≠ 0 →
        edgeGaps x t b b' ≤ 2) ∧
      MovesWithin F (B + 2) (sideTrack f' r τ (node a))
        [f' we, f' (P.nodeVertex (node a))] := by
  have hf : ∀ w, (∃ c, c ≠ apex (dartEquiv h e).2 ∧ v (dartEquiv h e).1 c = h.vertexLabel w) →
      f' w = g (h.vertexLabel w) := fun w ⟨c, hc, hvc⟩ => by
    obtain ⟨w', h₁, h₂, -⟩ := exists_lakeVertex hr he hc
    obtain rfl : w' = w := hinj (h₁.trans hvc)
    rw [h₂, hvc]
  have hvm := hin _ (nodePlace_vertex_pos (s := s) hcount (node a)).ne'
  rcases hna : node a with ⟨p, β⟩ | w
  swap
  · rw [hna] at hvm
    refine ⟨w, hvm, hvm, hf w hvm, rfl, by simp [nodePlace]; norm_num,
      fun t b b' hb hne hz => ?_, ?_⟩
    · have hb' : v t b' = h.vertexLabel w := by
        by_contra hn'
        simp [nodePlace, hn'] at hz
      exact absurd (hx.label_injective t (hb'.trans hb.symm)) hne
    · exact ((MovesWithin.repeat_last (F := F) (w := [f' w]) rfl).mono (by omega))
  rw [hna] at hin hvm
  obtain ⟨h₀, h₁⟩ := sideQuarter_bound (s := s) hcount (p, β)
  have hnz := placeMap_dartPoint_ne_zero_iff (x := x) p.1 h₀ h₁
  -- the point is on a lake dart
  have hlk : h.simplicialComplex.kind p.1 ≠ .glued := by
    refine hn.lake a p β ha hna ?_
    obtain ⟨ca, hca, hva⟩ := hin _ ((hnz _).2 (Or.inl rfl))
    obtain ⟨cb, hcb, hvb⟩ := hin _ ((hnz _).2 (Or.inr rfl))
    have hcab : ca ≠ cb := fun e' => vertexLabel_ne_flip (h := h) p.1 (by rw [← hva, ← hvb, e'])
    obtain ⟨z, hza, hz⟩ := exists_face_edge (dartEquiv h e).2 ca cb hca hcb hcab
    set e' := (dartEquiv h).symm ((dartEquiv h e).1, z) with he'
    have hd : dartEquiv h e' = ((dartEquiv h e).1, z) := (dartEquiv h).apply_symm_apply _
    have htail : h.vertexLabel (h.simplicialComplex.vertexOf e') = v (dartEquiv h e).1 z.1 := by
      show v (dartEquiv h e').1 (dartEquiv h e').2.1 = _
      rw [hd]
    have hhead : h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip e')) =
        v (dartEquiv h e).1 (far z) := by
      rw [h.vertexLabel_vertexOf_flip]
      show v (dartEquiv h e').1 (far (dartEquiv h e').2) = _
      rw [hd]
    obtain ⟨q, hq, hqm, -⟩ := exists_point_of_ends (x := x) hcount hs hinj hC p (e := e')
      fun i => by
        rw [htail, hhead]
        rcases hz with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂, hva, hvb]
        exact or_comm
    exact ⟨q, hq ▸ kind_ne_glued_of_face he (by rw [hd]) (by rw [hd]; exact hza), hqm⟩
  obtain ⟨hone, -, -⟩ := hlake p.1 hlk
  obtain ⟨hrp, hτ⟩ := hpoint p hlk
  have hcp := hcount p.1
  have hp0 : p.2.1 = 0 := by have := p.2.2; omega
  have hG : dartGaps x p.1 = 2 := by have := p.2.2; omega
  set wt := h.simplicialComplex.vertexOf p.1 with hwt
  set wh := h.simplicialComplex.vertexOf (h.simplicialComplex.flip p.1) with hwh
  have et : h.vertexLabel wt = v (dartEquiv h p.1).1 (dartEquiv h p.1).2.1 :=
    h.vertexLabel_vertexOf _
  have eh : h.vertexLabel wh = v (dartEquiv h p.1).1 (far (dartEquiv h p.1).2) :=
    h.vertexLabel_vertexOf_flip _
  have hmt := hin _ ((hnz _).2 (Or.inl rfl))
  have hmh := hin _ ((hnz _).2 (Or.inr rfl))
  rw [← et, ← eh, ← hf wt hmt, ← hf wh hmh] at hrp
  rw [← et, ← hf wt hmt] at hτ
  have hne := vertexLabel_ne_flip (h := h) p.1
  have hstep : F (f' wt) (f' wh) (f' wt) ∧ F (f' wh) (f' wt) (f' wh) := by
    obtain ⟨hc, -⟩ := hr.cross p
    rw [hrp] at hc
    refine IsWalkMap.track_step hX.isFaceRel ?_
    cases hs' : s p <;> simp [hs'] at hc
    · exact hedge _ _ (hX.symm hc)
    · exact hedge _ _ hc
  -- the quarters passed
  have hq : sideQuarter s (p, β) = if β = s p then 5 else 3 := by
    simp only [sideQuarter, hp0]
  have hval : nodePlace x s (.inl (p, β)) =
      (Pi.single (h.vertexLabel wt) (1 - (sideQuarter s (p, β) : ℝ) / 8) +
        Pi.single (h.vertexLabel wh) ((sideQuarter s (p, β) : ℝ) / 8) :
          Fin (d.1 + 1) → ℝ) := by
    show placeMap v _ (dartPoint x p.1 (sideQuarter s (p, β))) = _
    rw [placeMap_dartPoint, hG]
    norm_num
    rfl
  have hgap : ∀ (w w' : h.simplicialComplex.Vertex), (w = wt ∧ w' = wh ∨ w = wh ∧ w' = wt) →
      ∀ t b b', v t b = h.vertexLabel w → b' ≠ b → nodePlace x s (.inl (p, β)) (v t b') ≠ 0 →
        edgeGaps x t b b' ≤ 2 := by
    intro w w' hww t b b' hb hbne hz
    have hb' : v t b' = h.vertexLabel w' := by
      rcases (hnz _).1 hz with e' | e' <;> rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hx.label_injective t (e'.trans hb.symm)) hbne
      · exact e'
      · exact e'
      · exact absurd (hx.label_injective t (e'.trans hb.symm)) hbne
    rcases hww with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_of_eq ((hx.edgeGaps_eq t (dartEquiv h p.1).1 b b' (dartEquiv h p.1).2.1
        (far (dartEquiv h p.1).2) (hb.trans et) (hb'.trans eh)).trans hG)
    · rw [edgeGaps_comm]
      exact le_of_eq ((hx.edgeGaps_eq t (dartEquiv h p.1).1 b' b (dartEquiv h p.1).2.1
        (far (dartEquiv h p.1).2) (hb'.trans et) (hb.trans eh)).trans hG)
  by_cases hβ : β = s p
  · refine ⟨wh, hmh, hmt, hf wh hmh, ?_, ?_, hgap wh wt (Or.inr ⟨rfl, rfl⟩), ?_⟩
    · cases hs' : s p <;> simp [sideValue, hβ, hs', hrp]
    · rw [hval, hq, if_pos hβ, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (show h.vertexLabel wh ≠ h.vertexLabel wt from hne.symm)]
      norm_num
    · cases hs' : s p <;> simp only [hs', Bool.false_eq_true, if_false, if_true] at hrp <;>
        rw [hrp] at hτ <;> simp only [sideTrack, hβ, hs', Sum.elim_inl, Bool.false_eq_true,
          if_false, if_true, nodeVertex, pointVertex, hrp]
      · exact hτ.mono (by omega)
      · exact ((hτ.append_left [f' wh]).trans
          (MovesWithin.of_move (PathMove.repeated (F := F) [f' wh] [] (f' wt)))).mono (by omega)
  · refine ⟨wt, hmt, hmt, hf wt hmt, ?_, ?_, hgap wt wh (Or.inl ⟨rfl, rfl⟩), ?_⟩
    · cases hs' : s p <;> cases β <;> simp [hs'] at hβ <;> simp [sideValue, hs', hrp]
    · rw [hval, hq, if_neg hβ, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (show h.vertexLabel wt ≠ h.vertexLabel wh from hne)]
      norm_num
    · cases hs' : s p <;> cases β <;> simp [hs'] at hβ <;>
        simp only [hs', Bool.false_eq_true, if_false, if_true] at hrp <;>
        rw [hrp] at hτ <;> simp only [sideTrack, Sum.elim_inl, Bool.false_eq_true,
          if_false, if_true, nodeVertex, pointVertex, hrp]
      · exact ((hτ.append_left [f' wt]).trans
          (MovesWithin.of_move (PathMove.face (F := F) [] [] _ _ _ hstep.1))).mono (by omega)
      · exact hτ.mono (by omega)

variable (hcell : ∀ (t : Fin (tetraList d).length) (a b c : h.simplicialComplex.Vertex),
  h.vertexLabel a ∈ range (v t) → h.vertexLabel b ∈ range (v t) → h.vertexLabel c ∈ range (v t) →
    h.simplicialComplex.CellFill a b c)
include hcell

/-- **Two nodes of one cell on one lake are joined straight, off the surface.** -/
theorem moves_lakePair {a b : Fin ((cutChains d x₀).1 + 1)}
    (hab : listFace (cutChains d x₀) a a b) {e : Fin h.simplicialComplex.size}
    (he : h.simplicialComplex.kind e ≠ .glued) (hina : InFace h e (nodePlace x s (node a)))
    (hinb : InFace h e (nodePlace x s (node b))) :
    ¬ X (sideValue f' r (node a)) (sideValue f' r (node b)) ∧
      (sideValue f' r (node a) = sideValue f' r (node b) ∨
        F (sideValue f' r (node a)) (sideValue f' r (node a)) (sideValue f' r (node b))) ∧
      MovesWithin F (20 * (B + 1)) [sideValue f' r (node a), sideValue f' r (node b)]
        (sideTrack f' r τ (node a) ++ (π' (P.nodeVertex (node a)) (P.nodeVertex (node b)) ++
          (sideTrack f' r τ (node b)).reverse)) := by
  classical
  obtain ⟨c, hc, -⟩ := H.exists_cell_of_listFace hab
  obtain ⟨m, hm, hma, -, hmb⟩ := hab
  have hfa : (a : ℕ) ∈ (cutChains d x₀).2.flatten := List.mem_flatten.2 ⟨m, hm, hma⟩
  have hfb : (b : ℕ) ∈ (cutChains d x₀).2.flatten := List.mem_flatten.2 ⟨m, hm, hmb⟩
  obtain ⟨ea, hea, hta, hga, hva, hwa, hgapa, hmova⟩ :=
    exists_lakeEnd hr hinj hlake hX hedge hpoint hx hcount hs hC hn hfa he hina
  obtain ⟨eb, heb, htb, hgb, hvb, hwb, hgapb, hmovb⟩ :=
    exists_lakeEnd hr hinj hlake hX hedge hpoint hx hcount hs hC hn hfb he hinb
  set ta := P.nodeVertex (node a)
  set tb := P.nodeVertex (node b)
  rw [hva, hvb]
  have hmark : ∀ u : Fin ((cutChains d x₀).1 + 1), (u : ℕ) ∈ (cutChains d x₀).2.flatten →
      u ∈ [a, a, b] →
      ∃ j : CutCorner (positionCuts c.2),
        nodePlace x s (node u) = placeMap v c.1 (positionPoint c j) := fun u hu hu' => by
    obtain ⟨S, -, hS⟩ := hc u hu'
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hS.symm ▸ hn.place u hu :
      nodePlace x s (node u) ∈
        Retriangulate.faceSet positionSides positionPoint (fun p => placeMap v p.1) c S)
    exact ⟨j, hj.symm⟩
  have hoff : ea ≠ eb → ¬ X (f' ea) (f' eb) := by
    intro hne hX'
    obtain ⟨ja, hja⟩ := hmark a hfa (by simp)
    obtain ⟨jb, hjb⟩ := hmark b hfb (by simp)
    have hlab : ∀ {u : Fin (d.1 + 1)} {j : CutCorner (positionCuts c.2)},
        1 / 2 < placeMap v c.1 (positionPoint c j) u → ∃ k, v c.1 k = u := fun {u j} hu => by
      by_contra hn'
      push Not at hn'
      rw [placeMap_apply_of_notMem _ _ hn'] at hu
      norm_num at hu
    rw [hja] at hwa hgapa
    rw [hjb] at hwb hgapb
    obtain ⟨ka, hka⟩ := hlab hwa
    obtain ⟨kb, hkb⟩ := hlab hwb
    rw [← hka, placeMap_apply_label hx.label_injective] at hwa
    rw [← hkb, placeMap_apply_label hx.label_injective] at hwb
    have hone := edgeGaps_eq_one_of_marks hx c (a := ka) (a' := kb)
      (fun e' => hne (hinj (by rw [← hka, ← hkb, e'])))
      (fun k hk hz => hgapa _ _ _ hka hk (by rwa [placeMap_apply_label hx.label_injective]))
      (fun k hk hz => hgapb _ _ _ hkb hk (by rwa [placeMap_apply_label hx.label_injective]))
      hwa hwb
    obtain ⟨ca, hca, hvca⟩ := hea
    obtain ⟨cb, hcb, hvcb⟩ := heb
    obtain ⟨z, hza, hz⟩ := exists_face_edge (dartEquiv h e).2 ca cb hca hcb
      (fun e' => hne (hinj (by rw [← hvca, ← hvcb, e'])))
    set e' := (dartEquiv h).symm ((dartEquiv h e).1, z) with he'
    have hd : dartEquiv h e' = ((dartEquiv h e).1, z) := (dartEquiv h).apply_symm_apply _
    obtain ⟨-, hiff, -⟩ := hlake e' (kind_ne_glued_of_face he (by rw [hd]) (by rw [hd]; exact hza))
    have hgaps : dartGaps x e' = 1 := by
      simp only [dartGaps, hd]
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hx.edgeGaps_eq _ c.1 z.1 (far z) ka kb (hvca.trans hka.symm) (hvcb.trans hkb.symm),
          hone]
      · rw [hx.edgeGaps_eq _ c.1 z.1 (far z) kb ka (hvcb.trans hkb.symm) (hvca.trans hka.symm),
          edgeGaps_comm, hone]
    have hcnt := hcount e'
    simp only [hd] at hiff
    have h1 : P.count e' = 1 := hiff.2 (by
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [hvca, hvcb, ← hga, ← hgb]
      · rw [hvca, hvcb, ← hga, ← hgb]
        exact hX.symm hX')
    omega
  have hwalk : ∀ {u w : h.simplicialComplex.Vertex},
      (∃ k, k ≠ apex (dartEquiv h e).2 ∧ v (dartEquiv h e).1 k = h.vertexLabel u) →
      (∃ k, k ≠ apex (dartEquiv h e).2 ∧ v (dartEquiv h e).1 k = h.vertexLabel w) →
      MovesWithin F 1 [f' u, f' w] (π' u w) := by
    intro u w hu hw
    by_cases e' : u = w
    · subst e'
      rw [hr.walkMap.self]
      exact .of_move (.repeated [] [] _)
    · rw [lakeWalk hr hinj hlake he e' hu hw]
      exact .refl _ _
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_ne ea eb with rfl | hne
    · exact hX.irrefl _
    · exact hoff hne
  · rcases eq_or_ne ea eb with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr ?_
      obtain ⟨k₁, hn₁, hk₁⟩ := hea
      obtain ⟨k₂, hn₂, hk₂⟩ := heb
      have hcw := (hr.walkMap.walk ea eb (hcell _ _ _ _ ⟨k₁, hk₁⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩)).1
      rw [lakeWalk hr hinj hlake he hne ⟨k₁, hn₁, hk₁⟩ ⟨k₂, hn₂, hk₂⟩] at hcw
      exact (List.isChain_cons_cons.1 hcw).1
  have hclique := hr.walkMap.moves_of_clique (w := [ea, ta, tb, eb])
    (S := {u | h.vertexLabel u ∈ range (v (dartEquiv h e).1)})
    (fun a ha b hb c hc => hcell _ a b c ha hb hc) rfl rfl (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      exacts [hea.imp fun _ e => e.2, hta.imp fun _ e => e.2, htb.imp fun _ e => e.2,
        heb.imp fun _ e => e.2])
  have hj : ∀ {w v : List α} {z : α}, w.getLast? = some z → v.head? = some z →
      MovesWithin F 1 (w ++ v) (w ++ v.tail) := by
    intro w v z hw hv
    obtain ⟨v', rfl⟩ := exists_eq_cons hv
    exact (MovesWithin.repeat_join hw v').symm
  obtain ⟨pa, hpa⟩ := exists_eq_cons (hr.walkMap.ends ea ta).1
  obtain ⟨pm, hpm⟩ := exists_eq_cons (hr.walkMap.ends ta tb).1
  have e₁ := hmova.append_right (π' ta tb ++ (sideTrack f' r τ (node b)).reverse)
  have e₂ := (hmovb.reverse hX.face_rev).append_left ([f' ea, f' ta] ++ π' ta tb)
  have e₃ := (hwalk hea hta).congr [] (π' ta tb ++ [f' eb, f' tb].reverse)
  have e₄ := (hwalk htb heb).append_left (π' ea ta ++ π' ta tb)
  have e₅ := hj (w := π' ta tb) (v := π' tb eb) (hr.walkMap.ends ta tb).2 (hr.walkMap.ends tb eb).1
  have e₅' := e₅.append_left (π' ea ta)
  have e₆ := hj (w := π' ea ta) (v := π' ta tb ++ (π' tb eb).tail) (hr.walkMap.ends ea ta).2
    (by rw [List.head?_append, (hr.walkMap.ends ta tb).1]; rfl)
  have e₇ := hwalk hea heb
  have himage : walkImage f' π' [ea, ta, tb, eb] =
      π' ea ta ++ (π' ta tb ++ (π' tb eb).tail).tail := by
    simp [walkImage]
  rw [himage] at hclique
  simp only [List.length_cons, List.length_nil] at hclique
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
    List.cons_append] at e₁ e₂ e₃ e₄ e₅' e₆ e₇ hclique ⊢
  have hall := ((((e₁.trans e₂).trans e₃).trans e₄).trans e₅').trans
    (e₆.trans (hclique.trans e₇.symm))
  exact hall.symm.mono (by omega)

end LowDimensionalTopology.Tower
