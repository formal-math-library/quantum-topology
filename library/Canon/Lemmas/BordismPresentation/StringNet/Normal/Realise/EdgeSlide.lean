import Canon.Lemmas.BordismPresentation.StringNet.Normal.Mate
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.EndValue
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.StraightPoint
import Canon.Lemmas.BordismPresentation.StringNet.Words.LineCalculus

/-!
# A morphism slides along an edge

A morphism `g : A ⟶ B` at a point of an edge may be pushed to either end of it: with the edge
coloured `B` it follows the colour of the vertex at the start, with the edge coloured `A` its dual
follows the colour of the vertex at the end.

## Main definitions and results

* `BordismPresentation.StringNets.recolourAll`: a graph with other colours.
* `BordismPresentation.StringNets.IsLocalIn.slide`: a local function has one value at the two
  graphs.
* `BordismPresentation.StringNets.netClass_slide`: they have one class.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- The coloured graph with the colours `col` of the edges and `c` of the vertices. -/
abbrev recolourAll (G : ColouredGraph C σ U) (col : Fin G.numEdges → C)
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (col a.1, a.2))) :
    ColouredGraph C σ U where
  toGraphData := { G.toGraphData with colour := col, vertexColour := c }
  vertex_injective := G.vertex_injective
  vertex_mem := G.vertex_mem
  isPLPath := G.isPLPath
  edge_zero := G.edge_zero
  edge_one := G.edge_one
  edge_injOn := G.edge_injOn
  edge_mem := G.edge_mem
  edge_disjoint := G.edge_disjoint
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges := G.mem_halfEdges
  star := G.star

/-- The colour of a half-edge when a morphism sits inside the edge `e`: `A` at its start, `B` at
its end. -/
abbrev midEnd {n : ℕ} (e : Fin n) (col : Fin n → C) (A B : C) (a : Fin n × Bool) : C × Bool :=
  (if a.1 = e then cond a.2 A B else col a.1, a.2)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The colours at an old vertex of the subdivided edge. -/
theorem midEnd_subdivHalf {n : ℕ} {e : Fin n} {col : Fin n → C} {B : C} (a : Fin n × Bool) :
    ((Fin.lastCases B col : Fin (n + 1) → C) (subdivHalf e a).1, (subdivHalf e a).2) =
      midEnd e col (col e) B a := by
  obtain ⟨f, d⟩ := a
  rcases eq_or_ne f e with rfl | hne
  · cases d <;> simp [subdivHalf]
  · simp [subdivHalf, hne]

end Data

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

omit [Preadditive C] in
/-- The colour of the new vertex read from its other leg, bent, is the mate of the morphism. -/
theorem bend_turn_unbend {A B : C} (g : A ⟶ B) :
    linePairing.bend [(B, false)] (L := [(B, true), (A, false)]) rfl
        (linePairing.turn [(A, false)] [(B, true)] (L := [(A, false), (B, true)]) rfl rfl
          (linePairing.unbend (X := [(A, true)]) (V := [(B, true)])
            ((ρ_ A).hom ≫ g ≫ (ρ_ B).inv))) =
      (ρ_ (Bᘁ : C)).hom ≫ gᘁ ≫ (ρ_ (Aᘁ : C)).inv := by
  have key := LetterPairing.mate_bend (P := linePairing (C := C)) linePairing_isCyclic
    (X := [(A, true)]) (V := [(B, true)]) (L := [(A, false), (B, true)])
    (L' := [(B, true), (A, false)]) rfl rfl rfl
    (linePairing.unbend (X := [(A, true)]) (V := [(B, true)]) ((ρ_ A).hom ≫ g ≫ (ρ_ B).inv))
  refine key.symm.trans ?_
  rw [← mate_out g]
  exact congrArg linePairing.mate (linePairing.bend_unbend rfl _)

omit [Preadditive C] [PivotalCategoryB C] in
/-- Two transports forth and back. -/
theorem castLine_castLine {L L' : List (C × Bool)} (x : 𝟙_ C ⟶ lineObj L) (p : L = L')
    (p' : L' = L) : (x ≫ castLine p) ≫ castLine p' = x := by
  subst p
  simp [castLine]

omit [Preadditive C] [PivotalCategoryB C] in
/-- One morphism inside a transported word. -/
theorem comp_inWord_congr {L L' L'' M P Q X Y : List (C × Bool)} (x : 𝟙_ C ⟶ lineObj L)
    (p : L = L') (p' : L' = L'') (k : L = P ++ (X ++ Q)) (k'' : L'' = P ++ (X ++ Q))
    (k' : M = P ++ (Y ++ Q)) {f f' : listObj lineLetter X ⟶ listObj lineLetter Y} (hf : f = f') :
    x ≫ inWord (o := lineLetter) P Q k k' f =
      ((x ≫ castLine p) ≫ castLine p') ≫ inWord (o := lineLetter) P Q k'' k' f' := by
  subst p p' hf
  simp [castLine]

/-- **A morphism slides along an edge** with its ends inside the part in which a function is
local. -/
theorem IsLocalIn.slide {k : Type z} [Ring k] [Linear k C] {W : Set S} {M : Type w}
    [AddCommGroup M] [Module k M] {F : ColouredGraph C σ U → M} (hF : IsLocalIn k W F)
    (hW : W ⊆ U) (G : ColouredGraph C σ U) {e : Fin G.numEdges}
    (hsource : W ∈ 𝓝[U] G.vertex (G.source e)) (htarget : W ∈ 𝓝[U] G.vertex (G.target e))
    (hs : ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ W g ∧
      IsStraightStretch G.toGraphData g e a b ∧ τ ∈ Ioo a b)
    {col col' : Fin G.numEdges → C} (hcol : ∀ f, f ≠ e → col' f = col f) (g : col e ⟶ col' e)
    (cm : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map (midEnd e col (col e) (col' e))))
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (col a.1, a.2)))
    (c' : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (col' a.1, a.2)))
    (hkeep : ∀ v, (e, false) ∉ G.halfEdges v → ∀ he, cm v ≫ castLine he = c v)
    (hkeep' : ∀ v, (e, true) ∉ G.halfEdges v → ∀ he, cm v ≫ castLine he = c' v)
    (hfinish : ∀ v L₁ L₂, G.halfEdges v = L₁ ++ (e, false) :: L₂ → ∀ k k',
      c v = cm v ≫ inWord (o := lineLetter) (X := [(col' e, false)]) (Y := [(col e, false)])
        (L₁.map (midEnd e col (col e) (col' e))) (L₂.map (midEnd e col (col e) (col' e))) k k'
        ((ρ_ ((col' e)ᘁ : C)).hom ≫ gᘁ ≫ (ρ_ ((col e)ᘁ : C)).inv))
    (hstart : ∀ v L₁ L₂, G.halfEdges v = L₁ ++ (e, true) :: L₂ → ∀ k k',
      c' v = cm v ≫ inWord (o := lineLetter) (X := [(col e, true)]) (Y := [(col' e, true)])
        (L₁.map (midEnd e col (col e) (col' e))) (L₂.map (midEnd e col (col e) (col' e))) k k'
        ((ρ_ (col e)).hom ≫ g ≫ (ρ_ (col' e)).inv)) :
    F (recolourAll G col c) = F (recolourAll G col' c') := by
  set col₁ : Fin (G.numEdges + 1) → C := Fin.lastCases (col' e) col with hcol₁
  have hmid : ∀ v : Fin G.numVertices, (G.halfEdges v).map (midEnd e col (col e) (col' e)) =
      (subdivHalves e G.halfEdges v.castSucc).map fun a => (col₁ a.1, a.2) := fun v => by
    simp only [subdivHalves, Fin.lastCases_castSucc, List.map_map]
    exact List.map_congr_left fun a _ => (midEnd_subdivHalf a).symm
  have hnew : revFlip opposite [(col e, true)] ++ [(col' e, true)] =
      (subdivHalves e G.halfEdges (Fin.last G.numVertices)).map fun a => (col₁ a.1, a.2) := by
    simp [subdivHalves, revFlip, opposite, hcol₁]
  let c₁ : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col₁ a.1, a.2)) :=
    Fin.lastCases (linePairing.unbend (X := [(col e, true)]) (V := [(col' e, true)])
      ((ρ_ (col e)).hom ≫ g ≫ (ρ_ (col' e)).inv) ≫ castLine hnew)
      fun v => cm v ≫ castLine (hmid v)
  have hlast : c₁ (Fin.last G.numVertices) = linePairing.unbend (X := [(col e, true)])
      (V := [(col' e, true)]) ((ρ_ (col e)).hom ≫ g ≫ (ρ_ (col' e)).inv) ≫ castLine hnew :=
    Fin.lastCases_last
  have hcast : ∀ v, c₁ v.castSucc = cm v ≫ castLine (hmid v) := fun v => Fin.lastCases_castSucc v
  have hsub : ∀ τ ∈ Ioo (0 : ℝ) 1,
      ∃ G₁ : ColouredGraph C σ U, G₁.toGraphData = subdivData G.toGraphData e τ col₁ c₁ :=
    fun τ hτ =>
      let ⟨_, _, _, hd, H, hab⟩ := hs τ hτ
      ⟨subdivide G (hd.mono hW) H hab col₁ c₁, rfl⟩
  -- absorbed at the start
  obtain ⟨i', hi', hget'⟩ := List.getElem_of_mem ((G.mem_halfEdges (G.source e) (e, true)).2 rfl)
  have hget₁ : (G.halfEdges (G.source e))[i']? = some (e, true) := by
    rw [List.getElem?_eq_getElem hi', hget']
  obtain ⟨T', q', φ', H', hT'⟩ := exists_isEndLeg (recolourAll G col' c') hget₁ hsource
  obtain ⟨G₂, h₂⟩ := hsub H'.time H'.time_mem
  have hsplit' : G.halfEdges (G.source e) =
      (G.halfEdges (G.source e)).take i' ++
        (e, true) :: (G.halfEdges (G.source e)).drop (i' + 1) := by
    rw [← hget', List.getElem_cons_drop, List.take_append_drop]
  have hk' : ∀ L₁ L₂ : List (Fin G.numEdges × Bool), G.halfEdges (G.source e) =
      L₁ ++ (e, true) :: L₂ → (G.halfEdges (G.source e)).map (fun a => (col' a.1, a.2)) =
      L₁.map (midEnd e col (col e) (col' e)) ++
        ([(col' e, true)] ++ L₂.map (midEnd e col (col e) (col' e))) := by
    intro L₁ L₂ hL
    have hnd := G.nodup_halfEdges (G.source e)
    rw [hL] at hnd ⊢
    rw [List.nodup_middle, List.nodup_cons] at hnd
    have hmem : ∀ a ∈ L₁ ++ L₂, (col' a.1, a.2) = midEnd e col (col e) (col' e) a := by
      rintro ⟨f, d⟩ ha
      rcases eq_or_ne f e with rfl | hne
      · cases d
        · simp
        · exact absurd ha hnd.1
      · simp [hne, hcol f hne]
    simp only [List.map_append, List.map_cons, List.singleton_append]
    rw [List.map_congr_left fun a ha => hmem a (List.mem_append_left _ ha),
      List.map_congr_left fun a ha => hmem a (List.mem_append_right _ ha)]
  have start : F (recolourAll G col' c') = F G₂ := by
    refine H'.eq_of_start hF hT' h₂ (X := col e) (by simp [hcol₁]) (by simp [hcol₁])
        (fun f hne => ?_) (fun v hv => ?_)
      (P := ((G.halfEdges (G.source e)).take i').map (midEnd e col (col e) (col' e)))
      (Q := ((G.halfEdges (G.source e)).drop (i' + 1)).map (midEnd e col (col e) (col' e)))
      (by simp [hi'.le]) (hk' _ _ hsplit') ?_ ?_ ?_
    · exact (Fin.lastCases_castSucc f).trans (hcol f hne).symm
    · have hne : (e, true) ∉ G.halfEdges v := fun hm =>
        hv ((G.mem_halfEdges v _).1 hm).symm
      have hle : (G.halfEdges v).map (fun a => (col' a.1, a.2)) =
          (G.halfEdges v).map (midEnd e col (col e) (col' e)) := List.map_congr_left fun a ha => by
        obtain ⟨f, d⟩ := a
        rcases eq_or_ne f e with rfl | hne'
        · cases d
          · simp
          · exact absurd ha hne
        · simp [hne', hcol f hne']
      refine ⟨hle.trans ((hmid v).trans (by simp [subdivData])), ?_⟩
      show c' v ≫ _ = c₁ v.castSucc
      rw [hcast, ← hkeep' v hne hle.symm]
      exact (Category.assoc _ _ _).trans (congrArg (cm v ≫ ·) (eqToHom_trans _ _))
    · refine (hmid _).symm.trans ?_
      conv_lhs => rw [hsplit']
      simp
    · exact hnew.symm
    · show c' (G.source e) = _
      rw [hlast, hcast]
      refine (hstart _ _ _ hsplit' ?_ (hk' _ _ hsplit')).trans ?_
      · conv_lhs => rw [hsplit']
        simp
      · refine comp_inWord_congr _ _ _ _ _ _ (Eq.symm ?_)
        refine (congrArg (linePairing.bend [(col e, true)] _) (castLine_castLine _ _ _)).trans ?_
        exact linePairing.bend_unbend rfl _
  -- absorbed at the end
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((G.mem_halfEdges (G.target e) (e, false)).2 rfl)
  have hget₀ : (G.halfEdges (G.target e))[i]? = some (e, false) := by
    rw [List.getElem?_eq_getElem hi, hget]
  obtain ⟨T, q, φ, H, hT⟩ := exists_isEndLeg (recolourAll G col c) hget₀ htarget
  obtain ⟨G₁, h₁⟩ := hsub H.time H.time_mem
  have hsplit : G.halfEdges (G.target e) =
      (G.halfEdges (G.target e)).take i ++
        (e, false) :: (G.halfEdges (G.target e)).drop (i + 1) := by
    rw [← hget, List.getElem_cons_drop, List.take_append_drop]
  have hk : (G.halfEdges (G.target e)).map (fun a => (col a.1, a.2)) =
      ((G.halfEdges (G.target e)).take i).map (midEnd e col (col e) (col' e)) ++
        ([(col e, false)] ++
          ((G.halfEdges (G.target e)).drop (i + 1)).map (midEnd e col (col e) (col' e))) := by
    have hnd := G.nodup_halfEdges (G.target e)
    rw [hsplit, List.nodup_middle, List.nodup_cons] at hnd
    have hmem : ∀ a ∈ (G.halfEdges (G.target e)).take i ++
        (G.halfEdges (G.target e)).drop (i + 1),
        (col a.1, a.2) = midEnd e col (col e) (col' e) a := by
      rintro ⟨f, d⟩ ha
      rcases eq_or_ne f e with rfl | hne
      · cases d
        · exact absurd ha hnd.1
        · simp
      · simp [hne]
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons, List.singleton_append]
    rw [List.map_congr_left fun a ha => hmem a (List.mem_append_left _ ha),
      List.map_congr_left fun a ha => hmem a (List.mem_append_right _ ha)]
  have finish : F (recolourAll G col c) = F G₁ := by
    refine H.eq_of_finish hF hT h₁ (X := col' e) (by simp [hcol₁]) (by simp [hcol₁])
      (fun f _ => Fin.lastCases_castSucc f) (fun v hv => ?_)
      (P := ((G.halfEdges (G.target e)).take i).map (midEnd e col (col e) (col' e)))
      (Q := ((G.halfEdges (G.target e)).drop (i + 1)).map (midEnd e col (col e) (col' e)))
      (by simp [hi.le]) hk ?_ ?_ ?_
    · have hne : (e, false) ∉ G.halfEdges v := fun hm =>
        hv ((G.mem_halfEdges v _).1 hm).symm
      have hle : (G.halfEdges v).map (fun a => (col a.1, a.2)) =
          (G.halfEdges v).map (midEnd e col (col e) (col' e)) := List.map_congr_left fun a ha => by
        obtain ⟨f, d⟩ := a
        rcases eq_or_ne f e with rfl | hne'
        · cases d
          · exact absurd ha hne
          · simp
        · simp [hne']
      refine ⟨hle.trans ((hmid v).trans (by simp [subdivData])), ?_⟩
      show c v ≫ _ = c₁ v.castSucc
      rw [hcast, ← hkeep v hne hle.symm]
      exact (Category.assoc _ _ _).trans (congrArg (cm v ≫ ·) (eqToHom_trans _ _))
    · refine (hmid _).symm.trans ?_
      conv_lhs => rw [hsplit]
      simp
    · exact hnew.symm
    · show c (G.target e) = _
      rw [hlast, hcast]
      refine (hfinish _ _ _ hsplit ?_ hk).trans ?_
      · conv_lhs => rw [hsplit]
        simp
      · refine comp_inWord_congr _ _ _ _ _ _ ((bend_turn_unbend g).symm.trans ?_)
        exact congrArg (fun z => linePairing.bend [(col' e, false)] _
          (linePairing.turn [(col e, false)] [(col' e, true)] rfl rfl z))
          (castLine_castLine _ _ _).symm
  rw [start, finish]
  exact hF.subdivide_eq hW G hs col₁ c₁ H.time_mem H'.time_mem G₁ G₂ h₁ h₂

/-- **A morphism slides along an edge.** -/
theorem netClass_slide (G : ColouredGraph C σ U) {e : Fin G.numEdges}
    (hs : ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ U g ∧
      IsStraightStretch G.toGraphData g e a b ∧ τ ∈ Ioo a b)
    {col col' : Fin G.numEdges → C} (hcol : ∀ f, f ≠ e → col' f = col f) (g : col e ⟶ col' e)
    (cm : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map (midEnd e col (col e) (col' e))))
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (col a.1, a.2)))
    (c' : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (col' a.1, a.2)))
    (hkeep : ∀ v, (e, false) ∉ G.halfEdges v → ∀ he, cm v ≫ castLine he = c v)
    (hkeep' : ∀ v, (e, true) ∉ G.halfEdges v → ∀ he, cm v ≫ castLine he = c' v)
    (hfinish : ∀ v L₁ L₂, G.halfEdges v = L₁ ++ (e, false) :: L₂ → ∀ k k',
      c v = cm v ≫ inWord (o := lineLetter) (X := [(col' e, false)]) (Y := [(col e, false)])
        (L₁.map (midEnd e col (col e) (col' e))) (L₂.map (midEnd e col (col e) (col' e))) k k'
        ((ρ_ ((col' e)ᘁ : C)).hom ≫ gᘁ ≫ (ρ_ ((col e)ᘁ : C)).inv))
    (hstart : ∀ v L₁ L₂, G.halfEdges v = L₁ ++ (e, true) :: L₂ → ∀ k k',
      c' v = cm v ≫ inWord (o := lineLetter) (X := [(col e, true)]) (Y := [(col' e, true)])
        (L₁.map (midEnd e col (col e) (col' e))) (L₂.map (midEnd e col (col e) (col' e))) k k'
        ((ρ_ (col e)).hom ≫ g ≫ (ρ_ (col' e)).inv)) :
    netClass k σ (Finsupp.single (recolourAll G col c) 1) = netClass k σ
        (Finsupp.single (recolourAll G col' c') 1) :=
  isLocalIn_netClass.slide subset_rfl G self_mem_nhdsWithin self_mem_nhdsWithin hs hcol g cm c c'
    hkeep hkeep' hfinish hstart

end BordismPresentation.StringNets
