import Canon.Lemmas.BordismPresentation.StringNet.Moves.DropEnds
import Canon.Lemmas.BordismPresentation.StringNet.Moves.DropLeg
import Canon.Lemmas.BordismPresentation.StringNet.Moves.EraseData
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.EndValue
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Subdivide

/-!
# A short leg with a loose end is drawn back

A graph in which an edge ends, next to a vertex, in a vertex of its own has the class of the graph
without that edge, the colour of the vertex followed by the closing of the leg.

## Main results

* `BordismPresentation.StringNets.otherHalves_map_subdivHalf`: the half-edges left.
* `BordismPresentation.StringNets.IsEndLeg.netClass_eraseEdgeGraph`: the equation of classes.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

/-- Entries in the same place of lists with the same images. -/
theorem exists_getElem?_of_map_eq {α β γ : Type*} {f : α → γ} {g : β → γ} {l : List α}
    {l' : List β} (h : l.map f = l'.map g) {n : ℕ} {a : α} (ha : l[n]? = some a) :
    ∃ a', l'[n]? = some a' ∧ g a' = f a := by
  have := congrArg (·[n]?) h
  simp only [List.getElem?_map, ha, Option.map_some] at this
  exact Option.map_eq_some_iff.1 this.symm

section Halves

variable {n : ℕ} (e : Fin n)

/-- The old edge of a half-edge of the subdivided graph. -/
theorem subdivEdge_subdivHalf (a : Fin n × Bool) : subdivEdge e (subdivHalf e a).1 = a.1 := by
  unfold subdivHalf
  split_ifs with h
  · simp [h]
  · simp

/-- The side of a half-edge of the subdivided graph. -/
theorem subdivHalf_snd (a : Fin n × Bool) : (subdivHalf e a).2 = a.2 := by
  unfold subdivHalf
  split_ifs with h
  · simp [h]
  · rfl

/-- Only one old half-edge lies on each of the two halves of the edge. -/
theorem subdivHalf_fst_eq_iff (c : Bool) (a : Fin n × Bool) :
    (subdivHalf e a).1 = (subdivHalf e (e, c)).1 ↔ a = (e, c) := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨i, d⟩ := a
  rcases eq_or_ne i e with rfl | hne
  · cases c <;> cases d <;>
      simp_all [subdivHalf, (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last i).ne']
  · have := congrArg (subdivEdge e) h
    simp [subdivEdge_subdivHalf] at this
    exact absurd this hne

/-- The half-edges left at an old vertex when one half of the edge is left out. -/
theorem otherHalves_map_subdivHalf (c : Bool) (L : List (Fin n × Bool)) :
    otherHalves (subdivHalf e (e, c)).1 (L.map (subdivHalf e)) =
      (L.filter fun a => decide (a ≠ (e, c))).map (subdivHalf e) := by
  rw [otherHalves, List.filter_map]
  refine congrArg (List.map _) (List.filter_congr fun a _ => ?_)
  simp [subdivHalf_fst_eq_iff]

/-- The half-edges left, split at one of the two ends of the edge. -/
theorem filter_ne_eq_append {A B : List (Fin n × Bool)} (b : Bool)
    (hnd : (A ++ (e, b) :: B).Nodup) :
    (A ++ (e, b) :: B).filter (fun a => decide (a ≠ (e, !b))) =
      otherHalves e A ++ (e, b) :: otherHalves e B := by
  have key : ∀ L : List (Fin n × Bool), (e, b) ∉ L →
      L.filter (fun a => decide (a ≠ (e, !b))) = otherHalves e L := fun L hL =>
    List.filter_congr fun a ha => by
      obtain ⟨i, d⟩ := a
      have hne : (i, d) ≠ (e, b) := fun h => hL (h ▸ ha)
      simp only [decide_eq_decide, ne_eq, Prod.mk.injEq, not_and] at hne ⊢
      cases b <;> cases d <;> simp_all
  rw [List.nodup_append] at hnd
  obtain ⟨-, h2, h3⟩ := hnd
  rw [List.filter_append, List.filter_cons_of_pos (by simp), key A
    (fun h => h3 _ h _ List.mem_cons_self rfl), key B (List.nodup_cons.1 h2).1]

/-- Of the two half-edges at the new vertex the one on the far half is left out. -/
theorem otherHalves_subdivHalves_last (b : Bool) :
    otherHalves (subdivHalf e (e, !b)).1 [(e.castSucc, false), (Fin.last n, true)] =
      [((subdivHalf e (e, b)).1, !b)] := by
  cases b <;> simp [subdivHalf, otherHalves, (Fin.castSucc_lt_last e).ne,
    (Fin.castSucc_lt_last e).ne']

/-- The far half-edge at the new vertex goes to the top. -/
theorem map_subdivHalves_last (b : Bool) (t m : ℂ) :
    [(e.castSucc, false), (Fin.last n, true)].map
        (fun a => if a.1 = (subdivHalf e (e, !b)).1 then t else m) = cond b [m, t] [t, m] ∧
      (if (subdivHalf e (e, b)).1 = (subdivHalf e (e, !b)).1 then t else m) = m := by
  cases b <;> simp [subdivHalf, (Fin.castSucc_lt_last e).ne, (Fin.castSucc_lt_last e).ne']

/-- The edges other than the far half are the near half and the other old edges. -/
theorem eq_near_or_exists_castSucc (b : Bool) {j : Fin (n + 1)}
    (hj : j ≠ (subdivHalf e (e, !b)).1) :
    j = (subdivHalf e (e, b)).1 ∨ ∃ f, f ≠ e ∧ j = f.castSucc := by
  induction j using Fin.lastCases with
  | last => cases b <;> simp_all [subdivHalf]
  | cast f =>
    rcases eq_or_ne f e with rfl | hne
    · cases b <;> simp_all [subdivHalf]
    · exact .inr ⟨f, hne, rfl⟩

end Halves

section Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The signed colours left at an old vertex of the subdivided graph. -/
theorem otherEnds_subdivData (G : GraphData C S) (e : Fin G.numEdges) (τ : ℝ) (b : Bool)
    (col : Fin (G.numEdges + 1) → C) (hcol : ∀ j, col j = G.colour (subdivEdge e j))
    (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col a.1, a.2)))
    (w : Fin G.numVertices) :
    otherEnds (subdivData G e τ col c) (subdivHalf e (e, b)).1 w.castSucc =
      ((G.halfEdges w).filter fun a => decide (a ≠ (e, b))).map fun a =>
        (G.colour a.1, a.2) := by
  unfold otherEnds
  erw [subdivData_halfEdges_castSucc]
  erw [otherHalves_map_subdivHalf, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  show (col (subdivHalf e a).1, (subdivHalf e a).2) = _
  rw [hcol, subdivEdge_subdivHalf, subdivHalf_snd]

end Ends

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  {G : ColouredGraph C σ U} {T : ℂ → S} {v : Fin G.numVertices} {i : ℕ} {e : Fin G.numEdges}
  {b : Bool} {q : ℕ → ℂ} {φ : ℝ → ℝ}

omit [Preadditive C] [PivotalCategoryB C] in
/-- The signed colours at an old vertex of the subdivided graph without one half of the edge. -/
theorem ends_eraseEdgeGraph_subdivide (G : ColouredGraph C σ U) (e : Fin G.numEdges) (b : Bool)
    {g : ℂ → S} (hg : IsEmbeddedDisc σ U g) {a₀ b₀ τ : ℝ}
    (Hs : IsStraightStretch G.toGraphData g e a₀ b₀) (hab : τ ∈ Ioo a₀ b₀)
    (col : Fin (G.numEdges + 1) → C) (hcol : ∀ j, col j = G.colour (subdivEdge e j))
    (c₀ : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col a.1, a.2)))
    (c₁ : ∀ w : Fin (subdivide G hg Hs hab col c₀).numVertices,
      𝟙_ C ⟶ lineObj (otherEnds (subdivide G hg Hs hab col c₀).toGraphData
        (subdivHalf e (e, !b)).1 w)) (w : Fin G.numVertices) :
    (eraseEdgeGraph (subdivide G hg Hs hab col c₀) (subdivHalf e (e, !b)).1 c₁).ends w.castSucc =
      ((G.halfEdges w).filter fun a => decide (a ≠ (e, !b))).map fun a =>
        (G.colour a.1, a.2) :=
  (ends_eraseEdgeData (subdivide G hg Hs hab col c₀).toGraphData _ c₁ w.castSucc).trans
    (otherEnds_subdivData G.toGraphData e τ (!b) col hcol c₀ w)

omit [Preadditive C] [PivotalCategoryB C] in
/-- Outside the disc of the leg the two graphs agree. -/
theorem IsEndLeg.agreeOutside_eraseEdgeGraph (H : IsEndLeg G T v i e b q φ) {g : ℂ → S}
    (hg : IsEmbeddedDisc σ U g) {a₀ b₀ : ℝ} (Hs : IsStraightStretch G.toGraphData g e a₀ b₀)
    (hab : H.time ∈ Ioo a₀ b₀) (col : Fin (G.numEdges + 1) → C)
    (hcol : ∀ j, col j = G.colour (subdivEdge e j))
    (c₀ : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col a.1, a.2)))
    (c₁ : ∀ w : Fin (subdivide G hg Hs hab col c₀).numVertices,
      𝟙_ C ⟶ lineObj (otherEnds (subdivide G hg Hs hab col c₀).toGraphData
        (subdivHalf e (e, !b)).1 w))
    (c₂ : ∀ w, 𝟙_ C ⟶ lineObj (otherEnds G.toGraphData e w))
    (hkeep : ∀ w : Fin G.numVertices, w ≠ v → HEq (c₁ w.castSucc) (c₂ w)) :
    (eraseEdgeGraph (subdivide G hg Hs hab col c₀) (subdivHalf e (e, !b)).1 c₁).AgreeOutside
      (eraseEdgeGraph G e c₂).toGraphData (T '' unitSquare) := by
  let G₁ := subdivide G hg Hs hab col c₀
  let far : Fin G₁.numEdges := (subdivHalf e (e, !b)).1
  let gc : Fin G.numEdges × Bool → C × Bool := fun a => (G.colour a.1, a.2)
  let B := eraseEdgeGraph G₁ far c₁
  let A := eraseEdgeGraph G e c₂
  have hendsB := ends_eraseEdgeGraph_subdivide G e b hg Hs hab col hcol c₀ c₁
  -- outside the disc
  have hK : ∀ u ∈ Icc (0 : ℝ) 1, G₁.edge (subdivHalf e (e, b)).1 u ∈ T '' unitSquare :=
    fun u hu => H.half_mem col c₀ hu
  have hvK : ∀ w : Fin G.numVertices, G.vertex w ∉ T '' unitSquare →
      (G.halfEdges w).filter (fun a => decide (a ≠ (e, !b))) = otherHalves e (G.halfEdges w) ∧
        w ≠ v := fun w hw => by
    have hwv : w ≠ v := fun hh => hw (hh ▸ H.star.2.2.2.1 ▸
      ⟨lowerCentre, interior_subset H.star.1, rfl⟩)
    refine ⟨List.filter_congr fun a ha => ?_, hwv⟩
    have hne : a ≠ (e, b) := fun h => hwv (by
      have h1 := (G.mem_halfEdges w a).1 ha
      have h2 := (G.mem_halfEdges v (e, b)).1 (List.mem_of_getElem? H.get)
      subst h
      cases b <;> simp_all)
    obtain ⟨j, d⟩ := a
    simp only [decide_eq_decide, ne_eq, Prod.mk.injEq, not_and] at hne ⊢
    cases b <;> cases d <;> simp_all
  have hkept : ∀ f, f ≠ e → ∀ j, keptEdge far j = f.castSucc → ∀ t,
      B.edge j t = G.edge f t ∧ B.colour j = G.colour f := fun f hf j hj t => by
    constructor
    · refine (congrFun (congrArg G₁.edge hj) t).trans ?_
      show G.edge (subdivEdge e f.castSucc) _ = _
      simp [subdivLo, subdivHi, hf]
    · refine (congrArg col hj).trans ?_
      rw [hcol, subdivEdge_castSucc]
  have hgerm : ∀ (a : Fin B.numEdges × Bool) (a' : Fin A.numEdges × Bool),
      (keptEdge far a.1, a.2) = subdivHalf e (keptEdge e a'.1, a'.2) →
        ∀ t, B.germ a t = A.germ a' t := by
    intro a a' ha t
    show G₁.germ (keptEdge far a.1, a.2) t = G.germ (keptEdge e a'.1, a'.2) t
    refine (congrArg (fun z => G₁.germ z t) ha).trans ?_
    refine (germ_subdivHalf G.toGraphData e H.time col c₀ _ t).trans ?_
    have hne := keptEdge_ne (e₀ := e) a'.1
    simp [subdivHalf, hne, subdivLo, subdivHi]
  have hpairs : ∀ w : Fin G.numVertices, G.vertex w ∉ T '' unitSquare →
      (B.halfEdges w.castSucc).map (fun a => (keptEdge far a.1, a.2)) =
        (A.halfEdges w).map (fun a => subdivHalf e (keptEdge e a.1, a.2)) := fun w hw => by
    erw [map_eraseEdgeData_halfEdges G₁.toGraphData far c₁ w.castSucc,
      subdivData_halfEdges_castSucc, otherHalves_map_subdivHalf, (hvK w hw).1]
    erw [← map_eraseEdgeData_halfEdges G.toGraphData e c₂ w, List.map_map]
    rfl
  have hvx : ∀ w : Fin G.numVertices, B.vertex w.castSucc = A.vertex w := fun w =>
    subdivData_vertex_castSucc G.toGraphData e H.time col c₀ w
  refine ⟨occursOutside_of_affine (fun j α β hα hαβ hβ hn => ?_) fun w hw => ?_,
    occursOutside_of_affine (fun j α β hα hαβ hβ hn => ?_) fun w hw => ?_⟩
  · obtain hf | ⟨f, hne, hf⟩ := eq_near_or_exists_castSucc e b (keptEdge_ne (e₀ := far) j)
    · exact absurd ((congrFun (congrArg G₁.edge hf) α).symm ▸ hK α ⟨hα, hαβ.le.trans hβ⟩)
        (hn α (left_mem_Icc.2 hαβ.le))
    obtain ⟨j', hj'⟩ := exists_keptEdge hne
    refine ⟨j', 0, 1, one_pos, by linarith, by linarith, ?_, fun t _ => ?_⟩
    · show G.colour (keptEdge e j') = _
      rw [hj', (hkept f hne j hf 0).2]
    · show G.edge (keptEdge e j') _ = _
      rw [hj', zero_add, one_mul, (hkept f hne j hf t).1]
  · induction w using Fin.lastCases with
    | last =>
      exact absurd ⟨upperCentre, mid_mem_unitSquare (by constructor <;> norm_num),
        H.edge_time.symm.trans (subdivData_vertex_last G.toGraphData e H.time col c₀).symm⟩ hw
    | cast w =>
      rw [hvx] at hw
      obtain ⟨hfil, hwv⟩ := hvK w hw
      have hl : B.ends w.castSucc = A.ends w :=
        (hendsB w).trans ((congrArg (List.map gc) hfil).trans
          (ends_eraseEdgeData G.toGraphData e c₂ w).symm)
      refine ⟨w, (hvx w).symm, hl, eq_of_heq ((comp_eqToHom_heq _ _).trans
        (((comp_eqToHom_heq _ _).trans (hkeep w hwv)).trans (comp_eqToHom_heq _ _).symm)),
        fun n a ha => ?_⟩
      obtain ⟨a', ha', he⟩ := exists_getElem?_of_map_eq (hpairs w hw) ha
      exact ⟨a', ha', 1, one_pos, fun t _ _ => by rw [one_mul]; exact (hgerm a a' he.symm t).symm⟩
  · have hne := keptEdge_ne (e₀ := e) j
    obtain ⟨j', hj'⟩ := exists_keptEdge (e₀ := far) (e := (keptEdge e j).castSucc) (fun h => hne (by
      have := congrArg (subdivEdge e) h
      simpa [far, subdivEdge_subdivHalf] using this))
    refine ⟨j', 0, 1, one_pos, by linarith, by linarith, (hkept _ hne j' hj' 0).2, fun t _ => ?_⟩
    rw [zero_add, one_mul, (hkept _ hne j' hj' t).1]
    rfl
  · obtain ⟨hfil, hwv⟩ := hvK w hw
    have hl : B.ends w.castSucc = A.ends w :=
      (hendsB w).trans ((congrArg (List.map gc) hfil).trans
        (ends_eraseEdgeData G.toGraphData e c₂ w).symm)
    refine ⟨w.castSucc, hvx w, hl.symm, eq_of_heq ((comp_eqToHom_heq _ _).trans
      (((comp_eqToHom_heq _ _).trans (hkeep w hwv).symm).trans (comp_eqToHom_heq _ _).symm)),
      fun n a ha => ?_⟩
    obtain ⟨a', ha', he⟩ := exists_getElem?_of_map_eq (hpairs w hw).symm ha
    exact ⟨a', ha', 1, one_pos, fun t _ _ => by rw [one_mul]; exact hgerm a' a he t⟩


/-- **A short leg with a loose end is drawn back.**  The half of the edge away from the vertex is
left out on one side, the whole edge on the other. -/
theorem IsEndLeg.netClass_eraseEdgeGraph (H : IsEndLeg G T v i e b q φ) {g : ℂ → S}
    (hg : IsEmbeddedDisc σ U g) {a₀ b₀ : ℝ} (Hs : IsStraightStretch G.toGraphData g e a₀ b₀)
    (hab : H.time ∈ Ioo a₀ b₀) (col : Fin (G.numEdges + 1) → C)
    (hcol : ∀ j, col j = G.colour (subdivEdge e j))
    (c₀ : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col a.1, a.2)))
    (c₁ : ∀ w : Fin (subdivide G hg Hs hab col c₀).numVertices,
      𝟙_ C ⟶ lineObj (otherEnds (subdivide G hg Hs hab col c₀).toGraphData
        (subdivHalf e (e, !b)).1 w))
    (c₂ : ∀ w, 𝟙_ C ⟶ lineObj (otherEnds G.toGraphData e w))
    (hkeep : ∀ w : Fin G.numVertices, w ≠ v → HEq (c₁ w.castSucc) (c₂ w))
    (κ : 𝟙_ C ⟶ lineObj [opposite (G.colour e, b)])
    (hnew : HEq (c₁ (Fin.last G.numVertices)) κ)
    (δ : ∀ a : Fin G.numEdges × Bool, _root_.StringNet.signed a.2 (G.colour a.1) ⟶ 𝟙_ C)
    (hδ : (ρ_ _).hom ≫ δ (e, b) = dropLetter (G.colour e, b) κ)
    (f : 𝟙_ C ⟶ lineObj (((G.halfEdges v).filter fun a => decide (a ≠ (e, !b))).map fun a =>
      (G.colour a.1, a.2)))
    (hf : HEq (c₁ v.castSucc) f)
    (hv : HEq (c₂ v) (f ≫ dropEnds (fun a => (G.colour a.1, a.2)) (fun a => decide (a = (e, b))) δ
      ((G.halfEdges v).filter fun a => decide (a ≠ (e, !b))))) :
    netClass k σ (Finsupp.single (eraseEdgeGraph (subdivide G hg Hs hab col c₀) (subdivHalf e (e,
        !b)).1 c₁) 1) =
      netClass k σ (Finsupp.single (eraseEdgeGraph G e c₂) 1) := by
  classical
  let G₁ := subdivide G hg Hs hab col c₀
  let far : Fin G₁.numEdges := (subdivHalf e (e, !b)).1
  let gc : Fin G.numEdges × Bool → C × Bool := fun a => (G.colour a.1, a.2)
  have hτ := H.time_mem
  have hpl : IsPiece (unitSquare ∩ {z : ℂ | z.im ≤ 1 / 2}) :=
    lowerSide_I ▸ isPiece_unitSquare.inter_lowerSide _ _
  have hpu : IsPiece (unitSquare ∩ {z : ℂ | 1 / 2 ≤ z.im}) :=
    upperSide_I ▸ isPiece_unitSquare.inter_upperSide _ _
  have hnd : (G.halfEdges v).Nodup := G.nodup_halfEdges v
  -- the ends of the legs
  obtain ⟨pt, hpt⟩ := exists_map_eq (q := (List.range (G.halfEdges v).length).map q) hnd (by simp)
  have hpti : ∀ (j : ℕ) a, (G.halfEdges v)[j]? = some a → pt a = q j := fun j a ha => by
    have hj := (List.getElem?_eq_some_iff.1 ha).1
    simpa [List.getElem?_map, ha, List.getElem?_range hj] using congrArg (·[j]?) hpt
  obtain ⟨pt₁, hpt₁⟩ := exists_map_eq
    (q := (List.range (G.halfEdges v).length).map (Function.update q i squareCentre))
    (hnd.map (subdivHalf_injective (e₀ := e))) (by simp)
  rw [List.map_map] at hpt₁
  have hpti₁ : ∀ (j : ℕ) a, (G.halfEdges v)[j]? = some a →
      pt₁ (subdivHalf e a) = Function.update q i squareCentre j := fun j a ha => by
    have hj := (List.getElem?_eq_some_iff.1 ha).1
    simpa [List.getElem?_map, ha, List.getElem?_range hj] using congrArg (·[j]?) hpt₁
  have hlow : ∀ a ∈ G.halfEdges v, a ≠ (e, b) → (pt a).im < 1 / 2 ∧ pt₁ (subdivHalf e a) = pt a
      := by
    intro a ha hne
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
    have hji : j ≠ i := fun h => hne (Option.some.inj (hj.symm.trans (h ▸ H.get)))
    rw [hpti j a hj, hpti₁ j a hj, Function.update_of_ne hji]
    exact ⟨H.low j (List.getElem?_eq_some_iff.1 hj).1 hji, rfl⟩
  obtain ⟨A₀, B₀, hsplit⟩ := List.append_of_mem (List.mem_of_getElem? H.get)
  have hL₁ := filter_ne_eq_append e b (hsplit ▸ hnd)
  rw [← hsplit] at hL₁
  have hothers : otherHalves e (G.halfEdges v) = otherHalves e A₀ ++ otherHalves e B₀ := by
    simp [hsplit, otherHalves]
  have hmem : ∀ a ∈ otherHalves e A₀ ++ otherHalves e B₀, a ∈ G.halfEdges v ∧ a ≠ (e, b) := by
    intro a ha
    rw [← hothers] at ha
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    exact ⟨h1, fun h => by simp [h] at h2⟩
  let leg : Fin G.numEdges × Bool → Leg C := fun a => ⟨pt a, gc a⟩
  let c : Leg C := ⟨⟨1 / 2, 1 / 2⟩, gc (e, b)⟩
  have hc : c.point = squareCentre := by apply Complex.ext <;> simp [c]
  set pre := (otherHalves e A₀).map leg with hpre
  set post := (otherHalves e B₀).map leg with hpost
  let B := eraseEdgeGraph G₁ far c₁
  let A := eraseEdgeGraph G e c₂
  -- the value of the graph with the loose end
  have hendsB := ends_eraseEdgeGraph_subdivide G e b hg Hs hab col hcol c₀ c₁
  have he₁ : B.ends v.castSucc = (pre ++ c :: post).map Leg.colour := by
    rw [hendsB, hL₁]
    simp [hpre, hpost, leg, c, gc, Function.comp_def]
  have hs₁ : B.IsStar T (unitSquare ∩ {z | z.im ≤ 1 / 2}) v.castSucc lowerCentre
      ((pre ++ c :: post).map Leg.point) := by
    have h := isStar_eraseEdgeData G₁ H.disc hpl far c₁ (v := v.castSucc) (pt := pt₁)
      (by
        erw [subdivData_halfEdges_castSucc, List.map_map, hpt₁]
        exact H.isStar_lower col c₀)
    erw [subdivData_halfEdges_castSucc, otherHalves_map_subdivHalf, List.map_map, hL₁] at h
    refine (congrArg (B.IsStar T _ v.castSucc lowerCentre) ?_).mp h
    simp only [List.map_append, List.map_cons, hpre, hpost, List.map_map]
    congr 1
    · exact List.map_congr_left fun a ha =>
        ((hlow a (hmem a (List.mem_append_left _ ha)).1 (hmem a (List.mem_append_left _ ha)).2).2)
    congr 1
    · show pt₁ (subdivHalf e (e, b)) = c.point
      rw [hpti₁ i _ H.get, Function.update_self, hc]
    · exact List.map_congr_left fun a ha =>
        ((hlow a (hmem a (List.mem_append_right _ ha)).1
          (hmem a (List.mem_append_right _ ha)).2).2)
  have v₁ := HasValue.vertex (G := B.toGraphData) v.castSucc lowerCentre he₁ hs₁
  -- the loose end
  have hup : otherHalves far (G₁.halfEdges (Fin.last G.numVertices)) =
      [((subdivHalf e (e, b)).1, !b)] := by
    erw [subdivData_halfEdges_last]
    exact otherHalves_subdivHalves_last e b
  have he₂ : B.ends (Fin.last G.numVertices) = [flipLeg c].map Leg.colour := by
    refine (ends_eraseEdgeData G₁.toGraphData far c₁ _).trans ?_
    erw [otherEnds, hup]
    show [(col (subdivHalf e (e, b)).1, !b)] = [opposite (G.colour e, b)]
    rw [hcol, subdivEdge_subdivHalf]
  have hs₂ : B.IsStar T (unitSquare ∩ {z | 1 / 2 ≤ z.im}) (Fin.last G.numVertices) upperCentre
      ([flipLeg c].map Leg.point) := by
    have h := isStar_eraseEdgeData G₁ H.disc hpu far c₁ (v := Fin.last G.numVertices)
      (pt := fun a => if a.1 = far then ⟨1 / 2, 1⟩ else squareCentre)
      (by
        erw [subdivData_halfEdges_last]
        exact (congrArg (G₁.IsStar T _ _ upperCentre)
          (map_subdivHalves_last e b ⟨1 / 2, 1⟩ squareCentre).1).mpr (H.isStar_upper col c₀))
    erw [hup] at h
    refine (congrArg (B.IsStar T _ (Fin.last G.numVertices) upperCentre) ?_).mp h
    exact congrArg (fun z => [z]) ((map_subdivHalves_last e b _ _).2.trans hc.symm)
  have v₂ : HasValue B.toGraphData T (unitSquare ∩ {z | 1 / 2 ≤ z.im}) [flipLeg c] κ := by
    have h := HasValue.vertex (G := B.toGraphData) (Fin.last G.numVertices) upperCentre he₂ hs₂
    convert h using 1
    refine eq_of_heq (hnew.symm.trans ?_)
    exact ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  have hoff : ∀ x ∈ pre ++ post, x.point.im ≠ 1 / 2 := by
    intro x hx
    rw [hpre, hpost, ← List.map_append] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact (hlow a (hmem a ha).1 (hmem a ha).2).1.ne
  have hB := hasValue_dropLeg B H.disc c rfl v₁ v₂ hoff
  -- the value of the graph without the edge
  have he₀ : A.ends v = (pre ++ post).map Leg.colour := by
    refine (ends_eraseEdgeData G.toGraphData e c₂ v).trans ?_
    simp [otherEnds, hothers, hpre, hpost, leg, gc, Function.comp_def]
  have hs₀ : A.IsStar T unitSquare v lowerCentre ((pre ++ post).map Leg.point) := by
    have h := isStar_eraseEdgeData G H.disc isPiece_unitSquare e c₂ (v := v) (pt := pt)
      (by rw [hpt]; exact H.star)
    rw [hothers] at h
    refine (congrArg (A.IsStar T _ v lowerCentre) ?_).mp h
    simp [hpre, hpost, leg, Function.comp_def]
  have hA := HasValue.vertex (G := A.toGraphData) v lowerCentre he₀ hs₀
  refine netClass_eq_of_hasValue H.disc hB ?_
    (H.agreeOutside_eraseEdgeGraph hg Hs hab col hcol c₀ c₁ c₂ hkeep)
  · refine (congrArg (HasValue A.toGraphData T unitSquare (pre ++ post)) ?_).mp hA
    have hp : ∀ L : List (Fin G.numEdges × Bool), ∀ a ∈ otherHalves e L,
        decide (a = (e, b)) = false := fun L a ha => by
      have h2 := (List.mem_filter.1 ha).2
      simp only [decide_eq_false_iff_not]
      rintro rfl
      simp at h2
    have hfilt : ∀ L : List (Fin G.numEdges × Bool),
        (otherHalves e L).filter (fun a => !decide (a = (e, b))) = otherHalves e L := fun L =>
      List.filter_eq_self.2 fun a ha => by rw [hp L a ha]; rfl
    have hkl : keptLine gc (fun a => decide (a = (e, b)))
        (otherHalves e A₀ ++ (e, b) :: otherHalves e B₀) =
        (otherHalves e A₀).map gc ++ ([] ++ (otherHalves e B₀).map gc) := by
      rw [keptLine_eq, List.filter_append, List.filter_cons_of_neg (by simp), hfilt, hfilt,
        List.map_append, List.nil_append]
    refine eq_of_heq ((((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).trans hv).trans ?_)
    refine comp_heq_comp rfl ?_ ?_ ?_ ?_
    · refine congrArg lineObj ((congrArg (List.map gc) hL₁).trans ?_)
      simp [hpre, hpost, leg, c, Function.comp_def]
    · refine congrArg lineObj ((congrArg (keptLine gc _) hL₁).trans (hkl.trans ?_))
      simp [hpre, hpost, leg, Function.comp_def]
    · exact hf.symm.trans ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).symm
    · refine (congr_arg_heq (dropEnds gc (fun a => decide (a = (e, b))) δ) hL₁).trans ?_
      rw [dropEnds_single gc _ δ (x := (e, b)) (by simp) _ _ (hp A₀) (hp B₀) (by simp) hkl, hδ]
      refine inWord_heq _ _ (by simp [hpre, hpost, leg, c, Function.comp_def])
        ?_ (by simp [hpre, leg, Function.comp_def]) (by simp [hpost, leg, Function.comp_def])
        _ _ _ _ _
      refine hkl.trans ?_
      simp [hpre, hpost, leg, Function.comp_def]

end BordismPresentation.StringNets
