/-
The combinatorics of two vertices joined across a cut.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Bent
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace

/-!
# Splitting the vertex of a replacement

The vertex of a replacement in a piece cut by a line is split into one vertex on each side, each
with the legs of its side, and bent edges between them through given points of the line.

## Main definitions

* `BordismPresentation.StringNets.sideCentre`: the centre on the side of a point.
* `BordismPresentation.StringNets.splitEdge`, `BordismPresentation.StringNets.splitHalf`: the
  edges and the lists of half-edges of the split graph.
* `BordismPresentation.StringNets.IsSplit`: what the split graph consists of.

## Main results

* `BordismPresentation.StringNets.exists_splitData`: there is such a graph, as data.
-/

namespace BordismPresentation.StringNets

open Set Function CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

/-- `z₁` for points below the line, `z₂` for the others. -/
noncomputable def sideCentre (n : ℂ) (b : ℝ) (z₁ z₂ w : ℂ) : ℂ :=
  if (conj n * w).re < b then z₁ else z₂

theorem sideCentre_of_lt {n z₁ z₂ w : ℂ} {b : ℝ} (hw : (conj n * w).re < b) :
    sideCentre n b z₁ z₂ w = z₁ :=
  if_pos hw

theorem sideCentre_of_le {n z₁ z₂ w : ℂ} {b : ℝ} (hw : b ≤ (conj n * w).re) :
    sideCentre n b z₁ z₂ w = z₂ :=
  if_neg hw.not_gt

theorem isLegCentre_sideCentre {Q : Set ℂ} {n z₁ z₂ : ℂ} {b : ℝ}
    (hz₁ : z₁ ∈ interior Q) (hz₂ : z₂ ∈ interior Q) (h₁ : (conj n * z₁).re < b)
    (h₂ : b < (conj n * z₂).re) : IsLegCentre Q (sideCentre n b z₁ z₂) := by
  refine ⟨fun w _ => by unfold sideCentre; split_ifs <;> assumption, fun w _ w' _ hne => ?_⟩
  -- the segment of one centre is strictly below, the other is not
  have key : ∀ {p q : ℂ}, (conj n * p).re < b → b ≤ (conj n * q).re →
      Disjoint (segment ℝ z₁ p) (segment ℝ z₂ q) := by
    intro p q hp hq
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 hy
    obtain ⟨r', hr', e⟩ := mem_segment_iff_exists.1 hy'
    have := congrArg (fun y => (conj n * y).re) e
    simp only [re_conj_mul_combo] at this
    rcases hr.2.eq_or_lt with rfl | h
    · nlinarith [mul_nonneg hr'.1 (sub_nonneg.2 hq), mul_nonneg (sub_nonneg.2 hr'.2)
        (sub_nonneg.2 h₂.le)]
    · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h₁), mul_nonneg hr.1 (sub_nonneg.2 hp.le),
        mul_nonneg hr'.1 (sub_nonneg.2 hq), mul_nonneg (sub_nonneg.2 hr'.2) (sub_nonneg.2 h₂.le)]
  rcases lt_or_ge (conj n * w).re b with hw | hw <;>
    rcases lt_or_ge (conj n * w').re b with hw' | hw'
  · exact absurd ((sideCentre_of_lt hw).trans (sideCentre_of_lt hw').symm) hne
  · rw [sideCentre_of_lt hw, sideCentre_of_le hw']
    exact key hw hw'
  · rw [sideCentre_of_le hw, sideCentre_of_lt hw']
    exact (key hw' hw).symm
  · exact absurd ((sideCentre_of_le hw).trans (sideCentre_of_le hw').symm) hne

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- Each leg of a list leaves along a half-edge straight from the centre. -/
def HasStraightLegs (G : GraphData C S) (h : ℂ → S) (v : Fin G.numVertices) (z : ℂ)
    (q : List ℂ) : Prop :=
  ∀ (i : ℕ) a y, (G.halfEdges v)[i]? = some a → q[i]? = some y → ∃ ψ : ℝ → ℝ,
    ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G.germ a (ψ t) = h ((1 - t : ℝ) * z + (t : ℝ) * y)

/-- Outside `G'` completes `G`, with legs to `z₁` below the line and to `z₂` above; in the piece
it has the vertices `v₁` and `v₂` there, the half-edges in the order of the given legs, and one
bent edge for each point of `X`. -/
structure IsSplit (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (n : ℂ) (b : ℝ)
    (V X W : List (Leg C)) (z₁ z₂ : ℂ) (a₁ : 𝟙_ C ⟶ legsObj (V ++ X))
    (a₂ : 𝟙_ C ⟶ lineObj ((oppositeLine (X.map Leg.colour)) ++ W.map Leg.colour))
    (G' : GraphData C S) (v₁ v₂ : Fin G'.numVertices) : Prop where
  completion : IsCompletion G h Q (sideCentre n b z₁ z₂) G'
  vertex_lower : G'.vertex v₁ = h z₁
  vertex_upper : G'.vertex v₂ = h z₂
  vertex_cases : ∀ w, w = v₁ ∨ w = v₂ ∨ G'.vertex w ∉ h '' Q
  edge_cases : ∀ j, (∃ x ∈ X,
      G'.edge j = fun t => bentPath h z₁ x.point z₂ (cond x.colour.2 t (1 - t))) ∨
    ∃ p, IsOutside G h Q p ∧
      G'.edge j = newEdge (G.edge p.1) h (sideCentre n b z₁ z₂) p.2.1 p.2.2
  edge_injective : Injective G'.edge
  legs_lower : HasStraightLegs G' h v₁ z₁ ((V ++ X).map Leg.point)
  legs_upper : HasStraightLegs G' h v₂ z₂ ((X.map Leg.point).reverse ++ W.map Leg.point)
  colour_lower : ∃ he : G'.ends v₁ = (V ++ X).map Leg.colour,
    G'.vertexColour v₁ ≫ castLine he = a₁
  colour_upper : ∃ he : G'.ends v₂ = oppositeLine (X.map Leg.colour) ++ W.map Leg.colour,
    G'.vertexColour v₂ ≫ castLine he = a₂

variable (G : GraphData C S) (h : ℂ → S) (n : ℂ) (b : ℝ) (z₁ z₂ : ℂ) (G' : GraphData C S)
  (v : Fin G'.numVertices) (E : Fin G'.numEdges → Fin G.numEdges × ℝ × ℝ) (X : List (Leg C))
  (m : ℕ)

/-- An end of an edge of the replacement moves to the upper vertex. -/
def IsUpperEnd (j : Fin G'.numEdges) (c : Bool) : Prop :=
  endTime (E j) c ∈ Ioo (0 : ℝ) 1 ∧
    b ≤ (conj n * invFunOn h unitSquare (G.edge (E j).1 (endTime (E j) c))).re

/-- The edges of the split graph: the completed intervals, then the bent edges. -/
noncomputable def splitEdge : Fin (G'.numEdges + X.length) → ℝ → S :=
  Fin.addCases
    (fun j => newEdge (G.edge (E j).1) h (sideCentre n b z₁ z₂) (E j).2.1 (E j).2.2)
    fun i t => bentPath h z₁ X[i.1].point z₂ (cond X[i.1].colour.2 t (1 - t))

/-- Their colours. -/
def splitColour : Fin (G'.numEdges + X.length) → C :=
  Fin.addCases (fun j => G'.colour j) fun i => X[i.1].colour.1

open scoped Classical in
/-- The vertex at an end of an edge of the split graph, the upper one last. -/
noncomputable def splitEnd : Fin (G'.numEdges + X.length) → Bool → Fin (G'.numVertices + 1) :=
  Fin.addCases
    (fun j c => if IsUpperEnd G h n b G' E j c then Fin.last _
      else Fin.castSucc (cond c (G'.source j) (G'.target j)))
    fun i c => if c = X[i.1].colour.2 then Fin.castSucc v else Fin.last _

/-- A half-edge of the replacement in the split graph. -/
def splitCast (a : Fin G'.numEdges × Bool) : Fin (G'.numEdges + X.length) × Bool :=
  (Fin.castAdd X.length a.1, a.2)

/-- The half-edges at the lower vertex: the first `m` of the replacement, then the bent edges. -/
def splitLower : List (Fin (G'.numEdges + X.length) × Bool) :=
  ((G'.halfEdges v).take m).map (splitCast G' X) ++
    (List.finRange X.length).map fun i => (Fin.natAdd _ i, X[i.1].colour.2)

/-- The half-edges at the upper vertex: the bent edges backwards, then the others. -/
def splitUpper : List (Fin (G'.numEdges + X.length) × Bool) :=
  ((List.finRange X.length).map fun i =>
      (Fin.natAdd G'.numEdges i, !X[i.1].colour.2)).reverse ++
    ((G'.halfEdges v).drop m).map (splitCast G' X)

/-- The half-edges of the split graph. -/
def splitHalf : Fin (G'.numVertices + 1) → List (Fin (G'.numEdges + X.length) × Bool) :=
  Fin.lastCases (splitUpper G' v X m) fun w =>
    if w = v then splitLower G' v X m else (G'.halfEdges w).map (splitCast G' X)

theorem splitCast_injective : Injective (splitCast G' X) := fun a a' e => by
  simpa [splitCast, Prod.ext_iff] using e

/-- No half-edge is repeated. -/
theorem nodup_splitHalf (hG : ∀ w, (G'.halfEdges w).Nodup) (w : Fin (G'.numVertices + 1)) :
    (splitHalf G' v X m w).Nodup := by
  induction w using Fin.lastCases with
  | last =>
    simp only [splitHalf, splitUpper, Fin.lastCases_last]
    refine List.nodup_append.2 ⟨List.nodup_reverse.2 ((List.nodup_finRange _).map fun i i' e =>
      Fin.natAdd_injective _ _ (Prod.ext_iff.1 e).1),
      List.Nodup.map (splitCast_injective G' X) ((hG v).sublist (List.drop_sublist _ _)), ?_⟩
    intro a ha a' ha' e
    subst e
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
    obtain ⟨k, -, hk⟩ := List.mem_map.1 ha'
    simp [splitCast, Fin.ext_iff] at hk
    omega
  | cast w =>
    rcases eq_or_ne w v with rfl | hwv
    · simp only [splitHalf, splitLower, Fin.lastCases_castSucc, if_true]
      refine List.nodup_append.2 ⟨List.Nodup.map (splitCast_injective G' X)
          ((hG w).sublist (List.take_sublist _ _)),
        (List.nodup_finRange _).map fun i i' e =>
          Fin.natAdd_injective _ _ (Prod.ext_iff.1 e).1, ?_⟩
      intro a ha a' ha' e
      subst e
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨i, -, hi⟩ := List.mem_map.1 ha'
      simp [splitCast, Fin.ext_iff] at hi
      omega
    · simp only [splitHalf, Fin.lastCases_castSucc, if_neg hwv]
      exact (hG w).map (splitCast_injective G' X)

theorem map_finRange_getElem {α β : Type*} (l : List α) (F : α → β) :
    (List.finRange l.length).map (fun i => F l[i.1]) = l.map F :=
  List.ext_getElem (by simp) fun i _ _ => by simp

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
variable {G h n b z₁ z₂ G' v E X m}
variable {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U} {v : Fin G'.numVertices}
  {E : Fin G'.numEdges → Fin G.numEdges × ℝ × ℝ} {Q : Set ℂ} {V W : List (Leg C)}
  {c₀ : 𝟙_ C ⟶ legsObj (V ++ W)}

omit [T2Space S] in
/-- The half-edges at the vertex of the replacement, by position. -/
theorem halfEdge_cases (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hP : HasLegs G.toGraphData h Q (V ++ W)) (hV : ∀ x ∈ V, (conj n * x.point).re < b)
    (hW : ∀ x ∈ W, b < (conj n * x.point).re)
    (hR : IsReplacement G.toGraphData h Q (V ++ W) z₁ c₀ G'.toGraphData v E)
    {i : ℕ} (hi : i < (G'.halfEdges v).length) :
    ∃ x, (V ++ W)[i]? = some x ∧ (G'.halfEdges v)[i].2 = x.colour.2 ∧
      endTime (E (G'.halfEdges v)[i].1) (G'.halfEdges v)[i].2 ∈ Ioo (0 : ℝ) 1 ∧
      invFunOn h unitSquare (G.edge (E (G'.halfEdges v)[i].1).1
        (endTime (E (G'.halfEdges v)[i].1) (G'.halfEdges v)[i].2)) = x.point ∧
      (IsUpperEnd G.toGraphData h n b G'.toGraphData E (G'.halfEdges v)[i].1
        (G'.halfEdges v)[i].2 ↔ V.length ≤ i) := by
  obtain ⟨he, -⟩ := hR.colour_new
  have hlen : (G'.halfEdges v).length = (V ++ W).length := by
    simpa [GraphData.ends] using congrArg List.length he
  have hi' : i < (V ++ W).length := hlen ▸ hi
  obtain ⟨j, hj, hjt, hjp⟩ := hR.leg i hi'
  rw [List.getElem?_eq_getElem hi, Option.some_inj] at hj
  rw [hj]
  have hw : invFunOn h unitSquare (G.edge (E j).1 (endTime (E j) (V ++ W)[i].colour.2)) =
      (V ++ W)[i].point := by
    rw [hjp]
    exact invFunOn_disc_eq hd
      (hQ.subset (hQ.frontier_subset (hP.mem_frontier _ (List.getElem_mem hi'))))
  refine ⟨_, List.getElem?_eq_getElem hi', rfl, hjt, hw, ?_⟩
  simp only [IsUpperEnd, hw, hjt, true_and]
  rcases lt_or_ge i V.length with hl | hl
  · rw [List.getElem_append_left hl]
    exact iff_of_false (hV _ (List.getElem_mem hl)).not_ge hl.not_ge
  · rw [List.getElem_append_right hl]
    exact iff_of_true (hW _ (List.getElem_mem _)).le hl

omit [T2Space S] in
/-- An upper end is at the vertex of the replacement. -/
theorem IsUpperEnd.end_eq {L : List (Leg C)} {c₁ : 𝟙_ C ⟶ legsObj L} (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) (hR : IsReplacement G.toGraphData h Q L z₁ c₁ G'.toGraphData v E)
    {j : Fin G'.numEdges} {c : Bool}
    (hu : IsUpperEnd G.toGraphData h n b G'.toGraphData E j c) :
    cond c (G'.source j) (G'.target j) = v := G'.vertex_injective (by
  rw [show G'.vertex (cond c (G'.source j) (G'.target j)) = G'.edge j (cond c 0 1) by
    cases c
    exacts [(G'.edge_one j).symm, (G'.edge_zero j).symm], hR.edge_eq, hR.vertex_new]
  simpa using newEdge_leg hd hQ (hR.isOutside j) hu.1 (fun _ => z₁) (r := 0) ⟨le_rfl, zero_le_one⟩)

omit [T2Space S] in
/-- The ends of the edges. -/
theorem splitEdge_end {L : List (Leg C)} {c₁ : 𝟙_ C ⟶ legsObj L} (hd : IsEmbeddedDisc σ U h)
    (hQ : IsPiece Q) (hR : IsReplacement G.toGraphData h Q L z₁ c₁ G'.toGraphData v E)
    (j : Fin (G'.numEdges + X.length)) (c : Bool) :
    splitEdge G.toGraphData h n b z₁ z₂ G'.toGraphData E X j (cond c 0 1) =
      Fin.lastCases (h z₂) G'.vertex (splitEnd G.toGraphData h n b G'.toGraphData v E X j c) := by
  induction j using Fin.addCases with
  | right i =>
    have e0 := bentPath_half h z₁ X[i.1].point z₂ 0 zero_le_one
    have e1 : bentPath h z₁ X[i.1].point z₂ 1 = h z₂ := by
      rw [← sub_zero (1 : ℝ), bentPath_symm]
      simpa using bentPath_half h z₂ X[i.1].point z₁ 0 zero_le_one
    cases c <;> cases hs : X[i.1].colour.2 <;>
      simp_all [splitEdge, splitEnd, hR.vertex_new]
  | left j =>
    simp only [splitEdge, splitEnd, Fin.addCases_left]
    have hend : G'.vertex (cond c (G'.source j) (G'.target j)) =
        newEdge (G.edge (E j).1) h (fun _ => z₁) (E j).2.1 (E j).2.2 (cond c 0 1) := by
      rw [← hR.edge_eq]
      cases c
      exacts [(G'.edge_one j).symm, (G'.edge_zero j).symm]
    rcases endTime_cases (hR.isOutside j) c with hc | hc
    · have e1 := newEdge_leg hd hQ (hR.isOutside j) hc (sideCentre n b z₁ z₂) (r := 0)
        ⟨le_rfl, zero_le_one⟩
      have e2 : newEdge (G.edge (E j).1) h (fun _ => z₁) (E j).2.1 (E j).2.2 (cond c 0 1) =
          h z₁ := by
        simpa using newEdge_leg hd hQ (hR.isOutside j) hc (fun _ => z₁) (r := 0)
          ⟨le_rfl, zero_le_one⟩
      by_cases hu : IsUpperEnd G.toGraphData h n b G'.toGraphData E j c
      · rw [if_pos hu, Fin.lastCases_last]
        simpa [sideCentre_of_le hu.2] using e1
      · rw [if_neg hu, Fin.lastCases_castSucc, hend, e2]
        simpa [sideCentre_of_lt (not_le.1 fun hle => hu ⟨hc, hle⟩)] using e1
    · have hu : ¬ IsUpperEnd G.toGraphData h n b G'.toGraphData E j c := fun hu => by
        have := hu.1
        rw [hc] at this
        revert this
        cases c <;> simp
      rw [if_neg hu, Fin.lastCases_castSucc, hend]
      have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) ((E j).2.2 - (E j).2.1) :=
        ⟨le_rfl, (sub_pos.2 (hR.isOutside j).2.2.1).le⟩
      have e1 := newEdge_end (hR.isOutside j) hc (sideCentre n b z₁ z₂) h₀ (h := h)
      have e2 := newEdge_end (hR.isOutside j) hc (fun _ => z₁) h₀ (h := h)
      cases c <;> simp only [cond_false, cond_true, zero_mul, sub_zero] at e1 e2 ⊢ <;>
        rw [e1, e2]

omit [T2Space S] in
/-- An edge is known by its middle point. -/
theorem splitEdge_injective {L : List (Leg C)} {c₁ : 𝟙_ C ⟶ legsObj L}
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hP : HasLegs G.toGraphData h Q L)
    (hf : IsLegCentre Q (sideCentre n b z₁ z₂)) (hX : ∀ x ∈ X, x.point ∈ interior Q)
    (hXn : (X.map Leg.point).Nodup)
    (hR : IsReplacement G.toGraphData h Q L z₁ c₁ G'.toGraphData v E) :
    Injective (splitEdge G.toGraphData h n b z₁ z₂ G'.toGraphData E X) := by
  intro j j' e
  have e' := congrFun e (1 / 2)
  have hout : ∀ j, newEdge (G.edge (E j).1) h (sideCentre n b z₁ z₂) (E j).2.1 (E j).2.2 (1 / 2) ∉
      h '' Q := by
    intro j
    have hm : (1 / 2 : ℝ) ∈ Ioo (joinLo (E j).2.1) (joinHi (E j).2.2) :=
      ⟨(joinLo_mem _).2.trans_lt (by norm_num), lt_of_lt_of_le (by norm_num) (joinHi_mem _).1⟩
    have hmono := strictMono_joinTime (hR.isOutside j).2.2.1
    rw [newEdge_mid (Ioo_subset_Icc_self hm)]
    exact ((hR.isOutside j).2.2.2 _ ⟨(joinTime_joinLo _ _).symm.trans_lt (hmono hm.1),
      (hmono hm.2).trans_eq (joinTime_joinHi _ _)⟩).2
  have hin : ∀ i : Fin X.length, ∀ c : Bool,
      bentPath h z₁ X[i.1].point z₂ (cond c (1 / 2) (1 - 1 / 2)) = h X[i.1].point := fun i c => by
    cases c <;> norm_num [bentPath]
  induction j using Fin.addCases with
  | left j =>
    induction j' using Fin.addCases with
    | left j' =>
      simp only [splitEdge, Fin.addCases_left] at e'
      rw [hR.injective (eq_of_newEdge_eq hd hQ hP hf (hR.isOutside j) (hR.isOutside j')
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ e').1]
    | right i =>
      simp only [splitEdge, Fin.addCases_left, Fin.addCases_right, hin] at e'
      exact absurd ⟨_, interior_subset (hX _ (List.getElem_mem i.2)), e'.symm⟩ (hout j)
  | right i =>
    induction j' using Fin.addCases with
    | left j' =>
      simp only [splitEdge, Fin.addCases_left, Fin.addCases_right, hin] at e'
      exact absurd ⟨_, interior_subset (hX _ (List.getElem_mem i.2)), e'⟩ (hout j')
    | right i' =>
      simp only [splitEdge, Fin.addCases_right, hin] at e'
      have := hd.injOn (hQ.subset (interior_subset (hX _ (List.getElem_mem i.2))))
        (hQ.subset (interior_subset (hX _ (List.getElem_mem i'.2)))) e'
      rw [Fin.ext ((hXn.getElem_inj_iff (i := i.1) (hi := by simp) (j := i'.1) (hj := by simp)).1
        (by simpa using this))]

omit [T2Space S] in
/-- The lists hold the half-edges at each vertex. -/
theorem mem_splitHalf (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hP : HasLegs G.toGraphData h Q (V ++ W)) (hV : ∀ x ∈ V, (conj n * x.point).re < b)
    (hW : ∀ x ∈ W, b < (conj n * x.point).re)
    (hR : IsReplacement G.toGraphData h Q (V ++ W) z₁ c₀ G'.toGraphData v E)
    (w : Fin (G'.numVertices + 1)) (j : Fin (G'.numEdges + X.length)) (c : Bool) :
    (j, c) ∈ splitHalf G'.toGraphData v X V.length w ↔
      splitEnd G.toGraphData h n b G'.toGraphData v E X j c = w := by
  have hmem : ∀ {j w}, (j, c) ∈ G'.halfEdges w ↔ cond c (G'.source j) (G'.target j) = w :=
    fun {j w} => by
      rw [G'.mem_halfEdges]
      cases c <;> rfl
  have hup := fun i hi => (halfEdge_cases hd hQ hP hV hW hR (i := i) hi).choose_spec.2.2.2.2
  have hcast : ∀ {l : List (Fin G'.numEdges × Bool)} {j}, (Fin.castAdd X.length j, c) ∈
      l.map (splitCast G'.toGraphData X) ↔ (j, c) ∈ l := fun {l j} =>
    List.mem_map_of_injective (splitCast_injective G'.toGraphData X) (a := (j, c))
  have hne : ∀ (i : Fin X.length) (j : Fin G'.numEdges),
      Fin.natAdd G'.numEdges i ≠ Fin.castAdd X.length j := fun i j e => by
    simp [Fin.ext_iff] at e
    omega
  have hnot : ∀ {l : List (Fin G'.numEdges × Bool)} {i : Fin X.length},
      (Fin.natAdd G'.numEdges i, c) ∉ l.map (splitCast G'.toGraphData X) := fun {l i} h => by
    obtain ⟨a, -, ha⟩ := List.mem_map.1 h
    exact hne i a.1 (Prod.ext_iff.1 ha).1.symm
  induction j using Fin.addCases with
  | left j =>
    have hlo : ∀ {f : Fin X.length → Bool},
        (Fin.castAdd X.length j, c) ∉ (List.finRange X.length).map
          fun i => (Fin.natAdd G'.numEdges i, f i) := fun {f} h => by
      obtain ⟨i, -, hi⟩ := List.mem_map.1 h
      exact hne i j (Prod.ext_iff.1 hi).1
    induction w using Fin.lastCases with
    | last =>
      simp only [splitHalf, splitUpper, splitEnd, Fin.lastCases_last, Fin.addCases_left,
        List.mem_append, List.mem_reverse, hlo, hcast, false_or]
      by_cases hju : IsUpperEnd G.toGraphData h n b G'.toGraphData E j c
      · obtain ⟨i, hi', hia⟩ := List.getElem_of_mem (hmem.2 (hju.end_eq hd hQ hR))
        have hle := (hup i hi').1 (by rw [hia]; exact hju)
        refine iff_of_true (List.mem_drop_iff_getElem.2 ⟨i - V.length, by omega, ?_⟩) (if_pos hju)
        simp [Nat.add_sub_cancel' hle, hia]
      · rw [if_neg hju]
        refine iff_of_false (fun hac => ?_) (Fin.castSucc_lt_last _).ne
        obtain ⟨i, hi', hia⟩ := List.mem_drop_iff_getElem.1 hac
        have := (hup _ (by omega)).2 (Nat.le_add_right V.length i)
        rw [hia] at this
        exact hju this
    | cast w =>
      by_cases hju : IsUpperEnd G.toGraphData h n b G'.toGraphData E j c
      · simp only [splitEnd, Fin.addCases_left, if_pos hju]
        refine iff_of_false (fun hac => ?_) (Fin.castSucc_lt_last _).ne'
        rcases eq_or_ne w v with rfl | hwv
        · simp only [splitHalf, splitLower, Fin.lastCases_castSucc, if_true, List.mem_append,
            hlo, hcast, or_false] at hac
          obtain ⟨i, hi', hia⟩ := List.mem_take_iff_getElem.1 hac
          exact mt (hup i (by omega)).1 (not_le.2 (by omega : i < V.length))
            (by rw [hia]; exact hju)
        · simp only [splitHalf, Fin.lastCases_castSucc, if_neg hwv, hcast] at hac
          exact hwv ((hmem.1 hac).symm.trans (hju.end_eq hd hQ hR))
      · simp only [splitEnd, Fin.addCases_left, if_neg hju, Fin.castSucc_inj]
        rcases eq_or_ne w v with rfl | hwv
        · simp only [splitHalf, splitLower, Fin.lastCases_castSucc, if_true, List.mem_append,
            hlo, hcast, or_false]
          refine ⟨fun hac => hmem.1 (List.mem_of_mem_take hac), fun hu => ?_⟩
          obtain ⟨i, hi', hia⟩ := List.getElem_of_mem (hmem.2 hu)
          have hlt : i < V.length := not_le.1 fun hle => hju (by
            have := (hup i hi').2 hle
            rwa [hia] at this)
          exact List.mem_take_iff_getElem.2 ⟨i, by omega, hia⟩
        · simp only [splitHalf, Fin.lastCases_castSucc, if_neg hwv, hcast, hmem]
  | right i =>
    have hbent : ∀ {f : Fin X.length → Bool}, (Fin.natAdd G'.numEdges i, c) ∈
        (List.finRange X.length).map (fun i => (Fin.natAdd G'.numEdges i, f i)) ↔ f i = c := by
      intro f
      refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨i, List.mem_finRange i, by rw [h]⟩⟩
      obtain ⟨k, -, hk⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hk
      exact Fin.natAdd_injective _ _ h1 ▸ h2
    induction w using Fin.lastCases with
    | last =>
      simp only [splitHalf, splitUpper, splitEnd, Fin.lastCases_last, Fin.addCases_right,
        List.mem_append, List.mem_reverse, hbent, hnot, or_false]
      cases c <;> cases X[i.1].colour.2 <;> simp [(Fin.castSucc_lt_last v).ne]
    | cast w =>
      simp only [splitEnd, Fin.addCases_right]
      rcases eq_or_ne w v with rfl | hwv
      · simp only [splitHalf, splitLower, Fin.lastCases_castSucc, if_true, List.mem_append,
          hbent, hnot, false_or]
        cases c <;> cases X[i.1].colour.2 <;> simp [(Fin.castSucc_lt_last w).ne']
      · simp only [splitHalf, Fin.lastCases_castSucc, if_neg hwv, hnot, false_iff]
        split_ifs
        · exact fun e => hwv (Fin.castSucc_inj.1 e).symm
        · exact (Fin.castSucc_lt_last w).ne'

omit [T2Space S] in
/-- The legs at the lower vertex. -/
theorem hasStraightLegs_splitLower (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hP : HasLegs G.toGraphData h Q (V ++ W)) (hV : ∀ x ∈ V, (conj n * x.point).re < b)
    (hW : ∀ x ∈ W, b < (conj n * x.point).re)
    (hR : IsReplacement G.toGraphData h Q (V ++ W) z₁ c₀ G'.toGraphData v E) {i : ℕ}
    {a : Fin (G'.numEdges + X.length) × Bool} {y : ℂ}
    (ha : (splitLower G'.toGraphData v X V.length)[i]? = some a)
    (hy : ((V ++ X).map Leg.point)[i]? = some y) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        splitEdge G.toGraphData h n b z₁ z₂ G'.toGraphData E X a.1 (cond a.2 (ψ t) (1 - ψ t)) =
          h ((1 - t : ℝ) * z₁ + (t : ℝ) * y) := by
  obtain ⟨he, -⟩ := hR.colour_new
  have hlen : (G'.halfEdges v).length = V.length + W.length := by
    simpa [GraphData.ends] using congrArg List.length he
  rw [List.getElem?_map, Option.map_eq_some_iff] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  unfold splitLower at ha
  rcases lt_or_ge i V.length with hiV | hiV
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_take_of_lt hiV, List.getElem?_eq_getElem (by omega), Option.map_some,
      Option.some_inj] at ha
    subst ha
    obtain ⟨x', hx', -, ht, hw, -⟩ := halfEdge_cases hd hQ hP hV hW hR (i := i) (by omega)
    rw [List.getElem?_append_left hiV] at hx hx'
    obtain rfl := Option.some_inj.1 (hx'.symm.trans hx)
    refine ⟨fun r => r / 3, by simp, fun r _ r' _ hr => by simp only; linarith, by fun_prop,
      fun r hr => ⟨by have := hr.1; positivity, by linarith [hr.2]⟩, fun r hr => ?_⟩
    have e := newEdge_leg hd hQ (hR.isOutside _) ht (sideCentre n b z₁ z₂) hr
    rw [hw, sideCentre_of_lt (hV _ (List.mem_of_getElem? hx'))] at e
    simpa [splitEdge, splitCast] using e
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_map, List.length_map,
      List.length_take, min_eq_left (by omega)] at ha
    rw [List.getElem?_append_right hiV] at hx
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    rw [List.getElem?_eq_getElem (by simpa using hk), Option.map_some, Option.some_inj] at ha
    subst ha
    refine ⟨fun r => r / 2, by simp, fun r _ r' _ hr => by simp only; linarith, by fun_prop,
      fun r hr => ⟨by have := hr.1; positivity, by linarith [hr.2]⟩, fun r hr => ?_⟩
    simp only [splitEdge, Fin.addCases_right, List.getElem_finRange, Fin.val_cast]
    rw [← bentPath_half h z₁ _ z₂ r hr.2]
    congr 1
    cases X[i - V.length].colour.2 <;> simp

omit [T2Space S] in
/-- The legs at the upper vertex. -/
theorem hasStraightLegs_splitUpper (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hP : HasLegs G.toGraphData h Q (V ++ W)) (hV : ∀ x ∈ V, (conj n * x.point).re < b)
    (hW : ∀ x ∈ W, b < (conj n * x.point).re)
    (hR : IsReplacement G.toGraphData h Q (V ++ W) z₁ c₀ G'.toGraphData v E) {i : ℕ}
    {a : Fin (G'.numEdges + X.length) × Bool} {y : ℂ}
    (ha : (splitUpper G'.toGraphData v X V.length)[i]? = some a)
    (hy : ((X.map Leg.point).reverse ++ W.map Leg.point)[i]? = some y) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
      MapsTo ψ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        splitEdge G.toGraphData h n b z₁ z₂ G'.toGraphData E X a.1 (cond a.2 (ψ t) (1 - ψ t)) =
          h ((1 - t : ℝ) * z₂ + (t : ℝ) * y) := by
  obtain ⟨he, -⟩ := hR.colour_new
  have hlen : (G'.halfEdges v).length = V.length + W.length := by
    simpa [GraphData.ends] using congrArg List.length he
  unfold splitUpper at ha
  rcases lt_or_ge i X.length with hiX | hiX
  · rw [List.getElem?_append_left (by simpa using hiX),
      List.getElem?_eq_getElem (by simpa using hiX), Option.some_inj] at ha hy
    subst ha hy
    refine ⟨fun r => r / 2, by simp, fun r _ r' _ hr => by simp only; linarith, by fun_prop,
      fun r hr => ⟨by have := hr.1; positivity, by linarith [hr.2]⟩, fun r hr => ?_⟩
    simp only [splitEdge, List.getElem_map, List.getElem_reverse, List.getElem_finRange,
      Fin.addCases_right, Fin.val_cast, List.length_map, List.length_finRange]
    rw [← bentPath_half h z₂ _ z₁ r hr.2, ← bentPath_symm]
    congr 1
    cases (X[X.length - 1 - i]'(by omega)).colour.2 <;> simp
  · rw [List.getElem?_append_right (by simpa using hiX), List.length_reverse,
      List.length_map] at ha hy
    rw [List.length_finRange] at ha
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hy
    rw [List.length_map] at hk
    rw [List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem (by omega),
      Option.map_some, Option.some_inj] at ha
    subst ha
    obtain ⟨x', hx', -, ht, hw, -⟩ :=
      halfEdge_cases hd hQ hP hV hW hR (i := V.length + (i - X.length)) (by omega)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hk, Option.some_inj] at hx'
    subst hx'
    refine ⟨fun r => r / 3, by simp, fun r _ r' _ hr => by simp only; linarith, by fun_prop,
      fun r hr => ⟨by have := hr.1; positivity, by linarith [hr.2]⟩, fun r hr => ?_⟩
    have e := newEdge_leg hd hQ (hR.isOutside _) ht (sideCentre n b z₁ z₂) hr
    rw [hw, sideCentre_of_le (hW _ (List.getElem_mem _)).le] at e
    simpa [splitEdge, splitCast] using e

omit [T2Space S] in
/-- **The split graph as data**, with the incidence laws. -/
theorem exists_splitData (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hP : HasLegs G.toGraphData h Q (V ++ W)) (hV : ∀ x ∈ V, (conj n * x.point).re < b)
    (hW : ∀ x ∈ W, b < (conj n * x.point).re)
    (hX : ∀ x ∈ X, x.point ∈ interior Q) (hXn : (X.map Leg.point).Nodup)
    (hz₁ : z₁ ∈ interior Q) (hz₂ : z₂ ∈ interior Q)
    (h₁ : (conj n * z₁).re < b) (h₂ : b < (conj n * z₂).re)
    (hR : IsReplacement G.toGraphData h Q (V ++ W) z₁ c₀ G'.toGraphData v E)
    (a₁ : 𝟙_ C ⟶ legsObj (V ++ X))
    (a₂ : 𝟙_ C ⟶ lineObj ((oppositeLine (X.map Leg.colour)) ++ W.map Leg.colour)) :
    ∃ (G'' : GraphData C S) (v₁ v₂ : Fin G''.numVertices),
      IsSplit G.toGraphData h Q n b V X W z₁ z₂ a₁ a₂ G'' v₁ v₂ ∧ Injective G''.vertex ∧
        (∀ j, G''.edge j 0 = G''.vertex (G''.source j)) ∧
        (∀ j, G''.edge j 1 = G''.vertex (G''.target j)) ∧ (∀ w, (G''.halfEdges w).Nodup) ∧
        ∀ w a, a ∈ G''.halfEdges w ↔ cond a.2 (G''.source a.1 = w) (G''.target a.1 = w) := by
  classical
  have hf := isLegCentre_sideCentre (b := b) hz₁ hz₂ h₁ h₂
  have hz12 : z₁ ≠ z₂ := fun e => by rw [e] at h₁; linarith
  obtain ⟨he, -⟩ := hR.colour_new
  let sig : Fin (G'.numEdges + X.length) × Bool → C × Bool := fun a =>
    (splitColour G'.toGraphData X a.1, a.2)
  have he' : (G'.halfEdges v).map (fun a => (G'.colour a.1, a.2)) =
      V.map Leg.colour ++ W.map Leg.colour := he.trans List.map_append
  have hlo : (splitLower G'.toGraphData v X V.length).map sig = (V ++ X).map Leg.colour := by
    simp only [splitLower, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [show sig ∘ splitCast G'.toGraphData X = fun a => (G'.colour a.1, a.2) by
        funext a; simp [sig, splitColour, splitCast], List.map_take, he',
        List.take_left' (by simp)]
    · rw [← map_finRange_getElem X Leg.colour]
      simp [sig, splitColour, comp_def]
  have hhi : (splitUpper G'.toGraphData v X V.length).map sig =
      oppositeLine (X.map Leg.colour) ++ W.map Leg.colour := by
    simp only [splitUpper, List.map_append, List.map_map, List.map_reverse, oppositeLine]
    refine congrArg₂ (· ++ ·) (congrArg List.reverse ?_) ?_
    · rw [← map_finRange_getElem X (opposite ∘ Leg.colour)]
      simp [sig, splitColour, opposite, comp_def]
    · rw [show sig ∘ splitCast G'.toGraphData X = fun a => (G'.colour a.1, a.2) by
        funext a; simp [sig, splitColour, splitCast], List.map_drop, he',
        List.drop_left' (by simp)]
  have hold : ∀ w, G'.ends w = ((G'.halfEdges w).map (splitCast G'.toGraphData X)).map sig :=
    fun w => by simp [GraphData.ends, sig, splitColour, splitCast, comp_def]
  let G'' : GraphData C S :=
    { numVertices := G'.numVertices + 1
      numEdges := G'.numEdges + X.length
      vertex := Fin.lastCases (h z₂) G'.vertex
      edge := splitEdge G.toGraphData h n b z₁ z₂ G'.toGraphData E X
      source := fun j => splitEnd G.toGraphData h n b G'.toGraphData v E X j true
      target := fun j => splitEnd G.toGraphData h n b G'.toGraphData v E X j false
      colour := splitColour G'.toGraphData X
      halfEdges := splitHalf G'.toGraphData v X V.length
      vertexColour := Fin.lastCases
        (a₂ ≫ castLine (hhi.symm.trans (by simp [splitHalf, sig])))
        fun w => if hw : w = v then a₁ ≫ castLine (hlo.symm.trans (by simp [splitHalf, sig, hw]))
          else G'.vertexColour w ≫ castLine ((hold w).trans (by simp [splitHalf, sig, hw])) }
  have hvcast : ∀ w, G''.vertex (Fin.castSucc w) = G'.vertex w := fun w => by simp [G'']
  have hold' : ∀ w, w ≠ v → G'.vertex w ∉ h '' Q := fun w hw => by
    obtain ⟨w₀, hw₀, e⟩ := hR.vertex_cases w hw
    exact e ▸ hw₀
  refine ⟨G'', Fin.castSucc v, Fin.last _,
    { completion := ⟨fun w hw => ?_, fun j => ?_, fun p hp => ?_, fun w₀ hw₀ => ?_⟩
      vertex_lower := (hvcast v).trans hR.vertex_new
      vertex_upper := by simp [G'']
      vertex_cases := fun w => ?_
      edge_cases := fun j => ?_
      edge_injective := splitEdge_injective hd hQ hP hf hX hXn hR
      legs_lower := fun i a y ha hy => ?_
      legs_upper := fun i a y ha hy => ?_
      colour_lower := ⟨by simpa [G'', GraphData.ends, splitHalf] using hlo, by simp [G'']⟩
      colour_upper := ⟨by simpa [G'', GraphData.ends, splitHalf] using hhi, by simp [G'']⟩ },
    fun x y e => ?_, fun j => splitEdge_end hd hQ hR j true,
    fun j => splitEdge_end hd hQ hR j false,
    fun w => nodup_splitHalf _ _ _ _ G'.nodup_halfEdges w, fun w a => ?_⟩
  · induction w using Fin.lastCases with
    | last => exact absurd ⟨z₂, interior_subset hz₂, by simp [G'']⟩ hw
    | cast w =>
      rw [hvcast] at hw ⊢
      exact hR.vertex_cases w fun e => hw ⟨z₁, interior_subset hz₁, (e ▸ hR.vertex_new).symm⟩
  · induction j using Fin.addCases with
    | left j =>
      exact .inr ⟨_, hR.isOutside j, by simp [G'', splitColour, hR.colour_edge],
        by simp [G'', splitEdge]⟩
    | right i =>
      refine .inl fun t ht => ?_
      have hxi := hX _ (List.getElem_mem i.2)
      simp only [G'', splitEdge, Fin.addCases_right]
      rcases bentPath_cases h z₁ X[i.1].point z₂
          (show cond X[i.1].colour.2 t (1 - t) ∈ Icc (0 : ℝ) 1 by
            cases X[i.1].colour.2
            · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
            · exact ht) with ⟨r, hr, -, e⟩ | ⟨r, hr, -, e⟩
      · exact e ▸ mem_image_of_mem h (hQ.convex.segment_subset (interior_subset hz₁)
          (interior_subset hxi) (mem_segment_iff_exists.2 ⟨r, hr, rfl⟩))
      · exact e ▸ mem_image_of_mem h (hQ.convex.segment_subset (interior_subset hz₂)
          (interior_subset hxi) (mem_segment_iff_exists.2 ⟨r, Ico_subset_Icc_self hr, rfl⟩))
  · obtain ⟨j, rfl⟩ := hR.exists_edge p hp
    exact ⟨Fin.castAdd _ j, by simp [G'', splitColour, hR.colour_edge], by simp [G'', splitEdge]⟩
  · obtain ⟨w, hwv, e, hee, hc, hw⟩ := hR.old w₀ hw₀
    refine ⟨Fin.castSucc w, (hvcast w).trans e,
      hee.trans ((hold w).trans (by simp [G'', GraphData.ends, splitHalf, hwv, sig])),
      by simp [G'', hwv, ← hc], fun i a ha => ?_⟩
    obtain ⟨j, hj, h1, h2⟩ := hw i a ha
    exact ⟨Fin.castAdd _ j, E j, by simp [G'', splitHalf, hwv, hj, splitCast], hR.isOutside j,
      by simp [G'', splitEdge], h1, h2⟩
  · induction w using Fin.lastCases with
    | last => exact .inr (.inl rfl)
    | cast w =>
      rcases eq_or_ne w v with rfl | hwv
      · exact .inl rfl
      · exact .inr (.inr (by rw [hvcast]; exact hold' w hwv))
  · induction j using Fin.addCases with
    | left j => exact .inr ⟨_, hR.isOutside j, by simp [G'', splitEdge]⟩
    | right i => exact .inl ⟨X[i.1], List.getElem_mem i.2, by simp [G'', splitEdge]⟩
  · exact hasStraightLegs_splitLower hd hQ hP hV hW hR (by simpa [G'', splitHalf] using ha) hy
  · exact hasStraightLegs_splitUpper hd hQ hP hV hW hR (by simpa [G'', splitHalf] using ha) hy
  · induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast w =>
        simp only [G'', Fin.lastCases_last, Fin.lastCases_castSucc] at e
        rcases eq_or_ne w v with rfl | hwv
        · rw [hR.vertex_new] at e
          exact absurd (hd.injOn (hQ.subset (interior_subset hz₂))
            (hQ.subset (interior_subset hz₁)) e).symm hz12
        · exact absurd ⟨z₂, interior_subset hz₂, e⟩ (hold' w hwv)
    | cast w =>
      induction y using Fin.lastCases with
      | last =>
        simp only [G'', Fin.lastCases_last, Fin.lastCases_castSucc] at e
        rcases eq_or_ne w v with rfl | hwv
        · rw [hR.vertex_new] at e
          exact absurd (hd.injOn (hQ.subset (interior_subset hz₁))
            (hQ.subset (interior_subset hz₂)) e) hz12
        · exact absurd ⟨z₂, interior_subset hz₂, e.symm⟩ (hold' w hwv)
      | cast w' =>
        exact congrArg Fin.castSucc (G'.vertex_injective (by simpa [G''] using e))
  · obtain ⟨j, c⟩ := a
    rw [show (j, c) ∈ G''.halfEdges w ↔ _ from mem_splitHalf hd hQ hP hV hW hR w j c]
    cases c <;> rfl

end BordismPresentation.StringNets
