/-
Nodes of the split graph at the labels of a collapsed cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CollapsedList
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CornerNodes

/-!
# Nodes at the labels

Every label of the list of a collapsed cut takes a node at one of the corners of its face, so that
twins take the two sides of one point, the copy on a lake dart when there is one.  The nodes of a
member are joined in its tetrahedron, and those over the surface along it on one side.

## Main definitions

* `LowDimensionalTopology.Tower.IsNodeChoice`: the choice.

## Main results

* `LowDimensionalTopology.Tower.exists_nodeChoice`: there is one.
* `LowDimensionalTopology.Tower.IsNodeChoice.exists_path`,
  `LowDimensionalTopology.Tower.IsNodeChoice.exists_surfacePath`: members are joined.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern
open NormalSurfaces.Knottedness.Simplicial (apex far)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {Vd v : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x₀ x : Fin (tetraList d).length × Fin 10 → ℕ} {h : IsStageData v}
  {P : h.simplicialComplex.Pattern} {s : Point P.count → Bool}

section Places

variable (hx : IsLabelledNumbers v x) (hcount : ∀ e, P.count e + 1 = dartGaps x e)
include hcount

/-- A point is not placed at a vertex. -/
theorem nodePlace_inl_ne_single (p : Point P.count) (b : Bool) (i : Fin (d.1 + 1)) :
    nodePlace x s (.inl (p, b)) ≠ Pi.single i 1 ∧ midPlace x p ≠ Pi.single i 1 := by
  obtain ⟨h₀, h₁⟩ := sideQuarter_bound (s := s) hcount (p, b)
  have h₁' : 4 * p.2.1 + 4 < 4 * dartGaps x p.1 := by
    have := p.2.2
    have := hcount p.1
    omega
  have key : ∀ m, 0 < m → m < 4 * dartGaps x p.1 →
      placeMap v (dartEquiv h p.1).1 (dartPoint x p.1 m) ≠ Pi.single i 1 := fun m hm₀ hm e => by
    have a₁ := (placeMap_dartPoint_ne_zero_iff (x := x) p.1 hm₀ hm _).2 (Or.inl rfl)
    have a₂ := (placeMap_dartPoint_ne_zero_iff (x := x) p.1 hm₀ hm _).2 (Or.inr rfl)
    rw [e] at a₁ a₂
    simp only [ne_eq, Pi.single_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at a₁ a₂
    exact vertexLabel_ne_flip (h := h) p.1 (a₁.trans a₂.symm)
  exact ⟨key _ h₀ h₁, key _ (by omega) h₁'⟩

variable (hs : P.IsCoorientation s) (hinj : Injective h.vertexLabel)
  (hC : IsTriangular h.simplicialComplex)
  (harc : ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
    j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
    ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
      (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
        ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
include hx hs hinj hC harc

/-- Points at one placed node are at one place, joined and on one side. -/
theorem eq_side_of_nodePlace_eq {p p' : Point P.count} {b b' : Bool}
    (e : nodePlace x s (.inl (p, b)) = nodePlace x s (.inl (p', b'))) :
    b = b' ∧ ∀ S : Set (Fin (d.1 + 1)), h.vertexLabel (h.simplicialComplex.vertexOf p.1) ∈ S →
      h.vertexLabel (h.simplicialComplex.vertexOf (h.simplicialComplex.flip p.1)) ∈ S →
      Relation.EqvGen (PointStep S) p p' := by
  have em : midPlace x p = midPlace x p' := by
    rw [← collapseMark_nodePlace_inl (s := s) hx hcount harc p b, e,
      collapseMark_nodePlace_inl hx hcount harc p' b']
  obtain ⟨h₁, h₂⟩ := eqvGen_of_midPlace_eq hcount hs hinj hC em
  exact ⟨eq_of_nodePlace_eq (by rw [e, h₁ b']), h₂⟩

/-- Nodes at one place of a tetrahedron are joined in it. -/
theorem eqvGen_of_nodePlace_eq {u u' : P.SplitNode} (t : Fin (tetraList d).length)
    {y : Fin 4 → ℝ} (hu : nodePlace x s u = placeMap v t y)
    (e : nodePlace x s u' = nodePlace x s u) :
    Relation.EqvGen (NodeStep s (range (v t))) u u' := by
  rcases u with ⟨p, b⟩ | a <;> rcases u' with ⟨p', b'⟩ | a'
  · obtain ⟨rfl, hS⟩ := eq_side_of_nodePlace_eq hx hcount hs hinj hC harc e.symm
    obtain ⟨m₁, m₂⟩ := ends_mem_range hcount hu
    exact eqvGen_inl _ (hS _ m₁ m₂)
  · exact absurd e.symm (nodePlace_inl_ne_single hcount p b _).1
  · exact absurd e (nodePlace_inl_ne_single hcount p' b' _).1
  · obtain rfl : a' = a := hinj (by
      by_contra hne
      have := congrFun e (h.vertexLabel a')
      simp [nodePlace, hne] at this)
    exact .refl _

end Places

/-- **Nodes at the labels of a collapsed cut.** -/
structure IsNodeChoice (H : IsRenamed d Vd v x₀ x) (s : Point P.count → Bool)
    (node : Fin ((cutChains d x₀).1 + 1) → P.SplitNode) : Prop where
  place : ∀ a : Fin ((cutChains d x₀).1 + 1), (a : ℕ) ∈ (cutChains d x₀).2.flatten →
    nodePlace x s (node a) ∈ chainFace d x₀ a
  twin : ∀ a b : Fin ((cutChains d x₀).1 + 1), (a : ℕ) ∈ (cutChains d x₀).2.flatten → a ≠ b →
    IsTwin H.collapse a b → ∃ p β, node a = .inl (p, β) ∧ node b = .inl (p, !β)
  vertex : ∀ a b : Fin ((cutChains d x₀).1 + 1), IsTwin H.collapse a b →
    P.nodeVertex (node a) = P.nodeVertex (node b)
  lake : ∀ (a : Fin ((cutChains d x₀).1 + 1)) (p : Point P.count) (β : Bool),
    (a : ℕ) ∈ (cutChains d x₀).2.flatten → node a = .inl (p, β) →
    (∃ q : Point P.count, h.simplicialComplex.kind q.1 ≠ .glued ∧ midPlace x q = midPlace x p) →
      h.simplicialComplex.kind p.1 ≠ .glued

section Choice

variable (H : IsRenamed d Vd v x₀ x) (hcount : ∀ e, P.count e + 1 = dartGaps x e)
  (hs : P.IsCoorientation s) (hinj : Injective h.vertexLabel)
  (hC : IsTriangular h.simplicialComplex)
  (harc : ∀ p : Point P.count, ∃ (k : Fin 7) (j : ℕ),
    j < x ((dartEquiv h p.1).1, k.castLE (by norm_num)) ∧
    ∀ q ∈ [p, P.arc p], discLevel x (dartEquiv h p.1).1 k
      (edgePoint (dartEquiv h q.1).2.1 (far (dartEquiv h q.1).2)
        ((q.2.1 + 1 : ℕ) / (P.count q.1 + 1 : ℕ))) = j + 1)
include hcount hs hinj hC harc

/-- **There are nodes at the labels.** -/
theorem exists_nodeChoice (hne : 0 < (tetraList d).length) :
    ∃ node, IsNodeChoice H s node := by
  classical
  obtain ⟨z₀, -, -⟩ := exists_edgeDart 0 1 (by decide)
  have : Nonempty P.SplitNode :=
    ⟨.inr (h.simplicialComplex.vertexOf ((dartEquiv h).symm (⟨0, hne⟩, z₀)))⟩
  let f := chainFace d x₀
  let m : Fin ((cutChains d x₀).1 + 1) → Fin (d.1 + 1) → ℝ := fun a =>
    Classical.epsilon fun z => z ∈ (f a).image (collapseMark H.numbers)
  have hu : ∀ a : Fin ((cutChains d x₀).1 + 1), (a : ℕ) ∈ (cutChains d x₀).2.flatten →
      ∃ u : P.SplitNode, nodePlace x s u ∈ f a ∧
        collapseMark H.numbers (nodePlace x s u) = m a := by
    intro a ha
    obtain ⟨c, hc⟩ := H.exists_isFaceOf ha
    obtain ⟨z', hz'⟩ := IsFaceOf.nonempty hc
    have hm : m a ∈ (f a).image (collapseMark H.numbers) :=
      Classical.epsilon_spec (p := fun z => z ∈ (f a).image (collapseMark H.numbers))
        ⟨_, Finset.mem_image_of_mem _ hz'⟩
    obtain ⟨z, hz, hzm⟩ := Finset.mem_image.1 hm
    obtain ⟨S, -, hS⟩ := hc
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hS.symm ▸ hz :
      z ∈ Retriangulate.faceSet positionSides positionPoint (fun p => placeMap v p.1) c S)
    obtain ⟨w, hw, hwb⟩ := exists_cutDart_of_mark H.numbers hcount c j
    have e : nodePlace x s (cutNode s w) = z := by
      rw [nodePlace_cutNode, show cutTet w = c.1 from congrArg Sigma.fst hw, hwb]
      exact hj
    exact ⟨_, e.symm ▸ hz, by rw [e, hzm]⟩
  choose! u hu hum using hu
  let best : (Fin (d.1 + 1) → ℝ) → Point P.count → Prop := fun z p => midPlace x p = z ∧
    ((∃ q : Point P.count, h.simplicialComplex.kind q.1 ≠ .glued ∧ midPlace x q = z) →
      h.simplicialComplex.kind p.1 ≠ .glued)
  have hbest : ∀ p : Point P.count, ∃ p', best (midPlace x p) p' := fun p => by
    by_cases hq : ∃ q : Point P.count,
        h.simplicialComplex.kind q.1 ≠ .glued ∧ midPlace x q = midPlace x p
    · obtain ⟨q, hk, hqe⟩ := hq
      exact ⟨q, hqe, fun _ => hk⟩
    · exact ⟨p, rfl, fun hq' => absurd hq' hq⟩
  let node : Fin ((cutChains d x₀).1 + 1) → P.SplitNode := fun a =>
    if (a : ℕ) ∈ (cutChains d x₀).2.flatten then
      match u a with
      | .inl (p, b) => .inl (@Classical.epsilon _ ⟨p⟩ (best (m a)), b)
      | .inr e => .inr e
    else Classical.arbitrary _
  have hinl : ∀ (a : Fin ((cutChains d x₀).1 + 1)) (p : Point P.count) (b : Bool),
      (a : ℕ) ∈ (cutChains d x₀).2.flatten → u a = .inl (p, b) →
      ∃ p', node a = .inl (p', b) ∧ best (m a) p' ∧ p' = @Classical.epsilon _ ⟨p⟩ (best (m a)) ∧
        nodePlace x s (.inl (p', b)) = nodePlace x s (u a) := by
    intro a p b ha e
    have hmp : m a = midPlace x p := by
      rw [← hum a ha, e, collapseMark_nodePlace_inl H.numbers hcount harc]
    have hsp : best (m a) (@Classical.epsilon _ ⟨p⟩ (best (m a))) :=
      Classical.epsilon_spec (hmp ▸ hbest p)
    refine ⟨_, by simp only [node, if_pos ha, e], hsp, rfl, ?_⟩
    rw [e]
    exact ((eqvGen_of_midPlace_eq hcount hs hinj hC (hsp.1.trans hmp)).1 b).symm
  have hinr : ∀ (a : Fin ((cutChains d x₀).1 + 1)) e,
      (a : ℕ) ∈ (cutChains d x₀).2.flatten → u a = .inr e → node a = .inr e := fun a e ha he => by
    simp only [node, if_pos ha, he]
  have hplace : ∀ a : Fin ((cutChains d x₀).1 + 1), (a : ℕ) ∈ (cutChains d x₀).2.flatten →
      nodePlace x s (node a) = nodePlace x s (u a) := fun a ha => by
    rcases e : u a with ⟨p, b⟩ | e'
    · obtain ⟨p', h₁, -, -, h₂⟩ := hinl a p b ha e
      rw [h₁, h₂, e]
    · rw [hinr a e' ha e]
  have htwin : ∀ a b : Fin ((cutChains d x₀).1 + 1), (a : ℕ) ∈ (cutChains d x₀).2.flatten →
      a ≠ b → IsTwin H.collapse a b → ∃ p β, node a = .inl (p, β) ∧ node b = .inl (p, !β) := by
    intro a b ha hab ht
    have hb := H.mem_flatten_of_twin ha ht
    have hm : m a = m b := by
      simp only [m, f, image_collapseMark_eq H.numbers H.injective_face H.exists_face
        (H.single_mem ha) (H.single_mem hb) (by
          have := ht
          unfold IsTwin IsRenamed.collapse at this
          convert this using 3)]
    have hne : nodePlace x s (node a) ≠ nodePlace x s (node b) := fun e => by
      rw [hplace a ha, hplace b hb] at e
      exact Finset.disjoint_left.1 (H.disjoint_of_twin ha ht hab) (hu a ha) (e ▸ hu b hb)
    rcases ea : u a with ⟨p, β⟩ | ea' <;> rcases eb : u b with ⟨p', β'⟩ | eb'
    · obtain ⟨pa, h₁, -, ha₃, -⟩ := hinl a p β ha ea
      obtain ⟨pb, h₂, -, hb₃, -⟩ := hinl b p' β' hb eb
      obtain rfl : pa = pb := by rw [ha₃, hb₃, hm]
      refine ⟨pa, β, h₁, ?_⟩
      rw [h₁, h₂] at hne
      rw [h₂]
      cases β <;> cases β' <;> simp at hne ⊢
    · exact absurd (by
        rw [← collapseMark_nodePlace_inl (s := s) H.numbers hcount harc p β, ← ea, hum a ha, hm,
          ← hum b hb, eb, collapseMark_nodePlace_inr H.numbers hcount harc])
        (nodePlace_inl_ne_single (s := s) hcount p β (h.vertexLabel eb')).2
    · exact absurd (by
        rw [← collapseMark_nodePlace_inl (s := s) H.numbers hcount harc p' β', ← eb, hum b hb,
          ← hm, ← hum a ha, ea, collapseMark_nodePlace_inr H.numbers hcount harc])
        (nodePlace_inl_ne_single (s := s) hcount p' β' (h.vertexLabel ea')).2
    · refine absurd ?_ hne
      rw [hplace a ha, hplace b hb, ea, eb]
      show Pi.single _ 1 = Pi.single _ 1
      rw [← collapseMark_nodePlace_inr (s := s) H.numbers hcount harc ea', ← ea, hum a ha, hm,
        ← hum b hb, eb, collapseMark_nodePlace_inr H.numbers hcount harc]
  refine ⟨node, fun a ha => (hplace a ha).symm ▸ hu a ha, htwin, fun a b ht => ?_,
    fun a p β ha e hq => ?_⟩
  · by_cases hab : a = b
    · rw [hab]
    by_cases ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten
    · obtain ⟨p, β, h₁, h₂⟩ := htwin a b ha hab ht
      rw [h₁, h₂]
      rfl
    · have hb : ¬ (b : ℕ) ∈ (cutChains d x₀).2.flatten := fun hb =>
        ha (H.mem_flatten_of_twin hb ht.symm)
      simp only [node, if_neg ha, if_neg hb]
  · rcases ea : u a with ⟨p', β'⟩ | ea'
    · obtain ⟨pa, h₁, hbp, -, -⟩ := hinl a p' β' ha ea
      rw [h₁] at e
      simp only [Sum.inl.injEq, Prod.mk.injEq] at e
      obtain rfl := e.1
      exact hbp.2 (by rw [← hbp.1]; exact hq)
    · rw [hinr a ea' ha ea] at e
      simp at e

variable {node : Fin ((cutChains d x₀).1 + 1) → P.SplitNode} (hn : IsNodeChoice H s node)
include hn

omit hs hinj hC harc in
/-- The node of a label in a cell has its vertex in the tetrahedron. -/
theorem IsNodeChoice.vertex_mem {c : Σ t, Position x t} {a : Fin ((cutChains d x₀).1 + 1)}
    (ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten)
    (hc : IsFaceOf positionSides positionPoint (fun p => placeMap v p.1) c (chainFace d x₀ a)) :
    h.vertexLabel (P.nodeVertex (node a)) ∈ range (v c.1) := by
  classical
  obtain ⟨S, -, hS⟩ := hc
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hS.symm ▸ hn.place a ha : nodePlace x s (node a) ∈
    Retriangulate.faceSet positionSides positionPoint (fun p => placeMap v p.1) c S)
  by_contra hnot
  have h0 := nodePlace_vertex_pos (s := s) hcount (node a)
  rw [← hj, placeMap_apply_of_notMem _ _ fun b hb => hnot ⟨b, hb⟩] at h0
  exact lt_irrefl _ h0

omit hs hinj hC in
/-- **The collapse of a label has weight at the vertex of its node.** -/
theorem IsNodeChoice.collapse_pos {a : Fin ((cutChains d x₀).1 + 1)}
    (ha : (a : ℕ) ∈ (cutChains d x₀).2.flatten) :
    H.collapse (Pi.single a 1) (h.vertexLabel (P.nodeVertex (node a))) ≠ 0 := by
  classical
  obtain ⟨c, S, hS, hSa⟩ := H.exists_isFaceOf ha
  rw [H.collapse_single]
  set C := (chainFace d x₀ a).image (collapseMark H.numbers) with hCdef
  have hnonneg : ∀ z ∈ C, ∀ i, 0 ≤ z i := by
    intro z hz i
    rw [hCdef, ← hSa, image_collapseMark_faceSet H.numbers c] at hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
    exact (placeMap_mem_stdSimplex _ (mem_stdSimplex_of_mem_cutBody
      ⟨(isCornerModel_middle H.numbers.numbers c.2).corner_mem j,
        (isCornerModel_middle H.numbers.numbers c.2).form_corner_nonneg j⟩)).1 i
  have hmem : collapseMark H.numbers (nodePlace x s (node a)) ∈ C :=
    Finset.mem_image_of_mem _ (hn.place a ha)
  have hpos : 0 < collapseMark H.numbers (nodePlace x s (node a))
      (h.vertexLabel (P.nodeVertex (node a))) := by
    refine (hnonneg _ hmem _).lt_of_ne' ?_
    rcases node a with ⟨p, b⟩ | e
    · rw [collapseMark_nodePlace_inl H.numbers hcount harc]
      have := p.2.2
      have := hcount p.1
      exact (placeMap_dartPoint_ne_zero_iff (x := x) p.1 (by omega) (by omega) _).2 (Or.inl rfl)
    · rw [collapseMark_nodePlace_inr H.numbers hcount harc]
      simp [nodeVertex]
  rw [centreOf, Finset.sum_apply]
  refine (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun w => ((C.card : ℝ)⁻¹ • w)
    (h.vertexLabel (P.nodeVertex (node a)))) (fun w hw => ?_) hmem)).ne'
  · exact mul_pos (inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hmem⟩))) hpos
  · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hnonneg w hw _)

/-- **The nodes of a member are joined in its tetrahedron.** -/
theorem IsNodeChoice.exists_path {a b e : Fin ((cutChains d x₀).1 + 1)}
    (hab : listFace (cutChains d x₀) a b e) :
    ∃ t, (∀ u ∈ [a, b, e], h.vertexLabel (P.nodeVertex (node u)) ∈ range (v t)) ∧
      Relation.EqvGen (NodeStep s (range (v t))) (node a) (node b) := by
  classical
  obtain ⟨c, hc, -⟩ := H.exists_cell_of_listFace hab
  obtain ⟨m, hm, hma, hmb, hme⟩ := hab
  have hused : ∀ u ∈ [a, b, e], (u : ℕ) ∈ (cutChains d x₀).2.flatten := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨List.mem_flatten.2 ⟨m, hm, hma⟩, List.mem_flatten.2 ⟨m, hm, hmb⟩,
      List.mem_flatten.2 ⟨m, hm, hme⟩⟩
  have hnode : ∀ u ∈ [a, b, e], ∃ w : P.CutDart, cutCell x w = c ∧
      Relation.EqvGen (NodeStep s (range (v c.1))) (cutNode s w) (node u) := by
    intro u hu
    obtain ⟨S, -, hS⟩ := hc u hu
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hS.symm ▸ hn.place u (hused u hu) :
      nodePlace x s (node u) ∈
        Retriangulate.faceSet positionSides positionPoint (fun p => placeMap v p.1) c S)
    obtain ⟨w, hw, hwb⟩ := exists_cutDart_of_mark H.numbers hcount c j
    have ew : nodePlace x s (cutNode s w) = placeMap v c.1 (positionPoint c j) := by
      rw [nodePlace_cutNode, show cutTet w = c.1 from congrArg Sigma.fst hw, hwb]
    exact ⟨w, hw, eqvGen_of_nodePlace_eq H.numbers hcount hs hinj hC harc c.1 ew
      (hj.symm.trans ew.symm)⟩
  obtain ⟨wa, hwa, ha⟩ := hnode a (by simp)
  obtain ⟨wb, hwb, hb⟩ := hnode b (by simp)
  have hmid := eqvGen_of_cutCell_eq (s := s) hs H.numbers hcount harc (hwa.trans hwb.symm)
  rw [show cutTet wa = c.1 from congrArg Sigma.fst hwa] at hmid
  exact ⟨c.1, fun u hu => hn.vertex_mem H hcount (hused u hu) (hc u hu),
    .trans _ _ _ (.trans _ _ _ (.symm _ _ ha) hmid) hb⟩

/-- **The nodes of band labels of a member are on one side, joined along the surface.** -/
theorem IsNodeChoice.exists_surfacePath {a b : Fin ((cutChains d x₀).1 + 1)}
    (hab : listFace (cutChains d x₀) a a b)
    (ha : H.collapse (Pi.single a 1) ∈ placedBand v x {0})
    (hb : H.collapse (Pi.single b 1) ∈ placedBand v x {0}) :
    ∃ (t : Fin (tetraList d).length) (p q : Point P.count) (β : Bool),
      node a = .inl (p, β) ∧ node b = .inl (q, β) ∧
      Relation.EqvGen (PointStep (range (v t))) p q ∧
      h.vertexLabel (pointVertex p) ∈ range (v t) ∧
      h.vertexLabel (pointVertex q) ∈ range (v t) := by
  classical
  obtain ⟨m, hm, hma, -, hmb⟩ := hab
  obtain ⟨y, hy, hys⟩ := H.exists_weights hm (s := {a, b}) (by simp) (by simp [hma, hmb])
  obtain ⟨c, hc⟩ := H.numbers.isCellFamily.exists_cell_of_mem_chainSpace hy
  have hband : H.collapse y ∈ placedBand v x {0} :=
    (collapseMap_mem_disc_iff_forall H.numbers hy).2 fun u hu => by
      have h' := (hys u).1 hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at h'
      rcases h' with rfl | rfl
      exacts [ha, hb]
  obtain ⟨hl, -⟩ := H.numbers.isCellFamily.cellWeights_spec hy hc
  have hflag := (flagPoint_mem_cutBody H.numbers c hl).1
  obtain ⟨q, hq⟩ := (mem_placedBand_zero_iff H.numbers c hflag).1 (by
    rw [← collapseMap_eq H.numbers hc]; exact hband)
  have hside : ∀ u, y u ≠ 0 → (u : ℕ) ∈ (cutChains d x₀).2.flatten →
      ∃ p β, node u = .inl (p, β) ∧ h.vertexLabel (pointVertex p) ∈ range (v c.1) ∧
        ∃ pb : Point P.count, cutCell x (.beside pb : P.CutDart) = c ∧
          cutDartSide x (.beside pb : P.CutDart) = .inr q.1 ∧ β = s (P.arc pb) ∧
          Relation.EqvGen (PointStep (range (v c.1))) p (P.arc pb) := by
    intro u hu hflat
    obtain ⟨S, hS, hSu⟩ := hc u hu
    have hiS : Sum.inr q ∈ S := mem_face_of_zero H.numbers c hy hc hu hS hSu hq
    obtain ⟨j, hjS, hj⟩ := Finset.mem_image.1 (hSu.symm ▸ hn.place u hflat :
      nodePlace x s (node u) ∈
        Retriangulate.faceSet positionSides positionPoint (fun p => placeMap v p.1) c S)
    have hzero : cutForm (positionCuts c.2) (.inr q) (positionPoint c j) = 0 :=
      (cutForm_cutPoint j _).1 ((Finset.mem_filter.1 hjS).2 hiS)
    obtain ⟨w, hw, hwb⟩ := exists_cutDart_of_mark H.numbers hcount c j
    subst hw
    rw [← cutForm_fullCuts_side, ← hwb] at hzero
    obtain ⟨pb, hpc, hpb, hps⟩ := exists_beside_of_zero H.numbers hcount harc w hzero
    have ht : cutTet (.beside pb : P.CutDart) = cutTet w := congrArg Sigma.fst hpc
    have epl : nodePlace x s (node u) = nodePlace x s (.inl (P.arc pb, s (P.arc pb))) := by
      rw [show (Sum.inl (P.arc pb, s (P.arc pb)) : P.SplitNode) = cutNode s (.beside pb) from rfl,
        nodePlace_cutNode, ht, hpb, hwb]
      exact hj.symm
    have hvm := hn.vertex_mem H hcount hflat (hc u hu)
    rcases hnu : node u with ⟨p, β⟩ | e'
    · rw [hnu] at epl hj hvm
      obtain ⟨hβ, hS'⟩ := eq_side_of_nodePlace_eq H.numbers hcount hs hinj hC harc epl
      obtain ⟨m₁, m₂⟩ := ends_mem_range hcount hj.symm
      exact ⟨p, β, rfl, hvm, pb, hpc, hps, hβ, hS' _ m₁ m₂⟩
    · rw [hnu] at epl
      exact absurd epl.symm (nodePlace_inl_ne_single hcount _ _ _).1
  have hfa : (a : ℕ) ∈ (cutChains d x₀).2.flatten := List.mem_flatten.2 ⟨m, hm, hma⟩
  have hfb : (b : ℕ) ∈ (cutChains d x₀).2.flatten := List.mem_flatten.2 ⟨m, hm, hmb⟩
  obtain ⟨p, β, hp, hpm, pa, hca, hsa, rfl, hpa⟩ := hside a ((hys a).2 (by simp)) hfa
  obtain ⟨p', β', hp', hpm', pb, hcb, hsb, rfl, hpb⟩ := hside b ((hys b).2 (by simp)) hfb
  obtain ⟨es, hmid⟩ := eqvGen_beside (s := s) H.numbers hcount harc hs (hcb.trans hca.symm)
    (hsb.trans hsa.symm)
  rw [show cutTet (.beside pa : P.CutDart) = c.1 from congrArg Sigma.fst hca] at hmid
  exact ⟨c.1, p, p', s (P.arc pa), hp, by rw [hp', es],
    .trans _ _ _ (.trans _ _ _ hpa hmid) (.symm _ _ hpb), hpm, hpm'⟩

end Choice

end LowDimensionalTopology.Tower
