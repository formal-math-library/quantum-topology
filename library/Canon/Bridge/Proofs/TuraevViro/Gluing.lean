/-
Triangulations by glued tetrahedra in the two parts of the library: the gluing, its simplices and its space.
-/
import Canon.TuraevViro.GluedTetrahedra
import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation

/-!
# Glued tetrahedra in the two parts of the library

`TuraevViro.GluedTetrahedra` lists the two sides of every face in an order, with one gluing map
for each face; `Canon.TetrahedralGluing` gives every side its partner and a map to it.  A
triangulation of the first kind gives a gluing of the second kind with the same tetrahedra, and
then the glued spaces, edges, faces and vertices that are not ideal correspond.

## Main definitions

* `TuraevViro.GluedTetrahedra.toOtherGluing`: the gluing.
* `TuraevViro.GluedTetrahedra.otherSpaceHomeomorph`: the homeomorphism of the glued spaces.
* `TuraevViro.GluedTetrahedra.otherEdgeEquiv`, `otherFaceEquiv`, `otherVertexEquiv`: the
  bijections of edges, faces and vertices that are not ideal.
-/

noncomputable section

open Function

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The map of the vertices from one side of a face to the other side. -/
def sideMap : T.Face × Bool → Equiv.Perm (Fin 4)
  | (f, false) => T.perm f
  | (f, true) => (T.perm f).symm

/-- The map out of a side takes its opposite vertex to that of the other side. -/
theorem sideMap_apex (z : T.Face × Bool) :
    T.sideMap z (T.side z).2 = (T.side (z.1, !z.2)).2 := by
  obtain ⟨f, _ | _⟩ := z
  · exact T.perm_apex f
  · rw [sideMap, Equiv.symm_apply_eq]
    exact (T.perm_apex f).symm

/-- Corners matched by a gluing are ideal together, in either direction. -/
theorem ideal_sideMap (z : T.Face × Bool) (v : Fin 4) (hv : v ≠ (T.side z).2) :
    T.ideal (T.side z).1 v ↔ T.ideal (T.side (z.1, !z.2)).1 (T.sideMap z v) := by
  obtain ⟨f, _ | _⟩ := z
  · exact (T.ideal_perm f v hv).symm
  · have hne : (T.perm f).symm v ≠ (T.side (f, false)).2 := by
      rw [ne_eq, Equiv.symm_apply_eq, T.perm_apex f]
      exact hv
    simpa [sideMap] using T.ideal_perm f _ hne

/-- The gluing of the other part of the library with the same tetrahedra, gluings and ideal corners. -/
@[reducible]
def toOtherGluing : Canon.TetrahedralGluing where
  Tetrahedron := T.Tet
  fintype := T.fintypeTet
  partner p := T.side ((T.side.symm p).1, !(T.side.symm p).2)
  vertexMap p := T.sideMap (T.side.symm p)
  partner_partner p := by simp
  partner_ne p h := by
    have h' := congrArg Prod.snd (T.side.symm_apply_eq.2 h.symm)
    simp at h'
  vertexMap_opposite p := by simpa using T.sideMap_apex (T.side.symm p)
  vertexMap_partner p := by
    rcases h : T.side.symm p with ⟨f, _ | _⟩ <;> simp [sideMap]
  IsIdealCorner := T.ideal
  isIdealCorner_glue p v hv := by
    have h := T.ideal_sideMap (T.side.symm p) v (by simpa using hv)
    simpa using h

/-- The partner of a side of a face is the other side of the face. -/
theorem toOtherGluing_partner_side (z : T.Face × Bool) :
    T.toOtherGluing.partner (T.side z) = T.side (z.1, !z.2) := by
  show T.side ((T.side.symm (T.side z)).1, !(T.side.symm (T.side z)).2) = _
  rw [Equiv.symm_apply_apply]

/-- The map out of a side of a face is its gluing map, or the inverse of it. -/
theorem toOtherGluing_vertexMap_side (z : T.Face × Bool) :
    T.toOtherGluing.vertexMap (T.side z) = T.sideMap z := by
  show T.sideMap (T.side.symm (T.side z)) = _
  rw [Equiv.symm_apply_apply]

/-- The truncated tetrahedra of the two models. -/
def otherPieces :
    (Σ t : T.Tet, truncatedTetrahedron (T.ideal t)) ≃ₜ T.toOtherGluing.TruncatedPieces where
  toFun p := ⟨⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩, p.2.2.2⟩
  invFun q := ⟨q.1.1, ⟨q.1.2.1, q.1.2.2, q.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_sigma fun t => ?_) _
    exact (continuous_sigmaMk (σ := fun _ : T.Tet => stdSimplex ℝ (Fin 4)) (i := t)).comp
      (continuous_subtype_val.subtype_mk _)
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨t, x⟩, hx⟩
    let j : {x : stdSimplex ℝ (Fin 4) // T.toOtherGluing.IsUntruncated t x.1} →
        T.toOtherGluing.TruncatedPieces := fun y => ⟨⟨t, y.1⟩, y.2⟩
    have hj : Topology.IsOpenEmbedding j := by
      refine ⟨?_, ?_⟩
      · refine .of_comp (Continuous.subtype_mk ((continuous_sigmaMk
          (σ := fun _ : T.Tet => stdSimplex ℝ (Fin 4)) (i := t)).comp continuous_subtype_val) _)
          continuous_subtype_val ?_
        exact (Topology.IsEmbedding.sigmaMk (σ := fun _ : T.Tet => stdSimplex ℝ (Fin 4))).comp
          Topology.IsEmbedding.subtypeVal
      · have : Set.range j = Subtype.val ⁻¹' (Set.range (Sigma.mk t)) := by
          ext ⟨⟨s, y⟩, hy⟩
          constructor
          · rintro ⟨z, hz⟩
            exact ⟨z.1, congrArg Subtype.val hz⟩
          · rintro ⟨z, hz⟩
            obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hz
            obtain rfl := eq_of_heq h
            exact ⟨⟨z, hy⟩, rfl⟩
        rw [this]
        exact isOpen_range_sigmaMk.preimage continuous_subtype_val
    refine (hj.continuousAt_iff (x := ⟨x, hx⟩)).1 (Continuous.continuousAt ?_)
    have hc : Continuous fun y : {x : stdSimplex ℝ (Fin 4) //
        T.toOtherGluing.IsUntruncated t x.1} =>
          (⟨y.1.1, y.1.2, y.2⟩ : truncatedTetrahedron (T.ideal t)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (continuous_sigmaMk (σ := fun s : T.Tet => truncatedTetrahedron (T.ideal s))
      (i := t)).comp hc

/-- A gluing step of points is a gluing step of the other model. -/
theorem pointRel_of_glueStep {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : GlueStep T.side T.perm T.ideal p q) :
    T.toOtherGluing.PointRel (T.otherPieces p) (T.otherPieces q) := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  have hp : (p.1, (T.side (f, false)).2) = T.side (f, false) := Prod.ext h1 rfl
  refine ⟨(T.side (f, false)).2, h2, ?_, fun v => ?_⟩
  · show q.1 = (T.toOtherGluing.partner (p.1, _)).1
    rw [hp, toOtherGluing_partner_side]
    exact h3
  · show (q.2 : Fin 4 → ℝ) (T.toOtherGluing.vertexMap (p.1, _) v) = (p.2 : Fin 4 → ℝ) v
    rw [hp, toOtherGluing_vertexMap_side, h4]
    simp [sideMap]

/-- A gluing step of the other model is one of ours, or the reverse of one. -/
theorem glueStep_of_pointRel {p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t)}
    (h : T.toOtherGluing.PointRel (T.otherPieces p) (T.otherPieces q)) :
    GlueStep T.side T.perm T.ideal p q ∨ GlueStep T.side T.perm T.ideal q p := by
  obtain ⟨i, h2, h3, h4⟩ := h
  change (p.2 : Fin 4 → ℝ) i = 0 at h2
  change q.1 = (T.toOtherGluing.partner (p.1, i)).1 at h3
  change ∀ v, (q.2 : Fin 4 → ℝ) (T.toOtherGluing.vertexMap (p.1, i) v) = (p.2 : Fin 4 → ℝ) v at h4
  obtain ⟨⟨f, b⟩, hz⟩ := T.side.surjective (p.1, i)
  rw [← hz, toOtherGluing_partner_side] at h3
  simp only [← hz, Equiv.symm_apply_apply] at h4
  have hp1 : p.1 = (T.side (f, b)).1 := (congrArg Prod.fst hz).symm
  have hi : i = (T.side (f, b)).2 := (congrArg Prod.snd hz).symm
  cases b with
  | false =>
    refine Or.inl ⟨f, hp1, hi ▸ h2, h3, funext fun v => ?_⟩
    simpa [sideMap] using h4 ((T.perm f).symm v)
  | true =>
    have h4' : ∀ v, (q.2 : Fin 4 → ℝ) ((T.perm f).symm v) = (p.2 : Fin 4 → ℝ) v := h4
    refine Or.inr ⟨f, h3, ?_, hp1, funext fun v => ?_⟩
    · have := h4' (T.side (f, true)).2
      rw [show (T.perm f).symm (T.side (f, true)).2 = (T.side (f, false)).2 from
        (T.perm f).symm_apply_eq.2 (T.perm_apex f).symm] at this
      rw [this, ← hi, h2]
    · exact (h4' v).symm

/-- The homeomorphism of the glued spaces of the two models. -/
def otherSpaceHomeomorph : GluedSpace T.side T.perm T.ideal ≃ₜ T.toOtherGluing.GluedSpace where
  toFun := Quot.lift (fun p => Quot.mk _ (T.otherPieces p))
    fun p q h => Quot.sound (T.pointRel_of_glueStep h)
  invFun := Quot.lift (fun p => Quot.mk _ (T.otherPieces.symm p)) fun p q h => by
    obtain ⟨p, rfl⟩ := T.otherPieces.surjective p
    obtain ⟨q, rfl⟩ := T.otherPieces.surjective q
    simp only [Homeomorph.symm_apply_apply]
    rcases T.glueStep_of_pointRel h with h | h
    · exact Quot.sound h
    · exact (Quot.sound h).symm
  left_inv x := by induction x using Quot.ind with | mk p => rfl
  right_inv x := by induction x using Quot.ind with | mk p => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp T.otherPieces.continuous)
  continuous_invFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp T.otherPieces.symm.continuous)

/-- The edges of one tetrahedron in the two models. -/
def localEdgeEquiv : Canon.TetrahedralGluing.LocalEdge ≃ TetEdge :=
  Equiv.ofBijective (fun z => ⟨z.1.toFinset, Sym2.card_toFinset_of_not_isDiag z.1 z.2⟩) <| by
    constructor
    · intro z w h
      exact Subtype.ext (Sym2.ext fun v => by
        rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset]
        exact iff_of_eq (congrArg (v ∈ ·) (congrArg Subtype.val h)))
    · intro s
      obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.2
      exact ⟨⟨s(a, b), by simpa using hab⟩, Subtype.ext (by simp [hs, Sym2.toFinset_mk_eq])⟩

/-- A local edge as the set of its vertices. -/
theorem coe_localEdgeEquiv (z : Canon.TetrahedralGluing.LocalEdge) :
    (localEdgeEquiv z : Finset (Fin 4)) = z.1.toFinset :=
  rfl

/-- An edge step of ours is an edge step of the other gluing. -/
theorem edgeRel_of_edgeStep {x y : T.Tet × TetEdge} (h : T.EdgeStep x y) :
    T.toOtherGluing.EdgeRel (x.1, localEdgeEquiv.symm x.2) (y.1, localEdgeEquiv.symm y.2) := by
  obtain ⟨t, z, rfl⟩ : ∃ t z, x = (t, localEdgeEquiv z) := ⟨x.1, localEdgeEquiv.symm x.2, by simp⟩
  obtain ⟨t', z', rfl⟩ : ∃ t z, y = (t, localEdgeEquiv z) :=
    ⟨y.1, localEdgeEquiv.symm y.2, by simp⟩
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  simp only [coe_localEdgeEquiv] at h1 h2 h3 h4
  simp only [Equiv.symm_apply_apply]
  have hp : (t, (T.side (f, false)).2) = T.side (f, false) := Prod.ext h1 rfl
  refine ⟨(T.side (f, false)).2, by simpa using h2, ?_, ?_⟩
  · show t' = (T.toOtherGluing.partner (t, _)).1
    rw [hp, toOtherGluing_partner_side]
    exact h3
  · show z'.1 = Sym2.map (T.toOtherGluing.vertexMap (t, _)) z.1
    rw [hp, toOtherGluing_vertexMap_side]
    refine Sym2.ext fun v => ?_
    rw [← Sym2.mem_toFinset, h4]
    simp [sideMap, Sym2.mem_map]

/-- An edge step of the other gluing is one of ours, or the reverse of one. -/
theorem edgeStep_of_edgeRel {x y : T.Tet × Canon.TetrahedralGluing.LocalEdge}
    (h : T.toOtherGluing.EdgeRel x y) :
    T.EdgeStep (x.1, localEdgeEquiv x.2) (y.1, localEdgeEquiv y.2) ∨
      T.EdgeStep (y.1, localEdgeEquiv y.2) (x.1, localEdgeEquiv x.2) := by
  obtain ⟨t, z⟩ := x
  obtain ⟨t', z'⟩ := y
  obtain ⟨i, h2, h3, h4⟩ := h
  obtain ⟨⟨f, b⟩, hz⟩ := T.side.surjective (t, i)
  rw [← hz, toOtherGluing_partner_side] at h3
  rw [← hz, toOtherGluing_vertexMap_side] at h4
  have ht : t = (T.side (f, b)).1 := (congrArg Prod.fst hz).symm
  obtain rfl : i = (T.side (f, b)).2 := (congrArg Prod.snd hz).symm
  change z'.1 = Sym2.map _ z.1 at h4
  change _ ∉ z.1 at h2
  change t' = _ at h3
  cases b with
  | false =>
    refine Or.inl ⟨f, ht, by simpa [coe_localEdgeEquiv] using h2, h3, ?_⟩
    ext v
    simp [coe_localEdgeEquiv, h4, sideMap, Sym2.mem_map]
  | true =>
    refine Or.inr ⟨f, h3, ?_, ht, ?_⟩
    · simp only [coe_localEdgeEquiv, Sym2.mem_toFinset, h4, sideMap, Sym2.mem_map, not_exists,
        not_and]
      intro v hv hv'
      rw [Equiv.symm_apply_eq, T.perm_apex f] at hv'
      exact h2 (hv' ▸ hv)
    · ext v
      simp [coe_localEdgeEquiv, h4, sideMap, Sym2.mem_map]

/-- The bijection of the edges of the two models. -/
def otherEdgeEquiv : T.Edge ≃ T.toOtherGluing.Edge where
  toFun := Quot.map (fun x => (x.1, localEdgeEquiv.symm x.2)) fun _ _ h => T.edgeRel_of_edgeStep h
  invFun := Quot.lift (fun x => Quot.mk _ (x.1, localEdgeEquiv x.2)) fun x y h =>
    (T.edgeStep_of_edgeRel h).elim (fun h => Quot.sound h) fun h => (Quot.sound h).symm
  left_inv x := by
    induction x using Quot.ind with
    | mk a => exact congrArg (Quot.mk _) (Prod.ext rfl (localEdgeEquiv.apply_symm_apply a.2))
  right_inv x := by
    induction x using Quot.ind with
    | mk a => exact congrArg (Quot.mk _) (Prod.ext rfl (localEdgeEquiv.symm_apply_apply a.2))

/-- The bijection of edges on the edge of a tetrahedron through two vertices. -/
theorem otherEdgeEquiv_edge (t : T.Tet) (a b : Fin 4) (h : a ≠ b) :
    T.otherEdgeEquiv (T.edge t ⟨{a, b}, Finset.card_pair h⟩) = T.toOtherGluing.edge t a b h := by
  refine congrArg (Quot.mk _) (Prod.ext rfl ?_)
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (by simp [coe_localEdgeEquiv, Sym2.toFinset_mk_eq])

/-- The bijection of the faces: a face goes to the class of its first side. -/
def otherFaceEquiv : T.Face ≃ T.toOtherGluing.Face :=
  Equiv.ofBijective (fun f => T.toOtherGluing.face (T.side (f, false))) <| by
    constructor
    · intro f g h
      rw [T.toOtherGluing.face_eq_iff, toOtherGluing_partner_side] at h
      rcases h with h | h
      · exact ((Prod.ext_iff.1 (T.side.injective h)).1).symm
      · exact ((Prod.ext_iff.1 (T.side.injective h)).1).symm
    · intro F
      induction F using Quot.ind with
      | mk p =>
        obtain ⟨⟨f, _ | _⟩, rfl⟩ := T.side.surjective p
        · exact ⟨f, rfl⟩
        · refine ⟨f, Quot.sound ?_⟩
          exact (T.toOtherGluing_partner_side (f, false)).symm

/-- A vertex step of ours is one of the other gluing. -/
theorem vertexRel_of_vertexStep {x y : T.Tet × Fin 4} (h : T.VertexStep x y) :
    T.toOtherGluing.VertexRel x y := by
  obtain ⟨f, h1, h2, h3⟩ := h
  have hp : (x.1, (T.side (f, false)).2) = T.side (f, false) := Prod.ext h1 rfl
  refine ⟨(T.side (f, false)).2, h2.symm, ?_⟩
  rw [hp, toOtherGluing_partner_side, toOtherGluing_vertexMap_side]
  exact h3

/-- A vertex step of the other gluing is one of ours, or the reverse of one. -/
theorem vertexStep_of_vertexRel {x y : T.Tet × Fin 4} (h : T.toOtherGluing.VertexRel x y) :
    T.VertexStep x y ∨ T.VertexStep y x := by
  obtain ⟨t, v⟩ := x
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨⟨f, b⟩, hz⟩ := T.side.surjective (t, i)
  rw [← hz, toOtherGluing_partner_side, toOtherGluing_vertexMap_side]
  have ht : t = (T.side (f, b)).1 := (congrArg Prod.fst hz).symm
  obtain rfl : i = (T.side (f, b)).2 := (congrArg Prod.snd hz).symm
  cases b with
  | false => exact Or.inl ⟨f, ht, hi.symm, rfl⟩
  | true =>
    refine Or.inr ⟨f, rfl, ?_, ?_⟩
    · show (T.perm f).symm v ≠ _
      rw [ne_eq, Equiv.symm_apply_eq, T.perm_apex f]
      exact hi.symm
    · simp [sideMap, ht]

/-- The bijection of the vertices that are not ideal. -/
def otherVertexEquiv : T.Vertex ≃ T.toOtherGluing.InteriorVertex :=
  Equiv.ofBijective (Quot.lift
    (fun x => ⟨T.toOtherGluing.vertex x.1.1 x.1.2, fun hx =>
      x.2 ((T.toOtherGluing.isIdeal_vertex_iff _ _).1 hx)⟩)
    fun _ _ h => Subtype.ext (Quot.sound (T.vertexRel_of_vertexStep h))) <| by
    refine ⟨?_, ?_⟩
    · intro a b h
      induction a using Quot.ind with | mk x => ?_
      induction b using Quot.ind with | mk y => ?_
      have key : ∀ u w, Relation.EqvGen T.toOtherGluing.VertexRel u w →
          (T.ideal u.1 u.2 ↔ T.ideal w.1 w.2) ∧ ∀ hu hw,
          (Quot.mk _ ⟨u, hu⟩ : T.Vertex) = Quot.mk _ ⟨w, hw⟩ := by
        intro u w huw
        induction huw with
        | rel u w huw =>
          refine ⟨?_, fun hu hw => ?_⟩
          · obtain ⟨i, hi, rfl⟩ := huw
            exact T.toOtherGluing.isIdealCorner_glue (u.1, i) u.2 (Ne.symm hi)
          · rcases T.vertexStep_of_vertexRel huw with h | h
            · exact Quot.sound (r := fun x y : {x : T.Tet × Fin 4 // ¬ T.ideal x.1 x.2} =>
                T.VertexStep x.1 y.1) (a := ⟨u, hu⟩) (b := ⟨_, hw⟩) h
            · exact (Quot.sound (r := fun x y : {x : T.Tet × Fin 4 // ¬ T.ideal x.1 x.2} =>
                T.VertexStep x.1 y.1) (a := ⟨_, hw⟩) (b := ⟨u, hu⟩) h).symm
        | refl u => exact ⟨Iff.rfl, fun _ _ => rfl⟩
        | symm u w _ ih => exact ⟨ih.1.symm, fun hu hw => (ih.2 hw hu).symm⟩
        | trans u w z _ _ ih ih' =>
          exact ⟨ih.1.trans ih'.1, fun hu hz =>
            (ih.2 hu fun hw => hu (ih.1.2 hw)).trans (ih'.2 _ hz)⟩
      exact (key x.1 y.1 (Quot.eqvGen_exact (congrArg Subtype.val h))).2 x.2 y.2
    · rintro ⟨v, hv⟩
      induction v using Quot.ind with
      | mk u => exact ⟨Quot.mk _ ⟨u, fun h => hv ⟨u.1, u.2, rfl, h⟩⟩, rfl⟩

end TuraevViro.GluedTetrahedra

end
