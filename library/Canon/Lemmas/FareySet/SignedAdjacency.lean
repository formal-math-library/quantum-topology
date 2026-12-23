/-
Signed adjacency matrices and mutations of ideal triangulations on a Farey set.
-/
import Canon.Lemmas.FareySet.FlipInnerEdge
import Canon.Lemmas.FareySet.FlipSurface
import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.Surface.DartPattern.FlipSide
import Canon.Lemmas.Surface.SignedAdjacency.Invariant

/-!
# Signed adjacency matrices on a Farey set

An ideal triangulation on a Farey set lies over a labelling of the sides of finitely many
triangles, unique up to a bijection of the sides commuting with the rotation of the triangles.
So it has one signed count, and diagonal exchanges act on it by mutation: this is Proposition 4.8
of Fomin, Shapiro and Thurston read in the universal cover, with their Proposition 4.10 as the
consequence of the connectedness of diagonal exchanges.

* `FareySet.IdealTriangulation.LiesOver`, `exists_liesOver`, `LiesOver.exists_sideEquiv`,
  `LiesOver.signedCount_eq`.
* `FareySet.IdealTriangulation.LiesOver.isInnerEdge_iff`, `LiesOver.exists_isFlip_iff`: an edge
  can be exchanged exactly when it is an arc which is not folded.
* `FareySet.IdealTriangulation.LiesOver.signedCount_isFlip`: a diagonal exchange is a mutation.
* `FareySet.IdealTriangulation.LiesOver.reflTransGen_mutation`,
  `LiesOver.sameExchangeType`: any two triangulations of one Farey set have the same exchange
  type.
-/

namespace FareySet

namespace IdealTriangulation

variable {C G ι F F' : Type*} [Group G] [CircularOrder C] [MulAction G C]

/-- The lifted triangulation with the pairs `label` lies over the labelling `side` of the sides of
triangles: the corners of the lifted faces, modulo the group, are the sides. -/
def LiesOver (G : Type*) [Group G] [MulAction G C] (label : Sym2 C → Option ι)
    (side : F → Fin 3 → ι) : Prop :=
  ∃ π : C × C × C → F × Fin 3,
    (∀ v x y : C, IsCorner label v x y →
      label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2)) ∧
    (∀ v x y : C, IsCorner label v x y →
      π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)) ∧
    (∀ c : F × Fin 3, ∃ v x y : C, IsCorner label v x y ∧ π (v, x, y) = c) ∧
    ∀ v x y v' x' y' : C, IsCorner label v x y → IsCorner label v' x' y' →
      (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))

variable {label : Sym2 C → Option ι} {side : F → Fin 3 → ι} {side' : F' → Fin 3 → ι}

/-- Two labellings under one lift match by a bijection of sides that commutes with rotation. -/
theorem LiesOver.exists_sideEquiv (h : LiesOver G label side) (h' : LiesOver G label side') :
    ∃ ε : F × Fin 3 ≃ F' × Fin 3, (∀ c, ε (c.1, c.2 + 1) = ((ε c).1, (ε c).2 + 1)) ∧
      ∀ c, side' (ε c).1 (ε c).2 = side c.1 c.2 := by
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  obtain ⟨π', h1', h2', h3', h4'⟩ := h'
  choose v x y hc hπ using h3
  choose v' x' y' hc' hπ' using h3'
  let e : F × Fin 3 → F' × Fin 3 := fun c => π' (v c, x c, y c)
  have he : ∀ a b d, IsCorner label a b d → e (π (a, b, d)) = π' (a, b, d) := fun a b d hab =>
    (h4' _ _ _ _ _ _ (hc _) hab).2 ((h4 _ _ _ _ _ _ (hc _) hab).1 (hπ _))
  have hinj : Function.Injective e := fun c c' hcc => by
    rw [← hπ c, ← hπ c']
    exact (h4 _ _ _ _ _ _ (hc c) (hc c')).2 ((h4' _ _ _ _ _ _ (hc c) (hc c')).1 hcc)
  have hsurj : Function.Surjective e := fun c =>
    ⟨π (v' c, x' c, y' c), (he _ _ _ (hc' c)).trans (hπ' c)⟩
  refine ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, fun c => ?_, fun c => ?_⟩
  · have hrot : (c.1, c.2 + 1) = π (x c, y c, v c) := by rw [h2 _ _ _ (hc c), hπ]
    show e (c.1, c.2 + 1) = _
    rw [hrot, he _ _ _ (IsCorner.rotate (hc c)), h2' _ _ _ (hc c)]
    rfl
  · show side' (e c).1 (e c).2 = side c.1 c.2
    have a := h1 _ _ _ (hc c)
    rw [hπ] at a
    exact Option.some_injective _ ((h1' _ _ _ (hc c)).symm.trans a)

/-- Two labellings under one lift have the same signed count. -/
theorem LiesOver.signedCount_eq [Fintype F] [Fintype F'] [DecidableEq ι]
    (h : LiesOver G label side) (h' : LiesOver G label side') :
    Surface.signedCount side' = Surface.signedCount side := by
  obtain ⟨ε, hrot, hside⟩ := h.exists_sideEquiv h'
  exact Surface.signedCount_eq_of_sideEquiv ε hrot hside

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- Every ideal triangulation on a Farey set lies over the labelling of an ideal triangulation
of the surface. -/
theorem exists_liesOver (T : IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι), LiesOver G T.label T₀.side := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := T.exists_surface
  exact ⟨n, T₀, π, h1, h2, h3, h4⟩

variable {T T' : IdealTriangulation G p cusp ι}

/-- An edge is a glued side exactly when it is an inner edge. -/
theorem LiesOver.isInnerEdge_iff (h : LiesOver G T.label side) (i : ι) :
    T.IsInnerEdge i ↔ ¬ ∃! c : F × Fin 3, side c.1 c.2 = i := by
  have := T.isFareyAction
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  constructor
  · rintro hi ⟨c, -, huniq⟩
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b =>
      have hba : T.label s(b, a) = some i := by rw [Sym2.eq_swap]; exact hs
      have hab : T.IsEdge s(a, b) := T.isEdge_of_label_eq_some hs
      obtain ⟨d, hd⟩ := hi a b hs
      obtain ⟨d', hd'⟩ := hi b a hba
      obtain ⟨z, hz, hz1, hz2⟩ := T.exists_face hab hd
      obtain ⟨z', hz', hz1', hz2'⟩ := T.exists_face (T.isEdge_comm.mp hab) hd'
      -- the corners at `b` and at `a` whose first sides are the lift
      have c₁ : IsCorner T.label b a z := ⟨sbtw_cyclic_right hz, T.isEdge_comm.mp hab, hz1, hz2⟩
      have c₂ : IsCorner T.label a b z' := ⟨sbtw_cyclic_right hz', hab, hz1', hz2'⟩
      have e1 := h1 _ _ _ c₁
      have e2 := h1 _ _ _ c₂
      rw [hba] at e1
      rw [hs] at e2
      have u1 := huniq (π (b, a, z)) (Option.some_injective _ e1).symm
      have u2 := huniq (π (a, b, z')) (Option.some_injective _ e2).symm
      obtain ⟨g, hg⟩ := (h4 _ _ _ _ _ _ c₁ c₂).1 (u1.trans u2.symm)
      have g1 : g • b = a := congrArg Prod.fst hg
      have g2 : g • a = b := congrArg (fun q => q.2.1) hg
      have := eq_of_smul_eq_of_smul_eq g1 g2
      subst this
      exact sbtw_irrefl_left_right hd
  · intro hn a b hab
    by_contra hno
    apply hn
    have hba : T.label s(b, a) = some i := by rw [Sym2.eq_swap]; exact hab
    have key : ∀ v x y, IsCorner T.label v x y → T.label s(v, x) = some i →
        ∃ y', IsCorner T.label a b y' ∧ π (v, x, y) = π (a, b, y') := by
      intro v x y hc hvx
      obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i hvx hab
      rw [Sym2.map_mk, Sym2.eq_iff] at hg
      have hc' : IsCorner T.label (g • v) (g • x) (g • y) :=
        (isCorner_smul_iff (fun g x y => T.label_smul_mk g x y) g).2 hc
      rcases hg with ⟨ga, gb⟩ | ⟨gb, ga⟩
      · rw [ga, gb] at hc'
        exact ⟨g • y, hc', (h4 _ _ _ _ _ _ hc hc').2 ⟨g, Prod.ext ga (Prod.ext gb rfl)⟩⟩
      · rw [ga, gb] at hc'
        exact absurd ⟨g • y, sbtw_cyclic_left hc'.1⟩ hno
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    obtain ⟨n, T₀, π₀, g1, -, g3, -⟩ := T.exists_surface
    obtain ⟨f, k, hfk⟩ := T₀.side_surjective i
    obtain ⟨v, x, y, hc, hπ⟩ := g3 (f, k)
    have hvx : T.label s(v, x) = some i := by
      have := g1 _ _ _ hc
      rw [hπ] at this
      simpa [hfk] using this
    refine ⟨π (v, x, y), (Option.some_injective _ ((h1 _ _ _ hc).symm.trans hvx)), ?_⟩
    intro c hcside
    obtain ⟨v', x', y', hc', rfl⟩ := h3 c
    have hvx' : T.label s(v', x') = some i := by rw [h1 _ _ _ hc', hcside]
    obtain ⟨z, hz, hze⟩ := key v x y hc hvx
    obtain ⟨z', hz', hze'⟩ := key v' x' y' hc' hvx'
    have : z = z' := T.face_unique (sbtw_cyclic_left hz.1) (sbtw_cyclic_left hz'.1)
      hz.2.2.1 hz.2.2.2 hz'.2.2.1 hz'.2.2.2
    rw [hze, hze', this]

/-- There is a corner between an edge and itself exactly when two consecutive sides of a
triangle lie on it. -/
theorem LiesOver.cornerCount_self_eq_zero_iff (h : LiesOver G T.label side) (i : ι) :
    T.cornerCount i i = 0 ↔ ∀ f k, side f k = i → side f (k + 1) ≠ i := by
  obtain ⟨π, h1, h2, h3, -⟩ := h
  constructor
  · intro h0 f k hk hk'
    obtain ⟨v, x, y, hc, hπ⟩ := h3 (f, k)
    have a := h1 _ _ _ hc
    have b := h1 _ _ _ (IsCorner.rotate hc)
    rw [h2 _ _ _ hc, hπ] at b
    rw [hπ] at a
    simp only [hk, hk'] at a b
    have hmem : (x, y, v) ∈ T.cornerSet i i :=
      ⟨(IsCorner.rotate hc).1, b, by rw [Sym2.eq_swap]; exact a, hc.2.2.2⟩
    rw [T.cornerSet_self_eq_empty h0] at hmem
    exact hmem
  · intro hno
    have hempty : T.cornerSet i i = ∅ := by
      ext ⟨v, x, y⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨q1, q2, q3, q4⟩
      have hc : IsCorner T.label y v x :=
        ⟨sbtw_cyclic_right q1, by rw [Sym2.eq_swap, q3]; rfl, by rw [q2]; rfl, q4⟩
      have a := h1 _ _ _ hc
      have b := h1 _ _ _ (IsCorner.rotate hc)
      rw [h2 _ _ _ hc, q2] at b
      rw [Sym2.eq_swap, q3] at a
      exact hno _ _ (Option.some_injective _ a).symm (Option.some_injective _ b).symm
    rw [cornerCount, hempty, Set.image_empty, Set.ncard_empty]

/-- An edge can be exchanged exactly when it is glued and is not folded in a triangle. -/
theorem LiesOver.exists_isFlip_iff (h : LiesOver G T.label side) (i : ι) :
    (∃ T' : IdealTriangulation G p cusp ι, T.IsFlip T' i) ↔
      (¬ ∃! c : F × Fin 3, side c.1 c.2 = i) ∧ ∀ f k, side f k = i → side f (k + 1) ≠ i := by
  rw [IdealTriangulation.exists_isFlip_iff, h.isInnerEdge_iff, h.cornerCount_self_eq_zero_iff]

/-- A diagonal exchange does not change which edges are glued. -/
theorem LiesOver.existsUnique_iff_of_isFlip {i : ι} (hf : T.IsFlip T' i)
    (h : LiesOver G T.label side) (h' : LiesOver G T'.label side') (j : ι) :
    (∃! c : F' × Fin 3, side' c.1 c.2 = j) ↔ ∃! c : F × Fin 3, side c.1 c.2 = j := by
  classical
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := T.exists_surface
  obtain ⟨T₀', π', f₁, f₂, k₁, k₂, -, -, hex, c1, c2, c3, c4⟩ :=
    hf.exists_corner_map T₀ π h1 h2 h3 h4
  obtain ⟨ε, -, hε⟩ := h.exists_sideEquiv (side' := T₀.side) ⟨π, h1, h2, h3, h4⟩
  obtain ⟨ε', -, hε'⟩ := h'.exists_sideEquiv (side' := T₀'.side) ⟨π', c1, c2, c3, c4⟩
  rw [Surface.existsUnique_iff_of_sideEquiv ε' hε', Surface.existsUnique_iff_of_sideEquiv ε hε,
    hex.2.2.1]
  exact Surface.DartPattern.existsUnique_flipSide_iff T₀.side f₁ f₂ k₁ k₂ j

variable [Fintype F] [Fintype F'] [DecidableEq ι]

/-- **A diagonal exchange is a mutation** of the signed count. -/
theorem LiesOver.signedCount_isFlip {i : ι} (hf : T.IsFlip T' i)
    (h : LiesOver G T.label side) (h' : LiesOver G T'.label side') :
    Surface.signedCount side' = Cluster.matrixMutation id (Surface.signedCount side) i := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4, -⟩ := T.exists_surface
  obtain ⟨T₀', π', f₁, f₂, k₁, k₂, hne, hi, hex, c1, c2, c3, c4⟩ :=
    hf.exists_corner_map T₀ π h1 h2 h3 h4
  rw [← h.signedCount_eq (side' := T₀.side) ⟨π, h1, h2, h3, h4⟩,
    ← h'.signedCount_eq (side' := T₀'.side) ⟨π', c1, c2, c3, c4⟩, hex.2.2.1, ← hi]
  exact Surface.signedCount_flipSide T₀.side_le_two hne hex.2.1

/-- **Any two triangulations of one Farey set are joined by mutations at inner edges**, after a
renaming of the edges. -/
theorem LiesOver.reflTransGen_mutation {T₁ : IdealTriangulation G p cusp ι}
    (h : LiesOver G T.label side) (h' : LiesOver G T₁.label side') :
    ∃ α : Equiv.Perm ι, (∀ i, T₁.IsInnerEdge (α i) ↔ T.IsInnerEdge i) ∧
      Relation.ReflTransGen (fun X Y : Matrix ι ι ℤ =>
          ∃ i, T.IsInnerEdge i ∧ Y = Cluster.matrixMutation id X i)
        (Surface.signedCount side) ((Surface.signedCount side').submatrix α α) := by
  have := T.isFareyAction
  have : Finite ι := by
    obtain ⟨n, T₀, -⟩ := T.exists_liesOver
    exact Finite.of_surjective (fun c : Fin n × Fin 3 => T₀.side c.1 c.2) fun i => by
      obtain ⟨f, k, hfk⟩ := T₀.side_surjective i
      exact ⟨(f, k), hfk⟩
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T T₁
  have main : ∀ U : IdealTriangulation G p cusp ι,
      Relation.ReflTransGen (fun A B : IdealTriangulation G p cusp ι => ∃ i, A.IsFlip B i) T U →
      ∀ (n : ℕ) (sU : Fin n → Fin 3 → ι), LiesOver G U.label sU →
        (∀ j, U.IsInnerEdge j ↔ T.IsInnerEdge j) ∧
          Relation.ReflTransGen (fun X Y : Matrix ι ι ℤ =>
            ∃ i, T.IsInnerEdge i ∧ Y = Cluster.matrixMutation id X i)
            (Surface.signedCount side) (Surface.signedCount sU) := by
    intro U hU
    induction hU with
    | refl => intro n sU hsU; exact ⟨fun _ => Iff.rfl, by rw [h.signedCount_eq hsU]⟩
    | @tail A B _ hAB ih =>
      intro n sB hsB
      obtain ⟨i, hi⟩ := hAB
      obtain ⟨m, A₀, hA₀⟩ := A.exists_liesOver
      obtain ⟨hin, hred⟩ := ih m A₀.side hA₀
      refine ⟨fun j => ?_, hred.tail ⟨i, (hin i).1 (isInnerEdge_of_isFlip hi),
        hA₀.signedCount_isFlip hi hsB⟩⟩
      rw [← hin j, hsB.isInnerEdge_iff, hA₀.isInnerEdge_iff,
        hA₀.existsUnique_iff_of_isFlip hi hsB]
  obtain ⟨n, T₂, hT₂⟩ := (T₁.reindex α).exists_liesOver
  obtain ⟨hin, hred⟩ := main _ hα n T₂.side hT₂
  -- the renamed labelling of `T₁` lies under the renamed lift
  have hren : LiesOver G (T₁.reindex α).label (fun f k => α.symm (side' f k)) := by
    obtain ⟨π, h1, h2, h3, h4⟩ := h'
    have hcor : ∀ v x y : C, IsCorner (T₁.reindex α).label v x y ↔ IsCorner T₁.label v x y :=
      fun v x y => by simp only [IsCorner, reindex, Option.isSome_map]
    simp only [LiesOver, hcor]
    refine ⟨π, fun v x y hc => ?_, h2, h3, h4⟩
    show (T₁.label s(v, x)).map α.symm = _
    rw [h1 v x y hc]
    rfl
  refine ⟨α, fun i => ?_, ?_⟩
  · rw [← hin i]
    refine forall_congr' fun a => forall_congr' fun b => ?_
    simp [reindex, Equiv.symm_apply_eq]
  · have e : (Surface.signedCount side').submatrix α α =
        Surface.signedCount (fun f k => α.symm (side' f k)) := by
      ext i j
      have := Surface.signedCount_comp (side := side') α.symm (α i) (α j)
      simpa using this.symm
    rw [e, ← hren.signedCount_eq hT₂]
    exact hred

/-- **Any two triangulations of one Farey set have the same exchange type** on their arcs, the
inner edges. -/
theorem LiesOver.sameExchangeType {T₁ : IdealTriangulation G p cusp ι}
    (h : LiesOver G T.label side) (h' : LiesOver G T₁.label side') :
    Cluster.SameExchangeType
      ((Surface.signedCount side').submatrix
        (Subtype.val : {i // T₁.IsInnerEdge i} → ι) Subtype.val)
      ((Surface.signedCount side).submatrix
        (Subtype.val : {i // T.IsInnerEdge i} → ι) Subtype.val) := by
  obtain ⟨α, hin, hred⟩ := h'.reflTransGen_mutation h
  let e : {i // T₁.IsInnerEdge i} ≃ {i // T.IsInnerEdge i} :=
    α.subtypeEquiv fun i => (hin i).symm
  refine ⟨e, ?_⟩
  have hlift := hred.lift
    (p := fun X Y : Matrix {i // T.IsInnerEdge i} {i // T.IsInnerEdge i} ℤ =>
      ∃ i, Y = Cluster.matrixMutation id X i)
    (fun X : Matrix ι ι ℤ => Matrix.reindex e e (X.submatrix Subtype.val Subtype.val))
    (fun X Y (hXY : ∃ i, T₁.IsInnerEdge i ∧ Y = Cluster.matrixMutation id X i) => by
      obtain ⟨i, hi, rfl⟩ := hXY
      refine ⟨e ⟨i, hi⟩, ?_⟩
      have hk : ∀ a, (e.symm a).1 = i ↔ a = e ⟨i, hi⟩ := fun a => by
        rw [← e.symm_apply_eq, Subtype.ext_iff]
      ext a b
      simp [Cluster.matrixMutation, hk])
  convert hlift using 1
  ext a b
  simp [e]

end IdealTriangulation

end FareySet
