/-
The square around an arc of a triangulation on a Farey set.
-/
import Canon.Lemmas.FareySet.ArcMatrix
import Canon.Lemmas.Surface.SignedAdjacency.SquareColumn

/-!
# The square around an arc

Let `U` be a triangulation on a Farey set.  The faces on the sides of a loop and of the arc it
encloses, a flip seen on the corners of the lifted faces, and the column of the signed count at
an edge that can be exchanged, read off the four sides of a lifted square.

* `FareySet.IdealTriangulation.corners_of_isLoopAround`, `sides_of_isLoopAround`,
  `exists_isLoopAround_of_corner`.
* `FareySet.IdealTriangulation.IsFlip.corner_cases`.
* `FareySet.IdealTriangulation.IsFlip.square_corners`.
* `FareySet.IdealTriangulation.LiesOver.signedCount_square`, `enclosingEdges_of_isLoopAround`,
  `enclosingEdges_of_forall_not_isLoopAround`.
* `FareySet.IdealTriangulation.ArcsAt.label_eq_iff`, `exists_flip_square`.
-/

open Set

namespace FareySet.IdealTriangulation

variable {C G : Type*} [CircularOrder C] [Group G] [MulAction G C]
  {S E ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  {U U' : IdealTriangulation G p cusp ι}

omit [CircularOrder C] in
/-- Translated pairs are the same pair up to the group. -/
theorem mk_map_smul_eq (g : G) (s : Sym2 C) :
    Quotient.mk (pairSetoid C G) (Sym2.map (fun c => g • c) s) = Quotient.mk _ s :=
  Quotient.sound ⟨g⁻¹, by rw [map_smul_map_smul]; simp⟩

omit [CircularOrder C] in
/-- Translated pairs are the same pair up to the group, in coordinates. -/
theorem mk_smul_mk (g : G) (a b : C) :
    Quotient.mk (pairSetoid C G) s(g • a, g • b) = Quotient.mk _ s(a, b) :=
  mk_map_smul_eq g s(a, b)

omit [CircularOrder C] in
/-- Turning a pair around one of its cusps gives the same pair up to the group. -/
theorem mk_smul_right {g : G} {b : C} (h : g • b = b) (u : C) :
    Quotient.mk (pairSetoid C G) s(b, g • u) = Quotient.mk _ s(b, u) := by
  have := mk_smul_mk g b u
  rwa [h] at this

/-- Pairs with one label are the same pair up to the group. -/
theorem mk_eq_mk_of_label_eq {s t : Sym2 C} {i : ι} (hs : U.label s = some i)
    (ht : U.label t = some i) : Quotient.mk (pairSetoid C G) s = Quotient.mk _ t :=
  Quotient.sound (U.exists_smul_eq _ _ _ hs ht)

/-- Pairs equal up to the group have one label. -/
theorem label_eq_of_mk_eq {s t : Sym2 C}
    (h : Quotient.mk (pairSetoid C G) s = Quotient.mk _ t) : U.label s = U.label t := by
  obtain ⟨g, rfl⟩ := Quotient.exact h
  rw [U.label_smul]

/-- A representative of an arc of a triangulation is an edge. -/
theorem isEdge_of_mem_arcs {a : ArcOrbit C G} (ha : a ∈ U.arcs) {s : Sym2 C}
    (hs : Quotient.mk _ s = a.1) : U.IsEdge s := by
  obtain ⟨t, ht, he⟩ := ha
  obtain ⟨g, rfl⟩ := Quotient.exact (ht.trans hs.symm)
  exact (U.isEdge_map_smul_iff g).2 he

variable [IsFareyAction G C]

omit [IsFareyAction G C] in
/-- The corner of a folded triangle in a triangulation with the loop and the enclosed arc. -/
theorem isCorner_of_turnsOnce {g : G} {b u : C} (hg : TurnsOnce g b u) (hbu : U.IsEdge s(b, u))
    (hug : U.IsEdge s(u, g • u)) : IsCorner U.label b u (g • u) := by
  refine ⟨hg.sbtw, hbu, hug, ?_⟩
  show U.IsEdge s(g • u, b)
  have := (U.isEdge_smul_iff g).2 hbu
  rwa [hg.smul_eq, U.isEdge_comm] at this

/-- One of the two faces along a loop is the folded one: its apex is over the enclosed puncture
and its other sides are lifts of the enclosed arc. -/
theorem corners_of_isLoopAround {l a : ArcOrbit C G} {q : CuspOrbit C G} {v x y z : C}
    (h : IsLoopAround l a q) (hl : Quotient.mk _ s(v, x) = l.1) (ha : a ∈ U.arcs)
    (h1 : IsCorner U.label v x y) (h2 : IsCorner U.label x v z) :
    (CuspOrbit.mk y = q ∧ Quotient.mk _ s(x, y) = a.1 ∧ Quotient.mk _ s(y, v) = a.1) ∨
      (CuspOrbit.mk z = q ∧ Quotient.mk _ s(v, z) = a.1 ∧ Quotient.mk _ s(z, x) = a.1) := by
  obtain ⟨b, u, g, rfl, hg, -, ha', hl'⟩ := h
  obtain ⟨k, hk⟩ := Quotient.exact (hl'.symm.trans hl.symm)
  have hbu : U.IsEdge s(b, u) := isEdge_of_mem_arcs ha ha'.symm
  have hvx : U.IsEdge s(v, x) := h1.2.1
  have hug : U.IsEdge s(u, g • u) := by rwa [← hk, U.isEdge_map_smul_iff] at hvx
  have hc := (isCorner_smul_iff (fun g x y => U.label_smul_mk g x y) k).2
    (isCorner_of_turnsOnce hg hbu hug)
  have hq : CuspOrbit.mk (k • b) = (CuspOrbit.mk b : CuspOrbit C G) :=
    CuspOrbit.mk_eq_mk_iff.2 ⟨k, rfl⟩
  have e1 : Quotient.mk (pairSetoid C G) s(k • b, k • u) = a.1 := (mk_smul_mk k b u).trans ha'.symm
  have e2 : Quotient.mk (pairSetoid C G) s(k • g • u, k • b) = a.1 := by
    rw [mk_smul_mk, Sym2.eq_swap, mk_smul_right hg.smul_eq, ha']
  rw [Sym2.map_mk, Sym2.eq_iff] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl := IsCorner.unique U.not_crosses h1 (IsCorner.rotate hc)
    exact Or.inl ⟨hq, e2, e1⟩
  · obtain rfl := IsCorner.unique U.not_crosses h2 (IsCorner.rotate hc)
    exact Or.inr ⟨hq, e2, e1⟩

/-- Every face along an enclosed arc is the folded one: one of its other sides is that arc and
the third is the loop. -/
theorem sides_of_isLoopAround {l a : ArcOrbit C G} {q : CuspOrbit C G} {v x y : C}
    (h : IsLoopAround l a q) (hl : l ∈ U.arcs) (ha : Quotient.mk _ s(v, x) = a.1)
    (hc : IsCorner U.label v x y) :
    (CuspOrbit.mk v = q ∧ Quotient.mk _ s(y, v) = a.1 ∧ Quotient.mk _ s(x, y) = l.1) ∨
      (CuspOrbit.mk x = q ∧ Quotient.mk _ s(x, y) = a.1 ∧ Quotient.mk _ s(y, v) = l.1) := by
  obtain ⟨b, u, g, rfl, hg, -, ha', hl'⟩ := h
  obtain ⟨k, hk⟩ := Quotient.exact (ha'.symm.trans ha.symm)
  have hvx : U.IsEdge s(v, x) := hc.2.1
  have hbu : U.IsEdge s(b, u) := by rwa [← hk, U.isEdge_map_smul_iff] at hvx
  have hsmul : ∀ {n : G} {v x y : C}, IsCorner U.label v x y →
      IsCorner U.label (n • v) (n • x) (n • y) := fun {n _ _ _} h =>
    (isCorner_smul_iff (fun g x y => U.label_smul_mk g x y) n).2 h
  have hb := isCorner_of_turnsOnce hg hbu (isEdge_of_mem_arcs hl hl'.symm)
  have hq : CuspOrbit.mk (k • b) = (CuspOrbit.mk b : CuspOrbit C G) :=
    CuspOrbit.mk_eq_mk_iff.2 ⟨k, rfl⟩
  have hgi : g⁻¹ • b = b := inv_smul_eq_iff.2 hg.smul_eq.symm
  rw [Sym2.map_mk, Sym2.eq_iff] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl := IsCorner.unique U.not_crosses hc (hsmul hb)
    refine Or.inl ⟨hq, ?_, (mk_smul_mk k _ _).trans hl'.symm⟩
    rw [mk_smul_mk, Sym2.eq_swap, mk_smul_right hg.smul_eq, ha']
  · have hb' := IsCorner.rotate (IsCorner.rotate (hsmul (n := g⁻¹) hb))
    rw [inv_smul_smul, hgi] at hb'
    obtain rfl := IsCorner.unique U.not_crosses hc (hsmul hb')
    refine Or.inr ⟨hq, ?_, ?_⟩
    · rw [mk_smul_mk, mk_smul_right hgi, ha']
    · have := mk_smul_mk (C := C) g⁻¹ u (g • u)
      rw [inv_smul_smul, ← hl'] at this
      rw [mk_smul_mk, this]

/-- A face with two sides over one edge is folded: its third side is a loop around that edge. -/
theorem exists_isLoopAround_of_corner (hι : U.HasEnoughEdges) {v x y : C}
    (hc : IsCorner U.label v x y) (he : U.label s(v, x) = U.label s(v, y)) :
    ∃ l ∈ U.arcs, ∃ a ∈ U.arcs, IsLoopAround l a (CuspOrbit.mk v) ∧
      Quotient.mk _ s(x, y) = l.1 ∧ Quotient.mk _ s(v, x) = a.1 := by
  obtain ⟨g, hg, rfl, horb⟩ := exists_turnsOnce_of_corner hc he
  have hvx : U.IsEdge s(v, x) := hc.2.1
  have hs := U.isSimplePair_of_isEdge hvx
  have hl : U.IsEdge s(x, g • x) := hc.2.2.1
  refine ⟨ArcOrbit.mk _ (hg.isInnerPair_loop hs.2 horb hι) (U.isSimplePair_of_isEdge hl),
    U.mk_mem_arcs_iff.2 hl,
    ArcOrbit.mk _ (hg.isPunctureCusp.isInnerPair hvx.ne) hs, U.mk_mem_arcs_iff.2 hvx,
    ⟨v, x, g, rfl, hg, horb, rfl, rfl⟩, rfl, rfl⟩

section Square

variable {s₁ p₁ q₁ r₁ : C} {k : ι}

omit [IsFareyAction G C] in
/-- The four corners at the sides of a lifted square with the diagonal `p₁ r₁`. -/
theorem IsLiftedSquare.corners (hq : U.IsLiftedSquare s₁ p₁ q₁ r₁) :
    IsCorner U.label p₁ q₁ r₁ ∧ IsCorner U.label q₁ r₁ p₁ ∧ IsCorner U.label r₁ s₁ p₁ ∧
      IsCorner U.label s₁ p₁ r₁ := by
  obtain ⟨f1, f2⟩ := hq.sbtw_faces
  obtain ⟨-, -, e12, e23, e34, e41, e24⟩ := hq
  have h1 : IsCorner U.label p₁ q₁ r₁ :=
    ⟨f1, e23, e34, U.isEdge_comm.1 e24⟩
  have h2 : IsCorner U.label r₁ s₁ p₁ := ⟨f2, e41, e12, e24⟩
  exact ⟨h1, IsCorner.rotate h1, h2, IsCorner.rotate h2⟩

/-- A corner of the flipped triangulation away from the new edge is a corner of the old one, or is
over one of the four corners at the sides of the square. -/
theorem IsFlip.corner_cases (hf : U.IsFlip U' k) (hq : U.IsLiftedSquare s₁ p₁ q₁ r₁)
    (hk : U.label s(p₁, r₁) = some k) {v x y : C} (hc : IsCorner U'.label v x y)
    (hvx : U'.label s(v, x) ≠ some k) :
    IsCorner U.label v x y ∨ ∃ g : G, g • (p₁, q₁, s₁) = (v, x, y) ∨
      g • (q₁, r₁, s₁) = (v, x, y) ∨ g • (r₁, s₁, q₁) = (v, x, y) ∨
      g • (s₁, p₁, q₁) = (v, x, y) := by
  have hd : U'.label s(q₁, s₁) = some k := by
    rw [Sym2.eq_swap]
    exact hf.label_diagonal hq hk
  obtain ⟨n1, n2⟩ := (hf.isLiftedSquare hq hk).sbtw_faces
  obtain ⟨-, -, d12, d23, d34, d41, d24⟩ := hf.isLiftedSquare hq hk
  have F1 : IsCorner U'.label q₁ r₁ s₁ := ⟨n1, d23, d34, U'.isEdge_comm.1 d24⟩
  have F2 : IsCorner U'.label s₁ p₁ q₁ := ⟨n2, d41, d12, d24⟩
  have old : ∀ {a b : C}, U'.IsEdge s(a, b) → U'.label s(a, b) ≠ some k → U.IsEdge s(a, b) :=
    fun he hne => hf.symm.isEdge_of_label_ne he hne
  have hsmul : ∀ (g : G) {v x y : C}, IsCorner U'.label v x y →
      IsCorner U'.label (g • v) (g • x) (g • y) := fun g _ _ _ h =>
    (isCorner_smul_iff (fun g x y => U'.label_smul_mk g x y) g).2 h
  have swap : ∀ {a b : C} {j : ι}, U'.label s(a, b) = some j → U'.label s(b, a) = some j :=
    fun h => by rwa [Sym2.eq_swap]
  by_cases hxy : U'.label s(x, y) = some k
  · obtain ⟨g, hg⟩ := U'.exists_smul_eq _ _ _ hd hxy
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨g, Or.inl (by
        rw [IsCorner.unique U'.not_crosses (IsCorner.rotate hc)
          (hsmul g (IsCorner.rotate (IsCorner.rotate F2)))]
        rfl)⟩
    · exact Or.inr ⟨g, Or.inr (Or.inr (Or.inl (by
        rw [IsCorner.unique U'.not_crosses (IsCorner.rotate hc)
          (hsmul g (IsCorner.rotate (IsCorner.rotate F1)))]
        rfl)))⟩
  by_cases hyv : U'.label s(y, v) = some k
  · obtain ⟨g, hg⟩ := U'.exists_smul_eq _ _ _ hd hyv
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨g, Or.inr (Or.inr (Or.inr (by
        rw [IsCorner.unique U'.not_crosses (IsCorner.rotate (IsCorner.rotate hc))
          (hsmul g (IsCorner.rotate (IsCorner.rotate F2)))]
        rfl)))⟩
    · exact Or.inr ⟨g, Or.inr (Or.inl (by
        rw [IsCorner.unique U'.not_crosses (IsCorner.rotate (IsCorner.rotate hc))
          (hsmul g (IsCorner.rotate (IsCorner.rotate F1)))]
        rfl))⟩
  exact Or.inl ⟨hc.1, old hc.2.1 hvx, old hc.2.2.1 hxy, old hc.2.2.2 hyv⟩

/-- When the diagonal of a square is a loop, two neighbouring sides are lifts of the arc it
encloses. -/
theorem sides_of_diagonal_isLoopAround (hq : U.IsLiftedSquare s₁ p₁ q₁ r₁) {l a : ArcOrbit C G}
    {o : CuspOrbit C G} (h : IsLoopAround l a o) (hl : Quotient.mk _ s(p₁, r₁) = l.1)
    (ha : a ∈ U.arcs) :
    (CuspOrbit.mk q₁ = o ∧ Quotient.mk _ s(p₁, q₁) = a.1 ∧ Quotient.mk _ s(q₁, r₁) = a.1) ∨
      (CuspOrbit.mk s₁ = o ∧ Quotient.mk _ s(r₁, s₁) = a.1 ∧ Quotient.mk _ s(s₁, p₁) = a.1) := by
  obtain ⟨c1, -, c3, -⟩ := hq.corners
  exact corners_of_isLoopAround h (by rw [Sym2.eq_swap]; exact hl) ha
    (IsCorner.rotate (IsCorner.rotate c1)) (IsCorner.rotate (IsCorner.rotate c3))

/-- When both faces of a square are folded with the diagonal for the loop, the four sides are over
the one arc it encloses. -/
theorem IsLiftedSquare.label_eq_of_two_loops (hι : U.HasEnoughEdges)
    (hq : U.IsLiftedSquare s₁ p₁ q₁ r₁) (h₁ : U.label s(p₁, q₁) = U.label s(q₁, r₁))
    (h₂ : U.label s(r₁, s₁) = U.label s(s₁, p₁)) : U.label s(q₁, r₁) = U.label s(s₁, p₁) := by
  obtain ⟨-, c2, -, c4⟩ := hq.corners
  obtain ⟨l, -, a, -, hla, hl, ha⟩ := exists_isLoopAround_of_corner hι c2
    (by rw [← h₁, Sym2.eq_swap])
  obtain ⟨l', -, a', -, hla', hl', ha'⟩ := exists_isLoopAround_of_corner hι c4
    (by rw [← h₂, Sym2.eq_swap])
  obtain rfl : l = l' := Subtype.ext (by rw [← hl, ← hl', Sym2.eq_swap])
  obtain rfl := ((U.arcSystem hι).eq_of_isLoop hla hla').1
  exact label_eq_of_mk_eq (ha.trans ha'.symm)

end Square

section Flip

variable {κ : Type*}

omit [IsFareyAction G C] in
/-- The arcs at some indices of a triangulation are all its arcs. -/
theorem ArcsAt.arcs_eq {X : κ → ArcOrbit C G} {e : κ ↪ ι} (h : U.ArcsAt X e) :
    U.arcs = range X := by
  refine Subset.antisymm (fun a ha => ?_) (range_subset_iff.2 fun i => ?_)
  · obtain ⟨s, hsi, hss, rfl⟩ := a.exists_mk
    obtain ⟨j, hj⟩ := U.isEdge_iff_exists.1 (U.mk_mem_arcs_iff.1 ha)
    obtain ⟨i, rfl⟩ := h.2 j ((U.isInnerPair_iff hj).1 hsi)
    obtain ⟨t, hti, hts, hX⟩ := (X i).exists_mk
    have ht := h.1 i t (by rw [← hX]; rfl)
    refine ⟨i, Subtype.ext ?_⟩
    rw [← hX]
    exact mk_eq_mk_of_label_eq ht hj
  · obtain ⟨t, hti, hts, hX⟩ := (X i).exists_mk
    rw [← hX]
    exact U.mk_mem_arcs_iff.2 (U.isEdge_of_label_eq_some (h.1 i t (by rw [← hX]; rfl)))

omit [IsFareyAction G C] in
/-- A pair has the index of an arc exactly when it is a lift of it. -/
theorem ArcsAt.label_eq_iff {X : κ → ArcOrbit C G} {e : κ ↪ ι} (h : U.ArcsAt X e) {s : Sym2 C}
    {i : κ} : U.label s = some (e i) ↔ Quotient.mk _ s = (X i).1 := by
  refine ⟨fun hs => ?_, h.1 i s⟩
  obtain ⟨t, hti, hts, hX⟩ := (X i).exists_mk
  rw [← hX]
  exact mk_eq_mk_of_label_eq hs (h.1 i t (by rw [← hX]; rfl))

omit [IsFareyAction G C] in
/-- The inner indices are those of the arcs. -/
theorem ArcsAt.isInnerEdge {X : κ → ArcOrbit C G} {e : κ ↪ ι} (h : U.ArcsAt X e) (i : κ) :
    U.IsInnerEdge (e i) := by
  obtain ⟨t, hti, hts, hX⟩ := (X i).exists_mk
  exact (U.isInnerPair_iff (h.1 i t (by rw [← hX]; rfl))).1 hti

omit [IsFareyAction G C] in
/-- The edges of a triangulation are the pairs on the boundary and the lifts of its arcs. -/
theorem ArcsAt.isEdge_iff {X : κ → ArcOrbit C G} {e : κ ↪ ι} (h : U.ArcsAt X e) {a b : C}
    (hab : a ≠ b) :
    U.IsEdge s(a, b) ↔ ¬ IsInnerPair s(a, b) ∨ ∃ i, Quotient.mk _ s(a, b) = (X i).1 := by
  constructor
  · intro he
    refine or_iff_not_imp_left.2 fun hi => ?_
    rw [not_not] at hi
    obtain ⟨j, hj⟩ := U.isEdge_iff_exists.1 he
    obtain ⟨i, rfl⟩ := h.2 j ((U.isInnerPair_iff hj).1 hi)
    exact ⟨i, h.label_eq_iff.1 hj⟩
  · rintro (hi | ⟨i, hi⟩)
    · by_contra hno
      obtain ⟨t, -, hc⟩ := U.exists_crosses s(a, b) (by simpa using hab)
        (U.label_eq_none_of_not_isEdge hno)
      exact not_crosses_of_not_isInnerPair hi t hc
    · exact U.isEdge_of_label_eq_some (h.label_eq_iff.2 hi)

variable (T : IdealTriangulation G p cusp ι) (hι : T.HasEnoughEdges)

/-- Two loops of one triangulation around the same arc are equal. -/
theorem eq_of_isLoopAround_isLoopAround {Y : Set (ArcOrbit C G)}
    (hY : (T.arcSystem hι).IsTriangulation Y) {l l' a : ArcOrbit C G} {q q' : CuspOrbit C G}
    (hl : l ∈ Y) (hl' : l' ∈ Y) (h : IsLoopAround l a q) (h' : IsLoopAround l' a q') : l = l' := by
  by_cases e : q = q'
  · exact (T.arcSystem hι).isLoop_unique h (e ▸ h')
  obtain ⟨-, p₀, -, ha, -⟩ := h.ends_eq
  obtain ⟨-, p₀', -, ha', hl'e⟩ := h'.ends_eq
  have hq : q ∈ l'.ends := by
    rw [hl'e]
    have : q ∈ ({p₀', q'} : Set _) := ha' ▸ ha ▸ mem_insert_of_mem _ rfl
    exact this.resolve_right e
  exact absurd ((hY.enclosed (S := T.arcSystem hι) h hl).2 l' hl' hq)
    (MarkedSurface.ArcSystem.ne_of_isLoop (S := T.arcSystem hι) h')

/-- A flip of labelled arcs is a diagonal exchange in a lifted square. -/
theorem exists_flip_square [DecidableEq κ] {X : κ → ArcOrbit C G} {k : κ}
    (hinj : Function.Injective X) (hX : (T.arcSystem hι).IsTriangulation (range X))
    (hin : ∀ i q, ¬ IsLoopAround (X i) (X k) q) {x' : ArcOrbit C G} (hne : x' ≠ X k)
    (hX' : (T.arcSystem hι).IsTriangulation (range (Function.update X k x'))) :
    ∃ (V V' : IdealTriangulation G p cusp ι) (e : κ ↪ ι) (s₁ p₁ q₁ r₁ : C),
      V.ArcsAt X e ∧ V'.ArcsAt (Function.update X k x') e ∧ V.IsFlip V' (e k) ∧
      V.IsLiftedSquare s₁ p₁ q₁ r₁ ∧ V.label s(p₁, r₁) = some (e k) ∧
      V'.IsLiftedSquare p₁ q₁ r₁ s₁ ∧ V'.label s(q₁, s₁) = some (e k) := by
  obtain ⟨V, e, ha⟩ := T.exists_arcsAt hι hinj hX
  obtain ⟨s, hsi, hss, hXk⟩ := (X k).exists_mk
  have hsk : V.label s = some (e k) := ha.1 k s (by rw [← hXk]; rfl)
  have hnot : ∀ l ∈ V.arcs, ∀ q, ¬ IsLoopAround l (X k) q := fun l hl q => by
    rw [ha.arcs_eq] at hl
    obtain ⟨i, rfl⟩ := hl
    exact hin i q
  obtain ⟨V', hf⟩ := T.exists_isFlip_of_not_enclosed V hι (hi := hsi) (hs := hss) hsk
    fun l hl q => hXk ▸ hnot l hl q
  obtain ⟨s', hs'⟩ := V'.exists_label_eq (e k)
  have hi' : IsInnerPair s' := (V'.isInnerPair_iff hs').2 (isInnerEdge_of_isFlip hf.symm)
  have hss' := V'.isSimplePair_of_isEdge (V'.isEdge_of_label_eq_some hs')
  obtain ⟨hV', hnew⟩ := hf.arcs_eq hsk hs' (hi := hsi) (hss := hss) (hi' := hi') (hss' := hss')
  rw [hXk] at hV'
  have hx' : x' = ArcOrbit.mk s' hi' hss' := by
    refine (T.existsUnique_flip_arcs hι V (ha.arcs_eq ▸ mem_range_self k) hnot).unique ⟨hne, ?_⟩
      ⟨fun e => hnew (e ▸ ha.arcs_eq ▸ mem_range_self k), hV' ▸ T.isTriangulation_arcs hι V'⟩
    rwa [ha.arcs_eq, ← MarkedSurface.ArcSystem.range_update_eq hinj]
  subst hx'
  have ha' : V'.ArcsAt (Function.update X k (ArcOrbit.mk s' hi' hss')) e := by
    refine ⟨fun i t ht => ?_, fun j hj => ha.2 j ((isInnerEdge_iff_of_isFlip hf j).1 hj)⟩
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self] at ht
      obtain ⟨g, rfl⟩ := Quotient.exact ht.symm
      rw [V'.label_smul, hs']
    · rw [Function.update_of_ne hik] at ht
      exact (hf.2 t (e i) fun h => hik (e.injective h)).1 (ha.1 i t ht)
  induction s using Sym2.ind with
  | _ p₁ r₁ =>
    obtain ⟨s₁, q₁, hsq, hsq', hd⟩ := hf.exists_isLiftedSquare hsk
    exact ⟨V, V', e, s₁, p₁, q₁, r₁, ha, ha', hf, hsq, hsk, hsq', by rwa [Sym2.eq_swap]⟩

end Flip

section Table

variable {F : Type*} {side : F → Fin 3 → ι}

omit [IsFareyAction G C] in
/-- A label is on two sides at most. -/
theorem LiesOver.label_le_two (h : LiesOver G U.label side) :
    ∀ a b c : F × Fin 3, side a.1 a.2 = side b.1 b.2 → side b.1 b.2 = side c.1 c.2 →
      a = b ∨ b = c ∨ a = c := fun a b c h1 h2 => by
  obtain ⟨m, T₀, hT₀⟩ := U.exists_liesOver
  obtain ⟨ε, -, hε⟩ := h.exists_sideEquiv hT₀
  have := T₀.side_le_two (ε a) (ε b) (ε c) (by rw [hε, hε, h1]) (by rw [hε, hε, h2])
  simpa [ε.injective.eq_iff] using this

variable [Fintype F] [DecidableEq ι]

omit [IsFareyAction G C] in
/-- An enclosed arc stands for the loop around it. -/
theorem LiesOver.enclosingEdges_of_isLoopAround (h : LiesOver G U.label side) {i j : ι}
    {s t : Sym2 C} {l a : ArcOrbit C G} {q : CuspOrbit C G} (hl : IsLoopAround l a q)
    (hs : U.label s = some i) (hsa : Quotient.mk _ s = a.1) (ht : U.label t = some j)
    (htl : Quotient.mk _ t = l.1) : Surface.enclosingEdges side i = {j} := by
  obtain ⟨b, u, g, -, hg, -, ha', hl'⟩ := hl
  have hbu : U.label s(b, u) = some i := by
    rw [← hs]
    exact label_eq_of_mk_eq (ha'.symm.trans hsa.symm)
  have hug : U.label s(u, g • u) = some j := by
    rw [← ht]
    exact label_eq_of_mk_eq (hl'.symm.trans htl.symm)
  have hgb : U.label s(g • u, b) = some i := by
    rw [← hbu, Sym2.eq_swap]
    exact label_eq_of_mk_eq (mk_smul_right hg.smul_eq u)
  have hc := isCorner_of_turnsOnce (U := U) hg (U.isEdge_of_label_eq_some hbu)
    (U.isEdge_of_label_eq_some hug)
  have h0 := h.label_le_two
  obtain ⟨π, h1, h2, -, -⟩ := h
  have a0 := h1 _ _ _ hc
  have a1 := h1 _ _ _ (IsCorner.rotate hc)
  have a2 := h1 _ _ _ (IsCorner.rotate (IsCorner.rotate hc))
  have hrot := h2 _ _ _ hc
  rw [hrot, hug, Option.some.injEq] at a1
  rw [h2 _ _ _ (IsCorner.rotate hc), hrot, hgb, Option.some.injEq] at a2
  rw [hbu, Option.some.injEq] at a0
  have e3 : ∀ k : Fin 3, k + 1 + 1 + 1 = k ∧ k + 1 + 1 + 2 = k + 1 := by decide
  have e := Surface.enclosingEdges_of_label_eq h0 (f := (π (b, u, g • u)).1)
    (k := (π (b, u, g • u)).2 + 1 + 1) (by rw [(e3 _).1, ← a2, ← a0])
  rwa [(e3 _).2, ← a1, ← a2] at e

/-- An edge over an arc that no loop of the triangulation encloses stands for itself. -/
theorem LiesOver.enclosingEdges_of_forall_not_isLoopAround (h : LiesOver G U.label side)
    (hι : U.HasEnoughEdges) {i : ι} {s : Sym2 C} {a : ArcOrbit C G} (hs : U.label s = some i)
    (hsa : Quotient.mk _ s = a.1) (hin : ∀ l ∈ U.arcs, ∀ q, ¬ IsLoopAround l a q) :
    Surface.enclosingEdges side i = {i} := by
  obtain ⟨π, h1, h2, h3, -⟩ := h
  refine Surface.enclosingEdges_eq_singleton fun f k hk hk' => ?_
  obtain ⟨v, x, y, hc, hπ⟩ := h3 (f, k)
  have a0 := h1 _ _ _ hc
  have a1 := h1 _ _ _ (IsCorner.rotate hc)
  rw [h2 _ _ _ hc] at a1
  rw [hπ] at a0 a1
  simp only [hk, hk'] at a0 a1
  obtain ⟨l, hl, a', -, hla, -, ha'⟩ := exists_isLoopAround_of_corner hι (IsCorner.rotate hc)
    (by rw [a1, Sym2.eq_swap, a0])
  refine hin l hl _ ((Subtype.ext ?_ : a = a') ▸ hla)
  rw [← hsa, ← ha']
  exact mk_eq_mk_of_label_eq hs a1

omit [IsFareyAction G C] [Fintype F] [DecidableEq ι] in
/-- The darts of a square cut by an edge that can be exchanged: those of two different faces. -/
theorem LiesOver.exists_square_darts (h : LiesOver G U.label side) {k : ι} (hf : U.IsFlip U' k)
    {s₁ p₁ q₁ r₁ : C} (hq : U.IsLiftedSquare s₁ p₁ q₁ r₁) (hk : U.label s(p₁, r₁) = some k) :
    ∃ (π : C × C × C → F × Fin 3) (f₁ f₂ : F) (k₁ k₂ : Fin 3), f₁ ≠ f₂ ∧
      (∀ v x y, IsCorner U.label v x y →
        U.label s(v, x) = some (side (π (v, x, y)).1 (π (v, x, y)).2)) ∧
      (∀ v x y v' x' y', IsCorner U.label v x y → IsCorner U.label v' x' y' →
        (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))) ∧
      side f₁ k₁ = k ∧ side f₂ k₂ = k ∧ π (p₁, q₁, r₁) = (f₁, k₁ + 1) ∧
      π (q₁, r₁, p₁) = (f₁, k₁ + 2) ∧ π (r₁, s₁, p₁) = (f₂, k₂ + 1) ∧
      π (s₁, p₁, r₁) = (f₂, k₂ + 2) := by
  have := U.isFareyAction
  obtain ⟨c1, -, c3, -⟩ := hq.corners
  obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hk
  obtain ⟨π, h1, h2, h3, h4⟩ := h
  have d1 := IsCorner.rotate (IsCorner.rotate c1)
  have d2 := IsCorner.rotate (IsCorner.rotate c3)
  have e1 := h2 _ _ _ d1
  have e2 := h2 _ _ _ c1
  have e3 := h2 _ _ _ d2
  have e4 := h2 _ _ _ c3
  set f₁ := (π (r₁, p₁, q₁)).1
  set k₁ := (π (r₁, p₁, q₁)).2
  set f₂ := (π (p₁, r₁, s₁)).1
  set k₂ := (π (p₁, r₁, s₁)).2
  have e3' : ∀ m : Fin 3, m + 1 + 1 = m + 2 := by decide
  rw [e1, e3'] at e2
  rw [e3, e3'] at e4
  have a0 : side f₁ k₁ = k := by
    have := h1 _ _ _ d1
    rw [Sym2.eq_swap, hk] at this
    exact (Option.some_injective _ this).symm
  have b0 : side f₂ k₂ = k := by
    have := h1 _ _ _ d2
    rw [hk] at this
    exact (Option.some_injective _ this).symm
  refine ⟨π, f₁, f₂, k₁, k₂, fun e => ?_, h1, h4, a0, b0, e1, e2, e3, e4⟩
  rcases Surface.fin_three_cases k₁ k₂ with hm | hm | hm
  · obtain ⟨g, hg⟩ := (h4 _ _ _ _ _ _ d1 d2).1 (Prod.ext e hm.symm)
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    exact hq.2.2.2.2.2.2.ne (eq_of_smul_eq_of_smul_eq hg.2.1 hg.1)
  · exact n2 (by rw [h1 _ _ _ c1, e1, ← hm, e, b0])
  · exact n3 (by rw [h1 _ _ _ (IsCorner.rotate c1), e2, ← hm, e, b0])

omit [IsFareyAction G C] in
open Classical in
/-- **The column of the signed count at an edge that can be exchanged**: the sides that follow the
diagonal counterclockwise minus those that precede it. -/
theorem LiesOver.signedCount_square (h : LiesOver G U.label side) {k : ι} (hf : U.IsFlip U' k)
    {s₁ p₁ q₁ r₁ : C} (hq : U.IsLiftedSquare s₁ p₁ q₁ r₁) (hk : U.label s(p₁, r₁) = some k)
    {x z : ι} (hx : Surface.enclosingEdges side x = {z}) :
    Surface.signedCount side x k =
      ((if U.label s(p₁, q₁) = some z then 1 else 0) +
          (if U.label s(r₁, s₁) = some z then 1 else 0)) -
        ((if U.label s(q₁, r₁) = some z then 1 else 0) +
          (if U.label s(s₁, p₁) = some z then 1 else 0)) := by
  obtain ⟨c1, c2, c3, c4⟩ := hq.corners
  obtain ⟨π, f₁, f₂, k₁, k₂, hne, h1, -, a0, b0, e1, e2, e3, e4⟩ :=
    h.exists_square_darts hf hq hk
  simp only [h1 _ _ _ c1, h1 _ _ _ c2, h1 _ _ _ c3, h1 _ _ _ c4, e1, e2, e3, e4,
    Option.some.injEq]
  rw [← a0]
  exact Surface.signedCount_apply_diag h.label_le_two hne (a0.trans b0.symm) hx

end Table

omit [IsFareyAction G C] in
/-- The corners at the four sides of a square of an edge that can be exchanged are over four
different corners of the surface, and no three of its sides are over one edge. -/
theorem IsFlip.square_corners {k : ι} (hf : U.IsFlip U' k) {s₁ p₁ q₁ r₁ : C}
    (hq : U.IsLiftedSquare s₁ p₁ q₁ r₁) (hk : U.label s(p₁, r₁) = some k) :
    let c := ![(p₁, q₁, r₁), (q₁, r₁, p₁), (r₁, s₁, p₁), (s₁, p₁, r₁)]
    (∀ i j (g : G), g • c i = c j → i = j) ∧
      ∀ i j l, i ≠ j → j ≠ l → i ≠ l → U.label s((c i).1, (c i).2.1) =
        U.label s((c j).1, (c j).2.1) → U.label s((c j).1, (c j).2.1) ≠
          U.label s((c l).1, (c l).2.1) := by
  intro c
  obtain ⟨c1, c2, c3, c4⟩ := hq.corners
  obtain ⟨n, T₀, hT₀⟩ := U.exists_liesOver
  obtain ⟨π, f₁, f₂, k₁, k₂, hne, h1, h4, -, -, e1, e2, e3, e4⟩ :=
    hT₀.exists_square_darts hf hq hk
  have hc : ∀ i, IsCorner U.label (c i).1 (c i).2.1 (c i).2.2 := by
    intro i
    fin_cases i
    exacts [c1, c2, c3, c4]
  have hinj : Function.Injective fun i => π (c i) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [c, e1, e2, e3, e4, hne, hne.symm] at h ⊢
  refine ⟨fun i j g h => hinj ((h4 _ _ _ _ _ _ (hc i) (hc j)).2 ⟨g, h⟩),
    fun i j l hij hjl hil h h' => ?_⟩
  rw [h1 _ _ _ (hc i), h1 _ _ _ (hc j), Option.some.injEq] at h
  rw [h1 _ _ _ (hc j), h1 _ _ _ (hc l), Option.some.injEq] at h'
  rcases hT₀.label_le_two _ _ _ h h' with e | e | e
  exacts [hij (hinj e), hjl (hinj e), hil (hinj e)]

end FareySet.IdealTriangulation
