/-
Simple connectivity of a complex covered by pieces with a simply connected nerve.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Calculus

/-!
# Complexes covered by pieces

Let the vertices of a graph with two-cells be covered by sets `A c`, indexed by the vertices of a
second complex, the nerve.  If each piece is connected with null closed walks, two pieces of
adjacent indices meet in a connected set, the indices of the pieces at one vertex are connected
in the nerve, each edge lies in a piece, the pieces along the boundary of each cell of the nerve
have a common vertex and the closed walks of the nerve are null, then the closed walks of the graph
are null.  In the induction on the complexity of a surface, `A c` is the set of markings containing
the curve `c` and the nerve is the complex of curves.

## Main statements

* `BordismPresentation.WalkCover.connected`: such a graph is connected if the nerve is.
* `BordismPresentation.WalkCover.walkHomotopic_nil`: its closed walks are null-homotopic.
-/

namespace BordismPresentation

open SimpleGraph Walk

variable {V C : Type*} {G : SimpleGraph V} {F : ∀ u, Set (G.Walk u u)}
  {K : SimpleGraph C} {T : ∀ c, Set (K.Walk c c)}

/-- A cover of the complex `(G, F)` by pieces indexed by the complex `(K, T)`. -/
structure WalkCover (F : ∀ u, Set (G.Walk u u)) (T : ∀ c, Set (K.Walk c c)) (A : C → Set V) :
    Prop where
  /-- Every vertex lies in a piece. -/
  exists_mem : ∀ u, ∃ c, u ∈ A c
  /-- Every edge lies in a piece. -/
  exists_edge : ∀ u v, G.Adj u v → ∃ c, u ∈ A c ∧ v ∈ A c
  /-- Every piece is nonempty. -/
  nonempty : ∀ c, (A c).Nonempty
  /-- The indices of two pieces with a common vertex `u` are joined by a walk of indices of
  pieces containing `u`; an edge does, if pieces which meet have adjacent indices. -/
  exists_index_walk : ∀ c d u, u ∈ A c → u ∈ A d → ∃ q : K.Walk c d, ∀ x ∈ q.support, u ∈ A x
  /-- Pieces of adjacent indices meet. -/
  nonempty_inter : ∀ c d, K.Adj c d → (A c ∩ A d).Nonempty
  /-- Each piece is connected. -/
  connected_piece : ∀ c u v, u ∈ A c → v ∈ A c → ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ A c
  /-- The intersection of two adjacent pieces is connected. -/
  connected_inter : ∀ c d u v, K.Adj c d → u ∈ A c ∩ A d → v ∈ A c ∩ A d →
    ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ A c ∩ A d
  /-- Closed walks inside a piece are null. -/
  null_piece : ∀ c u (p : G.Walk u u), (∀ x ∈ p.support, x ∈ A c) → WalkHomotopic F p .nil
  /-- The pieces along the boundary of a cell of the nerve have a common vertex. -/
  exists_common : ∀ c, ∀ q ∈ T c, ∃ y, ∀ d ∈ q.support, y ∈ A d

namespace WalkCover

variable {A : C → Set V}

/-- Walks inside one piece with the same ends are homotopic. -/
theorem homotopic_piece (h : WalkCover F T A) {c : C} {u v : V} {p q : G.Walk u v}
    (hp : ∀ x ∈ p.support, x ∈ A c) (hq : ∀ x ∈ q.support, x ∈ A c) :
    WalkHomotopic F p q :=
  .of_append_reverse_nil <| h.null_piece c u _ fun x hx => by
    rw [mem_support_append_iff] at hx
    rcases hx with hx | hx
    · exact hp x hx
    · exact hq x (by simpa using hx)

/-- A chosen base vertex of each piece. -/
noncomputable def base (h : WalkCover F T A) (c : C) : V := (h.nonempty c).choose

/-- The base vertex lies in its piece. -/
theorem base_mem (h : WalkCover F T A) (c : C) : h.base c ∈ A c := (h.nonempty c).choose_spec

/-- A chosen walk inside a piece between two of its vertices. -/
noncomputable def walkIn (h : WalkCover F T A) (c : C) {u v : V} (hu : u ∈ A c) (hv : v ∈ A c) :
    G.Walk u v :=
  (h.connected_piece c u v hu hv).choose

/-- The chosen walk stays inside the piece. -/
theorem walkIn_support (h : WalkCover F T A) (c : C) {u v : V} (hu : u ∈ A c) (hv : v ∈ A c) :
    ∀ x ∈ (h.walkIn c hu hv).support, x ∈ A c :=
  (h.connected_piece c u v hu hv).choose_spec

/-- Two chosen walks inside a piece compose to a chosen walk. -/
theorem walkIn_append (h : WalkCover F T A) (c : C) {u v w : V} (hu : u ∈ A c) (hv : v ∈ A c)
    (hw : w ∈ A c) :
    WalkHomotopic F ((h.walkIn c hu hv).append (h.walkIn c hv hw)) (h.walkIn c hu hw) :=
  h.homotopic_piece (fun x hx => by
    rw [mem_support_append_iff] at hx
    exact hx.elim (h.walkIn_support c hu hv x) (h.walkIn_support c hv hw x))
    (h.walkIn_support c hu hw)

/-- The chosen walk from a vertex to itself is null. -/
theorem walkIn_self (h : WalkCover F T A) (c : C) {u : V} (hu : u ∈ A c) :
    WalkHomotopic F (h.walkIn c hu hu) .nil :=
  h.null_piece c u _ (h.walkIn_support c hu hu)

/-- The walk from the base of `c` to that of `d` through a vertex `y` of both pieces. -/
noncomputable def through (h : WalkCover F T A) {c d : C} {y : V} (hc : y ∈ A c) (hd : y ∈ A d) :
    G.Walk (h.base c) (h.base d) :=
  (h.walkIn c (h.base_mem c) hc).append (h.walkIn d hd (h.base_mem d))

/-- The vertex through which one passes does not matter. -/
theorem through_homotopic (h : WalkCover F T A) {c d : C} (hcd : K.Adj c d) {x y : V}
    (hxc : x ∈ A c) (hxd : x ∈ A d) (hyc : y ∈ A c) (hyd : y ∈ A d) :
    WalkHomotopic F (h.through hxc hxd) (h.through hyc hyd) := by
  obtain ⟨r, hr⟩ := h.connected_inter c d x y hcd ⟨hxc, hxd⟩ ⟨hyc, hyd⟩
  have hd' : WalkHomotopic F (h.walkIn d hxd (h.base_mem d))
      (r.append (h.walkIn d hyd (h.base_mem d))) :=
    h.homotopic_piece (h.walkIn_support d hxd _) fun z hz => by
      rw [mem_support_append_iff] at hz
      exact hz.elim (fun hz => (hr z hz).2) (h.walkIn_support d hyd (h.base_mem d) z)
  have hc' : WalkHomotopic F ((h.walkIn c (h.base_mem c) hxc).append r)
      (h.walkIn c (h.base_mem c) hyc) :=
    h.homotopic_piece (fun z hz => by
      rw [mem_support_append_iff] at hz
      exact hz.elim (h.walkIn_support c (h.base_mem c) hxc z) fun hz => (hr z hz).1)
      (h.walkIn_support c _ hyc)
  refine (WalkHomotopic.append_left _ hd').trans ?_
  rw [Walk.append_assoc]
  exact hc'.append_right _

/-- The walk upstairs over an edge of the nerve. -/
noncomputable def edgeWalk (h : WalkCover F T A) (c d : C) (hcd : K.Adj c d) :
    G.Walk (h.base c) (h.base d) :=
  h.through (h.nonempty_inter c d hcd).choose_spec.1 (h.nonempty_inter c d hcd).choose_spec.2

/-- Passing through a common vertex twice may be shortened. -/
theorem through_append (h : WalkCover F T A) {c d e : C} {y : V} (hc : y ∈ A c) (hd : y ∈ A d)
    (he : y ∈ A e) :
    WalkHomotopic F ((h.through hc hd).append (h.through hd he)) (h.through hc he) := by
  have h1 := (((h.walkIn_append d hd (h.base_mem d) hd).trans
    (h.walkIn_self d hd)).append_right (h.walkIn e he (h.base_mem e)))
  rw [nil_append] at h1
  have h2 := WalkHomotopic.append_left (h.walkIn c (h.base_mem c) hc) h1
  simpa only [through, Walk.append_assoc] using h2

/-- Passing through a vertex of one piece is null. -/
theorem through_self (h : WalkCover F T A) {c : C} {y : V} (hc : y ∈ A c) :
    WalkHomotopic F (h.through hc hc) .nil :=
  (h.walkIn_append c (h.base_mem c) hc (h.base_mem c)).trans (h.walkIn_self c (h.base_mem c))

/-- An edge of the nerve and its reverse lift to a null walk. -/
theorem edgeWalk_rev (h : WalkCover F T A) (c d : C) (hcd : K.Adj c d) :
    WalkHomotopic F ((h.edgeWalk c d hcd).append (h.edgeWalk d c hcd.symm)) .nil := by
  obtain ⟨y, hyc, hyd⟩ := h.nonempty_inter c d hcd
  exact ((h.through_homotopic hcd _ _ hyc hyd).append
    (h.through_homotopic hcd.symm _ _ hyd hyc)).trans
      ((h.through_append hyc hyd hyc).trans (h.through_self hyc))

/-- A walk of the nerve whose pieces share the vertex `y` lifts to the walk through `y`. -/
theorem mapWalk_through (h : WalkCover F T A) {y : V} {c d : C} (q : K.Walk c d)
    (hy : ∀ x ∈ q.support, y ∈ A x) :
    WalkHomotopic F (mapWalk h.base h.edgeWalk q)
      (h.through (hy c q.start_mem_support) (hy d q.end_mem_support)) := by
  induction q with
  | nil => exact (h.through_self _).symm
  | @cons a b e hab q ih =>
    simp only [mapWalk]
    have hy' : ∀ x ∈ q.support, y ∈ A x := fun x hx => hy x (List.mem_cons_of_mem _ hx)
    exact ((h.through_homotopic hab _ _ (hy a (List.mem_cons_self ..))
      (hy' b q.start_mem_support)).append (ih hy')).trans (h.through_append _ _ _)

/-- Every walk upstairs is, between bases, the lift of a walk of the nerve. -/
theorem exists_developed (h : WalkCover F T A) {u v : V} (p : G.Walk u v) :
    ∀ c d (hu : u ∈ A c) (hv : v ∈ A d), ∃ q : K.Walk c d,
      WalkHomotopic F
        (((h.walkIn c (h.base_mem c) hu).append p).append (h.walkIn d hv (h.base_mem d)))
        (mapWalk h.base h.edgeWalk q) := by
  have hstep : ∀ (u : V) (c d : C) (hc : u ∈ A c) (hd : u ∈ A d), ∃ q : K.Walk c d,
      WalkHomotopic F (h.through hc hd) (mapWalk h.base h.edgeWalk q) := by
    intro u c d hc hd
    obtain ⟨q, hq⟩ := h.exists_index_walk c d u hc hd
    exact ⟨q, (h.mapWalk_through q hq).symm⟩
  induction p with
  | @nil a =>
    intro c d hu hv
    rw [append_nil]
    exact hstep a c d hu hv
  | @cons a b w hab p ih =>
    intro c d hu hv
    obtain ⟨k, hak, hbk⟩ := h.exists_edge a b hab
    obtain ⟨q₁, hq₁⟩ := hstep a c k hu hak
    obtain ⟨q₂, hq₂⟩ := ih k d hbk hv
    refine ⟨q₁.append q₂, ?_⟩
    rw [mapWalk_append]
    refine WalkHomotopic.trans ?_ (hq₁.append hq₂)
    have he : WalkHomotopic F (Walk.cons hab .nil)
        ((h.walkIn k hak (h.base_mem k)).append (h.walkIn k (h.base_mem k) hbk)) :=
      h.homotopic_piece (fun z hz => by
        simp only [support_cons, support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> assumption)
        fun z hz => by
          rw [mem_support_append_iff] at hz
          exact hz.elim (h.walkIn_support k _ _ z) (h.walkIn_support k _ _ z)
    have h1 := WalkHomotopic.append_left (h.walkIn c (h.base_mem c) hu)
      (he.append_right (p.append (h.walkIn d hv (h.base_mem d))))
    simpa only [through, ← Walk.append_assoc, cons_append, nil_append] using h1

/-- A covered graph is connected if its nerve is. -/
theorem connected (h : WalkCover F T A) (hK : K.Connected) : G.Connected := by
  obtain ⟨c₀⟩ := hK.nonempty
  have : Nonempty V := ⟨h.base c₀⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨c, hc⟩ := h.exists_mem u
  obtain ⟨d, hd⟩ := h.exists_mem v
  obtain ⟨q⟩ := hK.preconnected c d
  exact ⟨((h.walkIn c hc (h.base_mem c)).append (mapWalk h.base h.edgeWalk q)).append
    (h.walkIn d (h.base_mem d) hd)⟩

/-- **Covered complexes.**  If the closed walks of the nerve are null, those of the covered
complex are null. -/
theorem walkHomotopic_nil (h : WalkCover F T A)
    (hK : ∀ c (q : K.Walk c c), WalkHomotopic T q .nil) {u : V} (p : G.Walk u u) :
    WalkHomotopic F p .nil := by
  obtain ⟨c, hu⟩ := h.exists_mem u
  obtain ⟨q, hq⟩ := h.exists_developed p c c hu hu
  have hcell : ∀ a, ∀ r ∈ T a, WalkHomotopic F (mapWalk h.base h.edgeWalk r) .nil := by
    intro a r hr
    obtain ⟨y, hy⟩ := h.exists_common a r hr
    exact (h.mapWalk_through r hy).trans (h.through_self _)
  have h0 := hq.trans (WalkHomotopic.mapWalk h.base h.edgeWalk h.edgeWalk_rev hcell (hK c q))
  -- conjugate back from the base to `u`
  have hi := (h.walkIn_append c hu (h.base_mem c) hu).trans (h.walkIn_self c hu)
  have h1 := (WalkHomotopic.append_left (h.walkIn c hu (h.base_mem c)) h0).append_right
    (h.walkIn c (h.base_mem c) hu)
  have h2 := ((hi.append_right p).append hi).symm
  simp only [mapWalk, append_nil, nil_append, ← Walk.append_assoc] at h1 h2 hi
  exact (h2.trans h1).trans hi

end WalkCover

/-- If indices of pieces which meet are equal or adjacent, they are joined by a walk as a cover
asks. -/
theorem exists_index_walk_of_adj {A : C → Set V}
    (hA : ∀ c d u, c ≠ d → u ∈ A c → u ∈ A d → K.Adj c d) (c d : C) (u : V) (hc : u ∈ A c)
    (hd : u ∈ A d) : ∃ q : K.Walk c d, ∀ x ∈ q.support, u ∈ A x := by
  rcases eq_or_ne c d with rfl | hne
  · exact ⟨.nil, fun x hx => by simp only [support_nil, List.mem_singleton] at hx; exact hx ▸ hc⟩
  · refine ⟨.cons (hA c d u hne hc hd) .nil, fun x hx => ?_⟩
    simp only [support_cons, support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption

end BordismPresentation
