/-
From a graph of disjointness to the graph of disjointness without parallel pairs, with copies.
-/
import Canon.Lemmas.BordismPresentation.Markings.CurveComplex.FlagWalks

/-!
# Avoiding parallel pairs

Let some edges of a graph `K` be parallel and let `N` consist of copies of the vertices, two
copies being adjacent when their vertices are by an edge which is not parallel.  If parallel pairs
have connected common links, triangles with two parallel sides have a common neighbour and the
links of `N` are connected, then `N` is connected and its flag complex has null loops as soon as
this holds for `K`.

## Main results

* `BordismPresentation.FlagWalks.blowUp_connected`, `blowUp_walkHomotopic_nil`.
-/

namespace BordismPresentation.FlagWalks

open SimpleGraph Walk

variable {C V : Type*} {K : SimpleGraph C} {P : C → C → Prop}

/-- The edges which are not parallel. -/
def thin (K : SimpleGraph C) (P : C → C → Prop) (hP : ∀ c d, P c d → P d c) : SimpleGraph C where
  Adj c d := K.Adj c d ∧ ¬ P c d
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun k => h.2 (hP _ _ k)⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Two sides of a triangle are homotopic to the third. -/
theorem triangle_homotopic {G : SimpleGraph V} {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj b c)
    (h3 : G.Adj a c) :
    WalkHomotopic (triangleCells G) (.cons h1 (.cons h2 .nil)) (.cons h3 .nil) :=
  .of_append_reverse_nil (.of_mem (by simp [triangleCells]))

/-- A vertex adjacent to two vertices and a walk of such vertices give homotopic detours. -/
theorem detour_homotopic {G : SimpleGraph V} {q r : V} :
    ∀ {y y' : V} (w : G.Walk y y'), (∀ z ∈ w.support, G.Adj q z ∧ G.Adj z r) →
      ∀ (h1 : G.Adj q y) (h2 : G.Adj y r) (h3 : G.Adj q y') (h4 : G.Adj y' r),
        WalkHomotopic (triangleCells G) (.cons h1 (.cons h2 .nil)) (.cons h3 (.cons h4 .nil))
  | _, _, .nil, _, _, _, _, _ => .refl _
  | y, y', @Walk.cons _ _ _ z _ e w, hw, h1, h2, h3, h4 => by
    obtain ⟨k1, k2⟩ := hw z (List.mem_cons_of_mem _ w.start_mem_support)
    refine .trans ?_ (detour_homotopic w (fun x hx => hw x (List.mem_cons_of_mem _ hx)) k1 k2 h3 h4)
    simpa using (((triangle_homotopic k1 e.symm h1).symm).append_right (.cons h2 .nil)).trans
      ((triangle_homotopic e.symm h2 k2).append_left (.cons k1 .nil))

/-- The common neighbours of parallel pairs, and what is known of them. -/
structure HasParallelLinks (K : SimpleGraph C) (P : C → C → Prop) (hP : ∀ c d, P c d → P d c) :
    Prop where
  /-- A vertex has a neighbour. -/
  exists_nbr : ∀ c, ∃ y, (thin K P hP).Adj c y
  /-- A parallel pair has a common neighbour. -/
  exists_common : ∀ c d, K.Adj c d → P c d → ∃ y, (thin K P hP).Adj c y ∧ (thin K P hP).Adj y d

/-- What is needed besides for null loops. -/
structure HasConnectedLinks (K : SimpleGraph C) (P : C → C → Prop) (hP : ∀ c d, P c d → P d c) :
    Prop extends HasParallelLinks K P hP where
  /-- An edge has a common neighbour. -/
  exists_third : ∀ c d, (thin K P hP).Adj c d →
    ∃ y, (thin K P hP).Adj c y ∧ (thin K P hP).Adj y d
  /-- The link of a vertex is connected. -/
  link : ∀ c y y', (thin K P hP).Adj c y → (thin K P hP).Adj c y' →
    ∃ w : (thin K P hP).Walk y y', ∀ z ∈ w.support, (thin K P hP).Adj c z
  /-- The common link of a parallel pair is connected. -/
  common_link : ∀ c d, K.Adj c d → P c d → ∀ y y', (thin K P hP).Adj c y →
    (thin K P hP).Adj y d → (thin K P hP).Adj c y' → (thin K P hP).Adj y' d →
    ∃ w : (thin K P hP).Walk y y', ∀ z ∈ w.support,
      (thin K P hP).Adj c z ∧ (thin K P hP).Adj z d
  /-- A triangle with two parallel sides has a common neighbour. -/
  triangle : ∀ c d e, K.Adj c d → K.Adj d e → K.Adj e c → P c d → P c e →
    ∃ z, (thin K P hP).Adj c z ∧ (thin K P hP).Adj d z ∧ (thin K P hP).Adj e z

variable {hP : ∀ c d, P c d → P d c}

open Classical in
/-- The detour over an edge of `K`. -/
noncomputable def HasParallelLinks.edgeWalk (h : HasParallelLinks K P hP) (c d : C)
    (e : K.Adj c d) : (thin K P hP).Walk c d :=
  if k : P c d then
    .cons (h.exists_common c d e k).choose_spec.1 (.cons (h.exists_common c d e k).choose_spec.2
      .nil)
  else .cons ⟨e, k⟩ .nil

/-- An edge which is not parallel is kept. -/
theorem HasParallelLinks.edgeWalk_of_not (h : HasParallelLinks K P hP) {c d : C}
    (e : (thin K P hP).Adj c d) : h.edgeWalk c d e.1 = .cons e .nil := by
  rw [HasParallelLinks.edgeWalk, dif_neg e.2]

/-- The detour passes through any common neighbour. -/
theorem HasConnectedLinks.edgeWalk_through (h : HasConnectedLinks K P hP) {c d z : C}
    (e : K.Adj c d) (h1 : (thin K P hP).Adj c z) (h2 : (thin K P hP).Adj z d) :
    WalkHomotopic (triangleCells (thin K P hP)) (h.edgeWalk c d e)
      (.cons h1 (.cons h2 .nil)) := by
  by_cases k : P c d
  · rw [HasParallelLinks.edgeWalk, dif_pos k]
    obtain ⟨y1, y2⟩ := (h.exists_common c d e k).choose_spec
    obtain ⟨w, hw⟩ := h.common_link c d e k _ z y1 y2 h1 h2
    exact detour_homotopic w hw _ _ _ _
  · rw [HasParallelLinks.edgeWalk, dif_neg k]
    exact (triangle_homotopic h1 h2 ⟨e, k⟩).symm

/-- **Null loops without parallel edges.** -/
theorem HasConnectedLinks.thin_walkHomotopic_nil (h : HasConnectedLinks K P hP)
    (hK : ∀ c (p : K.Walk c c), WalkHomotopic (triangleCells K) p .nil) {c : C}
    (p : (thin K P hP).Walk c c) : WalkHomotopic (triangleCells (thin K P hP)) p .nil := by
  let ι : thin K P hP →g K := ⟨id, fun k => k.1⟩
  have himg : ∀ {a b : C} (q : (thin K P hP).Walk a b),
      mapWalk id h.edgeWalk (q.map ι) = q := by
    intro a b q
    induction q with
    | nil => rfl
    | cons e q ih =>
      simp only [Walk.map_cons, SimpleGraph.mapWalk]
      change (h.edgeWalk _ _ e.1).append _ = _
      rw [ih, h.edgeWalk_of_not e, cons_append, nil_append]
  have hrev : ∀ a b (e : K.Adj a b), WalkHomotopic (triangleCells (thin K P hP))
      ((h.edgeWalk a b e).append (h.edgeWalk b a e.symm)) .nil := fun a b e => by
    by_cases k : P a b
    · obtain ⟨y, y1, y2⟩ := h.exists_common a b e k
      refine ((h.edgeWalk_through e y1 y2).append
        (h.edgeWalk_through e.symm y2.symm y1.symm)).trans ?_
      have := (WalkHomotopic.step_back (F := triangleCells (thin K P hP)) y2).append_left
        (.cons y1 .nil) |>.append_right (.cons y1.symm .nil)
      simp only [cons_append, nil_append] at this ⊢
      exact this.trans (.step_back y1)
    · rw [h.edgeWalk_of_not ⟨e, k⟩, h.edgeWalk_of_not ⟨e.symm, fun k' => k (hP _ _ k')⟩]
      exact .step_back _
  have hcell : ∀ a, ∀ q ∈ triangleCells K a,
      WalkHomotopic (triangleCells (thin K P hP)) (mapWalk id h.edgeWalk q) .nil := by
    intro a q hq
    match q, hq with
    | @Walk.cons _ _ _ d _ e1 (@Walk.cons _ _ _ f _ e2 (.cons e3 .nil)), _ =>
      simp only [SimpleGraph.mapWalk, append_nil]
      -- a common neighbour of the three, or none parallel
      by_cases hz : ∃ z, (thin K P hP).Adj a z ∧ (thin K P hP).Adj d z ∧ (thin K P hP).Adj f z
      · obtain ⟨z, za, zd, zf⟩ := hz
        refine ((h.edgeWalk_through e1 za zd.symm).append
          ((h.edgeWalk_through e2 zd zf.symm).append (h.edgeWalk_through e3 zf za.symm))).trans ?_
        exact cone_nil (q := z) _ fun x hx => by
          simp only [cons_append, nil_append, support_cons, support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [.inr za, .inl rfl, .inr zd, .inl rfl, .inr zf, .inl rfl, .inr za]
      · have n12 : ¬ (P a d ∧ P a f) := fun k => hz (h.triangle a d f e1 e2 e3 k.1 k.2)
        have n13 : ¬ (P d a ∧ P d f) := fun k => hz (by
          obtain ⟨z, z1, z2, z3⟩ := h.triangle d f a e2 e3 e1 k.2 k.1
          exact ⟨z, z3, z1, z2⟩)
        have n23 : ¬ (P f a ∧ P f d) := fun k => hz (by
          obtain ⟨z, z1, z2, z3⟩ := h.triangle f a d e3 e1 e2 k.1 k.2
          exact ⟨z, z2, z3, z1⟩)
        by_cases kad : P a d
        · have t2 : (thin K P hP).Adj d f := ⟨e2, fun k => n13 ⟨hP _ _ kad, k⟩⟩
          have t3 : (thin K P hP).Adj f a := ⟨e3, fun k => n12 ⟨kad, hP _ _ k⟩⟩
          refine ((h.edgeWalk_through e1 t3.symm t2.symm).append_right _).trans ?_
          rw [h.edgeWalk_of_not t2, h.edgeWalk_of_not t3]
          exact cone_nil (q := f) _ fun x hx => by
            simp only [cons_append, nil_append, support_cons, support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            exacts [.inr t3.symm, .inl rfl, .inr t2, .inl rfl, .inr t3.symm]
        have t1 : (thin K P hP).Adj a d := ⟨e1, kad⟩
        by_cases kdf : P d f
        · have t3 : (thin K P hP).Adj f a := ⟨e3, fun k => n23 ⟨k, hP _ _ kdf⟩⟩
          refine (((h.edgeWalk_through e2 t1.symm t3.symm).append_right _).append_left _).trans ?_
          rw [h.edgeWalk_of_not t1, h.edgeWalk_of_not t3]
          exact cone_nil (q := a) _ fun x hx => by
            simp only [cons_append, nil_append, support_cons, support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            exacts [.inl rfl, .inr t1.symm, .inl rfl, .inr t3, .inl rfl]
        have t2 : (thin K P hP).Adj d f := ⟨e2, kdf⟩
        by_cases kfa : P f a
        · refine (((h.edgeWalk_through e3 t2.symm t1.symm).append_left _).append_left _).trans ?_
          rw [h.edgeWalk_of_not t1, h.edgeWalk_of_not t2]
          exact cone_nil (q := d) _ fun x hx => by
            simp only [cons_append, nil_append, support_cons, support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            exacts [.inr t1, .inl rfl, .inr t2.symm, .inl rfl, .inr t1]
        rw [h.edgeWalk_of_not t1, h.edgeWalk_of_not t2, h.edgeWalk_of_not ⟨e3, kfa⟩]
        exact .of_mem rfl
    | .nil, hc => simp [triangleCells] at hc
    | .cons _ .nil, hc => simp [triangleCells] at hc
    | .cons _ (.cons _ .nil), hc => simp [triangleCells] at hc
    | .cons _ (.cons _ (.cons _ (.cons _ _))), hc => simp [triangleCells] at hc
  have := WalkHomotopic.mapWalk id h.edgeWalk hrev hcell (hK c (p.map ι))
  rwa [himg] at this

variable {N : SimpleGraph V} {π : V → C} {σ : C → V}

/-- Copies with adjacency read below. -/
structure IsBlowUp (N : SimpleGraph V) (G : SimpleGraph C) (π : V → C) (σ : C → V) : Prop where
  /-- Adjacency is read below. -/
  adj_iff : ∀ q r, N.Adj q r ↔ G.Adj (π q) (π r)
  /-- Every vertex has its copy. -/
  proj : ∀ c, π (σ c) = c

/-- **The copies are connected.** -/
theorem blowUp_connected (hN : IsBlowUp N (thin K P hP) π σ) (h : HasParallelLinks K P hP)
    (hK : K.Connected) : N.Connected := by
  have := hK.nonempty
  have : Nonempty V := this.map σ
  have hlift : ∀ {c d : C}, (thin K P hP).Adj c d → N.Adj (σ c) (σ d) := fun k =>
    (hN.adj_iff _ _).2 (by rwa [hN.proj, hN.proj])
  have hσ : ∀ {c d : C}, K.Reachable c d → N.Reachable (σ c) (σ d) := by
    rintro c d ⟨p⟩
    exact ⟨(mapWalk id h.edgeWalk p).map ⟨σ, hlift⟩⟩
  have hfib : ∀ q, N.Reachable q (σ (π q)) := fun q => by
    obtain ⟨y, hy⟩ := h.exists_nbr (π q)
    exact ((hN.adj_iff q (σ y)).2 (by rwa [hN.proj])).reachable.trans (hlift hy.symm).reachable
  exact ⟨fun q r => (hfib q).trans ((hσ (hK (π q) (π r))).trans (hfib r).symm)⟩

/-- **The loops of the copies are null.** -/
theorem blowUp_walkHomotopic_nil (hN : IsBlowUp N (thin K P hP) π σ)
    (h : HasConnectedLinks K P hP)
    (hK : ∀ c (p : K.Walk c c), WalkHomotopic (triangleCells K) p .nil) {q : V}
    (p : N.Walk q q) : WalkHomotopic (triangleCells N) p .nil := by
  let π' : N →g thin K P hP := ⟨π, fun k => (hN.adj_iff _ _).1 k⟩
  let σ' : thin K P hP →g N := ⟨σ, fun k => (hN.adj_iff _ _).2 (by rwa [hN.proj, hN.proj])⟩
  have hnull : WalkHomotopic (triangleCells N) ((p.map π').map σ') .nil := by
    have := WalkHomotopic.mapWalk (G := thin K P hP) (K := triangleCells N) σ'
      (fun a b k => .cons (σ'.map_adj k) .nil) (fun _ _ _ => .step_back _)
      (fun a c hc => .of_mem (by
        rw [mapWalk_eq_map]; exact (Walk.length_map _ c).trans hc))
      (h.thin_walkHomotopic_nil hK (p.map π'))
    rwa [mapWalk_eq_map] at this
  -- a copy and its vertex differ by a detour through any common neighbour
  have hind : ∀ {a : V} {y y' : V} (h1 : N.Adj a y) (h2 : N.Adj y (σ (π a))) (h3 : N.Adj a y')
      (h4 : N.Adj y' (σ (π a))), WalkHomotopic (triangleCells N)
        (.cons h1 (.cons h2 .nil)) (.cons h3 (.cons h4 .nil)) := by
    intro a y y' h1 h2 h3 h4
    have hbelow : ∀ {z}, (thin K P hP).Adj (π a) z → N.Adj a (σ z) ∧ N.Adj (σ z) (σ (π a)) :=
      fun {z} k => ⟨(hN.adj_iff _ _).2 (by rwa [hN.proj]),
        (hN.adj_iff _ _).2 (by rw [hN.proj, hN.proj]; exact k.symm)⟩
    have e1 := (hN.adj_iff _ _).1 h1
    have e3 := (hN.adj_iff _ _).1 h3
    obtain ⟨u, u1, u2⟩ := h.exists_third _ _ e1
    obtain ⟨u', u1', u2'⟩ := h.exists_third _ _ e3
    obtain ⟨w, hw⟩ := h.link (π a) u u' u1 u1'
    have hu : N.Adj y (σ u) := (hN.adj_iff _ _).2 (by rw [hN.proj]; exact u2.symm)
    have hu' : N.Adj (σ u') y' := (hN.adj_iff _ _).2 (by rw [hN.proj]; exact u2')
    refine detour_homotopic (.cons hu ((w.map σ').append (.cons hu' .nil))) (fun z hz => ?_)
      h1 h2 h3 h4
    simp only [support_cons, List.mem_cons, mem_support_append_iff, support_nil, List.not_mem_nil,
      or_false, Walk.support_map, List.mem_map] at hz
    rcases hz with rfl | ⟨x, hx, rfl⟩ | rfl | rfl
    exacts [⟨h1, h2⟩, hbelow (hw x hx), hbelow (hw _ w.end_mem_support), ⟨h3, h4⟩]
  choose y hy using h.exists_nbr
  let H : ∀ a, N.Walk a (σ (π a)) := fun a =>
    .cons ((hN.adj_iff a (σ (y (π a)))).2 (by rw [hN.proj]; exact hy _))
      (.cons ((hN.adj_iff (σ (y (π a))) (σ (π a))).2 (by rw [hN.proj, hN.proj]; exact (hy _).symm))
        .nil)
  have key : ∀ {a b : V} (w : N.Walk a b), WalkHomotopic (triangleCells N)
      (w.append (H b)) ((H a).append ((w.map π').map σ')) := by
    intro a b w
    induction w with
    | nil =>
      simp only [Walk.map_nil, nil_append]
      exact .of_eq (append_nil _).symm
    | @cons a c b e w ih =>
      refine (WalkHomotopic.cons e ih).trans ?_
      obtain ⟨u, u1, u2⟩ := h.exists_third _ _ ((hN.adj_iff _ _).1 e)
      have au : N.Adj a (σ u) := (hN.adj_iff _ _).2 (by rwa [hN.proj])
      have au' : N.Adj (σ u) (σ (π a)) :=
        (hN.adj_iff _ _).2 (by rw [hN.proj, hN.proj]; exact u1.symm)
      have cu : N.Adj c (σ u) := (hN.adj_iff _ _).2 (by rw [hN.proj]; exact u2.symm)
      have cu' : N.Adj (σ u) (σ (π c)) := (hN.adj_iff _ _).2 (by rwa [hN.proj, hN.proj])
      have e' : N.Adj (σ (π a)) (σ (π c)) := σ'.map_adj (π'.map_adj e)
      have m : WalkHomotopic (triangleCells N) (.cons e (.cons cu (.cons cu' .nil)))
          (.cons au (.cons au' (.cons e' .nil))) := by
        refine .of_append_reverse_nil (cone_nil (q := σ u) _ fun x hx => ?_)
        simp only [Walk.reverse_cons, Walk.reverse_nil, cons_append, nil_append, support_cons,
          support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [.inr au, .inr cu, .inl rfl, .inr cu'.symm, .inr au'.symm, .inl rfl, .inr au]
      have m1 : WalkHomotopic (triangleCells N) (.cons e (H c))
          ((H a).append (.cons e' .nil)) :=
        (WalkHomotopic.cons e (hind _ _ cu cu')).trans
          (m.trans ((hind au au' _ _).append_right (.cons e' .nil)))
      have := m1.append_right ((w.map π').map σ')
      simp only [Walk.map_cons, ← Walk.append_assoc, cons_append, nil_append] at this ⊢
      exact this
  have k := ((key p).trans (hnull.append_left _)).append_right (H q).reverse
  rw [append_nil] at k
  refine .trans ?_ (k.trans (WalkHomotopic.append_reverse_nil _))
  have := (WalkHomotopic.append_reverse_nil (F := triangleCells N) (H q)).append_left p
  rw [append_nil, Walk.append_assoc] at this
  exact this.symm

end BordismPresentation.FlagWalks
