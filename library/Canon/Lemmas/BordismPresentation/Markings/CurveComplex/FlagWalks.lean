/-
Homotopies of walks in the flag complex of a graph.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Iso

/-!
# Walks in a flag complex

The cells of a flag complex are the closed walks of length three.  Walks whose vertices are near
one vertex are homotopic to the walks through it, and a map which moves every vertex to a near one,
so that edges go to near pairs, moves a walk by a homotopy.

## Main results

* `BordismPresentation.FlagWalks.cone`: walks near one vertex.
* `BordismPresentation.FlagWalks.exists_moved`: moving the vertices of a walk.
* `BordismPresentation.FlagWalks.nil_of_lift`: closed walks which lift to a simply connected flag
  complex along a map of flag complexes.
-/

namespace BordismPresentation.FlagWalks

open SimpleGraph Walk

variable {V : Type*} {G : SimpleGraph V}

/-- The closed walks of length three, the two-cells of the flag complex. -/
def triangleCells (G : SimpleGraph V) (u : V) : Set (G.Walk u u) := {p | p.length = 3}

/-- Equal or adjacent vertices. -/
def Near (G : SimpleGraph V) (a b : V) : Prop := a = b ∨ G.Adj a b

/-- A vertex is near itself. -/
theorem Near.refl (a : V) : Near G a a := .inl rfl

/-- Nearness is symmetric. -/
theorem Near.symm {a b : V} (h : Near G a b) : Near G b a := h.imp Eq.symm fun k => k.symm

open Classical in
/-- The walk of length at most one between near vertices. -/
noncomputable def stepWalk {a b : V} (h : Near G a b) : G.Walk a b :=
  if e : a = b then Walk.nil.copy rfl e else .cons (h.resolve_left e) .nil

/-- The step from a vertex to itself is the empty walk. -/
@[simp] theorem stepWalk_self {a : V} (h : Near G a a) : stepWalk h = .nil := by
  simp [stepWalk]

/-- The step along an edge is the edge. -/
theorem stepWalk_of_adj {a b : V} (h : G.Adj a b) (h' : Near G a b) :
    stepWalk h' = .cons h .nil := by
  simp [stepWalk, h.ne]

/-- A step followed by the step back is null. -/
theorem stepWalk_back {a b : V} (h : Near G a b) (h' : Near G b a) :
    WalkHomotopic (triangleCells G) ((stepWalk h).append (stepWalk h')) .nil := by
  by_cases e : a = b
  · subst e
    rw [stepWalk_self]
    exact .refl _
  · have hab := h.resolve_left e
    rw [stepWalk_of_adj hab, stepWalk_of_adj hab.symm]
    exact .step_back hab

/-- An edge in front of a walk is a step in front of it. -/
theorem cons_eq_stepWalk {a b c : V} (h : G.Adj a b) (hn : Near G a b) (p : G.Walk b c) :
    Walk.cons h p = (stepWalk hn).append p := by
  rw [stepWalk_of_adj h, cons_append, nil_append]

/-- **Triangles.**  Two steps may be replaced by one between near vertices. -/
theorem stepWalk_comp {a b c : V} (hab : Near G a b) (hbc : Near G b c) (hac : Near G a c) :
    WalkHomotopic (triangleCells G) ((stepWalk hab).append (stepWalk hbc)) (stepWalk hac) := by
  by_cases h1 : a = b
  · subst h1
    simpa using WalkHomotopic.refl (F := triangleCells G) (stepWalk hac)
  by_cases h2 : b = c
  · subst h2
    simpa using WalkHomotopic.refl (F := triangleCells G) (stepWalk hac)
  by_cases h3 : a = c
  · subst h3
    simpa using stepWalk_back hab hbc
  rw [stepWalk_of_adj (hab.resolve_left h1), stepWalk_of_adj (hbc.resolve_left h2),
    stepWalk_of_adj (hac.resolve_left h3)]
  refine .of_append_reverse_nil (.of_mem ?_)
  simp [triangleCells]

/-- **Cones.**  A walk whose vertices are near `q` is homotopic to the walk through `q`. -/
theorem cone {q : V} : ∀ {u v : V} (p : G.Walk u v), (∀ x ∈ p.support, Near G x q) →
    ∀ (hu : Near G u q) (hv : Near G q v),
      WalkHomotopic (triangleCells G) p ((stepWalk hu).append (stepWalk hv))
  | _, _, .nil, _, hu, hv => (stepWalk_back hu hv).symm
  | _, _, @Walk.cons _ _ a b c hab p, hp, hu, hv => by
    have hb : Near G b q := hp b (List.mem_cons_of_mem _ p.start_mem_support)
    have h1 := WalkHomotopic.cons hab
      (cone p (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hb hv)
    refine h1.trans ?_
    rw [cons_eq_stepWalk hab (.inr hab), Walk.append_assoc]
    exact (stepWalk_comp _ hb hu).append_right _

/-- A closed walk whose vertices are near one vertex is null. -/
theorem cone_nil {q u : V} (p : G.Walk u u) (hp : ∀ x ∈ p.support, Near G x q) :
    WalkHomotopic (triangleCells G) p .nil :=
  (cone p hp (hp u p.start_mem_support) (hp u p.start_mem_support).symm).trans (stepWalk_back _ _)

/-- **Moved walks.**  Let every vertex of `S` be moved to a near one, so that for an edge in `S`
both images are near each other and the second is near the first vertex.  A walk in `S` is then
homotopic to a walk on the moved vertices, which carries no more weight. -/
theorem exists_moved (S : Set V) (f : V → V) (hid : ∀ a ∈ S, Near G a (f a))
    (hf : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → Near G (f a) (f b) ∧ Near G a (f b)) (w : V → ℕ) :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S),
      ∃ p' : G.Walk (f u) (f v), WalkHomotopic (triangleCells G) p
          (((stepWalk (hid u (hp u p.start_mem_support))).append p').append
            (stepWalk (hid v (hp v p.end_mem_support)).symm)) ∧
        (p'.support.map w).sum ≤ (p.support.map (w ∘ f)).sum
  | _, _, .nil, _ => ⟨.nil, by rw [append_nil]; exact (stepWalk_back _ _).symm, by simp⟩
  | _, _, @Walk.cons _ _ a b c h p, hp => by
    have ha : a ∈ S := hp a (List.mem_cons_self ..)
    have hp' : ∀ x ∈ p.support, x ∈ S := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hb : b ∈ S := hp' b p.start_mem_support
    obtain ⟨p', hp'h, hp'w⟩ := exists_moved S f hid hf w p hp'
    obtain ⟨hff, hdiag⟩ := hf a ha b hb h
    refine ⟨(stepWalk hff).append p', ?_, ?_⟩
    · refine (WalkHomotopic.cons h hp'h).trans ?_
      rw [cons_eq_stepWalk h (.inr h)]
      simp only [Walk.append_assoc]
      refine WalkHomotopic.append_right ?_ _
      refine WalkHomotopic.append_right ?_ _
      exact (stepWalk_comp _ _ hdiag).trans (stepWalk_comp (hid a ha) hff hdiag).symm
    · simp only [support_cons, List.map_cons, List.sum_cons, Function.comp_apply]
      by_cases e : f a = f b
      · have : ∀ {x y z : V} (e : x = y) (h : Near G x y) (q : G.Walk y z),
            ((stepWalk h).append q).support = q.support := by
          rintro x y z rfl h q
          simp
        rw [this e]
        exact hp'w.trans (Nat.le_add_left _ _)
      · rw [← cons_eq_stepWalk (hff.resolve_left e) hff, support_cons, List.map_cons, List.sum_cons]
        exact Nat.add_le_add_left hp'w _

variable {W : Type*} {K : SimpleGraph W}

/-- An isomorphism of graphs keeps the flag complex simply connected. -/
theorem isSimplyConnectedWith_of_iso (h : K.IsSimplyConnectedWith (triangleCells K)) (φ : K ≃g G) :
    G.IsSimplyConnectedWith (triangleCells G) :=
  h.of_iso φ fun _ c hc => (Walk.length_map _ c).trans hc

/-- A walk on which a map of graphs up to nearness has an edgewise section comes from a walk. -/
theorem exists_lift (f : W → V) (hf : ∀ a b, K.Adj a b → Near G (f a) (f b))
    (S : Set V) (L : S → W) (hL : ∀ a : S, f (L a) = a)
    (hadj : ∀ a b : S, G.Adj a b → K.Adj (L a) (L b)) :
    ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∈ S), (∀ x ∈ p.support, x ∈ S) →
      ∃ q : K.Walk (L ⟨u, hu⟩) (L ⟨v, hv⟩),
        (mapWalk f (fun a b h => stepWalk (hf a b h)) q).support = p.support
  | _, _, .nil, _, _, _ => ⟨.nil, by simp [SimpleGraph.mapWalk, hL]⟩
  | u, v, @Walk.cons _ _ _ w _ h p, hu, hv, hp => by
    have hw : w ∈ S := hp w (List.mem_cons_of_mem _ p.start_mem_support)
    obtain ⟨q, hq⟩ := exists_lift f hf S L hL hadj p hw hv fun x hx =>
      hp x (List.mem_cons_of_mem _ hx)
    refine ⟨.cons (hadj ⟨u, hu⟩ ⟨w, hw⟩ h) q, ?_⟩
    rw [SimpleGraph.mapWalk, stepWalk_of_adj (by rw [hL, hL]; exact h), Walk.cons_append,
      Walk.nil_append, Walk.support_cons, Walk.support_cons, hq, hL]

/-- **Lifts.**  A closed walk with an edgewise section to a flag complex in which all closed walks
are null is null, if edges go to near vertices. -/
theorem nil_of_lift (hK : ∀ a (q : K.Walk a a), WalkHomotopic (triangleCells K) q .nil)
    (f : W → V) (hf : ∀ a b, K.Adj a b → Near G (f a) (f b)) {u : V} (p : G.Walk u u)
    (S : Set V) (hp : ∀ x ∈ p.support, x ∈ S) (L : S → W) (hL : ∀ a : S, f (L a) = a)
    (hadj : ∀ a b : S, G.Adj a b → K.Adj (L a) (L b)) :
    WalkHomotopic (triangleCells G) p .nil := by
  have hu : u ∈ S := hp u p.start_mem_support
  obtain ⟨q, hq⟩ := exists_lift f hf S L hL hadj p hu hu hp
  have key : ∀ {a : V} (r : G.Walk a a), a = u → r.support = p.support →
      WalkHomotopic (triangleCells G) r .nil → WalkHomotopic (triangleCells G) p .nil := by
    rintro a r rfl e hr
    rwa [← Walk.ext_support e]
  refine key _ (hL ⟨u, hu⟩) hq (WalkHomotopic.mapWalk f _ (fun _ _ _ => stepWalk_back _ _)
    (fun a c hc => ?_) (hK _ q))
  match c, hc with
  | .cons h1 (.cons h2 (.cons h3 .nil)), _ =>
    simp only [SimpleGraph.mapWalk, Walk.append_nil]
    rw [Walk.append_assoc]
    exact ((stepWalk_comp _ _ (hf _ _ h3).symm).append_right _).trans (stepWalk_back _ _)
  | .nil, hc => simp [triangleCells] at hc
  | .cons _ .nil, hc => simp [triangleCells] at hc
  | .cons _ (.cons _ .nil), hc => simp [triangleCells] at hc
  | .cons _ (.cons _ (.cons _ (.cons _ _))), hc => simp [triangleCells] at hc

end BordismPresentation.FlagWalks
