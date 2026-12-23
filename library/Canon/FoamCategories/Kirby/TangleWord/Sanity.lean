/-
Tests for framed tangle diagrams with named components.
-/
import Canon.FoamCategories.Kirby.TangleWord
import Canon.Diagram.RegularIsotopy.Sanity
import Canon.Lemmas.FurtherNotions.TangleMaps
import Mathlib.Tactic.NormNum.Eq

/-!
# Tests for framed tangle diagrams

* The straight strand, the round circle, the kinked strands, a circle clasping a strand and the Hopf
  link are framed tangles; two circles with one name, an unnamed circle and a missing name are not.
* Framed isotopy straightens zigzags and bends straight strands, exchanges the two curls of one
  sign, and keeps the signed number of crossings between any two components, so a kink is not
  removed, the two signs differ and a crossing between different components is not changed.
* Two opposite crossings cancel, and a strand moves across the crossing of two others exactly when
  the three do not lie above one another in a cycle; the bracket is an invariant.
* Parallel strands alternate, the first running along the original.  A crossing is cabled to a
  grid with the same strand above, a cup and a cap to nested ones, the other strands to parallel
  ones, and the result leads between the cabled words.
-/

namespace FoamCat.TangleWordTest

open Diagram.Layered

/-- The circle of the first component: a cup and a cap. -/
def circleLayers : List (TangleLayer 1) :=
  [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])]

/-- A strand with a curl on its right. -/
def curlLayers (over : Bool) : List (TangleLayer 0) :=
  [([(none, true)], .cup (none, true), []),
    ([], .cross (none, true) (none, true) over, [(none, false)]),
    ([(none, true)], .cap (none, false), [])]

/-- A strand with a curl on its left. -/
def curlLayersLeft (over : Bool) : List (TangleLayer 0) :=
  [([], .cup (none, false), [(none, true)]),
    ([(none, false)], .cross (none, true) (none, true) over, []),
    ([], .cap (none, true), [(none, true)])]

/-- A property of the segments of a list of at most `n` layers with at most `n` segments each
holds if it holds at the places below `n`. -/
theorem forall_follows {r : ℕ} {ls : List (TangleLayer r)} (n : ℕ)
    (hlen : ls.length ≤ n) (hwide : ∀ j < n, ((ls[j]?).map fun l =>
      decide ((layerSegments l j).length ≤ n)).getD true = true)
    (P : ℕ × ℕ → ℕ × ℕ → Prop)
    (h : ∀ j m j' m' : Fin n,
      ((segmentAt ls (j.val, m.val)).map (·.head)).isSome →
      (segmentAt ls (j.val, m.val)).map (·.head) =
        (segmentAt ls (j'.val, m'.val)).map (·.tail) →
      P (j.val, m.val) (j'.val, m'.val)) :
    ∀ s t, Follows ls s t → P s t := by
  have bound : ∀ s σ, segmentAt ls s = some σ → s.1 < n ∧ s.2 < n := by
    rintro ⟨j, m⟩ σ hσ
    simp only [segmentAt, Option.bind_eq_some_iff] at hσ
    obtain ⟨l, hl, hm⟩ := hσ
    obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.1 hl
    obtain ⟨hm', -⟩ := List.getElem?_eq_some_iff.1 hm
    refine ⟨show j < n by omega, ?_⟩
    have := hwide j (by omega)
    simp only [hl, Option.map_some, Option.getD_some, decide_eq_true_eq] at this
    exact lt_of_lt_of_le hm' this
  rintro ⟨j, m⟩ ⟨j', m'⟩ ⟨σ, τ, hσ, hτ, e⟩
  exact h ⟨j, (bound _ _ hσ).1⟩ ⟨m, (bound _ _ hσ).2⟩ ⟨j', (bound _ _ hτ).1⟩
    ⟨m', (bound _ _ hτ).2⟩
    (by simp [hσ]) (by simp [hσ, hτ, e])

/-- The places of the segments of two layers with one segment each. -/
theorem circle_places {s : ℕ × ℕ} {σ : Segment 1} (h : segmentAt circleLayers s = some σ) :
    s = (0, 0) ∨ s = (1, 0) := by
  obtain ⟨_ | _ | j, _ | m⟩ := s
  all_goals first
    | simp; done
    | simp [segmentAt, circleLayers, layerSegments, Piece.cup, Piece.cap] at h

/-- The round circle of the first component. -/
theorem exists_circle : ∃ T : FramedTangle 1 [] [], T.layers = circleLayers := by
  refine ⟨⟨circleLayers, by simp [circleLayers, IsPath, Layer.dom, Layer.cod, Piece.dom,
      Piece.cod, Piece.cup, Piece.cap, TangleStrand.reverse],
    fun i => ⟨[(0, 0), (1, 0)], ⟨by simp, by simp, ?_, ?_⟩, ?_⟩, fun path hp => ?_⟩, rfl⟩
  · obtain rfl := Subsingleton.elim i 0
    simp [segmentAt, circleLayers, layerSegments, Piece.cup, Piece.cap, Segment.ofUpward]
  · simp [Follows, segmentAt, circleLayers, layerSegments, Piece.cup, Piece.cap,
      Segment.ofUpward]
  · intro s σ h _
    rcases circle_places h with rfl | rfl <;> simp
  · obtain ⟨hne, -, hseg, -⟩ := hp
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨σ, h, hn⟩ := hseg _ hs
    rcases circle_places h with rfl | rfl <;>
      simp [segmentAt, circleLayers, layerSegments, Piece.cup, Piece.cap, Segment.ofUpward] at h <;>
      simp [← h] at hn

/-- Value: the round circle has the two circuits that start at its one or its other segment; a
circle run through twice is none. -/
theorem isCircuit_circle_iff (path : List (ℕ × ℕ)) : IsCircuit circleLayers 0 path ↔
    path = [(0, 0), (1, 0)] ∨ path = [(1, 0), (0, 0)] := by
  constructor
  · rintro ⟨⟨-, hnd, hseg, -⟩, hall⟩
    have hp : path.Perm [(0, 0), (1, 0)] := by
      refine (List.perm_ext_iff_of_nodup hnd (by simp)).2 fun s => ⟨fun hs => ?_, fun hs => ?_⟩
      · obtain ⟨σ, h, -⟩ := hseg s hs
        rcases circle_places h with rfl | rfl <;> simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact hall _ _ rfl rfl
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hp.length_eq
    have ha := hp.subset (List.mem_cons_self (a := a) (l := [b]))
    have hb := hp.subset (List.mem_cons_of_mem a (List.mem_cons_self (a := b) (l := [])))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hnd ⊢
  · rintro (rfl | rfl) <;> refine ⟨⟨by simp, by simp, ?_, ?_⟩, fun s σ h _ => ?_⟩
    all_goals first
      | (rcases circle_places h with rfl | rfl <;> simp)
      | simp [Follows, segmentAt, circleLayers, layerSegments, Piece.cup, Piece.cap,
          Segment.ofUpward]

/-- A straight strand. -/
theorem exists_strand : ∃ T : FramedTangle 0 [true] [true], T.layers = [] := by
  refine ⟨⟨[], rfl, fun i => i.elim0, fun path hp => ?_⟩, rfl⟩
  obtain ⟨hne, -, hseg, -⟩ := hp
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨σ, h, -⟩ := hseg _ hs
  simp [segmentAt] at h

/-- Segments that follow one another with a growing rank make up no closed curve. -/
theorem not_isCycle_of_rank {r : ℕ} (ls : List (TangleLayer r)) (rank : ℕ × ℕ → ℕ)
    (h : ∀ s t, Follows ls s t → rank s < rank t) (c : Option (Fin r)) (path : List (ℕ × ℕ)) :
    ¬ IsCycle ls c path := by
  rintro ⟨hne, -, -, hch⟩
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have : IsTrans (ℕ × ℕ) fun s t => rank s < rank t := ⟨fun _ _ _ => lt_trans⟩
  have hp := (hch.imp h).pairwise
  simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.pairwise_cons] at hp
  exact lt_irrefl _ (hp.1 a (by simp))

/-- The rank of a segment of either curl along the strand. -/
def curlRank (left : Bool) (s : ℕ × ℕ) : ℕ :=
  ((if left then [[4, 0], [3, 5, 1], [2, 6]] else [[0, 4], [1, 5, 3], [6, 2]]).getD s.1 []).getD
    s.2 0

/-- A strand with a curl on its right is a framed tangle, whatever the crossing. -/
theorem exists_curl (over : Bool) :
    ∃ T : FramedTangle 0 [true] [true], T.layers = curlLayers over :=
  ⟨⟨curlLayers over, ⟨rfl, rfl, rfl, rfl⟩, fun i => i.elim0,
    not_isCycle_of_rank _ (curlRank false)
      (forall_follows 3 (le_refl 3) (by cases over <;> decide) _
        (by cases over <;> decide)) none⟩, rfl⟩

/-- A strand with a curl on its left is a framed tangle, whatever the crossing. -/
theorem exists_curl_left (over : Bool) :
    ∃ T : FramedTangle 0 [true] [true], T.layers = curlLayersLeft over :=
  ⟨⟨curlLayersLeft over, ⟨rfl, rfl, rfl, rfl⟩, fun i => i.elim0,
    not_isCycle_of_rank _ (curlRank true)
      (forall_follows 3 (le_refl 3) (by cases over <;> decide) _
        (by cases over <;> decide)) none⟩, rfl⟩

/-- Two circles do not share one name. -/
theorem not_exists_two_circles :
    ¬ ∃ T : FramedTangle 1 [] [], T.layers = circleLayers ++ circleLayers := by
  rintro ⟨T, hT⟩
  obtain ⟨path, ⟨-, -, -, hch⟩, hall⟩ := T.exists_circuit 0
  rw [hT] at hch hall
  have h0 := hall (0, 0) _ rfl rfl
  have h2 := hall (2, 0) _ rfl rfl
  have key : ∀ s t, Follows (circleLayers ++ circleLayers) s t → (s.1 < 2 ↔ t.1 < 2) :=
    forall_follows 4 (le_refl 4) (by decide) _ (by decide)
  have : IsTrans (ℕ × ℕ) fun s t => (s.1 < 2 ↔ t.1 < 2) := ⟨fun _ _ _ => Iff.trans⟩
  have hp := (List.pairwise_append.1 (hch.imp key).pairwise).1
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h0)
  have hc : ∀ x ∈ c :: l, (c.1 < 2 ↔ x.1 < 2) := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · exact (List.pairwise_cons.1 hp).1 x hx
  have := (hc _ h0).symm.trans (hc _ h2)
  simp at this

/-- A circle without a name is not allowed. -/
theorem not_exists_unnamed_circle : ¬ ∃ T : FramedTangle 0 [] [],
    T.layers = [([], .cup (none, true), []), ([], .cap (none, false), [])] := by
  rintro ⟨T, hT⟩
  refine T.not_isCycle_none [(0, 0), (1, 0)] ?_
  rw [hT]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp [segmentAt, layerSegments, Piece.cup, Piece.cap, Segment.ofUpward]
  · simp [Follows, segmentAt, layerSegments, Piece.cup, Piece.cap, Segment.ofUpward]

/-- Without layers the bottom and the top ends agree. -/
theorem ends_eq_of_layers_eq_nil : ∀ (u v : List Bool) (T : FramedTangle 0 u v),
    T.layers = [] → u = v := fun u v T h => by
  have e := T.isPath
  rw [h] at e
  exact List.map_injective_iff.2 (fun _ _ => congrArg Prod.snd) e

/-- A cup leads from no ends to two ends, the first directed upwards, and not back. -/
theorem exists_cup :
    (∃ T : FramedTangle 0 [] [true, false], T.layers = [([], .cup (none, true), [])]) ∧
      ¬ ∃ T : FramedTangle 0 [true, false] [], T.layers = [([], .cup (none, true), [])] := by
  refine ⟨⟨⟨[([], .cup (none, true), [])], ⟨rfl, rfl⟩, fun i => i.elim0,
    not_isCycle_of_rank _ (fun _ => 0)
      (forall_follows 1 (le_refl 1) (by decide) _ (by decide)) none⟩, rfl⟩, ?_⟩
  rintro ⟨T, h⟩
  have e := T.isPath
  rw [h] at e
  exact List.cons_ne_nil _ _ e.1

/-- Each of the names is borne by some curve. -/
theorem layers_ne_nil {r : ℕ} {u v : List Bool} (T : FramedTangle (r + 1) u v) :
    T.layers ≠ [] := by
  intro h
  obtain ⟨path, ⟨hne, -, hseg, -⟩, -⟩ := T.exists_circuit 0
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨σ, h', -⟩ := hseg _ hs
  simp [segmentAt, h] at h'

/-- The weight of a piece among the crossings of the components `c` and `d`. -/
def mutualSign {r : ℕ} (c d : Option (Fin r)) : Piece (TangleStrand r) PEmpty.{1} → ℤ
  | .inr (.inr (.inr (x, y, over))) =>
    if x.1 = c ∧ y.1 = d ∨ x.1 = d ∧ y.1 = c then
      (if over then 1 else -1) * (if x.2 = y.2 then 1 else -1) else 0
  | _ => 0

/-- The signed number of crossings of the components `c` and `d`: the writhe of `c` with itself
for `d = c`. -/
def mutualWrithe {r : ℕ} (c d : Option (Fin r)) (ls : List (TangleLayer r)) : ℤ :=
  (ls.map fun l => mutualSign c d l.2.1).sum

/-- A step of framed isotopy keeps the signed number of crossings of two components. -/
theorem mutualWrithe_eq_of_step {r : ℕ} (c d : Option (Fin r)) {ls ls' : List (TangleLayer r)}
    (h : TangleStep ls ls') : mutualWrithe c d ls = mutualWrithe c d ls' := by
  rcases h with h | ⟨B, C, M, M', p, q, ⟨x, over, rfl, rfl⟩, rfl, rfl⟩
  · show RegularIsotopySanity.total (mutualSign c d) ls =
      RegularIsotopySanity.total (mutualSign c d) ls'
    refine RegularIsotopySanity.total_eq_of_step _ _ _ _ ?_ ?_ (fun _ => ⟨rfl, rfl⟩) h ?_
    · rintro ⟨a, da⟩ ⟨b, db⟩ over
      by_cases ha : a = c ∧ b = d ∨ a = d ∧ b = c
      · have hb : b = c ∧ a = d ∨ b = d ∧ a = c := by tauto
        cases over <;> cases da <;> cases db <;> simp [mutualSign, Piece.cross, ha, hb]
      · have hb : ¬ (b = c ∧ a = d ∨ b = d ∧ a = c) := by tauto
        simp [mutualSign, Piece.cross, ha, hb]
    · rintro ⟨a, da⟩ ⟨b, db⟩ over
      by_cases ha : a = c ∧ b = d ∨ a = d ∧ b = c
      · have hb : b = c ∧ a = d ∨ b = d ∧ a = c := by tauto
        cases over <;> cases da <;> cases db <;>
          simp [mutualSign, Piece.cross, TangleStrand.reverse, ha, hb]
      · have hb : ¬ (b = c ∧ a = d ∨ b = d ∧ a = c) := by tauto
        simp [mutualSign, Piece.cross, TangleStrand.reverse, ha, hb]
    · refine List.sum_eq_zero fun n hn => ?_
      obtain ⟨⟨p, g, q⟩, -, rfl⟩ := List.mem_map.1 hn
      rcases g with f | g
      · exact f.elim
      · rfl
  · simp [mutualWrithe, mutualSign,
      Layer.whisker, Piece.cross, Piece.cup, Piece.cap]

/-- **Framed isotopy keeps the signed number of crossings of any two components.** -/
theorem mutualWrithe_eq : ∀ (r : ℕ) (u v : List Bool) (T T' : FramedTangle r u v)
    (c d : Option (Fin r)), T.IsFramedIsotopic T' →
    mutualWrithe c d T.layers = mutualWrithe c d T'.layers :=
  fun _ u v _ _ c d h => congrArg (Quot.lift
    (fun T : FramedTangle _ u v => mutualWrithe c d T.layers)
    fun _ _ h => mutualWrithe_eq_of_step c d h) (Quot.eqvGen_sound h)

/-- The two curls with one crossing are framed isotopic. -/
theorem isFramedIsotopic_curls (over : Bool) (T T' : FramedTangle 0 [true] [true])
    (h : T.layers = curlLayers over) (h' : T'.layers = curlLayersLeft over) :
    T.IsFramedIsotopic T' :=
  .rel _ _ (Or.inr ⟨[], [], curlLayers over, curlLayersLeft over, [], [],
    ⟨(none, true), over, rfl, rfl⟩, by simp [h, curlLayers, Layer.whisker],
    by simp [h', curlLayersLeft, Layer.whisker]⟩)

/-- The two curls with one crossing are framed isotopic also beside other strands, `a` on the left
and `b` on the right. -/
theorem isFramedIsotopic_curls_beside (over : Bool) (a b : List Bool)
    (T T' : FramedTangle 0 (a ++ true :: b) (a ++ true :: b))
    (h : T.layers = (curlLayers over).map
      (Layer.whisker (a.map fun x => (none, x)) (b.map fun x => (none, x))))
    (h' : T'.layers = (curlLayersLeft over).map
      (Layer.whisker (a.map fun x => (none, x)) (b.map fun x => (none, x)))) :
    T.IsFramedIsotopic T' :=
  .rel _ _ (Or.inr ⟨[], [], curlLayers over, curlLayersLeft over,
    a.map fun x => (none, x), b.map fun x => (none, x), ⟨(none, true), over, rfl, rfl⟩,
    by simp [h], by simp [h']⟩)

/-- A kink is not removed, and the kinks of the two signs differ. -/
theorem not_isFramedIsotopic_curl (over : Bool) (T T' : FramedTangle 0 [true] [true])
    (h : T.layers = curlLayers over) (h' : T'.layers = [] ∨ T'.layers = curlLayers (!over)) :
    ¬ T.IsFramedIsotopic T' := fun hi => by
  have e := mutualWrithe_eq 0 _ _ T T' none none hi
  rcases h' with h' | h' <;> cases over <;>
    simp [h, h', mutualWrithe, curlLayers, mutualSign, Piece.cross,
      Piece.cup, Piece.cap] at e

/-- A circle about a strand: with `over` the two are linked, without it the strand lies above at
both crossings. -/
def claspedStrand (over : Bool) : List (TangleLayer 1) :=
  [([(none, true)], .cup (some 0, true), []),
    ([], .cross (none, true) (some 0, true) true, [(some 0, false)]),
    ([], .cross (some 0, true) (none, true) over, [(some 0, false)]),
    ([(none, true)], .cap (some 0, false), [])]

/-- A circle about a strand is a framed tangle. -/
theorem exists_claspedStrand (over : Bool) :
    ∃ T : FramedTangle 1 [true] [true], T.layers = claspedStrand over := by
  refine ⟨⟨claspedStrand over, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    fun i => ⟨[(0, 1), (1, 1), (2, 0), (3, 1), (2, 2), (1, 2)],
      ⟨by simp, by simp, ?_, ?_⟩, ?_⟩, fun path hp => ?_⟩, rfl⟩
  · obtain rfl := Subsingleton.elim i 0
    simp [segmentAt, claspedStrand, layerSegments, Piece.cup, Piece.cap, Piece.cross,
      Segment.ofUpward]
  · simp [Follows, segmentAt, claspedStrand, layerSegments, Piece.cup, Piece.cap, Piece.cross,
      Segment.ofUpward, Piece.dom, Piece.cod]
  · rintro ⟨_ | _ | _ | _ | j, _ | _ | _ | m⟩ σ h hi <;>
      simp [segmentAt, claspedStrand, layerSegments, Piece.cup, Piece.cap, Piece.cross,
        Segment.ofUpward] at h <;> simp [← h] at hi ⊢
  · obtain ⟨hne, -, hseg, hch⟩ := hp
    have key : ∀ s t, Follows (claspedStrand over) s t →
        (segmentAt (claspedStrand over) s).map (fun σ => σ.strand.1) = some none → s.1 < t.1 :=
      forall_follows 4 (le_refl 4) (by cases over <;> decide) _ (by cases over <;> decide)
    have hmem : ∀ s ∈ path ++ path.take 1, (segmentAt (claspedStrand over) s).map
        (fun σ => σ.strand.1) = some none := by
      intro s hs
      obtain ⟨σ, h, e⟩ := hseg s (by
        rcases List.mem_append.1 hs with hs | hs
        exacts [hs, List.mem_of_mem_take hs])
      rw [h, Option.map_some, e]
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    have : IsTrans (ℕ × ℕ) fun s t => s.1 < t.1 := ⟨fun _ _ _ => lt_trans⟩
    have hp := (hch.imp_of_mem_imp (fun s t hs _ h => key s t h (hmem s hs))).pairwise
    simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.pairwise_cons] at hp
    exact lt_irrefl _ (hp.1 a (by simp))

/-- The crossings of two different components are not changed: a circle linked with a strand
is not isotopic to one that is not. -/
theorem not_isFramedIsotopic_claspedStrand : ∀ T T' : FramedTangle 1 [true] [true],
    T.layers = claspedStrand true → T'.layers = claspedStrand false →
    ¬ T.IsFramedIsotopic T' := fun T T' h h' hi => by
  have e := mutualWrithe_eq 1 _ _ T T' none (some 0) hi
  simp [h, h', mutualWrithe, claspedStrand, mutualSign, Piece.cross, Piece.cup, Piece.cap] at e

/-- The Hopf link as the closure of a braid on two strands, with `over` the positive one: the two
strands that close the braid run beside its crossings. -/
def hopfBraidLayers (over : Bool) : List (TangleLayer 2) :=
  [([], .cup (some 0, true), []), ([(some 0, true)], .cup (some 1, true), [(some 0, false)]),
    ([], .cross (some 0, true) (some 1, true) over, [(some 1, false), (some 0, false)]),
    ([], .cross (some 1, true) (some 0, true) over, [(some 1, false), (some 0, false)]),
    ([(some 0, true)], .cap (some 1, false), [(some 0, false)]), ([], .cap (some 0, false), [])]

/-- The Hopf link is a framed tangle without ends, with two components. -/
theorem exists_hopfBraid (over : Bool) :
    ∃ T : FramedTangle 2 [] [], T.layers = hopfBraidLayers over := by
  have places : ∀ s σ, segmentAt (hopfBraidLayers over) s = some σ → σ.strand.1 = some 0 ∧
      s ∈ [(0, 0), (1, 0), (2, 0), (3, 1), (4, 0), (5, 0), (4, 2), (3, 3), (2, 3), (1, 2)] ∨
      σ.strand.1 = some 1 ∧ s ∈ [(1, 1), (2, 1), (3, 0), (4, 1), (3, 2), (2, 2)] := by
    rintro ⟨_ | _ | _ | _ | _ | _ | j, _ | _ | _ | _ | m⟩ σ h <;>
      simp [segmentAt, hopfBraidLayers, layerSegments, Piece.cup, Piece.cap, Piece.cross,
        Segment.ofUpward] at h <;> simp [← h]
  refine ⟨⟨hopfBraidLayers over, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun i => ?_,
    fun path ⟨hne, _, hseg, _⟩ => ?_⟩, rfl⟩
  · fin_cases i
    · refine ⟨[(0, 0), (1, 0), (2, 0), (3, 1), (4, 0), (5, 0), (4, 2), (3, 3), (2, 3), (1, 2)],
        ⟨by simp, by decide, ?_, ?_⟩, fun s σ h e => ?_⟩
      · simp [segmentAt, hopfBraidLayers, layerSegments, Piece.cup, Piece.cap, Piece.cross,
          Segment.ofUpward]
      · simp [Follows, segmentAt, hopfBraidLayers, layerSegments, Piece.cup, Piece.cap,
          Piece.cross, Segment.ofUpward, Piece.dom, Piece.cod]
      · rcases places s σ h with ⟨-, hs⟩ | ⟨e', -⟩
        exacts [hs, absurd (e.symm.trans e') (by decide)]
    · refine ⟨[(1, 1), (2, 1), (3, 0), (4, 1), (3, 2), (2, 2)],
        ⟨by simp, by decide, ?_, ?_⟩, fun s σ h e => ?_⟩
      · simp [segmentAt, hopfBraidLayers, layerSegments, Piece.cup, Piece.cap, Piece.cross,
          Segment.ofUpward]
      · simp [Follows, segmentAt, hopfBraidLayers, layerSegments, Piece.cup, Piece.cap,
          Piece.cross, Segment.ofUpward, Piece.dom, Piece.cod]
      · rcases places s σ h with ⟨e', -⟩ | ⟨-, hs⟩
        exacts [absurd (e.symm.trans e') (by decide), hs]
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨σ, h, e⟩ := hseg s hs
    rcases places s σ h with ⟨e', -⟩ | ⟨e', -⟩ <;> exact absurd (e.symm.trans e') (by simp)

/-- A zigzag is straightened. -/
theorem isFramedIsotopic_zigzag (T T' : FramedTangle 0 [true] [true])
    (h : T.layers = [([], .cup (none, true), [(none, true)]),
      ([(none, true)], .cap (none, true), [])]) (h' : T'.layers = []) : T.IsFramedIsotopic T' :=
  .rel _ _ (Or.inl ⟨[], [], _, [], [], [], Or.inr (Or.inl ⟨(none, true), rfl, rfl⟩),
    by simp [h, Layer.whisker], by simp [h']⟩)

/-- Framed isotopy runs both ways: a straight strand is bent to a zigzag, and is isotopic to
itself. -/
theorem isFramedIsotopic_bend (T T' : FramedTangle 0 [true] [true])
    (h : T.layers = [([], .cup (none, true), [(none, true)]),
      ([(none, true)], .cap (none, true), [])]) (h' : T'.layers = []) :
    T'.IsFramedIsotopic T ∧ T'.IsFramedIsotopic T' :=
  ⟨.symm _ _ (isFramedIsotopic_zigzag T T' h h'), .refl _⟩

/-- Framed isotopy is an equivalence relation. -/
theorem isFramedIsotopic_equivalence : ∀ (r : ℕ) (u v : List Bool),
    Equivalence (fun T T' : FramedTangle r u v => T.IsFramedIsotopic T') :=
  fun _ _ _ => Relation.EqvGen.is_equivalence _

/-! ### The second and the third Reidemeister move -/

/-- A word in the crossings of three strands that run upwards: the place of a crossing is on the
right for `true`, and the strand that comes from the left is above if the second value is `true`. -/
def braid (w : List (Bool × Bool)) : List (TangleLayer 0) :=
  w.map fun s => (if s.1 then [(none, true)] else [],
    .cross (none, true) (none, true) s.2, if s.1 then [] else [(none, true)])

/-- Braids are framed tangles. -/
theorem exists_braid (w : List (Bool × Bool)) :
    ∃ T : FramedTangle 0 [true, true, true] [true, true, true], T.layers = braid w := by
  refine ⟨⟨braid w, ?_, fun i => i.elim0, not_isCycle_of_rank _ Prod.fst ?_ none⟩, rfl⟩
  · induction w with
    | nil => rfl
    | cons s w ih =>
      obtain ⟨_ | _, o⟩ := s
      exacts [⟨rfl, ih⟩, ⟨rfl, ih⟩]
  · have key : ∀ s σ, segmentAt (braid w) s = some σ → σ.tail.1 = s.1 ∧ σ.head.1 = s.1 + 1 := by
      rintro ⟨j, m⟩ σ h
      simp only [segmentAt, Option.bind_eq_some_iff] at h
      obtain ⟨l, hl, hm⟩ := h
      obtain ⟨⟨i, o⟩, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hl)
      cases i <;> rcases m with _ | _ | _ | m <;>
        simp [layerSegments, Segment.ofUpward, Piece.cross, Piece.dom, Piece.cod] at hm <;>
        simp [← hm]
    rintro s t ⟨σ, τ, hσ, hτ, e⟩
    have h := congrArg Prod.fst e
    rw [(key s σ hσ).2, (key t τ hτ).1] at h
    exact h ▸ s.1.lt_succ_self

/-- **The second and the third move**: words in the crossings that are equal in the braid group of
three strands are framed isotopic. -/
theorem isFramedIsotopic_braid (v w : List (Bool × Bool)) (i o : Bool)
    (T T' : FramedTangle 0 [true, true, true] [true, true, true]) :
    (T.layers = braid (v ++ [(i, o), (i, !o)] ++ w) → T'.layers = braid (v ++ w) →
      T.IsFramedIsotopic T') ∧
    (T.layers = braid (v ++ [(false, o), (true, o), (false, o)] ++ w) →
      T'.layers = braid (v ++ [(true, o), (false, o), (true, o)] ++ w) →
        T.IsFramedIsotopic T') := by
  refine ⟨fun h h' => .rel _ _ (.inl ⟨braid v, braid w, _, _, if i then [(none, true)] else [],
    if i then [] else [(none, true)], .inr (.inr (.inr (.inr (.inr (.inl
      ⟨(none, true), (none, true), o, rfl, rfl⟩))))), ?_, ?_⟩),
    fun h h' => .rel _ _ (.inl ⟨braid v, braid w, _, _, [], [],
      .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨(none, true), (none, true), (none, true), o, rfl, rfl⟩)))))), ?_, ?_⟩)⟩
  · cases i <;> simp [h, braid, Layer.whisker]
  · simp [h', braid]
  · simp [h, braid, Layer.whisker]
  · simp [h', braid, Layer.whisker]

/-! ### The bracket -/

/-- A piece with the directions of its strands alone. -/
def directedPiece {r : ℕ} : Piece (TangleStrand r) PEmpty.{1} → Piece Bool PEmpty.{1} :=
  Sum.map id (Sum.map Prod.snd (Sum.map Prod.snd (Prod.map Prod.snd (Prod.map Prod.snd id))))

/-- A layer with the directions of its strands alone. -/
def directed {r : ℕ} (l : TangleLayer r) : Layer Bool PEmpty.{1} :=
  (l.1.map Prod.snd, directedPiece l.2.1, l.2.2.map Prod.snd)

/-- The words of a piece. -/
theorem directedPiece_dom {r : ℕ} (g : Piece (TangleStrand r) PEmpty.{1}) :
    (directedPiece g).dom Bool.not PEmpty.elim =
        (g.dom TangleStrand.reverse PEmpty.elim).map Prod.snd ∧
      (directedPiece g).cod Bool.not PEmpty.elim =
        (g.cod TangleStrand.reverse PEmpty.elim).map Prod.snd := by
  rcases g with f | x | x | x
  exacts [f.elim, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]

/-- The layers still fit together. -/
theorem isPath_directed {r : ℕ} : ∀ {ls : List (TangleLayer r)} {u v : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v →
      IsPath Bool.not PEmpty.elim PEmpty.elim (u.map Prod.snd) (ls.map directed) (v.map Prod.snd)
  | [], _, _, h => congrArg _ h
  | l :: _, _, _, h => by
    obtain ⟨h₁, h₂⟩ := directedPiece_dom l.2.1
    exact ⟨by simp [h.1, Layer.dom, directed, h₁], by
      simpa [Layer.cod, directed, h₂] using isPath_directed h.2⟩

/-- The moves are still moves. -/
theorem move_directed {r : ℕ} {M M' : List (TangleLayer r)}
    (h : Move TangleStrand.reverse PEmpty.elim PEmpty.elim M M') :
    Move Bool.not PEmpty.elim PEmpty.elim (M.map directed) (M'.map directed) := by
  rcases h with ⟨g, g', m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ |
    ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, o, _⟩
  · obtain ⟨h₁, h₂⟩ := directedPiece_dom g
    obtain ⟨h₃, h₄⟩ := directedPiece_dom g'
    exact .inl ⟨directedPiece g, directedPiece g', m.map Prod.snd, by simp [directed, h₂, h₃], by
      simp [directed, h₁, h₄]⟩
  · exact .inr (.inl ⟨x.2, rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨x.2, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨z.2, x.2, o, rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨z.2, x.2, o, rfl, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨x.2, y.2, o, rfl, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x.2, y.2, z.2, o, rfl, rfl⟩))))))
  · exact f.elim

open FurtherNotions.TangleMaps in
/-- **The bracket is an invariant of framed isotopy**: the operator of a tangle on the powers of the
plane, built from those of its cups, caps and crossings, with the factor of the writhe. -/
theorem pathOp_eq_of_isFramedIsotopic {F : Type*} [Field F] {q : F} (hq : q ≠ 0) {r : ℕ}
    {u v : List Bool} {T T' : FramedTangle r u v} (h : T.IsFramedIsotopic T') (f : List Bool → F)
    (c : List Bool) (hc : c.length = u.length) :
    pathOp q (T.layers.map directed) f c = pathOp q (T'.layers.map directed) f c := by
  have happ {A B : List (TangleLayer r)} {u v : List (TangleStrand r)} :=
    RegularIsotopySanity.isPath_append TangleStrand.reverse PEmpty.elim PEmpty.elim (ls := A)
      (ls' := B) (u := u) (v := v)
  have hw (p p' : List (TangleStrand r)) (M : List (TangleLayer r)) :
      (M.map (Layer.whisker p p')).map directed =
        (M.map directed).map (Layer.whisker (p.map Prod.snd) (p'.map Prod.snd)) := by
    simp [directed, Layer.whisker]
  have key {B C M M' : List (TangleLayer r)} {p p' s t : List (TangleStrand r)}
      (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b))
        (B ++ M.map (Layer.whisker p p') ++ C) (v.map fun b => (none, b)))
      (hne : M ≠ []) (hs : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim s M t)
      (ht : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim s M' t)
      (hM : ∀ (f : List Bool → F) (c : List Bool), c.length = s.length →
        pathOp q (M.map directed) f c = pathOp q (M'.map directed) f c) :
      pathOp q ((B ++ M.map (Layer.whisker p p') ++ C).map directed) f c =
        pathOp q ((B ++ M'.map (Layer.whisker p p') ++ C).map directed) f c := by
    obtain ⟨w, hw', -⟩ := happ.1 h
    obtain ⟨n, hB, hM'⟩ := happ.1 hw'
    obtain rfl : n = p ++ s ++ p' := by
      cases M with
      | nil => exact absurd rfl hne
      | cons l M =>
        exact hM'.1.trans (RegularIsotopySanity.isPath_map_whisker TangleStrand.reverse PEmpty.elim
          PEmpty.elim p p' hs).1.symm
    simp only [List.append_assoc, List.map_append, pathOp_append]
    refine pathOp_congr q (isPath_directed hB) (fun w hl => ?_) (by simpa using hc)
    simp only [List.length_map, List.length_append] at hl
    obtain ⟨a, m, b, rfl, ha, hm⟩ : ∃ a m b, w = a ++ m ++ b ∧ a.length = p.length ∧
        m.length = s.length :=
      ⟨w.take p.length, (w.drop p.length).take s.length, (w.drop p.length).drop s.length,
        by simp, by simp; omega, by simp; omega⟩
    rw [hw, hw, pathOp_whisker q _ _ _ a m b (isPath_directed hs) (by simpa using ha)
      (by simpa using hm), pathOp_whisker q _ _ _ a m b (isPath_directed ht) (by simpa using ha)
      (by simpa using hm), hM _ m hm]
  induction h with
  | rel A A' hr =>
    rcases hr with ⟨B, C, M, M', p, p', hm, e, e'⟩ | ⟨B, C, M, M', p, p', ⟨x, o, rfl, rfl⟩, e, e'⟩
    · obtain ⟨hne, s, t, hs, ht⟩ := RegularIsotopySanity.exists_isPath_of_move _ _ _ hm
      rw [e, e']
      exact key (e ▸ A.isPath) hne hs ht fun f c hc =>
        pathOp_eq_of_move hq (move_directed hm) (isPath_directed hs) f c (by simpa using hc)
    · rw [e, e']
      refine key (s := [x]) (t := [x]) (e ▸ A.isPath) (by simp) ?_ ?_ fun f c hc => ?_
      · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, Piece.cap,
          Piece.cross, TangleStrand.reverse]
      · simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup, Piece.cap,
          Piece.cross, TangleStrand.reverse]
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hc
        exact (pathOp_curl hq x.2 o a f).1.trans (pathOp_curl hq x.2 o a f).2.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

open FurtherNotions.TangleMaps in
/-- **A strand moves across the crossing of two others exactly when it lies above both or below
both or between them**: no isotopy moves the triangle in which each strand lies above the next. -/
theorem isFramedIsotopic_triangle_iff (o o' o'' : Bool)
    (T T' : FramedTangle 0 [true, true, true] [true, true, true])
    (h : T.layers = braid [(false, o), (true, o'), (false, o'')])
    (h' : T'.layers = braid [(true, o''), (false, o'), (true, o)]) :
    T.IsFramedIsotopic T' ↔ o = o' ∨ o' = o'' := by
  constructor
  · intro hi
    by_contra hc
    obtain ⟨rfl, rfl⟩ : o' = !o ∧ o = o'' := by
      clear h h'
      revert o o' o''
      decide
    have e := pathOp_eq_of_isFramedIsotopic (two_ne_zero (α := ℚ)) hi
      (fun w => if w = [false, true, true] then 1 else 0) [false, true, true] rfl
    rw [h, h'] at e
    change pathOp 2 [([], .cross true true o, [true]), ([true], .cross true true (!o), []),
        ([], .cross true true o, [true])] _ _ =
      pathOp 2 [([true], .cross true true o, []), ([], .cross true true (!o), [true]),
        ([true], .cross true true o, [])] _ _ at e
    simp only [pathOp, List.foldr, layerOp_cross, layerOp_cons_cross] at e
    cases o <;> norm_num [scale, capTensor] at e
  · choose D hD using exists_braid
    have cancel (v w : List (Bool × Bool)) (i o : Bool) := fun T T' =>
      (isFramedIsotopic_braid v w i o T T').1
    have slide (v w : List (Bool × Bool)) (o : Bool) := fun T T' =>
      (isFramedIsotopic_braid v w true o T T').2
    rintro (rfl | rfl)
    · obtain rfl | rfl : o'' = o ∨ o'' = !o := by
        clear h h'
        revert o o''
        decide
      · exact slide [] [] o'' T T' h h'
      · have e : [(true, !o), (true, o), (false, o), (true, o), (false, !o)] =
            [] ++ [(true, !o), (true, !!o)] ++ [(false, o), (true, o), (false, !o)] := by simp
        refine .trans _ _ _ (.symm _ _ (cancel [] _ true (!o) _ T ((hD _).trans (congrArg _ e)) h))
          (.trans _ _ _ (.symm _ _ (slide [(true, !o)] [(false, !o)] o (D _) _ (hD _) (hD _)))
            (cancel [(true, !o), (false, o), (true, o)] [] false o _ T' (hD _) h'))
    · obtain rfl | rfl : o = o' ∨ o = !o' := by
        clear h h'
        revert o o'
        decide
      · exact slide [] [] o T T' h h'
      · have e : [(false, !o'), (false, o'), (true, o'), (false, o'), (true, !o')] =
            [] ++ [(false, !o'), (false, !!o')] ++ [(true, o'), (false, o'), (true, !o')] := by simp
        refine .trans _ _ _ (.symm _ _ (cancel [(false, !o'), (true, o'), (false, o')] [] true o'
          (D _) T (hD _) h)) (.trans _ _ _ (.symm _ _ (slide [(false, !o')] [(true, !o')] o' (D _) _
            (hD _) (hD _))) (cancel [] _ false (!o') _ T' ((hD _).trans (congrArg _ e)) h'))

/-! ### Cables -/

/-- Two and three parallels of a strand, either way. -/
theorem parallelStrands_values {r : ℕ} (c : Option (Fin r)) :
    parallelStrands 2 (c, true) = [(c, true), (c, false)] ∧
      parallelStrands 2 (c, false) = [(c, true), (c, false)] ∧
      parallelStrands 3 (c, true) = [(c, true), (c, false), (c, true)] ∧
      parallelStrands 3 (c, false) = [(c, false), (c, true), (c, false)] := by
  simp [parallelStrands, List.range_succ, TangleStrand.reverse]

/-- There are `n` parallels of the component of the strand. -/
theorem parallelStrands_length {r : ℕ} (n : ℕ) (x : TangleStrand r) :
    (parallelStrands n x).length = n ∧ ∀ y ∈ parallelStrands n x, y.1 = x.1 := by
  unfold parallelStrands
  split_ifs <;> simp [TangleStrand.reverse]

/-- Two parallels over one strand: two crossings, the doubled strand above in both, the strand
next to the other one crossing first. -/
theorem cableLayer_cross (over : Bool) :
    cableLayer (fun s => if s = 0 then [(some (0 : Fin 2), true), (some 0, false)]
        else [(some 1, true)])
      ([], .cross (some 0, true) (some 1, true) over, []) =
      [([(some 0, true)], .cross (some 0, false) (some 1, true) over, []),
        ([], .cross (some 0, true) (some 1, true) over, [(some 0, false)])] := by
  simp [cableLayer, Piece.cross, Layer.pass, Layer.whisker]

/-- Two parallels of a cup are nested. -/
theorem cableLayer_cup :
    cableLayer (fun _ => [(some (0 : Fin 1), true), (some 0, false)])
      ([], .cup (some 0, true), []) =
      [([], .cup (some 0, true), []), ([(some 0, true)], .cup (some 0, false), [(some 0, false)])]
    := by
  simp [cableLayer, Piece.cup, TangleStrand.reverse]

/-- Two parallels of each strand, named by the place of the strand, and one of the first. -/
def twice (s : ℕ) : List (TangleStrand 4) :=
  if s = 0 then [(some 0, true)] else [(some (Fin.ofNat 4 s), true), (some (Fin.ofNat 4 s), false)]

/-- A crossing with strands on both sides becomes four crossings, the inner parallel of the first
strand crossing first, and leads between the cabled words. -/
theorem cableLayer_cross_sides :
    cableLayer twice ([(some 0, true)], .cross (some 1, true) (some 2, true) true,
        [(some 3, true)]) =
      [([(some 0, true), (some 1, true)], .cross (some 1, false) (some 2, true) true,
          [(some 2, false), (some 3, true), (some 3, false)]),
        ([(some 0, true), (some 1, true), (some 2, true)],
          .cross (some 1, false) (some 2, false) true, [(some 3, true), (some 3, false)]),
        ([(some 0, true)], .cross (some 1, true) (some 2, true) true,
          [(some 2, false), (some 1, false), (some 3, true), (some 3, false)]),
        ([(some 0, true), (some 2, true)], .cross (some 1, true) (some 2, false) true,
          [(some 1, false), (some 3, true), (some 3, false)])] ∧
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        (twice 0 ++ twice 1 ++ twice 2 ++ twice 3)
        (cableLayer twice ([(some 0, true)], .cross (some 1, true) (some 2, true) true,
          [(some 3, true)]))
        (twice 0 ++ twice 2 ++ twice 1 ++ twice 3) := by
  refine ⟨rfl, ?_⟩
  simp [IsPath, cableLayer, twice, List.range_succ, Layer.pass, Layer.whisker, Layer.dom,
    Layer.cod, Piece.dom, Piece.cod, Piece.cross, Fin.ofNat]

/-- All strands beside a cup are cabled, each by its own number of parallels. -/
theorem cableLayer_cup_beside :
    cableLayer twice ([], .cup (some 0, true), [(some 1, true), (some 2, true)]) =
      [([], .cup (some 0, true),
        [(some 1, true), (some 1, false), (some 2, true), (some 2, false)])] := rfl

/-- Three parallels of the second strand, as many of the others as before. -/
def thrice (s : ℕ) : List (TangleStrand 4) :=
  if s = 1 then [(some 1, true), (some 1, false), (some 1, true)] else twice s

/-- A cap and a cup with strands on both sides become nested ones, the inner ones below for the
cap and above for the cup, among the parallels of the other strands. -/
theorem cableLayer_cap_cup_sides :
    cableLayer thrice ([(some 0, true)], .cap (some 1, true), [(some 2, true)]) =
      [([(some 0, true), (some 1, false), (some 1, true)], .cap (some 1, true),
          [(some 1, false), (some 1, true), (some 2, true), (some 2, false)]),
        ([(some 0, true), (some 1, false)], .cap (some 1, false),
          [(some 1, true), (some 2, true), (some 2, false)]),
        ([(some 0, true)], .cap (some 1, true), [(some 2, true), (some 2, false)])] ∧
      cableLayer thrice ([(some 0, true)], .cup (some 1, true), [(some 2, true)]) =
      [([(some 0, true)], .cup (some 1, true), [(some 2, true), (some 2, false)]),
        ([(some 0, true), (some 1, true)], .cup (some 1, false),
          [(some 1, false), (some 2, true), (some 2, false)]),
        ([(some 0, true), (some 1, true), (some 1, false)], .cup (some 1, true),
          [(some 1, true), (some 1, false), (some 2, true), (some 2, false)])] :=
  ⟨rfl, rfl⟩

end FoamCat.TangleWordTest
