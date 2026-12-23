import Canon.Lemmas.Autonomous.Sweep.Basic

/-!
# Words of cups and caps

A cup creates two neighbouring strands with the labels `x` and `S.dual x`, a cap removes two
neighbouring strands with the labels `S.dual y` and `y`.  When no label is its own double dual,
a cap never removes the two strands of one cup, and a word of cups and caps that starts at the
empty sequence cannot come back to it: `Autonomous.WordCat.IsPath.eq_nil_of_nil_nil`.  In a
diagram this says that a wire does not close up to a loop.

A word of slabs relates the colourings of its source and of its target with two colours that
extend to a colouring of all its strands, constant along the strands: `WordCat.Colours`.  The
relation does not change under the interchange of two slabs and the zig-zag relations, so it
is an invariant of the morphisms of the word category, and no word with a box has a colouring.

When no label is its own double dual, a cup followed by a cap either cancels by a zig-zag
relation or acts on other strands than the cap, and the two are interchanged.  So a word
without boxes has the class of a word of caps followed by cups
(`WordCat.exists_eqv_caps_cups`).  A cap at the start relates no colouring that gives its two
strands different colours, and a cup at the end reaches no such colouring; hence a morphism
with a two-sided inverse is an identity: `WordCat.eq_eqToHom_of_comp_eq_id`.
-/

universe u

open CategoryTheory

namespace Autonomous.WordCat

variable {S : Sig.{u}}

/-! ### No loops -/

/-- The sequences of labels that are reached from the empty sequence by cups alone. -/
inductive IsNested : List S.Label → Prop
  | nil : IsNested []
  | cup (l r : List S.Label) (x : S.Label) (h : IsNested (l ++ r)) :
      IsNested (l ++ x :: S.dual x :: r)

/-- Removing two neighbouring strands with the labels of a cap from a sequence that is reached
by cups alone leaves such a sequence, and not the empty one. -/
theorem IsNested.cap (hd : ∀ y : S.Label, S.dual (S.dual y) ≠ y) {W : List S.Label}
    (h : IsNested W) (l r : List S.Label) (y : S.Label) (hW : W = l ++ S.dual y :: y :: r) :
    IsNested (l ++ r) ∧ l ++ r ≠ [] := by
  induction h generalizing l r with
  | nil => simp at hW
  | cup l' r' x h' ih =>
    rcases List.append_eq_append_iff.1 hW with ⟨m, hl, hm⟩ | ⟨m, hl, hm⟩
    · match m, hl, hm with
      | [], _, hm =>
        simp only [List.nil_append, List.cons.injEq] at hm
        exact absurd (by rw [← hm.1, hm.2.1]) (hd y)
      | [e], hl, hm =>
        simp only [List.singleton_append, List.cons.injEq] at hm
        obtain ⟨rfl, hxy, rfl⟩ := hm
        obtain rfl : x = y := S.dual.injective hxy
        subst hl
        refine ⟨by simpa using h', by simp⟩
      | e :: e' :: m', hl, hm =>
        simp only [List.cons_append, List.cons.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        subst hl
        obtain ⟨h1, -⟩ := ih (l' ++ m') r (by simp)
        refine ⟨by simpa using IsNested.cup l' (m' ++ r) x (by simpa using h1), by simp⟩
    · match m, hl, hm with
      | [], _, hm =>
        simp only [List.nil_append, List.cons.injEq] at hm
        exact absurd (by rw [hm.1, ← hm.2.1]) (hd y)
      | [e], hl, hm =>
        simp only [List.singleton_append, List.cons.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        subst hl
        refine ⟨by simpa using h', by simp⟩
      | e :: e' :: m', hl, hm =>
        simp only [List.cons_append, List.cons.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        subst hl
        obtain ⟨h1, -⟩ := ih l (m' ++ r') (by simp)
        refine ⟨by simpa using IsNested.cup (l ++ m') r' x (by simpa using h1), by simp⟩

/-- A word without boxes leads from a sequence reached by cups alone to such a sequence, and
from a nonempty one to a nonempty one. -/
theorem IsPath.isNested_of_forall_ne_box (hd : ∀ y : S.Label, S.dual (S.dual y) ≠ y)
    {X Y : List S.Label} {w : List (Slab S)} (hw : IsPath X w Y)
    (hb : ∀ s ∈ w, ∀ f, s.gen ≠ Gen.box f) (hX : IsNested X) (hne : X ≠ []) :
    IsNested Y ∧ Y ≠ [] := by
  induction w generalizing X with
  | nil =>
    obtain rfl : X = Y := hw
    exact ⟨hX, hne⟩
  | cons s w ih =>
    obtain ⟨rfl, hw'⟩ : X = s.src ∧ IsPath s.tgt w Y := hw
    have hb' : ∀ s' ∈ w, ∀ f, s'.gen ≠ Gen.box f := fun s' hs' =>
      hb s' (List.mem_cons_of_mem _ hs')
    have hs := hb s List.mem_cons_self
    obtain ⟨l, g, r⟩ := s
    cases g with
    | box f => exact absurd rfl (hs f)
    | cup x =>
      exact ih hw' hb' (IsNested.cup l r x hX) (by simp [Slab.tgt, Gen.cod])
    | cap y =>
      obtain ⟨h1, h2⟩ := hX.cap hd l r y rfl
      exact ih hw' hb' h1 h2

/-- When no label is its own double dual, the only word without boxes from the empty sequence
to itself is the empty word. -/
theorem IsPath.eq_nil_of_forall_ne_box (hd : ∀ y : S.Label, S.dual (S.dual y) ≠ y)
    {w : List (Slab S)} (hw : IsPath [] w []) (hb : ∀ s ∈ w, ∀ f, s.gen ≠ Gen.box f) :
    w = [] := by
  match w, hw, hb with
  | [], _, _ => rfl
  | s :: w, hw, hb =>
    obtain ⟨h0, hw'⟩ : [] = s.src ∧ IsPath s.tgt w [] := hw
    have hb' : ∀ s' ∈ w, ∀ f, s'.gen ≠ Gen.box f := fun s' hs' =>
      hb s' (List.mem_cons_of_mem _ hs')
    have hs := hb s List.mem_cons_self
    obtain ⟨l, g, r⟩ := s
    cases g with
    | box f => exact absurd rfl (hs f)
    | cup x =>
      obtain ⟨rfl, rfl⟩ : l = [] ∧ r = [] := by simpa [Slab.src, Gen.dom] using h0.symm
      exact absurd rfl (hw'.isNested_of_forall_ne_box hd hb' (IsNested.cup [] [] x IsNested.nil)
        (by simp [Slab.tgt, Gen.cod])).2
    | cap y => simp [Slab.src, Gen.dom] at h0

/-- When no label is its own double dual, the only word of cups and caps from the empty sequence
to itself is the empty word. -/
theorem IsPath.eq_nil_of_nil_nil [IsEmpty S.Box] (hd : ∀ y : S.Label, S.dual (S.dual y) ≠ y)
    {w : List (Slab S)} (hw : IsPath [] w []) : w = [] :=
  hw.eq_nil_of_forall_ne_box hd fun _ _ f => isEmptyElim f

/-! ### Colourings -/

/-- The colourings `p` of the inputs and `q` of the outputs of a generator with two colours
that are constant along its strands: the two ends of a cup or of a cap have the same colour.
A box has none. -/
def Gen.Colours : Gen S → List Bool → List Bool → Prop
  | .box _, _, _ => False
  | .cup _, p, q => p = [] ∧ ∃ c, q = [c, c]
  | .cap _, p, q => (∃ c, p = [c, c]) ∧ q = []

/-- The colourings of a generator colour its inputs and its outputs. -/
theorem Gen.Colours.length {g : Gen S} {p q : List Bool} (h : g.Colours p q) :
    p.length = g.dom.length ∧ q.length = g.cod.length := by
  cases g with
  | box f => exact h.elim
  | cup x => obtain ⟨rfl, c, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | cap x => obtain ⟨⟨c, rfl⟩, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- The colourings of the source and of the target of a slab that are constant along its
strands. -/
def Slab.Colours (s : Slab S) (a b : List Bool) : Prop :=
  ∃ u p q v, u.length = s.left.length ∧ v.length = s.right.length ∧ s.gen.Colours p q ∧
    a = u ++ (p ++ v) ∧ b = u ++ (q ++ v)

/-- The colourings of the two ends of a word of slabs that extend to a colouring of all its
strands. -/
def Colours : List (Slab S) → List Bool → List Bool → Prop
  | [], a, b => a = b
  | s :: w, a, b => ∃ z, s.Colours a z ∧ Colours w z b

/-- The colourings of a concatenated word are composed of those of the two words. -/
theorem colours_append {w w' : List (Slab S)} {a b : List Bool} :
    Colours (w ++ w') a b ↔ ∃ z, Colours w a z ∧ Colours w' z b := by
  induction w generalizing a with
  | nil => simp [Colours]
  | cons s w ih =>
    simp only [List.cons_append, Colours, ih]
    constructor
    · rintro ⟨z, h1, z', h2, h3⟩
      exact ⟨z', ⟨z, h1, h2⟩, h3⟩
    · rintro ⟨z', ⟨z, h1, h2⟩, h3⟩
      exact ⟨z, h1, z', h2, h3⟩

/-- The colourings of a slab colour its source and its target. -/
theorem Slab.Colours.length {s : Slab S} {a b : List Bool} (h : s.Colours a b) :
    a.length = s.src.length ∧ b.length = s.tgt.length := by
  obtain ⟨u, p, q, v, hu, hv, hg, rfl, rfl⟩ := h
  simp [Slab.src, Slab.tgt, hu, hv, hg.length.1, hg.length.2]

/-- A colouring of a path that colours the source colours the target. -/
theorem IsPath.colours_length {X Y : List S.Label} {w : List (Slab S)} (hw : IsPath X w Y)
    {a b : List Bool} (h : Colours w a b) (ha : a.length = X.length) : b.length = Y.length := by
  induction w generalizing X a with
  | nil =>
    obtain rfl : X = Y := hw
    obtain rfl : a = b := h
    exact ha
  | cons s w ih =>
    obtain ⟨rfl, hw'⟩ : X = s.src ∧ IsPath s.tgt w Y := hw
    obtain ⟨z, h1, h2⟩ := h
    exact ih hw' h2 h1.length.2

/-- Splitting a list at a place that lies `k` entries behind a known place. -/
theorem exists_eq_append_of_append_eq {α : Type*} {u q v₁ u₂ w : List α} {k : ℕ}
    (h : u ++ (q ++ v₁) = u₂ ++ w) (hu : u₂.length = u.length + q.length + k)
    (hk : k ≤ v₁.length) : ∃ n, n.length = k ∧ u₂ = u ++ (q ++ n) ∧ v₁ = n ++ w := by
  refine ⟨v₁.take k, by simp [hk], ?_⟩
  have h' : (u ++ (q ++ v₁.take k)) ++ v₁.drop k = u₂ ++ w := by
    rw [← h]
    simp [List.append_assoc]
  obtain ⟨h1, h2⟩ := List.append_inj h' (by simp [hu, hk]; omega)
  exact ⟨h1.symm, by rw [← h2, List.take_append_drop]⟩

/-- The colourings of two slabs whose generators act on disjoint strands, the upper one
first. -/
theorem colours_pair_left (l m r : List S.Label) (g g' : Gen S) (a b : List Bool) :
    Colours [⟨l, g, m ++ (g'.dom ++ r)⟩, ⟨l ++ (g.cod ++ m), g', r⟩] a b ↔
      ∃ u p q n p' q' v, u.length = l.length ∧ n.length = m.length ∧ v.length = r.length ∧
        g.Colours p q ∧ g'.Colours p' q' ∧ a = u ++ (p ++ (n ++ (p' ++ v))) ∧
        b = u ++ (q ++ (n ++ (q' ++ v))) := by
  constructor
  · rintro ⟨z, ⟨u, p, q, v₁, hu, hv₁, hg, rfl, rfl⟩, z', ⟨u₂, p', q', v, hu₂, hv, hg', hz, rfl⟩,
      rfl⟩
    dsimp only at hu hv₁ hg hu₂ hv hg'
    simp only [List.length_append] at hu₂ hv₁
    obtain ⟨n, hn, rfl, rfl⟩ := exists_eq_append_of_append_eq (k := m.length) hz
      (by rw [hu₂, hu, hg.length.2]; omega) (by omega)
    exact ⟨u, p, q, n, p', q', v, hu, hn, hv, hg, hg', rfl, by simp⟩
  · rintro ⟨u, p, q, n, p', q', v, hu, hn, hv, hg, hg', rfl, rfl⟩
    refine ⟨u ++ (q ++ (n ++ (p' ++ v))), ⟨u, p, q, n ++ (p' ++ v), hu, ?_, hg, rfl, rfl⟩, _,
      ⟨u ++ (q ++ n), p', q', v, ?_, hv, hg', by simp, rfl⟩, by simp [Colours]⟩
    · simp [hn, hv, hg'.length.1]
    · simp [hu, hn, hg.length.2]

/-- The colourings of two slabs whose generators act on disjoint strands, the lower one
first. -/
theorem colours_pair_right (l m r : List S.Label) (g g' : Gen S) (a b : List Bool) :
    Colours [⟨l ++ (g.dom ++ m), g', r⟩, ⟨l, g, m ++ (g'.cod ++ r)⟩] a b ↔
      ∃ u p q n p' q' v, u.length = l.length ∧ n.length = m.length ∧ v.length = r.length ∧
        g.Colours p q ∧ g'.Colours p' q' ∧ a = u ++ (p ++ (n ++ (p' ++ v))) ∧
        b = u ++ (q ++ (n ++ (q' ++ v))) := by
  constructor
  · rintro ⟨z, ⟨u₁, p', q', v, hu₁, hv, hg', rfl, rfl⟩, z', ⟨u, p, q, v₂, hu, hv₂, hg, hz, rfl⟩,
      rfl⟩
    dsimp only at hu₁ hv hg' hu hv₂ hg
    simp only [List.length_append] at hu₁ hv₂
    obtain ⟨n, hn, rfl, rfl⟩ := exists_eq_append_of_append_eq (k := m.length) hz.symm
      (by rw [hu₁, hu, hg.length.1]; omega) (by omega)
    exact ⟨u, p, q, n, p', q', v, hu, hn, hv, hg, hg', by simp, rfl⟩
  · rintro ⟨u, p, q, n, p', q', v, hu, hn, hv, hg, hg', rfl, rfl⟩
    refine ⟨u ++ (p ++ (n ++ (q' ++ v))), ⟨u ++ (p ++ n), p', q', v, ?_, hv, hg', by simp,
      by simp⟩, _, ⟨u, p, q, n ++ (q' ++ v), hu, ?_, hg, rfl, rfl⟩, rfl⟩
    · simp [hu, hn, hg.length.1]
    · simp [hn, hv, hg'.length.2]

/-- A zig-zag has the colourings of straight strands. -/
theorem colours_zig (l r : List S.Label) (x : S.Label) {a : List Bool}
    (ha : a.length = (l ++ x :: r).length) (b : List Bool) :
    Colours [⟨l, .cup x, x :: r⟩, ⟨l ++ [x], .cap x, r⟩] a b ↔ a = b := by
  constructor
  · rintro ⟨z, ⟨u, p, q, v₁, hu, hv₁, ⟨rfl, c, rfl⟩, rfl, rfl⟩, z',
      ⟨u₂, p', q', v, hu₂, hv, ⟨⟨c', rfl⟩, rfl⟩, hz, rfl⟩, rfl⟩
    dsimp only at hu hv₁ hu₂ hv
    have h' : (u ++ [c]) ++ (c :: v₁) = u₂ ++ ([c', c'] ++ v) := by
      rw [← hz]
      simp
    obtain ⟨rfl, h2⟩ := List.append_inj h' (by simp [hu, hu₂])
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp
  · rintro rfl
    obtain ⟨u, t, rfl, hu⟩ : ∃ u t, a = u ++ t ∧ u.length = l.length :=
      ⟨a.take l.length, a.drop l.length, (List.take_append_drop _ _).symm, by simp [ha]⟩
    match t, ha with
    | [], ha => simp [hu] at ha
    | c :: v, ha =>
      have hv : v.length = r.length := by simpa [hu] using ha
      exact ⟨u ++ ([c, c] ++ (c :: v)),
        ⟨u, [], [c, c], c :: v, hu, by simp [hv], ⟨rfl, c, rfl⟩, rfl, rfl⟩, _,
        ⟨u ++ [c], [c, c], [], v, by simp [hu], hv, ⟨⟨c, rfl⟩, rfl⟩, by simp, rfl⟩,
        by simp [Colours]⟩

/-- A zig-zag in the other direction has the colourings of straight strands. -/
theorem colours_zag (l r : List S.Label) (x : S.Label) {a : List Bool}
    (ha : a.length = (l ++ S.dual x :: r).length) (b : List Bool) :
    Colours [⟨l ++ [S.dual x], .cup x, r⟩, ⟨l, .cap x, S.dual x :: r⟩] a b ↔ a = b := by
  constructor
  · rintro ⟨z, ⟨u₁, p, q, v, hu₁, hv, ⟨rfl, c, rfl⟩, rfl, rfl⟩, z',
      ⟨u, p', q', v₂, hu, hv₂, ⟨⟨c', rfl⟩, rfl⟩, hz, rfl⟩, rfl⟩
    dsimp only at hu₁ hv hu hv₂
    have h' : u₁ ++ ([c, c] ++ v) = (u ++ [c']) ++ (c' :: v₂) := by
      rw [hz]
      simp
    obtain ⟨rfl, h2⟩ := List.append_inj h' (by simp [hu, hu₁])
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp
  · rintro rfl
    obtain ⟨u, t, rfl, hu⟩ : ∃ u t, a = u ++ t ∧ u.length = l.length :=
      ⟨a.take l.length, a.drop l.length, (List.take_append_drop _ _).symm, by simp [ha]⟩
    match t, ha with
    | [], ha => simp [hu] at ha
    | c :: v, ha =>
      have hv : v.length = r.length := by simpa [hu] using ha
      exact ⟨(u ++ [c]) ++ ([c, c] ++ v),
        ⟨u ++ [c], [], [c, c], v, by simp [hu], hv, ⟨rfl, c, rfl⟩, by simp, rfl⟩, _,
        ⟨u, [c, c], [], c :: v, hu, by simp [hv], ⟨⟨c, rfl⟩, rfl⟩, by simp, rfl⟩,
        by simp [Colours]⟩

/-- The basic relations do not change the colourings of a word. -/
theorem Basic.colours_iff {u v : List (Slab S)} (h : Basic u v) {X Y : List S.Label}
    (hu : IsPath X u Y) {a : List Bool} (ha : a.length = X.length) (b : List Bool) :
    Colours u a b ↔ Colours v a b := by
  cases h with
  | interchange l m r g g' =>
    exact (colours_pair_left l m r g g' a b).trans (colours_pair_right l m r g g' a b).symm
  | zig l r x =>
    obtain ⟨rfl, -⟩ := hu
    exact colours_zig l r x (by simpa [Slab.src, Gen.dom] using ha) b
  | zag l r x =>
    obtain ⟨rfl, -⟩ := hu
    exact colours_zag l r x (by simpa [Slab.src, Gen.dom] using ha) b

/-- A rewriting step does not change the colourings of a word. -/
theorem Step.colours_iff {w w' : List (Slab S)} (h : Step w w') {X Y : List S.Label}
    (hw : IsPath X w Y) {a : List Bool} (ha : a.length = X.length) (b : List Bool) :
    Colours w a b ↔ Colours w' a b := by
  obtain ⟨p, q, h⟩ := h
  obtain ⟨M, h1, h2⟩ := isPath_append_iff.1 hw
  obtain ⟨M', h3, -⟩ := isPath_append_iff.1 h2
  simp only [colours_append]
  constructor
  · rintro ⟨z, hz, z', hz', hb⟩
    exact ⟨z, hz, z', (h.colours_iff h3 (h1.colours_length hz ha) z').1 hz', hb⟩
  · rintro ⟨z, hz, z', hz', hb⟩
    exact ⟨z, hz, z', (h.colours_iff h3 (h1.colours_length hz ha) z').2 hz', hb⟩

/-- Two words with the same class in the word category have the same colourings. -/
theorem Eqv.colours_iff {X Y : List S.Label} {w w' : List (Slab S)} (h : Eqv X Y w w')
    {a : List Bool} (ha : a.length = X.length) (b : List Bool) :
    Colours w a b ↔ Colours w' a b := by
  obtain ⟨h1, h2, e⟩ := h
  have key : ∀ f g : Word (Obj.mk X : Obj S) (Obj.mk Y), Relation.EqvGen Word.Rel f g →
      (Colours f.slabs a b ↔ Colours g.slabs a b) := by
    intro f g hfg
    induction hfg with
    | rel f g hfg => exact Step.colours_iff hfg f.isPath ha b
    | refl f => exact Iff.rfl
    | symm f g _ ih => exact ih.symm
    | trans f g k _ _ ih ih' => exact ih.trans ih'
  exact key _ _ (Quot.eqvGen_exact e)

/-- A word with a colouring has no box. -/
theorem Colours.ne_box {w : List (Slab S)} {a b : List Bool} (h : Colours w a b) :
    ∀ s ∈ w, ∀ f, s.gen ≠ .box f := by
  induction w generalizing a with
  | nil => simp
  | cons s w ih =>
    obtain ⟨z, ⟨u, p, q, v, -, -, hg, -, -⟩, h2⟩ := h
    intro t ht f hf
    rcases List.mem_cons.1 ht with rfl | ht
    · rw [hf] at hg
      exact hg
    · exact ih h2 t ht f hf

/-! ### Caps before cups -/

/-- A cup followed by a cap: when no label is its own double dual, the two slabs cancel by a
zig-zag relation, or they act on disjoint strands and are interchanged. -/
theorem eqv_cup_cap (hd : ∀ y : S.Label, S.dual (S.dual y) ≠ y) {l r l' r' : List S.Label}
    {x y : S.Label} {A B : List S.Label}
    (h : IsPath A [⟨l, .cup x, r⟩, ⟨l', .cap y, r'⟩] B) :
    Eqv A B [⟨l, .cup x, r⟩, ⟨l', .cap y, r'⟩] [] ∨
      ∃ l₁ r₁ l₂ r₂, Eqv A B [⟨l, .cup x, r⟩, ⟨l', .cap y, r'⟩]
        [⟨l₁, .cap y, r₁⟩, ⟨l₂, .cup x, r₂⟩] := by
  have hm : l ++ x :: S.dual x :: r = l' ++ S.dual y :: y :: r' := h.2.1
  rcases List.append_eq_append_iff.1 hm with ⟨k, hl, hk⟩ | ⟨k, hl, hk⟩
  · match k, hl, hk with
    | [], _, hk =>
      simp only [List.nil_append, List.cons.injEq] at hk
      exact absurd (by rw [← hk.1]; exact hk.2.1) (hd y)
    | [e], hl, hk =>
      simp only [List.singleton_append, List.cons.injEq] at hk
      obtain ⟨rfl, hxy, rfl⟩ := hk
      obtain rfl : x = y := S.dual.injective hxy
      subst hl
      exact Or.inl (Eqv.of_steps
        (Relation.ReflTransGen.single (Step.mk [] [] (Basic.zig l r' x))) h)
    | e :: e' :: k', hl, hk =>
      simp only [List.cons_append, List.cons.injEq] at hk
      obtain ⟨rfl, rfl, rfl⟩ := hk
      subst hl
      exact Or.inr ⟨l ++ k', r', l, k' ++ r', Eqv.of_steps (Relation.ReflTransGen.single
        (Step.mk [] [] (Basic.interchange l k' r' (.cup x) (.cap y)))) h⟩
  · match k, hl, hk with
    | [], _, hk =>
      simp only [List.nil_append, List.cons.injEq] at hk
      exact absurd (by rw [hk.1]; exact hk.2.1.symm) (hd y)
    | [e], hl, hk =>
      simp only [List.singleton_append, List.cons.injEq] at hk
      obtain ⟨rfl, rfl, rfl⟩ := hk
      subst hl
      exact Or.inl (Eqv.of_steps
        (Relation.ReflTransGen.single (Step.mk [] [] (Basic.zag l' r y))) h)
    | e :: e' :: k', hl, hk =>
      simp only [List.cons_append, List.cons.injEq] at hk
      obtain ⟨rfl, rfl, rfl⟩ := hk
      subst hl
      refine Or.inr ⟨l', k' ++ r, l' ++ k', r, (Eqv.of_steps (Relation.ReflTransGen.single
        (Step.mk [] [] (Basic.interchange l' k' r (.cap y) (.cup x)))) ?_).symm⟩
      obtain ⟨rfl, -, rfl⟩ := h
      simp [IsPath, Slab.src, Slab.tgt, Gen.dom, Gen.cod]

/-- A cup followed by caps has the class of a word of caps followed by cups. -/
theorem exists_eqv_caps_cups_of_cup (hd : ∀ y : S.Label, S.dual (S.dual y) ≠ y)
    (u : List (Slab S)) (d : Slab S) {A B : List S.Label} (hd' : ∃ x, d.gen = .cup x)
    (hu : ∀ s ∈ u, ∃ y, s.gen = .cap y) (h : IsPath A (d :: u) B) :
    ∃ u' v', (∀ s ∈ u', ∃ y, s.gen = .cap y) ∧ (∀ s ∈ v', ∃ x, s.gen = .cup x) ∧
      Eqv A B (d :: u) (u' ++ v') := by
  induction u generalizing d A with
  | nil => exact ⟨[], [d], by simp, by simpa using hd', Eqv.refl h⟩
  | cons c u ih =>
    obtain ⟨x, hx⟩ := hd'
    obtain ⟨l, g, r⟩ := d
    obtain rfl : g = .cup x := hx
    obtain ⟨y, hy⟩ := hu c (by simp)
    obtain ⟨l', g', r'⟩ := c
    obtain rfl : g' = .cap y := hy
    have h2 : IsPath A [⟨l, .cup x, r⟩, ⟨l', .cap y, r'⟩] (Slab.tgt ⟨l', .cap y, r'⟩) :=
      ⟨h.1, h.2.1, rfl⟩
    have h3 : IsPath (Slab.tgt ⟨l', .cap y, r'⟩) u B := h.2.2
    have hu' : ∀ s ∈ u, ∃ y, s.gen = .cap y := fun s hs => hu s (by simp [hs])
    rcases eqv_cup_cap hd h2 with h4 | ⟨l₁, r₁, l₂, r₂, h4⟩
    · exact ⟨u, [], hu', by simp, by simpa using h4.append (Eqv.refl h3)⟩
    · have h5 := h4.isPath_right
      obtain ⟨u'', v', hu'', hv', h6⟩ := ih ⟨l₂, .cup x, r₂⟩ ⟨x, rfl⟩ hu'
        (show IsPath (Slab.src ⟨l₂, .cup x, r₂⟩) (⟨l₂, .cup x, r₂⟩ :: u) B from
          ⟨rfl, by rw [show Slab.tgt ⟨l₂, .cup x, r₂⟩ = Slab.tgt ⟨l', .cap y, r'⟩ from h5.2.2]
                   exact h3⟩)
      refine ⟨⟨l₁, .cap y, r₁⟩ :: u'', v', ?_, hv', ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact ⟨y, rfl⟩
        · exact hu'' s hs
      · have h7 := h4.append (Eqv.refl h3)
        have h8 := (Eqv.refl (show IsPath A [(⟨l₁, .cap y, r₁⟩ : Slab S)]
          (Slab.src ⟨l₂, .cup x, r₂⟩) from ⟨h5.1, h5.2.1⟩)).append h6
        exact h7.trans h8

/-- When no label is its own double dual, a word without boxes has the class of a word of caps
followed by cups. -/
theorem exists_eqv_caps_cups (hd : ∀ y : S.Label, S.dual (S.dual y) ≠ y) {X Y : List S.Label}
    {w : List (Slab S)} (hw : IsPath X w Y) (hbox : ∀ s ∈ w, ∀ f, s.gen ≠ .box f) :
    ∃ u v, (∀ s ∈ u, ∃ y, s.gen = .cap y) ∧ (∀ s ∈ v, ∃ x, s.gen = .cup x) ∧
      Eqv X Y w (u ++ v) := by
  induction w generalizing X with
  | nil => exact ⟨[], [], by simp, by simp, Eqv.refl hw⟩
  | cons s w ih =>
    obtain ⟨u, v, hu, hv, h⟩ := ih hw.2 (fun t ht => hbox t (by simp [ht]))
    have h1 : Eqv X Y (s :: w) (s :: (u ++ v)) :=
      (Eqv.refl (show IsPath X [s] s.tgt from ⟨hw.1, rfl⟩)).append h
    obtain ⟨l, g, r⟩ := s
    cases g with
    | box f => exact absurd rfl (hbox _ List.mem_cons_self f)
    | cap y =>
      refine ⟨⟨l, .cap y, r⟩ :: u, v, ?_, hv, h1⟩
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨y, rfl⟩
      · exact hu s hs
    | cup x =>
      obtain ⟨M, h2, h3⟩ := isPath_append_iff.1 h.isPath_right
      obtain ⟨u', v', hu', hv', h4⟩ := exists_eqv_caps_cups_of_cup hd u ⟨l, .cup x, r⟩ ⟨x, rfl⟩ hu
        (show IsPath X (_ :: u) M from ⟨hw.1, h2⟩)
      refine ⟨u', v' ++ v, hu', ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact hv' t ht
        · exact hv t ht
      · have h5 := h4.append (Eqv.refl h3)
        rw [List.append_assoc] at h5
        exact h1.trans h5

/-- A word of caps alone is empty when it starts from at most one label. -/
theorem IsPath.eq_nil_of_caps {X Y : List S.Label} {u : List (Slab S)} (hu : IsPath X u Y)
    (hc : ∀ s ∈ u, ∃ y, s.gen = .cap y) (hX : X.length ≤ 1) : u = [] := by
  cases u with
  | nil => rfl
  | cons s u =>
    obtain ⟨rfl, -⟩ : X = s.src ∧ IsPath s.tgt u Y := hu
    obtain ⟨y, hy⟩ := hc s List.mem_cons_self
    obtain ⟨l, g, r⟩ := s
    obtain rfl : g = .cap y := hy
    simp only [Slab.src, Gen.dom, List.length_append, List.length_cons, List.length_nil] at hX
    omega

/-- A word of cups alone adds two labels for every cup. -/
theorem IsPath.length_of_cups {X Y : List S.Label} {v : List (Slab S)} (hv : IsPath X v Y)
    (hc : ∀ s ∈ v, ∃ x, s.gen = .cup x) : Y.length = X.length + 2 * v.length := by
  induction v generalizing X with
  | nil =>
    obtain rfl : X = Y := hv
    simp
  | cons s v ih =>
    obtain ⟨rfl, hv'⟩ : X = s.src ∧ IsPath s.tgt v Y := hv
    have h := ih hv' fun t ht => hc t (List.mem_cons_of_mem _ ht)
    obtain ⟨x, hx⟩ := hc s List.mem_cons_self
    obtain ⟨l, g, r⟩ := s
    obtain rfl : g = .cup x := hx
    simp only [Slab.tgt, Gen.cod, Slab.src, Gen.dom, List.length_append, List.length_cons,
      List.length_nil] at h ⊢
    omega

/-- When no label is its own double dual, a word without boxes from one label to one label
joins equal labels: cups and caps do not turn a strand into its double dual. -/
theorem IsPath.eq_of_singleton (hd : ∀ y : S.Label, S.dual (S.dual y) ≠ y) {x y : S.Label}
    {w : List (Slab S)} (hw : IsPath [x] w [y]) (hb : ∀ s ∈ w, ∀ f, s.gen ≠ .box f) : x = y := by
  obtain ⟨u, v, hu, hv, h⟩ := exists_eqv_caps_cups hd hw hb
  obtain ⟨M, h2, h3⟩ := isPath_append_iff.1 h.isPath_right
  obtain rfl : u = [] := h2.eq_nil_of_caps hu (by simp)
  obtain rfl : [x] = M := h2
  have h4 := h3.length_of_cups hv
  obtain rfl : v = [] := by
    cases v with
    | nil => rfl
    | cons s v => simp at h4
  have h5 : [x] = [y] := h3
  simpa using h5

/-! ### Isomorphisms -/

/-- When no label is its own double dual, the only isomorphisms of the word category are the
identities: two morphisms that are inverse to each other join equal objects, and are
identities. -/
theorem eq_eqToHom_of_comp_eq_id (hd : ∀ y : S.Label, S.dual (S.dual y) ≠ y) {X Y : Obj S}
    (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X) (hgf : g ≫ f = 𝟙 Y) :
    ∃ h : X = Y, f = eqToHom h := by
  induction f using hom_induction with | _ w =>
  induction g using hom_induction with | _ w' =>
  obtain ⟨w, hw⟩ := w
  obtain ⟨w', hw'⟩ := w'
  have e1 : Eqv X.as X.as (w ++ w') [] := ⟨hw.append hw', rfl, hfg⟩
  have e2 : Eqv Y.as Y.as (w' ++ w) [] := ⟨hw'.append hw, rfl, hgf⟩
  have c1 : ∀ a : List Bool, a.length = X.as.length → ∃ z, Colours w a z ∧ Colours w' z a :=
    fun a ha => colours_append.1 ((e1.colours_iff ha a).2 rfl)
  have c2 : ∀ b : List Bool, b.length = Y.as.length → ∃ z, Colours w' b z ∧ Colours w z b :=
    fun b hb => colours_append.1 ((e2.colours_iff hb b).2 rfl)
  obtain ⟨z₀, hz₀, -⟩ := c1 (List.replicate X.as.length false) (by simp)
  obtain ⟨u, v, hu, hv, e⟩ := exists_eqv_caps_cups hd hw hz₀.ne_box
  have hu0 : u = [] := by
    match u, hu, e with
    | [], _, _ => rfl
    | c :: u, hu, e =>
      exfalso
      obtain ⟨y, hy⟩ := hu c (by simp)
      obtain ⟨l, g, r⟩ := c
      obtain rfl : g = .cap y := hy
      have hX : X.as = l ++ (S.dual y :: y :: r) := e.isPath_right.1
      have ha : (List.replicate l.length false ++
          (false :: true :: List.replicate r.length false)).length = X.as.length := by
        simp [hX]
      obtain ⟨z, hz, -⟩ := c1 _ ha
      obtain ⟨z', ⟨u₁, p, q, v₁, hu₁, hv₁, ⟨⟨c, rfl⟩, rfl⟩, h1, -⟩, -⟩ := (e.colours_iff ha z).1 hz
      obtain ⟨-, h2⟩ := List.append_inj h1 (by simp [hu₁])
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h2
      exact Bool.false_ne_true (h2.1.trans h2.2.1.symm)
  subst hu0
  have hv0 : v = [] := by
    rcases List.eq_nil_or_concat' v with rfl | ⟨v₀, d, rfl⟩
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := hv d (by simp)
      obtain ⟨l, g, r⟩ := d
      obtain rfl : g = .cup x := hx
      obtain ⟨M, -, hM⟩ := isPath_append_iff.1
        (show IsPath X.as (v₀ ++ [_]) Y.as from e.isPath_right)
      have hY : Y.as = l ++ (x :: S.dual x :: r) := hM.2.symm
      have hb : (List.replicate l.length false ++
          (false :: true :: List.replicate r.length false)).length = Y.as.length := by
        simp [hY]
      obtain ⟨z, hz, hz'⟩ := c2 _ hb
      have hzl : z.length = X.as.length := hw'.colours_length hz hb
      obtain ⟨z'', -, z₃, ⟨u₁, p, q, v₁, hu₁, hv₁, ⟨rfl, c, rfl⟩, -, h1⟩, h2⟩ :=
        colours_append.1 (show Colours (v₀ ++ [_]) z _ from (e.colours_iff hzl _).1 hz')
      obtain rfl : z₃ = _ := h2
      obtain ⟨-, h3⟩ := List.append_inj h1 (by simp [hu₁])
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h3
      exact Bool.false_ne_true (h3.1.trans h3.2.1.symm)
  subst hv0
  obtain rfl : X = Y := e.isPath_right
  exact ⟨rfl, e.homMk_eq hw rfl⟩

end Autonomous.WordCat
