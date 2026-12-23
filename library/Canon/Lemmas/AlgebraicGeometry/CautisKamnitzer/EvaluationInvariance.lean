import Canon.AlgebraicGeometry.CautisKamnitzer.Tangle

/-!
# Values of tangle diagrams are invariants once the elementary relations hold

A tangle diagram is evaluated piece by piece. If composition is associative with units and the
values of the pieces satisfy the finitely many relations between elementary tangles (exchange of
heights, the zigzags, the pitchfork moves, and the three Reidemeister moves), then isotopic diagrams
have equal values. For isomorphism classes of kernels this is the reduction of the invariance of
the Cautis–Kamnitzer kernels to those relations; `evaluate_map` passes to such classes.

## Main results

* `CautisKamnitzer.evaluate_eq_of_isotopic`
* `CautisKamnitzer.evaluate_eq_conv_of_stack`
* `CautisKamnitzer.evaluate_map`
-/

universe w w'

namespace CautisKamnitzer.Evaluation

open Diagram Diagram.Layered TangleDiagram

/-- The shape of a piece: a cap, a cup or a crossing of one of the four types. -/
inductive Shape : Type
  | cap
  | cup
  | cross (l : Fin 4)

/-- The number of ends of a shape above it. -/
def Shape.top : Shape → ℕ
  | .cap => 0
  | .cup => 2
  | .cross _ => 2

/-- The number of ends of a shape below it. -/
def Shape.bot : Shape → ℕ
  | .cap => 2
  | .cup => 0
  | .cross _ => 2

/-- The shape of a piece. -/
def shapeOf : Piece Bool PEmpty.{1} → Shape
  | .inl f => f.elim
  | .inr (.inl _) => .cap
  | .inr (.inr (.inl _)) => .cup
  | .inr (.inr (.inr (x, y, o))) => .cross (crossingType x y o)

theorem length_cod (g : Piece Bool PEmpty.{1}) :
    (g.cod Bool.not PEmpty.elim).length = (shapeOf g).top := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals rfl

theorem length_dom (g : Piece Bool PEmpty.{1}) :
    (g.dom Bool.not PEmpty.elim).length = (shapeOf g).bot := by
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals rfl

variable {K : ℕ → ℕ → Sort w}
  (one : ∀ k, K k k) (conv : ∀ {a b c}, K b c → K a b → K a c)
  (cap : ∀ k, Fin (k + 1) → K k (k + 2)) (cup : ∀ k, Fin (k + 1) → K (k + 2) k)
  (cross : Fin 4 → ∀ k, Fin (k + 1) → K (k + 2) (k + 2))

/-- The value of a shape with `i` strands before it and `r` after it. -/
def placed : ∀ (s : Shape) (i r : ℕ), K (i + s.top + r) (i + s.bot + r)
  | .cap, i, r => cast (congrArg₂ K (by simp [Shape.top]) (by simp [Shape.bot]; omega))
      (cap (i + r) ⟨i, by omega⟩)
  | .cup, i, r => cast (congrArg₂ K (by simp [Shape.top]; omega) (by simp [Shape.bot]))
      (cup (i + r) ⟨i, by omega⟩)
  | .cross l, i, r => cast (congrArg₂ K (by simp [Shape.top]; omega) (by simp [Shape.bot]; omega))
      (cross l (i + r) ⟨i, by omega⟩)

/-- Composition along an equality of the numbers of strands. -/
def comp {a b b' c : ℕ} (f : K b c) (g : K a b') (e : b' = b) : K a c :=
  conv f (cast (congrArg (K a) e) g)

variable {one} in
theorem one_heq {k k' : ℕ} (h : k = k') : HEq (one k) (one k') := by subst h; rfl

variable {conv} in
theorem comp_heq {a b b' c a₁ b₁ b₁' c₁ : ℕ} {f : K b c} {g : K a b'} {f₁ : K b₁ c₁}
    {g₁ : K a₁ b₁'} {e : b' = b} {e₁ : b₁' = b₁} (ha : a = a₁) (hc : c = c₁) (hb : b = b₁)
    (hf : HEq f f₁) (hg : HEq g g₁) : HEq (comp @conv f g e) (comp @conv f₁ g₁ e₁) := by
  subst ha hc hb e e₁
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

variable {cap} in
theorem cap_heq {k k' : ℕ} {i : Fin (k + 1)} {i' : Fin (k' + 1)} (hk : k = k')
    (hi : i.val = i'.val) : HEq (cap k i) (cap k' i') := by
  subst hk; rw [Fin.ext hi]

variable {cup} in
theorem cup_heq {k k' : ℕ} {i : Fin (k + 1)} {i' : Fin (k' + 1)} (hk : k = k')
    (hi : i.val = i'.val) : HEq (cup k i) (cup k' i') := by
  subst hk; rw [Fin.ext hi]

variable {cross} in
theorem cross_heq {k k' : ℕ} {l : Fin 4} {i : Fin (k + 1)} {i' : Fin (k' + 1)} (hk : k = k')
    (hi : i.val = i'.val) : HEq (cross l k i) (cross l k' i') := by
  subst hk; rw [Fin.ext hi]

/-- The relations between the values of elementary tangles: an associative composition with units;
pieces side by side in either order; both zigzags; curls with crossings of the first two types;
both pitchfork moves; the second and the third Reidemeister moves. -/
structure Relations : Prop where
  assoc : ∀ {a b c d} (f : K c d) (g : K b c) (h : K a b),
    conv (conv f g) h = conv f (conv g h)
  one_conv : ∀ {a b} (f : K a b), conv (one b) f = f
  conv_one : ∀ {a b} (f : K a b), conv f (one a) = f
  interchange : ∀ (s s' : Shape) (i m r : ℕ),
    HEq (comp @conv (placed cap cup cross s i (m + s'.bot + r))
        (placed cap cup cross s' (i + s.top + m) r) (by omega))
      (comp @conv (placed cap cup cross s' (i + s.bot + m) r)
        (placed cap cup cross s i (m + s'.top + r)) (by omega))
  zigzag : ∀ (k i : ℕ) (hi : i < k),
    conv (cup k ⟨i, by omega⟩) (cap k ⟨i + 1, by omega⟩) = one k ∧
      conv (cup k ⟨i + 1, by omega⟩) (cap k ⟨i, by omega⟩) = one k
  curl : ∀ (k i : ℕ) (hi : i < k) (l : Fin 4), l = 0 ∨ l = 1 →
    conv (cup k ⟨i + 1, by omega⟩) (conv (cross l k ⟨i, by omega⟩) (cap k ⟨i + 1, by omega⟩)) =
        one k ∧
      conv (cup k ⟨i, by omega⟩) (conv (cross l k ⟨i + 1, by omega⟩) (cap k ⟨i, by omega⟩)) =
        one k
  pitchfork : ∀ (k i : ℕ) (hi : i < k) (z x o : Bool),
    conv (cross (crossingType z x o) k ⟨i + 1, by omega⟩) (cap k ⟨i, by omega⟩) =
        conv (cross (crossingType (!x) z (!o)) k ⟨i, by omega⟩) (cap k ⟨i + 1, by omega⟩) ∧
      conv (cup k ⟨i + 1, by omega⟩) (cross (crossingType z x o) k ⟨i, by omega⟩) =
        conv (cup k ⟨i, by omega⟩) (cross (crossingType (!x) z (!o)) k ⟨i + 1, by omega⟩)
  reidemeisterTwo : ∀ (k : ℕ) (i : Fin (k + 1)) (x y o : Bool),
    conv (cross (crossingType x y o) k i) (cross (crossingType y x (!o)) k i) = one (k + 2)
  reidemeisterThree : ∀ (k i : ℕ) (hi : i < k) (x y z o : Bool),
    conv (cross (crossingType x y o) k ⟨i, by omega⟩)
        (conv (cross (crossingType x z o) k ⟨i + 1, by omega⟩)
          (cross (crossingType y z o) k ⟨i, by omega⟩)) =
      conv (cross (crossingType y z o) k ⟨i + 1, by omega⟩)
        (conv (cross (crossingType x z o) k ⟨i, by omega⟩)
          (cross (crossingType x y o) k ⟨i + 1, by omega⟩))

/-- The value of a layer is that of its shape at its place. -/
theorem layerValue_heq (l : TangleLayer) :
    HEq (layerValue cap cup cross l) (placed cap cup cross (shapeOf l.2.1) l.1.length l.2.2.length) := by
  rcases l with ⟨p, f | x | x | ⟨x, y, o⟩, q⟩
  · exact f.elim
  all_goals exact (cast_heq _ _).trans (cast_heq _ _).symm

/-- The value of a sequence of layers splits off its lowest layer. -/
theorem pathValue_cons_heq {u v : List Bool} (l : TangleLayer) (ls : List TangleLayer)
    (h : IsTanglePath u (l :: ls) v) :
    HEq (pathValue one @conv cap cup cross u (l :: ls) v h)
      (conv (layerValue cap cup cross l) (pathValue one @conv cap cup cross _ ls v h.2)) :=
  cast_heq _ _

theorem pathValue_nil_heq {u v : List Bool} (h : IsTanglePath u [] v) :
    HEq (pathValue one @conv cap cup cross u [] v h) (one u.length) :=
  cast_heq _ _

theorem pathValue_congr {u v u' v' : List Bool} {ls ls' : List TangleLayer} (hu : u = u')
    (hv : v = v') (hls : ls = ls') (h : IsTanglePath u ls v) (h' : IsTanglePath u' ls' v') :
    HEq (pathValue one @conv cap cup cross u ls v h)
      (pathValue one @conv cap cup cross u' ls' v' h') := by
  subst hu hv hls; rfl

/-- The ends above a sequence of layers are determined by those below it. -/
theorem top_unique : ∀ {ls : List TangleLayer} {u v v' : List Bool},
    IsTanglePath u ls v → IsTanglePath u ls v' → v = v'
  | [], _, _, _, h, h' => h.symm.trans h'
  | _ :: _, _, _, _, h, h' => top_unique h.2 h'.2

/-- The ends below a sequence of layers are determined by those above it. -/
theorem bottom_unique : ∀ {ls : List TangleLayer} {u u' v : List Bool},
    IsTanglePath u ls v → IsTanglePath u' ls v → u = u'
  | [], _, _, _, h, h' => h.trans h'.symm
  | _ :: _, _, _, _, h, h' => h.1.trans h'.1.symm

/-- A sequence of layers put together from two has ends in between. -/
theorem exists_middle : ∀ {ls ls' : List TangleLayer} {u v : List Bool},
    IsTanglePath u (ls ++ ls') v → ∃ m, IsTanglePath u ls m ∧ IsTanglePath m ls' v
  | [], _, u, _, h => ⟨u, rfl, h⟩
  | _ :: _, _, _, _, h => by
    obtain ⟨m, h₁, h₂⟩ := exists_middle h.2
    exact ⟨m, ⟨h.1, h₁⟩, h₂⟩

variable {one conv cap cup cross}

/-- The value of one sequence of layers below another is the composite of the values. -/
theorem pathValue_append
    (assoc : ∀ {a b c d} (f : K c d) (g : K b c) (h : K a b),
      conv (conv f g) h = conv f (conv g h))
    (one_conv : ∀ {a b} (f : K a b), conv (one b) f = f) :
    ∀ {ls ls' : List TangleLayer} {u m v : List Bool} (h₁ : IsTanglePath u ls m)
      (h₂ : IsTanglePath m ls' v) (h : IsTanglePath u (ls ++ ls') v),
      pathValue one @conv cap cup cross u (ls ++ ls') v h =
        conv (pathValue one @conv cap cup cross u ls m h₁)
          (pathValue one @conv cap cup cross m ls' v h₂)
  | [], _, u, m, _, h₁, h₂, h => by
    obtain rfl : u = m := h₁
    exact (one_conv _).symm
  | l :: ls, ls', _, m, v, h₁, h₂, h => by
    obtain ⟨rfl, h₁'⟩ := h₁
    have ih := pathValue_append assoc one_conv h₁' h₂ h.2
    simp only [List.cons_append, pathValue, cast_eq]
    rw [ih, assoc]

/-- Two layers have the composite of the values of their shapes. -/
theorem pathValue_pair_heq (R : Relations one @conv cap cup cross) {u v : List Bool}
    (l₁ l₂ : TangleLayer) (h : IsTanglePath u [l₁, l₂] v) :
    ∃ e, HEq (pathValue one @conv cap cup cross u [l₁, l₂] v h)
      (comp @conv (placed cap cup cross (shapeOf l₁.2.1) l₁.1.length l₁.2.2.length)
        (placed cap cup cross (shapeOf l₂.2.1) l₂.1.length l₂.2.2.length) e) := by
  obtain ⟨rfl, hm, rfl⟩ := h
  have hlen : ∀ l : TangleLayer, (l.dom Bool.not PEmpty.elim).length =
      l.1.length + (shapeOf l.2.1).bot + l.2.2.length ∧
      (l.cod Bool.not PEmpty.elim).length =
      l.1.length + (shapeOf l.2.1).top + l.2.2.length := fun l => by
    simp [Layer.dom, Layer.cod, length_dom, length_cod, Nat.add_assoc]
  refine ⟨by rw [← (hlen l₂).1, ← hm, (hlen l₁).2], ?_⟩
  refine (pathValue_cons_heq one @conv cap cup cross _ _ _).trans ?_
  simp only [pathValue, cast_eq, R.conv_one]
  have h₂ : HEq (cast (congrArg (K _) (congrArg List.length hm).symm)
      (layerValue cap cup cross l₂)) (layerValue cap cup cross l₂) := cast_heq _ _
  exact comp_heq (f := layerValue cap cup cross l₁) (e := rfl) (hlen l₂).2 (hlen l₁).1 (hlen l₁).2
    (layerValue_heq cap cup cross l₁) (h₂.trans (layerValue_heq cap cup cross l₂))

/-- Three layers have the composite of the values of their shapes. -/
theorem pathValue_triple_heq (R : Relations one @conv cap cup cross) {u v : List Bool}
    (l₁ l₂ l₃ : TangleLayer) (h : IsTanglePath u [l₁, l₂, l₃] v) :
    ∃ e e', HEq (pathValue one @conv cap cup cross u [l₁, l₂, l₃] v h)
      (comp @conv (placed cap cup cross (shapeOf l₁.2.1) l₁.1.length l₁.2.2.length)
        (comp @conv (placed cap cup cross (shapeOf l₂.2.1) l₂.1.length l₂.2.2.length)
          (placed cap cup cross (shapeOf l₃.2.1) l₃.1.length l₃.2.2.length) e) e') := by
  obtain ⟨rfl, h'⟩ := h
  obtain ⟨e, he⟩ := pathValue_pair_heq R l₂ l₃ h'
  obtain ⟨h₂, h₃, rfl⟩ := h'
  have hdom : ∀ l : TangleLayer, (l.dom Bool.not PEmpty.elim).length =
      l.1.length + (shapeOf l.2.1).bot + l.2.2.length := fun l => by
    simp [Layer.dom, length_dom, Nat.add_assoc]
  have hcod : ∀ l : TangleLayer, (l.cod Bool.not PEmpty.elim).length =
      l.1.length + (shapeOf l.2.1).top + l.2.2.length := fun l => by
    simp [Layer.cod, length_cod, Nat.add_assoc]
  refine ⟨e, by rw [← hdom, ← h₂, hcod], (pathValue_cons_heq one @conv cap cup cross _ _ _).trans ?_⟩
  exact comp_heq (f := layerValue cap cup cross l₁) (e := rfl) (hcod l₃) (hdom l₁) (hcod l₁)
    (layerValue_heq cap cup cross l₁) he

/-- A composite of two shapes at places where the numbers of strands already agree. -/
theorem comp_placed_eq {a b c : ℕ} {s s' : Shape} {i r i' r' : ℕ} {f : K b c} {g : K a b} {e}
    (hb : i + s.top + r = b) (hc : i + s.bot + r = c) (ha : i' + s'.top + r' = a)
    (hf : HEq (placed cap cup cross s i r) f) (hg : HEq (placed cap cup cross s' i' r') g) :
    HEq (comp @conv (placed cap cup cross s i r) (placed cap cup cross s' i' r') e) (conv f g) :=
  comp_heq (e₁ := rfl) ha hc hb hf hg

theorem placed_cap_heq (i r k : ℕ) (j : Fin (k + 1)) (hk : i + r = k) (hi : i = j.val) :
    HEq (placed cap cup cross .cap i r) (cap k j) :=
  (cast_heq _ _).trans (cap_heq hk hi)

theorem placed_cup_heq (i r k : ℕ) (j : Fin (k + 1)) (hk : i + r = k) (hi : i = j.val) :
    HEq (placed cap cup cross .cup i r) (cup k j) :=
  (cast_heq _ _).trans (cup_heq hk hi)

theorem placed_cross_heq (l : Fin 4) (i r k : ℕ) (j : Fin (k + 1)) (hk : i + r = k)
    (hi : i = j.val) : HEq (placed cap cup cross (.cross l) i r) (cross l k j) :=
  (cast_heq _ _).trans (cross_heq hk hi)

theorem placed_congr {s : Shape} {i r i' r' : ℕ} (hi : i = i') (hr : r = r') :
    HEq (placed cap cup cross s i r) (placed cap cup cross s i' r') := by
  subst hi hr; rfl

open Piece in
/-- A local move, with straight strands at the sides, keeps the value. -/
theorem pathValue_eq_of_move (R : Relations one @conv cap cup cross) {M M' : List TangleLayer}
    (hm : Move Bool.not PEmpty.elim PEmpty.elim M M') (p q : List Bool) {a b : List Bool}
    (h : IsTanglePath a (M.map (Layer.whisker p q)) b)
    (h' : IsTanglePath a (M'.map (Layer.whisker p q)) b) :
    pathValue one @conv cap cup cross a _ b h = pathValue one @conv cap cup cross a _ b h' := by
  apply eq_of_heq
  rcases hm with ⟨g, g', m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ |
    ⟨z, x, o, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ |
    ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, o, _⟩
  · obtain ⟨e, he⟩ := pathValue_pair_heq R _ _ h
    obtain ⟨e', he'⟩ := pathValue_pair_heq R _ _ h'
    refine he.trans (HEq.trans ?_ he'.symm)
    have hi := R.interchange (shapeOf g) (shapeOf g') p.length m.length q.length
    refine HEq.trans (comp_heq ?_ ?_ ?_ ?_ ?_) (hi.trans (comp_heq ?_ ?_ ?_ ?_ ?_))
    all_goals first
      | (refine placed_congr ?_ ?_ <;> simp [Layer.whisker, length_cod, length_dom] <;> omega)
      | (simp [Layer.whisker, length_cod, length_dom]; omega)
  · obtain ⟨e, he⟩ := pathValue_pair_heq R _ _ h
    have ha : a = p ++ ([x] ++ q) := by simpa [Layer.dom, Layer.whisker, Piece.dom, Piece.cup] using h.1
    refine he.trans (HEq.trans ?_ (pathValue_nil_heq one @conv cap cup cross h').symm)
    simp only [Layer.whisker, shapeOf, Piece.cap, Piece.cup, List.length_append, List.length_cons,
      List.length_nil] at e ⊢
    refine (comp_placed_eq ?_ ?_ ?_ (placed_cup_heq _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_)
      (placed_cap_heq _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_)).trans ?_
    all_goals try (simp [Shape.top, Shape.bot]; try omega)
    rw [(R.zigzag (p.length + q.length + 1) p.length (by omega)).1]
    exact one_heq (by simp [ha]; omega)
  · obtain ⟨e, he⟩ := pathValue_pair_heq R _ _ h
    have ha : a = p ++ ([!x] ++ q) := by simpa [Layer.dom, Layer.whisker, Piece.dom, Piece.cup] using h.1
    refine he.trans (HEq.trans ?_ (pathValue_nil_heq one @conv cap cup cross h').symm)
    simp only [Layer.whisker, shapeOf, Piece.cap, Piece.cup, List.length_append, List.length_cons,
      List.length_nil] at e ⊢
    refine (comp_placed_eq ?_ ?_ ?_ (placed_cup_heq _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_)
      (placed_cap_heq _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_)).trans ?_
    all_goals try (simp [Shape.top, Shape.bot]; try omega)
    rw [(R.zigzag (p.length + q.length + 1) p.length (by omega)).2]
    exact one_heq (by simp [ha]; omega)
  · obtain ⟨e, he⟩ := pathValue_pair_heq R _ _ h
    obtain ⟨e', he'⟩ := pathValue_pair_heq R _ _ h'
    refine he.trans (HEq.trans ?_ he'.symm)
    simp only [Layer.whisker, shapeOf, Piece.cap, Piece.cross, List.length_append, List.length_cons,
      List.length_nil] at e e' ⊢
    refine (comp_placed_eq ?_ ?_ ?_
      (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_)
      (placed_cap_heq _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_)).trans
      (HEq.trans ?_ (comp_placed_eq ?_ ?_ ?_
      (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_)
      (placed_cap_heq _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_)).symm)
    all_goals try (simp [Shape.top, Shape.bot]; try omega)
    exact (R.pitchfork (p.length + q.length + 1) p.length (by omega) z x o).1
  · obtain ⟨e, he⟩ := pathValue_pair_heq R _ _ h
    obtain ⟨e', he'⟩ := pathValue_pair_heq R _ _ h'
    refine he.trans (HEq.trans ?_ he'.symm)
    simp only [Layer.whisker, shapeOf, Piece.cup, Piece.cross, List.length_append, List.length_cons,
      List.length_nil] at e e' ⊢
    refine (comp_placed_eq ?_ ?_ ?_
      (placed_cup_heq _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_)
      (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_)).trans
      (HEq.trans ?_ (comp_placed_eq ?_ ?_ ?_
      (placed_cup_heq _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_)
      (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_)).symm)
    all_goals try (simp [Shape.top, Shape.bot]; try omega)
    exact (R.pitchfork (p.length + q.length + 1) p.length (by omega) z x o).2
  · obtain ⟨e, he⟩ := pathValue_pair_heq R _ _ h
    have ha : a = p ++ ([x, y] ++ q) := by
      simpa [Layer.dom, Layer.whisker, Piece.dom, Piece.cross] using h.1
    refine he.trans (HEq.trans ?_ (pathValue_nil_heq one @conv cap cup cross h').symm)
    simp only [Layer.whisker, shapeOf, Piece.cross, List.length_append, List.length_nil] at e ⊢
    refine (comp_placed_eq ?_ ?_ ?_
      (placed_cross_heq _ _ _ (p.length + q.length) ⟨p.length, by omega⟩ ?_ ?_)
      (placed_cross_heq _ _ _ (p.length + q.length) ⟨p.length, by omega⟩ ?_ ?_)).trans ?_
    all_goals try (simp [Shape.top, Shape.bot]; try omega)
    rw [R.reidemeisterTwo]
    exact one_heq (by simp [ha]; omega)
  · obtain ⟨e, e₂, he⟩ := pathValue_triple_heq R _ _ _ h
    obtain ⟨e', e₂', he'⟩ := pathValue_triple_heq R _ _ _ h'
    refine he.trans (HEq.trans ?_ he'.symm)
    simp only [Layer.whisker, shapeOf, Piece.cross, List.length_append, List.length_cons,
      List.length_nil] at e e₂ e' e₂' ⊢
    refine (comp_heq (e₁ := rfl) ?_ ?_ ?_
      (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_)
      (comp_placed_eq ?_ ?_ ?_
        (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_)
        (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_))).trans
      (HEq.trans ?_ (comp_heq (e₁ := rfl) ?_ ?_ ?_
      (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_)
      (comp_placed_eq ?_ ?_ ?_
        (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_)
        (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_))).symm)
    all_goals try (simp [Shape.top, Shape.bot]; try omega)
    exact R.reidemeisterThree (p.length + q.length + 1) p.length (by omega) x y z o
  · exact f.elim

open Piece in
/-- Removing a curl, with straight strands at the sides, keeps the value. -/
theorem pathValue_eq_of_curl (R : Relations one @conv cap cup cross) {M : List TangleLayer}
    (hm : IsCurl M) (p q : List Bool) {a b : List Bool}
    (h : IsTanglePath a (M.map (Layer.whisker p q)) b) (h' : IsTanglePath a [] b) :
    pathValue one @conv cap cup cross a _ b h = pathValue one @conv cap cup cross a _ b h' := by
  apply eq_of_heq
  obtain ⟨x, o, hM⟩ := hm
  have hl : crossingType x x o = 0 ∨ crossingType x x o = 1 := by
    cases x <;> cases o <;> simp [crossingType]
  rcases hM with rfl | rfl
  · obtain ⟨e, e₂, he⟩ := pathValue_triple_heq R _ _ _ h
    have ha : a = p ++ ([x] ++ q) := by
      simpa [Layer.dom, Layer.whisker, Piece.dom, Piece.cup] using h.1
    refine he.trans (HEq.trans ?_ (pathValue_nil_heq one @conv cap cup cross h').symm)
    simp only [Layer.whisker, shapeOf, Piece.cap, Piece.cup, Piece.cross, List.length_append,
      List.length_cons, List.length_nil] at e e₂ ⊢
    refine (comp_heq (e₁ := rfl) ?_ ?_ ?_
      (placed_cup_heq _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_)
      (comp_placed_eq ?_ ?_ ?_
        (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_)
        (placed_cap_heq _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_))).trans ?_
    all_goals try (simp [Shape.top, Shape.bot]; try omega)
    refine (heq_of_eq (R.curl (p.length + q.length + 1) p.length (by omega) _ hl).1).trans ?_
    exact one_heq (by simp [ha]; omega)
  · obtain ⟨e, e₂, he⟩ := pathValue_triple_heq R _ _ _ h
    have ha : a = p ++ ([x] ++ q) := by
      simpa [Layer.dom, Layer.whisker, Piece.dom, Piece.cup] using h.1
    refine he.trans (HEq.trans ?_ (pathValue_nil_heq one @conv cap cup cross h').symm)
    simp only [Layer.whisker, shapeOf, Piece.cap, Piece.cup, Piece.cross, List.length_append,
      List.length_cons, List.length_nil] at e e₂ ⊢
    refine (comp_heq (e₁ := rfl) ?_ ?_ ?_
      (placed_cup_heq _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_)
      (comp_placed_eq ?_ ?_ ?_
        (placed_cross_heq _ _ _ (p.length + q.length + 1) ⟨p.length + 1, by omega⟩ ?_ ?_)
        (placed_cap_heq _ _ (p.length + q.length + 1) ⟨p.length, by omega⟩ ?_ ?_))).trans ?_
    all_goals try (simp [Shape.top, Shape.bot]; try omega)
    refine (heq_of_eq (R.curl (p.length + q.length + 1) p.length (by omega) _ hl).2).trans ?_
    exact one_heq (by simp [ha]; omega)

/-- Replacing consecutive layers by layers with the same value keeps the value. -/
theorem pathValue_eq_of_middle (R : Relations one @conv cap cup cross) {B C X X' : List TangleLayer}
    {u v : List Bool} (h : IsTanglePath u (B ++ X ++ C) v) (h' : IsTanglePath u (B ++ X' ++ C) v)
    (hX : ∀ {a b} (ha : IsTanglePath a X b) (ha' : IsTanglePath a X' b),
      pathValue one @conv cap cup cross a X b ha = pathValue one @conv cap cup cross a X' b ha') :
    pathValue one @conv cap cup cross u _ v h = pathValue one @conv cap cup cross u _ v h' := by
  obtain ⟨n, hBX, hC⟩ := exists_middle h
  obtain ⟨m, hB, hX₁⟩ := exists_middle hBX
  obtain ⟨n', hBX', hC'⟩ := exists_middle h'
  obtain ⟨m', hB', hX₁'⟩ := exists_middle hBX'
  obtain rfl := top_unique hB hB'
  obtain rfl := bottom_unique hC hC'
  rw [pathValue_append (one := one) (conv := @conv) R.assoc R.one_conv hBX hC h, pathValue_append (one := one) (conv := @conv) R.assoc R.one_conv hBX' hC' h',
    pathValue_append (one := one) (conv := @conv) R.assoc R.one_conv hB hX₁ hBX,
    pathValue_append (one := one) (conv := @conv) R.assoc R.one_conv hB' hX₁' hBX', hX hX₁ hX₁']

/-- **Isotopic diagrams have the same value**, once the relations between elementary tangles
hold. -/
theorem evaluate_eq_of_isotopic (R : Relations one @conv cap cup cross) {u v : List Bool}
    {D D' : TangleDiagram u v} (h : D.Isotopic D') :
    D.evaluate one @conv cap cup cross = D'.evaluate one @conv cap cup cross := by
  induction h with
  | rel A A' hr =>
    obtain ⟨A, hA⟩ := A
    obtain ⟨A', hA'⟩ := A'
    rcases hr with ⟨B, C, M, M', p, q, hm, e, e'⟩ | ⟨B, C, M, p, q, hm, e, e'⟩
    · dsimp only at e e'
      subst e e'
      exact pathValue_eq_of_middle R hA hA' fun ha ha' => pathValue_eq_of_move R hm p q ha ha'
    · dsimp only at e e'
      subst e e'
      have hA'' : IsTanglePath u (B ++ [] ++ C) v := by simpa using hA'
      refine (pathValue_eq_of_middle R hA hA'' fun ha ha' =>
        pathValue_eq_of_curl R hm p q ha ha').trans ?_
      exact eq_of_heq (pathValue_congr one @conv cap cup cross rfl rfl (by simp) _ _)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A diagram below another has the composite of the values. -/
theorem evaluate_eq_conv_of_stack
    (assoc : ∀ {a b c d} (f : K c d) (g : K b c) (h : K a b),
      conv (conv f g) h = conv f (conv g h))
    (one_conv : ∀ {a b} (f : K a b), conv (one b) f = f)
    {u m v : List Bool} (T : TangleDiagram u m) (T' : TangleDiagram m v) :
    (T.stack T').evaluate one @conv cap cup cross =
      conv (T.evaluate one @conv cap cup cross) (T'.evaluate one @conv cap cup cross) :=
  pathValue_append (one := one) (conv := @conv) assoc one_conv T.2 T'.2 (T.stack T').2

/-- Evaluation commutes with maps that respect units, composition and the values of the pieces,
for instance with passing to isomorphism classes. -/
theorem evaluate_map {K' : ℕ → ℕ → Sort w'} (φ : ∀ {a b}, K a b → K' a b) (one' : ∀ k, K' k k)
    (conv' : ∀ {a b c}, K' b c → K' a b → K' a c)
    (hone : ∀ k, φ (one k) = one' k)
    (hconv : ∀ {a b c} (f : K b c) (g : K a b), φ (conv f g) = conv' (φ f) (φ g))
    {u v : List Bool} (D : TangleDiagram u v) :
    φ (D.evaluate one @conv cap cup cross) = D.evaluate one' @conv' (fun k i => φ (cap k i))
      (fun k i => φ (cup k i)) (fun l k i => φ (cross l k i)) := by
  have hc : ∀ {a b a' b' : ℕ} (f : K a b) (e₁ : a = a') (e₂ : b = b'),
      φ (cast (congrArg₂ K e₁ e₂) f) = cast (congrArg₂ K' e₁ e₂) (φ f) := by
    intro a b a' b' f e₁ e₂
    subst e₁ e₂
    rfl
  obtain ⟨ls, h⟩ := D
  induction ls generalizing u with
  | nil =>
    obtain rfl : u = v := h
    exact hone _
  | cons l ls ih =>
    obtain ⟨rfl, h⟩ := h
    simp only [evaluate, pathValue, cast_eq] at ih ⊢
    rw [hconv, ih h]
    congr 1
    rcases l with ⟨p, f | x | x | ⟨x, y, o⟩, q⟩
    · exact f.elim
    all_goals
      refine hc _ ?_ ?_ <;>
        simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod] <;>
          omega

end CautisKamnitzer.Evaluation
