import Canon.Lemmas.Autonomous.WordEval

/-!
# Evaluation of words in a strict model

A strict model of the generating data of a word category consists of sets of morphisms between
lists of labels, with a composition and a juxtaposition that satisfy the laws of a strict
monoidal category whose objects are the lists and whose tensor product is concatenation, with a
morphism for every generator, such that the cups and caps satisfy the zig-zag identities. The
free autonomous category on the generating data evaluates in every strict model, by a map that
is the identity on objects and is compatible with composition, whiskering and the generators.
-/

universe u w

open CategoryTheory MonoidalCategory

namespace Autonomous.WordCat

variable {S : Sig.{u}}

/-- A strict model of the generating data, on given sets `Hom v w` of morphisms between lists of
labels: identities, a composition and a juxtaposition that satisfy the laws of a strict monoidal
category on the lists with concatenation, a morphism for every generator, and the zig-zag
identities for the cups and caps. -/
structure StrictModel (S : Sig.{u}) (Hom : List S.Label → List S.Label → Type w) where
  /-- the identity of a list -/
  id : ∀ v, Hom v v
  /-- composition, in diagrammatic order -/
  comp : ∀ {u v w}, Hom u v → Hom v w → Hom u w
  /-- juxtaposition -/
  tensor : ∀ {u v w z}, Hom u v → Hom w z → Hom (u ++ w) (v ++ z)
  id_comp : ∀ {u v} (f : Hom u v), comp (id u) f = f
  comp_id : ∀ {u v} (f : Hom u v), comp f (id v) = f
  assoc : ∀ {u v w z} (f : Hom u v) (g : Hom v w) (h : Hom w z),
    comp (comp f g) h = comp f (comp g h)
  tensor_id : ∀ u v, tensor (id u) (id v) = id (u ++ v)
  tensor_comp : ∀ {u v w x y z} (f : Hom u v) (f' : Hom v w) (g : Hom x y) (g' : Hom y z),
    tensor (comp f f') (comp g g') = comp (tensor f g) (tensor f' g')
  tensor_assoc : ∀ {u v w z x y} (f : Hom u v) (g : Hom w z) (h : Hom x y),
    HEq (tensor (tensor f g) h) (tensor f (tensor g h))
  id_nil_tensor : ∀ {u v} (f : Hom u v), tensor (id []) f = f
  tensor_id_nil : ∀ {u v} (f : Hom u v), HEq (tensor f (id [])) f
  /-- the morphism of a generator -/
  gen : ∀ g : Gen S, Hom g.dom g.cod
  zig : ∀ x, comp (u := [x]) (v := [x, S.dual x, x]) (w := [x])
    (tensor (u := []) (v := [x, S.dual x]) (gen (.cup x)) (id [x]))
    (tensor (w := [S.dual x, x]) (z := []) (id [x]) (gen (.cap x))) = id [x]
  zag : ∀ x, comp (u := [S.dual x]) (v := [S.dual x, x, S.dual x]) (w := [S.dual x])
    (tensor (w := []) (z := [x, S.dual x]) (id [S.dual x]) (gen (.cup x)))
    (tensor (u := [S.dual x, x]) (v := []) (gen (.cap x)) (id [S.dual x])) = id [S.dual x]

namespace StrictModel

variable {Hom : List S.Label → List S.Label → Type w} (P : StrictModel S Hom)

/-- The morphism of a slab: its generator between the identities of its passive strands. -/
def slab (s : Slab S) : Hom s.src s.tgt :=
  P.tensor (P.id s.left) (P.tensor (P.gen s.gen) (P.id s.right))

/-- The morphism of a path of slabs: the composite of the morphisms of its slabs. -/
def path : (W : List (Slab S)) → {X Y : List S.Label} → IsPath X W Y → Hom X Y
  | [], X, _, h => cast (congrArg (Hom X) h) (P.id X)
  | s :: W, _, Y, h =>
    cast (congrArg (fun v => Hom v Y) h.1.symm) (P.comp (P.slab s) (path W h.2))

/-! ### Heterogeneous equalities between morphisms -/

/-- Identities of equal lists are equal. -/
theorem id_heq {u u' : List S.Label} (h : u = u') : HEq (P.id u) (P.id u') := by
  subst h; rfl

/-- Composition respects equalities of the lists and of the morphisms. -/
theorem comp_heq {u v w u' v' w' : List S.Label} (hu : u = u') (hv : v = v') (hw : w = w')
    {f : Hom u v} {f' : Hom u' v'} {g : Hom v w} {g' : Hom v' w'} (hf : HEq f f')
    (hg : HEq g g') : HEq (P.comp f g) (P.comp f' g') := by
  subst hu hv hw
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

/-- Juxtaposition respects equalities of the lists and of the morphisms. -/
theorem tensor_heq {u v w z u' v' w' z' : List S.Label} (hu : u = u') (hv : v = v')
    (hw : w = w') (hz : z = z') {f : Hom u v} {f' : Hom u' v'} {g : Hom w z} {g' : Hom w' z'}
    (hf : HEq f f') (hg : HEq g g') : HEq (P.tensor f g) (P.tensor f' g') := by
  subst hu hv hw hz
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

/-- The identity of a concatenation on the left of a juxtaposition. -/
theorem tensor_id_append_left (l a : List S.Label) {c d : List S.Label} (t : Hom c d) :
    HEq (P.tensor (P.id (l ++ a)) t) (P.tensor (P.id l) (P.tensor (P.id a) t)) := by
  rw [← P.tensor_id l a]
  exact P.tensor_assoc _ _ _

/-- The identity of a concatenation on the right of a juxtaposition. -/
theorem tensor_id_append_right {c d : List S.Label} (t : Hom c d) (a r : List S.Label) :
    HEq (P.tensor t (P.id (a ++ r))) (P.tensor (P.tensor t (P.id a)) (P.id r)) := by
  rw [← P.tensor_id a r]
  exact (P.tensor_assoc _ _ _).symm

/-- The identity of a concatenation of three lists on the left of a juxtaposition. -/
theorem tensor_id_append_append_left (l a m : List S.Label) {c d : List S.Label}
    (t : Hom c d) : HEq (P.tensor (P.id (l ++ (a ++ m))) t)
      (P.tensor (P.id l) (P.tensor (P.id a) (P.tensor (P.id m) t))) :=
  (P.tensor_id_append_left l (a ++ m) t).trans
    (P.tensor_heq rfl rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _) HEq.rfl
      (P.tensor_id_append_left a m t))

/-! ### Paths -/

/-- The morphism of a path depends only on the word and on the two ends. -/
theorem path_heq {W W' : List (Slab S)} (hW : W = W') {X X' Y Y' : List S.Label} (hX : X = X')
    (hY : Y = Y') (h : IsPath X W Y) (h' : IsPath X' W' Y') :
    HEq (P.path W h) (P.path W' h') := by
  subst hW hX hY; rfl

/-- The morphism of a path does not depend on the proofs that it is a path. -/
theorem path_congr {W W' : List (Slab S)} (e : W = W') {X Y : List S.Label} (h : IsPath X W Y)
    (h' : IsPath X W' Y) : P.path W h = P.path W' h' := by
  subst e; rfl

/-- The morphism of the empty path from a list to itself is the identity. -/
theorem path_nil (X : List S.Label) (h : IsPath X ([] : List (Slab S)) X) :
    P.path [] h = P.id X :=
  rfl

/-- The morphism of the empty path is an identity, whatever the form of its ends. -/
theorem path_nil_heq {X Y : List S.Label} (h : IsPath X ([] : List (Slab S)) Y) :
    HEq (P.path [] h) (P.id X) :=
  cast_heq _ _

/-- The morphism of a path that starts at the source of its first slab is the morphism of the
slab followed by the morphism of the rest. -/
theorem path_cons (s : Slab S) (W : List (Slab S)) {Y : List S.Label}
    (h : IsPath s.src (s :: W) Y) : P.path (s :: W) h = P.comp (P.slab s) (P.path W h.2) :=
  rfl

/-- The morphism of a path is the morphism of its first slab followed by the rest, whatever the
form of its source. -/
theorem path_cons_heq (s : Slab S) (W : List (Slab S)) {X Y : List S.Label}
    (h : IsPath X (s :: W) Y) :
    HEq (P.path (s :: W) h) (P.comp (P.slab s) (P.path W h.2)) :=
  cast_heq _ _

/-- The morphism of a path of one slab is the morphism of the slab. -/
theorem path_singleton (s : Slab S) {X Y : List S.Label} (h : IsPath X [s] Y) :
    HEq (P.path [s] h) (P.slab s) := by
  refine (P.path_cons_heq s [] h).trans ?_
  have h2 : s.tgt = Y := h.2
  subst h2
  rw [P.path_nil s.tgt h.2, P.comp_id]

/-- The morphism of a concatenation of paths is the composite. -/
theorem path_append {W W' : List (Slab S)} {X Y Z : List S.Label} (h : IsPath X W Y)
    (h' : IsPath Y W' Z) :
    P.path (W ++ W') (h.append h') = P.comp (P.path W h) (P.path W' h') := by
  induction W generalizing X with
  | nil =>
    cases h
    rw [P.path_nil _ rfl, P.id_comp]
    rfl
  | cons s W ih =>
    obtain ⟨rfl, h2⟩ := h
    rw [P.path_cons s W ⟨rfl, h2⟩, P.assoc, ← ih h2]
    rfl

/-- The morphism of a path of two slabs, from forms of the morphisms of the two slabs. -/
theorem path_pair (s t : Slab S) {X Y : List S.Label} (h : IsPath X [s, t] Y)
    {u v w : List S.Label} (hu : s.src = u) (hv : s.tgt = v) (hw : Y = w) {F : Hom u v}
    {G : Hom v w} (hF : HEq (P.slab s) F) (hG : HEq (P.slab t) G) :
    HEq (P.path [s, t] h) (P.comp F G) := by
  exact (P.path_cons_heq s [t] h).trans
    (P.comp_heq hu hv hw hF ((P.path_singleton t h.2).trans hG))

/-- Composition of juxtapositions of three morphisms. -/
theorem comp_tensor_tensor {a a' a'' b b' b'' c c' c'' : List S.Label} (f : Hom a a')
    (f' : Hom a' a'') (g : Hom b b') (g' : Hom b' b'') (k : Hom c c') (k' : Hom c' c'') :
    P.comp (P.tensor f (P.tensor g k)) (P.tensor f' (P.tensor g' k')) =
      P.tensor (P.comp f f') (P.tensor (P.comp g g') (P.comp k k')) := by
  rw [P.tensor_comp, P.tensor_comp]

/-- The two sides of a basic relation have the same morphism. -/
theorem path_basic {u v : List (Slab S)} (hb : Basic u v) {X Y : List S.Label}
    (h : IsPath X u Y) (h' : IsPath X v Y) : P.path u h = P.path v h' := by
  cases hb with
  | interchange l m r g g' =>
    have e1 : HEq (P.path _ h) (P.tensor (P.id l) (P.tensor (P.gen g)
        (P.tensor (P.id m) (P.tensor (P.gen g') (P.id r))))) := by
      have hF : HEq (P.slab ⟨l, g, m ++ (g'.dom ++ r)⟩) (P.tensor (P.id l)
          (P.tensor (P.gen g) (P.tensor (P.id m) (P.tensor (P.id g'.dom) (P.id r))))) := by
        rw [P.tensor_id, P.tensor_id]; rfl
      have hY : Y = l ++ (g.cod ++ (m ++ (g'.cod ++ r))) :=
        h.2.2.symm.trans (by simp [Slab.tgt])
      have key : P.comp (P.tensor (P.id l) (P.tensor (P.gen g)
            (P.tensor (P.id m) (P.tensor (P.id g'.dom) (P.id r)))))
          (P.tensor (P.id l) (P.tensor (P.id g.cod)
            (P.tensor (P.id m) (P.tensor (P.gen g') (P.id r))))) =
          P.tensor (P.id l) (P.tensor (P.gen g)
            (P.tensor (P.id m) (P.tensor (P.gen g') (P.id r)))) := by
        rw [← P.tensor_comp, ← P.tensor_comp, ← P.tensor_comp, ← P.tensor_comp]
        simp only [P.id_comp, P.comp_id]
      exact (P.path_pair _ _ h rfl rfl hY hF
        (P.tensor_id_append_append_left l g.cod m _)).trans (heq_of_eq key)
    have e2 : HEq (P.path _ h') (P.tensor (P.id l) (P.tensor (P.gen g)
        (P.tensor (P.id m) (P.tensor (P.gen g') (P.id r))))) := by
      have hG : HEq (P.slab ⟨l, g, m ++ (g'.cod ++ r)⟩) (P.tensor (P.id l)
          (P.tensor (P.gen g) (P.tensor (P.id m) (P.tensor (P.id g'.cod) (P.id r))))) := by
        rw [P.tensor_id, P.tensor_id]; rfl
      have hY : Y = l ++ (g.cod ++ (m ++ (g'.cod ++ r))) := h'.2.2.symm
      have key : P.comp (P.tensor (P.id l) (P.tensor (P.id g.dom)
            (P.tensor (P.id m) (P.tensor (P.gen g') (P.id r)))))
          (P.tensor (P.id l) (P.tensor (P.gen g)
            (P.tensor (P.id m) (P.tensor (P.id g'.cod) (P.id r))))) =
          P.tensor (P.id l) (P.tensor (P.gen g)
            (P.tensor (P.id m) (P.tensor (P.gen g') (P.id r)))) := by
        rw [← P.tensor_comp, ← P.tensor_comp, ← P.tensor_comp, ← P.tensor_comp]
        simp only [P.id_comp, P.comp_id]
      exact (P.path_pair _ _ h' (by simp [Slab.src]) (by simp [Slab.tgt]) hY
        (P.tensor_id_append_append_left l g.dom m _) hG).trans (heq_of_eq key)
    exact eq_of_heq (e1.trans e2.symm)
  | zig l r x =>
    have hF : HEq (P.slab ⟨l, .cup x, x :: r⟩)
        (P.tensor (u := l) (v := l) (w := [x] ++ r) (z := [x, S.dual x, x] ++ r) (P.id l)
          (P.tensor (u := [x]) (v := [x, S.dual x, x])
            (P.tensor (u := []) (v := [x, S.dual x]) (P.gen (.cup x)) (P.id [x])) (P.id r))) :=
      P.tensor_heq rfl rfl rfl rfl HEq.rfl (P.tensor_id_append_right (P.gen (.cup x)) [x] r)
    have hG : HEq (P.slab ⟨l ++ [x], .cap x, r⟩)
        (P.tensor (u := l) (v := l) (w := [x, S.dual x, x] ++ r) (z := [x] ++ r) (P.id l)
          (P.tensor (u := [x, S.dual x, x]) (v := [x])
            (P.tensor (w := [S.dual x, x]) (z := []) (P.id [x]) (P.gen (.cap x))) (P.id r))) :=
      (P.tensor_id_append_left l [x] _).trans
        (P.tensor_heq rfl rfl rfl rfl HEq.rfl (P.tensor_assoc _ _ _).symm)
    have hX : X = l ++ ([x] ++ r) := h.1
    have hY : Y = l ++ ([x] ++ r) := h.2.2.symm.trans (by simp [Slab.tgt, Gen.cod])
    have key : P.comp
        (P.tensor (u := l) (v := l) (w := [x] ++ r) (z := [x, S.dual x, x] ++ r) (P.id l)
          (P.tensor (u := [x]) (v := [x, S.dual x, x])
            (P.tensor (u := []) (v := [x, S.dual x]) (P.gen (.cup x)) (P.id [x])) (P.id r)))
        (P.tensor (u := l) (v := l) (w := [x, S.dual x, x] ++ r) (z := [x] ++ r) (P.id l)
          (P.tensor (u := [x, S.dual x, x]) (v := [x])
            (P.tensor (w := [S.dual x, x]) (z := []) (P.id [x]) (P.gen (.cap x))) (P.id r))) =
        P.id (l ++ ([x] ++ r)) := by
      rw [P.comp_tensor_tensor, P.zig x, P.id_comp, P.id_comp, P.tensor_id, P.tensor_id]
    exact eq_of_heq (((P.path_pair _ _ h rfl rfl hY hF hG).trans (heq_of_eq key)).trans
      ((P.id_heq hX.symm).trans (P.path_nil_heq h').symm))
  | zag l r x =>
    have hF : HEq (P.slab ⟨l ++ [S.dual x], .cup x, r⟩)
        (P.tensor (u := l) (v := l) (w := [S.dual x] ++ r) (z := [S.dual x, x, S.dual x] ++ r)
          (P.id l) (P.tensor (u := [S.dual x]) (v := [S.dual x, x, S.dual x])
            (P.tensor (w := []) (z := [x, S.dual x]) (P.id [S.dual x]) (P.gen (.cup x)))
            (P.id r))) :=
      (P.tensor_id_append_left l [S.dual x] _).trans
        (P.tensor_heq rfl rfl rfl rfl HEq.rfl (P.tensor_assoc _ _ _).symm)
    have hG : HEq (P.slab ⟨l, .cap x, S.dual x :: r⟩)
        (P.tensor (u := l) (v := l) (w := [S.dual x, x, S.dual x] ++ r) (z := [S.dual x] ++ r)
          (P.id l) (P.tensor (u := [S.dual x, x, S.dual x]) (v := [S.dual x])
            (P.tensor (u := [S.dual x, x]) (v := []) (P.gen (.cap x)) (P.id [S.dual x]))
            (P.id r))) :=
      P.tensor_heq rfl rfl rfl rfl HEq.rfl
        (P.tensor_id_append_right (P.gen (.cap x)) [S.dual x] r)
    have hX : X = l ++ ([S.dual x] ++ r) := h.1.trans (by simp [Slab.src, Gen.dom])
    have hY : Y = l ++ ([S.dual x] ++ r) := h.2.2.symm
    have key : P.comp
        (P.tensor (u := l) (v := l) (w := [S.dual x] ++ r) (z := [S.dual x, x, S.dual x] ++ r)
          (P.id l) (P.tensor (u := [S.dual x]) (v := [S.dual x, x, S.dual x])
            (P.tensor (w := []) (z := [x, S.dual x]) (P.id [S.dual x]) (P.gen (.cup x)))
            (P.id r)))
        (P.tensor (u := l) (v := l) (w := [S.dual x, x, S.dual x] ++ r) (z := [S.dual x] ++ r)
          (P.id l) (P.tensor (u := [S.dual x, x, S.dual x]) (v := [S.dual x])
            (P.tensor (u := [S.dual x, x]) (v := []) (P.gen (.cap x)) (P.id [S.dual x]))
            (P.id r))) =
        P.id (l ++ ([S.dual x] ++ r)) := by
      rw [P.comp_tensor_tensor, P.zag x, P.id_comp, P.id_comp, P.tensor_id, P.tensor_id]
    exact eq_of_heq (((P.path_pair _ _ h (by simp [Slab.src, Gen.dom])
      (by simp [Slab.tgt, Gen.cod]) hY hF hG).trans (heq_of_eq key)).trans
      ((P.id_heq hX.symm).trans (P.path_nil_heq h').symm))

/-- The morphism of a path is unchanged by a rewriting step. -/
theorem path_step {W W' : List (Slab S)} (hs : Step W W') {X Y : List S.Label}
    (h : IsPath X W Y) (h' : IsPath X W' Y) : P.path W h = P.path W' h' := by
  obtain ⟨p, q, hb⟩ := hs
  obtain ⟨M, h1, h2⟩ := isPath_append_iff.1 h
  obtain ⟨M', h3, h4⟩ := isPath_append_iff.1 h2
  have h3' := hb.isPath h3
  have h2' := isPath_append_iff.2 ⟨M', h3', h4⟩
  rw [P.path_congr rfl h (h1.append (h3.append h4)), P.path_append h1 (h3.append h4),
    P.path_append h3 h4, P.path_congr rfl h' (h1.append (h3'.append h4)),
    P.path_append h1 (h3'.append h4), P.path_append h3' h4, P.path_basic hb h3 h3']

/-- Passive strands on the left of a slab. -/
theorem slab_addLeft (Z : List S.Label) (s : Slab S) :
    HEq (P.slab (s.addLeft Z)) (P.tensor (P.id Z) (P.slab s)) :=
  P.tensor_id_append_left Z s.left _

/-- Passive strands on the right of a slab. -/
theorem slab_addRight (s : Slab S) (Z : List S.Label) :
    HEq (P.slab (s.addRight Z)) (P.tensor (P.slab s) (P.id Z)) :=
  (P.tensor_heq rfl rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm HEq.rfl
    (P.tensor_id_append_right (P.gen s.gen) s.right Z)).trans (P.tensor_assoc _ _ _).symm

/-- Passive strands on the left of a path. -/
theorem path_addLeft (Z : List S.Label) {W : List (Slab S)} {X Y : List S.Label}
    (h : IsPath X W Y) (h' : IsPath (Z ++ X) (W.map (Slab.addLeft Z)) (Z ++ Y)) :
    P.path (W.map (Slab.addLeft Z)) h' = P.tensor (P.id Z) (P.path W h) := by
  induction W generalizing X with
  | nil =>
    cases h
    rw [P.path_nil _ rfl, P.tensor_id]
    exact P.path_nil _ h'
  | cons s W ih =>
    obtain ⟨rfl, h2⟩ := h
    have h3 : IsPath (Z ++ s.tgt) (W.map (Slab.addLeft Z)) (Z ++ Y) := h2.addLeft Z
    have e1 : HEq (P.path (W.map (Slab.addLeft Z)) h'.2) (P.tensor (P.id Z) (P.path W h2)) :=
      (P.path_heq rfl (by simp) rfl h'.2 h3).trans (heq_of_eq (ih h2 h3))
    refine eq_of_heq ((P.path_cons_heq _ _ h').trans
      ((P.comp_heq (by simp) (by simp) rfl (P.slab_addLeft Z s) e1).trans ?_))
    rw [← P.tensor_comp, P.id_comp, P.path_cons s W ⟨rfl, h2⟩]

/-- Passive strands on the right of a path. -/
theorem path_addRight (Z : List S.Label) {W : List (Slab S)} {X Y : List S.Label}
    (h : IsPath X W Y) (h' : IsPath (X ++ Z) (W.map (Slab.addRight Z)) (Y ++ Z)) :
    P.path (W.map (Slab.addRight Z)) h' = P.tensor (P.path W h) (P.id Z) := by
  induction W generalizing X with
  | nil =>
    cases h
    rw [P.path_nil _ rfl, P.tensor_id]
    exact P.path_nil _ h'
  | cons s W ih =>
    obtain ⟨rfl, h2⟩ := h
    have h3 : IsPath (s.tgt ++ Z) (W.map (Slab.addRight Z)) (Y ++ Z) := h2.addRight Z
    have e1 : HEq (P.path (W.map (Slab.addRight Z)) h'.2) (P.tensor (P.path W h2) (P.id Z)) :=
      (P.path_heq rfl (by simp) rfl h'.2 h3).trans (heq_of_eq (ih h2 h3))
    refine eq_of_heq ((P.path_cons_heq _ _ h').trans
      ((P.comp_heq (by simp) (by simp) rfl (P.slab_addRight s Z) e1).trans ?_))
    rw [← P.tensor_comp, P.id_comp, P.path_cons s W ⟨rfl, h2⟩]

/-! ### The evaluation -/

/-- The evaluation of a morphism of the word category in a strict model. -/
def eval (P : StrictModel S Hom) {X Y : Obj S} (f : X ⟶ Y) : Hom X.as Y.as :=
  Quot.lift (fun W : Word X Y => P.path W.slabs W.isPath)
    (fun W W' hs => P.path_step hs W.isPath W'.isPath) f

/-- The evaluation of the class of a typed word is the morphism of its path of slabs. -/
theorem eval_mk {X Y : Obj S} (W : Word X Y) : P.eval (homMk W) = P.path W.slabs W.isPath :=
  rfl

/-- The evaluation sends identities to identities. -/
theorem eval_id (X : Obj S) : P.eval (𝟙 X) = P.id X.as :=
  P.path_nil X.as (Word.ofEq (X := X) (Y := X) rfl).isPath

/-- The evaluation sends composites to composites. -/
theorem eval_comp {X Y Z : Obj S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.eval (f ≫ g) = P.comp (P.eval f) (P.eval g) := by
  induction f using hom_induction with | _ W =>
  induction g using hom_induction with | _ W' =>
  exact P.path_append W.isPath W'.isPath

/-- The evaluation sends left whiskering to juxtaposition with an identity on the left. -/
theorem eval_whiskerLeft (Z : Obj S) {X Y : Obj S} (f : X ⟶ Y) :
    P.eval (Z ◁ f) = P.tensor (P.id Z.as) (P.eval f) := by
  induction f using hom_induction with | _ W =>
  exact P.path_addLeft Z.as W.isPath _

/-- The evaluation sends right whiskering to juxtaposition with an identity on the right. -/
theorem eval_whiskerRight {X Y : Obj S} (f : X ⟶ Y) (Z : Obj S) :
    P.eval (f ▷ Z) = P.tensor (P.eval f) (P.id Z.as) := by
  induction f using hom_induction with | _ W =>
  exact P.path_addRight Z.as W.isPath _

/-- The evaluation sends tensor products of morphisms to juxtapositions. -/
theorem eval_tensorHom {X₁ Y₁ X₂ Y₂ : Obj S} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    P.eval (f ⊗ₘ g) = P.tensor (P.eval f) (P.eval g) := by
  rw [tensorHom_def, eval_comp, eval_whiskerRight, eval_whiskerLeft]
  have key := P.tensor_comp (P.eval f) (P.id Y₁.as) (P.id X₂.as) (P.eval g)
  rw [P.comp_id, P.id_comp] at key
  exact key.symm

/-- The evaluation sends the morphism of a generator to its morphism in the model. -/
theorem eval_genHom (g : Gen S) : P.eval (genHom g) = P.gen g := by
  refine eq_of_heq ((P.path_singleton ⟨[], g, []⟩ (Word.gen g rfl rfl).isPath).trans ?_)
  exact (heq_of_eq (P.id_nil_tensor _)).trans (P.tensor_id_nil _)

/-- The empty word between equal lists, in particular every associator and unitor, evaluates to
an identity. -/
theorem eval_ofEq {X Y : Obj S} (h : X.as = Y.as) :
    HEq (P.eval (homMk (Word.ofEq h))) (P.id X.as) :=
  P.path_nil_heq (Word.ofEq h).isPath

end StrictModel

end Autonomous.WordCat
