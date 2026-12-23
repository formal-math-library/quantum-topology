import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.LanglandsStatement.HeckeActionOperad.PairObject

/-!
# Convolution, diagonals and the composition of Hecke maps

Two Hecke colours beside the module may first be convolved into one colour and then act, or act
one after the other.  A colour may be restricted along a surjection of its labels and then act, or
act and the module be restricted.  Two convolved colours may be restricted to the locus where
their points are disjoint, where the result is their exterior product.

The maps here are only indices, and the geometry lies over them.  A chain of modifications
(`GlobalChain`) over the two actions in turn, or over convolution followed by `heckeMap`, is a pair
of modifications of which the second starts from the bundle where the first ends: a point of the
fibre product of two Hecke stacks over the stack of bundles.

## Main definitions

* `LanglandsStatement.HeckeActionOperad.convolveMap`, `actFirstMap`, `actSecondMap`: the ways of
  two colours to act.
* `LanglandsStatement.HeckeActionOperad.colourDiagonal`, `moduleDiagonal`: restriction along a
  surjection of labels.
* `LanglandsStatement.HeckeActionOperad.disjointMap`, `exteriorMap`: the disjoint locus and the
  exterior product.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement.HeckeActionOperad

/-- The labels of the first of two colours among their union. -/
abbrev leftLabel (n m : ℕ) (i : Fin (n + 1)) : Fin (n + m + 1 + 1) :=
  ⟨i, by omega⟩

/-- The labels of the second of two colours among their union. -/
abbrev rightLabel (n m : ℕ) (j : Fin (m + 1)) : Fin (n + m + 1 + 1) :=
  ⟨n + 1 + j, by omega⟩

/-- A tuple of Hecke colours to one Hecke colour: the labels go as given and the colours that
meet a cluster are ordered by position. -/
def ontoColour {N : ℕ} (col : Fin N → FactorisationColour.{w}) (c : FactorisationColour.{w})
    (hc : c.isHecke = true) (hcol : ∀ a, (col a).isHecke = true)
    (l : ∀ a, (col a).Label → c.Label)
    (hr : ∀ a i i', c.cluster (l a i) (l a i') → (col a).cluster i i')
    (hs : ∀ j, ∃ a i, l a i = j) :
    (⟨FinPtd.of N, col⟩ : FactorisationOperad.{w}) ⟶ ⟨FinPtd.of 1, fun _ => c⟩ where
  index _ := some (0 : Fin 1)
  label a _ _ := l a
  reflects a _ _ := hr a
  isHecke_eq_false _ _ _ h := nomatch h.symm.trans hc
  exists_eq_label b _ j :=
    have ⟨a, i, h⟩ := hs j
    ⟨a, congrArg some (Subsingleton.elim (α := Fin 1) 0 b), i, hcol a, h⟩
  before b j (a : Fin N) (a' : Fin N) :=
    (∃ i, c.cluster (l a i) j) ∧ (∃ i, c.cluster (l a' i) j) ∧ a.val < a'.val
  before_congr b j j' h := funext fun (a : Fin N) => funext fun (a' : Fin N) => propext
    (and_congr
      (exists_congr fun i => ⟨fun e => c.cluster.trans' e h,
        fun e => c.cluster.trans' e (c.cluster.symm' h)⟩)
      (and_congr_left' (exists_congr fun i => ⟨fun e => c.cluster.trans' e h,
        fun e => c.cluster.trans' e (c.cluster.symm' h)⟩)))
  meets_of_before b j a a' := fun ⟨⟨i, hi⟩, ⟨i', hi'⟩, _⟩ =>
    ⟨⟨hcol a, congrArg some (Subsingleton.elim (α := Fin 1) 0 b), i, hi⟩,
      hcol a', congrArg some (Subsingleton.elim (α := Fin 1) 0 b), i', hi'⟩
  acyclic a h := by
    have : ∀ x y : Fin N, Relation.TransGen
        (fun x y : Fin N => ∃ (_ : Fin 1) (j : c.Label),
          (∃ i, c.cluster (l x i) j) ∧ (∃ i, c.cluster (l y i) j) ∧ x.val < y.val) x y →
        x.val < y.val := fun x y h => by
      induction h with
      | single h => exact h.choose_spec.choose_spec.2.2
      | tail _ h ih => exact ih.trans h.choose_spec.choose_spec.2.2
    exact lt_irrefl _ (this a a h)
  before_trans _ _ _ _ _ h h' := ⟨h.1, h'.2.1, lt_trans h.2.2 h'.2.2⟩
  before_total _ j a a' := fun ⟨_, _, i, hi⟩ ⟨_, _, i', hi'⟩ h =>
    (lt_or_gt_of_ne fun e => h (Fin.ext e)).imp (fun hlt => ⟨⟨i, hi⟩, ⟨i', hi'⟩, hlt⟩)
      fun hlt => ⟨⟨i', hi'⟩, ⟨i, hi⟩, hlt⟩

/-- A map of factorisation parts beside a map of the labels of the module, with nothing acting. -/
def ofPoints {P Q : FactorisationOperad.{w}} (f : P ⟶ Q) {s t : ℕ} (l : Fin s → Fin t) :
    (⟨P, MarkedFin.of 0, s⟩ : HeckeActionOperad.{w}) ⟶ ⟨Q, MarkedFin.of 0, t⟩ where
  points := f
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := l
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- The map of the labels of two colours to those of their union. -/
def unionLabel (n m : ℕ) : ∀ a : Fin 2,
    ((Fin.cons (FactorisationColour.whole.{w} n true) fun _ => FactorisationColour.whole m true :
      Fin 2 → FactorisationColour.{w}) a).Label → Fin (n + m + 1 + 1) :=
  Fin.cons (leftLabel n m) fun _ => rightLabel n m

theorem exists_unionLabel_eq (n m : ℕ) (j : Fin (n + m + 1 + 1)) :
    ∃ a i, unionLabel.{w} n m a i = j := by
  by_cases h : j.val < n + 1
  · exact ⟨0, ⟨j.val, h⟩, rfl⟩
  · exact ⟨1, (⟨j.val - (n + 1), by omega⟩ : Fin (m + 1)),
      Fin.ext (by change n + 1 + (j.val - (n + 1)) = j.val; omega)⟩

theorem isHecke_pair (n m : ℕ) (a : Fin 2) :
    ((Fin.cons (FactorisationColour.whole.{w} n true) fun _ => FactorisationColour.whole m true :
      Fin 2 → FactorisationColour.{w}) a).isHecke = true := by
  match a with
  | 0 => rfl
  | 1 => rfl

/-- Convolution: the two colours go to one colour, which has the labels of the first and then those
of the second, all in one cluster, and the first colour comes before the second.  The module stays
as it is.  This operation indexes the convolution of a sheaf on the Hecke stack at `n + 1` points of
the curve with one on the Hecke stack at `m + 1` points.

See more: gaitsgory-outline-gl2 p.34 ; zhu-intro-affine-grassmannians p.42
Convention: an index for the source's convolution diagram, not a map of stacks; on colours it is `m ⊗ id` for an algebra with a module. The fibre product of two Hecke stacks over `Bun_G` in the diagram is the stack of chains over this map followed by `heckeMap`. -/
def convolveMap (n m : ℕ) : pairObject.{w} n m ⟶ heckeObject (n + m + 1) :=
  ofPoints (ontoColour _ (FactorisationColour.whole (n + m + 1) true) rfl (isHecke_pair n m)
    (unionLabel n m)
    (fun a i i' _ => by
      match a with
      | 0 => trivial
      | 1 => trivial)
    (exists_unionLabel_eq n m)) id

/-- The colour with the labels of two sets, in their two clusters. -/
def disjointColour (n m : ℕ) : FactorisationColour.{w} where
  size := n + m + 1
  cluster := Setoid.ker fun i : Fin (n + m + 1 + 1) => decide (i.val < n + 1)
  isHecke := true

/-- The colour with the labels of two sets, in their two clusters, and the module without
labels.

See more: zhu-intro-affine-grassmannians p.43 -/
def disjointObject (n m : ℕ) : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of 1, fun _ => disjointColour n m⟩
  scalars := MarkedFin.of 0
  size := 0

/-- Restriction to the locus where the points of the two sets of labels are disjoint.

See more: zhu-intro-affine-grassmannians p.43 -/
def disjointMap (n m : ℕ) : heckeObject.{w} (n + m + 1) ⟶ disjointObject n m :=
  ofPoints (ontoColour (N := 1) (fun _ => FactorisationColour.whole (n + m + 1) true) (disjointColour n m)
    rfl (fun _ => rfl)
    (fun _ => id) (fun _ _ _ _ => trivial) fun j => ⟨0, j, rfl⟩) id

/-- Exterior product on the disjoint locus: each colour is one of the two clusters.

See more: zhu-intro-affine-grassmannians p.43 -/
def exteriorMap (n m : ℕ) : pairObject.{w} n m ⟶ disjointObject n m :=
  ofPoints (ontoColour _ (disjointColour n m) rfl (isHecke_pair n m) (unionLabel n m)
    (fun a i i' _ => by
      match a with
      | 0 => trivial
      | 1 => trivial)
    (exists_unionLabel_eq n m)) id

/-- One Hecke colour with `m + 1` labels in one cluster and the module with `n + 1` labels.

See more: gaitsgory-outline-gl2 p.34 -/
def laterObject (n m : ℕ) : HeckeActionOperad.{w} where
  points := (heckeObject m).points
  scalars := MarkedFin.of 0
  size := n + 1

/-- The first colour acts on the module, which gets its labels, and the second colour is kept.  This
operation indexes the Hecke functors at `n + 1` points of the curve, with a sheaf on the Hecke stack
at `m + 1` points carried along.

See more: gaitsgory-outline-gl2 p.34
Convention: an index for the source's action diagram with a second Hecke stack carried along, not a map of stacks; on colours it is `id ⊗ a`, the first colour being the factor next to the module. The Hecke stack in the diagram is the stack of chains over this map. -/
def actFirstMap (n m : ℕ) : pairObject.{w} n m ⟶ laterObject n m where
  points :=
    { index := (Fin.cons none fun _ => some (0 : Fin 1) : Fin 2 → Option (Fin 1))
      label := fun (a : Fin 2) _ h => by
        match a, h with
        | 1, _ => exact id
      reflects := fun (a : Fin 2) _ h i i' _ => by
        match a, h with
        | 1, _ => trivial
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun b _ j =>
        ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) 0 b), j,
          isHecke_pair n m 1, rfl⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun a h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun b j (a : Fin 2) (a' : Fin 2) ha ha' hne => by
        obtain ⟨-, h, -⟩ := ha
        obtain ⟨-, h', -⟩ := ha'
        match a, a', h, h', hne with
        | 1, 1, _, _, hne => exact absurd rfl hne }
  scalars := fun i => Fin.elim0 i
  act (a : Fin 2) :=
    match a with
    | 0 => some fun i => i
    | 1 => none
  index_of_act (a : Fin 2) h := by
    match a with
    | 0 => rfl
    | 1 => exact nomatch (h : false = true)
  cluster_of_act (a : Fin 2) h _ _ := by
    match a with
    | 0 => trivial
    | 1 => exact nomatch (h : false = true)
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total (a : Fin 2) (a' : Fin 2) h h' hne := by
    match a, a' with
    | 0, 0 => exact absurd rfl hne
    | 1, _ => exact nomatch (h.1 : false = true)
    | 0, 1 => exact nomatch (h'.1 : false = true)

/-- The second colour acts on a module that has the `n + 1` labels of the first, and its own labels
come after these.  This operation indexes the Hecke functors at `m + 1` points of the curve on
bundles that come with `n + 1` points already.

See more: gaitsgory-outline-gl2 p.34
Convention: an index for the source's action diagram over bundles with `n + 1` points of the curve, not a map of stacks; on colours it is the action map `a`. The Hecke stack in the diagram, with these points, is the stack of chains over this map. -/
def actSecondMap (n m : ℕ) : laterObject.{w} n m ⟶ moduleObject (n + m + 1 + 1) where
  points := forgetColour m
  scalars := fun i => Fin.elim0 i
  act _ := some (rightLabel n m)
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := leftLabel n m
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- A colour restricted along a surjection of its labels.

See more: gaitsgory-outline-gl2 p.34 ; zhu-intro-affine-grassmannians p.43 -/
def colourDiagonal {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1)) (hp : Function.Surjective p) :
    heckeObject.{w} n ⟶ heckeObject m :=
  ofPoints (ontoColour (N := 1) (fun _ => FactorisationColour.whole n true)
    (FactorisationColour.whole m true) rfl (fun _ => rfl)
    (fun _ => p) (fun _ _ _ _ => trivial) fun j => ⟨0, hp j⟩) id

/-- The module restricted along a map of its labels.

See more: gaitsgory-outline-gl2 p.34 -/
noncomputable def moduleDiagonal {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1)) :
    moduleObject.{w} (n + 1) ⟶ moduleObject (m + 1) :=
  ofPoints (𝟙 _) p

end LanglandsStatement.HeckeActionOperad
