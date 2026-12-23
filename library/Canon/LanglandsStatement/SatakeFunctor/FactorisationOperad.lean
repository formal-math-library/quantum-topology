import Canon.InfinityCat.FinPointed
import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Relation

/-!
# The operad of moving tuples with disjointness

A colour is a non-empty finite set of labels, split into clusters, and one of two kinds.  It
stands for the space of tuples of points with these labels in which points of different clusters
are disjoint, of base kind, or for the Hecke space over it, of Hecke kind.  An operation
carries the labels of each input to those of the output and, for every cluster of the output,
orders the Hecke inputs that meet it, so that all these orders together have no cycle.

* The operation from `I` and `J` to `I ⊔ J` with one cluster and `I` before `J` is convolution.
* The operation with two clusters is the exterior product over the locus where they are disjoint.
* An operation with one input is the restriction along a diagonal and to a disjoint locus.
* An operation with base inputs and one Hecke input is the action of sheaves on tuples.
* On colours with one label, Hecke kind and one cluster this is the associative operad without
  its nullary operation: an operation is a linear order of its inputs, of which there is at least
  one.

## Main definitions

* `LanglandsStatement.FactorisationColour`: the colours.
* `LanglandsStatement.FactorisationOperad`: the category of operators.
* `LanglandsStatement.FactorisationOperad.toFinPtd`: its functor to pointed finite sets.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement

/-- A colour of the factorisation operad: a non-empty finite set of labels, a partition of it
into clusters whose points are disjoint from those of the other clusters, and a kind. The clusters
are the fibres of a surjection `φ` of the labels, and the tuples of points at the colour are the
points of the open locus `X(φ)` (`LanglandsTheory.HeckeTuples.exists_surjective_tuple_iff`).

See more: zhu-intro-affine-grassmannians p.44 ; zhu-intro-affine-grassmannians p.43 ; zhu-intro-affine-grassmannians p.40
Convention: the label sets are {0, …, n}; the source's open locus of a surjection of labels is the case of the partition into its fibres; a colour also has a kind, standing for one of the two spaces of (3.2.3): that locus itself (base) or the Hecke space over it (Hecke). -/
structure FactorisationColour : Type w where
  /-- One less than the number of labels. -/
  size : ℕ
  /-- The partition of the labels into clusters. -/
  cluster : Setoid (Fin (size + 1))
  /-- Whether the colour is of Hecke kind; if not it is of base kind. -/
  isHecke : Bool

namespace FactorisationColour

/-- The labels of a colour. -/
abbrev Label (c : FactorisationColour.{w}) : Type := Fin (c.size + 1)

/-- The colour with all `n + 1` labels in one cluster: no disjointness is imposed. -/
def whole (n : ℕ) (isHecke : Bool) : FactorisationColour.{w} where
  size := n
  cluster := ⊤
  isHecke := isHecke

end FactorisationColour

/-- An object of the category of operators of the factorisation operad: a finite tuple of
colours.  A map to such a tuple over a map of positions is a family of operations, one for each
of its colours.

See more: zhu-intro-affine-grassmannians p.43 ; lurie-ha p.173
Convention: the source's objects are the tuples of colours of a coloured operad; here the colours are label sets with a partition into clusters and a kind. -/
structure FactorisationOperad : Type w where
  /-- The pointed set of positions. -/
  index : FinPtd.{w}
  /-- The colour at each position. -/
  colour : Fin index.card → FactorisationColour.{w}

namespace FactorisationOperad

variable {X Y Z W : FactorisationOperad.{w}}

/-- For maps `f` of positions and `l` of labels, the position `a` of the source meets the
cluster of the label `j` at the position `b` of the target: it is of Hecke kind and one of its
labels goes to that cluster. -/
def Meets (f : X.index ⟶ Y.index)
    (l : ∀ a b, f a = some b → (X.colour a).Label → (Y.colour b).Label)
    (b : Fin Y.index.card) (j : (Y.colour b).Label) (a : Fin X.index.card) : Prop :=
  (X.colour a).isHecke = true ∧ ∃ h i, (Y.colour b).cluster (l a b h i) j

/-- A map of the category of operators of the factorisation operad: a pointed map of positions
and, for every position of the output, an operation from the inputs over it.  So the composites are
those of the category of operators of a coloured operad
(`LanglandsTheory.FactorisationOperad.homEquiv_comp`).  An operation consists of maps of the labels of
the inputs to those of the output, which send labels of different clusters of an input to different
clusters, and, as in the associative operad, of a linear order of the Hecke inputs, kept at each
cluster of the output on the inputs that meet it, the orders of all clusters having no common cycle.
Between tuples of Hecke colours with one label these are the maps of `Assoc⊗` without empty fibres
(`LanglandsTheory.FactorisationOperad.exists_ofAssoc_eq`).

Convention: O⊗ with the operations of O written out; wider than p.42 (one cluster, partitioned labels, position order): label maps only reflect clusters, may merge; Hecke inputs go to Hecke outputs, reach all labels, ordered per cluster, no common cycle; base inputs: sheaves on tuples, go anywhere, unordered 

The open locus of such a map is where points of different clusters of the output are disjoint;
there the convolution space of the inputs, taken in this order, is defined.  In the convolution
spaces of the source the output has one cluster, the labels of the inputs partition those of the
output and the inputs are ordered by position: for these labels there is exactly one operation
(`LanglandsTheory.FactorisationOperad.existsUnique_convolution`).

See more: zhu-intro-affine-grassmannians p.42 ; zhu-intro-affine-grassmannians p.43 ; lurie-ha p.455 -/
@[ext]
structure Hom (X Y : FactorisationOperad.{w}) where
  /-- The map of positions. -/
  index : X.index ⟶ Y.index
  /-- The maps of labels. -/
  label : ∀ a b, index a = some b → (X.colour a).Label → (Y.colour b).Label
  /-- Labels that go to one cluster come from one cluster, so disjoint points stay disjoint. -/
  reflects : ∀ a b h i i', (Y.colour b).cluster (label a b h i) (label a b h i') →
    (X.colour a).cluster i i'
  /-- Every input of a base output is base. -/
  isHecke_eq_false : ∀ a b, index a = some b → (Y.colour b).isHecke = false →
    (X.colour a).isHecke = false
  /-- The Hecke inputs reach every label of a Hecke output. -/
  exists_eq_label : ∀ b, (Y.colour b).isHecke = true → ∀ j, ∃ a h i,
    (X.colour a).isHecke = true ∧ label a b h i = j
  /-- For each cluster of an output, the order of the Hecke inputs that meet it. -/
  before : ∀ b, (Y.colour b).Label → Fin X.index.card → Fin X.index.card → Prop
  /-- The order depends on the cluster alone. -/
  before_congr : ∀ b j j', (Y.colour b).cluster j j' → before b j = before b j'
  /-- Only inputs that meet the cluster are compared. -/
  meets_of_before : ∀ b j a a', before b j a a' →
    Meets index label b j a ∧ Meets index label b j a'
  /-- The orders at all the clusters together have no cycle. -/
  acyclic : ∀ a, ¬ Relation.TransGen (fun a a' => ∃ b j, before b j a a') a a
  /-- The order is transitive. -/
  before_trans : ∀ b j a a' a'', before b j a a' → before b j a' a'' → before b j a a''
  /-- The order is total on the inputs that meet the cluster. -/
  before_total : ∀ b j a a', Meets index label b j a → Meets index label b j a' → a ≠ a' →
    before b j a a' ∨ before b j a' a

/-- The position `a` comes before `a'` at some cluster of the target. -/
def Hom.Precedes (f : Hom X Y) (a a' : Fin X.index.card) : Prop :=
  ∃ b j, f.before b j a a'

/-- No position comes before itself. -/
lemma Hom.before_irrefl (f : Hom X Y) (b : Fin Y.index.card) (j : (Y.colour b).Label)
    (a : Fin X.index.card) : ¬ f.before b j a a :=
  fun h => f.acyclic a (.single ⟨b, j, h⟩)

lemma exists_of_comp_eq_some {f : X.index ⟶ Y.index} {g : Y.index ⟶ Z.index}
    {a : Fin X.index.card} {c : Fin Z.index.card} (h : (f ≫ g) a = some c) :
    ∃ b, f a = some b ∧ g b = some c :=
  Option.bind_eq_some_iff.1 h

lemma comp_eq_some {f : X.index ⟶ Y.index} {g : Y.index ⟶ Z.index}
    {a : Fin X.index.card} {b : Fin Y.index.card} {c : Fin Z.index.card}
    (hb : f a = some b) (hc : g b = some c) : (f ≫ g) a = some c :=
  Option.bind_eq_some_iff.2 ⟨b, hb, hc⟩

/-- The labels of a composite. -/
noncomputable def compLabel (f : Hom X Y) (g : Hom Y Z) (a : Fin X.index.card)
    (c : Fin Z.index.card) (h : (f.index ≫ g.index) a = some c) (i : (X.colour a).Label) :
    (Z.colour c).Label :=
  g.label _ c (exists_of_comp_eq_some h).choose_spec.2
    (f.label a _ (exists_of_comp_eq_some h).choose_spec.1 i)

lemma compLabel_eq (f : Hom X Y) (g : Hom Y Z) {a : Fin X.index.card} {b : Fin Y.index.card}
    {c : Fin Z.index.card} (hb : f.index a = some b) (hc : g.index b = some c)
    (i : (X.colour a).Label) :
    compLabel f g a c (comp_eq_some hb hc) i = g.label b c hc (f.label a b hb i) := by
  have : ∀ (b' : Fin Y.index.card) (hb' : f.index a = some b') (hc' : g.index b' = some c),
      g.label b' c hc' (f.label a b' hb' i) = g.label b c hc (f.label a b hb i) := by
    intro b' hb' hc'
    obtain rfl := Option.some_injective _ (hb'.symm.trans hb)
    rfl
  exact this _ _ _

lemma meets_comp_iff (f : Hom X Y) (g : Hom Y Z) {c : Fin Z.index.card}
    {j : (Z.colour c).Label} {a : Fin X.index.card} :
    Meets (f.index ≫ g.index) (compLabel f g) c j a ↔
      (X.colour a).isHecke = true ∧ ∃ b, ∃ (hb : f.index a = some b) (hc : g.index b = some c),
        ∃ i, (Z.colour c).cluster (g.label b c hc (f.label a b hb i)) j := by
  refine and_congr_right fun _ => ⟨fun ⟨h, i, hi⟩ => ?_, fun ⟨b, hb, hc, i, hi⟩ => ?_⟩
  · obtain ⟨b, hb, hc⟩ := exists_of_comp_eq_some h
    exact ⟨b, hb, hc, i, compLabel_eq f g hb hc i ▸ hi⟩
  · exact ⟨comp_eq_some hb hc, i, (compLabel_eq f g hb hc i).symm ▸ hi⟩

lemma Hom.hecke_of_meets (f : Hom X Y) {a : Fin X.index.card} {b : Fin Y.index.card}
    (hb : f.index a = some b) (ha : (X.colour a).isHecke = true) :
    (Y.colour b).isHecke = true := by
  rcases hk : (Y.colour b).isHecke
  · cases ha.symm.trans (f.isHecke_eq_false a b hb hk)
  · rfl

/-- The order of a composite: inputs under different intermediate inputs are ordered as these,
inputs under the same one as in it. -/
def compBefore (f : Hom X Y) (g : Hom Y Z) (c : Fin Z.index.card) (j : (Z.colour c).Label)
    (a a' : Fin X.index.card) : Prop :=
  Meets (f.index ≫ g.index) (compLabel f g) c j a ∧
    Meets (f.index ≫ g.index) (compLabel f g) c j a' ∧
      ((∃ b h i, f.index a = some b ∧ f.index a' = some b ∧
          (Z.colour c).cluster (g.label b c h i) j ∧ f.before b i a a') ∨
        ∃ b b', f.index a = some b ∧ f.index a' = some b' ∧ g.before c j b b')

/-- A path for the order of a composite either moves the intermediate position forward or stays
over one of them and is a path for the first order. -/
lemma transGen_compBefore (f : Hom X Y) (g : Hom Y Z) {a a' : Fin X.index.card}
    (h : Relation.TransGen (fun a a' => ∃ c j, compBefore f g c j a a') a a') :
    ∃ b b', f.index a = some b ∧ f.index a' = some b' ∧
      (Relation.TransGen g.Precedes b b' ∨ b = b' ∧ Relation.TransGen f.Precedes a a') := by
  have step : ∀ {x y}, (∃ c j, compBefore f g c j x y) →
      ∃ b b', f.index x = some b ∧ f.index y = some b' ∧
        (Relation.TransGen g.Precedes b b' ∨ b = b' ∧ Relation.TransGen f.Precedes x y) := by
    rintro x y ⟨c, j, -, -, ⟨b, -, i, hx, hy, -, h⟩ | ⟨b, b', hx, hy, h⟩⟩
    · exact ⟨b, b, hx, hy, Or.inr ⟨rfl, .single ⟨b, i, h⟩⟩⟩
    · exact ⟨b, b', hx, hy, Or.inl (.single ⟨c, j, h⟩)⟩
  induction h with
  | single h => exact step h
  | tail _ h ih =>
    obtain ⟨b, b₁, hb, hb₁, h₁⟩ := ih
    obtain ⟨b₁', b₂, hb₁', hb₂, h₂⟩ := step h
    obtain rfl := Option.some_injective _ (hb₁.symm.trans hb₁')
    refine ⟨b, b₂, hb, hb₂, ?_⟩
    rcases h₁ with h₁ | ⟨rfl, h₁⟩
    · rcases h₂ with h₂ | ⟨rfl, -⟩
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inl h₁
    · rcases h₂ with h₂ | ⟨rfl, h₂⟩
      · exact Or.inl h₂
      · exact Or.inr ⟨rfl, h₁.trans h₂⟩

/-- The composite of two maps: positions and labels compose, and at a cluster of the output the
inputs are ordered as the intermediate positions over which they lie, and over one intermediate
position as at that position, so lexicographically as in the associative operad. It is the
composition of the category of operators of a coloured operad:
`LanglandsTheory.FactorisationOperad.homEquiv_comp`.

See more: lurie-ha p.455 ; lurie-ha p.173 ; zhu-intro-affine-grassmannians p.43
Convention: substitution of operations, written in the category of operators of this operad, whose operations are those of its maps; orders are substituted cluster by cluster. -/
noncomputable def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  index := f.index ≫ g.index
  label := compLabel f g
  reflects a c h i i' hi := by
    obtain ⟨b, hb, hc⟩ := exists_of_comp_eq_some h
    rw [compLabel_eq f g hb hc, compLabel_eq f g hb hc] at hi
    exact f.reflects a b hb i i' (g.reflects b c hc _ _ hi)
  isHecke_eq_false a c h hk := by
    obtain ⟨b, hb, hc⟩ := exists_of_comp_eq_some h
    exact f.isHecke_eq_false a b hb (g.isHecke_eq_false b c hc hk)
  exists_eq_label c hk j := by
    obtain ⟨b, hc, i, hbk, rfl⟩ := g.exists_eq_label c hk j
    obtain ⟨a, hb, i', hak, rfl⟩ := f.exists_eq_label b hbk i
    exact ⟨a, comp_eq_some hb hc, i', hak, compLabel_eq f g hb hc i'⟩
  before := compBefore f g
  before_congr c j j' h := by
    have hm : ∀ (k : (Z.colour c).Label) {i}, (Z.colour c).cluster i j → (Z.colour c).cluster j k →
        (Z.colour c).cluster i k := fun k i => (Z.colour c).cluster.trans
    have key : ∀ k k', (Z.colour c).cluster k k' → ∀ a a', compBefore f g c k a a' →
        compBefore f g c k' a a' := by
      rintro k k' hkk a a' ⟨⟨ha, hi, i, h₁⟩, ⟨ha', hi', i', h₂⟩, h₃⟩
      refine ⟨⟨ha, hi, i, (Z.colour c).cluster.trans h₁ hkk⟩,
        ⟨ha', hi', i', (Z.colour c).cluster.trans h₂ hkk⟩, ?_⟩
      rcases h₃ with ⟨b, hbc, l, hb, hb', hl, hl'⟩ | ⟨b, b', hb, hb', hg⟩
      · exact Or.inl ⟨b, hbc, l, hb, hb', (Z.colour c).cluster.trans hl hkk, hl'⟩
      · exact Or.inr ⟨b, b', hb, hb', g.before_congr c k k' hkk ▸ hg⟩
    funext a a'
    exact propext ⟨key j j' h a a', key j' j ((Z.colour c).cluster.symm h) a a'⟩
  meets_of_before c j a a' h := ⟨h.1, h.2.1⟩
  acyclic a h := by
    obtain ⟨b, b', hb, hb', h | ⟨rfl, h⟩⟩ := transGen_compBefore f g h
    · obtain rfl := Option.some_injective _ (hb.symm.trans hb')
      exact g.acyclic b h
    · exact f.acyclic a h
  before_trans c j a₁ a₂ a₃ := by
    rintro ⟨h₁, -, h⟩ ⟨-, h₃, h'⟩
    refine ⟨h₁, h₃, ?_⟩
    rcases h with ⟨b, hbc, i, hb₁, hb₂, hi, hlt⟩ | ⟨b, b', hb₁, hb₂, hlt⟩ <;>
      rcases h' with ⟨b₂, hbc', i', hb₂', hb₃, hi', hlt'⟩ | ⟨b₂, b₃, hb₂', hb₃, hlt'⟩ <;>
      obtain rfl := Option.some_injective _ (hb₂'.symm.trans hb₂)
    · refine Or.inl ⟨b₂, hbc, i, hb₁, hb₃, hi, f.before_trans b₂ i a₁ a₂ a₃ hlt ?_⟩
      rw [f.before_congr b₂ i i' (g.reflects b₂ c hbc i i'
        ((Z.colour c).cluster.trans hi ((Z.colour c).cluster.symm hi')))]
      exact hlt'
    · exact Or.inr ⟨b₂, b₃, hb₁, hb₃, hlt'⟩
    · exact Or.inr ⟨b, b₂, hb₁, hb₃, hlt⟩
    · exact Or.inr ⟨b, b₃, hb₁, hb₃, g.before_trans c j b b₂ b₃ hlt hlt'⟩
  before_total c j a a' ha ha' hne := by
    obtain ⟨hk, b, hb, hc, i, hi⟩ := (meets_comp_iff f g).1 ha
    obtain ⟨hk', b', hb', hc', i', hi'⟩ := (meets_comp_iff f g).1 ha'
    by_cases hbb : b = b'
    · subst hbb
      have hbi : (Y.colour b).cluster (f.label a' b hb' i') (f.label a b hb i) :=
        g.reflects b c hc _ _ ((Z.colour c).cluster.trans hi' ((Z.colour c).cluster.symm hi))
      rcases f.before_total b (f.label a b hb i) a a'
          ⟨hk, hb, i, (Y.colour b).cluster.refl _⟩ ⟨hk', hb', i', hbi⟩ hne with h | h
      · exact Or.inl ⟨ha, ha', Or.inl ⟨b, hc, _, hb, hb', hi, h⟩⟩
      · exact Or.inr ⟨ha', ha, Or.inl ⟨b, hc, _, hb', hb, hi, h⟩⟩
    · rcases g.before_total c j b b' ⟨f.hecke_of_meets hb hk, hc, _, hi⟩
          ⟨f.hecke_of_meets hb' hk', hc', _, hi'⟩ hbb with h | h
      · exact Or.inl ⟨ha, ha', Or.inr ⟨b, b', hb, hb', h⟩⟩
      · exact Or.inr ⟨ha', ha, Or.inr ⟨b', b, hb', hb, h⟩⟩

/-- The identity. -/
def Hom.id (X : FactorisationOperad.{w}) : Hom X X where
  index := 𝟙 X.index
  label a b h i := Fin.cast (by rw [Option.some_injective _ h]) i
  reflects a b h i i' hi := by
    obtain rfl : a = b := Option.some_injective _ h
    simpa using hi
  isHecke_eq_false a b h hk := by
    obtain rfl : a = b := Option.some_injective _ h
    exact hk
  exists_eq_label b hk j := ⟨b, rfl, j, hk, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic a h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total b j a a' := by
    rintro ⟨-, h, -⟩ ⟨-, h', -⟩ hne
    exact absurd ((Option.some_injective _ h).trans (Option.some_injective _ h').symm) hne

lemma Hom.ext_of {f g : Hom X Y} (hi : f.index = g.index)
    (hl : ∀ a b h h' i, f.label a b h i = g.label a b h' i)
    (hb : ∀ b j a a', f.before b j a a' ↔ g.before b j a a') : f = g := by
  obtain ⟨fi, fl, _, _, _, fb⟩ := f
  obtain ⟨gi, gl, _, _, _, gb⟩ := g
  obtain rfl : fi = gi := hi
  obtain rfl : fl = gl := by
    funext a b h i
    exact hl a b h h i
  obtain rfl : fb = gb := by
    funext b j a a'
    exact propext (hb b j a a')
  rfl

lemma Hom.id_comp (f : Hom X Y) : (Hom.id X).comp f = f := by
  refine Hom.ext_of (Category.id_comp _) (fun a b h h' i => ?_) fun b j a a' => ⟨?_, fun h => ?_⟩
  · exact compLabel_eq (Hom.id X) f (a := a) rfl h' i
  · rintro ⟨-, -, ⟨d, -, i, -, -, -, h⟩ | ⟨d, d', hd, hd', h⟩⟩
    · exact h.elim
    · obtain rfl : a = d := Option.some_injective _ hd
      obtain rfl : a' = d' := Option.some_injective _ hd'
      exact h
  · obtain ⟨⟨ha, hab, i, hi⟩, ⟨ha', hab', i', hi'⟩⟩ := f.meets_of_before b j a a' h
    exact ⟨(meets_comp_iff (Hom.id X) f).2 ⟨ha, a, rfl, hab, i, hi⟩,
      (meets_comp_iff (Hom.id X) f).2 ⟨ha', a', rfl, hab', i', hi'⟩,
      Or.inr ⟨a, a', rfl, rfl, h⟩⟩

lemma Hom.comp_id (f : Hom X Y) : f.comp (Hom.id Y) = f := by
  refine Hom.ext_of (Category.comp_id _) (fun a b h h' i => ?_) fun b j a a' => ⟨?_, fun h => ?_⟩
  · exact compLabel_eq f (Hom.id Y) h' rfl i
  · rintro ⟨-, -, ⟨d, hd, i, -, -, hi, h⟩ | ⟨d, d', -, -, h⟩⟩
    · obtain rfl : d = b := Option.some_injective _ hd
      exact f.before_congr d i j hi ▸ h
    · exact h.elim
  · obtain ⟨⟨ha, hab, i, hi⟩, ⟨ha', hab', i', hi'⟩⟩ := f.meets_of_before b j a a' h
    exact ⟨(meets_comp_iff f (Hom.id Y)).2 ⟨ha, b, hab, rfl, i, hi⟩,
      (meets_comp_iff f (Hom.id Y)).2 ⟨ha', b, hab', rfl, i', hi'⟩,
      Or.inl ⟨b, rfl, j, hab, hab', (Y.colour b).cluster.refl j, h⟩⟩

lemma Hom.comp_index (f : Hom X Y) (g : Hom Y Z) : (f.comp g).index = f.index ≫ g.index := rfl

lemma Hom.comp_label (f : Hom X Y) (g : Hom Y Z) {a : Fin X.index.card} {b : Fin Y.index.card}
    {c : Fin Z.index.card} (hb : f.index a = some b) (hc : g.index b = some c)
    (i : (X.colour a).Label) :
    (f.comp g).label a c (comp_eq_some hb hc) i = g.label b c hc (f.label a b hb i) :=
  compLabel_eq f g hb hc i

lemma Hom.assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  have hlab : ∀ {a b c d} (hb : f.index a = some b) (hc : g.index b = some c)
      (hd : h.index c = some d) i, ((f.comp g).comp h).label a d
        (comp_eq_some (comp_eq_some hb hc) hd) i =
          h.label c d hd (g.label b c hc (f.label a b hb i)) := fun hb hc hd i => by
    rw [Hom.comp_label (f.comp g) h (comp_eq_some hb hc) hd, Hom.comp_label f g hb hc]
  refine Hom.ext_of (Category.assoc _ _ _) (fun a d e e' i => ?_) fun d j a a' => ?_
  · obtain ⟨b, hb, hbd⟩ := exists_of_comp_eq_some e'
    obtain ⟨c, hc, hd⟩ := exists_of_comp_eq_some hbd
    rw [hlab hb hc hd i, Hom.comp_label f (g.comp h) hb (comp_eq_some hc hd),
      Hom.comp_label g h hc hd]
  have meq : ∀ x, Meets ((f.index ≫ g.index) ≫ h.index) (compLabel (f.comp g) h) d j x ↔
      Meets (f.index ≫ g.index ≫ h.index) (compLabel f (g.comp h)) d j x := fun x => by
    refine (meets_comp_iff (f.comp g) h).trans (Iff.trans ?_ (meets_comp_iff f (g.comp h)).symm)
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨c, hac, hd, i, hi⟩
      obtain ⟨b, hb, hc⟩ := exists_of_comp_eq_some hac
      exact ⟨b, hb, comp_eq_some hc hd, i,
        by rwa [Hom.comp_label g h hc hd, ← Hom.comp_label f g hb hc]⟩
    · rintro ⟨b, hb, hbd, i, hi⟩
      obtain ⟨c, hc, hd⟩ := exists_of_comp_eq_some hbd
      exact ⟨c, comp_eq_some hb hc, hd, i,
        by rwa [Hom.comp_label f g hb hc, ← Hom.comp_label g h hc hd]⟩
  change compBefore (f.comp g) h d j a a' ↔ compBefore f (g.comp h) d j a a'
  constructor
  · rintro ⟨ha, ha', hlt⟩
    refine ⟨(meq a).1 ha, (meq a').1 ha', ?_⟩
    obtain ⟨-, b, hb, hbd, i, hi⟩ := (meets_comp_iff f (g.comp h)).1 ((meq a).1 ha)
    obtain ⟨-, b', hb', hbd', i', hi'⟩ := (meets_comp_iff f (g.comp h)).1 ((meq a').1 ha')
    obtain ⟨c, hc, hd⟩ := exists_of_comp_eq_some hbd
    obtain ⟨c', hc', hd'⟩ := exists_of_comp_eq_some hbd'
    rw [Hom.comp_label g h hc hd] at hi
    rw [Hom.comp_label g h hc' hd'] at hi'
    have hac : (f.index ≫ g.index) a = some c := comp_eq_some hb hc
    have hac' : (f.index ≫ g.index) a' = some c' := comp_eq_some hb' hc'
    rcases hlt with ⟨z, hz, k, hz₁, hz₂, hk, -, -, hlt⟩ | ⟨z, z', hz₁, hz₂, hlt⟩
    · obtain rfl : c = z := Option.some_injective _ (hac.symm.trans hz₁)
      obtain rfl : c' = c := Option.some_injective _ (hac'.symm.trans hz₂)
      have hk' := h.reflects c' d hd _ _
        ((W.colour d).cluster.trans hi ((W.colour d).cluster.symm hk))
      rcases hlt with ⟨y, hy, l, hy₁, hy₂, hl, hlt⟩ | ⟨y, y', hy₁, hy₂, hlt⟩
      · obtain rfl : b = y := Option.some_injective _ (hb.symm.trans hy₁)
        refine Or.inl ⟨b, comp_eq_some hc hd, _, hb, hy₂,
          (Hom.comp_label g h hc hd _).symm ▸ hi, ?_⟩
        rw [f.before_congr b (f.label a b hb i) l (g.reflects b c' hc _ _
          ((Z.colour c').cluster.trans hk' ((Z.colour c').cluster.symm hl)))]
        exact hlt
      · obtain rfl : b = y := Option.some_injective _ (hb.symm.trans hy₁)
        obtain rfl : b' = y' := Option.some_injective _ (hb'.symm.trans hy₂)
        refine Or.inr ⟨b, b', hb, hb',
          (meets_comp_iff g h).2 ⟨f.hecke_of_meets hb ha.1, c', hc, hd, _, hi⟩,
          (meets_comp_iff g h).2 ⟨f.hecke_of_meets hb' ha'.1, c', hc', hd', _, hi'⟩,
          Or.inl ⟨c', hd, _, hc, hc', hk, hlt⟩⟩
    · obtain rfl : c = z := Option.some_injective _ (hac.symm.trans hz₁)
      obtain rfl : c' = z' := Option.some_injective _ (hac'.symm.trans hz₂)
      exact Or.inr ⟨b, b', hb, hb',
        (meets_comp_iff g h).2 ⟨f.hecke_of_meets hb ha.1, c, hc, hd, _, hi⟩,
        (meets_comp_iff g h).2 ⟨f.hecke_of_meets hb' ha'.1, c', hc', hd', _, hi'⟩,
        Or.inr ⟨c, c', hc, hc', hlt⟩⟩
  · rintro ⟨ha, ha', hlt⟩
    refine ⟨(meq a).2 ha, (meq a').2 ha', ?_⟩
    rcases hlt with ⟨b, hbd, l, hb, hb', hl, hlt⟩ | ⟨b, b', hb, hb', -, -, hlt⟩
    · obtain ⟨c, hc, hd⟩ := exists_of_comp_eq_some hbd
      rw [Hom.comp_label g h hc hd] at hl
      obtain ⟨⟨hak, hab, i, hi⟩, hak', hab', i', hi'⟩ := f.meets_of_before b l a a' hlt
      refine Or.inl ⟨c, hd, g.label b c hc l, comp_eq_some hb hc, comp_eq_some hb' hc, hl,
        ?_, ?_, Or.inl ⟨b, hc, l, hb, hb', (Z.colour c).cluster.refl _, hlt⟩⟩
      · obtain ⟨-, b₁, hb₁, hb₁d, i₁, h₁⟩ := (meets_comp_iff f (g.comp h)).1 ha
        obtain rfl := Option.some_injective _ (hb₁.symm.trans hb)
        rw [Hom.comp_label g h hc hd] at h₁
        exact (meets_comp_iff f g).2 ⟨hak, b₁, hb₁, hc, i₁, h.reflects c d hd _ _
          ((W.colour d).cluster.trans h₁ ((W.colour d).cluster.symm hl))⟩
      · obtain ⟨-, b₁, hb₁, hb₁d, i₁, h₁⟩ := (meets_comp_iff f (g.comp h)).1 ha'
        obtain rfl := Option.some_injective _ (hb₁.symm.trans hb')
        rw [Hom.comp_label g h hc hd] at h₁
        exact (meets_comp_iff f g).2 ⟨hak', b₁, hb₁, hc, i₁, h.reflects c d hd _ _
          ((W.colour d).cluster.trans h₁ ((W.colour d).cluster.symm hl))⟩
    · rcases hlt with ⟨c, hd, k, hc, hc', hk, hlt⟩ | ⟨c, c', hc, hc', hlt⟩
      · obtain ⟨-, b₁, hb₁, hb₁d, i₁, h₁⟩ := (meets_comp_iff f (g.comp h)).1 ha
        obtain rfl := Option.some_injective _ (hb₁.symm.trans hb)
        obtain ⟨-, b₂, hb₂, hb₂d, i₂, h₂⟩ := (meets_comp_iff f (g.comp h)).1 ha'
        obtain rfl := Option.some_injective _ (hb₂.symm.trans hb')
        rw [Hom.comp_label g h hc hd] at h₁
        rw [Hom.comp_label g h hc' hd] at h₂
        exact Or.inl ⟨c, hd, k, comp_eq_some hb hc, comp_eq_some hb' hc', hk,
          (meets_comp_iff f g).2 ⟨ha.1, b₁, hb, hc, i₁, h.reflects c d hd _ _
            ((W.colour d).cluster.trans h₁ ((W.colour d).cluster.symm hk))⟩,
          (meets_comp_iff f g).2 ⟨ha'.1, b₂, hb', hc', i₂, h.reflects c d hd _ _
            ((W.colour d).cluster.trans h₂ ((W.colour d).cluster.symm hk))⟩,
          Or.inr ⟨b₁, b₂, hb, hb', hlt⟩⟩
      · exact Or.inr ⟨c, c', comp_eq_some hb hc, comp_eq_some hb' hc', hlt⟩

noncomputable instance category : Category.{0} FactorisationOperad.{w} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The category of operators of the factorisation operad over pointed finite sets: the functor
that remembers the positions.  It is the category of operators of a coloured operad,
`LanglandsTheory.FactorisationOperad.colouredOperad`:
`LanglandsTheory.FactorisationOperad.homEquiv_comp`.  In a composite the maps of labels compose,
inputs under different intermediate positions compare as these do, and inputs under the same one as
in it.

See more: lurie-ha p.173 ; zhu-intro-affine-grassmannians p.43
Convention: the source's category of operators of a coloured operad, for the coloured operad whose operations over one position are the maps of `FactorisationOperad.Hom` to a single colour. -/
@[simps]
def toFinPtd : FactorisationOperad.{w} ⥤ FinPtd.{w} where
  obj X := X.index
  map f := Hom.index f

end FactorisationOperad

end LanglandsStatement
