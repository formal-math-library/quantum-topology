import Canon.InfinityCat.MarkedFinSet
import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad

/-!
# The operad of Hecke actions

The category of operators that indexes an action of the colours of the factorisation operad on
bundles with a tuple of points.  Its objects and maps are only indices: the sheaves and stacks lie
over them.  An object has a tuple of colours of the factorisation operad, some scalar colours (for
complexes of vector spaces) and one module colour, a finite set of labels, possibly empty: it stands
for bundles with a tuple of points with these labels, no disjointness being imposed.  An operation
may let some of the colours act on the module: their labels go to those of the output, and the Hecke
ones among them are linearly ordered, the first one acting first on the bundle.

* The operation from a Hecke colour `I` and the module with no labels to the module with labels
  `I` is the Hecke functor.
* Two Hecke colours acting in order are the iterated Hecke functor; it is also the composite of
  their convolution with the Hecke functor.
* An operation without acting colours is pullback along a projection or a diagonal.
* Base and scalar colours act by tensor product with sheaves on tuples and complexes.
* This is a category of operators in the sense of Lurie (Higher Algebra, Construction 2.1.1.7), as
  `LM^⊗` is: that of a coloured operad, on the tuples with exactly one module colour.  On Hecke
  colours with one label and a module with one label, it is the part of `LM^⊗` with one module
  point, without its nullary operations.

## Main definitions

* `LanglandsStatement.HeckeActionOperad`: the category of operators.
* `LanglandsStatement.HeckeActionOperad.toFinPtd`: its functor to pointed finite sets.
* `LanglandsStatement.HeckeActionOperad.algebraPart`: forgetting the module and the scalars.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement

/-- An object of the category of operators of Hecke actions: a finite tuple of colours, namely
colours of the factorisation operad, scalar colours and one module colour with `size` labels.  It is
an index: the module colour stands for the bundles with `size` points of the curve, and the other
colours for what may act on the sheaves on them.

See more: gaitsgory-outline-gl2 p.34 ; lurie-ha p.506
Convention: tuples of colours of a coloured operad, as in `LM^⊗`, with more colours than LM; exactly one is a module colour, which is all that an action needs; its labels are `{0, …, size - 1}`, none for bundles without points, and form one cluster, so no disjointness is imposed on them. -/
structure HeckeActionOperad : Type w where
  /-- The colours of the factorisation operad. -/
  points : FactorisationOperad.{w}
  /-- The scalar colours, with the module as the marked point. -/
  scalars : MarkedFin.{w} Unit
  /-- The number of labels of the module colour. -/
  size : ℕ

namespace HeckeActionOperad

variable {X Y Z W : HeckeActionOperad.{w}}

/-- A position of the factorisation part that acts on the module and is of Hecke kind. -/
def IsActingHecke (act : ∀ a, Option ((X.points.colour a).Label → Fin Y.size))
    (a : Fin X.points.index.card) : Prop :=
  (act a).isSome ∧ (X.points.colour a).isHecke = true

/-- A map of the category of operators of Hecke actions: a map of the factorisation parts, a map
of scalar colours some of which act, for each colour that acts the map of its labels to those of
the module, a map of the labels of the modules, and a linear order of the Hecke colours that act.
So there is one operation for each colour of the target, and the one to the module says what acts on
it and in which order: the first colour acts first on the bundle.

See more: gaitsgory-outline-gl2 p.34 ; lurie-ha p.506
Convention: as in `LM^⊗`, one operation for each colour of the target; Hecke colours that act are ordered, base colours and scalars commute; a colour that acts has one cluster, as its points may meet in the output; labels of the output need not be reached, which gives pullback along projections. -/
@[ext]
structure Hom (X Y : HeckeActionOperad.{w}) where
  /-- The map of the factorisation parts. -/
  points : X.points ⟶ Y.points
  /-- The map of scalar colours; those sent to the marked point act. -/
  scalars : X.scalars ⟶ Y.scalars
  /-- For a colour that acts, the map of its labels. -/
  act : ∀ a, Option ((X.points.colour a).Label → Fin Y.size)
  /-- A colour that acts goes to no colour of the factorisation part. -/
  index_of_act : ∀ a, (act a).isSome → points.index a = none
  /-- A colour that acts has one cluster. -/
  cluster_of_act : ∀ a, (act a).isSome → ∀ i i', (X.points.colour a).cluster i i'
  /-- The map of the labels of the modules. -/
  label : Fin X.size → Fin Y.size
  /-- The order in which the Hecke colours act. -/
  before : Fin X.points.index.card → Fin X.points.index.card → Prop
  /-- Only Hecke colours that act are compared. -/
  acting_of_before : ∀ a a', before a a' → IsActingHecke act a ∧ IsActingHecke act a'
  /-- No colour acts before itself. -/
  before_irrefl : ∀ a, ¬ before a a
  /-- The order is transitive. -/
  before_trans : ∀ a a' a'', before a a' → before a' a'' → before a a''
  /-- The order is total on the Hecke colours that act. -/
  before_total : ∀ a a', IsActingHecke act a → IsActingHecke act a' → a ≠ a' →
    before a a' ∨ before a' a

open Classical in
/-- The labels of the colours that act in a composite. -/
noncomputable def compAct (f : Hom X Y) (g : Hom Y Z) (a : Fin X.points.index.card) :
    Option ((X.points.colour a).Label → Fin Z.size) :=
  if h : ∃ b, f.points.index a = some b then
    (g.act h.choose).map fun l i => l (f.points.label a h.choose h.choose_spec i)
  else (f.act a).map fun l i => g.label (l i)

lemma compAct_of_index (f : Hom X Y) (g : Hom Y Z) {a : Fin X.points.index.card}
    {b : Fin Y.points.index.card} (hb : f.points.index a = some b) :
    compAct f g a = (g.act b).map fun l i => l (f.points.label a b hb i) := by
  have hex : ∃ b, f.points.index a = some b := ⟨b, hb⟩
  rw [compAct, dif_pos hex]
  have : ∀ (b' : Fin Y.points.index.card) (hb' : f.points.index a = some b'),
      ((g.act b').map fun l i => l (f.points.label a b' hb' i)) =
        (g.act b).map fun l i => l (f.points.label a b hb i) := by
    intro b' hb'
    obtain rfl := Option.some_injective _ (hb'.symm.trans hb)
    rfl
  exact this _ _

lemma compAct_of_none (f : Hom X Y) (g : Hom Y Z) {a : Fin X.points.index.card}
    (ha : f.points.index a = none) :
    compAct f g a = (f.act a).map fun l i => g.label (l i) := by
  rw [compAct, dif_neg]
  rintro ⟨b, hb⟩
  cases hb.symm.trans ha

lemma isSome_compAct (f : Hom X Y) (g : Hom Y Z) (a : Fin X.points.index.card) :
    (compAct f g a).isSome ↔
      (f.act a).isSome ∨ ∃ b, f.points.index a = some b ∧ (g.act b).isSome := by
  rcases h : f.points.index a with _ | b
  · rw [compAct_of_none f g h]
    simp
  · rw [compAct_of_index f g h]
    have hn : ¬ (f.act a).isSome := fun hs => by cases h.symm.trans (f.index_of_act a hs)
    simp [hn]

/-- The order of a composite: colours that act in the first map come first, in its order; the
others come in the order of their images, and colours with the same image in the order within
it. -/
def compBefore (f : Hom X Y) (g : Hom Y Z) (a a' : Fin X.points.index.card) : Prop :=
  IsActingHecke (compAct f g) a ∧ IsActingHecke (compAct f g) a' ∧
    (((f.act a).isSome ∧ (f.act a').isSome ∧ f.before a a') ∨
      ((f.act a).isSome ∧ ¬ (f.act a').isSome) ∨
      ∃ b b', f.points.index a = some b ∧ f.points.index a' = some b' ∧
        (g.before b b' ∨ b = b' ∧ ∃ j, f.points.before b j a a'))

/-- A Hecke colour that acts in a composite either acts in the first map or goes to a Hecke
colour that acts in the second. -/
lemma acting_comp (f : Hom X Y) (g : Hom Y Z) {a : Fin X.points.index.card}
    (h : IsActingHecke (compAct f g) a) :
    IsActingHecke f.act a ∨
      ∃ b, f.points.index a = some b ∧ IsActingHecke g.act b := by
  rcases (isSome_compAct f g a).1 h.1 with ha | ⟨b, hb, hgb⟩
  · exact Or.inl ⟨ha, h.2⟩
  · exact Or.inr ⟨b, hb, hgb, f.points.hecke_of_meets hb h.2⟩

/-- A colour that acts has no image in the factorisation part. -/
lemma not_isSome_act (f : Hom X Y) {a : Fin X.points.index.card}
    {b : Fin Y.points.index.card} (hb : f.points.index a = some b) : ¬ (f.act a).isSome :=
  fun hs => by cases hb.symm.trans (f.index_of_act a hs)

/-- In an output that acts, with one cluster, the order does not depend on the label. -/
lemma before_eq_of_act (f : Hom X Y) (g : Hom Y Z) {b : Fin Y.points.index.card}
    (hb : (g.act b).isSome) (j j' : (Y.points.colour b).Label) :
    f.points.before b j = f.points.before b j' :=
  f.points.before_congr b j j' (g.cluster_of_act b hb j j')

/-- The composite of two maps. -/
noncomputable def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  points := f.points ≫ g.points
  scalars := f.scalars ≫ g.scalars
  act := compAct f g
  index_of_act a ha := by
    change (f.points.index a).bind g.points.index = none
    rcases (isSome_compAct f g a).1 ha with h | ⟨b, hb, hgb⟩
    · rw [f.index_of_act a h, Option.bind_none]
    · rw [hb, Option.bind_some, g.index_of_act b hgb]
  cluster_of_act a ha i i' := by
    rcases (isSome_compAct f g a).1 ha with h | ⟨b, hb, hgb⟩
    · exact f.cluster_of_act a h i i'
    · exact f.points.reflects a b hb i i' (g.cluster_of_act b hgb _ _)
  label := g.label ∘ f.label
  before := compBefore f g
  acting_of_before a a' h := ⟨h.1, h.2.1⟩
  before_irrefl a := by
    rintro ⟨-, -, ⟨-, -, h⟩ | ⟨h, h'⟩ | ⟨b, b', hb, hb', h⟩⟩
    · exact f.before_irrefl a h
    · exact h' h
    · obtain rfl := Option.some_injective _ (hb.symm.trans hb')
      rcases h with h | ⟨-, j, h⟩
      · exact g.before_irrefl b h
      · exact f.points.before_irrefl b j a h
  before_trans a₁ a₂ a₃ := by
    rintro ⟨h₁, h₂, h⟩ ⟨-, h₃, h'⟩
    refine ⟨h₁, h₃, ?_⟩
    rcases h with ⟨s₁, s₂, h⟩ | ⟨s₁, n₂⟩ | ⟨b₁, b₂, e₁, e₂, h⟩
    · rcases h' with ⟨-, s₃, h'⟩ | ⟨-, n₃⟩ | ⟨b, b', e, -, -⟩
      · exact Or.inl ⟨s₁, s₃, f.before_trans _ _ _ h h'⟩
      · exact Or.inr (Or.inl ⟨s₁, n₃⟩)
      · exact absurd s₂ (not_isSome_act f e)
    · rcases h' with ⟨s₂, -⟩ | ⟨s₂, -⟩ | ⟨b, b', -, e', -⟩
      · exact absurd s₂ n₂
      · exact absurd s₂ n₂
      · exact Or.inr (Or.inl ⟨s₁, not_isSome_act f e'⟩)
    · rcases h' with ⟨s₂, -⟩ | ⟨s₂, -⟩ | ⟨b₂', b₃, e₂', e₃, h'⟩
      · exact absurd s₂ (not_isSome_act f e₂)
      · exact absurd s₂ (not_isSome_act f e₂)
      obtain rfl := Option.some_injective _ (e₂'.symm.trans e₂)
      refine Or.inr (Or.inr ⟨b₁, b₃, e₁, e₃, ?_⟩)
      rcases h with h | ⟨rfl, j, h⟩
      · rcases h' with h' | ⟨rfl, -⟩
        · exact Or.inl (g.before_trans _ _ _ h h')
        · exact Or.inl h
      · rcases h' with h' | ⟨rfl, j', h'⟩
        · exact Or.inl h'
        · obtain hs | ⟨b, hb, hgb⟩ := acting_comp f g h₁
          · exact absurd hs.1 (not_isSome_act f e₁)
          obtain rfl := Option.some_injective _ (hb.symm.trans e₁)
          exact Or.inr ⟨rfl, j, f.points.before_trans b j a₁ a₂ a₃ h
            (before_eq_of_act f g hgb.1 j' j ▸ h')⟩
  before_total a a' ha ha' hne := by
    rcases acting_comp f g ha with hs | ⟨b, hb, hgb⟩ <;>
      rcases acting_comp f g ha' with hs' | ⟨b', hb', hgb'⟩
    · exact (f.before_total a a' hs hs' hne).imp (fun h => ⟨ha, ha', Or.inl ⟨hs.1, hs'.1, h⟩⟩)
        fun h => ⟨ha', ha, Or.inl ⟨hs'.1, hs.1, h⟩⟩
    · exact Or.inl ⟨ha, ha', Or.inr (Or.inl ⟨hs.1, not_isSome_act f hb'⟩)⟩
    · exact Or.inr ⟨ha', ha, Or.inr (Or.inl ⟨hs'.1, not_isSome_act f hb⟩)⟩
    · by_cases hbb : b = b'
      · subst hbb
        let j : (Y.points.colour b).Label := ⟨0, Nat.succ_pos _⟩
        have hm : ∀ {x}, f.points.index x = some b → (X.points.colour x).isHecke = true →
            FactorisationOperad.Meets f.points.index f.points.label b j x := fun {x} hx hk =>
          ⟨hk, hx, ⟨0, Nat.succ_pos _⟩, g.cluster_of_act b hgb.1 _ j⟩
        exact (f.points.before_total b j a a' (hm hb ha.2) (hm hb' ha'.2) hne).imp
          (fun h => ⟨ha, ha', Or.inr (Or.inr ⟨b, b, hb, hb', Or.inr ⟨rfl, j, h⟩⟩)⟩)
          fun h => ⟨ha', ha, Or.inr (Or.inr ⟨b, b, hb', hb, Or.inr ⟨rfl, j, h⟩⟩)⟩
      · exact (g.before_total b b' hgb hgb' hbb).imp
          (fun h => ⟨ha, ha', Or.inr (Or.inr ⟨b, b', hb, hb', Or.inl h⟩)⟩)
          fun h => ⟨ha', ha, Or.inr (Or.inr ⟨b', b, hb', hb, Or.inl h⟩)⟩

/-- The identity. -/
noncomputable def Hom.id (X : HeckeActionOperad.{w}) : Hom X X where
  points := 𝟙 X.points
  scalars := 𝟙 X.scalars
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := fun i => i
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

lemma Hom.ext_of {f g : Hom X Y} (hp : f.points = g.points) (hs : f.scalars = g.scalars)
    (ha : ∀ a, f.act a = g.act a) (hl : f.label = g.label)
    (hb : ∀ a a', f.before a a' ↔ g.before a a') : f = g :=
  Hom.ext hp hs (funext ha) hl (funext₂ fun a a' => propext (hb a a'))

lemma Hom.id_comp (f : Hom X Y) : (Hom.id X).comp f = f := by
  have hact : ∀ a, compAct (Hom.id X) f a = f.act a := fun a => by
    rw [compAct_of_index (Hom.id X) f (a := a) (b := a) rfl]
    rcases f.act a with _ | l <;> rfl
  refine Hom.ext_of (Category.id_comp _) (Category.id_comp _) hact rfl fun a a' => ⟨?_, fun h => ?_⟩
  · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', hb, hb', h⟩⟩
    · exact nomatch h
    · exact nomatch h
    · obtain rfl : a = b := Option.some_injective _ hb
      obtain rfl : a' = b' := Option.some_injective _ hb'
      exact h.resolve_right fun h => h.2.elim fun _ h => h
  · obtain ⟨⟨ha, hk⟩, ⟨ha', hk'⟩⟩ := f.acting_of_before a a' h
    exact ⟨⟨(hact a).symm ▸ ha, hk⟩, ⟨(hact a').symm ▸ ha', hk'⟩,
      Or.inr (Or.inr ⟨a, a', rfl, rfl, Or.inl h⟩)⟩

lemma Hom.comp_id (f : Hom X Y) : f.comp (Hom.id Y) = f := by
  have hact : ∀ a, compAct f (Hom.id Y) a = f.act a := fun a => by
    rcases h : f.points.index a with _ | b
    · rw [compAct_of_none f (Hom.id Y) h]
      rcases f.act a with _ | l <;> rfl
    · rw [compAct_of_index f (Hom.id Y) h]
      rcases hf : f.act a with _ | l
      · rfl
      · cases h.symm.trans (f.index_of_act a (hf ▸ rfl))
  refine Hom.ext_of (Category.comp_id _) (Category.comp_id _) hact rfl fun a a' => ⟨?_, fun h => ?_⟩
  · rintro ⟨-, ⟨s', -⟩, ⟨-, -, h⟩ | ⟨-, n⟩ | ⟨b, b', -, hb', -⟩⟩
    · exact h
    · exact absurd (hact a' ▸ s') n
    · exact absurd (hact a' ▸ s') (not_isSome_act f hb')
  · obtain ⟨⟨ha, hk⟩, ⟨ha', hk'⟩⟩ := f.acting_of_before a a' h
    exact ⟨⟨(hact a).symm ▸ ha, hk⟩, ⟨(hact a').symm ▸ ha', hk'⟩, Or.inl ⟨ha, ha', h⟩⟩

lemma compAct_assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) (a : Fin X.points.index.card) :
    compAct (f.comp g) h a = compAct f (g.comp h) a := by
  rcases hb : f.points.index a with _ | b
  · have hn : (f.comp g).points.index a = none := by
      change (f.points.index a).bind g.points.index = none
      rw [hb, Option.bind_none]
    rw [compAct_of_none (f.comp g) h hn, compAct_of_none f (g.comp h) hb]
    change (compAct f g a).map _ = _
    rw [compAct_of_none f g hb, Option.map_map]
    rfl
  · rw [compAct_of_index f (g.comp h) hb]
    change _ = (compAct g h b).map _
    rcases hc : g.points.index b with _ | c
    · have hn : (f.comp g).points.index a = none := by
        change (f.points.index a).bind g.points.index = none
        rw [hb, Option.bind_some, hc]
      rw [compAct_of_none (f.comp g) h hn, compAct_of_none g h hc]
      change (compAct f g a).map _ = _
      rw [compAct_of_index f g hb, Option.map_map, Option.map_map]
      rfl
    · have hs : (f.comp g).points.index a = some c :=
        FactorisationOperad.comp_eq_some hb hc
      rw [compAct_of_index (f.comp g) h hs, compAct_of_index g h hc, Option.map_map]
      refine congrArg (fun k => (h.act c).map k) (funext fun l => funext fun i => ?_)
      exact congrArg l (FactorisationOperad.compLabel_eq f.points g.points hb hc i)

lemma comp_points_index (f : Hom X Y) (g : Hom Y Z) (a : Fin X.points.index.card) :
    (f.comp g).points.index a = (f.points.index a).bind g.points.index :=
  rfl

lemma Hom.assoc (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine Hom.ext_of (Category.assoc _ _ _) (Category.assoc _ _ _) (compAct_assoc f g h) rfl
    fun a a' => ?_
  change compBefore (f.comp g) h a a' ↔ compBefore f (g.comp h) a a'
  have hiff : ∀ x, IsActingHecke (compAct (f.comp g) h) x ↔
      IsActingHecke (compAct f (g.comp h)) x := fun x => by
    rw [IsActingHecke, IsActingHecke, compAct_assoc f g h x]
  constructor
  · rintro ⟨ha, ha', hlt⟩
    refine ⟨(hiff a).1 ha, (hiff a').1 ha', ?_⟩
    rcases hlt with ⟨s, s', -, -, hlt⟩ | ⟨s, n'⟩ | ⟨c, c', ec, ec', hlt⟩
    · rcases hlt with hlt | hlt | ⟨b, b', eb, eb', hlt⟩
      · exact Or.inl hlt
      · exact Or.inr (Or.inl hlt)
      · have hgb : (g.act b).isSome := by
          rcases (isSome_compAct f g a).1 s with h₁ | ⟨b₁, h₁, h₂⟩
          · exact absurd h₁ (not_isSome_act f eb)
          · obtain rfl := Option.some_injective _ (h₁.symm.trans eb)
            exact h₂
        have hgb' : (g.act b').isSome := by
          rcases (isSome_compAct f g a').1 s' with h₁ | ⟨b₁, h₁, h₂⟩
          · exact absurd h₁ (not_isSome_act f eb')
          · obtain rfl := Option.some_injective _ (h₁.symm.trans eb')
            exact h₂
        refine Or.inr (Or.inr ⟨b, b', eb, eb', ?_⟩)
        rcases hlt with hlt | ⟨rfl, j, hlt⟩
        · exact Or.inl ⟨⟨(isSome_compAct g h b).2 (Or.inl hgb),
            f.points.hecke_of_meets eb ha.2⟩, ⟨(isSome_compAct g h b').2 (Or.inl hgb'),
            f.points.hecke_of_meets eb' ha'.2⟩, Or.inl ⟨hgb, hgb', hlt⟩⟩
        · exact Or.inr ⟨rfl, j, hlt⟩
    · by_cases hf : (f.act a).isSome
      · exact Or.inr (Or.inl ⟨hf, fun hf' => n' ((isSome_compAct f g a').2 (Or.inl hf'))⟩)
      · obtain ⟨b, eb, hgb⟩ := ((isSome_compAct f g a).1 s).resolve_left hf
        rcases acting_comp f (g.comp h) ((hiff a').1 ha') with hs' | ⟨b', eb', hb'⟩
        · exact absurd ((isSome_compAct f g a').2 (Or.inl hs'.1)) n'
        refine Or.inr (Or.inr ⟨b, b', eb, eb', Or.inl ⟨⟨(isSome_compAct g h b).2 (Or.inl hgb),
          f.points.hecke_of_meets eb ha.2⟩, hb', Or.inr (Or.inl ⟨hgb, fun hgb' => ?_⟩)⟩⟩)
        exact n' ((isSome_compAct f g a').2 (Or.inr ⟨b', eb', hgb'⟩))
    · obtain ⟨b, eb, ec⟩ := Option.bind_eq_some_iff.1 ((comp_points_index f g a).symm.trans ec)
      obtain ⟨b', eb', ec'⟩ :=
        Option.bind_eq_some_iff.1 ((comp_points_index f g a').symm.trans ec')
      refine Or.inr (Or.inr ⟨b, b', eb, eb', ?_⟩)
      have hgh : ∀ {x y z}, f.points.index x = some y → g.points.index y = some z →
          IsActingHecke (compAct (f.comp g) h) x → IsActingHecke (compAct g h) y := by
        intro x y z hy hz hx
        rcases acting_comp (f.comp g) h hx with hs | ⟨z', hz', hh⟩
        · exact absurd hs.1 (not_isSome_act (f.comp g) (FactorisationOperad.comp_eq_some hy hz))
        · obtain rfl := Option.some_injective _
            (hz'.symm.trans (FactorisationOperad.comp_eq_some hy hz))
          exact ⟨(isSome_compAct g h y).2 (Or.inr ⟨z', hz, hh.1⟩), f.points.hecke_of_meets hy hx.2⟩
      rcases hlt with hlt | ⟨rfl, j, -, -, ⟨b₁, -, i, e₁, e₁', -, hlt⟩ | ⟨b₁, b₁', e₁, e₁', hlt⟩⟩
      · exact Or.inl ⟨hgh eb ec ha, hgh eb' ec' ha', Or.inr (Or.inr ⟨c, c', ec, ec', Or.inl hlt⟩)⟩
      · obtain rfl := Option.some_injective _ (e₁.symm.trans eb)
        obtain rfl := Option.some_injective _ (e₁'.symm.trans eb')
        exact Or.inr ⟨rfl, i, hlt⟩
      · obtain rfl := Option.some_injective _ (e₁.symm.trans eb)
        obtain rfl := Option.some_injective _ (e₁'.symm.trans eb')
        exact Or.inl ⟨hgh eb ec ha, hgh eb' ec' ha',
          Or.inr (Or.inr ⟨c, c, ec, ec', Or.inr ⟨rfl, j, hlt⟩⟩)⟩
  · rintro ⟨ha, ha', hlt⟩
    have haL := (hiff a).2 ha
    have haR := (hiff a').2 ha'
    refine ⟨haL, haR, ?_⟩
    rcases hlt with ⟨s, s', hlt⟩ | ⟨s, n'⟩ | ⟨b, b', eb, eb', hlt⟩
    · exact Or.inl ⟨(isSome_compAct f g a).2 (Or.inl s), (isSome_compAct f g a').2 (Or.inl s'),
        ⟨(isSome_compAct f g a).2 (Or.inl s), ha.2⟩,
        ⟨(isSome_compAct f g a').2 (Or.inl s'), ha'.2⟩, Or.inl ⟨s, s', hlt⟩⟩
    · by_cases hs' : (compAct f g a').isSome
      · exact Or.inl ⟨(isSome_compAct f g a).2 (Or.inl s), hs',
          ⟨(isSome_compAct f g a).2 (Or.inl s), ha.2⟩, ⟨hs', ha'.2⟩, Or.inr (Or.inl ⟨s, n'⟩)⟩
      · exact Or.inr (Or.inl ⟨(isSome_compAct f g a).2 (Or.inl s), hs'⟩)
    · have hs : ∀ {x y}, f.points.index x = some y → (g.act y).isSome →
          (compAct f g x).isSome := fun hy hg => (isSome_compAct f g _).2 (Or.inr ⟨_, hy, hg⟩)
      have hns : ∀ {x y z}, f.points.index x = some y → g.points.index y = some z →
          ¬ (compAct f g x).isSome := fun hy hz =>
        not_isSome_act (f.comp g) (FactorisationOperad.comp_eq_some hy hz)
      rcases hlt with ⟨-, -, ⟨sb, sb', hlt⟩ | ⟨sb, nb'⟩ | ⟨c, c', ec, ec', hlt⟩⟩ | ⟨rfl, j, hlt⟩
      · exact Or.inl ⟨hs eb sb, hs eb' sb', ⟨hs eb sb, ha.2⟩, ⟨hs eb' sb', ha'.2⟩,
          Or.inr (Or.inr ⟨b, b', eb, eb', Or.inl hlt⟩)⟩
      · refine Or.inr (Or.inl ⟨hs eb sb, fun h' => ?_⟩)
        rcases (isSome_compAct f g a').1 h' with h₁ | ⟨y, hy, hgy⟩
        · exact not_isSome_act f eb' h₁
        · obtain rfl := Option.some_injective _ (hy.symm.trans eb')
          exact nb' hgy
      · refine Or.inr (Or.inr ⟨c, c', FactorisationOperad.comp_eq_some eb ec,
          FactorisationOperad.comp_eq_some eb' ec', ?_⟩)
        rcases hlt with hlt | ⟨rfl, i, hlt⟩
        · exact Or.inl hlt
        refine Or.inr ⟨rfl, i, ?_⟩
        obtain ⟨⟨hk, hab, l, hl⟩, hk', hab', l', hl'⟩ := g.points.meets_of_before c i b b' hlt
        obtain ⟨-, hac, -⟩ : True ∧ (h.act c).isSome ∧ True := by
          rcases acting_comp (f.comp g) h haL with h₁ | ⟨z, hz, hh⟩
          · exact absurd h₁.1 (hns eb ec)
          · obtain rfl := Option.some_injective _
              (hz.symm.trans (FactorisationOperad.comp_eq_some eb ec))
            exact ⟨trivial, hh.1, trivial⟩
        exact ⟨(FactorisationOperad.meets_comp_iff f.points g.points).2
            ⟨ha.2, b, eb, ec, ⟨0, Nat.succ_pos _⟩, h.cluster_of_act c hac _ _⟩,
          (FactorisationOperad.meets_comp_iff f.points g.points).2
            ⟨ha'.2, b', eb', ec', ⟨0, Nat.succ_pos _⟩, h.cluster_of_act c hac _ _⟩,
          Or.inr ⟨b, b', eb, eb', hlt⟩⟩
      · have hB := (acting_comp f (g.comp h) ha).resolve_left
          fun hf => not_isSome_act f eb hf.1
        obtain ⟨y, hy, hyact⟩ := hB
        obtain rfl := Option.some_injective _ (hy.symm.trans eb)
        rcases (isSome_compAct g h y).1 hyact.1 with hg | ⟨c, ec, hh⟩
        · exact Or.inl ⟨hs eb hg, hs eb' hg, ⟨hs eb hg, ha.2⟩, ⟨hs eb' hg, ha'.2⟩,
            Or.inr (Or.inr ⟨y, y, eb, eb', Or.inr ⟨rfl, j, hlt⟩⟩)⟩
        · refine Or.inr (Or.inr ⟨c, c, FactorisationOperad.comp_eq_some eb ec,
            FactorisationOperad.comp_eq_some eb' ec, Or.inr ⟨rfl, g.points.label y c ec j, ?_⟩⟩)
          exact ⟨(FactorisationOperad.meets_comp_iff f.points g.points).2
              ⟨ha.2, y, eb, ec, ⟨0, Nat.succ_pos _⟩, h.cluster_of_act c hh _ _⟩,
            (FactorisationOperad.meets_comp_iff f.points g.points).2
              ⟨ha'.2, y, eb', ec, ⟨0, Nat.succ_pos _⟩, h.cluster_of_act c hh _ _⟩,
            Or.inl ⟨y, ec, j, eb, eb', h.cluster_of_act c hh _ _, hlt⟩⟩

/-- The category of Hecke actions: in a composite the colours that act in the first map keep their
order and come first, and the others act by their images, in the order of these.

See more: gaitsgory-outline-gl2 p.34 ; lurie-ha p.506
Convention: as in `LM^⊗`, maps compose by substitution of operations; the composite of modifications at given labels is the chain of all of them; colours with one image keep the order they have in it. -/
noncomputable instance category : Category.{0} HeckeActionOperad.{w} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The positions of an object: those of the factorisation part, the scalar ones and the
module. -/
abbrev positions (X : HeckeActionOperad.{w}) : ℕ :=
  X.points.index.card + (X.scalars.card + 1)

/-- The map of positions: a colour or a scalar that acts goes to the module. -/
noncomputable def positionsMap (f : X ⟶ Y) : Fin X.positions → Option (Fin Y.positions) :=
  Fin.addCases
    (fun a => if (f.act a).isSome then some (Fin.natAdd _ (Fin.last _))
      else (f.points.index a).map (Fin.castAdd _))
    fun i => (MarkedPos.keepMap f.scalars i).map (Fin.natAdd _)

lemma positionsMap_id (X : HeckeActionOperad.{w}) (i : Fin X.positions) :
    positionsMap (𝟙 X) i = some i := by
  induction i using Fin.addCases with
  | left a =>
    rw [positionsMap, Fin.addCases_left]
    exact if_neg (Bool.false_ne_true)
  | right i =>
    rw [positionsMap, Fin.addCases_right]
    induction i using Fin.lastCases with
    | last => simp [MarkedPos.keepMap]
    | cast j =>
      simp only [MarkedPos.keepMap, Fin.lastCases_castSucc]
      rfl

lemma positionsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.positions) :
    positionsMap (f ≫ g) i = (positionsMap f i).bind (positionsMap g) := by
  induction i using Fin.addCases with
  | left a =>
    simp only [positionsMap, Fin.addCases_left]
    change (if (compAct f g a).isSome then _ else ((f.points.index a).bind g.points.index).map _) = _
    by_cases hf : (f.act a).isSome
    · rw [if_pos hf, if_pos ((isSome_compAct f g a).2 (Or.inl hf)), Option.bind_some, positionsMap,
        Fin.addCases_right, MarkedPos.keepMap, Fin.lastCases_last, Option.map_some]
    · rw [if_neg hf]
      rcases hb : f.points.index a with _ | b
      · rw [if_neg]
        · rfl
        intro hc
        rcases (isSome_compAct f g a).1 hc with h | ⟨b, hb', -⟩
        · exact hf h
        · cases hb.symm.trans hb'
      · rw [Option.map_some, Option.bind_some, Option.bind_some, positionsMap, Fin.addCases_left]
        by_cases hg : (g.act b).isSome
        · rw [if_pos hg, if_pos ((isSome_compAct f g a).2 (Or.inr ⟨b, hb, hg⟩))]
        · rw [if_neg hg, if_neg]
          intro hc
          rcases (isSome_compAct f g a).1 hc with h | ⟨b', hb', h⟩
          · exact hf h
          · obtain rfl := Option.some_injective _ (hb'.symm.trans hb)
            exact hg h
  | right i =>
    simp only [positionsMap, Fin.addCases_right]
    change (MarkedPos.keepMap (MarkedPos.comp f.scalars g.scalars) i).map _ = _
    rw [MarkedPos.keepMap_comp]
    rcases MarkedPos.keepMap f.scalars i with _ | j
    · rfl
    · rw [Option.bind_some, Option.map_some, Option.bind_some, positionsMap, Fin.addCases_right]

/-- The category of operators of Hecke actions over pointed finite sets: the positions of the
factorisation part, the scalar ones and the module, a colour that acts going to the module.

See more: gaitsgory-outline-gl2 p.34 ; lurie-ha p.506
Convention: as for `LM^⊗`, each colour of a tuple is a point of the set; there is exactly one module colour, and it comes last. -/
noncomputable def toFinPtd : HeckeActionOperad.{w} ⥤ FinPtd.{w} where
  obj X := FinPtd.of X.positions
  map f := positionsMap f
  map_id X := funext (positionsMap_id X)
  map_comp f g := funext (positionsMap_comp f g)

/-- The functor to the factorisation operad that forgets the module, the scalar colours and the
colours that act.

See more: gaitsgory-outline-gl2 p.34 -/
noncomputable def algebraPart : HeckeActionOperad.{w} ⥤ FactorisationOperad.{w} where
  obj X := X.points
  map f := Hom.points f

end HeckeActionOperad

end LanglandsStatement
