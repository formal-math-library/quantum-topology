import Canon.LanglandsStatement.SatakeFunctor.ChainNode

/-!
# The sets of steps that carry roots

Over an operation with a Hecke output, a relative determinant, and with it a square root, belongs
to every non-empty set of Hecke inputs that contains what lies between two of its members: the set
is a run of steps of the chain on each cluster that it meets.  Its two nodes are the bundles just
before and just after the run, around the labels that the run reaches.  These sets pull back along
maps to parts, and two of them with none of the second before the first have a union to multiply
in.

## Main definitions

* `LanglandsStatement.RootSet ρ`: the sets, with `before`, `after` and `comap`.
* `LanglandsStatement.RootSet.IsSplit D₁ D₂ D₃`: a set split into an earlier and a later one.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement

open FactorisationOperation

namespace FactorisationOperation

variable {ρ ρ' : FactorisationOperation.{w}}

/-- A path of steps at any outputs from an input over the root stays over the root. -/
lemma transGen_precedes_of_root {a c : Fin ρ.src.index.card}
    (h : Relation.TransGen ρ.hom.Precedes a c) (ha : ρ.hom.index a = some ρ.root) :
    Relation.TransGen (Precedes ρ) a c ∧ ρ.hom.index c = some ρ.root := by
  induction h with
  | single h =>
    obtain ⟨b, j, h⟩ := h
    obtain ⟨⟨-, hb, -⟩, ⟨-, hc, -⟩⟩ := ρ.hom.meets_of_before b j _ _ h
    obtain rfl : ρ.root = b := Option.some_injective _ (ha.symm.trans hb)
    exact ⟨.single ⟨j, h⟩, hc⟩
  | tail _ h ih =>
    obtain ⟨b, j, h⟩ := h
    obtain ⟨⟨-, hb, -⟩, ⟨-, hc, -⟩⟩ := ρ.hom.meets_of_before b j _ _ h
    obtain rfl : ρ.root = b := Option.some_injective _ (ih.2.symm.trans hb)
    exact ⟨ih.1.tail ⟨j, h⟩, hc⟩

/-- Inputs below that are linked by steps have equal images or images linked by steps. -/
lemma transGen_of_below {f : ρ ⟶ ρ'} {a c : Fin ρ.src.index.card}
    {a' c' : Fin ρ'.src.index.card} (ha : f.pre.index a = some a')
    (ha' : ρ'.hom.index a' = some ρ'.root) (hc : f.pre.index c = some c')
    (hc' : ρ'.hom.index c' = some ρ'.root) (h : Relation.TransGen (Precedes ρ) a c) :
    a' = c' ∨ Relation.TransGen (Precedes ρ') a' c' := by
  have h' : Relation.TransGen
      (fun s t => ∃ r j, FactorisationOperad.compBefore f.pre (ρ'.hom.comp f.post) r j s t)
        a c := by
    refine Relation.TransGen.mono (fun s t hst => ?_) _ _ h
    obtain ⟨j, hj⟩ := hst
    rw [fac_hom (f := f)] at hj
    exact ⟨ρ.root, j, hj⟩
  obtain ⟨x, y, hx, hy, h''⟩ := FactorisationOperad.transGen_compBefore _ _ h'
  obtain rfl : a' = x := Option.some_injective _ (ha.symm.trans hx)
  obtain rfl : c' = y := Option.some_injective _ (hc.symm.trans hy)
  rcases h'' with h'' | ⟨rfl, -⟩
  swap
  · exact Or.inl rfl
  obtain ⟨x, y, hx, hy, h₃⟩ := FactorisationOperad.transGen_compBefore ρ'.hom f.post h''
  obtain rfl : ρ'.root = x := Option.some_injective _ (ha'.symm.trans hx)
  obtain rfl : ρ'.root = y := Option.some_injective _ (hc'.symm.trans hy)
  rcases h₃ with h₃ | ⟨-, h₃⟩
  · exact absurd h₃ (f.post.acyclic _)
  · exact Or.inr (transGen_precedes_of_root h₃ ha').1

end FactorisationOperation

/-- A non-empty set of Hecke inputs with everything between two of its members: the steps from one
bundle of the chain to another.

See more: zhu-intro-affine-grassmannians p.42 ; zhu-intro-affine-grassmannians p.43
Convention: the source compares two bundles of a chain of steps in a line; here the steps are ordered on each cluster, so a run of steps is a convex set. -/
@[ext]
structure RootSet (ρ : FactorisationOperation.{w}) where
  /-- The inputs. -/
  carrier : Set (Fin ρ.src.index.card)
  subset_heckeInputs : carrier ⊆ heckeInputs ρ
  nonempty : carrier.Nonempty
  mem_of_between : ∀ {a b c}, a ∈ carrier → b ∈ carrier → Relation.TransGen (Precedes ρ) a c →
    Relation.TransGen (Precedes ρ) c b → c ∈ carrier

namespace RootSet

variable {ρ ρ' ρ'' : FactorisationOperation.{w}} (D : RootSet ρ)

/-- The labels that the inputs reach. -/
def labels : Set (Label ρ) :=
  {j | ∃ a ∈ D.carrier, Reaches ρ a j}

lemma isHecke (D : RootSet ρ) : (colour ρ).isHecke = true :=
  have ⟨_, ha⟩ := D.nonempty
  ρ.hom.hecke_of_meets (D.subset_heckeInputs ha).2 (D.subset_heckeInputs ha).1

lemma not_mem_of_precedes_predecessor {a b : Fin ρ.src.index.card} (h : Precedes ρ a b)
    (hb : b ∈ predecessors ρ D.carrier) : a ∉ D.carrier := by
  obtain ⟨hb, d, hd, hbd⟩ := hb
  exact fun ha => hb (D.mem_of_between ha hd (.single h) hbd)

/-- The node just before the inputs, around the labels that they reach. -/
def before : ChainNode ρ where
  support := D.labels
  punctured := ∅
  inputs := predecessors ρ D.carrier
  isHecke := D.isHecke
  punctured_subset := Set.empty_subset _
  inputs_subset := by
    rintro a ⟨-, b, -, hab⟩
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 hab
    exact (mem_heckeInputs_of_precedes hc).1
  mem_of_precedes a b hab hb :=
    ⟨D.not_mem_of_precedes_predecessor hab hb, hb.2.imp fun _ h => ⟨h.1, h.2.head hab⟩⟩

/-- The node just after the inputs, around the labels that they reach. -/
def after : ChainNode ρ where
  support := D.labels
  punctured := ∅
  inputs := predecessors ρ D.carrier ∪ D.carrier
  isHecke := D.isHecke
  punctured_subset := Set.empty_subset _
  inputs_subset := Set.union_subset D.before.inputs_subset D.subset_heckeInputs
  mem_of_precedes a b hab hb := by
    rcases hb with hb | hb
    · exact Or.inl (D.before.mem_of_precedes a b hab hb)
    · by_cases ha : a ∈ D.carrier
      · exact Or.inr ha
      · exact Or.inl ⟨ha, b, hb, .single hab⟩

/-- A set of Hecke inputs holds what is just before `D` and nothing of `D` or after it. -/
structure IsBefore (U : Set (Fin ρ.src.index.card)) : Prop where
  subset : U ⊆ heckeInputs ρ
  not_mem : ∀ {a}, a ∈ U → a ∉ D.carrier
  mem : ∀ {a d}, d ∈ D.carrier → Precedes ρ a d → a ∉ D.carrier → a ∈ U
  not_precedes : ∀ {a d}, a ∈ U → d ∈ D.carrier → ¬ Precedes ρ d a

lemma isBefore_before : D.IsBefore D.before.inputs where
  subset := D.before.inputs_subset
  not_mem h := h.1
  mem hd h ha := ⟨ha, _, hd, .single h⟩
  not_precedes ha hd h := D.not_mem_of_precedes_predecessor h ha hd

variable {D}

/-- Near the labels of `D` there is one set just before it. -/
lemma IsBefore.mem_iff {U V : Set (Fin ρ.src.index.card)} (hU : D.IsBefore U) (hV : D.IsBefore V)
    {a : Fin ρ.src.index.card} {j : Label ρ} (hj : Reaches ρ a j) (hn : Near ρ D.labels j) :
    a ∈ U ↔ a ∈ V := by
  by_cases haD : a ∈ D.carrier
  · exact iff_of_false (fun h => hU.not_mem h haD) fun h => hV.not_mem h haD
  by_cases ha : a ∈ heckeInputs ρ
  swap
  · exact iff_of_false (fun h => ha (hU.subset h)) fun h => ha (hV.subset h)
  obtain ⟨l, ⟨d, hd, hρd, i', rfl⟩, hc⟩ := hn
  obtain ⟨hρa, i, rfl⟩ := hj
  rcases ρ.hom.before_total ρ.root (ρ.hom.label a ρ.root hρa i) a d
      ⟨ha.1, hρa, i, (colour ρ).cluster.refl _⟩
      ⟨(D.subset_heckeInputs hd).1, hρd, i', (colour ρ).cluster.symm hc⟩
      (fun e => haD (e ▸ hd)) with h | h
  · exact iff_of_true (hU.mem hd ⟨_, h⟩ haD) (hV.mem hd ⟨_, h⟩ haD)
  · exact iff_of_false (fun h' => hU.not_precedes h' hd ⟨_, h⟩)
      fun h' => hV.not_precedes h' hd ⟨_, h⟩

variable (D)

/-- A node around more labels restricts to the node before `D` when it lies just before it. -/
lemma le_before {n : ChainNode ρ} (hp : n.punctured = ∅) (hs : D.labels ⊆ n.support)
    (hn : D.IsBefore n.inputs) : n ≤ D.before :=
  ⟨hs, fun j hj _ => by simp [hp] at hj,
    fun _ ha _ hj hj' => absurd (hn.mem_iff D.isBefore_before hj hj') ha⟩

/-- A node around more labels restricts to the node after `D` when it is one just before it with
`D` added. -/
lemma le_after {n : ChainNode ρ} {U : Set (Fin ρ.src.index.card)} (hp : n.punctured = ∅)
    (hs : D.labels ⊆ n.support) (hU : D.IsBefore U) (hn : n.inputs = U ∪ D.carrier) :
    n ≤ D.after :=
  ⟨hs, fun j hj _ => by simp [hp] at hj, fun a ha j hj hj' => absurd (by
    rw [hn]
    exact or_congr (hU.mem_iff D.isBefore_before hj hj') Iff.rfl) ha⟩

variable {D}

/-- The inputs of `D` are those over the inputs of `D'`. -/
def IsComap (f : ρ ⟶ ρ') (D : RootSet ρ) (D' : RootSet ρ') : Prop :=
  D.carrier = inputsOver f D'.carrier

/-- Every Hecke input of a part has an input over it. -/
lemma exists_mem_inputsOver (f : ρ ⟶ ρ') {D' : RootSet ρ'} {a' : Fin ρ'.src.index.card}
    (ha' : a' ∈ D'.carrier) (i' : (ρ'.src.colour a').Label) :
    ∃ a ∈ inputsOver f D'.carrier, ∃ (h : f.pre.index a = some a') (i : (ρ.src.colour a).Label),
      f.pre.label a a' h i = i' := by
  obtain ⟨a, h, i, hk, e⟩ := f.pre.exists_eq_label a' (D'.subset_heckeInputs ha').1 i'
  exact ⟨a, ⟨hk, a', ha', h, (D'.subset_heckeInputs ha').2⟩, h, i, e⟩

/-- The inputs over a set of inputs of a part. -/
def comap (f : ρ ⟶ ρ') (D' : RootSet ρ') : RootSet ρ where
  carrier := inputsOver f D'.carrier
  subset_heckeInputs _ ha := inputsBelow_subset (mem_inputsBelow ha)
  nonempty :=
    have ⟨_, ha'⟩ := D'.nonempty
    have ⟨a, ha, _⟩ := exists_mem_inputsOver f ha' 0
    ⟨a, ha⟩
  mem_of_between {a b c} ha hb h₁ h₂ := by
    obtain ⟨hk, c', -, hcf, hcg⟩ :=
      mem_inputsBelow_of_between (mem_inputsBelow ha) (mem_inputsBelow hb) h₁ h₂
    obtain ⟨-, a', ha', haf, hag⟩ := ha
    obtain ⟨-, b', hb', hbf, hbg⟩ := hb
    refine ⟨hk, c', ?_, hcf, hcg⟩
    rcases transGen_of_below haf hag hcf hcg h₁ with rfl | h₁'
    · exact ha'
    rcases transGen_of_below hcf hcg hbf hbg h₂ with rfl | h₂'
    · exact hb'
    exact D'.mem_of_between ha' hb' h₁' h₂'

lemma isComap_comap (f : ρ ⟶ ρ') (D' : RootSet ρ') : IsComap f (comap f D') D' :=
  rfl

variable {f : ρ ⟶ ρ'} {g : ρ' ⟶ ρ''} {D' : RootSet ρ'} {D'' : RootSet ρ''}

lemma IsComap.eq_comap (h : IsComap f D D') : D = comap f D' :=
  RootSet.ext h

lemma IsComap.comp (h : IsComap f D D') (h' : IsComap g D' D'') : IsComap (f ≫ g) D D'' := by
  refine h.trans (Set.ext fun a => ?_)
  rw [mem_inputsOver_comp, h']

lemma IsComap.of_comp (h : IsComap (f ≫ g) D D'') : IsComap f D (comap g D'') :=
  h.trans (Set.ext fun _ => mem_inputsOver_comp)

lemma isComap_id_iff {D₁ D₂ : RootSet ρ} : IsComap (𝟙 ρ) D₁ D₂ ↔ D₁ = D₂ := by
  have h : inputsOver (𝟙 ρ) D₂.carrier = D₂.carrier :=
    Set.ext fun a => ⟨fun ⟨_, x, hx, he, _⟩ => Option.some_injective _ he ▸ hx, fun ha =>
      ⟨(D₂.subset_heckeInputs ha).1, a, ha, rfl, (D₂.subset_heckeInputs ha).2⟩⟩
  exact ⟨fun e => RootSet.ext (e.trans h), fun e => e ▸ h.symm⟩

/-- Over a root set of a part, the labels of the part's set go to those of the whole's. -/
lemma IsComap.image_labels_subset (h : IsComap f D D') : labelMap f '' D'.labels ⊆ D.labels := by
  rintro _ ⟨_, ⟨a', ha', hρ', i', rfl⟩, rfl⟩
  obtain ⟨a, ha, haf, i, rfl⟩ := exists_mem_inputsOver f ha' i'
  have hρ := (inputsBelow_subset (mem_inputsBelow ha)).2
  exact ⟨a, h ▸ ha, hρ, i, label_eq haf hρ' hρ i⟩

/-- The node over a node just before a set of a part lies just before the set over it. -/
lemma IsComap.isBefore_lift (h : IsComap f D D') {n : ChainNode ρ'}
    (hn : D'.IsBefore n.inputs) : D.IsBefore (n.lift f).inputs where
  subset := (n.lift f).inputs_subset
  not_mem {a} ha hd := by
    rw [h] at hd
    rcases ha with ⟨-, x, hx, hxf, -⟩ | ⟨ha, -⟩
    · obtain ⟨-, y, hy, hyf, -⟩ := hd
      exact hn.not_mem hx (Option.some_injective _ (hyf.symm.trans hxf) ▸ hy)
    · exact ha (mem_inputsBelow hd)
  mem {a d} hd had ha := by
    rw [h] at hd ha
    by_cases hb : a ∈ inputsBelow f
    · obtain ⟨hk, a', -, haf, hag⟩ := hb
      obtain ⟨-, d', hd', hdf, hdg⟩ := hd
      have hne : a' ∉ D'.carrier := fun h' => ha ⟨hk, a', h', haf, hag⟩
      exact Or.inl ⟨hk, a',
        hn.mem hd' (precedes_of_below haf hag hdf hdg (fun e => hne (e ▸ hd')) had) hne, haf, hag⟩
    · exact Or.inr ⟨hb, d, mem_inputsBelow hd, .single had⟩
  not_precedes {a d} ha hd hda := by
    rw [h] at hd
    rcases ha with ⟨-, a', ha', haf, hag⟩ | ⟨ha, b, hb, hab⟩
    · obtain ⟨-, d', hd', hdf, hdg⟩ := hd
      exact hn.not_precedes ha' hd'
        (precedes_of_below hdf hdg haf hag (fun e => hn.not_mem ha' (e ▸ hd')) hda)
    · exact ha (mem_inputsBelow_of_between (mem_inputsBelow hd) hb (.single hda) hab)

/-- The node before a set of the whole restricts to the lift of the node before its part. -/
lemma IsComap.before_le_lift (h : IsComap f D D') : D.before ≤ D'.before.lift f := by
  refine ⟨h.image_labels_subset, fun _ hj _ => hj.elim, fun a ha j hj hn => absurd ?_ ha⟩
  exact D.isBefore_before.mem_iff (h.isBefore_lift D'.isBefore_before) hj
    (hn.imp fun _ hi => ⟨h.image_labels_subset hi.1, hi.2⟩)

/-- The node after a set of the whole restricts to the lift of the node after its part. -/
lemma IsComap.after_le_lift (h : IsComap f D D') : D.after ≤ D'.after.lift f := by
  have e : (D'.after.lift f).inputs = (D'.before.lift f).inputs ∪ D.carrier := by
    rw [h]
    ext a
    constructor
    · rintro (⟨hk, x, hx | hx, hxf⟩ | ha)
      · exact Or.inl (Or.inl ⟨hk, x, hx, hxf⟩)
      · exact Or.inr ⟨hk, x, hx, hxf⟩
      · exact Or.inl (Or.inr ha)
    · rintro ((⟨hk, x, hx, hxf⟩ | ha) | ⟨hk, x, hx, hxf⟩)
      · exact Or.inl ⟨hk, x, Or.inl hx, hxf⟩
      · exact Or.inr ha
      · exact Or.inl ⟨hk, x, Or.inr hx, hxf⟩
  refine ⟨h.image_labels_subset, fun _ hj _ => hj.elim, fun a ha j hj hn => absurd ?_ ha⟩
  rw [e]
  exact or_congr (D.isBefore_before.mem_iff (h.isBefore_lift D'.isBefore_before) hj
    (hn.imp fun _ hi => ⟨h.image_labels_subset hi.1, hi.2⟩)) Iff.rfl

/-- The set `D₃` is the disjoint union of `D₁` and of `D₂`, and nothing of `D₂` comes before
anything of `D₁`. -/
structure IsSplit (D₁ D₂ D₃ : RootSet ρ) : Prop where
  union_eq : D₁.carrier ∪ D₂.carrier = D₃.carrier
  disjoint : Disjoint D₁.carrier D₂.carrier
  not_precedes : ∀ {a b}, a ∈ D₁.carrier → b ∈ D₂.carrier → ¬ Precedes ρ b a

namespace IsSplit

variable {D₁ D₂ D₃ : RootSet ρ} (h : IsSplit D₁ D₂ D₃)
include h

lemma subset_left : D₁.carrier ⊆ D₃.carrier :=
  h.union_eq ▸ Set.subset_union_left

lemma subset_right : D₂.carrier ⊆ D₃.carrier :=
  h.union_eq ▸ Set.subset_union_right

lemma mem_or_mem {a : Fin ρ.src.index.card} (ha : a ∈ D₃.carrier) :
    a ∈ D₁.carrier ∨ a ∈ D₂.carrier :=
  h.union_eq.symm.subset ha

lemma labels_left : D₁.labels ⊆ D₃.labels :=
  fun _ ⟨a, ha, hj⟩ => ⟨a, h.subset_left ha, hj⟩

lemma labels_right : D₂.labels ⊆ D₃.labels :=
  fun _ ⟨a, ha, hj⟩ => ⟨a, h.subset_right ha, hj⟩

/-- The node between the two sets, around the labels of their union. -/
def middle : ChainNode ρ where
  support := D₃.labels
  punctured := ∅
  inputs := D₃.before.inputs ∪ D₁.carrier
  isHecke := D₃.isHecke
  punctured_subset := Set.empty_subset _
  inputs_subset := Set.union_subset D₃.before.inputs_subset D₁.subset_heckeInputs
  mem_of_precedes a b hab hb := by
    rcases hb with hb | hb
    · exact Or.inl (D₃.before.mem_of_precedes a b hab hb)
    · by_cases ha : a ∈ D₃.carrier
      · exact Or.inr ((h.mem_or_mem ha).resolve_right fun ha₂ => h.not_precedes hb ha₂ hab)
      · exact Or.inl ⟨ha, b, h.subset_left hb, .single hab⟩

lemma isBefore_left : D₁.IsBefore D₃.before.inputs where
  subset := D₃.before.inputs_subset
  not_mem ha hd := ha.1 (h.subset_left hd)
  mem {a d} hd had ha := by
    by_cases h₃ : a ∈ D₃.carrier
    · exact absurd had (h.not_precedes hd ((h.mem_or_mem h₃).resolve_left ha))
    · exact ⟨h₃, d, h.subset_left hd, .single had⟩
  not_precedes ha hd := D₃.isBefore_before.not_precedes ha (h.subset_left hd)

lemma isBefore_right : D₂.IsBefore h.middle.inputs where
  subset := h.middle.inputs_subset
  not_mem {a} ha hd := by
    rcases ha with ha | ha
    · exact ha.1 (h.subset_right hd)
    · exact Set.disjoint_left.1 h.disjoint ha hd
  mem {a d} hd had ha := by
    by_cases h₃ : a ∈ D₃.carrier
    · exact Or.inr ((h.mem_or_mem h₃).resolve_right ha)
    · exact Or.inl ⟨h₃, d, h.subset_right hd, .single had⟩
  not_precedes {a d} ha hd := by
    rcases ha with ha | ha
    · exact D₃.isBefore_before.not_precedes ha (h.subset_right hd)
    · exact h.not_precedes ha hd

/-- On the larger disc the first set runs from the node before the union to the middle one. -/
lemma before_le_left : D₃.before ≤ D₁.before :=
  D₁.le_before rfl h.labels_left h.isBefore_left

lemma middle_le_left : h.middle ≤ D₁.after :=
  D₁.le_after rfl h.labels_left h.isBefore_left rfl

lemma middle_le_right : h.middle ≤ D₂.before :=
  D₂.le_before rfl h.labels_right h.isBefore_right

lemma after_le_right : D₃.after ≤ D₂.after :=
  D₂.le_after rfl h.labels_right h.isBefore_right (by
    show _ ∪ D₃.carrier = (_ ∪ D₁.carrier) ∪ D₂.carrier
    rw [Set.union_assoc, h.union_eq]
    rfl)

/-- The pull back of a split set is split. -/
lemma comap {f : ρ' ⟶ ρ} {E₁ E₂ E₃ : RootSet ρ'} (h₁ : IsComap f E₁ D₁) (h₂ : IsComap f E₂ D₂)
    (h₃ : IsComap f E₃ D₃) : IsSplit E₁ E₂ E₃ where
  union_eq := by
    rw [h₁, h₂, h₃]
    ext a
    constructor
    · rintro (⟨hk, x, hx, hf⟩ | ⟨hk, x, hx, hf⟩)
      · exact ⟨hk, x, h.subset_left hx, hf⟩
      · exact ⟨hk, x, h.subset_right hx, hf⟩
    · rintro ⟨hk, x, hx, hf⟩
      exact (h.mem_or_mem hx).imp (fun hx => ⟨hk, x, hx, hf⟩) fun hx => ⟨hk, x, hx, hf⟩
  disjoint := by
    rw [h₁, h₂, Set.disjoint_left]
    rintro a ⟨-, x, hx, hxf, -⟩ ⟨-, y, hy, hyf, -⟩
    exact Set.disjoint_left.1 h.disjoint hx (Option.some_injective _ (hyf.symm.trans hxf) ▸ hy)
  not_precedes {a b} ha hb hba := by
    rw [h₁] at ha
    rw [h₂] at hb
    obtain ⟨-, a', ha', haf, hag⟩ := ha
    obtain ⟨-, b', hb', hbf, hbg⟩ := hb
    exact h.not_precedes ha' hb' (precedes_of_below hbf hbg haf hag
      (fun e => Set.disjoint_left.1 h.disjoint ha' (e ▸ hb')) hba)

end IsSplit

end RootSet

end LanglandsStatement
