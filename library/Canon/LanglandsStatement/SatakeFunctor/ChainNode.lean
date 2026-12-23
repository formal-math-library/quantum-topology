import Canon.InfinityCat.CorrespondenceFamily
import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad
import Mathlib.Data.Set.Image

/-!
# The nodes of a chain of modifications

Over an operation of the factorisation operad with a Hecke output, the Hecke inputs modify a
bundle in their order.  So there is a bundle for every set of inputs that is closed under
predecessors, and two of them agree away from the labels of the inputs in one set only.  A node
records such a set with some labels of the output around which one looks and some of these that
are punctured; nodes are preordered by restriction.  A map to a part of the operation lifts nodes
of the part to nodes of the whole, functorially up to nodes with the same restrictions.

## Main definitions

* `LanglandsStatement.ChainNode ρ`: the nodes over an operation, with their preorder.
* `LanglandsStatement.ChainNode.lift f`: the node of the whole under a node of a part.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement

/-- An operation of the factorisation operad. -/
abbrev FactorisationOperation : Type w :=
  InfinityCat.Operation FactorisationOperad.toFinPtd.{w}

namespace FactorisationOperation

variable (ρ : FactorisationOperation.{w})

/-- The colour of the output. -/
abbrev colour : FactorisationColour.{w} :=
  ρ.tgt.colour ρ.root

/-- The labels of the output. -/
abbrev Label : Type :=
  (colour ρ).Label

/-- The inputs of Hecke kind. -/
def heckeInputs : Set (Fin ρ.src.index.card) :=
  {a | (ρ.src.colour a).isHecke = true ∧ ρ.hom.index a = some ρ.root}

/-- The label `j` of the output comes from the input `a`. -/
def Reaches (a : Fin ρ.src.index.card) (j : Label ρ) : Prop :=
  ∃ h i, ρ.hom.label a ρ.root h i = j

/-- At some cluster of the output the input `a` comes before `a'`. -/
def Precedes (a a' : Fin ρ.src.index.card) : Prop :=
  ∃ j, ρ.hom.before ρ.root j a a'

/-- The inputs outside a set that come before some input in it, by a chain of steps. -/
def predecessors (D : Set (Fin ρ.src.index.card)) : Set (Fin ρ.src.index.card) :=
  {a | a ∉ D ∧ ∃ b ∈ D, Relation.TransGen (Precedes ρ) a b}

/-- The label `j` lies in the cluster of a label of the set. -/
def Near (s : Set (Label ρ)) (j : Label ρ) : Prop :=
  ∃ i ∈ s, (colour ρ).cluster j i

variable {ρ}

lemma mem_heckeInputs_of_precedes {a a' : Fin ρ.src.index.card} (h : Precedes ρ a a') :
    a ∈ heckeInputs ρ ∧ a' ∈ heckeInputs ρ := by
  obtain ⟨j, h⟩ := h
  obtain ⟨⟨ha, hab, -⟩, ⟨ha', hab', -⟩⟩ := ρ.hom.meets_of_before _ j a a' h
  exact ⟨⟨ha, hab⟩, ⟨ha', hab'⟩⟩

variable {ρ' ρ'' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')

/-- The labels of the output of a part as labels of the output. -/
def labelMap : Label ρ' → Label ρ :=
  f.post.label ρ'.root ρ.root f.map_root

/-- The inputs that go to a Hecke input of the part in a given set. -/
def inputsOver (U : Set (Fin ρ'.src.index.card)) : Set (Fin ρ.src.index.card) :=
  {a | (ρ.src.colour a).isHecke = true ∧ ∃ a' ∈ U, f.pre.index a = some a' ∧
    ρ'.hom.index a' = some ρ'.root}

/-- The inputs of a part as inputs of the whole. -/
def inputsBelow : Set (Fin ρ.src.index.card) :=
  inputsOver f Set.univ

variable {f}

lemma fac_hom : ρ.hom = f.pre.comp (ρ'.hom.comp f.post) :=
  f.fac.symm

lemma mem_inputsBelow {U : Set (Fin ρ'.src.index.card)} {a : Fin ρ.src.index.card}
    (h : a ∈ inputsOver f U) : a ∈ inputsBelow f :=
  ⟨h.1, h.2.imp fun _ h' => ⟨trivial, h'.2⟩⟩

lemma inputsBelow_subset : inputsBelow f ⊆ heckeInputs ρ := by
  rintro a ⟨ha, a', -, hf, hg⟩
  refine ⟨ha, ?_⟩
  rw [fac_hom (f := f)]
  exact FactorisationOperad.comp_eq_some hf
    (FactorisationOperad.comp_eq_some hg f.map_root)

lemma mem_heckeInputs_pre {a : Fin ρ.src.index.card} {a' : Fin ρ'.src.index.card}
    (ha : (ρ.src.colour a).isHecke = true) (h : f.pre.index a = some a')
    (h' : ρ'.hom.index a' = some ρ'.root) : a' ∈ heckeInputs ρ' :=
  ⟨f.pre.hecke_of_meets h ha, h'⟩

lemma label_eq {a : Fin ρ.src.index.card} {a' : Fin ρ'.src.index.card}
    (h : f.pre.index a = some a') (h' : ρ'.hom.index a' = some ρ'.root)
    (hρ : ρ.hom.index a = some ρ.root) (i : (ρ.src.colour a).Label) :
    ρ.hom.label a ρ.root hρ i =
      labelMap f (ρ'.hom.label a' ρ'.root h' (f.pre.label a a' h i)) := by
  have key : ∀ (g : FactorisationOperad.Hom ρ.src ρ.tgt) (hg : g.index a = some ρ.root),
      g = f.pre.comp (ρ'.hom.comp f.post) → g.label a ρ.root hg i =
        labelMap f (ρ'.hom.label a' ρ'.root h' (f.pre.label a a' h i)) := by
    rintro g hg rfl
    exact (FactorisationOperad.Hom.comp_label f.pre (ρ'.hom.comp f.post) h
      (FactorisationOperad.comp_eq_some h' f.map_root) i).trans
        (FactorisationOperad.Hom.comp_label ρ'.hom f.post h' f.map_root _)
  exact key ρ.hom hρ fac_hom

/-- A label of the whole reached from below is the image of one reached in the part. -/
lemma exists_reaches {a : Fin ρ.src.index.card} {a' : Fin ρ'.src.index.card}
    (h : f.pre.index a = some a') (h' : ρ'.hom.index a' = some ρ'.root) {j : Label ρ}
    (hj : Reaches ρ a j) : ∃ i, Reaches ρ' a' i ∧ labelMap f i = j := by
  obtain ⟨hρ, i, rfl⟩ := hj
  exact ⟨_, ⟨h', _, rfl⟩, (label_eq h h' hρ i).symm⟩

/-- Inputs below are compared as their images in the part. -/
lemma precedes_of_below {a b : Fin ρ.src.index.card} {a' b' : Fin ρ'.src.index.card}
    (ha : f.pre.index a = some a') (ha' : ρ'.hom.index a' = some ρ'.root)
    (hb : f.pre.index b = some b') (hb' : ρ'.hom.index b' = some ρ'.root) (hne : a' ≠ b')
    (h : Precedes ρ a b) : Precedes ρ' a' b' := by
  obtain ⟨j, h⟩ := h
  rw [fac_hom (f := f)] at h
  obtain ⟨-, -, ⟨x, -, -, hxa, hxb, -, -⟩ | ⟨x, y, hxa, hyb, h⟩⟩ := h
  · exact absurd ((Option.some_injective _ (ha.symm.trans hxa)).trans
      (Option.some_injective _ (hxb.symm.trans hb))) hne
  obtain rfl : a' = x := Option.some_injective _ (ha.symm.trans hxa)
  obtain rfl : b' = y := Option.some_injective _ (hb.symm.trans hyb)
  obtain ⟨-, -, ⟨z, -, i, hza, -, -, h⟩ | ⟨z, z', hza, hzb, h⟩⟩ := h
  · obtain rfl : ρ'.root = z := Option.some_injective _ (ha'.symm.trans hza)
    exact ⟨i, h⟩
  · obtain rfl : ρ'.root = z := Option.some_injective _ (ha'.symm.trans hza)
    obtain rfl : ρ'.root = z' := Option.some_injective _ (hb'.symm.trans hzb)
    exact absurd h (f.post.before_irrefl _ _ _)

/-- A chain of inputs that starts and ends below stays below. -/
lemma mem_inputsBelow_of_between {a c b : Fin ρ.src.index.card} (ha : a ∈ inputsBelow f)
    (hb : b ∈ inputsBelow f) (h₁ : Relation.TransGen (Precedes ρ) a c)
    (h₂ : Relation.TransGen (Precedes ρ) c b) : c ∈ inputsBelow f := by
  obtain ⟨-, a', -, haf, hag⟩ := ha
  obtain ⟨-, b', -, hbf, hbg⟩ := hb
  have hc : (ρ.src.colour c).isHecke = true := by
    obtain ⟨d, hd, -⟩ := Relation.TransGen.head'_iff.1 h₂
    exact (mem_heckeInputs_of_precedes hd).1.1
  have conv : ∀ {x y}, Relation.TransGen (Precedes ρ) x y → Relation.TransGen
      (fun s t => ∃ r j, FactorisationOperad.compBefore f.pre (ρ'.hom.comp f.post) r j s t)
        x y := by
    intro x y h
    refine Relation.TransGen.mono (fun s t hst => ?_) _ _ h
    obtain ⟨j, hj⟩ := hst
    refine ⟨ρ.root, j, ?_⟩
    rw [fac_hom (f := f)] at hj
    exact hj
  obtain ⟨x₁, x₂, hx₁, hx₂, h₁'⟩ := FactorisationOperad.transGen_compBefore _ _ (conv h₁)
  obtain ⟨x₂', x₃, hx₂', hx₃, h₂'⟩ := FactorisationOperad.transGen_compBefore _ _ (conv h₂)
  obtain rfl := Option.some_injective _ (haf.symm.trans hx₁)
  obtain rfl := Option.some_injective _ (hx₂.symm.trans hx₂')
  obtain rfl := Option.some_injective _ (hbf.symm.trans hx₃)
  refine ⟨hc, x₂, trivial, hx₂, ?_⟩
  rcases h₁' with h₁' | ⟨rfl, -⟩
  swap
  · exact hag
  rcases h₂' with h₂' | ⟨rfl, -⟩
  swap
  · exact hbg
  obtain ⟨y₁, y₂, hy₁, hy₂, h₁''⟩ := FactorisationOperad.transGen_compBefore ρ'.hom f.post h₁'
  obtain ⟨y₂', y₃, hy₂', hy₃, h₂''⟩ := FactorisationOperad.transGen_compBefore ρ'.hom f.post h₂'
  obtain rfl := Option.some_injective _ (hag.symm.trans hy₁)
  obtain rfl := Option.some_injective _ (hy₂.symm.trans hy₂')
  obtain rfl := Option.some_injective _ (hbg.symm.trans hy₃)
  have up : ∀ {x y}, Relation.TransGen f.post.Precedes x y →
      Relation.TransGen (fun s t => ∃ r j, f.post.before r j s t) x y := fun h => h
  rcases h₁'' with h₁'' | ⟨rfl, -⟩
  · rcases h₂'' with h₂'' | ⟨rfl, -⟩
    · exact absurd (up (h₁''.trans h₂'')) (f.post.acyclic _)
    · exact absurd (up h₁'') (f.post.acyclic _)
  · exact hy₂

/-- Every label of the output of a part comes from an input below. -/
lemma exists_mem_inputsBelow_reaches (h : (colour ρ').isHecke = true) (i : Label ρ') :
    ∃ a a', a ∈ inputsBelow f ∧ f.pre.index a = some a' ∧ Reaches ρ' a' i ∧
      Reaches ρ a (labelMap f i) := by
  obtain ⟨a', h', l', hk', rfl⟩ := ρ'.hom.exists_eq_label ρ'.root h i
  obtain ⟨a, ha, l, hk, rfl⟩ := f.pre.exists_eq_label a' hk' l'
  have hb : a ∈ inputsBelow f := ⟨hk, a', trivial, ha, h'⟩
  exact ⟨a, a', hb, ha, ⟨h', _, rfl⟩, (inputsBelow_subset hb).2, l, label_eq ha h' _ l⟩

variable (g : ρ' ⟶ ρ'')

lemma labelMap_comp (i : Label ρ'') : labelMap (f ≫ g) i = labelMap f (labelMap g i) :=
  FactorisationOperad.Hom.comp_label g.post f.post g.map_root f.map_root i

lemma labelMap_id (i : Label ρ) : labelMap (𝟙 ρ) i = i :=
  Fin.ext rfl

variable {g}

lemma pre_comp {a : Fin ρ.src.index.card} {a' : Fin ρ'.src.index.card}
    {a'' : Fin ρ''.src.index.card} (h : f.pre.index a = some a')
    (h' : g.pre.index a' = some a'') : (f ≫ g).pre.index a = some a'' :=
  FactorisationOperad.comp_eq_some h h'

/-- An input is below a composite when it is below with an image below. -/
lemma mem_inputsOver_comp {U : Set (Fin ρ''.src.index.card)} {a : Fin ρ.src.index.card} :
    a ∈ inputsOver (f ≫ g) U ↔ a ∈ inputsOver f (inputsOver g U) := by
  constructor
  · rintro ⟨ha, a'', hU, hfg, h''⟩
    obtain ⟨a', hf, hg⟩ := FactorisationOperad.exists_of_comp_eq_some hfg
    have hk := f.pre.hecke_of_meets hf ha
    have hb : a' ∈ inputsBelow g := ⟨hk, a'', trivial, hg, h''⟩
    exact ⟨ha, a', ⟨hk, a'', hU, hg, h''⟩, hf, (inputsBelow_subset hb).2⟩
  · rintro ⟨ha, a', ⟨-, a'', hU, hg, h''⟩, hf, -⟩
    exact ⟨ha, a'', hU, pre_comp hf hg, h''⟩

end FactorisationOperation

open FactorisationOperation

/-- An index of one of the bundles of a chain of modifications over an operation with Hecke output,
with a part of the disc on which it is taken: the Hecke inputs whose modifications have been made,
closed under predecessors, the labels of the points around which the disc is taken and the labels
of those whose graphs are removed.

See more: zhu-intro-affine-grassmannians p.42 ; zhu-intro-affine-grassmannians p.43 ; fargues-scholze-geometrization p.229
Convention: a bundle `E_i` is indexed by the steps made, here a set closed under predecessors as steps are ordered per cluster, with the affine disc it is read on: some of the points, some graphs removed, where comparisons of neighbours live; all points and none removed gives `E_i` on the disc, not on `X_R`. -/
@[ext]
structure ChainNode (ρ : FactorisationOperation.{w}) where
  /-- The labels around which one looks. -/
  support : Set (Label ρ)
  /-- The punctured ones. -/
  punctured : Set (Label ρ)
  /-- The inputs whose modifications have been made. -/
  inputs : Set (Fin ρ.src.index.card)
  isHecke : (colour ρ).isHecke = true
  punctured_subset : punctured ⊆ support
  inputs_subset : inputs ⊆ heckeInputs ρ
  mem_of_precedes : ∀ a b, Precedes ρ a b → b ∈ inputs → a ∈ inputs

namespace ChainNode

variable {ρ ρ' ρ'' : FactorisationOperation.{w}}

/-- One node restricts to another when it looks around more labels, punctures no label near the
other's that the other keeps, and the inputs in one set only reach near the other's labels at
punctured ones alone. -/
instance preorder : Preorder (ChainNode ρ) where
  le n n' := n'.support ⊆ n.support ∧
    (∀ j ∈ n.punctured, Near ρ n'.support j → j ∈ n'.punctured) ∧
    ∀ a, ¬ (a ∈ n.inputs ↔ a ∈ n'.inputs) → ∀ j, Reaches ρ a j → Near ρ n'.support j →
      j ∈ n'.punctured
  le_refl n := ⟨subset_rfl, fun j hj _ => hj, fun a h => absurd Iff.rfl h⟩
  le_trans n n' n'' h h' := by
    have hnear : ∀ j, Near ρ n''.support j → Near ρ n'.support j := fun j ⟨i, hi, hj⟩ =>
      ⟨i, h'.1 hi, hj⟩
    refine ⟨h'.1.trans h.1, fun j hj hn => h'.2.1 j (h.2.1 j hj (hnear j hn)) hn,
      fun a ha j hj hn => ?_⟩
    by_cases hU : a ∈ n.inputs ↔ a ∈ n'.inputs
    · exact h'.2.2 a (fun hV => ha (hU.trans hV)) j hj hn
    · exact h'.2.1 j (h.2.2 a hU j hj (hnear j hn)) hn

/-- The node of the whole under a node of a part: the images of its labels, the inputs over its
inputs and all inputs outside the part that precede one of those of the part.

See more: zhu-intro-affine-grassmannians p.43 ; fargues-scholze-geometrization p.229
Convention: the index in the whole chain, as projection to a step keeps `E_(i-1)`, `E_i` and the composite keeps `E_0`, `E_n`: steps before the part are made, those after are not, which is forced up to nodes with the same restrictions; labels looked around and punctured go to their images. -/
def lift (f : ρ ⟶ ρ') (n : ChainNode ρ') : ChainNode ρ where
  support := labelMap f '' n.support
  punctured := labelMap f '' n.punctured
  inputs := inputsOver f n.inputs ∪ predecessors ρ (inputsBelow f)
  isHecke := f.post.hecke_of_meets f.map_root n.isHecke
  punctured_subset := Set.image_mono n.punctured_subset
  inputs_subset := by
    rintro a (ha | ⟨-, b, -, hab⟩)
    · exact inputsBelow_subset (mem_inputsBelow ha)
    · obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 hab
      exact (mem_heckeInputs_of_precedes hc).1
  mem_of_precedes a b hab hb := by
    by_cases ha : a ∈ inputsBelow f
    · rcases hb with hb | ⟨hb, d, hd, hbd⟩
      · left
        obtain ⟨hak, a', -, haf, hag⟩ := ha
        obtain ⟨-, b', hbU, hbf, hbg⟩ := hb
        refine ⟨hak, a', ?_, haf, hag⟩
        by_cases he : a' = b'
        · exact he ▸ hbU
        · exact n.mem_of_precedes a' b' (precedes_of_below haf hag hbf hbg he hab) hbU
      · exact absurd (mem_inputsBelow_of_between ha hd (.single hab) hbd) hb
    · refine Or.inr ⟨ha, ?_⟩
      rcases hb with hb | ⟨-, d, hd, hbd⟩
      · exact ⟨b, mem_inputsBelow hb, .single hab⟩
      · exact ⟨d, hd, hbd.head hab⟩

/-- Lifting preserves restriction. -/
theorem lift_monotone (f : ρ ⟶ ρ') : Monotone (lift f) := by
  intro n m h
  have hnear : ∀ i, Near ρ (labelMap f '' m.support) (labelMap f i) → Near ρ' m.support i := by
    rintro i ⟨_, ⟨l, hl, rfl⟩, hj⟩
    exact ⟨l, hl, f.post.reflects _ _ f.map_root i l hj⟩
  refine ⟨Set.image_mono h.1, ?_, fun a ha j hj hn => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ hn
    exact ⟨i, h.2.1 i hi (hnear i hn), rfl⟩
  · have hb : a ∈ inputsBelow f := by
      by_contra hb
      exact ha ⟨fun h => h.elim (fun h => absurd (mem_inputsBelow h) hb) Or.inr,
        fun h => h.elim (fun h => absurd (mem_inputsBelow h) hb) Or.inr⟩
    obtain ⟨hk, a', -, haf, hag⟩ := hb
    obtain ⟨i, hi, rfl⟩ := exists_reaches haf hag hj
    refine ⟨i, h.2.2 a' (fun e => ha ?_) i hi (hnear i hn), rfl⟩
    have hover : ∀ U, a ∈ inputsOver f U ↔ a' ∈ U := fun U =>
      ⟨fun ⟨_, x, hx, hxf, _⟩ => Option.some_injective _ (haf.symm.trans hxf) ▸ hx,
        fun hx => ⟨hk, a', hx, haf, hag⟩⟩
    exact or_congr ((hover _).trans (e.trans (hover _).symm)) Iff.rfl

/-- Lifting along the identity changes nothing. -/
theorem lift_id (n : ChainNode ρ) : lift (𝟙 ρ) n = n := by
  have hbelow : inputsBelow (𝟙 ρ) = heckeInputs ρ :=
    Set.Subset.antisymm inputsBelow_subset fun a ha => ⟨ha.1, a, trivial, rfl, ha.2⟩
  refine ChainNode.ext ?_ ?_ (Set.ext fun a => ⟨?_, fun h => Or.inl
    ⟨(n.inputs_subset h).1, a, h, rfl, (n.inputs_subset h).2⟩⟩)
  · exact Set.ext fun j => ⟨fun ⟨i, hi, e⟩ => by rwa [← e, labelMap_id],
      fun hj => ⟨j, hj, labelMap_id j⟩⟩
  · exact Set.ext fun j => ⟨fun ⟨i, hi, e⟩ => by rwa [← e, labelMap_id],
      fun hj => ⟨j, hj, labelMap_id j⟩⟩
  rintro (⟨-, a', ha', he, -⟩ | ⟨ha, b, -, hab⟩)
  · exact Option.some_injective _ he ▸ ha'
  · obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 hab
    exact absurd (hbelow.ge (mem_heckeInputs_of_precedes hc).1) ha

/-- Near the labels of a part of a part, its two lifts contain the same inputs. -/
theorem mem_lift_comp_iff (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'') (n : ChainNode ρ'')
    {a : Fin ρ.src.index.card} {j : Label ρ} (hj : Reaches ρ a j) {l : Label ρ''}
    (hl : (colour ρ).cluster j (labelMap (f ≫ g) l)) :
    a ∈ (lift (f ≫ g) n).inputs ↔ a ∈ (lift f (lift g n)).inputs := by
  by_cases hab : a ∈ inputsBelow (f ≫ g)
  · obtain ⟨hk, a', ⟨hk', a'', -, hg, hr''⟩, hf, hr'⟩ := mem_inputsOver_comp.1 hab
    have hbg : a' ∈ inputsBelow g := ⟨hk', a'', trivial, hg, hr''⟩
    constructor
    · rintro (h | h)
      · obtain ⟨hk₂, x, hx, hxf, hxr⟩ := mem_inputsOver_comp.1 h
        exact Or.inl ⟨hk₂, x, Or.inl hx, hxf, hxr⟩
      · exact absurd hab h.1
    · rintro (⟨-, x, hx, hxf, -⟩ | h)
      · obtain rfl := Option.some_injective _ (hf.symm.trans hxf)
        rcases hx with ⟨-, y, hy, hyg, hyr⟩ | h
        · exact Or.inl ⟨hk, y, hy, pre_comp hf hyg, hyr⟩
        · exact absurd hbg h.1
      · exact absurd ⟨hk, a', trivial, hf, hr'⟩ h.1
  obtain ⟨b, b'', hb, -, -, hbj⟩ :=
    exists_mem_inputsBelow_reaches (f := f ≫ g) n.isHecke l
  obtain ⟨hkb, b', ⟨-, x'', -, hbg, hbr''⟩, hbf, hbr'⟩ := mem_inputsOver_comp.1 hb
  have hbg' : b' ∈ inputsBelow g := ⟨f.pre.hecke_of_meets hbf hkb, _, trivial, hbg, hbr''⟩
  have hbf' : b ∈ inputsBelow f := ⟨hkb, b', trivial, hbf, hbr'⟩
  obtain ⟨hρb, ib, hib⟩ := hbj
  obtain ⟨hρa, ia, hia⟩ := hj
  have hne : a ≠ b := fun e => hab (e ▸ hb)
  have hka : (ρ.src.colour a).isHecke = true ∨ a ∉ heckeInputs ρ := by
    by_cases h : (ρ.src.colour a).isHecke = true
    · exact Or.inl h
    · exact Or.inr fun h' => h h'.1
  rcases hka with hka | hka
  swap
  · exact iff_of_false (fun h => hka ((lift (f ≫ g) n).inputs_subset h))
      fun h => hka ((lift f (lift g n)).inputs_subset h)
  have image_ne : ∀ {a'}, f.pre.index a = some a' → ρ'.hom.index a' = some ρ'.root →
      a' ∉ inputsBelow g := fun ha' har h => hab
    (mem_inputsOver_comp.2 ⟨hka, _, h, ha', har⟩)
  rcases ρ.hom.before_total ρ.root j a b ⟨hka, hρa, ia, by rw [hia]⟩
      ⟨hkb, hρb, ib, by rw [hib]; exact (colour ρ).cluster.symm hl⟩ hne with h | h
  · refine iff_of_true (Or.inr ⟨hab, b, hb, .single ⟨j, h⟩⟩) ?_
    by_cases ha : a ∈ inputsBelow f
    · obtain ⟨-, a', -, haf, har⟩ := ha
      refine Or.inl ⟨hka, a', Or.inr ⟨image_ne haf har, b', hbg', .single ?_⟩, haf, har⟩
      exact precedes_of_below haf har hbf hbr' (fun e => image_ne haf har (e ▸ hbg')) ⟨j, h⟩
    · exact Or.inr ⟨ha, b, hbf', .single ⟨j, h⟩⟩
  · refine iff_of_false ?_ ?_
    · rintro (h' | ⟨-, d, hd, had⟩)
      · exact hab (mem_inputsBelow h')
      · exact hab (mem_inputsBelow_of_between hb hd (.single ⟨j, h⟩) had)
    · rintro (⟨-, a', h', haf, har⟩ | ⟨ha, d, hd, had⟩)
      · rcases h' with h' | ⟨-, d, hd, had⟩
        · exact image_ne haf har (mem_inputsBelow h')
        · exact image_ne haf har (mem_inputsBelow_of_between hbg' hd
            (.single (precedes_of_below hbf hbr' haf har
              (fun e => image_ne haf har (e ▸ hbg')) ⟨j, h⟩)) had)
      · exact ha (mem_inputsBelow_of_between hbf' hd (.single ⟨j, h⟩) had)

/-- The two lifts of a node along a composite restrict to each other. -/
theorem lift_comp_le (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'') (n : ChainNode ρ'') :
    lift (f ≫ g) n ≤ lift f (lift g n) ∧ lift f (lift g n) ≤ lift (f ≫ g) n := by
  have hs : ∀ s : Set (Label ρ''), labelMap f '' (labelMap g '' s) = labelMap (f ≫ g) '' s :=
    fun s => by simp only [Set.image_image, labelMap_comp]
  have hnear : ∀ a j, Reaches ρ a j → Near ρ (labelMap (f ≫ g) '' n.support) j →
      (a ∈ (lift (f ≫ g) n).inputs ↔ a ∈ (lift f (lift g n)).inputs) := by
    rintro a j hj ⟨_, ⟨l, -, rfl⟩, hl⟩
    exact mem_lift_comp_iff f g n hj hl
  refine ⟨⟨(hs _).subset, fun j hj _ => (hs _).symm.subset hj,
      fun a ha j hj hn => absurd (hnear a j hj ?_) ha⟩,
    ⟨(hs _).symm.subset, fun j hj _ => (hs _).subset hj,
      fun a ha j hj hn => absurd (hnear a j hj hn).symm ha⟩⟩
  exact (hs n.support) ▸ hn

end ChainNode

end LanglandsStatement
