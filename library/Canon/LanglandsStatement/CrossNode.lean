import Canon.LanglandsStatement.GlobalNode
import Canon.LanglandsStatement.HeckeActionOperad.AlgebraPart
import Canon.LanglandsStatement.SatakeFunctor.ChainNode

/-!
# Nodes on the curve under nodes of a colour that acts

A map from an operation with the module as output to a part whose output is a colour of the
factorisation part makes that colour act.  The colours over those of the part then act one after
another without a gap, so a node of the chain of the part, with the modifications of the colours
before them made, is a node of the chain on the curve.

## Main definitions

* `LanglandsStatement.ColourOperation.toFactorisation`: the operation of the factorisation operad
  of an operation with a colour as output.
* `LanglandsStatement.CrossMap ρ τ`: the maps of a module operation to such a part.
* `LanglandsStatement.CrossMap.lift`: the node on the curve under a node of the part.
-/

universe w

open CategoryTheory InfinityCat

noncomputable section

namespace LanglandsStatement

open HeckeActionOperad

/-- The operation of the factorisation operad of an operation with a colour as output. -/
abbrev ColourOperation.toFactorisation : ColourOperation.{w} ⥤ FactorisationOperation.{w} :=
  KeptOperation.toKept HeckeActionOperad.algebraEmbedding

/-- The maps of an operation with the module as output to a part with a colour as output. -/
abbrev CrossMap (ρ : ModuleOperation.{w}) (τ : ColourOperation.{w}) : Type :=
  Operation.Hom ρ.toOperationObj τ.whole

/-- A colour of the factorisation part that goes to the module acts. -/
lemma isSome_act_of_positionsMap {X Y : HeckeActionOperad.{w}} (g : X ⟶ Y)
    (b : Fin X.points.index.card)
    (h : positionsMap g (Fin.castAdd _ b) = some (ModuleOperation.modulePosition Y)) :
    (g.act b).isSome := by
  by_contra hn
  rw [positionsMap, Fin.addCases_left, if_neg hn] at h
  obtain ⟨c, -, hc⟩ := Option.map_eq_some_iff.1 h
  have := congrArg Fin.val hc
  simp at this
  omega

namespace CrossMap

variable {ρ ρ' : ModuleOperation.{w}} {τ τ' : ColourOperation.{w}} (f : CrossMap ρ τ)

/-- A map to a part before a map of module operations. -/
abbrev precomp (g : ρ' ⟶ ρ) : CrossMap ρ' τ :=
  CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{w}) g f

/-- A map to a part followed by a map of parts. -/
abbrev postcomp (h : τ ⟶ τ') : CrossMap ρ τ' :=
  CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{w}) f h

lemma fac_hom : ρ.hom = f.pre.comp (τ.hom.comp f.post) :=
  f.fac.symm

/-- The output of the part acts. -/
lemma isSome_act : (f.post.act τ.root).isSome :=
  isSome_act_of_positionsMap f.post τ.root f.map_root

/-- The labels of the output of the part, in those of the module. -/
def labelMap : FactorisationOperation.Label (ColourOperation.toFactorisation.obj τ) →
    Fin ρ.tgt.size :=
  (f.post.act τ.root).get f.isSome_act

lemma act_post : f.post.act τ.root = some f.labelMap :=
  (Option.some_get _).symm

/-- The Hecke colours that go to the output of the part. -/
def inputsBelow : Set (Fin ρ.src.points.index.card) :=
  {a | (ρ.src.points.colour a).isHecke = true ∧
    ∃ a', f.pre.points.index a = some a' ∧ τ.hom.points.index a' = some τ.root}

/-- Those over a set of inputs of the part. -/
def inputsOver (U : Set (Fin τ.src.points.index.card)) : Set (Fin ρ.src.points.index.card) :=
  {a | (ρ.src.points.colour a).isHecke = true ∧
    ∃ a' ∈ U, f.pre.points.index a = some a' ∧ τ.hom.points.index a' = some τ.root}

lemma inputsOver_subset (U : Set (Fin τ.src.points.index.card)) :
    f.inputsOver U ⊆ f.inputsBelow :=
  fun _ h => ⟨h.1, h.2.imp fun _ h' => h'.2⟩

lemma inputsBelow_subset : f.inputsBelow ⊆ ModuleOperation.actingInputs ρ := by
  rintro a ⟨hk, a', h, h'⟩
  refine ⟨?_, hk⟩
  rw [f.fac_hom]
  exact (isSome_compAct f.pre (τ.hom.comp f.post) a).2
    (Or.inr ⟨a', h, (isSome_compAct τ.hom f.post a').2 (Or.inr ⟨τ.root, h', f.isSome_act⟩)⟩)

/-- A label reached from below is the image of one reached in the part. -/
lemma exists_reaches {a : Fin ρ.src.points.index.card} {a' : Fin τ.src.points.index.card}
    (h : f.pre.points.index a = some a') (h' : τ.hom.points.index a' = some τ.root)
    {j : Fin ρ.tgt.size} (hj : ModuleOperation.Reaches ρ a j) :
    ∃ i, FactorisationOperation.Reaches (ColourOperation.toFactorisation.obj τ) a' i ∧
      f.labelMap i = j := by
  obtain ⟨l, hl, i, rfl⟩ := hj
  rw [f.fac_hom] at hl
  refine ⟨τ.hom.points.label a' τ.root h' (f.pre.points.label a a' h i), ⟨h', _, rfl⟩, ?_⟩
  have e : compAct f.pre (τ.hom.comp f.post) a = some fun x =>
      f.labelMap (τ.hom.points.label a' τ.root h' (f.pre.points.label a a' h x)) := by
    rw [compAct_of_index f.pre _ h]
    change (compAct τ.hom f.post a').map _ = _
    rw [compAct_of_index τ.hom f.post h', f.act_post]
    rfl
  exact congrFun (Option.some_injective _ (e.symm.trans hl)) i

/-- A colour between two below is below: colours over one that acts act without a gap. -/
lemma mem_inputsBelow_of_between {a m c : Fin ρ.src.points.index.card} (ha : a ∈ f.inputsBelow)
    (hc : c ∈ f.inputsBelow) (h₁ : ρ.hom.before a m) (h₂ : ρ.hom.before m c) :
    m ∈ f.inputsBelow := by
  have hm : IsActingHecke ρ.hom.act m := (ρ.hom.acting_of_before a m h₁).2
  obtain ⟨-, x, hax, hxb⟩ := ha
  obtain ⟨-, x', hcx, hxb'⟩ := hc
  rw [f.fac_hom] at h₁ h₂
  obtain ⟨-, -, ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨p, y, hap, hmy, h₁⟩⟩ := h₁
  · exact absurd hs (not_isSome_act f.pre hax)
  · exact absurd hs (not_isSome_act f.pre hax)
  obtain rfl : x = p := Option.some_injective _ (hax.symm.trans hap)
  obtain ⟨-, -, ⟨-, hs, -⟩ | ⟨hs, -⟩ | ⟨y₂, q, hmy₂, hcq, h₂⟩⟩ := h₂
  · exact absurd hs (not_isSome_act f.pre hcx)
  · exact absurd hs (not_isSome_act f.pre hmy)
  obtain rfl : y = y₂ := Option.some_injective _ (hmy.symm.trans hmy₂)
  obtain rfl : x' = q := Option.some_injective _ (hcx.symm.trans hcq)
  by_cases hyb : τ.hom.points.index y = some τ.root
  · exact ⟨hm.2, y, hmy, hyb⟩
  rcases h₁ with ⟨-, -, ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨z, z', hxz, hyz, hz⟩⟩ | ⟨rfl, -⟩
  · exact absurd hs (not_isSome_act τ.hom hxb)
  · exact absurd hs (not_isSome_act τ.hom hxb)
  swap
  · exact absurd hxb hyb
  obtain rfl : τ.root = z := Option.some_injective _ (hxb.symm.trans hxz)
  rcases hz with hz | ⟨rfl, -⟩
  swap
  · exact absurd hyz hyb
  rcases h₂ with ⟨-, -, ⟨-, hs, -⟩ | ⟨hs, -⟩ | ⟨w, w', hyw, hxw', hw⟩⟩ | ⟨rfl, -⟩
  · exact absurd hs (not_isSome_act τ.hom hxb')
  · exact absurd hs (not_isSome_act τ.hom hyz)
  swap
  · exact absurd hxb' hyb
  obtain rfl : z' = w := Option.some_injective _ (hyz.symm.trans hyw)
  obtain rfl : τ.root = w' := Option.some_injective _ (hxb'.symm.trans hxw')
  rcases hw with hw | ⟨rfl, -⟩
  · exact absurd (f.post.before_trans _ _ _ hz hw) (f.post.before_irrefl _)
  · exact absurd hyz hyb

/-- Colours below are compared as their images in the part. -/
lemma precedes_of_below {a c : Fin ρ.src.points.index.card} {a' c' : Fin τ.src.points.index.card}
    (ha : f.pre.points.index a = some a') (ha' : τ.hom.points.index a' = some τ.root)
    (hc : f.pre.points.index c = some c') (hc' : τ.hom.points.index c' = some τ.root)
    (hne : a' ≠ c') (h : ρ.hom.before a c) :
    FactorisationOperation.Precedes (ColourOperation.toFactorisation.obj τ) a' c' := by
  rw [f.fac_hom] at h
  obtain ⟨-, -, ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨x, y, hx, hy, h⟩⟩ := h
  · exact absurd hs (not_isSome_act f.pre ha)
  · exact absurd hs (not_isSome_act f.pre ha)
  obtain rfl : a' = x := Option.some_injective _ (ha.symm.trans hx)
  obtain rfl : c' = y := Option.some_injective _ (hc.symm.trans hy)
  obtain ⟨-, -, ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨z, z', hz, hz', h⟩⟩ := h.resolve_right fun e => hne e.1
  · exact absurd hs (not_isSome_act τ.hom ha')
  · exact absurd hs (not_isSome_act τ.hom ha')
  obtain rfl : τ.root = z := Option.some_injective _ (ha'.symm.trans hz)
  obtain rfl : τ.root = z' := Option.some_injective _ (hc'.symm.trans hz')
  rcases h with h | ⟨-, j, h⟩
  · exact absurd h (f.post.before_irrefl _)
  · exact ⟨j, h⟩

/-- The node on the curve under a node of the part.  The colours of the part act in a row, and its
nodes stand for the bundles between their modifications, on discs around the points.  Each of these
is the restriction of one of the bundles on the curve, whose node this is: the colours that act
before the row have acted, those after it have not, and those in it have where they have at the node
of the part; the images of the punctured labels are punctured.  In this way `CrossChain` restricts
chains of modifications from the curve to discs.  For the Hecke functor the two bundles on the disc
come from the two on the curve that the Hecke stack relates.

See more: gaitsgory-outline-gl2 p.34
Convention: a node of the part lives on a disc around some labels; its bundle is the restriction of the one at this node, so the disc is forgotten and what acts before the part has acted at each of its nodes.  The Hecke stack of the curve maps to that of the discs in this way in 10.1.2 of the second part of the proof of the geometric Langlands conjecture. -/
def lift (n : ChainNode (ColourOperation.toFactorisation.obj τ)) : GlobalNode ρ where
  inputs := f.inputsOver n.inputs ∪
    {a | a ∉ f.inputsBelow ∧ ∃ c ∈ f.inputsBelow, ρ.hom.before a c}
  punctured := f.labelMap '' n.punctured
  inputs_subset := by
    rintro a (ha | ⟨-, c, -, hac⟩)
    · exact f.inputsBelow_subset (f.inputsOver_subset _ ha)
    · exact (ρ.hom.acting_of_before a c hac).1
  mem_of_before a b hab hb := by
    by_cases ha : a ∈ f.inputsBelow
    · rcases hb with hb | ⟨hb, c, hc, hbc⟩
      · left
        obtain ⟨hk, a', haf, hag⟩ := ha
        obtain ⟨-, b', hbU, hbf, hbg⟩ := hb
        refine ⟨hk, a', ?_, haf, hag⟩
        by_cases he : a' = b'
        · exact he ▸ hbU
        · exact n.mem_of_precedes a' b' (f.precedes_of_below haf hag hbf hbg he hab) hbU
      · exact absurd (f.mem_inputsBelow_of_between ha hc hab hbc) hb
    · refine Or.inr ⟨ha, ?_⟩
      rcases hb with hb | ⟨-, c, hc, hbc⟩
      · exact ⟨b, f.inputsOver_subset _ hb, hab⟩
      · exact ⟨c, hc, ρ.hom.before_trans a b c hab hbc⟩

/-- Restriction of nodes of the part around some label restricts their nodes on the curve. -/
theorem lift_mono {n n' : ChainNode (ColourOperation.toFactorisation.obj τ)} (h : n ≤ n')
    (hn : n'.support.Nonempty) : f.lift n ≤ f.lift n' := by
  obtain ⟨s, hs⟩ := hn
  have near : ∀ i, FactorisationOperation.Near (ColourOperation.toFactorisation.obj τ)
      n'.support i := fun i => ⟨s, hs, f.post.cluster_of_act τ.root f.isSome_act i s⟩
  refine ⟨?_, fun a ha j hj => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, h.2.1 i hi (near i), rfl⟩
  · have hb : a ∈ f.inputsBelow := by
      by_contra hb
      exact ha ⟨fun h => h.elim (fun h => absurd (f.inputsOver_subset _ h) hb) Or.inr,
        fun h => h.elim (fun h => absurd (f.inputsOver_subset _ h) hb) Or.inr⟩
    obtain ⟨hk, a', haf, hag⟩ := hb
    obtain ⟨i, hi, rfl⟩ := f.exists_reaches haf hag hj
    refine ⟨i, h.2.2 a' (fun e => ha ?_) i hi (near i), rfl⟩
    have hover : ∀ U, a ∈ f.inputsOver U ↔ a' ∈ U := fun U =>
      ⟨fun ⟨_, x, hx, hxf, _⟩ => Option.some_injective _ (haf.symm.trans hxf) ▸ hx,
        fun hx => ⟨hk, a', hx, haf, hag⟩⟩
    exact or_congr ((hover _).trans (e.trans (hover _).symm)) Iff.rfl

/-- Every colour of a part below has one over it. -/
lemma exists_pre {g : ρ' ⟶ ρ} {a' : Fin ρ.src.points.index.card}
    (hk : (ρ.src.points.colour a').isHecke = true) :
    ∃ a, (ρ'.src.points.colour a).isHecke = true ∧ g.pre.points.index a = some a' := by
  obtain ⟨a, h, -, ha, -⟩ := g.pre.points.exists_eq_label a' hk 0
  exact ⟨a, ha, h⟩

/-- Below a Hecke output some colour goes to it. -/
lemma inputsBelow_nonempty (hτ : (τ.tgt.points.colour τ.root).isHecke = true) :
    f.inputsBelow.Nonempty := by
  obtain ⟨a', h', -, hk', -⟩ := τ.hom.points.exists_eq_label τ.root hτ 0
  obtain ⟨a, h, -, hk, -⟩ := f.pre.points.exists_eq_label a' hk' 0
  exact ⟨a, hk, a', h, h'⟩

/-- The labels under a map before a map of module operations. -/
lemma labelMap_precomp (g : ρ' ⟶ ρ) (i : FactorisationOperation.Label (ColourOperation.toFactorisation.obj τ)) :
    (f.precomp g).labelMap i = ModuleOperation.labelMap g (f.labelMap i) := by
  have e : compAct f.post g.post τ.root = some fun j => g.post.label (f.labelMap j) := by
    rw [compAct_of_none f.post g.post (f.post.index_of_act τ.root f.isSome_act), f.act_post]
    rfl
  exact congrFun (Option.some_injective _ ((f.precomp g).act_post.symm.trans e)) i

/-- The node under a map before a map of module operations. -/
theorem lift_precomp (g : ρ' ⟶ ρ) (n : ChainNode (ColourOperation.toFactorisation.obj τ)) :
    (f.precomp g).lift n = GlobalNode.lift g (f.lift n) := by
  refine GlobalNode.ext (Set.ext fun a => ?_) ?_
  swap
  · change _ = ModuleOperation.labelMap g '' (f.labelMap '' n.punctured)
    rw [Set.image_image]
    exact Set.image_congr fun i _ => f.labelMap_precomp g i
  have below : ∀ {a}, a ∈ (f.precomp g).inputsBelow ↔ (ρ'.src.points.colour a).isHecke = true ∧
      ∃ a', g.pre.points.index a = some a' ∧ a' ∈ f.inputsBelow := by
    intro a
    constructor
    · rintro ⟨hk, x, hx, hxb⟩
      obtain ⟨a', ha', hax⟩ := Option.bind_eq_some_iff.1 hx
      exact ⟨hk, a', ha', g.pre.points.hecke_of_meets ha' hk, x, hax, hxb⟩
    · rintro ⟨hk, a', ha', -, x, hax, hxb⟩
      exact ⟨hk, x, Option.bind_eq_some_iff.2 ⟨a', ha', hax⟩, hxb⟩
  constructor
  · intro ha
    have hact : a ∈ ModuleOperation.actingInputs ρ' := ((f.precomp g).lift n).inputs_subset ha
    refine ⟨hact, ?_⟩
    rcases ha with ⟨hk, x, hxU, hx, hxb⟩ | ⟨hnb, c, hc, hac⟩
    · obtain ⟨a', ha', hax⟩ := Option.bind_eq_some_iff.1 hx
      exact Or.inr ⟨a', ha', Or.inl ⟨g.pre.points.hecke_of_meets ha' hk, x, hxU, hax, hxb⟩⟩
    · obtain ⟨-, c', hcc, hc'⟩ := below.1 hc
      rw [ModuleOperation.fac_hom g] at hac
      obtain ⟨-, -, ⟨-, hs, -⟩ | ⟨hs, -⟩ | ⟨x, y, hx, hy, h⟩⟩ := hac
      · exact absurd hs (not_isSome_act g.pre hcc)
      · exact Or.inl hs
      obtain rfl : c' = y := Option.some_injective _ (hcc.symm.trans hy)
      have hxn : x ∉ f.inputsBelow := fun hxb => hnb (below.2 ⟨hact.2, x, hx, hxb⟩)
      refine Or.inr ⟨x, hx, Or.inr ⟨hxn, c', hc', ?_⟩⟩
      obtain ⟨-, -, ⟨-, -, h⟩ | ⟨-, hn⟩ | ⟨z, z', -, hz', -⟩⟩ :=
        h.resolve_right fun e => hxn (e.1 ▸ hc')
      · exact h
      · exact absurd (f.inputsBelow_subset hc').1 hn
      · exact absurd (f.inputsBelow_subset hc').1 (not_isSome_act ρ.hom hz')
  · rintro ⟨hact, ha⟩
    by_cases hb : a ∈ (f.precomp g).inputsBelow
    · obtain ⟨hk, a', ha', -, x, hax, hxb⟩ := below.1 hb
      rcases ha with hs | ⟨a'', ha'', h⟩
      · exact absurd hs (not_isSome_act g.pre ha')
      obtain rfl : a' = a'' := Option.some_injective _ (ha'.symm.trans ha'')
      rcases h with ⟨-, y, hyU, hy, -⟩ | ⟨hn, -⟩
      · exact Or.inl ⟨hk, y, hyU, Option.bind_eq_some_iff.2 ⟨a', ha', hy⟩,
          Option.some_injective _ (hax.symm.trans hy) ▸ hxb⟩
      · exact absurd ⟨g.pre.points.hecke_of_meets ha' hk, x, hax, hxb⟩ hn
    refine Or.inr ⟨hb, ?_⟩
    have hboth : ∀ {c}, c ∈ (f.precomp g).inputsBelow → IsActingHecke ρ'.hom.act a ∧
        IsActingHecke ρ'.hom.act c := fun {c} hc =>
      ⟨hact, (f.precomp g).inputsBelow_subset hc⟩
    rcases ha with hs | ⟨a', ha', h⟩
    · obtain ⟨c', hc'⟩ := f.inputsBelow_nonempty n.isHecke
      obtain ⟨c, hck, hcc⟩ := exists_pre (g := g) hc'.1
      have hc := below.2 ⟨hck, c', hcc, hc'⟩
      obtain ⟨h₁, h₂⟩ := hboth hc
      refine ⟨c, hc, ?_⟩
      rw [ModuleOperation.fac_hom g] at h₁ h₂ ⊢
      exact ⟨h₁, h₂, Or.inr (Or.inl ⟨hs, not_isSome_act g.pre hcc⟩)⟩
    rcases h with h | ⟨-, c', hc', h⟩
    · exact absurd (below.2 ⟨hact.2, a', ha', f.inputsOver_subset _ h⟩) hb
    obtain ⟨c, hck, hcc⟩ := exists_pre (g := g) hc'.1
    have hc := below.2 ⟨hck, c', hcc, hc'⟩
    obtain ⟨h₁, h₂⟩ := hboth hc
    refine ⟨c, hc, ?_⟩
    have hmid : ∀ {x}, IsActingHecke ρ.hom.act x → IsActingHecke (compAct ρ.hom g.post) x :=
      fun hx => ⟨(isSome_compAct ρ.hom g.post _).2 (Or.inl hx.1), hx.2⟩
    obtain ⟨hx, hy⟩ := ρ.hom.acting_of_before _ _ h
    rw [ModuleOperation.fac_hom g] at h₁ h₂ ⊢
    exact ⟨h₁, h₂, Or.inr (Or.inr ⟨a', c', ha', hcc, Or.inl
      ⟨hmid hx, hmid hy, Or.inl ⟨hx.1, hy.1, h⟩⟩⟩)⟩

/-- The labels under a map followed by a map of parts. -/
lemma labelMap_postcomp (h : τ ⟶ τ') (i : FactorisationOperation.Label (ColourOperation.toFactorisation.obj τ')) :
    (f.postcomp h).labelMap i =
      f.labelMap (FactorisationOperation.labelMap (ColourOperation.toFactorisation.map h) i) := by
  have hr : h.post.points.index τ'.root = some τ.root :=
    (ColourOperation.toFactorisation.map h).map_root
  have e : compAct h.post f.post τ'.root =
      some fun j => f.labelMap (h.post.points.label τ'.root τ.root hr j) := by
    rw [compAct_of_index h.post f.post hr, f.act_post]
    rfl
  exact congrFun (Option.some_injective _ ((f.postcomp h).act_post.symm.trans e)) i

/-- The node under a map followed by a map of parts. -/
theorem lift_postcomp (h : τ ⟶ τ') (n : ChainNode (ColourOperation.toFactorisation.obj τ')) :
    (f.postcomp h).lift n = f.lift (n.lift (ColourOperation.toFactorisation.map h)) := by
  refine GlobalNode.ext (Set.ext fun a => ?_) ?_
  swap
  · change _ = f.labelMap '' (FactorisationOperation.labelMap _ '' n.punctured)
    rw [Set.image_image]
    exact Set.image_congr fun i _ => f.labelMap_postcomp h i
  let h' := ColourOperation.toFactorisation.map h
  have sub : (f.postcomp h).inputsBelow ⊆ f.inputsBelow := by
    rintro a ⟨hk, x, hx, hxb⟩
    obtain ⟨a', ha', hax⟩ := Option.bind_eq_some_iff.1 hx
    have hb : a' ∈ FactorisationOperation.inputsBelow h' :=
      ⟨f.pre.points.hecke_of_meets ha' hk, x, trivial, hax, hxb⟩
    exact ⟨hk, a', ha', (FactorisationOperation.inputsBelow_subset hb).2⟩
  have below : ∀ {a a'}, (ρ.src.points.colour a).isHecke = true →
      f.pre.points.index a = some a' →
      a' ∈ FactorisationOperation.inputsBelow h' → a ∈ (f.postcomp h).inputsBelow := by
    rintro a a' hk ha' ⟨-, x, -, hax, hxb⟩
    exact ⟨hk, x, Option.bind_eq_some_iff.2 ⟨a', ha', hax⟩, hxb⟩
  have total : ∀ {x c}, x ∈ ModuleOperation.actingInputs ρ → c ∈ f.inputsBelow → x ≠ c →
      ρ.hom.before x c ∨ ρ.hom.before c x := fun hx hc hne =>
    ρ.hom.before_total _ _ hx (f.inputsBelow_subset hc) hne
  constructor
  · rintro (⟨hk, x, hxU, hx, hxb⟩ | ⟨hnb, c, hc, hac⟩)
    · obtain ⟨a', ha', hax⟩ := Option.bind_eq_some_iff.1 hx
      have hb : a ∈ f.inputsBelow := sub ⟨hk, x, hx, hxb⟩
      obtain ⟨-, a'', ha'', hr⟩ := hb
      obtain rfl : a' = a'' := Option.some_injective _ (ha'.symm.trans ha'')
      exact Or.inl ⟨hk, a', Or.inl ⟨f.pre.points.hecke_of_meets ha' hk, x, hxU, hax, hxb⟩, ha', hr⟩
    · by_cases hb : a ∈ f.inputsBelow
      · obtain ⟨hk, a', ha', hr⟩ := hb
        obtain ⟨hck, x, hx, hxb⟩ := hc
        obtain ⟨c', hc', hcx⟩ := Option.bind_eq_some_iff.1 hx
        obtain ⟨-, c'', hc'', hcr⟩ := sub ⟨hck, x, hx, hxb⟩
        obtain rfl : c' = c'' := Option.some_injective _ (hc'.symm.trans hc'')
        have hcb : c' ∈ FactorisationOperation.inputsBelow h' :=
          ⟨f.pre.points.hecke_of_meets hc' hck, x, trivial, hcx, hxb⟩
        have han : a' ∉ FactorisationOperation.inputsBelow h' := fun h => hnb (below hk ha' h)
        exact Or.inl ⟨hk, a', Or.inr ⟨han, c', hcb,
          .single (f.precedes_of_below ha' hr hc' hcr (fun e => han (e ▸ hcb)) hac)⟩, ha', hr⟩
      · exact Or.inr ⟨hb, c, sub hc, hac⟩
  · rintro (⟨hk, a', ha'U | ⟨han, c', hc', hch⟩, ha', hr⟩ | ⟨hb, c, hc, hac⟩)
    · obtain ⟨-, x, hxU, hax, hxb⟩ := ha'U
      exact Or.inl ⟨hk, x, hxU, Option.bind_eq_some_iff.2 ⟨a', ha', hax⟩, hxb⟩
    · obtain ⟨c, hcc, -, hck, -⟩ := f.pre.points.exists_eq_label c' hc'.1 0
      have hcb := below hck hcc hc'
      have hnb : a ∉ (f.postcomp h).inputsBelow := by
        rintro ⟨-, x, hx, hxb⟩
        obtain ⟨a'', ha'', hax⟩ := Option.bind_eq_some_iff.1 hx
        obtain rfl : a' = a'' := Option.some_injective _ (ha'.symm.trans ha'')
        exact han ⟨f.pre.points.hecke_of_meets ha' hk, x, trivial, hax, hxb⟩
      refine Or.inr ⟨hnb, c, hcb, ?_⟩
      rcases total (f.inputsBelow_subset ⟨hk, a', ha', hr⟩) (sub hcb) (fun e => hnb (e ▸ hcb))
        with hlt | hlt
      · exact hlt
      · have hcr := (FactorisationOperation.inputsBelow_subset hc').2
        have hp := f.precedes_of_below hcc hcr ha' hr (fun e => han (e ▸ hc')) hlt
        exact absurd (hch.tail hp)
          (fun hcyc => τ.hom.points.acyclic a'
            (Relation.TransGen.mono (fun s t ⟨j, hj⟩ => ⟨τ.root, j, hj⟩) _ _ hcyc))
    · refine Or.inr ⟨fun h => hb (sub h), ?_⟩
      obtain ⟨c₀, hc₀⟩ := (f.postcomp h).inputsBelow_nonempty n.isHecke
      refine ⟨c₀, hc₀, ?_⟩
      rcases total (ρ.hom.acting_of_before a c hac).1 (sub hc₀) (fun e => hb (e ▸ sub hc₀))
        with hlt | hlt
      · exact hlt
      · exact absurd (f.mem_inputsBelow_of_between (sub hc₀) hc hlt hac) hb

end CrossMap

end LanglandsStatement
