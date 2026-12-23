import Canon.InfinityCat.CorrespondenceFamily
import Canon.LanglandsStatement.HeckeActionOperad

/-!
# The nodes of a chain of modifications of bundles on the curve

Over an operation of Hecke actions whose output is the module, the Hecke colours that act modify a
bundle on the whole curve in their order.  So there is a bundle for every set of them that is
closed under predecessors, and two of these bundles agree away from the labels of the colours in
one set only.  A node records such a set with some labels of the module that are punctured; nodes
are preordered by restriction.  A map to a part lifts nodes of the part to nodes of the whole: the
colours that act before the part come first.

## Main definitions

* `LanglandsStatement.ModuleOperation`: the operations with the module as output.
* `LanglandsStatement.GlobalNode ρ`: the nodes over one, with their preorder.
* `LanglandsStatement.GlobalNode.lift f`: the node of the whole under a node of a part.
-/

universe w

open CategoryTheory InfinityCat

namespace LanglandsStatement

open HeckeActionOperad

/-- An operation of Hecke actions whose output is the module.

See more: gaitsgory-outline-gl2 p.34
Convention: a map is one to a part whose output is again the module, so the part's output goes to that of the whole. -/
structure ModuleOperation : Type w where
  /-- The inputs. -/
  src : HeckeActionOperad.{w}
  /-- The tuple that contains the output. -/
  tgt : HeckeActionOperad.{w}
  /-- The morphism. -/
  hom : src ⟶ tgt

namespace ModuleOperation

/-- The position of the module. -/
abbrev modulePosition (X : HeckeActionOperad.{w}) : Fin X.positions :=
  Fin.natAdd _ (Fin.last _)

lemma positionsMap_modulePosition {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) :
    positionsMap f (modulePosition X) = some (modulePosition Y) := by
  simp only [positionsMap, modulePosition, Fin.addCases_right, MarkedPos.keepMap,
    Fin.lastCases_last, Option.map_some]

/-- The operation with the module as output. -/
abbrev toOperationObj (ρ : ModuleOperation.{w}) : Operation HeckeActionOperad.toFinPtd.{w} :=
  ⟨ρ.src, ρ.tgt, ρ.hom, modulePosition ρ.tgt⟩

/-- Module operations form a full subcategory of the operations. -/
noncomputable instance category : Category.{0} ModuleOperation.{w} where
  Hom ρ ρ' := Operation.Hom ρ.toOperationObj ρ'.toOperationObj
  id ρ := 𝟙 ρ.toOperationObj
  comp f g := CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{w}) f g
  id_comp f := Category.id_comp (obj := Operation HeckeActionOperad.toFinPtd.{w}) f
  comp_id f := Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{w}) f
  assoc f g h := Category.assoc (obj := Operation HeckeActionOperad.toFinPtd.{w}) f g h

/-- The inclusion in all operations. -/
noncomputable def toOperation : ModuleOperation.{w} ⥤ Operation HeckeActionOperad.toFinPtd.{w} where
  obj := toOperationObj
  map f := f

variable {ρ ρ' ρ'' : ModuleOperation.{w}}

/-- The colours that act and are of Hecke kind. -/
def actingInputs (ρ : ModuleOperation.{w}) : Set (Fin ρ.src.points.index.card) :=
  {a | IsActingHecke ρ.hom.act a}

/-- The label `j` of the module comes from the colour `a`. -/
def Reaches (ρ : ModuleOperation.{w}) (a : Fin ρ.src.points.index.card) (j : Fin ρ.tgt.size) :
    Prop :=
  ∃ l, ρ.hom.act a = some l ∧ ∃ i, l i = j

/-- The labels of the module of a part, in those of the whole. -/
abbrev labelMap (f : ρ ⟶ ρ') : Fin ρ'.tgt.size → Fin ρ.tgt.size :=
  f.post.label

/-- The colours over a set of colours of a part, with those that act before the part. -/
def inputsOver (f : ρ ⟶ ρ') (U : Set (Fin ρ'.src.points.index.card)) :
    Set (Fin ρ.src.points.index.card) :=
  {a | a ∈ actingInputs ρ ∧
    ((f.pre.act a).isSome ∨ ∃ a', f.pre.points.index a = some a' ∧ a' ∈ U)}

lemma fac_hom (f : ρ ⟶ ρ') : ρ.hom = f.pre.comp (ρ'.hom.comp f.post) :=
  f.fac.symm

/-- A colour of a part that acts comes from colours that act. -/
lemma mem_actingInputs_of_pre (f : ρ ⟶ ρ') {a : Fin ρ.src.points.index.card}
    {a' : Fin ρ'.src.points.index.card} (h : f.pre.points.index a = some a')
    (hk : (ρ.src.points.colour a).isHecke = true) (ha' : (ρ'.hom.act a').isSome) :
    a ∈ actingInputs ρ := by
  refine ⟨?_, hk⟩
  rw [fac_hom f]
  exact (isSome_compAct f.pre (ρ'.hom.comp f.post) a).2
    (Or.inr ⟨a', h, (isSome_compAct ρ'.hom f.post a').2 (Or.inl ha')⟩)

/-- A label reached from a colour over a colour that acts in the part comes from the part. -/
lemma exists_reaches (f : ρ ⟶ ρ') {a : Fin ρ.src.points.index.card}
    {a' : Fin ρ'.src.points.index.card} (h : f.pre.points.index a = some a')
    (ha' : (ρ'.hom.act a').isSome) {j : Fin ρ.tgt.size} (hj : Reaches ρ a j) :
    ∃ i, Reaches ρ' a' i ∧ labelMap f i = j := by
  obtain ⟨l, hl, i, rfl⟩ := hj
  rw [fac_hom f] at hl
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ha'
  refine ⟨m (f.pre.points.label a a' h i), ⟨m, hm, _, rfl⟩, ?_⟩
  have e : compAct f.pre (ρ'.hom.comp f.post) a =
      some fun x => f.post.label (m (f.pre.points.label a a' h x)) := by
    rw [compAct_of_index f.pre _ h]
    change (compAct ρ'.hom f.post a').map _ = _
    rw [compAct_of_none ρ'.hom f.post (ρ'.hom.index_of_act a' ha'), hm]
    rfl
  exact congrFun (Option.some_injective _ (e.symm.trans hl)) i

lemma inputsOver_comp (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'')
    {U : Set (Fin ρ''.src.points.index.card)} (hU : U ⊆ actingInputs ρ'') :
    inputsOver (f ≫ g) U = inputsOver f (inputsOver g U) := by
  ext a
  refine and_congr_right fun hact => ?_
  have key : ∀ a', f.pre.points.index a = some a' →
      ((g.pre.act a').isSome ∨ ∃ a'', g.pre.points.index a' = some a'' ∧ a'' ∈ U) →
      a' ∈ actingInputs ρ' := by
    intro a' h h'
    refine ⟨?_, f.pre.points.hecke_of_meets h hact.2⟩
    rw [fac_hom g]
    refine (isSome_compAct g.pre (ρ''.hom.comp g.post) a').2 (h'.imp id ?_)
    rintro ⟨a'', h'', hm⟩
    exact ⟨a'', h'', (isSome_compAct ρ''.hom g.post a'').2 (Or.inl (hU hm).1)⟩
  change ((compAct f.pre g.pre a).isSome ∨
    ∃ a'', (f.pre.points.index a).bind g.pre.points.index = some a'' ∧ a'' ∈ U) ↔ _
  rw [isSome_compAct]
  constructor
  · rintro ((h | ⟨a', h, h'⟩) | ⟨a'', h, h''⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a', h, key a' h (Or.inl h'), Or.inl h'⟩
    · obtain ⟨a', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
      exact Or.inr ⟨a', h₁, key a' h₁ (Or.inr ⟨a'', h₂, h''⟩), Or.inr ⟨a'', h₂, h''⟩⟩
  · rintro (h | ⟨a', h, -, h' | ⟨a'', h', h''⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨a', h, h'⟩)
    · exact Or.inr ⟨a'', Option.bind_eq_some_iff.2 ⟨a', h, h'⟩, h''⟩

end ModuleOperation

open ModuleOperation

/-- A node of the chain of modifications on the curve over an operation with the module as output:
colours that act, closed under predecessors, whose modifications have been made, and labels of the
module away from which one looks.

See more: gaitsgory-outline-gl2 p.34
Convention: the bundles of an iterated modification are indexed by the initial segments of its steps, each taken on the complement of the graphs of some punctured labels. -/
@[ext]
structure GlobalNode (ρ : ModuleOperation.{w}) where
  /-- The colours whose modifications have been made. -/
  inputs : Set (Fin ρ.src.points.index.card)
  /-- The punctured labels. -/
  punctured : Set (Fin ρ.tgt.size)
  inputs_subset : inputs ⊆ actingInputs ρ
  mem_of_before : ∀ a b, ρ.hom.before a b → b ∈ inputs → a ∈ inputs

namespace GlobalNode

variable {ρ ρ' ρ'' : ModuleOperation.{w}}

/-- Nodes are preordered by restriction: `n ≤ n'` when the bundle at `n`, which lives off the
punctured labels of `n`, restricts to the bundle at `n'`.  So `n'` punctures every label that `n`
does.  It also punctures the labels of each colour whose modification has been made at one of the
two nodes only, since a modification changes a bundle at its points and is an isomorphism off them.

See more: gaitsgory-outline-gl2 p.34
Convention: the source leaves the order of the bundles of an iterated modification unnamed; n ≤ n' means that the bundle at n restricts to that at n': n' removes all points that n removes and, as a modification is an isomorphism off its points only, the points of each one made at just one of the two. -/
instance preorder : Preorder (GlobalNode ρ) where
  le n n' := n.punctured ⊆ n'.punctured ∧
    ∀ a, ¬ (a ∈ n.inputs ↔ a ∈ n'.inputs) → ∀ j, Reaches ρ a j → j ∈ n'.punctured
  le_refl n := ⟨subset_rfl, fun a h => absurd Iff.rfl h⟩
  le_trans n n' n'' h h' := by
    refine ⟨h.1.trans h'.1, fun a ha j hj => ?_⟩
    by_cases hU : a ∈ n.inputs ↔ a ∈ n'.inputs
    · exact h'.2 a (fun hV => ha (hU.trans hV)) j hj
    · exact h'.1 (h.2 a hU j hj)

/-- The node of the whole under a node of a part.

See more: gaitsgory-outline-gl2 p.34 -/
def lift (f : ρ ⟶ ρ') (n : GlobalNode ρ') : GlobalNode ρ where
  inputs := inputsOver f n.inputs
  punctured := labelMap f '' n.punctured
  inputs_subset _ ha := ha.1
  mem_of_before a b hab hb := by
    refine ⟨(ρ.hom.acting_of_before a b hab).1, ?_⟩
    rw [fac_hom f] at hab
    obtain ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨x, y, hx, hy, h⟩⟩ := hab
    · exact Or.inl h
    · exact Or.inl h
    obtain ⟨hby, hbU⟩ : f.pre.points.index b = some y ∧ y ∈ n.inputs := by
      rcases hb.2 with hb | ⟨y', hy', hU⟩
      · exact absurd hb (not_isSome_act f.pre hy)
      · obtain rfl := Option.some_injective _ (hy'.symm.trans hy)
        exact ⟨hy, hU⟩
    refine Or.inr ⟨x, hx, ?_⟩
    rcases h with ⟨-, -, ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨z, z', -, hz', -⟩⟩ | ⟨rfl, -⟩
    · exact n.mem_of_before x y h hbU
    · exact absurd (n.inputs_subset hbU).1 h
    · exact absurd (n.inputs_subset hbU).1 (not_isSome_act ρ'.hom hz')
    · exact hbU

/-- Lifting preserves restriction. -/
theorem lift_monotone (f : ρ ⟶ ρ') : Monotone (lift f) := by
  intro n m h
  refine ⟨Set.image_mono h.1, fun a ha j hj => ?_⟩
  by_cases hact : a ∈ actingInputs ρ ∧ ¬ (f.pre.act a).isSome
  swap
  · exact absurd (and_congr_right fun hA =>
      iff_of_true (Or.inl (not_not.1 fun hn => hact ⟨hA, hn⟩))
        (Or.inl (not_not.1 fun hn => hact ⟨hA, hn⟩))) ha
  rcases hp : f.pre.points.index a with _ | a'
  · refine absurd (and_congr_right fun _ => iff_of_false ?_ ?_) ha <;>
      rintro (h' | ⟨x, hx, -⟩) <;>
      first
        | exact hact.2 h'
        | exact nomatch hp.symm.trans hx
  have hover : ∀ U, (a ∈ inputsOver f U) ↔ a' ∈ U := fun U =>
    ⟨fun ⟨_, h'⟩ => by
      rcases h' with h' | ⟨x, hx, hU⟩
      · exact absurd h' hact.2
      · exact Option.some_injective _ (hx.symm.trans hp) ▸ hU,
    fun hU => ⟨hact.1, Or.inr ⟨a', hp, hU⟩⟩⟩
  have ha' : ¬ (a' ∈ n.inputs ↔ a' ∈ m.inputs) := fun e =>
    ha ((hover _).trans (e.trans (hover _).symm))
  have hsome : (ρ'.hom.act a').isSome := by
    by_contra hn
    exact ha' (iff_of_false (fun h' => hn (n.inputs_subset h').1)
      fun h' => hn (m.inputs_subset h').1)
  obtain ⟨i, hi, rfl⟩ := exists_reaches f hp hsome hj
  exact ⟨i, h.2 a' ha' i hi, rfl⟩

/-- Lifting along the identity changes nothing. -/
theorem lift_id (n : GlobalNode ρ) : lift (𝟙 ρ) n = n := by
  refine GlobalNode.ext (Set.ext fun a => ⟨?_, fun h => ⟨n.inputs_subset h,
    Or.inr ⟨a, rfl, h⟩⟩⟩) ?_
  · rintro ⟨-, h | ⟨x, hx, hU⟩⟩
    · exact nomatch h
    · exact Option.some_injective _ hx ▸ hU
  · exact Set.image_id _

/-- Lifting along a composite is lifting twice. -/
theorem lift_comp (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'') (n : GlobalNode ρ'') :
    lift (f ≫ g) n = lift f (lift g n) := by
  refine GlobalNode.ext (inputsOver_comp f g n.inputs_subset) ?_
  change labelMap (f ≫ g) '' n.punctured = labelMap f '' (labelMap g '' n.punctured)
  rw [Set.image_image]
  rfl

end GlobalNode

end LanglandsStatement
