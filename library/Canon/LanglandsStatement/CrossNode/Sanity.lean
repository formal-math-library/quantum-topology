import Canon.LanglandsStatement.HeckeActionOperad.Composition
import Canon.Lemmas.LanglandsStatement.CrossNodes
import Canon.Lemmas.LanglandsStatement.GlobalNodeExamples

/-!
# Tests for the nodes on the curve under nodes of a colour that acts

* For the Hecke functor the two nodes of the Hecke colour are the two bundles on the curve that the
  Hecke stack relates, and for one of several colours they are the bundles just before and just
  after its modification.
* The steps of a convolution are those on the curve: at its start neither colour has acted.
* Of two colours in a row the second is a part; the first has acted at all its nodes.
* In general every colour before the part has acted, none after it, and those of the part exactly as
  at its node; nodes are compared on the curve as in the part, and only the disc is forgotten.
* Lifting is compatible with maps of operations on both sides.
* Where two labels of a colour meet, a bundle off either is one off the common point.
-/

namespace LanglandsStatement.CrossMap.Sanity

universe w

open CategoryTheory InfinityCat HeckeActionOperad ModuleOperation
open LanglandsStatement.HeckeExamples (obj firstActs thenActs)

/-! ## One colour that acts -/

/-- A colour by itself, as a part. -/
noncomputable def colourPart (ρ : ModuleOperation.{w}) (a : Fin ρ.src.points.index.card) :
    ColourOperation.{w} :=
  ⟨ρ.src, ρ.src, 𝟙 _, a⟩

/-- A colour that acts is a part of the operation. -/
noncomputable def inColour {ρ : ModuleOperation.{w}} {a : Fin ρ.src.points.index.card}
    (ha : a ∈ actingInputs ρ) : CrossMap ρ (colourPart ρ a) where
  pre := 𝟙 _
  post := ρ.hom
  fac := by simp [colourPart]
  map_root := by
    change positionsMap ρ.hom (Fin.castAdd _ a) = some (modulePosition ρ.tgt)
    rw [positionsMap, Fin.addCases_left, if_pos ha.1]

/-- **The two nodes of a colour that acts are the bundles just before and just after its
modification**: the colours that act before it have acted at both, and it has at the second. -/
theorem mem_lift_inColour {ρ : ModuleOperation.{w}} {a : Fin ρ.src.points.index.card}
    (ha : a ∈ actingInputs ρ)
    (n : ChainNode (ColourOperation.toFactorisation.obj (colourPart ρ a)))
    (b : Fin ρ.src.points.index.card) :
    b ∈ ((inColour ha).lift n).inputs ↔ ρ.hom.before b a ∨ b = a ∧ a ∈ n.inputs := by
  have below : ∀ c, c ∈ (inColour ha).inputsBelow ↔ c = a := fun c =>
    ⟨fun ⟨_, _, h, h'⟩ => (Option.some_injective _ h).trans (Option.some_injective _ h'), by
      rintro rfl
      exact ⟨ha.2, c, rfl, rfl⟩⟩
  by_cases hb : b = a
  · subst hb
    rw [MainEquivalence.CrossNodes.mem_lift_iff_of_index _ ((below b).2 rfl) rfl]
    exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h (ρ.hom.before_irrefl b))
      fun h => h.2⟩
  · rw [MainEquivalence.CrossNodes.mem_lift_iff_forall_before _ fun h => hb ((below b).1 h)]
    exact ⟨fun h => Or.inl (h a ((below a).2 rfl)),
      fun h c hc => (below c).1 hc ▸ h.resolve_right fun h => hb h.1⟩

/-- The operation of the Hecke functor at `n + 1` points. -/
def heckeOperation (n : ℕ) : ModuleOperation.{w} :=
  ⟨heckeObject n, moduleObject (n + 1), heckeMap n⟩

/-- **The Hecke functor**: the bundles of the Hecke colour on its disc, before and after the
modification and off any of the points, are restrictions of those on the curve before and after it
and off the same points. -/
theorem lift_hecke (n : ℕ) (m : ChainNode (ColourOperation.toFactorisation.obj
      (colourPart (heckeOperation.{w} n) (0 : Fin 1)))) :
    ((inColour (ρ := heckeOperation n) (a := (0 : Fin 1)) ⟨rfl, rfl⟩).lift m).inputs = m.inputs ∧
      ((inColour (ρ := heckeOperation n) (a := (0 : Fin 1)) ⟨rfl, rfl⟩).lift m).punctured =
        m.punctured := by
  refine ⟨Set.ext fun b => (mem_lift_inColour _ m b).trans ?_, Set.image_id _⟩
  obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨fun h => h.elim False.elim fun h => h.2, fun h => Or.inr ⟨rfl, h⟩⟩

/-! ## Two colours that are convolved -/

/-- Two colours are convolved and the result acts. -/
noncomputable def convolutionActs (n m : ℕ) : ModuleOperation.{w} :=
  ⟨pairObject n m, moduleObject (n + m + 1 + 1), convolveMap n m ≫ heckeMap (n + m + 1)⟩

/-- The convolution of two colours, as a part. -/
def convolution (n m : ℕ) : ColourOperation.{w} :=
  ⟨pairObject n m, heckeObject (n + m + 1), convolveMap n m, (0 : Fin 1)⟩

/-- The convolution is a part of its action. -/
noncomputable def inConvolution (n m : ℕ) :
    CrossMap (convolutionActs.{w} n m) (convolution n m) :=
  ⟨𝟙 _, heckeMap _, Category.id_comp _, rfl⟩

/-- **The steps of a convolution are those on the curve**: the bundles of the convolution on its
disc are restrictions of those on the curve at which the same colours have acted. -/
theorem lift_inConvolution (n m : ℕ)
    (c : ChainNode (ColourOperation.toFactorisation.obj (convolution.{w} n m))) :
    ((inConvolution n m).lift c).inputs = c.inputs ∧
      ((inConvolution n m).lift c).punctured = c.punctured := by
  have below : ∀ a, a ∈ (inConvolution.{w} n m).inputsBelow := fun a =>
    ⟨isHecke_pair n m a, a, rfl, rfl⟩
  exact ⟨Set.ext fun a => MainEquivalence.CrossNodes.mem_lift_iff_of_index _ (below a) rfl,
    Set.image_id _⟩

/-- The start of the convolution, on the disc around all its points. -/
def convolutionStart : ChainNode (ColourOperation.toFactorisation.obj (convolution.{w} 0 0)) where
  support := Set.univ
  punctured := ∅
  inputs := ∅
  isHecke := rfl
  punctured_subset := Set.empty_subset _
  inputs_subset := Set.empty_subset _
  mem_of_precedes _ _ _ h := h

/-- At the start of a convolution neither of the two colours has acted. -/
theorem lift_convolutionStart : ((inConvolution.{w} 0 0).lift convolutionStart).inputs = ∅ :=
  (lift_inConvolution 0 0 _).1

/-! ## The second of two colours -/

/-- The first colour acts, then the second. -/
noncomputable def twoSteps : ModuleOperation.{w} :=
  ⟨obj 2 true 0 0, obj 0 true 0 2, firstActs ≫ thenActs⟩

/-- The second colour alone, as a part. -/
noncomputable def second : ColourOperation.{w} :=
  ⟨obj 1 true 0 2, obj 1 true 0 2, 𝟙 _, (0 : Fin 1)⟩

/-- The part inside the whole. -/
noncomputable def inSecond : CrossMap twoSteps.{w} second :=
  ⟨firstActs, thenActs, congrArg (firstActs ≫ ·) (Category.id_comp _), rfl⟩

/-- The nodes of the part: the set of inputs is arbitrary. -/
noncomputable def partNode (U : Set (Fin 1)) (p : Set (Fin 1)) :
    ChainNode (ColourOperation.toFactorisation.obj second.{w}) where
  support := Set.univ
  punctured := p
  inputs := U
  isHecke := rfl
  punctured_subset := Set.subset_univ _
  inputs_subset := fun _ _ => ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  mem_of_precedes := fun a b _ hb => Subsingleton.elim (α := Fin 1) b a ▸ hb

/-- The first colour acts before the second. -/
theorem before_second : twoSteps.{w}.hom.before (0 : Fin 2) (1 : Fin 2) :=
  ⟨⟨(isSome_compAct firstActs thenActs (0 : Fin 2)).2 (Or.inl rfl), rfl⟩,
    ⟨(isSome_compAct firstActs thenActs (1 : Fin 2)).2 (Or.inr ⟨(0 : Fin 1), rfl, rfl⟩), rfl⟩,
    Or.inr (Or.inl ⟨rfl, Bool.false_ne_true⟩)⟩

/-- The second colour lies below the part, the first does not. -/
theorem inputsBelow_eq : inSecond.{w}.inputsBelow = ({(1 : Fin 2)} : Set (Fin 2)) := by
  ext a
  constructor
  · rintro ⟨-, a', h, -⟩
    match a with
    | ⟨0, _⟩ => exact nomatch h
    | ⟨1, _⟩ => rfl
  · intro (h : a = (1 : Fin 2))
    subst h
    exact ⟨rfl, (0 : Fin 1), rfl, rfl⟩

/-- The part's label is the second label of the module. -/
theorem labelMap_eq (i : Fin 1) : inSecond.{w}.labelMap i = (1 : Fin 2) :=
  rfl

/-- The first colour has acted at every node of the part, the second when it has at the node. -/
theorem mem_lift_inSecond (n : ChainNode (ColourOperation.toFactorisation.obj second.{w})) :
    (0 : Fin 2) ∈ (inSecond.lift n).inputs ∧
      ((1 : Fin 2) ∈ (inSecond.lift n).inputs ↔ (0 : Fin 1) ∈ n.inputs) := by
  have h1 : ((1 : Fin 2) : Fin twoSteps.{w}.src.points.index.card) ∈ inSecond.{w}.inputsBelow :=
    inputsBelow_eq.{w}.symm ▸ rfl
  refine ⟨Or.inr ⟨fun h => ?_, _, h1, before_second⟩,
    MainEquivalence.CrossNodes.mem_lift_iff_of_index _ h1 rfl⟩
  exact absurd (inputsBelow_eq.{w}.subset h) fun e => nomatch congrArg Fin.val e

/-- Under the node before the modification of the part only the first one has been made. -/
theorem lift_before :
    (inSecond.{w}.lift (partNode ∅ ∅)).inputs = ({(0 : Fin 2)} : Set (Fin 2)) := by
  ext a
  match a with
  | ⟨0, _⟩ => exact iff_of_true (mem_lift_inSecond _).1 rfl
  | ⟨1, _⟩ =>
    exact iff_of_false (fun h => Set.notMem_empty (0 : Fin 1) ((mem_lift_inSecond _).2.1 h))
      fun e => nomatch congrArg Fin.val e

/-- Under the node after it both have been made. -/
theorem lift_after :
    (inSecond.{w}.lift (partNode Set.univ ∅)).inputs = (Set.univ : Set (Fin 2)) := by
  ext a
  match a with
  | ⟨0, _⟩ => exact iff_of_true (mem_lift_inSecond _).1 trivial
  | ⟨1, _⟩ => exact iff_of_true ((mem_lift_inSecond _).2.2 trivial) trivial

/-- Puncturing the label of the part punctures the second label of the module only. -/
theorem lift_punctured :
    (inSecond.{w}.lift (partNode ∅ Set.univ)).punctured = ({(1 : Fin 2)} : Set (Fin 2)) := by
  ext j
  exact ⟨fun ⟨i, _, e⟩ => e.symm.trans (labelMap_eq i),
    fun h => ⟨(0 : Fin 1), trivial, h.symm⟩⟩

/-- A bundle on the whole disc of the part is the restriction of one on the whole curve. -/
theorem lift_unpunctured (U : Set (Fin 1)) :
    (inSecond.{w}.lift (partNode U ∅)).punctured = (∅ : Set (Fin 2)) :=
  Set.image_empty _

/-- Where nothing is punctured the two nodes of the part give bundles that are not compared. -/
theorem lift_not_le :
    ¬ inSecond.{w}.lift (partNode ∅ ∅) ≤ inSecond.{w}.lift (partNode Set.univ ∅) := by
  intro h
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1
    (twoSteps.{w}.hom.acting_of_before _ _ before_second).2.1
  have := h.2 (1 : Fin 2) (fun e => ?_) _ ⟨l, hl, (0 : Fin 1), rfl⟩
  · exact this.elim fun _ hi => hi.1.elim
  · have h1 := e.2 (lift_after.{w}.symm ▸ trivial)
    rw [lift_before] at h1
    exact nomatch congrArg Fin.val (h1 : (1 : Fin 2) = 0)

/-- The bundle before both modifications restricts to none of the part. -/
theorem exists_forall_lift_ne : ∃ m : GlobalNode twoSteps.{w}, ∀ n, inSecond.lift n ≠ m :=
  ⟨⟨∅, ∅, Set.empty_subset _, fun _ _ _ h => h⟩, fun n h =>
    Set.notMem_empty (0 : Fin 2)
      ((Set.ext_iff.1 (congrArg GlobalNode.inputs h) (0 : Fin 2)).1 (mem_lift_inSecond n).1)⟩

/-! ## In general -/

section General

variable {ρ ρ' : ModuleOperation.{w}} {τ τ' : ColourOperation.{w}} (f : CrossMap ρ τ)

/-- **A colour of the part** has acted on the curve exactly when it has at the node of the part. -/
theorem mem_lift_iff_of_index (n : ChainNode (ColourOperation.toFactorisation.obj τ))
    {a : Fin ρ.src.points.index.card} {a' : Fin τ.src.points.index.card}
    (ha : a ∈ f.inputsBelow) (h : f.pre.points.index a = some a') :
    a ∈ (f.lift n).inputs ↔ a' ∈ n.inputs :=
  MainEquivalence.CrossNodes.mem_lift_iff_of_index f ha h

/-- **Another colour** has acted exactly when it acts before all those of the part. -/
theorem mem_lift_iff_forall_before (n : ChainNode (ColourOperation.toFactorisation.obj τ))
    {a : Fin ρ.src.points.index.card} (ha : a ∉ f.inputsBelow) :
    a ∈ (f.lift n).inputs ↔ ∀ c ∈ f.inputsBelow, ρ.hom.before a c :=
  MainEquivalence.CrossNodes.mem_lift_iff_forall_before f ha

/-- A colour that acts after one of the part, and is none of them, has not acted. -/
theorem notMem_lift_of_before (n : ChainNode (ColourOperation.toFactorisation.obj τ))
    {a c : Fin ρ.src.points.index.card} (ha : a ∉ f.inputsBelow) (hc : c ∈ f.inputsBelow)
    (h : ρ.hom.before c a) : a ∉ (f.lift n).inputs := fun hn =>
  ρ.hom.before_irrefl a (ρ.hom.before_trans a c a ((mem_lift_iff_forall_before f n ha).1 hn c hc) h)

/-- **Only the disc is forgotten**: the node on the curve determines which modifications of the
part are made and which points are punctured. -/
theorem lift_eq_lift_iff (n n' : ChainNode (ColourOperation.toFactorisation.obj τ)) :
    f.lift n = f.lift n' ↔
      n.inputs = n'.inputs ∧ f.labelMap '' n.punctured = f.labelMap '' n'.punctured :=
  MainEquivalence.CrossNodes.lift_eq_lift_iff f

/-- **Bundles of the part are compared as those on the curve are**, on smaller discs that are not
empty, if no two labels of the part meet in the module. -/
theorem lift_le_lift_iff (hl : Function.Injective f.labelMap)
    {n n' : ChainNode (ColourOperation.toFactorisation.obj τ)} (hs : n'.support ⊆ n.support)
    (hn : n'.support.Nonempty) : f.lift n ≤ f.lift n' ↔ n ≤ n' :=
  MainEquivalence.CrossNodes.lift_le_lift_iff f hl hs hn

/-- A part of a part of an operation on the curve: the nodes are lifted twice. -/
theorem lift_precomp (g : ρ' ⟶ ρ) (n : ChainNode (ColourOperation.toFactorisation.obj τ)) :
    (f.precomp g).lift n = (f.lift n).lift g :=
  f.lift_precomp g n

/-- A part of the part: the nodes are first lifted to the part. -/
theorem lift_postcomp (h : τ ⟶ τ') (n : ChainNode (ColourOperation.toFactorisation.obj τ')) :
    (f.postcomp h).lift n = f.lift (n.lift (ColourOperation.toFactorisation.map h)) :=
  f.lift_postcomp h n

end General

/-! ## Labels that meet -/

/-- A colour with two labels acts at one point. -/
noncomputable def meetingActs : ModuleOperation.{w} :=
  ⟨heckeObject 1, moduleObject 1, heckeMap 1 ≫ moduleDiagonal (m := 0) fun _ => 0⟩

/-- Its two labels, as those of a part. -/
noncomputable def inMeeting : CrossMap meetingActs.{w} (colourPart (heckeOperation 1) (0 : Fin 1)) :=
  ⟨𝟙 _, heckeMap 1 ≫ moduleDiagonal (m := 0) fun _ => 0,
    (Category.id_comp _).trans (Category.id_comp _), rfl⟩

/-- **On the diagonal** a bundle off either of the two points is one off the common point. -/
theorem lift_meeting (n : ChainNode (ColourOperation.toFactorisation.obj
      (colourPart (heckeOperation.{w} 1) (0 : Fin 1)))) (h : n.punctured.Nonempty) :
    (inMeeting.lift n).punctured = Set.univ :=
  Set.eq_univ_of_forall fun j => h.imp fun _ hi => ⟨hi, Subsingleton.elim (α := Fin 1) _ j⟩

end LanglandsStatement.CrossMap.Sanity
