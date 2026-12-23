import Canon.AlgebraicTopology.ModelCategory.TopCat.Cofibration
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Module.PUnit

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TopCat unitInterval Opposite

namespace TopCat.Sanity

/-- Attaching the single cell `g i` along `a` (a pushout square) is a one-step relative cell
complex. -/
noncomputable def oneCell {C : Type*} [Category C] {α : Type*} {A B : α → C}
    (g : (i : α) → A i ⟶ B i) {X Y : C} {f : X ⟶ Y} (i : α) {a : A i ⟶ X} {b : B i ⟶ Y}
    (sq : IsPushout a (g i) f b) : RelativeCellComplex.{0} (fun (_ : Fin 2) => g) f :=
  have hf : (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms g)).pushouts f :=
    ⟨_, _, _, _, _, MorphismProperty.le_coproducts _ _ (MorphismProperty.ofHoms.mk i), sq⟩
  let t := MorphismProperty.TransfiniteCompositionOfShape.ofMem _ hf
  { toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape
    attachCells := fun j hj => ((nonempty_attachCells_iff _ _).mpr (t.map_mem j hj)).some }

/-- An identity is a relative cell complex with no cells. -/
def noCells {C : Type*} [Category C] {α : Type*} {A B : α → C} (g : (i : α) → A i ⟶ B i)
    (X : C) : RelativeCellComplex.{0} (fun (_ : Fin 1) => g) (𝟙 X) where
  toTransfiniteCompositionOfShape :=
    (MorphismProperty.TransfiniteCompositionOfShape.id (W := ⊤) X).toTransfiniteCompositionOfShape
  attachCells j hj := (hj fun b _ => (Subsingleton.elim b j).le).elim

/-- Characterisation (easiest instance): attaching one `n`-cell along any map is a cofibration.
For `n = 0` and `X = ∅` this is `∅ ⟶ D⁰`. -/
theorem cellCofibrations_of_isPushout {X Y : TopCat.{0}} {f : X ⟶ Y} (n : ℕ)
    {a : ∂𝔻 n ⟶ X} {b : 𝔻 n ⟶ Y} (sq : IsPushout a (diskBoundaryInclusion n) f b) :
    TopCat.cellCofibrations f :=
  MorphismProperty.le_retracts _ _ ⟨Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨oneCell (fun n : ℕ => diskBoundaryInclusion.{0} n) n sq⟩⟩

/-- The map from the indiscrete space on `Z` to the point. -/
def trivialToPt (Z : Type) : TopCat.trivial.obj Z ⟶ TopCat.of PUnit :=
  TopCat.ofHom (X := TopCat.trivial.obj Z) (Y := PUnit) ⟨fun _ => PUnit.unit, continuous_const⟩

/-- The map from the indiscrete space on a nonempty `Z` to the point lifts against every
boundary inclusion `∂Dⁿ ⟶ Dⁿ`. -/
lemma rlp_trivialToPt (Z : Type) [Nonempty Z] :
    (MorphismProperty.ofHoms fun n : ℕ => diskBoundaryInclusion.{0} n).rlp (trivialToPt Z) := by
  rintro _ _ _ ⟨n⟩
  have hi : Function.Injective (diskBoundaryInclusion.{0} n) :=
    (TopCat.mono_iff_injective _).1 inferInstance
  exact ⟨fun {top _} _ => ⟨⟨{
    l := TopCat.ofHom (Y := TopCat.trivial.obj Z) ⟨Function.extend
      (diskBoundaryInclusion.{0} n) top (fun _ => Classical.arbitrary Z), continuous_top⟩
    fac_left := TopCat.ext fun x =>
      hi.extend_apply (ConcreteCategory.hom top) (fun _ => Classical.arbitrary Z) x
    fac_right := TopCat.ext fun _ => rfl }⟩⟩⟩

/-- Non-instance: every cofibration of spaces is injective, so e.g. the fold map `∗ ⊔ ∗ ⟶ ∗` is
not a cofibration. -/
theorem injective_of_cellCofibrations {X Y : TopCat.{0}} {f : X ⟶ Y}
    (hf : TopCat.cellCofibrations f) : Function.Injective f := by
  have key : TopCat.cellCofibrations.{0} ≤
      (MorphismProperty.ofHoms fun n : ℕ => diskBoundaryInclusion.{0} n).rlp.llp := by
    refine MorphismProperty.retracts_le_iff.2 ?_
    rintro _ _ f ⟨J, _, _, _, _, ⟨c⟩⟩
    exact MorphismProperty.transfiniteCompositionsOfShape_le _ J _
      (MorphismProperty.TransfiniteCompositionOfShape.mem _
        ((RelativeCellComplex.transfiniteCompositionOfShape _ c).ofLE
          (MorphismProperty.pushouts_le_iff.2 (MorphismProperty.coproducts_le_llp_rlp _))))
  rcases isEmpty_or_nonempty X with hX | hX
  · exact fun x => isEmptyElim x
  · let u : X ⟶ TopCat.trivial.obj X :=
      TopCat.ofHom (Y := TopCat.trivial.obj X) ⟨id, continuous_top⟩
    have := key _ hf (trivialToPt X) (rlp_trivialToPt X)
    have sq : CommSq u f (trivialToPt X)
        (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩) := ⟨TopCat.ext fun _ => rfl⟩
    intro x y h
    have h1 : sq.lift (f x) = sq.lift (f y) := by rw [h]
    exact (ConcreteCategory.congr_hom sq.fac_left x).symm.trans
      (h1.trans (ConcreteCategory.congr_hom sq.fac_left y))

end TopCat.Sanity

namespace Action.Sanity

variable {G : Type} [Group G]

/-- Degenerate case: every `G`-map out of the empty `G`-space is a `G`-cofibration. -/
theorem isHCofibration_of_isEmpty {A X : Action TopCat.{0} G} (i : A ⟶ X) [IsEmpty A.V] :
    Action.IsHCofibration i := fun _ φ _ _ _ =>
  ⟨⟨fun p => φ.hom.hom p.1, φ.hom.hom.continuous.comp continuous_fst⟩,
    fun g x _ => ConcreteCategory.congr_hom (φ.comm g) x, fun _ => rfl, fun a => isEmptyElim a⟩

/-- Degenerate case: identities are `G`-cofibrations (the extension is `H` itself, which is
equivariant because `H` is). -/
theorem isHCofibration_id (X : Action TopCat.{0} G) : Action.IsHCofibration (𝟙 X) :=
  fun _ _ H hH h0 => ⟨H, hH, h0, fun _ _ => rfl⟩

/-- The homotopy `Bool × I → I`, constant `0` on `false` and the identity path on `true`. -/
def splitPath : C(Bool × I, I) :=
  ⟨fun p => bif p.1 then p.2 else 0, continuous_prod_of_discrete_left.2 fun a => by
    cases a
    · exact continuous_const
    · exact continuous_id⟩

/-- The fold map `∗ ⊔ ∗ ⟶ ∗` of `G`-spaces with trivial action. -/
def fold : Action.trivial G (TopCat.of Bool) ⟶ Action.trivial G (TopCat.of PUnit) where
  hom := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  comm _ := TopCat.ext fun _ => rfl

/-- Non-instance: the fold map `∗ ⊔ ∗ ⟶ ∗` is not a `G`-cofibration. The homotopy `splitPath`
starts at `0` on both points and cannot be extended over the single point of the target. -/
theorem not_isHCofibration_fold : ¬ Action.IsHCofibration (fold (G := G)) := by
  intro h
  obtain ⟨H', -, -, hH'⟩ := h (Action.trivial G (TopCat.of I))
    { hom := TopCat.ofHom (ContinuousMap.const _ 0), comm := fun _ => TopCat.ext fun _ => rfl }
    splitPath (fun _ _ _ => rfl) (fun a => by cases a <;> rfl)
  have h2 : (1 : I) = 0 := (hH' true 1).symm.trans (hH' false 1)
  exact one_ne_zero (congrArg Subtype.val h2)

/-- A `G`-space on a type with an action by homeomorphisms. -/
def ofContinuousSMul (T : Type) [TopologicalSpace T] [MulAction G T]
    (hT : ∀ g : G, Continuous fun t : T => g • t) : Action TopCat.{0} G where
  V := TopCat.of T
  ρ :=
    { toFun g := TopCat.ofHom ⟨fun t => g • t, hT g⟩
      map_one' := TopCat.ext fun t => one_smul G t
      map_mul' g h := TopCat.ext fun t => mul_smul g h t }

/-- `A = {a, b}`, indiscrete (the subspace topology from `HEPX`). -/
def HEPA := Bool

instance : MulAction (Equiv.Perm Bool) HEPA := inferInstanceAs (MulAction _ Bool)

instance : TopologicalSpace HEPA := ⊤

/-- `X = {a, b, x}` (`some false`, `some true`, `none`), with open sets `∅`, `{a, b}`, `X`. -/
def HEPX := Option Bool

instance : MulAction (Equiv.Perm Bool) HEPX := inferInstanceAs (MulAction _ (Option Bool))

/-- The points `a`, `b` of `HEPX`. -/
def HEPX.cell (c : HEPA) : HEPX := (some c : Option Bool)

/-- The point `x` of `HEPX`. -/
def HEPX.x : HEPX := (none : Option Bool)

/-- `{a, b}`, the one nontrivial open set of `HEPX`, pulled back from the Sierpiński space. -/
def HEPX.IsCell (p : HEPX) : Prop := (p : Option Bool) ≠ none

instance : TopologicalSpace HEPX := TopologicalSpace.induced HEPX.IsCell inferInstance

/-- The test space `X × 0 ∪ A × I`, as a subspace of `X × I`. -/
def HEPY := {p : HEPX × I // p.1.IsCell ∨ p.2 = 0}

instance : TopologicalSpace HEPY := instTopologicalSpaceSubtype

instance : MulAction (Equiv.Perm Bool) HEPY where
  smul g p := ⟨(g • p.1.1, p.1.2), by
    rcases p with ⟨⟨p, t⟩, h⟩
    change Option Bool at p
    cases p
    · exact h
    · exact Or.inl (Option.some_ne_none _)⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul _ p.1.1) rfl)
  mul_smul g h p := Subtype.ext (Prod.ext (mul_smul g h p.1.1) rfl)

/-- The swap acts on `HEPX` by homeomorphisms. -/
lemma continuous_smul_HEPX (g : Equiv.Perm Bool) : Continuous fun p : HEPX => g • p :=
  continuous_induced_rng.2 <| (continuous_induced_dom (f := HEPX.IsCell)).congr fun p => by
    change Option Bool at p
    cases p
    · rfl
    · exact propext ⟨fun _ => Option.some_ne_none _, fun _ => Option.some_ne_none _⟩

/-- The inclusion `A ⟶ X` is continuous. -/
lemma continuous_cell : Continuous (HEPX.cell : HEPA → HEPX) :=
  continuous_induced_rng.2 <| (continuous_const (y := True)).congr fun _ =>
    propext ⟨fun _ => Option.some_ne_none _, fun _ => True.intro⟩

/-- The `ℤ/2`-pair `A = {a, b} ⊆ X = {a, b, x}`, `a ↔ b`. -/
def hepPair : ofContinuousSMul (G := Equiv.Perm Bool) HEPA (fun _ => continuous_top) ⟶
    ofContinuousSMul HEPX continuous_smul_HEPX where
  hom := TopCat.ofHom ⟨HEPX.cell, continuous_cell⟩
  comm _ := TopCat.ext fun _ => rfl

/-- `x` lies in the closure of `a` and of `b`. -/
lemma cell_specializes (c : HEPA) : HEPX.cell c ⤳ HEPX.x := by
  rw [← (Topology.IsInducing.induced HEPX.IsCell).specializes_iff]
  have : HEPX.x.IsCell = False := propext ⟨fun h => h rfl, False.elim⟩
  rw [this, Specializes, nhds_false]
  exact le_top

/-- The only point of `HEPY` fixed by the swap is `(x, 0)`. -/
lemma eq_zero_of_swap_smul_eq (y : HEPY) (hy : Equiv.swap false true • y = y) : y.1.2 = 0 := by
  rcases y with ⟨⟨p, t⟩, hp⟩
  change Option Bool at p
  cases p with
  | none => exact hp.resolve_left (not_not.2 rfl)
  | some c =>
    have := Option.some_injective _
      (congrArg (fun y : HEPY => (y.1.1 : Option Bool)) hy :
        some (Equiv.swap false true • c) = some c)
    cases c <;> exact absurd this (by decide)

/-- Non-instance separating the `G`-HEP from the HEP with a non-equivariant extension: for
`ℤ/2 = Perm Bool` swapping `a ↔ b` and fixing `x`, the pair `{a, b} ⊆ {a, b, x}` (open sets `∅`,
`{a, b}`, `X`) is not a `G`-cofibration. Test against `Y = X × 0 ∪ A × I ⊆ X × I`: an equivariant
extension sends `(x, 1)` to the only fixed point `(x, 0)`, but `(a, 1)` specialises to `(x, 1)`,
so `1 ⤳ 0` in `I`. (The non-equivariant extension `(x, t) ↦ (a, t)`, `t > 0`, exists.) -/
theorem not_isHCofibration_hepPair : ¬ Action.IsHCofibration hepPair := by
  intro h
  have hY : ∀ g : Equiv.Perm Bool, Continuous fun y : HEPY => g • y := fun g =>
    (((continuous_smul_HEPX g).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  let Y := ofContinuousSMul (G := Equiv.Perm Bool) HEPY hY
  let φ : ofContinuousSMul HEPX continuous_smul_HEPX ⟶ Y :=
    { hom := TopCat.ofHom ⟨fun p => ⟨(p, 0), Or.inr rfl⟩,
        (continuous_id.prodMk continuous_const).subtype_mk _⟩
      comm := fun _ => TopCat.ext fun _ => rfl }
  let H : C(HEPA × I, HEPY) :=
    ⟨fun p => ⟨(HEPX.cell p.1, p.2), Or.inl (Option.some_ne_none _)⟩,
      ((continuous_cell.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩
  obtain ⟨H', hH', -, hext⟩ := h Y φ H (fun _ _ _ => rfl) (fun _ => rfl)
  have h0 : (H' (HEPX.x, 1) : HEPY).1.2 = 0 :=
    eq_zero_of_swap_smul_eq _ (hH' (Equiv.swap false true) HEPX.x 1).symm
  have hsp : (H' (HEPX.cell false, 1) : HEPY).1.2 ⤳ (H' (HEPX.x, 1) : HEPY).1.2 :=
    (((cell_specializes false).prod (specializes_refl (1 : I))).map H'.continuous).map
      (continuous_snd.comp continuous_subtype_val)
  have h1 : (H' (HEPX.cell false, 1) : HEPY).1.2 = 1 :=
    congrArg (fun y : HEPY => y.1.2) (hext false 1)
  rw [h0, h1] at hsp
  exact one_ne_zero hsp.eq

/-- The inclusion `∗ ⟶ X` of the basepoint of a based `G`-space. -/
def basepointIncl (X : Under (𝟙_ (Action TopCat.{0} G))) :
    Under.mk (𝟙 (𝟙_ (Action TopCat.{0} G))) ⟶ X :=
  Under.homMk X.hom (Category.id_comp _)

/-- Degenerate case: the basepoint inclusion `∗ ⟶ X` of any based `G`-space is a based
`G`-cofibration, since based homotopies of `∗` are constant. (This fails for the unbased HEP
when `X` is not well-pointed.) -/
theorem isBasedHCofibration_basepointIncl (X : Under (𝟙_ (Action TopCat.{0} G))) :
    Action.IsBasedHCofibration (basepointIncl X) := fun _ φ _ _ hb _ =>
  ⟨⟨fun p => φ.right.hom.hom p.1, φ.right.hom.hom.continuous.comp continuous_fst⟩,
    fun g x _ => ConcreteCategory.congr_hom (φ.right.comm g) x, fun _ => rfl,
    fun a t => (congrArg (fun k => k.hom.hom a) (Under.w φ)).trans (hb a t).symm⟩

/-- Agreement: a based `G`-map whose underlying `G`-map is a `G`-cofibration is a based
`G`-cofibration. -/
theorem isBasedHCofibration_of_isHCofibration {A X : Under (𝟙_ (Action TopCat.{0} G))}
    (i : A ⟶ X) (hi : Action.IsHCofibration i.right) : Action.IsBasedHCofibration i :=
  fun Y φ H hH _ h0 => hi Y.right φ.right H hH h0

/-- Characterisation (easiest instance): attaching one free cell `G × ∂Dⁿ ⟶ G × Dⁿ` to a based
`G`-space is a free `G`-cofibration. -/
theorem basedFreeCofibrations_of_isPushout {X Y : Under (𝟙_ (Action TopCat.{0} G))} (f : X ⟶ Y)
    (n : ℕ) {a : _root_.Action.copower (G := G) G (∂𝔻 n) ⟶ X.right}
    {b : _root_.Action.copower (G := G) G (𝔻 n) ⟶ Y.right}
    (sq : IsPushout a (_root_.Action.copowerMap G (diskBoundaryInclusion n)) f.right b) :
    Action.basedFreeCofibrations f :=
  MorphismProperty.le_retracts _ _ ⟨Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨TopCat.Sanity.oneCell
      (fun n : ℕ => _root_.Action.copowerMap G (diskBoundaryInclusion.{0} n)) n sq⟩⟩

/-- Degenerate case: identities of based `G`-spaces are free `G`-cofibrations (no cells). -/
theorem basedFreeCofibrations_id (X : Under (𝟙_ (Action TopCat.{0} G))) :
    Action.basedFreeCofibrations (𝟙 X) :=
  MorphismProperty.le_retracts _ _ ⟨Fin 1, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨TopCat.Sanity.noCells
      (fun n : ℕ => _root_.Action.copowerMap G (diskBoundaryInclusion.{0} n)) X.right⟩⟩

variable (G) in
/-- `S⁰ = {false, true}` based at `false`, with trivial `G`-action. -/
def sZero : Under (𝟙_ (Action TopCat.{0} G)) :=
  Under.mk (Y := Action.trivial G (TopCat.of Bool))
    { hom := TopCat.ofHom (ContinuousMap.const _ false), comm := fun _ => TopCat.ext fun _ => rfl }

/-- `{∗, a, b}` (`none`, `some false`, `some true`), discrete. -/
def FoldSrc := Option Bool

instance : TopologicalSpace FoldSrc := ⊥

instance : DiscreteTopology FoldSrc := ⟨rfl⟩

variable (G) in
/-- `{∗, a, b}` based at `∗`, discrete, with trivial `G`-action. -/
def threePt : Under (𝟙_ (Action TopCat.{0} G)) :=
  Under.mk (Y := Action.trivial G (TopCat.of FoldSrc))
    { hom := TopCat.ofHom (ContinuousMap.const _ (none : Option Bool))
      comm := fun _ => TopCat.ext fun _ => rfl }

/-- The based fold `{∗, a, b} ⟶ {∗, c} = S⁰` (`∗ ↦ ∗`, `a, b ↦ c`), trivial action. -/
def basedFold : threePt G ⟶ sZero G :=
  Under.homMk
    { hom := TopCat.ofHom ⟨fun p : FoldSrc => (p : Option Bool).isSome,
        continuous_of_discreteTopology⟩
      comm := fun _ => TopCat.ext fun _ => rfl }
    (Action.Hom.ext (TopCat.ext fun _ => rfl))

variable (G) in
/-- `I` based at `0`, with trivial `G`-action. -/
def intervalAtZero : Under (𝟙_ (Action TopCat.{0} G)) :=
  Under.mk (Y := Action.trivial G (TopCat.of I))
    { hom := TopCat.ofHom (ContinuousMap.const _ 0), comm := fun _ => TopCat.ext fun _ => rfl }

/-- Non-instance: the based fold `{∗, a, b} ⟶ {∗, c}` (trivial action) is not a based
`G`-cofibration. Test against `I` based at `0`, `φ` constant `0`, and the based homotopy
`H(∗, t) = H(a, t) = 0`, `H(b, t) = t`: an extension would give `H'(c, 1) = 0` and `= 1`. -/
theorem not_isBasedHCofibration_basedFold : ¬ Action.IsBasedHCofibration (basedFold (G := G)) := by
  intro h
  let φ : sZero G ⟶ intervalAtZero G := Under.homMk
    { hom := TopCat.ofHom (ContinuousMap.const _ 0), comm := fun _ => TopCat.ext fun _ => rfl }
    (Action.Hom.ext (TopCat.ext fun _ => rfl))
  let H : C(FoldSrc × I, I) :=
    ⟨fun p => splitPath ((p.1 : Option Bool).getD false, p.2),
      splitPath.continuous.comp (((continuous_of_discreteTopology (α := FoldSrc)
        (f := fun a : FoldSrc => (a : Option Bool).getD false)).comp continuous_fst).prodMk
          continuous_snd)⟩
  obtain ⟨H', -, -, hH'⟩ := h (intervalAtZero G) φ H (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun a => by
      change splitPath ((a : Option Bool).getD false, 0) = 0
      cases (a : Option Bool).getD false <;> rfl)
  have h2 : (1 : I) = 0 := (hH' (some true : Option Bool) 1).symm.trans
    (hH' (some false : Option Bool) 1)
  exact one_ne_zero (congrArg Subtype.val h2)

variable (G) in
/-- `{∗} ⊔ G` (`Option G`), topologised so that each fibre of `Option.isSome` is indiscrete. -/
def LiftE := Option G

instance : MulAction G (LiftE G) := inferInstanceAs (MulAction G (Option G))

/-- The projection `{∗} ⊔ G → S⁰`. -/
def LiftE.proj (e : LiftE G) : Bool := (e : Option G).isSome

instance : TopologicalSpace (LiftE G) := TopologicalSpace.induced LiftE.proj inferInstance

/-- `G` preserves the fibres of the projection. -/
lemma LiftE.proj_smul (g : G) (e : LiftE G) : LiftE.proj (g • e) = LiftE.proj e := by
  change Option G at e
  cases e <;> rfl

omit [Group G] in
/-- The projection is continuous. -/
lemma LiftE.continuous_proj : Continuous (LiftE.proj (G := G)) := continuous_induced_dom

/-- `G` acts on `{∗} ⊔ G` by homeomorphisms. -/
lemma continuous_smul_liftE (g : G) : Continuous fun e : LiftE G => g • e :=
  continuous_induced_rng.2 <| LiftE.continuous_proj.congr fun e => (LiftE.proj_smul g e).symm

/-- The projection `{∗} ⊔ G ⟶ S⁰`. -/
def liftP :
    ofContinuousSMul (LiftE G) continuous_smul_liftE ⟶ Action.trivial G (TopCat.of Bool) where
  hom := TopCat.ofHom ⟨LiftE.proj, LiftE.continuous_proj⟩
  comm g := TopCat.ext fun e => LiftE.proj_smul g e

/-- The copy of `X` indexed by `g` in `G ⊗ X` is `g` applied to the copy indexed by `1`. -/
lemma ι_one_comp_ρ (X : TopCat.{0}) (g : G) :
    Sigma.ι (fun _ : G => X) 1 ≫ (Action.copower (G := G) G X).ρ g =
      Sigma.ι (fun _ : G => X) g := by
  change Sigma.ι _ 1 ≫ Limits.Sigma.desc (fun s => Sigma.ι (fun _ : G => X) (g * s)) = _
  rw [Sigma.ι_desc, mul_one]

/-- The section `S⁰ → {∗} ⊔ G`, `true ↦ 1`. -/
def LiftE.sec (b : Bool) : LiftE G := (bif b then some 1 else none : Option G)

lemma LiftE.proj_sec (b : Bool) : LiftE.proj (LiftE.sec (G := G) b) = b := by
  cases b <;> rfl

/-- `{∗} ⊔ G ⟶ S⁰` lifts against the free cells `G × ∂Dⁿ ⟶ G × Dⁿ`: a lift on the copy `1 × Dⁿ`
exists since the fibres are indiscrete, and it extends uniquely to a `G`-map. -/
lemma rlp_liftP : (MorphismProperty.ofHoms fun n : ℕ =>
    Action.copowerMap G (diskBoundaryInclusion.{0} n)).rlp (liftP (G := G)) := by
  rintro _ _ _ ⟨n⟩
  have hi : Function.Injective (diskBoundaryInclusion.{0} n) :=
    (TopCat.mono_iff_injective _).1 inferInstance
  refine ⟨fun {u v} sq => ?_⟩
  have hw := congrArg Action.Hom.hom sq.w
  simp only [Action.comp_hom] at hw
  let a₀ := Sigma.ι (fun _ : G => ∂𝔻 n) 1 ≫ u.hom
  let b₀ := Sigma.ι (fun _ : G => 𝔻 n) 1 ≫ v.hom
  let e : 𝔻 n → LiftE G := Function.extend (diskBoundaryInclusion.{0} n) (fun d => a₀ d)
    (fun d => LiftE.sec (b₀ d))
  have he : ∀ d, LiftE.proj (e d) = b₀ d := by
    intro d
    by_cases hd : ∃ d', diskBoundaryInclusion.{0} n d' = d
    · obtain ⟨d', rfl⟩ := hd
      have h1 : e (diskBoundaryInclusion.{0} n d') = a₀ d' := hi.extend_apply _ _ d'
      rw [h1]
      have h2 : Sigma.ι (fun _ : G => ∂𝔻 n) 1 ≫
          (Action.copowerMap (G := G) G (diskBoundaryInclusion n)).hom =
            diskBoundaryInclusion n ≫ Sigma.ι (fun _ : G => 𝔻 n) 1 :=
        Sigma.ι_map (fun _ : G => diskBoundaryInclusion.{0} n) (1 : G)
      exact (ConcreteCategory.congr_hom (Sigma.ι (fun _ : G => ∂𝔻 n) 1 ≫= hw) d').trans
        (ConcreteCategory.congr_hom (h2 =≫ v.hom) d')
    · have h1 : e d = LiftE.sec (b₀ d) := Function.extend_apply' _ _ _ hd
      rw [h1]
      exact LiftE.proj_sec _
  let e' : 𝔻 n ⟶ TopCat.of (LiftE G) := TopCat.ofHom ⟨e, continuous_induced_rng.2 <|
    (b₀.hom.continuous).congr fun d => (he d).symm⟩
  let E := ofContinuousSMul (G := G) (LiftE G) continuous_smul_liftE
  let l : Action.copower (G := G) G (𝔻 n) ⟶ E :=
    { hom := Sigma.desc fun g => e' ≫ E.ρ g
      comm := fun h => Sigma.hom_ext _ _ fun g => by
        change Sigma.ι _ g ≫ Limits.Sigma.desc (fun s => Sigma.ι (fun _ : G => 𝔻 n) (h * s)) ≫
          _ = _
        rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
        exact TopCat.ext fun d => (mul_smul h g (e d)).trans (congrArg (TopCat.Hom.hom (E.ρ h))
          (ConcreteCategory.congr_hom (Sigma.ι_desc (fun g => e' ≫ E.ρ g) g) d)).symm }
  have hl : ∀ (g : G) (d : 𝔻 n), l.hom (Sigma.ι (fun _ : G => 𝔻 n) g d) =
      TopCat.Hom.hom (E.ρ g) (e d) :=
    fun g d => ConcreteCategory.congr_hom (Sigma.ι_desc (fun g => e' ≫ E.ρ g) g) d
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine Action.Hom.ext (Sigma.hom_ext _ _ fun g => TopCat.ext fun d' => ?_)
    have h2 := ConcreteCategory.congr_hom
      (Sigma.ι_map (fun _ : G => diskBoundaryInclusion.{0} n) g =≫ l.hom) d'
    have hu : u.hom (Sigma.ι (fun _ : G => ∂𝔻 n) g d') = TopCat.Hom.hom (E.ρ g) (a₀ d') :=
      (ConcreteCategory.congr_hom (ι_one_comp_ρ (∂𝔻 n) g =≫ u.hom) d').symm.trans
        (ConcreteCategory.congr_hom (u.comm g) _)
    exact h2.trans ((hl g _).trans
      ((congrArg (TopCat.Hom.hom (E.ρ g)) (hi.extend_apply _ _ d')).trans hu.symm))
  · refine Action.Hom.ext (Sigma.hom_ext _ _ fun g => TopCat.ext fun d => ?_)
    have hv : v.hom (Sigma.ι (fun _ : G => 𝔻 n) g d) = b₀ d :=
      (ConcreteCategory.congr_hom (ι_one_comp_ρ (𝔻 n) g =≫ v.hom) d).symm.trans
        (ConcreteCategory.congr_hom (v.comm g) _)
    exact (congrArg LiftE.proj (hl g d)).trans
      ((LiftE.proj_smul g (e d)).trans ((he d).trans hv.symm))

/-- `G` acts freely on `G ⊆ {∗} ⊔ G`. -/
lemma LiftE.eq_one_of_smul_eq (g : G) (y : LiftE G) (hy : LiftE.proj y = true) (h : y = g • y) :
    g = 1 := by
  change Option G at y
  cases y with
  | none => exact absurd hy Bool.false_ne_true
  | some k => exact mul_right_cancel ((Option.some_injective _ h).symm.trans (one_mul k).symm)

/-- Non-instance: for `G` nontrivial, the basepoint inclusion `∗ ⟶ S⁰` (trivial action) is not a
free `G`-cofibration. Free `G`-cofibrations lift against `{∗} ⊔ G ⟶ S⁰` (`rlp_liftP`), and a lift
`S⁰ ⟶ {∗} ⊔ G` would send the `G`-fixed point `true` to a `G`-fixed point of `G`. -/
theorem not_basedFreeCofibrations_sZero (g : G) (hg : g ≠ 1) :
    ¬ Action.basedFreeCofibrations (basepointIncl (sZero G)) := by
  rintro ⟨Z, W, f', r, J, _, _, _, _, ⟨c⟩⟩
  have hllp : (MorphismProperty.ofHoms fun n : ℕ =>
      Action.copowerMap G (diskBoundaryInclusion.{0} n)).rlp.llp
        ((Under.forget _).map (basepointIncl (sZero G))) :=
    MorphismProperty.of_retract (r.map (Under.forget _))
      (MorphismProperty.transfiniteCompositionsOfShape_le _ J _
        (MorphismProperty.TransfiniteCompositionOfShape.mem _
          ((RelativeCellComplex.transfiniteCompositionOfShape _ c).ofLE
            (MorphismProperty.pushouts_le_iff.2 (MorphismProperty.coproducts_le_llp_rlp _)))))
  have := hllp _ rlp_liftP
  let top : (𝟙_ (Action TopCat.{0} G)) ⟶ ofContinuousSMul (LiftE G) continuous_smul_liftE :=
    { hom := TopCat.ofHom (ContinuousMap.const _ (none : Option G))
      comm := fun _ => TopCat.ext fun _ => rfl }
  have sq : CommSq top ((Under.forget _).map (basepointIncl (sZero G))) liftP (𝟙 _) :=
    ⟨Action.Hom.ext (TopCat.ext fun _ => rfl)⟩
  obtain ⟨⟨ls⟩⟩ := this.sq_hasLift sq
  exact hg (LiftE.eq_one_of_smul_eq g (ls.l.hom true)
    (ConcreteCategory.congr_hom (congrArg Action.Hom.hom ls.fac_right) true)
    (ConcreteCategory.congr_hom (ls.l.comm g) true))

/-- Characterisation (easiest instance): attaching one orbit cell `G/H × ∂Dⁿ ⟶ G/H × Dⁿ` to a
based `G`-space is a `G`-cofibration in Schwede's sense. -/
theorem basedCellCofibrations_of_isPushout {X Y : Under (𝟙_ (Action TopCat.{0} G))} (f : X ⟶ Y)
    (H : Subgroup G) (n : ℕ) {a : Action.copower (G := G) (G ⧸ H) (∂𝔻 n) ⟶ X.right}
    {b : Action.copower (G := G) (G ⧸ H) (𝔻 n) ⟶ Y.right}
    (sq : IsPushout a (Action.copowerMap (G ⧸ H) (diskBoundaryInclusion n)) f.right b) :
    Action.basedCellCofibrations f :=
  MorphismProperty.le_retracts _ _ ⟨Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨TopCat.Sanity.oneCell (fun p : Subgroup G × ℕ =>
      Action.copowerMap (G ⧸ p.1) (diskBoundaryInclusion.{0} p.2)) (H, n) sq⟩⟩

/-- Degenerate case: identities of based `G`-spaces are `G`-cofibrations (no cells). -/
theorem basedCellCofibrations_id (X : Under (𝟙_ (Action TopCat.{0} G))) :
    Action.basedCellCofibrations (𝟙 X) :=
  MorphismProperty.le_retracts _ _ ⟨Fin 1, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨TopCat.Sanity.noCells (fun p : Subgroup G × ℕ =>
      Action.copowerMap (G ⧸ p.1) (diskBoundaryInclusion.{0} p.2)) X.right⟩⟩

/-- The copy of `X` indexed by `s` in `S ⊗ X`, moved by `g`, is the copy indexed by `g • s`. -/
lemma ι_comp_copower_ρ (S : Type) [MulAction G S] (X : TopCat.{0}) (s : S) (g : G) :
    Sigma.ι (fun _ : S => X) s ≫ (Action.copower (G := G) S X).ρ g =
      Sigma.ι (fun _ : S => X) (g • s) := by
  change Sigma.ι _ s ≫ Limits.Sigma.desc (fun t => Sigma.ι (fun _ : S => X) (g • t)) = _
  rw [Sigma.ι_desc]

variable (G) in
/-- The map from the indiscrete space on `Z`, with trivial `G`-action, to the point. -/
def trivialToPtG (Z : Type) :
    Action.trivial G (TopCat.trivial.obj Z) ⟶ Action.trivial G (TopCat.of PUnit) where
  hom := TopCat.Sanity.trivialToPt Z
  comm _ := TopCat.ext fun _ => rfl

/-- The map from the indiscrete space on a nonempty `Z`, with trivial action, to the point lifts
against every orbit cell `G/H × ∂Dⁿ ⟶ G/H × Dⁿ`: an equivariant map into a trivial `G`-space is
constant along `G/H`, so a lift on one copy of `Dⁿ` extends to all of them. -/
lemma rlp_trivialToPtG (Z : Type) [Nonempty Z] :
    (MorphismProperty.ofHoms fun p : Subgroup G × ℕ =>
      Action.copowerMap (G ⧸ p.1) (diskBoundaryInclusion.{0} p.2)).rlp (trivialToPtG G Z) := by
  rintro _ _ _ ⟨⟨H, n⟩⟩
  have hi : Function.Injective (diskBoundaryInclusion.{0} n) :=
    (TopCat.mono_iff_injective _).1 inferInstance
  refine ⟨fun {u _} _ => ?_⟩
  let o : G ⧸ H := QuotientGroup.mk 1
  let e' : 𝔻 n ⟶ (Action.trivial G (TopCat.trivial.obj Z)).V :=
    TopCat.ofHom (Y := TopCat.trivial.obj Z)
      ⟨Function.extend (diskBoundaryInclusion.{0} n)
        (fun d => u.hom (Sigma.ι (fun _ : G ⧸ H => ∂𝔻 n) o d)) (fun _ => Classical.arbitrary Z),
        continuous_top⟩
  let l : Action.copower (G := G) (G ⧸ H) (𝔻 n) ⟶ Action.trivial G (TopCat.trivial.obj Z) :=
    { hom := Sigma.desc fun _ => e'
      comm := fun g => Sigma.hom_ext _ _ fun s => by
        change Sigma.ι _ s ≫ Limits.Sigma.desc (fun t => Sigma.ι (fun _ : G ⧸ H => 𝔻 n) (g • t)) ≫
          Sigma.desc (fun _ => e') = Sigma.ι _ s ≫ Sigma.desc (fun _ => e') ≫ 𝟙 _
        simp only [Sigma.ι_desc_assoc, Sigma.ι_desc, Category.comp_id] }
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := Action.Hom.ext (TopCat.ext fun _ => rfl) }⟩⟩
  refine Action.Hom.ext (Sigma.hom_ext _ _ fun s => TopCat.ext fun d' => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
  have h2 := ConcreteCategory.congr_hom
    (Sigma.ι_map (fun _ : G ⧸ H => diskBoundaryInclusion.{0} n) (g : G ⧸ H) =≫
      Sigma.desc fun _ => e') d'
  have hu : u.hom (Sigma.ι (fun _ : G ⧸ H => ∂𝔻 n) (g : G ⧸ H) d') =
      u.hom (Sigma.ι (fun _ : G ⧸ H => ∂𝔻 n) o d') := by
    have hg : (g : G ⧸ H) = g • o := by
      change (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (g * 1)
      rw [mul_one]
    rw [hg]
    exact (ConcreteCategory.congr_hom (ι_comp_copower_ρ (G ⧸ H) (∂𝔻 n) o g =≫ u.hom) d').symm.trans
      (ConcreteCategory.congr_hom (u.comm g) _)
  refine h2.trans ?_
  refine (ConcreteCategory.congr_hom (Sigma.ι_desc (fun _ : G ⧸ H => e') (g : G ⧸ H)) _).trans ?_
  exact (hi.extend_apply (fun d => u.hom (Sigma.ι (fun _ : G ⧸ H => ∂𝔻 n) o d))
    (fun _ => Classical.arbitrary Z) d').trans hu.symm

/-- A `G`-map out of a `G`-space with trivial action that has the LLP against every map with the
RLP against the orbit cells is injective: test against the indiscrete trivial `G`-space on the
source over the point (`rlp_trivialToPtG`). -/
lemma injective_of_llp {X Y : Action TopCat.{0} G} (f : X ⟶ Y)
    (hX : ∀ (g : G) (x : X.V), TopCat.Hom.hom (X.ρ g) x = x)
    (hf : (MorphismProperty.ofHoms fun p : Subgroup G × ℕ =>
      Action.copowerMap (G ⧸ p.1) (diskBoundaryInclusion.{0} p.2)).rlp.llp f) :
    Function.Injective f.hom := by
  rcases isEmpty_or_nonempty X.V with hE | hN
  · exact fun x => isEmptyElim x
  · have := hf _ (rlp_trivialToPtG X.V)
    let u : X ⟶ Action.trivial G (TopCat.trivial.obj X.V) :=
      { hom := TopCat.ofHom (Y := TopCat.trivial.obj X.V) ⟨id, continuous_top⟩
        comm := fun g => TopCat.ext fun x => hX g x }
    have sq : CommSq u f (trivialToPtG G X.V)
        { hom := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
          comm := fun _ => TopCat.ext fun _ => rfl } :=
      ⟨Action.Hom.ext (TopCat.ext fun _ => rfl)⟩
    obtain ⟨⟨ls⟩⟩ := this.sq_hasLift sq
    intro x y h
    have h1 : ls.l.hom (f.hom x) = ls.l.hom (f.hom y) := by rw [h]
    exact (ConcreteCategory.congr_hom (congrArg Action.Hom.hom ls.fac_left) x).symm.trans
      (h1.trans (ConcreteCategory.congr_hom (congrArg Action.Hom.hom ls.fac_left) y))

variable (G) in
/-- The point `∗`, as a based `G`-space. -/
def basedPt : Under (𝟙_ (Action TopCat.{0} G)) :=
  Under.mk (Y := Action.trivial G (TopCat.of PUnit))
    { hom := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
      comm := fun _ => TopCat.ext fun _ => rfl }

/-- The based collapse `S⁰ ⟶ ∗`, trivial action. -/
def sZeroToPt : sZero G ⟶ basedPt G :=
  Under.homMk
    { hom := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
      comm := fun _ => TopCat.ext fun _ => rfl }
    (Action.Hom.ext (TopCat.ext fun _ => rfl))

/-- Non-instance: the based collapse `S⁰ ⟶ ∗` (trivial action) is not a `G`-cofibration in
Schwede's sense. The underlying `G`-map of a retract of a relative `G`-cell complex has the LLP
against the indiscrete trivial `G`-space over the point, so it is injective (`injective_of_llp`);
the collapse is not. -/
theorem not_basedCellCofibrations_sZeroToPt :
    ¬ Action.basedCellCofibrations (sZeroToPt (G := G)) := by
  rintro ⟨Z, W, f', r, J, _, _, _, _, ⟨c⟩⟩
  have hllp : (MorphismProperty.ofHoms fun p : Subgroup G × ℕ =>
      Action.copowerMap (G ⧸ p.1) (diskBoundaryInclusion.{0} p.2)).rlp.llp
        ((Under.forget _).map (sZeroToPt (G := G))) :=
    MorphismProperty.of_retract (r.map (Under.forget _))
      (MorphismProperty.transfiniteCompositionsOfShape_le _ J _
        (MorphismProperty.TransfiniteCompositionOfShape.mem _
          ((RelativeCellComplex.transfiniteCompositionOfShape _ c).ofLE
            (MorphismProperty.pushouts_le_iff.2 (MorphismProperty.coproducts_le_llp_rlp _)))))
  exact Bool.false_ne_true (injective_of_llp _ (fun _ _ => rfl) hllp (a₁ := false) (a₂ := true) rfl)

variable (G) in
/-- Test (Schwede), topological clause, stated and not proved: if `G` acts freely on `Y` away
from the basepoint, every `G`-cofibration into `Y` (retract of a relative `G`-cell complex) is a
free `G`-cofibration. Stated as a `Prop`; the simplicial clause is
`PointedGSSet.Sanity.freeCofibrations_of_cofibrations`. -/
def BasedFreeCofibrationsTest : Prop :=
  ∀ {X Y : Under (𝟙_ (Action TopCat.{0} G))} (f : X ⟶ Y),
    (∀ (y : Y.right.V) (g : G), TopCat.Hom.hom (Y.right.ρ g) y = y →
      g = 1 ∨ y ∈ Set.range Y.hom.hom.hom) →
    Action.basedCellCofibrations f → Action.basedFreeCofibrations f

variable (G) in
/-- Test (Schwede), topological clause, for `G` trivial; stated and not proved: the underlying
map of a `G`-cofibration is an ordinary cofibration of spaces. Stated as a `Prop`. -/
def BasedCellCofibrationsTrivialTest [Subsingleton G] : Prop :=
  ∀ {X Y : Under (𝟙_ (Action TopCat.{0} G))} (f : X ⟶ Y),
    Action.basedCellCofibrations f → TopCat.cellCofibrations f.right.hom

/-- Non-instance, test object written out (the fold of `not_isHCofibration_fold`): the fold
`∗ ⊔ ∗ ⟶ ∗` of `G`-spaces with trivial action is not a `G`-cofibration. Catches an extension that
agrees with `H` only at time `0`. Catalogue: ht-def-g-cofibration. -/
theorem not_isHCofibration_const_bool_punit :
    ¬ Action.IsHCofibration (G := G)
      ({ hom := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
         comm := fun _ => TopCat.ext fun _ => rfl } :
        Action.trivial G (TopCat.of Bool) ⟶ Action.trivial G (TopCat.of PUnit)) :=
  not_isHCofibration_fold

/-- Degenerate case, test map written out (the `basepointIncl` of
`isBasedHCofibration_basepointIncl`): the basepoint inclusion `∗ ⟶ X` of a based `G`-space is a
based `G`-cofibration. Catches a based HEP whose homotopies need not fix the basepoint, under
which the inclusion of a non-well-pointed basepoint fails. Catalogue: ht-def-g-cofibration. -/
theorem isBasedHCofibration_homMk_hom (X : Under (𝟙_ (Action TopCat.{0} G))) :
    Action.IsBasedHCofibration
      (Under.homMk (U := Under.mk (𝟙 (𝟙_ (Action TopCat.{0} G)))) X.hom (Category.id_comp _)) :=
  isBasedHCofibration_basepointIncl X

/-- Non-instance, test map written out (the `basedFold` of `not_isBasedHCofibration_basedFold`):
the based fold `{∗, a, b} ⟶ {∗, c}` (discrete, trivial action) is not a based `G`-cofibration.
Catches a definition that every based `G`-map satisfies. Catalogue: ht-def-g-cofibration. -/
theorem not_isBasedHCofibration_isSome :
    ¬ Action.IsBasedHCofibration (G := G)
      (Under.homMk
        (U := (Under.mk (Y := Action.trivial G (TopCat.discrete.obj (Option Bool)))
          { hom := TopCat.ofHom (Y := TopCat.discrete.obj (Option Bool))
              (ContinuousMap.const _ (none : Option Bool))
            comm := fun _ => TopCat.ext fun _ => rfl } : Under (𝟙_ (Action TopCat.{0} G))))
        (V := (Under.mk (Y := Action.trivial G (TopCat.of Bool))
          { hom := TopCat.ofHom (ContinuousMap.const _ false)
            comm := fun _ => TopCat.ext fun _ => rfl } : Under (𝟙_ (Action TopCat.{0} G))))
        { hom := TopCat.ofHom (X := TopCat.discrete.obj (Option Bool))
            ⟨fun p : Option Bool => p.isSome, continuous_of_discreteTopology⟩
          comm := fun _ => TopCat.ext fun _ => rfl }
        (Action.Hom.ext (TopCat.ext fun _ => rfl))) :=
  not_isBasedHCofibration_basedFold

/-- Non-instance, test map written out (the `sZeroToPt` of
`not_basedCellCofibrations_sZeroToPt`): the based collapse `S⁰ ⟶ ∗` (trivial action) is not a
`G`-cofibration in Schwede's sense. Catches a definition that every based `G`-map satisfies. Catalogue: ht-def-g-cofibration-3. -/
theorem not_basedCellCofibrations_const_bool_punit :
    ¬ Action.basedCellCofibrations (G := G)
      (Under.homMk
        (U := (Under.mk (Y := Action.trivial G (TopCat.of Bool))
          { hom := TopCat.ofHom (ContinuousMap.const _ false)
            comm := fun _ => TopCat.ext fun _ => rfl } : Under (𝟙_ (Action TopCat.{0} G))))
        (V := (Under.mk (Y := Action.trivial G (TopCat.of PUnit))
          { hom := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
            comm := fun _ => TopCat.ext fun _ => rfl } : Under (𝟙_ (Action TopCat.{0} G))))
        { hom := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
          comm := fun _ => TopCat.ext fun _ => rfl }
        (Action.Hom.ext (TopCat.ext fun _ => rfl))) :=
  not_basedCellCofibrations_sZeroToPt

/-- Non-instance, test map written out (the `hepPair` of `not_isHCofibration_hepPair`): for
`ℤ/2 = Perm Bool` swapping `a ↔ b`, the pair `{a, b} ⊆ {a, b, x}` (`A` indiscrete, open sets of
`X` are `∅`, `{a, b}`, `X`) is not a `G`-cofibration. Catches an extension that need not be
equivariant: the non-equivariant extension `(x, t) ↦ H(a, t)`, `t > 0`, exists.
Catalogue: ht-def-g-cofibration. -/
theorem not_isHCofibration_some_option_bool :
    ¬
    Action.IsHCofibration
      ({ hom := @TopCat.ofHom Bool (Option Bool) ⊤
            (TopologicalSpace.induced (fun p : Option Bool => p ≠ none) inferInstance)
            (@ContinuousMap.mk Bool (Option Bool) ⊤
              (TopologicalSpace.induced (fun p : Option Bool => p ≠ none) inferInstance)
              (fun c => some c) (by
                rw [continuous_induced_rng]
                let : TopologicalSpace Bool := ⊤
                exact continuous_const.congr fun c =>
                  propext ⟨fun _ => Option.some_ne_none c, fun _ => True.intro⟩))
         comm := fun _ => TopCat.ext fun _ => rfl } :
        ({ V := @TopCat.of Bool ⊤
           ρ := { toFun := fun g => @TopCat.ofHom Bool Bool ⊤ ⊤
                    (@ContinuousMap.mk Bool Bool ⊤ ⊤ (fun t => g • t) continuous_top)
                  map_one' := TopCat.ext fun t => one_smul _ t
                  map_mul' := fun g h => TopCat.ext fun t => mul_smul g h t } } :
          Action TopCat.{0} (Equiv.Perm Bool)) ⟶
        { V := @TopCat.of (Option Bool)
            (TopologicalSpace.induced (fun p : Option Bool => p ≠ none) inferInstance)
          ρ := { toFun := fun g => @TopCat.ofHom (Option Bool) (Option Bool)
                    (TopologicalSpace.induced (fun p : Option Bool => p ≠ none) inferInstance)
                    (TopologicalSpace.induced (fun p : Option Bool => p ≠ none) inferInstance)
                    (@ContinuousMap.mk (Option Bool) (Option Bool)
                      (TopologicalSpace.induced (fun p : Option Bool => p ≠ none) inferInstance)
                      (TopologicalSpace.induced (fun p : Option Bool => p ≠ none) inferInstance)
                      (fun p => g • p) (by
                        rw [continuous_induced_rng]
                        have : ((fun p : Option Bool => p ≠ none) ∘ fun p => g • p) =
                            fun p => p ≠ none := funext fun p => by
                          cases p
                          · rfl
                          · exact propext ⟨fun _ => Option.some_ne_none _,
                              fun _ => Option.some_ne_none _⟩
                        rw [this]
                        exact continuous_induced_dom))
                 map_one' := TopCat.ext fun p => one_smul _ p
                 map_mul' := fun g h => TopCat.ext fun p => mul_smul g h p } }) :=
  not_isHCofibration_hepPair

end Action.Sanity

namespace PointedGSSet.Sanity

variable {G : Type} [Group G]

/-- The constant pointed `G`-simplicial set on a `G`-set `S` with fixed basepoint `s₀`. -/
def discrete (S : Type) [MulAction G S] (s₀ : S) (hs : ∀ g : G, g • s₀ = s₀) :
    PointedGSSet G :=
  Under.mk (Y := ((Functor.const SimplexCategoryᵒᵖ).mapAction G).obj (Action.ofMulAction G S))
    { hom := { app := fun _ => TypeCat.ofHom fun _ => s₀ }
      comm := fun g => by ext n x; exact (hs g).symm }

/-- The based `G`-map of constant pointed `G`-simplicial sets induced by a pointed `G`-map. -/
def discreteMap {S T : Type} [MulAction G S] [MulAction G T] {s₀ : S} {t₀ : T}
    {hs : ∀ g : G, g • s₀ = s₀} {ht : ∀ g : G, g • t₀ = t₀} (f : S → T)
    (hf : ∀ (g : G) s, f (g • s) = g • f s) (h₀ : f s₀ = t₀) :
    discrete S s₀ hs ⟶ discrete T t₀ ht :=
  Under.homMk
    { hom := { app := fun _ => TypeCat.ofHom f }
      comm := fun g => by ext n x; exact hf g x }
    (by ext n x; exact h₀)

/-- `S⁰ ⟶ ∗`, `G` acting trivially. -/
def sZeroToPt : discrete (G := G) (Option PUnit) none (fun _ => rfl) ⟶
    discrete PUnit PUnit.unit (fun _ => rfl) :=
  discreteMap (fun _ => PUnit.unit) (fun _ _ => rfl) rfl

/-- `∗ ⟶ S⁰`, `G` acting trivially. -/
def ptToSZero : discrete (G := G) PUnit PUnit.unit (fun _ => rfl) ⟶
    discrete (Option PUnit) none (fun _ => rfl) :=
  discreteMap (fun _ => none) (fun _ _ => rfl) rfl

/-- `∗ ⟶ G₊`, the inclusion of the basepoint. -/
def ptToGPlus : discrete (G := G) PUnit PUnit.unit (fun _ => rfl) ⟶
    discrete (Option G) none (fun _ => rfl) :=
  discreteMap (fun _ => none) (fun _ _ => rfl) rfl

/-- Test (Schwede), in the form it can hold for based objects: if `G` acts freely on `Y` away
from the basepoint, then every based `G`-map into `Y` that is injective in each degree (a
`G`-cofibration of `G`-simplicial sets) is a free `G`-cofibration. -/
theorem freeCofibrations_of_free {X Y : PointedGSSet G} (f : X ⟶ Y)
    (hY : ∀ n (y : Y.right.V.obj n) (g : G), NatTrans.app (Y.right.ρ g) n y = y →
      g = 1 ∨ y ∈ Set.range (Y.hom.hom.app n))
    (hf : ∀ n, Function.Injective (f.right.hom.app n)) : PointedGSSet.freeCofibrations f := by
  intro n
  refine ⟨hf n, fun y hy g hg => (hY n y g hg).resolve_right ?_⟩
  rintro ⟨p, rfl⟩
  exact hy ⟨X.hom.hom.app n p, congrArg (fun k => k.hom.app n p) (Under.w f)⟩

/-- Non-instance: `S⁰ ⟶ ∗` is not a free `G`-cofibration (not injective), although there is no
simplex outside its image. -/
theorem not_freeCofibrations_sZeroToPt : ¬ PointedGSSet.freeCofibrations (sZeroToPt (G := G)) :=
  fun h => Option.some_ne_none PUnit.unit
    ((h (op (SimplexCategory.mk 0))).1 (a₁ := none) (a₂ := some PUnit.unit) rfl).symm

/-- Non-instance: for `G` nontrivial, `∗ ⟶ S⁰` with trivial action is not a free
`G`-cofibration (it is injective, but `G` fixes the non-basepoint vertex). -/
theorem not_freeCofibrations_ptToSZero (g : G) (hg : g ≠ 1) :
    ¬ PointedGSSet.freeCofibrations (ptToSZero (G := G)) :=
  fun h => hg ((h (op (SimplexCategory.mk 0))).2 (some PUnit.unit)
    (by rintro ⟨x, hx⟩; exact Option.some_ne_none _ (hx.symm : some PUnit.unit = none)) g rfl)

/-- The basepoint inclusion `∗ ⟶ G₊` is a free `G`-cofibration: `G` acts freely on `G`, the
complement of the basepoint. -/
theorem freeCofibrations_ptToGPlus : PointedGSSet.freeCofibrations (ptToGPlus (G := G)) := by
  intro n
  refine ⟨fun _ _ _ => rfl, ?_⟩
  rintro (_ | h) hy g hg
  · exact (hy ⟨PUnit.unit, rfl⟩).elim
  · exact mul_right_cancel ((Option.some_injective _ hg).trans (one_mul h).symm)

/-- Agreement: a `G`-cofibration of based `G`-simplicial sets (a monomorphism) is injective in
every simplicial degree. -/
theorem injective_of_cofibrations {X Y : PointedGSSet G} {f : X ⟶ Y}
    (hf : PointedGSSet.cofibrations f) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (f.right.hom.app n) := by
  have : Mono f := hf
  have : Mono f.right := Under.mono_right_of_mono f
  have : Mono f.right.hom := (Action.forget _ _).map_mono f.right
  exact (CategoryTheory.mono_iff_injective _).1 (NatTrans.mono_iff_mono_app _ |>.1 this n)

/-- Non-instance: `S⁰ ⟶ ∗` is not a `G`-cofibration (not injective). -/
theorem not_cofibrations_sZeroToPt : ¬ PointedGSSet.cofibrations (sZeroToPt (G := G)) :=
  fun h => Option.some_ne_none PUnit.unit
    ((injective_of_cofibrations h (op (SimplexCategory.mk 0))) (a₁ := none)
      (a₂ := some PUnit.unit) rfl).symm

/-- Test (Schwede), simplicial clause: if `G` acts freely on `Y` away from the basepoint, every
`G`-cofibration (monomorphism) into `Y` is a free `G`-cofibration. -/
theorem freeCofibrations_of_cofibrations {X Y : PointedGSSet G} (f : X ⟶ Y)
    (hY : ∀ n (y : Y.right.V.obj n) (g : G), NatTrans.app (Y.right.ρ g) n y = y →
      g = 1 ∨ y ∈ Set.range (Y.hom.hom.app n))
    (hf : PointedGSSet.cofibrations f) : PointedGSSet.freeCofibrations f :=
  freeCofibrations_of_free f hY (injective_of_cofibrations hf)

/-- Non-instance, test map written out (the `sZeroToPt` of `not_freeCofibrations_sZeroToPt`):
`S⁰ ⟶ ∗` (trivial action) is not a free `G`-cofibration. Catches a definition without the
injectivity clause. Catalogue: ht-def-free-g-cofibration. -/
theorem not_freeCofibrations_option_punit :
    ¬ PointedGSSet.freeCofibrations (G := G)
      (Under.homMk
        (U := (Under.mk (Y := ((Functor.const SimplexCategoryᵒᵖ).mapAction G).obj
            (Action.ofMulAction G (Option PUnit)))
          { hom := { app := fun _ => TypeCat.ofHom fun _ => (none : Option PUnit) }
            comm := fun _ => by ext n x; rfl } : PointedGSSet G))
        (V := (Under.mk (Y := ((Functor.const SimplexCategoryᵒᵖ).mapAction G).obj
            (Action.ofMulAction G PUnit))
          { hom := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
            comm := fun _ => by ext n x; rfl } : PointedGSSet G))
        { hom := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
          comm := fun _ => by ext n x; rfl }
        (by ext n x; rfl)) :=
  not_freeCofibrations_sZeroToPt

/-- Non-instance, test map written out (the `ptToSZero` of `not_freeCofibrations_ptToSZero`):
for `g ≠ 1`, `∗ ⟶ S⁰` (trivial action) is not a free `G`-cofibration. Catches a definition
without the freeness clause. Catalogue: ht-def-free-g-cofibration. -/
theorem not_freeCofibrations_punit_option (g : G) (hg : g ≠ 1) :
    ¬ PointedGSSet.freeCofibrations
      (Under.homMk
        (U := (Under.mk (Y := ((Functor.const SimplexCategoryᵒᵖ).mapAction G).obj
            (Action.ofMulAction G PUnit))
          { hom := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
            comm := fun _ => by ext n x; rfl } : PointedGSSet G))
        (V := (Under.mk (Y := ((Functor.const SimplexCategoryᵒᵖ).mapAction G).obj
            (Action.ofMulAction G (Option PUnit)))
          { hom := { app := fun _ => TypeCat.ofHom fun _ => (none : Option PUnit) }
            comm := fun _ => by ext n x; rfl } : PointedGSSet G))
        { hom := { app := fun _ => TypeCat.ofHom fun _ => (none : Option PUnit) }
          comm := fun _ => by ext n x; rfl }
        (by ext n x; rfl)) :=
  not_freeCofibrations_ptToSZero g hg

end PointedGSSet.Sanity
