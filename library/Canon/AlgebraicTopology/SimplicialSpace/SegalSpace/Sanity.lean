import Canon.AlgebraicTopology.SimplicialSpace.SegalSpace
import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal.Sanity

universe u v

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology CompleteSegalSanity
open CategoryTheory.SimplicialObject

namespace SegalSpaceSanity

/-- The constant simplicial space on the discrete space `{0, 1}`. -/
abbrev constBool : SimplicialObject TopCat.{0} := (Functor.const _).obj Bool ⋙ TopCat.discrete

/-- An arrow `a → b` of the mapping quiver of `constBool` forces `a = b` (paths are constant). -/
theorem eq_of_hom_constBool {a b : MappingQuiver constBool} (e : a ⟶ b) : a = b := by
  change ZerothHomotopy (constBool.MappingSpace a b) at e
  have : DiscreteTopology (constBool _⦋0⦌) := ⟨rfl⟩
  induction e with
  | mk m =>
  obtain ⟨⟨γ, f, _⟩, h₀, h₁⟩ := m
  have hc : γ 0 = γ 1 :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous
  rw [h₀, h₁] at hc
  exact (congrArg Prod.fst hc).symm.trans (congrArg Prod.snd hc)

/-- The nerve of the poset `Fin 2 = {0 < 1}`, with discrete levels. -/
abbrev finTwoNerve : SimplicialObject TopCat.{0} := nerve (Fin 2) ⋙ TopCat.discrete

/-- The object of `Fin 2` underlying a vertex of `finTwoNerve`. -/
abbrev finTwoObj (v : MappingQuiver finTwoNerve) : Fin 2 := (v : ComposableArrows (Fin 2) 0).obj 0

/-- A point of `Map(a, b)` in `finTwoNerve` is a constant path at `(a, b)` and an edge `a → b`. -/
theorem finTwoNerve_mappingSpace_spec {a b : MappingQuiver finTwoNerve}
    (m : finTwoNerve.MappingSpace a b) : (∀ t, m.1.1 t = (a, b)) ∧
      finTwoNerve.δ 1 m.1.2.1 = a ∧ finTwoNerve.δ 0 m.1.2.1 = b := by
  have : DiscreteTopology (finTwoNerve _⦋0⦌) := ⟨rfl⟩
  obtain ⟨⟨γ, f, _⟩, h₀, h₁⟩ := m
  have hc : ∀ t, γ t = γ 1 := fun t =>
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous
  refine ⟨fun t => (hc t).trans h₁, ?_⟩
  have h := (hc 0).trans h₁
  rw [h₀] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- `Map(a, b)` in `finTwoNerve` is nonempty only when `a ≤ b`. -/
theorem le_of_finTwoNerve_mappingSpace {a b : MappingQuiver finTwoNerve}
    (m : finTwoNerve.MappingSpace a b) : finTwoObj a ≤ finTwoObj b := by
  obtain ⟨-, h₁, h₀⟩ := finTwoNerve_mappingSpace_spec m
  exact (congrArg finTwoObj h₁).symm.trans_le ((leOfHom (m.1.2.1.map' 0 1)).trans_eq
    (congrArg finTwoObj h₀))

/-- `Map(a, b)` in `finTwoNerve` has at most one point (`Fin 2` is thin, levels discrete). -/
instance (a b : MappingQuiver finTwoNerve) : Subsingleton (finTwoNerve.MappingSpace a b) := by
  refine ⟨fun m m' => ?_⟩
  obtain ⟨hγ, h₁, h₀⟩ := finTwoNerve_mappingSpace_spec m
  obtain ⟨hγ', h₁', h₀'⟩ := finTwoNerve_mappingSpace_spec m'
  have hf : m.1.2.1 = m'.1.2.1 := ComposableArrows.ext₁
    (congrArg finTwoObj (h₁.trans h₁'.symm)) (congrArg finTwoObj (h₀.trans h₀'.symm))
    (Subsingleton.elim _ _)
  exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t => (hγ t).trans (hγ' t).symm)
    (Prod.ext hf (Subsingleton.elim _ _)))

/-- `π₀ Map(a, b)` in `finTwoNerve` has at most one element. -/
instance (a b : MappingQuiver finTwoNerve) :
    Subsingleton (ZerothHomotopy (finTwoNerve.MappingSpace a b)) := by
  refine ⟨fun u v => ?_⟩
  induction u with | mk u =>
  induction v with | mk v =>
  rw [Subsingleton.elim u v]

/-- The arrow `a → b` of the mapping quiver of `finTwoNerve`, for `a ≤ b`. -/
def finTwoArrow {a b : MappingQuiver finTwoNerve} (h : finTwoObj a ≤ finTwoObj b) : a ⟶ b :=
  cls finTwoNerve (ComposableArrows.mk₁ (homOfLE h))
    (Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))

/-- An arrow `a → b` of the mapping quiver of `finTwoNerve` forces `a ≤ b`. -/
theorem le_of_finTwoNerve_hom {a b : MappingQuiver finTwoNerve} (e : a ⟶ b) :
    finTwoObj a ≤ finTwoObj b := by
  change ZerothHomotopy _ at e
  induction e with | mk m => exact le_of_finTwoNerve_mappingSpace m

/-- Characterisation: the class of all morphisms is saturated (every map is inverted). -/
theorem isSaturated_top (C : Type u) [Category.{v} C] : (⊤ : MorphismProperty C).IsSaturatedIff :=
  fun _ _ f => ⟨fun _ => MorphismProperty.Q_inverts _ f trivial, fun _ => trivial⟩

/-- Non-instance: the empty class is not saturated (identities become isomorphisms). -/
theorem not_isSaturated_bot (C : Type u) [Category.{v} C] [Nonempty C] :
    ¬ (⊥ : MorphismProperty C).IsSaturatedIff := fun h => by
  obtain ⟨X⟩ := ‹Nonempty C›
  have hX : IsIso ((⊥ : MorphismProperty C).Q.map (𝟙 X)) := by
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  exact (h (𝟙 X)).2 hX

/-- Degenerate case: the spine of `Δ[0]` is `Δ[0]` (not empty). -/
theorem spine_zero : SSet.stdSimplex.spine.{u} 0 = ⊤ := by
  refine eq_top_iff.2 (le_sup_of_le_left ?_)
  rw [show ({0} : Finset (Fin 1)) = Finset.univ by decide, SSet.stdSimplex.face_univ]

/-- Non-instance: the long edge `0 → 2` of `Δ[2]` is not in the spine. -/
theorem edge_not_mem_spine_two :
    SSet.stdSimplex.edge.{u} 2 0 2 (by decide) ∉ (SSet.stdSimplex.spine.{u} 2).obj (op ⦋1⦌) := by
  intro h
  simp only [SSet.stdSimplex.spine, Subfunctor.max_obj, Subfunctor.iSup_obj, Set.mem_union,
    Set.mem_iUnion, SSet.stdSimplex.mem_face_iff] at h
  rcases h with h | ⟨i, h⟩
  · exact absurd (h 1) (by decide)
  · fin_cases i
    · exact absurd (h 1) (by decide)
    · exact absurd (h 0) (by decide)

/-- Agreement: projective fibrations are the levelwise Kan fibrations (lifting against horns). -/
theorem projectiveFibrations_iff (J : Type u) [Category.{v} J] {F G : J ⥤ SSet.{u}} (f : F ⟶ G) :
    SimplicialPresheaf.projectiveFibrations J f ↔
      ∀ j, SSet.modelCategoryQuillen.J.rlp (f.app j) :=
  Iff.rfl

/-- Characterisation: projective cofibrations lift against levelwise trivial Kan fibrations. -/
theorem projectiveCofibrations_hasLiftingProperty (J : Type u) [Category.{v} J]
    {A B F G : J ⥤ SSet.{u}} (i : A ⟶ B) (hi : SimplicialPresheaf.projectiveCofibrations J i)
    (p : F ⟶ G) (hp : ∀ j, SSet.modelCategoryQuillen.J.rlp (p.app j))
    (hw : SimplicialPresheaf.injectiveWeakEquivalences J p) : HasLiftingProperty i p :=
  hi p ⟨hp, hw⟩

/-- Characterisation: in `sSpace^Se_c` every spine inclusion is a weak equivalence. -/
theorem spine_weakEquivalence (n : ℕ) :
    SimplicialPresheaf.segalInjectiveModelStructure.weakEquivalences
      (SimplicialPresheaf.discrete.map (SSet.stdSimplex.spine n).ι) :=
  fun _ hZ => hZ.2 _ (MorphismProperty.ofHoms.mk n)

/-- Characterisation: `sSpace^Se_f`-fibrations lift against projective cofibrations that are
Segal-local equivalences. -/
theorem segalProjective_fibration_hasLiftingProperty {A B F G : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    (p : F ⟶ G) (hp : SimplicialPresheaf.segalProjectiveModelStructure.fibrations p) (i : A ⟶ B)
    (hi : SimplicialPresheaf.projectiveCofibrations _ i)
    (hw : SimplicialPresheaf.segalProjectiveModelStructure.weakEquivalences i) :
    HasLiftingProperty i p :=
  hp i ⟨hi, hw⟩

open Limits in
/-- Source claim: every object of `sSpace_c` is cofibrant (`∅ → X` is levelwise injective). -/
theorem injectiveModelStructure_cofibrations_initial_to (J : Type u) [Category.{v} J]
    (X : J ⥤ SSet.{u}) :
    (SimplicialPresheaf.injectiveModelStructure J).cofibrations (initial.to X) := fun j => by
  change Mono ((initial.to X).app j)
  have h : IsInitial ((initial (J ⥤ SSet.{u})).obj j) :=
    IsInitial.isInitialObj ((evaluation J SSet.{u}).obj j) _ initialIsInitial
  have (n : SimplexCategoryᵒᵖ) : Mono (((initial.to X).app j).app n) :=
    (mono_iff_injective _).2 fun a => PEmpty.elim
      ((IsInitial.isInitialObj ((evaluation _ (Type u)).obj n) _ h).to PEmpty a)
  exact NatTrans.mono_of_mono_app _

open Limits in
/-- Source claim: a levelwise Kan simplicial space is fibrant in `sSpace_f`. -/
theorem projectiveModelStructure_fibrations_terminal_from (J : Type u) [Category.{v} J]
    (X : J ⥤ SSet.{u})
    (hX : ∀ j, SSet.modelCategoryQuillen.J.rlp (terminal.from (X.obj j))) :
    (SimplicialPresheaf.projectiveModelStructure J).fibrations (terminal.from X) := fun j => by
  have h : IsTerminal ((terminal (J ⥤ SSet.{u})).obj j) :=
    IsTerminal.isTerminalObj ((evaluation J SSet.{u}).obj j) _ terminalIsTerminal
  have e : (terminal.from X).app j =
      terminal.from (X.obj j) ≫ (h.uniqueUpToIso terminalIsTerminal).inv := h.hom_ext _ _
  rw [e]
  exact MorphismProperty.RespectsIso.postcomp _ _ _ (hX j)

/-- Non-instance: the nerve of the free-living isomorphism (a Segal space) is not an object. -/
theorem not_exists_completeSegalSpace_codiscrete :
    ¬ ∃ X : CompleteSegalSpace.{0}, X.obj = codiscrete Bool := by
  rintro ⟨X, hX⟩
  exact not_isCompleteSegalSpace_codiscrete (hX ▸ X.property)

/-- Identities are levelwise weak equivalences. -/
theorem levelwiseWeakEquivalences_id (X : CompleteSegalSpace.{u}) :
    CompleteSegalSpace.levelwiseWeakEquivalences (𝟙 X) := fun n => by
  simp only [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app]
  exact weakHomotopyEquivalences_of_isIso _

/-- Characterisation: a levelwise weak equivalence `f` is a `1`-simplex of `N(CSSp, lwe)₀`. -/
theorem exists_edge_of_levelwiseWeakEquivalence {X Y : CompleteSegalSpace.{u}} (f : X ⟶ Y)
    (hf : CompleteSegalSpace.levelwiseWeakEquivalences f) :
    ∃ e : (CompleteSegalSpace.inftyCat.{u}.obj (op ⦋0⦌)) _⦋1⦌,
      e.1 = ComposableArrows.mk₁ f ⋙ Functor.const (Fin 1) := by
  refine ⟨⟨ComposableArrows.mk₁ f ⋙ Functor.const (Fin 1), fun i j h k => ?_⟩, rfl⟩
  fin_cases i <;> fin_cases j
  · exact levelwiseWeakEquivalences_id _
  · exact hf
  · exact absurd h (by decide)
  · exact levelwiseWeakEquivalences_id _

/-- The empty simplicial space. -/
abbrev emptySpace : SimplicialObject TopCat.{0} :=
  (Functor.const _).obj PEmpty ⋙ TopCat.discrete

/-- The empty simplicial space is a complete Segal space (the empty `∞`-category). -/
theorem isCompleteSegalSpace_empty : emptySpace.IsCompleteSegalSpace := by
  have : ∀ n, DiscreteTopology (emptySpace.obj n) := fun _ => ⟨rfl⟩
  refine ⟨isSegalSpace_of_bijective _ fun n =>
    ⟨fun a => PEmpty.elim a, fun e => PEmpty.elim (e.1.1 0)⟩, ?_⟩
  have : DiscreteTopology (emptySpace _⦋0⦌) := ⟨rfl⟩
  have : DiscreteTopology (emptySpace _⦋1⦌) := ⟨rfl⟩
  exact isComplete_of_forall _ fun f _ => PEmpty.elim f

/-- The map from the empty complete Segal space to the point. -/
def emptyToPoint :
    (⟨emptySpace, isCompleteSegalSpace_empty⟩ : CompleteSegalSpace.{0}) ⟶
      ⟨point, isCompleteSegalSpace_point⟩ :=
  ⟨Functor.whiskerRight ((Functor.const _).map (TypeCat.ofHom PEmpty.elim)) TopCat.discrete⟩

/-- Degenerate case: `∅ → ∗` is not a levelwise weak equivalence (`π₀` of level `0` differs). -/
theorem not_levelwiseWeakEquivalence_emptyToPoint :
    ¬ CompleteSegalSpace.levelwiseWeakEquivalences emptyToPoint := by
  intro h
  obtain ⟨c, -⟩ := (h (op ⦋0⦌)).1.2 (ZerothHomotopy.mk
    ((WithGeneratedByTopology.equiv (X := D)).symm (PUnit.unit : point _⦋0⦌)))
  induction c with
  | mk w => exact PEmpty.elim (WithGeneratedByTopology.equiv (X := D) w)

/-- `sSpace_c`: the injective model structure on simplicial spaces — levelwise weak equivalences
and monomorphisms (§1.4.1). -/
def sSpaceInjective : HomotopicalAlgebra.ModelStructureClasses (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  SimplicialPresheaf.injectiveModelStructure SimplexCategoryᵒᵖ

/-- `sSpace_f`: the projective model structure on simplicial spaces — levelwise weak equivalences
and levelwise Kan fibrations (§1.4.1). -/
def sSpaceProjective : HomotopicalAlgebra.ModelStructureClasses (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  SimplicialPresheaf.projectiveModelStructure SimplexCategoryᵒᵖ

/-- `sSpace^Se_c`: the left Bousfield localisation of `sSpace_c` at the spine inclusions
`Δ¹ ∪_{Δ⁰} ⋯ ∪_{Δ⁰} Δ¹ → Δⁿ` (§1.4.1). -/
def sSpaceSegalInjective :
    HomotopicalAlgebra.ModelStructureClasses (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  SimplicialPresheaf.segalInjectiveModelStructure

/-- `sSpace^Se_f`: the left Bousfield localisation of `sSpace_f` at the spine inclusions
(§1.4.1). -/
def sSpaceSegalProjective :
    HomotopicalAlgebra.ModelStructureClasses (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  SimplicialPresheaf.segalProjectiveModelStructure

open Limits in
/-- Source claim for the model `sSpace_c`: every simplicial space is cofibrant. -/
theorem sSpaceInjective_cofibrations_initial_to (X : SimplexCategoryᵒᵖ ⥤ SSet.{0}) :
    sSpaceInjective.cofibrations (initial.to X) :=
  injectiveModelStructure_cofibrations_initial_to _ X

open Limits in
/-- Source claim for the model `sSpace_f`: a levelwise Kan simplicial space is fibrant. -/
theorem sSpaceProjective_fibrations_terminal_from (X : SimplexCategoryᵒᵖ ⥤ SSet.{0})
    (hX : ∀ n, SSet.modelCategoryQuillen.J.rlp (terminal.from (X.obj n))) :
    sSpaceProjective.fibrations (terminal.from X) :=
  projectiveModelStructure_fibrations_terminal_from _ X hX

/-- The localisation `sSpace^Se_c` keeps the cofibrations of `sSpace_c`. -/
theorem sSpaceSegalInjective_cofibrations :
    sSpaceSegalInjective.cofibrations = sSpaceInjective.cofibrations :=
  rfl

/-- The localisation `sSpace^Se_f` keeps the cofibrations of `sSpace_f`. -/
theorem sSpaceSegalProjective_cofibrations :
    sSpaceSegalProjective.cofibrations = sSpaceProjective.cofibrations :=
  rfl

/-- Both Segal localisations have the same weak equivalences (the Segal-local equivalences). -/
theorem sSpaceSegalProjective_weakEquivalences :
    sSpaceSegalProjective.weakEquivalences = sSpaceSegalInjective.weakEquivalences :=
  rfl

/-- Source claim for the model `sSpace^Se_c`: every spine inclusion is a weak equivalence. -/
theorem sSpaceSegalInjective_spine_weakEquivalence (n : ℕ) :
    sSpaceSegalInjective.weakEquivalences
      (SimplicialPresheaf.discrete.map (SSet.stdSimplex.spine n).ι) :=
  spine_weakEquivalence n

/-- The discrete nerve of the free-living isomorphism on `Bool` (a Segal space, not complete) is
not an object of `CSSp`. Catches `CSSp` taken to be all Segal spaces (completeness dropped).
Catalogue: qt-def-infinity-category-of-infinity-categories. -/
theorem not_exists_completeSegalSpace_freeIso :
    ¬ ∃ X : CompleteSegalSpace.{0}, X.obj =
      (({ obj := fun n => Fin (n.unop.len + 1) → Bool
          map := fun f => TypeCat.ofHom fun v => v ∘ f.unop.toOrderHom
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl } : SimplexCategoryᵒᵖ ⥤ Type) ⋙ TopCat.discrete) :=
  not_exists_completeSegalSpace_codiscrete

/-- Agreement: an `m`-simplex of level `n` of `N(C, W)` is a chain `[m] ⥤ Fun([n], C)` whose
arrows lie levelwise in `W`, i.e. an `m`-simplex of the nerve of `C_n^W`.
Catalogue: qt-def-classification-diagram-rezk-nerve-of-a-relative-category. -/
theorem classificationDiagram_agreement {C : Type u} [Category.{v} C] (W : MorphismProperty C)
    (n m : ℕ) (F : Fin (m + 1) ⥤ Fin (n + 1) ⥤ C) :
    (∃ G : (W.classificationDiagram _⦋n⦌) _⦋m⦌, G.1 = F) ↔
      ∀ (i j : Fin (m + 1)) (h : i ≤ j) (k : Fin (n + 1)), W ((F.map (homOfLE h)).app k) := by
  refine ⟨fun ⟨G, hG⟩ i j h k => ?_, fun h => ⟨⟨F, fun i j hij k => h i j hij k⟩, rfl⟩⟩
  subst hG
  exact G.2 h k

/-- Agreement: a completion of a Segal space `X` is a complete Segal space `X̂` with a Dwyer–Kan
equivalence `i_X : X → X̂`; a complete Segal space is its own completion via `𝟙`.
Catalogue: qt-def-completion-of-a-segal-space. -/
theorem completion_agreement (X : SimplicialObject TopCat.{u}) (hX : X.IsSegalSpace) :
    (Nonempty (X.Completion hX) ↔ ∃ (Y : SimplicialObject TopCat.{u}) (i : X ⟶ Y),
      Y.IsCompleteSegalSpace ∧ SimplicialObject.IsDwyerKanEquivalence i) ∧
    (X.IsCompleteSegalSpace → ∃ c : X.Completion hX, c.obj = X) :=
  ⟨⟨fun ⟨c⟩ => ⟨c.obj, c.map, c.isCompleteSegalSpace, c.isDwyerKanEquivalence⟩,
    fun ⟨Y, i, hY, hi⟩ => ⟨⟨Y, hY, i, hi⟩⟩⟩,
    fun hc => ⟨⟨X, hc, 𝟙 X, isDwyerKanEquivalence_id hc⟩, rfl⟩⟩

/-- Agreement: the levels of a simplicial space are Mathlib's `X _⦋n⦌ = X.obj (op ⦋n⦌)`; for the
discrete nerve of `C` level `n` is the discrete space of chains of `n` arrows.
Catalogue: qt-def-levels-of-a-segal-space. -/
theorem simplicialObject_levels_agreement (X : SimplicialObject TopCat.{u}) (n : ℕ)
    (C : Type u) [SmallCategory C] :
    X _⦋n⦌ = X.obj (op ⦋n⦌) ∧
      (nerve C ⋙ TopCat.discrete) _⦋n⦌ = TopCat.discrete.obj (ComposableArrows C n) :=
  ⟨rfl, rfl⟩

/-- Agreement: saturation does not depend on the chosen localisation; for any localisation
functor `L` of `(C, W)`, `W` is saturated iff `W f ↔ L f` is an isomorphism.
Catalogue: qt-def-saturated-class-of-weak-equivalences. -/
theorem isSaturated_agreement {C : Type u} [Category.{v} C] {D : Type*} [Category D]
    (W : MorphismProperty C) (L : C ⥤ D) [L.IsLocalization W] :
    W.IsSaturatedIff ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f ↔ IsIso (L.map f) := by
  have key : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (L.map f) ↔ IsIso (W.Q.map f) := fun X Y f => by
    rw [← NatIso.isIso_map_iff (Localization.compUniqFunctor W.Q L W) f, Functor.comp_map]
    exact isIso_iff_of_reflects_iso _ _
  exact ⟨fun h X Y f => (h f).trans (key f).symm, fun h X Y f => (h f).trans (key f)⟩

/-- Agreement (Calaque–Scheimbauer Example 1.8): the discrete nerve of a category is a
Segal space, and the discrete hollow triangle `∂Δ[2]` (no filler for its spine) is not.
Catalogue: qt-def-segal-space. -/
theorem isSegalSpace_agreement (C : Type u) [SmallCategory C] :
    SimplicialObject.IsSegalSpace (nerve C ⋙ TopCat.discrete) ∧ ¬ hollow.IsSegalSpace :=
  ⟨isSegalSpace_nerve C, not_isSegalSpace_hollow⟩

end SegalSpaceSanity

namespace SegalSpaceSanity

/-- The discrete nerve of a small category `C`: the nerve, with discrete levels. -/
abbrev discreteNerve (C : Type u) [SmallCategory C] : SimplicialObject TopCat.{u} :=
  nerve C ⋙ TopCat.discrete

/-- A point of `Map(a, b)` in the discrete nerve of `C` is a constant path at `(a, b)` and an
edge from `a` to `b`. -/
theorem discreteNerve_mappingSpace_spec {C : Type u} [SmallCategory C]
    {a b : MappingQuiver (discreteNerve C)} (m : (discreteNerve C).MappingSpace a b) :
    (∀ t, m.1.1 t = (a, b)) ∧ (discreteNerve C).δ 1 m.1.2.1 = a ∧
      (discreteNerve C).δ 0 m.1.2.1 = b := by
  have : DiscreteTopology ((discreteNerve C) _⦋0⦌) := ⟨rfl⟩
  obtain ⟨⟨γ, f, _⟩, h₀, h₁⟩ := m
  have hc : ∀ t, γ t = γ 1 := fun t =>
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) γ.continuous
  refine ⟨fun t => (hc t).trans h₁, ?_⟩
  have h := (hc 0).trans h₁
  rw [h₀] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The edge of the nerve of `C` carried by a point of `Map(a, b)` of the discrete nerve. -/
def discreteNerveEdge {C : Type u} [SmallCategory C] {a b : MappingQuiver (discreteNerve C)}
    (m : (discreteNerve C).MappingSpace a b) : (nerve C).Edge a b :=
  SSet.Edge.mk m.1.2.1 (discreteNerve_mappingSpace_spec m).2.1
    (discreteNerve_mappingSpace_spec m).2.2

/-- The class in `π₀ Map(a, b)` of an edge `a → b` of the nerve of `C`. -/
def discreteNerveCls {C : Type u} [SmallCategory C] {a b : MappingQuiver (discreteNerve C)}
    (e : (nerve C).Edge a b) : a ⟶ b :=
  cls (discreteNerve C) e.edge (Prod.ext e.src_eq e.tgt_eq)

/-- Every class of `π₀ Map(a, b)` of the discrete nerve is the class of an edge of the nerve. -/
theorem exists_discreteNerveCls {C : Type u} [SmallCategory C]
    {a b : MappingQuiver (discreteNerve C)} (u : a ⟶ b) :
    ∃ e : (nerve C).Edge a b, u = discreteNerveCls e := by
  change ZerothHomotopy _ at u
  induction u with
  | mk m =>
  obtain ⟨hγ, h₁, h₀⟩ := discreteNerve_mappingSpace_spec m
  refine ⟨discreteNerveEdge m, congrArg ZerothHomotopy.mk (Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => ?_) (Prod.ext rfl (Subsingleton.elim _ _))))⟩
  exact (hγ t).trans (Prod.ext h₁ h₀).symm

/-- An edge equal to the edge of `e` represents the class of `e`. -/
theorem isClassOf_discreteNerveCls {C : Type u} [SmallCategory C]
    {a b : MappingQuiver (discreteNerve C)} (e : (nerve C).Edge a b)
    {f : (discreteNerve C) _⦋1⦌} (hf : f = e.edge) :
    (discreteNerve C).IsClassOf f (discreteNerveCls e) := by
  subst hf
  exact ⟨Prod.ext e.src_eq e.tgt_eq, rfl⟩

/-- The morphism of `C` carried by a class of `π₀ Map(a, b)` of the discrete nerve of `C`. -/
def discreteNerveHom {C : Type u} [SmallCategory C] {a b : MappingQuiver (discreteNerve C)}
    (u : a ⟶ b) : nerveEquiv (C := C) a ⟶ nerveEquiv b :=
  ZerothHomotopy.lift (fun m => nerve.homEquiv (discreteNerveEdge m)) (fun m m' γ => by
    have : DiscreteTopology ((discreteNerve C) _⦋1⦌) := ⟨rfl⟩
    have he : m.1.2.1 = m'.1.2.1 := eq_of_mk_eq (ZerothHomotopy.sound γ) (fun w => w.1.2.1)
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    exact congrArg nerve.homEquiv (SSet.Edge.ext he)) u

/-- The class of an edge of the nerve carries the morphism of that edge. -/
theorem discreteNerveHom_cls {C : Type u} [SmallCategory C]
    {a b : MappingQuiver (discreteNerve C)} (e : (nerve C).Edge a b) :
    discreteNerveHom (discreteNerveCls e) = nerve.homEquiv e :=
  congrArg nerve.homEquiv (SSet.Edge.ext rfl)

/-- A class of `π₀ Map(a, b)` of the discrete nerve is fixed by the morphism it carries. -/
theorem discreteNerveHom_injective {C : Type u} [SmallCategory C]
    {a b : MappingQuiver (discreteNerve C)} :
    Function.Injective (discreteNerveHom (C := C) (a := a) (b := b)) := by
  intro u v huv
  obtain ⟨e, rfl⟩ := exists_discreteNerveCls u
  obtain ⟨e', rfl⟩ := exists_discreteNerveCls v
  rw [discreteNerveHom_cls, discreteNerveHom_cls] at huv
  rw [nerve.homEquiv.injective huv]

/-- The prefunctor from the mapping quiver of the discrete nerve of `C` to `C`. -/
def discreteNervePrefunctor (C : Type u) [SmallCategory C] :
    MappingQuiver (discreteNerve C) ⥤q C where
  obj a := nerveEquiv (C := C) a
  map u := discreteNerveHom u

/-- Level `0` of the discrete nerve of the poset `{0 < 1}` has exactly two points, the objects of
`Fin 2`. With level `1` (three points, `card_levels_one_nerve_finTwo`) this fixes the index: the
level `X _⦋n⦌` is `X` evaluated at `⦋n⦌`, not at `⦋n + 1⦌`.
Catalogue: qt-def-levels-of-a-segal-space. -/
theorem card_levels_zero_nerve_finTwo :
    Nat.card ((nerve (Fin 2) ⋙ TopCat.discrete) _⦋0⦌) = 2 := by
  have e : ComposableArrows (Fin 2) 0 ≃ Fin 2 :=
    { toFun := fun F => F.obj' 0
      invFun := fun i => ComposableArrows.mk₀ i
      left_inv := fun F => ComposableArrows.ext₀ rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_fin 2))

/-- Level `1` of the discrete nerve of the poset `{0 < 1}` has exactly three points, the arrows
`0 ≤ 0`, `0 ≤ 1`, `1 ≤ 1` of the poset, the two identities included. With level `0` (two points,
`card_levels_zero_nerve_finTwo`) this fixes the index: the level `X _⦋1⦌` is `X` evaluated at
`⦋1⦌`, not at `⦋0⦌`.
Catalogue: qt-def-levels-of-a-segal-space. -/
theorem card_levels_one_nerve_finTwo :
    Nat.card ((nerve (Fin 2) ⋙ TopCat.discrete) _⦋1⦌) = 3 := by
  have e : ComposableArrows (Fin 2) 1 ≃ {p : Fin 2 × Fin 2 // p.1 ≤ p.2} :=
    { toFun := fun F => ⟨(F.obj' 0, F.obj' 1), leOfHom (F.map' 0 1)⟩
      invFun := fun p => ComposableArrows.mk₁ (homOfLE p.2)
      left_inv := fun F => ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  refine (Nat.card_congr e).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide

end SegalSpaceSanity
