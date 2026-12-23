import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.StrictHom
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CompletionDescent
import Canon.TensorCat.TC.Presentation.Proofs.Strings.StrictLabels

/-!
# Labelled cells that exhaust a space

Labels for the cells of every dimension are given by a type of labels of objects and, for every two
of them, labels for the cells between these.  Labelled cells exhaust a multi-simplicial space when
in every dimension they meet all path components and in the last one they are in bijection with the
components, which are contractible.  This passes along levelwise weak equivalences and completions
and between universes.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Cells`: labelled cells.
* `ComparisonTheorems.TCPresentation.Cells.IsExhaustive`: they exhaust a space.
-/

universe a b c u

noncomputable section

open CategoryTheory Canon Canon.MultiSimplicialSpace
open BraidedDualizability.BrTensModel.Small (UTrans UHom)
open BraidedDualizability.BrTensModel (IsStrictLabelMap)

namespace ComparisonTheorems.TCPresentation

/-- Labels for the cells of a space with `n` directions. -/
inductive CellLabels : ℕ → Type (u + 1)
  /-- Labels for the points. -/
  | last (O : Type u) : CellLabels 0
  /-- Labels for the objects and for the cells between any two of them. -/
  | cons {n : ℕ} (O : Type u) (H : O → O → CellLabels n) : CellLabels (n + 1)

/-- An assignment of cells to labels. -/
def Cells : {n : ℕ} → CellLabels.{u} n → MultiSimplicialSpace.{a} n → Type (max u a)
  | _, .last O, X => O → X.Object
  | _, .cons O H, X => Σ f : O → X.Object, ∀ i j, Cells (H i j) (Hom (f i) (f j))

namespace Cells

/-- The images of cells. -/
def map : {n : ℕ} → {I : CellLabels.{u} n} → {X : MultiSimplicialSpace.{a} n} →
    {Y : MultiSimplicialSpace.{b} n} → UTrans X Y → Cells I X → Cells I Y
  | _, .last _, _, _, T, c => fun i ↦ onObject T (c i)
  | _, .cons _ _, _, _, T, c =>
    ⟨fun i ↦ onObject T (c.1 i), fun i j ↦ map (strictHom T _ _) (c.2 i j)⟩

/-- The images of cells along a composite. -/
theorem map_comp : ∀ {n : ℕ} {I : CellLabels.{u} n} {X : MultiSimplicialSpace.{a} n}
    {Y : MultiSimplicialSpace.{b} n} {Z : MultiSimplicialSpace.{c} n} (S : UTrans X Y)
    (T : UTrans Y Z) (c : Cells I X), c.map (compTrans S T) = (c.map S).map T
  | _, .last _, _, _, _, _, _, _ => rfl
  | _, .cons _ _, _, _, _, S, T, c => congrArg (Sigma.mk _) (funext fun i ↦ funext fun j ↦
      map_comp (strictHom S _ _) (strictHom T _ _) (c.2 i j))

/-- Cells exhaust a space: those of every dimension meet all path components, and those of the
last one are in bijection with the components, which are contractible. -/
def IsExhaustive : {n : ℕ} → {I : CellLabels.{u} n} → {X : MultiSimplicialSpace.{a} n} →
    Cells I X → Prop
  | _, .last _, _, c => (Function.Bijective fun i ↦ SSet.π₀.mk (c i)) ∧
      ∀ i, Canon.IsWeakEquivalence
        (Limits.terminal.from (componentsSubcomplex _ {SSet.π₀.mk (c i)} : SSet))
  | _, .cons _ _, _, c => (Function.Surjective fun i ↦ SSet.π₀.mk (c.1 i)) ∧
      ∀ i j, IsExhaustive (c.2 i j)

/-- The ends of the cells between labelled cells are Kan fibrations in every dimension. -/
def HasFibrantEnds : {n : ℕ} → {I : CellLabels.{u} n} → {X : MultiSimplicialSpace.{a} n} →
    Cells I X → Prop
  | _, .last _, _, _ => True
  | _, .cons _ _, X, c =>
    MultiSimplicialSpace.HasFibrantEnds X ∧ ∀ i j, HasFibrantEnds (c.2 i j)

/-- Cells whose images exhaust a space have images that exhaust the target of a strict label
map. -/
theorem IsExhaustive.of_isStrictLabelMap : ∀ {n : ℕ} {I : CellLabels.{u} n}
    {W X Z : MultiSimplicialSpace.{a} n} {incl : W ⟶ X} {φ : W ⟶ Z} (_ : IsInjectivelyFibrant X)
    (_ : IsStrictLabelMap incl φ) {c : Cells I W} (_ : (c.map (ofHom incl)).IsExhaustive),
    (c.map (ofHom φ)).IsExhaustive
  | _, .last _, _, _, _, _, _, hX, h, _, hc =>
    ⟨h.bijective_π₀_mk hc.1, fun i ↦ h.isWeakEquivalence_component hX _ (hc.2 i)⟩
  | _, .cons _ _, _, _, _, _, _, hX, h, _, hc => ⟨h.surjective_π₀_mk hc.1, fun i j ↦
      of_isStrictLabelMap (isInjectivelyFibrant_hom _ _ hX) (h.mapHom _ _) (hc.2 i j)⟩

/-- Cells that exhaust a space with fibrant ends have images that exhaust an injectively fibrant
space weakly equivalent to it. -/
theorem IsExhaustive.map_of_isLevelwiseWeakEquivalence : ∀ {n : ℕ} {I : CellLabels.{u} n}
    {X Y : MultiSimplicialSpace.{a} n} {φ : X ⟶ Y} (_ : ∀ k, SSet.KanComplex (X.obj k))
    (_ : IsInjectivelyFibrant Y) (_ : IsLevelwiseWeakEquivalence φ) {c : Cells I X}
    (_ : c.HasFibrantEnds) (_ : c.IsExhaustive), (c.map (ofHom φ)).IsExhaustive
  | _, .last _, _, _, φ, hX, hY, hφ, c, _, hc => by
    refine ⟨⟨fun i j h ↦ hc.1.1 ((π₀_mk_map_iff hφ).1 h), fun z ↦ ?_⟩, fun i ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := z.mk_surjective
      obtain ⟨x, hx⟩ := exists_π₀_mk_map hφ z
      obtain ⟨i, hi⟩ := hc.1.2 (SSet.π₀.mk x)
      exact ⟨i, (π₀_mk_map _ hi).trans hx⟩
    · have := hX (.op (MultiSimplex.zero 0))
      have := hY.kanComplex_obj (.op (MultiSimplex.zero 0))
      exact TensorMoritaCells.isWeakEquivalence_terminal_componentsSubcomplex (hφ _) _ (hc.2 i)
  | _, .cons _ _, _, _, φ, hX, hY, hφ, c, hE, hc => by
    refine ⟨fun z ↦ ?_, fun i j ↦ map_of_isLevelwiseWeakEquivalence (kanComplex_hom hE.1 _ _)
      (isInjectivelyFibrant_hom _ _ hY)
      (isLevelwiseWeakEquivalence_mapHom_of_fibrant hφ hX hE.1 hY _ _) (hE.2 i j) (hc.2 i j)⟩
    obtain ⟨z, rfl⟩ := z.mk_surjective
    obtain ⟨x, hx⟩ := exists_π₀_mk_map hφ z
    obtain ⟨i, hi⟩ := hc.1 (SSet.π₀.mk x)
    exact ⟨i, (π₀_mk_map _ hi).trans hx⟩

end Cells

section Universes

/-- The simplices of the terminal simplicial set of one dimension. -/
abbrev uniqueTerminal (m : SimplexCategoryᵒᵖ) : Unique ((⊤_ SSet.{a}).obj m) :=
  Limits.Types.isTerminalEquivUnique _
    (Limits.terminalIsTerminal.isTerminalObj ((evaluation _ _).obj m) _)

/-- A component that a bijective family takes to a contractible one is contractible. -/
theorem isWeakEquivalence_component_of_uhom {K : SSet.{a}} {L : SSet.{b}} {S : UHom K L}
    (hS : ∀ m, Function.Bijective (S.app m)) {x : K.obj (.op (.mk 0))} (h : Canon.IsWeakEquivalence
      (Limits.terminal.from (componentsSubcomplex L {SSet.π₀.mk (S.app _ x)} : SSet))) :
    Canon.IsWeakEquivalence
      (Limits.terminal.from (componentsSubcomplex K {SSet.π₀.mk x} : SSet)) := by
  let R : UHom (componentsSubcomplex L {SSet.π₀.mk (S.app _ x)} : SSet)
      (componentsSubcomplex K {SSet.π₀.mk x} : SSet) :=
    { app m σ := ⟨(S.inv hS).app m σ.1, fun i ↦ (S.inv hS).π₀_mk_eq
        ((S.inv hS).naturality _ _) ((hS _).1 (S.app_inv hS _ _)) (σ.2 i)⟩
      naturality g σ := Subtype.ext ((S.inv hS).naturality g σ.1) }
  let T : UHom (⊤_ SSet.{b}) (⊤_ SSet.{a}) :=
    { app m _ := (uniqueTerminal m).default
      naturality _ _ := (uniqueTerminal _).eq_default _ ▸ rfl }
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_of_uhom (S := R) (T := T)
    (fun m ↦ ⟨fun σ τ e ↦ Subtype.ext ?_, fun τ ↦ ?_⟩)
    (fun m ↦ ?_) (fun m σ ↦ ?_) ((HigherCat.Bridge.isWeakEquivalence_iff _).1 h))
  · exact (Equiv.ofBijective _ (hS m)).symm.injective (congrArg Subtype.val e)
  · exact ⟨⟨S.app m τ.1, fun i ↦ S.π₀_mk_eq (S.naturality _ _) rfl (τ.2 i)⟩,
      Subtype.ext ((hS m).1 (S.app_inv hS m _))⟩
  · have := uniqueTerminal.{a} m
    have := uniqueTerminal.{b} m
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  · have := uniqueTerminal.{a} m
    exact Subsingleton.elim _ _

/-- A bijective family is bijective on path components of objects. -/
theorem π₀_mk_onObject_iff {n : ℕ} {X : MultiSimplicialSpace.{a} n}
    {Y : MultiSimplicialSpace.{b} n} {T : UTrans X Y} (hT : T.IsBijective) {x y : X.Object} :
    SSet.π₀.mk (onObject T x) = SSet.π₀.mk (onObject T y) ↔ SSet.π₀.mk x = SSet.π₀.mk y :=
  ⟨((T.app _).inv (hT _)).π₀_mk_eq ((hT _ _).1 ((T.app _).app_inv (hT _) _ _))
    ((hT _ _).1 ((T.app _).app_inv (hT _) _ _)), (T.app _).π₀_mk_eq rfl rfl⟩

/-- Cells exhaust a space when their images under a bijective family do. -/
theorem Cells.IsExhaustive.of_isBijective : ∀ {n : ℕ} {I : CellLabels.{u} n}
    {X : MultiSimplicialSpace.{a} n} {Y : MultiSimplicialSpace.{b} n} {T : UTrans X Y}
    (_ : T.IsBijective) {c : Cells I X} (_ : (c.map T).IsExhaustive), c.IsExhaustive
  | _, .last _, _, _, T, hT, c, hc => by
    refine ⟨⟨fun i j h ↦ hc.1.1 ((π₀_mk_onObject_iff hT).2 h), fun z ↦ ?_⟩,
      fun i ↦ isWeakEquivalence_component_of_uhom (hT _) (hc.2 i)⟩
    obtain ⟨z, rfl⟩ := z.mk_surjective
    obtain ⟨i, hi⟩ := hc.1.2 (SSet.π₀.mk (onObject T z))
    exact ⟨i, (π₀_mk_onObject_iff hT).1 hi⟩
  | _, .cons _ _, _, _, T, hT, c, hc => by
    refine ⟨fun z ↦ ?_, fun i j ↦ of_isBijective (isBijective_strictHom hT _ _) (hc.2 i j)⟩
    obtain ⟨z, rfl⟩ := z.mk_surjective
    obtain ⟨i, hi⟩ := hc.1 (SSet.π₀.mk (onObject T z))
    exact ⟨i, (π₀_mk_onObject_iff hT).1 hi⟩

end Universes

end ComparisonTheorems.TCPresentation
