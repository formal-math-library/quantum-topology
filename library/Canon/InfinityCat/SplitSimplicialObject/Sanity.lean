/-
Tests for split simplicial and cosimplicial objects.
-/
import Canon.InfinityCat.SplitSimplicialObject
import Canon.Lemmas.InfinityCat.BotDelta
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.Monadicity.OppositeCones
import Canon.Lemmas.InfinityCat.Monadicity.SplitInvariance
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.SplitAugmented
import Mathlib.AlgebraicTopology.SimplexCategory.Rev
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for split simplicial objects

In `Δ₋∞` every map fixes the least element, so the order with one element is initial and the
constant map at `1` of the order with two elements is missing; `addBot` is the subcategory of
the maps that send only the least element to it.  With the empty order adjoined this is all of
`Δ₊`, which has the same objects as `Δ₋∞`.  Reversal of the orders turns `Δ₋∞` into the category of
the orders with a greatest element.

The simplicial set of chains in a preorder, a simplicial object of types, is split when the
preorder has a least element and is not split for two elements below a third.  A constant object
is split, also after every functor, and a split object has a colimit that every functor preserves.
The universal cover `EG`, for the group `G` of order two, is split once the action is forgotten,
and not before.  In an ∞-category being split depends only on the equivalence class, a split object
has a geometric realisation that every functor preserves, and in an ∞-groupoid every simplicial
object is split.  The cosimplicial set `[n] ↦ [n + 1]` is split and `[n] ↦ [n]` is not.  A
cosimplicial object is split when it is split as a simplicial object of the opposite category, and
then it has a limit that every functor preserves, in an ∞-category too.
-/

namespace InfinityCat.SplitSimplicialObjectSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

/-! ### The category `Δ₋∞` -/

/-- Every map fixes the least element. -/
theorem hom_apply_zero {X Y : BotDelta.{u}} (f : X ⟶ Y) : (f.1 0).toOrderHom 0 = 0 :=
  f.2

/-- The constant map at `1` of the order with two elements is not a morphism. -/
theorem not_exists_hom_const_one :
    ¬ ∃ f : BotDelta.addBot.{u}.obj (DeltaN.of fun _ => ⦋0⦌) ⟶
        BotDelta.addBot.obj (DeltaN.of fun _ => ⦋0⦌),
      ∀ i, ((f.1 0).toOrderHom i : ℕ) = 1 := by
  rintro ⟨f, hf⟩
  have h := hf 0
  rw [hom_apply_zero f] at h
  exact zero_ne_one h

/-- The order with one element maps uniquely to every object. -/
theorem subsingleton_hom_from_point (Y : BotDelta.{u}) :
    Subsingleton ((show BotDelta.{u} from ULift.up fun _ => ⦋0⦌) ⟶ Y) :=
  ⟨fun f g => BotDelta.isInitialAugmentation.hom_ext f g⟩

/-- The order with one element maps to every object. -/
theorem nonempty_hom_from_point (Y : BotDelta.{u}) :
    Nonempty ((show BotDelta.{u} from ULift.up fun _ => ⦋0⦌) ⟶ Y) :=
  ⟨BotDelta.isInitialAugmentation.to Y⟩

/-- Adjoining a least element keeps it and shifts the other vertices up by one. -/
theorem addBot_map_apply {X Y : DeltaN.{u} 1} (g : X ⟶ Y) :
    ((BotDelta.addBot.map g).1 0).toOrderHom 0 = 0 ∧
      ∀ i : Fin ((X.shape 0).len + 1),
        (((BotDelta.addBot.map g).1 0).toOrderHom i.succ : ℕ) =
          ((g 0).toOrderHom i : ℕ) + 1 :=
  ⟨rfl, fun _ => rfl⟩

/-- The new element is new: the inclusion shifts sizes by one. -/
theorem addBot_obj_len (X : DeltaN.{u} 1) :
    (((BotDelta.addBot.obj X).toDeltaN).shape 0).len = (X.shape 0).len + 1 :=
  rfl

/-- `Δ` is a subcategory of `Δ₋∞`: the inclusion is faithful. -/
theorem addBot_map_injective {X Y : DeltaN.{u} 1} (g g' : X ⟶ Y)
    (h : BotDelta.addBot.map g = BotDelta.addBot.map g') : g = g' := by
  refine funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  obtain rfl := Subsingleton.elim k 0
  have h' := congrArg (fun f => ((f.1 0).toOrderHom i.succ : ℕ)) h
  exact Fin.ext (Nat.succ.inj h')

/-- The maps of `Δ` are those under which only the least element goes to the least element. -/
theorem mem_range_addBot_map_iff {X Y : DeltaN.{u} 1}
    (f : BotDelta.addBot.obj X ⟶ BotDelta.addBot.obj Y) :
    (∃ g, BotDelta.addBot.map g = f) ↔
      ∀ i : Fin ((X.shape 0).len + 1), ((f.1 0).toOrderHom i.succ : ℕ) ≠ 0 := by
  constructor
  · rintro ⟨g, rfl⟩ i
    exact Nat.succ_ne_zero _
  · intro hf
    let F : Fin ((X.shape 0).len + 1 + 1) →o Fin ((Y.shape 0).len + 1 + 1) := (f.1 0).toOrderHom
    have hne : ∀ i, F (Fin.succ i) ≠ 0 := fun i h => hf i (congrArg Fin.val h)
    let g : Fin ((X.shape 0).len + 1) →o Fin ((Y.shape 0).len + 1) :=
      { toFun := fun i => (F i.succ).pred (hne i)
        monotone' := fun i j h =>
          Fin.pred_le_pred_iff.2 (F.monotone (Fin.succ_le_succ_iff.2 h)) }
    refine ⟨fun k => Subsingleton.elim 0 k ▸ SimplexCategory.Hom.mk g, Subtype.ext ?_⟩
    refine funext fun k => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    obtain rfl := Subsingleton.elim k 0
    induction i using Fin.cases with
    | zero => exact f.2.symm
    | succ i => exact Fin.succ_pred (F i.succ) (hne i)

/-- The object `[-1]`: the least element may stand alone. -/
theorem exists_len_zero : ∃ X : BotDelta.{u}, (X.toDeltaN.shape 0).len = 0 :=
  ⟨ULift.up fun _ => ⦋0⦌, rfl⟩

/-- The inclusion of the orders with the empty order adjoined, the augmented simplex category, into
`Δ₋∞`: the empty order becomes the least element alone. -/
def fromAugmented : WithInitial (DeltaN.{u} 1) ⥤ BotDelta.{u} :=
  WithInitial.lift (Z := BotDelta.augmentation) BotDelta.addBot
    (fun _ => BotDelta.isInitialAugmentation.to _)
    fun _ _ _ => BotDelta.isInitialAugmentation.hom_ext _ _

/-- `Δ₊` and `Δ₋∞` have the same objects. -/
theorem fromAugmented_obj_bijective : Function.Bijective fromAugmented.{u}.obj := by
  constructor
  · rintro (a | _) (b | _) h
    · exact congrArg WithInitial.of (BotDelta.addBot_obj_injective h)
    · exact (Nat.succ_ne_zero _
        (congrArg (fun Z : BotDelta.{u} => (Z.toDeltaN.shape 0).len) h)).elim
    · exact (Nat.succ_ne_zero _
        (congrArg (fun Z : BotDelta.{u} => (Z.toDeltaN.shape 0).len) h.symm)).elim
    · rfl
  · intro Y
    obtain ⟨n, hn⟩ : ∃ n, n = (Y.toDeltaN.shape 0).len := ⟨_, rfl⟩
    cases n with
    | zero => exact ⟨.star, ULift.ext _ _ (funext fun k => by
        obtain rfl := Subsingleton.elim k 0
        exact SimplexCategory.ext hn)⟩
    | succ n => exact ⟨.of (DeltaN.of fun _ => ⦋n⦌), ULift.ext _ _ (funext fun k => by
        obtain rfl := Subsingleton.elim k 0
        exact SimplexCategory.ext hn)⟩

/-- `Δ₊` is the subcategory of `Δ₋∞` of the maps under which only the least element goes to the
least element. -/
theorem mem_range_fromAugmented_map_iff {A B : WithInitial (DeltaN.{u} 1)}
    (f : fromAugmented.obj A ⟶ fromAugmented.obj B) :
    (∃ g, fromAugmented.map g = f) ↔ ∀ i, (f.1 0).toOrderHom i = 0 → i = 0 := by
  rcases A with a | _
  · rcases B with b | _
    · refine (mem_range_addBot_map_iff (X := a) (Y := b) f).trans
        ⟨fun h i hi => ?_, fun h i hi => ?_⟩
      · induction i using Fin.cases with
        | zero => rfl
        | succ i => exact absurd (congrArg Fin.val hi) (h i)
      · exact Fin.succ_ne_zero i (h i.succ (Fin.ext hi))
    · refine ⟨fun ⟨g, _⟩ => (WithInitial.false_of_to_star g).elim, fun h => ?_⟩
      have h' := h (Fin.succ (0 : Fin ((a.shape 0).len + 1))) (Subsingleton.elim (α := Fin 1) _ _)
      exact absurd h' (Fin.succ_ne_zero _)
  · exact ⟨fun _ i _ => Subsingleton.elim (α := Fin 1) i 0, fun _ =>
      ⟨WithInitial.starInitial.to B, BotDelta.isInitialAugmentation.hom_ext _ _⟩⟩

/-- The inclusion of `Δ₊` is faithful. -/
theorem fromAugmented_map_injective {A B : WithInitial (DeltaN.{u} 1)} :
    Function.Injective (fromAugmented.map : (A ⟶ B) → _) := by
  intro g g' h
  rcases A with a | _
  · rcases B with b | _
    · exact addBot_map_injective (X := a) (Y := b) g g' h
    · exact (WithInitial.false_of_to_star g).elim
  · exact WithInitial.starInitial.hom_ext _ _

/-- Finite orders with a greatest element: `⟨n⟩` is the order `[n]`, with `n` in the role of
`∞`. -/
structure TopDelta : Type where
  /-- The order. -/
  order : SimplexCategory

/-- The monotone maps that preserve the greatest element. -/
instance : Category.{0} TopDelta where
  Hom A B := { φ : A.order ⟶ B.order // φ.toOrderHom (Fin.last _) = Fin.last _ }
  id A := ⟨𝟙 _, rfl⟩
  comp φ ψ := ⟨φ.1 ≫ ψ.1, (congrArg ψ.1.toOrderHom φ.2).trans ψ.2⟩

/-- Reversal of the order, from the orders with a least to those with a greatest element. -/
def reversal : BotDelta.{u} ⥤ TopDelta where
  obj A := ⟨SimplexCategory.rev.obj (A.toDeltaN.shape 0)⟩
  map f := ⟨SimplexCategory.rev.map (f.1 0), by
    rw [SimplexCategory.rev_map_apply, Fin.rev_last]
    exact (congrArg Fin.rev f.2).trans (Fin.rev_zero _)⟩
  map_id _ := Subtype.ext (SimplexCategory.rev.map_id _)
  map_comp _ _ := Subtype.ext (SimplexCategory.rev.map_comp _ _)

/-- Reversal of the order is an equivalence of `Δ₋∞` with the category `Δ_∞` of the orders with a
greatest element. -/
theorem isEquivalence_reversal : reversal.{u}.IsEquivalence where
  faithful := ⟨fun {A B f g} h => Subtype.ext (funext fun k => by
    obtain rfl := Subsingleton.elim k 0
    exact SimplexCategory.rev.map_injective (congrArg Subtype.val h))⟩
  full := ⟨fun {A B} g => by
    obtain ⟨φ, hφ⟩ := SimplexCategory.rev.map_surjective
      (X := A.toDeltaN.shape 0) (Y := B.toDeltaN.shape 0) g.1
    refine ⟨⟨fun k => Subsingleton.elim 0 k ▸ φ, ?_⟩, Subtype.ext hφ⟩
    have h : (φ.toOrderHom (Fin.rev (Fin.last _))).rev = Fin.last _ :=
      (congrArg (fun ψ : A.toDeltaN.shape 0 ⟶ B.toDeltaN.shape 0 =>
        ψ.toOrderHom (Fin.last _)) hφ).trans g.2
    rw [Fin.rev_eq_iff, Fin.rev_last, Fin.rev_last] at h
    exact h⟩
  essSurj := ⟨fun Y => ⟨ULift.up fun _ => Y.order, ⟨Iso.refl _⟩⟩⟩

/-! ### Simplicial objects -/

variable {X Y : SSet.{u}}

/-- In the nerve of a category the simplicial objects are the functors on `Δᵒᵖ`. -/
theorem exists_functor_simplicialObjectIn {D : Type u} [Category.{0} D]
    (U : SimplicialObjectIn (nerve D)) :
    ∃ F : (DeltaN.{u} 1)ᵒᵖ ⥤ D, nerveMap F = U :=
  ⟨_, nerveMap_functorOfNerveMap U⟩

/-- In the nerve of a category the cosimplicial objects are the functors on `Δ`. -/
theorem exists_functor_cosimplicialObjectIn {D : Type u} [Category.{0} D]
    (U : CosimplicialObjectIn (nerve D)) :
    ∃ F : DeltaN.{u} 1 ⥤ D, nerveMap F = U :=
  ⟨_, nerveMap_functorOfNerveMap U⟩

/-- In the nerve of a category the morphisms of simplicial objects are the natural
transformations. -/
theorem existsUnique_natTrans_simplicialObjectIn {D : Type u} [Category.{0} D]
    {F G : (DeltaN.{u} 1)ᵒᵖ ⥤ D} (H : NDelta.{u} 1 ⊗ Δ[1] ⟶ nerve D)
    (h₀ : ι₀ ≫ H = nerveMap F) (h₁ : ι₁ ≫ H = nerveMap G) :
    ∃! α : F ⟶ G, nerveHomotopy α = H :=
  ⟨_, (eq_nerveHomotopy H h₀ h₁).symm, fun _ h =>
    nerveHomotopy_injective (h.trans (eq_nerveHomotopy H h₀ h₁))⟩

/-- A constant simplicial object is split. -/
theorem isSplitSimplicialObject_const (x : X _⦋0⦌) :
    IsSplitSimplicialObject (SSet.const (X := NDelta.{u} 1) x) :=
  ⟨SSet.const x, comp_const _ _⟩

/-- In the nerve of a category a split simplicial object has a colimit, and every functor of
categories preserves it. -/
theorem exists_isColimitCocone_of_isSplit {D : Type u} [Category.{0} D]
    {U : SimplicialObjectIn (nerve D)} (hU : IsSplitSimplicialObject U) :
    ∃ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ nerve D) (x : (nerve D) _⦋0⦌),
      ι₀ ≫ h = U ∧ IsColimitCocone h x ∧
        ∀ {E : Type u} [Category.{0} E] (F : D ⥤ E),
          IsColimitCocone (h ≫ nerveMap F) ((nerveMap F).app _ x) := by
  obtain ⟨W, rfl⟩ := hU
  obtain ⟨Φ, rfl⟩ : ∃ Φ : BotDelta.{u}ᵒᵖ ⥤ D, nerveMap Φ = W :=
    ⟨_, nerveMap_functorOfNerveMap W⟩
  have hT : Limits.IsTerminal (op BotDelta.augmentation.{u}) :=
    Limits.terminalOpOfInitial BotDelta.isInitialAugmentation
  have : (BotDelta.addBot.{u}.op).Final :=
    Functor.final_of_adjunction BotDelta.adjunction.op
  let c := (Limits.coconeOfDiagramTerminal hT Φ).whisker BotDelta.addBot.{u}.op
  have hc : ∀ {E : Type u} [Category.{0} E] (F : D ⥤ E),
      Nonempty (Limits.IsColimit (F.mapCocone c)) := fun F =>
    ⟨((Functor.Final.isColimitWhiskerEquiv BotDelta.addBot.{u}.op _).symm
      (Limits.colimitOfDiagramTerminal hT (Φ ⋙ F))).ofIsoColimit
        (Limits.Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)⟩
  refine ⟨nerveCocone c, nerveEquiv.symm c.pt, ι₀_nerveCocone c, ?_, fun F => ?_⟩
  · obtain ⟨h⟩ := hc (𝟭 D)
    exact (isColimitCocone_nerveCocone_iff c).2
      ⟨h.ofIsoColimit (Limits.Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)⟩
  · have hv : (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm c.pt) =
        nerveEquiv.symm (F.mapCocone c).pt := nerveEquiv.injective rfl
    exact (iff_of_eq (congrArg₂ IsColimitCocone (nerveCocone_comp_nerveMap c F) hv)).2
      ((isColimitCocone_nerveCocone_iff (F.mapCocone c)).2 (hc F))

/-- Split objects are split after every functor. -/
theorem isGSplit_of_isSplit (G : X ⟶ Y) {V : SimplicialObjectIn X}
    (hV : IsSplitSimplicialObject V) : IsGSplit G V := by
  obtain ⟨W, hW⟩ := hV
  exact ⟨W ≫ G, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) hW)⟩

/-- A constant simplicial object is split after every functor. -/
theorem isGSplit_of_const {X Y : SSet.{u}} (G : X ⟶ Y) (x : X _⦋0⦌) :
    IsGSplit G (SSet.const (X := NDelta.{u} 1) x) :=
  isGSplit_of_isSplit G (isSplitSimplicialObject_const x)

/-- Split for the identity is split. -/
theorem isGSplit_id_iff (V : SimplicialObjectIn X) :
    IsGSplit (𝟙 X) V ↔ IsSplitSimplicialObject V := by
  rw [IsGSplit, Category.comp_id]

/-- For a constant functor every simplicial object is split. -/
theorem isGSplit_const (y : Y _⦋0⦌) (V : SimplicialObjectIn X) :
    IsGSplit (SSet.const (X := X) y) V := by
  rw [IsGSplit, comp_const]
  exact isSplitSimplicialObject_const y

/-- A simplicial object is split after `F` and `G` if and only if its image under `F` is
`G`-split. -/
theorem isGSplit_comp_iff {Z : SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) (V : SimplicialObjectIn X) :
    IsGSplit (F ≫ G) V ↔ IsGSplit G (V ≫ F) := by
  rw [IsGSplit, IsGSplit, Category.assoc]

/-- A functor is determined by its nerve. -/
theorem eq_of_nerveMap_eq {J D : Type u} [Category.{0} J] [Category.{0} D] {F F' : J ⥤ D}
    (h : nerveMap F = nerveMap F') : F = F' := by
  have key : ∀ G : J ⥤ D, functorOfNerveMap (nerveMap G) = G := fun G =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun j j' f =>
      (nerve.homEquiv_edgeMk_map_nerveMap f G).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [← key F, ← key F', h]

/-- The group of order two as a category with one object. -/
abbrev TwoElements : Type := CategoryTheory.SingleObj (Multiplicative (ZMod 2))

/-- A labelling of the orders by the group gives a functor on `Δ` with one object as value. -/
def ofLabels (s : DeltaN.{0} 1 → Multiplicative (ZMod 2)) : DeltaN.{0} 1 ⥤ TwoElements where
  obj _ := SingleObj.star _
  map {A B} _ := (s B * (s A)⁻¹ : Multiplicative (ZMod 2))
  map_id A := mul_inv_cancel (s A)
  map_comp {A B C} _ _ := show s C * (s A)⁻¹ = s C * (s B)⁻¹ * (s B * (s A)⁻¹) by
    rw [mul_assoc, inv_mul_cancel_left]

/-- The label of an order is the parity of its length. -/
def parity (A : DeltaN.{0} 1) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd ((A.shape 0).len : ZMod 2)

/-- One object carries many simplicial objects, as the faces may act on it. -/
theorem exists_nontrivial_simplicialObjectIn :
    ∃ X : SSet.{0}, Subsingleton (X _⦋0⦌) ∧ Nontrivial (SimplicialObjectIn X) := by
  refine ⟨nerve TwoElementsᵒᵖ,
    ⟨fun x y => ComposableArrows.ext₀ (Subsingleton.elim _ _)⟩,
    ⟨⟨nerveMap (ofLabels parity).op, nerveMap (ofLabels fun _ => 1).op, fun h => ?_⟩⟩⟩
  have h' := congrArg Quiver.Hom.unop (eq_of_heq (Functor.hcongr_hom (eq_of_nerveMap_eq h)
    (Quiver.Hom.op (show DeltaN.of (fun _ => ⦋0⦌) ⟶ DeltaN.of (fun _ => ⦋1⦌) from
      fun _ => SimplexCategory.const _ _ 0))))
  have h'' : (parity (DeltaN.of fun _ => ⦋1⦌) * (parity (DeltaN.of fun _ => ⦋0⦌))⁻¹ :
    Multiplicative (ZMod 2)) = 1 * 1⁻¹ := h'
  exact absurd h'' (by decide)

/-- One object carries many cosimplicial objects, as the cofaces may act on it. -/
theorem exists_nontrivial_cosimplicialObjectIn :
    ∃ X : SSet.{0}, Subsingleton (X _⦋0⦌) ∧ Nontrivial (CosimplicialObjectIn X) := by
  refine ⟨nerve TwoElements, ⟨fun x y => ComposableArrows.ext₀ (Subsingleton.elim _ _)⟩,
    ⟨⟨nerveMap (ofLabels parity), nerveMap (ofLabels fun _ => 1), fun h => ?_⟩⟩⟩
  have h' := eq_of_heq (Functor.hcongr_hom (eq_of_nerveMap_eq h)
    (show DeltaN.of (fun _ => ⦋0⦌) ⟶ DeltaN.of (fun _ => ⦋1⦌) from
      fun _ => SimplexCategory.const _ _ 0))
  have h'' : (parity (DeltaN.of fun _ => ⦋1⦌) * (parity (DeltaN.of fun _ => ⦋0⦌))⁻¹ :
    Multiplicative (ZMod 2)) = 1 * 1⁻¹ := h'
  exact absurd h'' (by decide)

/-- The simplicial set of chains in a preorder, as a functor on `Δᵒᵖ`. -/
def chains (P : Type) [Preorder P] : (DeltaN.{1} 1)ᵒᵖ ⥤ Type where
  obj A := Fin ((A.unop.shape 0).len + 1) →o P
  map f := ↾fun g => g.comp (f.unop 0).toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- With a least element adjoined to the index, the chains that start at the least element. -/
def pointedChains (P : Type) [Preorder P] [OrderBot P] : BotDelta.{1}ᵒᵖ ⥤ Type where
  obj A := Fin ((A.unop.toDeltaN.shape 0).len) →o P
  map {A B} f := ↾fun g =>
    { toFun := fun i => Fin.cases (motive := fun _ => P) ⊥ g ((f.unop.1 0).toOrderHom i.succ)
      monotone' := fun i j hij => by
        have h := (f.unop.1 0).toOrderHom.monotone (Fin.succ_le_succ_iff.2 hij)
        change Fin.cases (motive := fun _ => P) ⊥ g ((f.unop.1 0).toOrderHom i.succ) ≤
          Fin.cases (motive := fun _ => P) ⊥ g ((f.unop.1 0).toOrderHom j.succ)
        revert h
        generalize (f.unop.1 0).toOrderHom i.succ = a
        generalize (f.unop.1 0).toOrderHom j.succ = b
        intro h
        induction a using Fin.cases with
        | zero => exact bot_le
        | succ a =>
          induction b using Fin.cases with
          | zero => exact absurd h (not_le.2 (Fin.succ_pos a))
          | succ b => exact g.monotone (Fin.succ_le_succ_iff.1 h) }
  map_id A := by
    refine ConcreteCategory.hom_ext _ _ fun g => OrderHom.ext _ _ (funext fun i => ?_)
    rfl
  map_comp {A B C} f f' := by
    refine ConcreteCategory.hom_ext _ _ fun g => OrderHom.ext _ _ (funext fun i => ?_)
    change Fin.cases (motive := fun _ => P) ⊥ g
        ((f.unop.1 0).toOrderHom ((f'.unop.1 0).toOrderHom i.succ)) =
      Fin.cases (motive := fun _ => P) ⊥
        (fun j => Fin.cases (motive := fun _ => P) ⊥ g ((f.unop.1 0).toOrderHom j.succ))
        ((f'.unop.1 0).toOrderHom i.succ)
    induction ((f'.unop.1 0).toOrderHom i.succ) using Fin.cases with
    | zero => rw [f.unop.2]; rfl
    | succ j => rfl

/-- Example: restricted along the inclusion of `Δ`, the chains that start at the least element are
all chains. -/
theorem addBot_op_comp_pointedChains (P : Type) [Preorder P] [OrderBot P] :
    BotDelta.addBot.{1}.op ⋙ pointedChains P = chains P :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ConcreteCategory.hom_ext _ _ fun _ => OrderHom.ext _ _ (funext fun _ => rfl)

/-- The chains in a preorder with a least element form a split simplicial object. -/
theorem isSplitSimplicialObject_chains (P : Type) [Preorder P] [OrderBot P] :
    IsSplitSimplicialObject (X := nerve Type) (nerveMap (chains P)) :=
  ⟨nerveMap (pointedChains P), congrArg nerveMap (addBot_op_comp_pointedChains P)⟩

/-- Two elements below a third, the latter as `none`. -/
structure Cospan : Type where
  /-- The element, `none` being the greatest. -/
  val : Option Bool

instance : Preorder Cospan where
  le a b := a = b ∨ b.val = none
  le_refl _ := Or.inl rfl
  le_trans a b c := by
    rintro (rfl | hb) (rfl | hc) <;> simp_all

/-- The chains in two elements below a third do not form a split simplicial object. -/
theorem not_isSplitSimplicialObject_chains_cospan :
    ¬ IsSplitSimplicialObject (X := nerve Type) (nerveMap (chains Cospan)) := by
  rintro ⟨W, hW⟩
  obtain ⟨Φ, rfl⟩ : ∃ Φ : BotDelta.{1}ᵒᵖ ⥤ Type, nerveMap Φ = W :=
    ⟨_, nerveMap_functorOfNerveMap W⟩
  have e : BotDelta.addBot.{1}.op ⋙ Φ ≅ chains Cospan := eqToIso (eq_of_nerveMap_eq hW)
  let p0 : DeltaN.{1} 1 := DeltaN.of fun _ => ⦋0⦌
  let p1 : DeltaN.{1} 1 := DeltaN.of fun _ => ⦋1⦌
  let δ : Fin 2 → (p0 ⟶ p1) := fun i _ => SimplexCategory.δ i
  -- the composite with the augmentation, and the extra degeneracy
  let r₀ : BotDelta.addBot.obj p0 ⟶ BotDelta.addBot.obj p0 :=
    ⟨fun _ => SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩, rfl⟩
  let s : BotDelta.addBot.obj p1 ⟶ BotDelta.addBot.obj p0 :=
    ⟨fun _ => SimplexCategory.σ (0 : Fin 2), rfl⟩
  have e₀ : BotDelta.addBot.map (δ 0) ≫ s = 𝟙 _ := Subtype.ext (funext fun k => by
    ext i; fin_cases i <;> rfl)
  have e₁ : BotDelta.addBot.map (δ 1) ≫ s = r₀ := Subtype.ext (funext fun k => by
    ext i; fin_cases i <;> rfl)
  have e₂ : r₀ ≫ BotDelta.addBot.map (δ 0) = r₀ ≫ BotDelta.addBot.map (δ 1) :=
    Subtype.ext (funext fun k => by ext i; fin_cases i <;> rfl)
  let rr : (chains Cospan).obj (op p0) → (chains Cospan).obj (op p0) := fun x =>
    e.hom.app _ (Φ.map r₀.op (e.inv.app _ x))
  have hnat : ∀ (i : Fin 2) (y : Φ.obj (op (BotDelta.addBot.obj p1))),
      (chains Cospan).map (δ i).op (e.hom.app (op p1) y) =
        e.hom.app (op p0) (Φ.map (BotDelta.addBot.map (δ i)).op y) := fun i y =>
    (ConcreteCategory.congr_hom (e.hom.naturality (δ i).op) y).symm
  have hinv : ∀ (i : Fin 2) (y : (chains Cospan).obj (op p1)),
      e.inv.app (op p0) ((chains Cospan).map (δ i).op y) =
        Φ.map (BotDelta.addBot.map (δ i)).op (e.inv.app (op p1) y) := fun i y =>
    ConcreteCategory.congr_hom (e.inv.naturality (δ i).op) y
  have he : ∀ (A : (DeltaN.{1} 1)ᵒᵖ) (x : (chains Cospan).obj A),
      e.hom.app A (e.inv.app A x) = x := fun A x =>
    ConcreteCategory.congr_hom (e.inv_hom_id_app A) x
  let at₀ : Cospan → (chains Cospan).obj (op p0) := fun a => ⟨fun _ => a, fun _ _ _ => le_rfl⟩
  let r : Cospan → Cospan := fun a => DFunLike.coe (F := Fin 1 →o Cospan) (rr (at₀ a)) 0
  have hle : ∀ a, r a ≤ a := fun a => by
    let y := e.hom.app (op p1) (Φ.map s.op (e.inv.app _ (at₀ a)))
    have h0 : (chains Cospan).map (δ 0).op y = at₀ a := by
      refine (hnat 0 _).trans ?_
      change e.hom.app _ ((Φ.map s.op ≫ Φ.map (BotDelta.addBot.map (δ 0)).op) _) = _
      rw [← Φ.map_comp, ← op_comp, e₀, op_id, Φ.map_id]
      exact he _ _
    have h1 : (chains Cospan).map (δ 1).op y = rr (at₀ a) := by
      refine (hnat 1 _).trans ?_
      change e.hom.app _ ((Φ.map s.op ≫ Φ.map (BotDelta.addBot.map (δ 1)).op) _) = _
      rw [← Φ.map_comp, ← op_comp, e₁]
    have h0' : DFunLike.coe (F := Fin 2 →o Cospan) y 1 = a :=
      congrArg (fun g : Fin 1 →o Cospan => g 0) h0
    have h1' : DFunLike.coe (F := Fin 2 →o Cospan) y 0 = r a :=
      congrArg (fun g : Fin 1 →o Cospan => g 0) h1
    rw [← h1', ← h0']
    exact OrderHom.monotone (α := Fin 2) (β := Cospan) y (by decide)
  have heq : ∀ a b : Cospan, a ≤ b → r a = r b := fun a b hab => by
    let y : (chains Cospan).obj (op p1) :=
      { toFun := fun i : Fin 2 => if i = 0 then a else b
        monotone' := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all }
    have hb : (chains Cospan).map (δ 0).op y = at₀ b := OrderHom.ext _ _ (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      rfl)
    have ha : (chains Cospan).map (δ 1).op y = at₀ a := OrderHom.ext _ _ (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      rfl)
    have key : rr (at₀ a) = rr (at₀ b) := by
      rw [← ha, ← hb]
      change e.hom.app _ (Φ.map r₀.op (e.inv.app _ _)) = e.hom.app _ (Φ.map r₀.op (e.inv.app _ _))
      rw [hinv, hinv]
      change e.hom.app _ ((Φ.map (BotDelta.addBot.map (δ 1)).op ≫ Φ.map r₀.op) _) =
        e.hom.app _ ((Φ.map (BotDelta.addBot.map (δ 0)).op ≫ Φ.map r₀.op) _)
      rw [← Φ.map_comp, ← Φ.map_comp, ← op_comp, ← op_comp, e₂]
    exact congrArg (fun g : Fin 1 →o Cospan => g 0) key
  have hl : r ⟨some false⟩ = r ⟨some true⟩ :=
    (heq _ ⟨none⟩ (Or.inr rfl)).trans (heq _ ⟨none⟩ (Or.inr rfl)).symm
  rcases hle ⟨some false⟩ with h | h
  · rcases hle ⟨some true⟩ with h' | h'
    · exact Bool.false_ne_true
        (Option.some.inj (congrArg Cospan.val (h.symm.trans (hl.trans h'))))
    · exact Option.some_ne_none _ h'
  · exact Option.some_ne_none _ h

/-- An object split after a functor need not be split. -/
theorem exists_isGSplit_not_isSplit :
    ∃ (G : nerve Type ⟶ (Δ[0] : SSet.{1})) (V : SimplicialObjectIn (nerve Type)),
      IsGSplit G V ∧ ¬ IsSplitSimplicialObject V :=
  ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0), nerveMap (chains Cospan), isGSplit_const _ _,
    not_isSplitSimplicialObject_chains_cospan⟩

/-- A set with an action of the group of order two, given by an involution. -/
structure InvolutiveSet : Type 1 where
  /-- The elements. -/
  carrier : Type
  /-- The action of the generator. -/
  flip : carrier → carrier
  /-- The generator has order two. -/
  flip_flip : ∀ a, flip (flip a) = a

/-- The equivariant maps. -/
instance : Category.{0} InvolutiveSet where
  Hom A B := { f : A.carrier → B.carrier // ∀ a, f (A.flip a) = B.flip (f a) }
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun a => (congrArg g.1 (f.2 a)).trans (g.2 _)⟩

/-- The functor that forgets the action. -/
def forgetAction : InvolutiveSet ⥤ Type where
  obj A := A.carrier
  map f := ↾f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Two points, each below the other. -/
structure TwoPoints : Type where
  /-- Which of the two points. -/
  val : Bool

instance : Preorder TwoPoints where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

instance : OrderBot TwoPoints where
  bot := ⟨false⟩
  bot_le _ := trivial

/-- The universal cover `EG` of the classifying space of the group `G` of order two: the chains in
two isomorphic points, with the free action that exchanges them. -/
def universalCover : (DeltaN.{1} 1)ᵒᵖ ⥤ InvolutiveSet where
  obj A :=
    { carrier := Fin ((A.unop.shape 0).len + 1) →o TwoPoints
      flip := fun g => ⟨fun i => ⟨!(g i).val⟩, fun _ _ _ => trivial⟩
      flip_flip := fun g => OrderHom.ext _ _ (funext fun i =>
        congrArg TwoPoints.mk (Bool.not_not (g i).val)) }
  map f := ⟨fun g => g.comp (f.unop 0).toOrderHom, fun _ => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Example: `EG` is split once the action is forgotten. -/
theorem isGSplit_universalCover :
    IsGSplit (X := nerve InvolutiveSet) (Y := nerve Type) (nerveMap forgetAction)
      (nerveMap universalCover) :=
  isSplitSimplicialObject_chains TwoPoints

/-- Non-example: `EG` with its action is not split, as a splitting would give a fixed point. -/
theorem not_isSplitSimplicialObject_universalCover :
    ¬ IsSplitSimplicialObject (X := nerve InvolutiveSet) (nerveMap universalCover) := by
  rintro ⟨W, hW⟩
  obtain ⟨Φ, rfl⟩ : ∃ Φ : BotDelta.{1}ᵒᵖ ⥤ InvolutiveSet, nerveMap Φ = W :=
    ⟨_, nerveMap_functorOfNerveMap W⟩
  have e : BotDelta.addBot.{1}.op ⋙ Φ ≅ universalCover := eqToIso (eq_of_nerveMap_eq hW)
  let p0 : DeltaN.{1} 1 := DeltaN.of fun _ => ⦋0⦌
  let p1 : DeltaN.{1} 1 := DeltaN.of fun _ => ⦋1⦌
  let δ : Fin 2 → (p0 ⟶ p1) := fun i _ => SimplexCategory.δ i
  -- the map to the augmentation and back
  let r₀ : BotDelta.addBot.obj p0 ⟶ BotDelta.addBot.obj p0 :=
    ⟨fun _ => SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩, rfl⟩
  have e₂ : r₀ ≫ BotDelta.addBot.map (δ 0) = r₀ ≫ BotDelta.addBot.map (δ 1) :=
    Subtype.ext (funext fun k => by ext i; fin_cases i <;> rfl)
  let r : universalCover.obj (op p0) ⟶ universalCover.obj (op p0) :=
    e.inv.app (op p0) ≫ Φ.map r₀.op ≫ e.hom.app (op p0)
  have key : ∀ i : Fin 2, universalCover.map (δ i).op ≫ r =
      e.inv.app (op p1) ≫ Φ.map (r₀ ≫ BotDelta.addBot.map (δ i)).op ≫ e.hom.app (op p0) :=
    fun i => by
      have hn := e.inv.naturality (δ i).op
      change universalCover.map (δ i).op ≫ e.inv.app _ =
        e.inv.app _ ≫ Φ.map (BotDelta.addBot.map (δ i)).op at hn
      rw [op_comp, Φ.map_comp, Category.assoc, ← Category.assoc (e.inv.app _), ← hn,
        Category.assoc]
  have h : universalCover.map (δ 0).op ≫ r = universalCover.map (δ 1).op ≫ r := by
    rw [key, key, e₂]
  let y : (universalCover.obj (op p1)).carrier :=
    (⟨fun i => ⟨decide (i = 0)⟩, fun _ _ _ => trivial⟩ : Fin 2 →o TwoPoints)
  let x : (universalCover.obj (op p0)).carrier :=
    (⟨fun _ => ⟨false⟩, fun _ _ _ => trivial⟩ : Fin 1 →o TwoPoints)
  have h₀ : (universalCover.map (δ 0).op).1 y = x := OrderHom.ext _ _ (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rfl)
  have h₁ : (universalCover.map (δ 1).op).1 y = (universalCover.obj (op p0)).flip x :=
    OrderHom.ext _ _ (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      rfl)
  have h₂ : r.1 x = (universalCover.obj (op p0)).flip (r.1 x) := by
    rw [← r.2, ← h₁, ← h₀]
    exact congrArg (fun f : universalCover.obj (op p1) ⟶ universalCover.obj (op p0) => f.1 y) h
  have h₃ := congrArg (fun g : Fin 1 →o TwoPoints => (g 0).val) h₂
  exact Bool.not_ne_self _ h₃.symm

/-- Non-example: `EG` is not split after the diagonal functor. -/
theorem not_isGSplit_universalCover :
    ¬ IsGSplit (lift (𝟙 (nerve InvolutiveSet)) (𝟙 (nerve InvolutiveSet)))
      (nerveMap universalCover) := fun h => by
  have h' := (isGSplit_comp_iff _ (fst _ _) _).2 (isGSplit_of_isSplit (fst _ _) h)
  rw [lift_fst] at h'
  exact not_isSplitSimplicialObject_universalCover ((isGSplit_id_iff _).1 h')

/-! ### Simplicial objects of an ∞-category -/

/-- The index `N(Δᵒᵖ)` is itself an ∞-category, so that a simplicial object of an ∞-category is a
functor of ∞-categories. -/
theorem quasicategory_NDelta : Quasicategory (NDelta.{u} 1) :=
  inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))

/-- The definition in two steps: a simplicial object is split if and only if it extends to an
augmented simplicial object that extends to `Δ₋∞`. -/
theorem isSplitSimplicialObject_iff_exists_augmented (U : SimplicialObjectIn X) :
    IsSplitSimplicialObject U ↔ ∃ V : nerve (WithInitial (DeltaN.{u} 1))ᵒᵖ ⟶ X,
      nerveMap WithInitial.incl.op ≫ V = U ∧
        ∃ W : nerve BotDelta.{u}ᵒᵖ ⟶ X, nerveMap fromAugmented.op ≫ W = V :=
  ⟨fun ⟨W, hW⟩ => ⟨_, hW, W, rfl⟩, fun ⟨_, hV, W, hW⟩ => ⟨W, by rw [← hV, ← hW]; rfl⟩⟩

/-- In an ∞-category being split depends only on the equivalence class of a simplicial object, so
that nothing is lost by asking for a strict extension. -/
theorem isSplitSimplicialObject_iff_of_areNaturallyEquivalent [Quasicategory X]
    {U V : SimplicialObjectIn X} (e : AreNaturallyEquivalent U V) :
    IsSplitSimplicialObject U ↔ IsSplitSimplicialObject V :=
  ⟨fun h => h.of_areNaturallyEquivalent e.symm, fun h => h.of_areNaturallyEquivalent e⟩

/-- A split simplicial object of an ∞-category has a geometric realisation, and every functor of
∞-categories preserves it. -/
theorem exists_isColimitCocone_of_isSplit_of_quasicategory [Quasicategory X]
    {U : SimplicialObjectIn X} (hU : IsSplitSimplicialObject U) :
    ∃ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌), ι₀ ≫ h = U ∧ IsColimitCocone h x ∧
      ∀ (Y : SSet.{u}) [Quasicategory Y] (F : X ⟶ Y), IsColimitCocone (h ≫ F) (F.app _ x) := by
  obtain ⟨W, hW⟩ := hU
  obtain ⟨h, h₁, h₂, h₃⟩ := exists_isColimitCocone_of_split U W hW
  exact ⟨h, _, h₁, h₂, h₃⟩

/-- Example: in an ∞-groupoid every simplicial object is split, as it is equivalent to the constant
one at its value on the point. -/
theorem isSplitSimplicialObject_of_kanComplex [KanComplex X] (U : SimplicialObjectIn X) :
    IsSplitSimplicialObject U := by
  let p : DeltaN.{u} 1 := DeltaN.of fun _ => ⦋0⦌
  let α : (Functor.const (DeltaN.{u} 1)ᵒᵖ).obj (op p) ⟶ 𝟭 _ :=
    { app := fun A => Quiver.Hom.op (X := A.unop) (Y := p) fun _ => SimplexCategory.const _ _ 0
      naturality := fun A B f => Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))) }
  have e : AreNaturallyEquivalent (SSet.const (X := NDelta.{u} 1)
      (U.app _ (nerveEquiv.symm (op p)))) U :=
    ⟨nerveHomotopy α ≫ U,
      (ι₀_nerveHomotopy_assoc α U).trans ((congrArg (· ≫ U) (nerveMap_const _)).trans
        (const_comp _ _)),
      (ι₁_nerveHomotopy_assoc α U).trans (Category.id_comp U),
      fun _ => isInvertibleEdge_of_kanComplex _⟩
  exact (isSplitSimplicialObject_iff_of_areNaturallyEquivalent e).1
    ⟨SSet.const _, comp_const _ _⟩

/-! ### Cosimplicial objects -/

/-- A constant cosimplicial object is split. -/
theorem isSplitCosimplicialObject_const (x : X _⦋0⦌) :
    IsSplitCosimplicialObject (SSet.const (X := nerve (DeltaN.{u} 1)) x) :=
  ⟨SSet.const x, comp_const _ _⟩

/-- Split cosimplicial objects are split after every functor. -/
theorem isFSplit_of_isSplit (F : X ⟶ Y) {V : CosimplicialObjectIn X}
    (hV : IsSplitCosimplicialObject V) : IsFSplit F V := by
  obtain ⟨W, hW⟩ := hV
  exact ⟨W ≫ F, (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F) hW)⟩

/-- Split for the identity is split. -/
theorem isFSplit_id_iff (V : CosimplicialObjectIn X) :
    IsFSplit (𝟙 X) V ↔ IsSplitCosimplicialObject V := by
  rw [IsFSplit, Category.comp_id]

/-- For a constant functor every cosimplicial object is split. -/
theorem isFSplit_const (y : Y _⦋0⦌) (V : CosimplicialObjectIn X) :
    IsFSplit (SSet.const (X := X) y) V := by
  rw [IsFSplit, comp_const]
  exact isSplitCosimplicialObject_const y

/-- A cosimplicial object is split after `F` and `G` if and only if its image under `F` is
`G`-split. -/
theorem isFSplit_comp_iff {Z : SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) (V : CosimplicialObjectIn X) :
    IsFSplit (F ≫ G) V ↔ IsFSplit G (V ≫ F) := by
  rw [IsFSplit, IsFSplit, Category.assoc]

/-- The vertices of an order, as a functor on `Δ`. -/
def vertices : DeltaN.{1} 1 ⥤ Type where
  obj A := Fin ((A.shape 0).len + 1)
  map f := ↾fun i => (f 0).toOrderHom i
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The elements of an order with a least element, as a functor on `Δ₋∞`. -/
def pointedVertices : BotDelta.{1} ⥤ Type where
  obj A := Fin ((A.toDeltaN.shape 0).len + 1)
  map f := ↾fun i => (f.1 0).toOrderHom i
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cosimplicial set `[n] ↦ [n + 1]` is split. -/
theorem isSplitCosimplicialObject_shiftedVertices :
    IsSplitCosimplicialObject (X := nerve Type)
      (nerveMap (BotDelta.addBot.{1} ⋙ pointedVertices)) :=
  ⟨nerveMap pointedVertices, rfl⟩

/-- The cosimplicial set `[n] ↦ [n]` is not split. -/
theorem not_isSplitCosimplicialObject_vertices :
    ¬ IsSplitCosimplicialObject (X := nerve Type) (nerveMap vertices) := by
  rintro ⟨W, hW⟩
  obtain ⟨Φ, rfl⟩ : ∃ Φ : BotDelta.{1} ⥤ Type, nerveMap Φ = W :=
    ⟨_, nerveMap_functorOfNerveMap W⟩
  have hΦ : BotDelta.addBot.{1} ⋙ Φ = vertices := eq_of_nerveMap_eq hW
  let p0 : DeltaN.{1} 1 := DeltaN.of fun _ => ⦋0⦌
  let p1 : DeltaN.{1} 1 := DeltaN.of fun _ => ⦋1⦌
  let δ : Fin 2 → (p0 ⟶ p1) := fun i _ => SimplexCategory.δ i
  let r₀ : BotDelta.addBot.obj p0 ⟶ BotDelta.addBot.obj p0 :=
    ⟨fun _ => SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩, rfl⟩
  have e₂ : r₀ ≫ BotDelta.addBot.map (δ 0) = r₀ ≫ BotDelta.addBot.map (δ 1) :=
    Subtype.ext (funext fun k => by ext i; fin_cases i <;> rfl)
  have hobj : ∀ A, (BotDelta.addBot ⋙ Φ).obj A = vertices.obj A := fun A => by rw [hΦ]
  have h : (BotDelta.addBot ⋙ Φ).map (δ 0) = (BotDelta.addBot ⋙ Φ).map (δ 1) := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx : x = Φ.map r₀ x := by
      have : Subsingleton ((BotDelta.addBot ⋙ Φ).obj p0) := by
        rw [hobj]; exact inferInstanceAs (Subsingleton (Fin 1))
      exact Subsingleton.elim (α := (BotDelta.addBot ⋙ Φ).obj p0) _ _
    rw [hx]
    change (Φ.map r₀ ≫ Φ.map (BotDelta.addBot.map (δ 0))) x =
      (Φ.map r₀ ≫ Φ.map (BotDelta.addBot.map (δ 1))) x
    rw [← Φ.map_comp, ← Φ.map_comp, e₂]
  have h' : vertices.map (δ 0) = vertices.map (δ 1) := by
    rw [Functor.congr_hom hΦ.symm (δ 0), Functor.congr_hom hΦ.symm (δ 1), h]
  have h0 : (1 : Fin 2) = 0 := ConcreteCategory.congr_hom h' (0 : Fin 1)
  exact absurd h0 (by decide)

/-- Non-example: the cosimplicial set `[n] ↦ [n]` is not split after the diagonal functor. -/
theorem not_isFSplit_vertices :
    ¬ IsFSplit (lift (𝟙 (nerve Type)) (𝟙 (nerve Type))) (nerveMap vertices) := fun h => by
  have h' := (isFSplit_comp_iff _ (fst _ _) _).2 (isFSplit_of_isSplit (fst _ _) h)
  rw [lift_fst] at h'
  exact not_isSplitCosimplicialObject_vertices ((isFSplit_id_iff _).1 h')

/-- A cosimplicial object of a category is split if and only if it is split as a simplicial object
of the opposite category. -/
theorem isSplitCosimplicialObject_iff_op {D : Type u} [Category.{0} D] (F : DeltaN.{u} 1 ⥤ D) :
    IsSplitCosimplicialObject (X := nerve D) (nerveMap F) ↔
      IsSplitSimplicialObject (X := nerve Dᵒᵖ) (nerveMap F.op) := by
  constructor
  · rintro ⟨W, hW⟩
    obtain ⟨Φ, rfl⟩ : ∃ Φ : BotDelta.{u} ⥤ D, nerveMap Φ = W := ⟨_, nerveMap_functorOfNerveMap W⟩
    have h : BotDelta.addBot.{u} ⋙ Φ = F := eq_of_nerveMap_eq hW
    exact ⟨nerveMap Φ.op, congrArg (fun G : DeltaN.{u} 1 ⥤ D => nerveMap G.op) h⟩
  · rintro ⟨W, hW⟩
    obtain ⟨Φ, rfl⟩ : ∃ Φ : BotDelta.{u}ᵒᵖ ⥤ Dᵒᵖ, nerveMap Φ = W :=
      ⟨_, nerveMap_functorOfNerveMap W⟩
    have h : BotDelta.addBot.{u}.op ⋙ Φ = F.op := eq_of_nerveMap_eq hW
    exact ⟨nerveMap Φ.unop, congrArg (fun G : (DeltaN.{u} 1)ᵒᵖ ⥤ Dᵒᵖ => nerveMap G.unop) h⟩

/-- The chains in a preorder with a least element form a split cosimplicial object of the opposite
of the category of types. -/
theorem isSplitCosimplicialObject_chains (P : Type) [Preorder P] [OrderBot P] :
    IsSplitCosimplicialObject (X := nerve Typeᵒᵖ) (nerveMap (chains P).rightOp) :=
  ⟨nerveMap (pointedChains P).rightOp, congrArg
    (fun F : (DeltaN.{1} 1)ᵒᵖ ⥤ Type => nerveMap F.rightOp) (addBot_op_comp_pointedChains P)⟩

/-- A split cosimplicial object of a category has a limit, and every functor preserves it. -/
theorem exists_isLimit_of_isSplit {D : Type u} [Category.{0} D] {F : DeltaN.{u} 1 ⥤ D}
    (hF : IsSplitCosimplicialObject (X := nerve D) (nerveMap F)) :
    ∃ c : Limits.Cone F, Nonempty (Limits.IsLimit c) ∧
      ∀ {E : Type u} [Category.{0} E] (G : D ⥤ E), Nonempty (Limits.IsLimit (G.mapCone c)) := by
  obtain ⟨W, hW⟩ := hF
  obtain ⟨Φ, rfl⟩ : ∃ Φ : BotDelta.{u} ⥤ D, nerveMap Φ = W := ⟨_, nerveMap_functorOfNerveMap W⟩
  obtain rfl : BotDelta.addBot.{u} ⋙ Φ = F := eq_of_nerveMap_eq hW
  have : BotDelta.addBot.{u}.Initial := Functor.initial_of_adjunction BotDelta.adjunction
  have hI := BotDelta.isInitialAugmentation.{u}
  let c := (Limits.coneOfDiagramInitial hI Φ).whisker BotDelta.addBot.{u}
  have hc : ∀ {E : Type u} [Category.{0} E] (G : D ⥤ E), Nonempty (Limits.IsLimit (G.mapCone c)) :=
    fun G => ⟨((Functor.Initial.isLimitWhiskerEquiv BotDelta.addBot.{u} _).symm
      (Limits.limitOfDiagramInitial hI (Φ ⋙ G))).ofIsoLimit
        (Limits.Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩
  obtain ⟨h⟩ := hc (𝟭 D)
  exact ⟨c, ⟨h.ofIsoLimit (Limits.Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩, hc⟩

/-- A cosimplicial object naturally equivalent to a split one is split. -/
theorem isSplitCosimplicialObject_of_areNaturallyEquivalent [Quasicategory X]
    {U U' : CosimplicialObjectIn X} (h : IsSplitCosimplicialObject U)
    (e : AreNaturallyEquivalent U' U) : IsSplitCosimplicialObject U' := by
  obtain ⟨W, rfl⟩ := h
  obtain ⟨H, h₀, h₁, hH⟩ := e
  let f : ∀ _ : PUnit.{1}, nerve (DeltaN.{u} 1) ⟶ nerve BotDelta.{u} :=
    fun _ => nerveMap BotDelta.addBot
  have hinj : ∀ l, Function.Injective ((nerveMap BotDelta.addBot.{u}).app l) :=
    nerveMap_app_injective _ BotDelta.addBot_obj_injective
  let h' : ∀ _ : PUnit.{1}, Δ[1] ⊗ nerve (DeltaN.{u} 1) ⟶ X :=
    fun _ => lift (snd _ _) (fst _ _) ≫ H
  obtain ⟨G, hG, htop, hside⟩ := CobordismGeneral.Localisation.exists_homotopy_extension f h' W
    (fun _ _ l t x y hxy => by
      obtain rfl : x = y := hinj l hxy
      rfl)
    (fun _ l t x ht => by
      obtain rfl : t = endSimplex l 1 := SSet.stdSimplex.ext _ _ fun k => ht k
      exact congrArg (fun φ : nerve (DeltaN.{u} 1) ⟶ X => φ.app l x) h₁)
    (fun _ z => by
      obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hH z)
      exact ⟨I.ofEq rfl⟩)
  refine ⟨ι₀ ≫ lift (snd _ _) (fst _ _) ≫ G, ?_⟩
  rw [← h₀]
  ext l x
  exact congrArg (fun φ : Δ[1] ⊗ nerve (DeltaN.{u} 1) ⟶ X => φ.app l (endSimplex l 0, x))
    (hG PUnit.unit)

/-- In an ∞-category being split depends only on the equivalence class of a cosimplicial object. -/
theorem isSplitCosimplicialObject_iff_of_areNaturallyEquivalent [Quasicategory X]
    {U V : CosimplicialObjectIn X} (e : AreNaturallyEquivalent U V) :
    IsSplitCosimplicialObject U ↔ IsSplitCosimplicialObject V :=
  ⟨fun h => isSplitCosimplicialObject_of_areNaturallyEquivalent h e.symm,
    fun h => isSplitCosimplicialObject_of_areNaturallyEquivalent h e⟩

/-- A split cosimplicial object of an ∞-category has a limit, and every functor of ∞-categories
preserves it. -/
theorem exists_isLimitOfDiagram_of_isSplit [Quasicategory X] {V : CosimplicialObjectIn X}
    (hV : IsSplitCosimplicialObject V) {Y : SSet.{u}} [Quasicategory Y] (F : X ⟶ Y) :
    ∃ c : ConeOver V, IsLimitOfDiagram V c ∧ MapsToLimit F c := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  have hs := (isGSplit_opSimplicialObject_iff (𝟙 X) V).2 ((isFSplit_id_iff V).2 hV)
  rw [CategoryTheory.Functor.map_id] at hs
  obtain ⟨h, x, h₁, h₂, h₃⟩ := exists_isColimitCocone_of_isSplit_of_quasicategory
    ((isGSplit_id_iff _).1 hs)
  exact (exists_limitCone_iff_opposite F V).2 ⟨h, x, h₁, h₂, h₃ Y.op (opFunctor.map F)⟩

/-- Example: `EG`, a cosimplicial object of the opposite category, is split once the action is
forgotten. -/
theorem isFSplit_universalCover :
    IsFSplit (X := nerve InvolutiveSetᵒᵖ) (Y := nerve Typeᵒᵖ) (nerveMap forgetAction.op)
      (nerveMap universalCover.rightOp) := by
  obtain ⟨W, hW⟩ := isSplitSimplicialObject_chains TwoPoints
  obtain ⟨Φ, rfl⟩ : ∃ Φ : BotDelta.{1}ᵒᵖ ⥤ Type, nerveMap Φ = W :=
    ⟨_, nerveMap_functorOfNerveMap W⟩
  have h : BotDelta.addBot.{1}.op ⋙ Φ = universalCover ⋙ forgetAction := eq_of_nerveMap_eq hW
  exact ⟨nerveMap Φ.rightOp, congrArg (fun F : (DeltaN.{1} 1)ᵒᵖ ⥤ Type => nerveMap F.rightOp) h⟩

/-- Non-example: with its action it is not split. -/
theorem not_isSplitCosimplicialObject_universalCover :
    ¬ IsSplitCosimplicialObject (X := nerve InvolutiveSetᵒᵖ) (nerveMap universalCover.rightOp) := by
  rintro ⟨W, hW⟩
  obtain ⟨Φ, rfl⟩ : ∃ Φ : BotDelta.{1} ⥤ InvolutiveSetᵒᵖ, nerveMap Φ = W :=
    ⟨_, nerveMap_functorOfNerveMap W⟩
  have h : BotDelta.addBot.{1} ⋙ Φ = universalCover.rightOp := eq_of_nerveMap_eq hW
  exact not_isSplitSimplicialObject_universalCover ⟨nerveMap Φ.leftOp,
    congrArg (fun F : DeltaN.{1} 1 ⥤ InvolutiveSetᵒᵖ => nerveMap F.leftOp) h⟩

end InfinityCat.SplitSimplicialObjectSanity
