import Canon.AlgebraicTopology.ModelCategory.QuillenAdjunction
import Canon.AlgebraicTopology.ModelCategory.QuillenEquivalence
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types

universe v u v₁ v₂ u₁ u₂

open CategoryTheory
open HomotopicalAlgebra

namespace HomotopicalAlgebra

/-- The functor underlying a 1-cell of `ModCat` is a left adjoint, and it sends cofibrations to
cofibrations and trivial cofibrations to trivial cofibrations. -/
theorem ModCat.isLeftAdjoint_and_preserves {P Q : ModCat.{v, u}} (T : P ⟶ Q) :
    (ModelCat.QuillenHom.functor T).IsLeftAdjoint ∧
      cofibrations P.as.carrier ≤
        (cofibrations Q.as.carrier).inverseImage (ModelCat.QuillenHom.functor T) ∧
      trivialCofibrations P.as.carrier ≤
        (trivialCofibrations Q.as.carrier).inverseImage (ModelCat.QuillenHom.functor T) := by
  have key : _ ∧ _ := ModelCat.QuillenHom.isOneCell T
  refine ⟨key.1, ?_, ?_⟩
  · exact key.2.cofibrations_le
  · exact key.2.trivialCofibrations_le

/-- The functor underlying a 1-cell of `ModCat_r` is a right adjoint, and it sends fibrations to
fibrations and trivial fibrations to trivial fibrations. -/
theorem ModCatR.isRightAdjoint_and_preserves {P Q : ModCatR.{v, u}} (T : P ⟶ Q) :
    (ModelCat.QuillenHom.functor T).IsRightAdjoint ∧
      fibrations P.as.carrier ≤
        (fibrations Q.as.carrier).inverseImage (ModelCat.QuillenHom.functor T) ∧
      trivialFibrations P.as.carrier ≤
        (trivialFibrations Q.as.carrier).inverseImage (ModelCat.QuillenHom.functor T) := by
  have key : _ ∧ _ := ModelCat.QuillenHom.isOneCell T
  refine ⟨key.1, ?_, ?_⟩
  · exact key.2.fibrations_le
  · exact key.2.trivialFibrations_le

/-- In both `ModCat` and `ModCat_r`, giving a 2-cell `S ⟶ T` amounts to giving a natural
transformation between the functors underlying `S` and `T`. -/
theorem ModelCat.Bicat.nonempty_homEquiv {side : QuillenSide}
    {P Q : ModelCat.Bicat.{v, u} side} (S T : P ⟶ Q) :
    Nonempty ((S ⟶ T) ≃
      (ModelCat.QuillenHom.functor S ⟶ ModelCat.QuillenHom.functor T)) :=
  ⟨InducedCategory.homEquiv⟩

section OneCell

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
variable {D : Type u₂} [Category.{v₂} D] [ModelCategory D]

/-- Degenerate case: on either side, left or right, the identity functor of a model category
qualifies as a 1-cell. -/
theorem QuillenSide.isOneCell_id (side : QuillenSide) : side.IsOneCell (𝟭 C) := by
  cases side <;>
    exact ⟨inferInstance, ⟨inferInstance, fun _ _ _ hf => hf, fun _ _ _ hf => hf⟩⟩

/-- Given `L ⊣ R`, being a 1-cell of `ModCat` for the left adjoint `L` is the same as `L ⊣ R`
being a Quillen adjunction. -/
theorem QuillenSide.isOneCell_left_iff_isQuillen {L : C ⥤ D} {R : D ⥤ C} (α : L ⊣ R) :
    QuillenSide.left.IsOneCell L ↔ α.IsQuillen := by
  refine ⟨?_, fun quil => ?_⟩
  · rintro ⟨_, hL⟩
    exact ⟨hL.cofibrations_le, hL.trivialCofibrations_le⟩
  · have isL := α.isLeftAdjoint
    exact ⟨isL, ⟨inferInstance, quil.cofibrations_le, quil.trivialCofibrations_le⟩⟩

/-- Given `L ⊣ R`, being a 1-cell of `ModCat_r` for the right adjoint `R` is the same as `L ⊣ R`
being a Quillen adjunction. -/
theorem QuillenSide.isOneCell_right_iff_isQuillen {L : C ⥤ D} {R : D ⥤ C} (α : L ⊣ R) :
    QuillenSide.right.IsOneCell R ↔ α.IsQuillen := by
  refine ⟨?_, fun quil => ?_⟩
  · rintro ⟨_, hR⟩
    refine ⟨?_, ?_⟩
    · rw [← trivialFibrations_llp (C := C), ← trivialFibrations_llp (C := D)]
      intro S T j hj U V q hq
      exact (α.hasLiftingProperty_iff j q).mpr (hj _ (hR.trivialFibrations_le _ hq))
    · rw [← fibrations_llp (C := C), ← fibrations_llp (C := D)]
      intro S T j hj U V q hq
      exact (α.hasLiftingProperty_iff j q).mpr (hj _ (hR.fibrations_le _ hq))
  · have isR := α.isRightAdjoint
    refine ⟨isR, ⟨inferInstance, ?_, ?_⟩⟩
    · rw [← trivialCofibrations_rlp (C := C), ← trivialCofibrations_rlp (C := D)]
      intro U V q hq S T j hj
      exact (α.hasLiftingProperty_iff j q).mp (hq _ (quil.trivialCofibrations_le _ hj))
    · rw [← cofibrations_rlp (C := C), ← cofibrations_rlp (C := D)]
      intro U V q hq S T j hj
      exact (α.hasLiftingProperty_iff j q).mp (hq _ (quil.cofibrations_le _ hj))

end OneCell

end HomotopicalAlgebra

namespace CategoryTheory

variable {K : Type u} [Category.{v} K]
variable (V : MorphismProperty K) [V.IsMultiplicative]

/-- The boundary with top `f`, bottom `g`, left side `l` and right side `m` is filled by a square
of `D(K, V)` precisely when it commutes: `f ≫ m = l ≫ g`. -/
theorem MorphismProperty.doubleCategory_sq_iff {p q r s : WideSubcategory V}
    (f : p.obj ⟶ q.obj) (g : r.obj ⟶ s.obj) (l : p ⟶ r) (m : q ⟶ s) :
    (∃ σ : V.doubleCategory.Sq (a := p) (b := q) (c := r) (d := s) f g,
      V.doubleCategory.left σ = l ∧ V.doubleCategory.right σ = m) ↔
        f ≫ m.hom = l.hom ≫ g := by
  constructor
  · rintro ⟨⟨⟨x, y⟩, hxy⟩, rfl, rfl⟩
    exact hxy
  · intro hlm
    exact ⟨⟨(l, m), hlm⟩, rfl, rfl⟩

/-- Both vertical sides of any square of `D(K, V)` belong to `V`. -/
theorem MorphismProperty.doubleCategory_sides_mem {p q r s : WideSubcategory V}
    {f : V.doubleCategory.Hor p q} {g : V.doubleCategory.Hor r s}
    (σ : V.doubleCategory.Sq f g) :
    V (V.doubleCategory.left σ).hom ∧ V (V.doubleCategory.right σ).hom :=
  ⟨(V.doubleCategory.left σ).property, (V.doubleCategory.right σ).property⟩

/-- Local discreteness of the vertical 2-category of `D(K, V)`: there is a 2-cell from `h` to `k`
only when the two 1-cells coincide. -/
theorem MorphismProperty.doubleCategory_verticalBicategory_nonempty_iff
    {p q : WideSubcategory V}
    (h k : (⟨p⟩ : V.doubleCategory.VerticalBicategory) ⟶ ⟨q⟩) :
    Nonempty (h ⟶ k) ↔ h = k := by
  constructor
  · rintro ⟨⟨⟨⟨x, y⟩, hxy⟩, rfl, rfl⟩⟩
    have agree : x.hom = y.hom :=
      calc
        x.hom = x.hom ≫ 𝟙 q.obj := (Category.comp_id x.hom).symm
        _ = 𝟙 p.obj ≫ y.hom := hxy.symm
        _ = y.hom := Category.id_comp y.hom
    exact InducedWideCategory.Hom.ext agree
  · rintro rfl
    exact ⟨𝟙 _⟩

/-- The 1-cell of `Cat` from the point to `Fin 2` that picks out the object `k`. -/
abbrev pointAt (k : Fin 2) : Cat.of (Discrete PUnit.{1}) ⟶ Cat.of (Fin 2) :=
  ((Functor.const (Discrete PUnit.{1})).obj k).toCatHom

/-- The natural transformation `0 ⟶ 1` gives a quintet of `Q(Cat)` with identity sides, whose top
is the point at `0` and whose bottom is the point at `1`. -/
theorem Bicategory.quintet_pointAt_zero_one : ∃ s : Bicategory.Quintet
    (pointAt 0) (pointAt 1), s.left = 𝟙 _ ∧ s.right = 𝟙 _ := by
  refine ⟨⟨𝟙 _, 𝟙 _, Cat.Hom₂.ofNatTrans ?_⟩, rfl, rfl⟩
  exact
    { app := fun _ =>
        homOfLE (X := Fin 2) (x := 0) (y := 1) (by decide)
      naturality := by intros; rfl }

/-- No quintet of `Q(Cat)` with identity sides has the point at `1` on top and the point at `0`
at the bottom. This pins down the direction of the 2-cell in a quintet: from `kf` to `gj`. -/
theorem Bicategory.not_quintet_pointAt_one_zero : ¬ ∃ s : Bicategory.Quintet
    (pointAt 1) (pointAt 0), s.left = 𝟙 _ ∧ s.right = 𝟙 _ := by
  rintro ⟨⟨x, y, γ⟩, rfl, rfl⟩
  have bad := leOfHom (X := Fin 2) (x := 1) (y := 0) (γ.toNatTrans.app ⟨⟨⟩⟩)
  exact absurd bad (by decide)

/-- Vertical composition in `Q(Cat)` extends vertical composition of 2-cells: stacking the
identity-sided quintets of `σ : S ⟶ T` and `τ : T ⟶ U` yields the quintet of `σ ≫ τ`. -/
theorem Cat.quintetDoubleCategory_vcomp_ofTwoCell {X Y : Cat.{v, u}} {S T U : X ⟶ Y}
    (σ : S ⟶ T) (τ : T ⟶ U) :
    Cat.quintetDoubleCategory.vcomp (M := S) (N := T) (P := U)
      (Bicategory.Quintet.ofTwoCell σ) (Bicategory.Quintet.ofTwoCell τ) =
        Bicategory.Quintet.ofTwoCell (σ ≫ τ) := by
  change Bicategory.Quintet.mk _ _ _ = Bicategory.Quintet.mk _ _ _
  congr 1
  ext <;> simp [Bicategory.Quintet.ofTwoCell]

open Bicategory in
/-- Horizontal composition in `Q(Cat)` extends horizontal composition of 2-cells: pasting the
identity-sided quintets of `σ : S ⟶ T` and `τ : S' ⟶ T'` side by side yields the quintet of
`S ◁ τ ≫ σ ▷ T'`. -/
theorem Cat.quintetDoubleCategory_hCompSq_ofTwoCell {X Y Z : Cat.{v, u}} {S T : X ⟶ Y}
    {S' T' : Y ⟶ Z} (σ : S ⟶ T) (τ : S' ⟶ T') :
    Cat.quintetDoubleCategory.hCompSq (M := S') (M' := T') (N := S) (N' := T)
      (Bicategory.Quintet.ofTwoCell τ) (Bicategory.Quintet.ofTwoCell σ) rfl =
      Bicategory.Quintet.ofTwoCell (S ◁ τ ≫ σ ▷ T') := by
  dsimp only [Cat.quintetDoubleCategory, Bicategory.Quintet.ofTwoCell,
    Bicategory.Quintet.hComp]
  congr 1
  erw [eqToHom_refl]
  ext
  simp

/-- An example of a quintet of `Q(Cat)` whose vertical sides are not identities. All four corners
are `Fin 2`, the top and bottom are identities, the left side is constant at `1`, the right side
is constant at `0`, and the 2-cell is the natural transformation `0 ⟶ 1`. -/
def Bicategory.quintetConstOneZero : Bicategory.Quintet
    (𝟙 (Cat.of (Fin 2))) (𝟙 (Cat.of (Fin 2))) :=
  ⟨((Functor.const (Fin 2)).obj 1).toCatHom,
    ((Functor.const (Fin 2)).obj 0).toCatHom,
    Cat.Hom₂.ofNatTrans
      { app := fun _ =>
          homOfLE (X := Fin 2) (x := 0) (y := 1) (by decide)
        naturality := by intros; rfl }⟩

end CategoryTheory

noncomputable section

namespace HomotopicalAlgebra
namespace TruncPrep

open Limits MonoidalCategory

section TruncatedSet

/-- Injections of types lift on the left against surjections. The lift extends the top map
along the injection, using a section of the surjection away from the image. -/
theorem types_hasLiftingProperty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    (inj : Function.Injective j) (surj : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {top bot} sq => ?_⟩
  obtain ⟨d, upper, lower⟩ :
      ∃ d : T → U, (∀ x, d (j x) = top x) ∧ ∀ y, q (d y) = bot y := by
    refine ⟨Function.extend j top (fun y => Function.surjInv surj (bot y)),
      fun x => inj.extend_apply _ _ x, fun y => ?_⟩
    by_cases hy : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [inj.extend_apply]
      simpa using ConcreteCategory.congr_hom sq.w x
    · rw [Function.extend_apply' _ _ _ hy]
      exact Function.surjInv_eq surj (bot y)
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom d) ?_ ?_⟩⟩
  · ext x
    simp [upper]
  · ext y
    simp [lower]

/-- A map with empty target lifts on the left against any map of types. -/
theorem types_hasLiftingProperty_of_isEmpty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [IsEmpty T] : HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun y => isEmptyElim y) ?_ ?_⟩⟩⟩
  · ext x
    exact isEmptyElim (j x)
  · ext y
    exact isEmptyElim y

/-- The weak equivalences for the (−1)-truncated model structure on `Type`. A map is one
when its source and target are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun S T _ => (Nonempty S ↔ Nonempty T)⟩

/-- The fibrations for the (−1)-truncated model structure, namely all surjections together
with all maps whose source is empty. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun S _ f => IsEmpty S ∨ Function.Surjective f⟩

/-- The cofibrations for the (−1)-truncated model structure, namely the monomorphisms,
that is, the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff {S T : Type} (q : S ⟶ T) :
    weakEquivalences Type q ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff {S T : Type} (q : S ⟶ T) :
    fibrations Type q ↔ IsEmpty S ∨ Function.Surjective q :=
  Iff.rfl

/-- A map is a (−1)-truncated cofibration exactly when it is injective. -/
theorem trunc_cofibrations_iff {S T : Type} (q : S ⟶ T) :
    cofibrations Type q ↔ Function.Injective q :=
  mono_iff_injective q

/-- Trivial fibrations for the (−1)-truncated structure are surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (q : S ⟶ T)
    (hq : trivialFibrations Type q) : Function.Surjective q := by
  obtain ⟨fib, weq⟩ := hq
  refine ((trunc_fibrations_iff q).1 fib).elim (fun emp t => ?_) id
  obtain ⟨s⟩ := ((trunc_weakEquivalences_iff q).1 weq).2 ⟨t⟩
  exact (emp.false s).elim

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := Iff.trans hf hg
  of_postcomp _ _ hg hfg := Iff.trans hfg (Iff.symm hg)
  of_precomp _ _ hf hfg := Iff.trans (Iff.symm hf) hfg

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret weq => by
    constructor
    · rintro ⟨s⟩
      obtain ⟨w⟩ := weq.1 ⟨ret.i.left s⟩
      exact ⟨ret.r.right w⟩
    · rintro ⟨t⟩
      obtain ⟨w⟩ := weq.2 ⟨ret.i.right t⟩
      exact ⟨ret.r.left w⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret fib => by
    rcases fib with emp | surj
    · exact Or.inl ⟨fun s => emp.false (ret.i.left s)⟩
    · refine Or.inr fun t => ?_
      obtain ⟨w, hw⟩ := surj (ret.i.right t)
      refine ⟨ret.r.left w, ?_⟩
      have square := ConcreteCategory.congr_hom ret.r.w w
      have back := ConcreteCategory.congr_hom ret.retract_right t
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at square back
      rw [square, hw, back]
      rfl⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts :=
  inferInstanceAs
    (MorphismProperty.IsStableUnderRetracts (MorphismProperty.monomorphisms Type))

/-- The lifting axiom CM4a, for a trivial cofibration against a fibration. -/
theorem trunc_cm4a {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with emp | surj
  · have weq := (trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)
    refine ⟨fun {top bot} comm => ?_⟩
    have noT : IsEmpty T := ⟨fun t => (weq.2 ⟨t⟩).elim fun s => emp.false (top s)⟩
    exact (types_hasLiftingProperty_of_isEmpty j q).sq_hasLift comm
  · exact types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) surj

/-- The lifting axiom CM4b, for a cofibration against a trivial fibration. -/
theorem trunc_cm4b {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q :=
  types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- The factorization axiom CM5a, a trivial cofibration and then a fibration, through
`S ⊕ (S × T)`. -/
instance trunc_cm5a :
    (trivialCofibrations Type).HasFactorization
      (fibrations Type) := by
  refine ⟨fun {S T} g => ?_⟩
  have weq : Nonempty S ↔ Nonempty (S ⊕ (S × T)) :=
    ⟨fun ⟨s⟩ => ⟨Sum.inl s⟩, fun ⟨z⟩ => ⟨Sum.elim id Prod.fst z⟩⟩
  have fib : IsEmpty (S ⊕ (S × T)) ∨
      Function.Surjective (Sum.elim (fun s : S => g s) (Prod.snd : S × T → T)) := by
    by_cases hS : Nonempty S
    · obtain ⟨s⟩ := hS
      exact Or.inr fun t => ⟨Sum.inr (s, t), rfl⟩
    · exact Or.inl ⟨fun z => hS (weq.2 ⟨z⟩)⟩
  refine ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => g s) Prod.snd), ?_,
    ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, weq⟩, fib⟩⟩
  ext s
  rfl

/-- The factorization axiom CM5b, a cofibration and then a trivial fibration, through
`S ⊕ T`. -/
instance trunc_cm5b :
    (cofibrations Type).HasFactorization
      (trivialFibrations Type) := by
  refine ⟨fun {S T} g => ?_⟩
  have weq : Nonempty (S ⊕ T) ↔ Nonempty T :=
    ⟨Nonempty.map (Sum.elim (fun s : S => g s) id), Nonempty.map Sum.inr⟩
  have surj : Function.Surjective (Sum.elim (fun s : S => g s) (id : T → T)) :=
    fun t => ⟨Sum.inr t, rfl⟩
  refine ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => g s) id), ?_,
    (trunc_cofibrations_iff _).2 Sum.inl_injective, ⟨Or.inr surj, weq⟩⟩⟩
  ext s
  rfl

/-- `Type` with its (−1)-truncated model structure. The cofibrations are the injections,
a map `f : X ⟶ Y` is a weak equivalence when `Nonempty X ↔ Nonempty Y`, and the fibrations are
the maps that are surjective or have empty source. -/
abbrev truncModelCategory :
    ModelCategory Type :=
  { cm4a := trunc_cm4a, cm4b := trunc_cm4b }

attribute [local instance]
  truncModelCategory

/-- The functor `Bool × - : Type ⥤ Type` is left Quillen for the (−1)-truncated model
structure. It has the right adjoint `Bool → -`, it sends injections to injections, and `Bool × X`
has an element exactly when `X` has one. -/
theorem trunc_isLeftQuillen_tensorLeft : (tensorLeft Bool).IsLeftQuillen := by
  have inj : ∀ {S T : Type} (g : S ⟶ T), Function.Injective g →
      Function.Injective ((tensorLeft Bool).map g) := by
    intro S T g hg
    refine fun (a b : Bool × S) hab => ?_
    have parts := Prod.mk.inj (show (a.1, g a.2) = (b.1, g b.2) from hab)
    exact Prod.ext parts.1 (hg parts.2)
  refine
    { preservesColimits := (ihom.adjunction Bool).leftAdjoint_preservesColimits
      cofibrations_le := fun S T g hg => ?_
      trivialCofibrations_le := fun S T g hg => ?_ }
  · exact (trunc_cofibrations_iff ((tensorLeft Bool).map g)).2
      (inj g ((trunc_cofibrations_iff g).1 hg))
  · obtain ⟨cof, weq⟩ := hg
    have base : Nonempty S ↔ Nonempty T := (trunc_weakEquivalences_iff g).1 weq
    have prod : Nonempty (Bool × S) ↔ Nonempty (Bool × T) :=
      ⟨fun ⟨w⟩ => (base.1 ⟨w.2⟩).map (Prod.mk w.1),
        fun ⟨w⟩ => (base.2 ⟨w.2⟩).map (Prod.mk w.1)⟩
    exact ⟨(trunc_cofibrations_iff ((tensorLeft Bool).map g)).2
        (inj g ((trunc_cofibrations_iff g).1 cof)),
      (trunc_weakEquivalences_iff ((tensorLeft Bool).map g)).2 prod⟩

/-- For the (−1)-truncated structure, `Bool × - : Type ⥤ Type` qualifies as a 1-cell of
`ModCat`. -/
theorem trunc_isOneCell_tensorLeft :
    QuillenSide.left.IsOneCell (tensorLeft Bool) :=
  ⟨(ihom.adjunction Bool).isLeftAdjoint, trunc_isLeftQuillen_tensorLeft⟩

end TruncatedSet

end HomotopicalAlgebra.TruncPrep

namespace HomotopicalAlgebra

open MonoidalCategory

/-- Types with the (−1)-truncated model structure, as a bundled `ModelCat` and so a 0-cell of both
`ModCat` and `ModCat_r`. This is the homotopy theory of propositions (Riehl–Verity, *Elements*,
Example C.1.4). The weak equivalences lie strictly between the isomorphisms and all maps:
`Bool ⟶ *` is a weak equivalence, while `∅ ⟶ *` is not.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
def truncModelCat_prepWitness :
    ModelCat.{0, 1} := @ModelCat.mk Type _ TruncPrep.truncModelCategory

/-- A 1-cell of `ModCat` other than the identity: the left Quillen endofunctor `Bool × -` of the
(−1)-truncated model category of types, whose right adjoint is `Bool → -`.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
def truncProdBool_prepWitness : ModelCat.QuillenHom .left
    truncModelCat_prepWitness truncModelCat_prepWitness :=
  { functor := (tensorLeft Bool : Type ⥤ Type), isOneCell :=
      TruncPrep.trunc_isOneCell_tensorLeft }

/-- The object of `ModCat` given by the (−1)-truncated model category of types.
Catalogue: ht-def-the-2-categories-modcat-and-modcat-r-of-model-categories. -/
def truncModCatObj_prepWitness :
    ModelCat.Bicat.{0, 1} .left := ⟨truncModelCat_prepWitness⟩

/-- Reads off the side `t` from an object of `ModelCat.Bicat t`; this is `left` on `ModCat` and
`right` on `ModCat_r`. -/
def ModelCat.Bicat.side {t : QuillenSide}
    (_ : ModelCat.Bicat.{v, u} t) : QuillenSide := t

@[simp]
theorem ModelCat.Bicat.side_eq {t : QuillenSide}
    (P : ModelCat.Bicat.{v, u} t) : P.side = t := rfl

/-- The 1-cells of `ModCat` are the Quillen LEFT adjoints: viewed in `ModCat`, the (−1)-truncated
model category of types is an object of `ModelCat.Bicat .left`. This would fail if the side
convention were reversed, with Quillen right adjoints as the 1-cells of `ModCat`.
Catalogue: ht-con-the-2-categories-of-model-categories-with-quillen-left-right. -/
theorem ModCat.side_truncModelCat : ModelCat.Bicat.side
    (⟨truncModelCat_prepWitness⟩ : ModCat.{0, 1}) = QuillenSide.left := rfl

/-- The 1-cells of `ModCat_r` are the Quillen RIGHT adjoints: viewed in `ModCat_r`, the
(−1)-truncated model category of types is an object of `ModelCat.Bicat .right`. This would fail if
`ModCat_r` had the Quillen left adjoints as its 1-cells.
Catalogue: ht-con-the-2-categories-of-model-categories-with-quillen-left-right. -/
theorem ModCatR.side_truncModelCat : ModelCat.Bicat.side
    (⟨truncModelCat_prepWitness⟩ : ModCatR.{0, 1}) = QuillenSide.right := rfl

section Agreement

variable {A : Type u₁} [Category.{v₁} A] [ModelCategory A]
variable {B : Type u₂} [Category.{v₂} B] [ModelCategory B]

/-- The two descriptions of a Quillen adjunction in May–Ponto 16.2.1 agree. `Adjunction.IsQuillen`
is built on (ii), where `L` preserves cofibrations and trivial cofibrations; it holds for `L ⊣ R`
iff (i) does, that is, iff `L` preserves cofibrations and `R` preserves fibrations.
Catalogue: ht-def-quillen-adjunction. -/
theorem isQuillen_iff_cofibrations_fibrations {L : A ⥤ B} {R : B ⥤ A}
    (α : L ⊣ R) : α.IsQuillen ↔
      (cofibrations A ≤ (cofibrations B).inverseImage L ∧
        fibrations B ≤ (fibrations A).inverseImage R) := by
  refine ⟨fun quil => ?_, fun both => ?_⟩
  · obtain ⟨_, hR⟩ := (QuillenSide.isOneCell_right_iff_isQuillen α).2 quil
    exact ⟨quil.cofibrations_le, hR.fibrations_le⟩
  · obtain ⟨cof, fib⟩ := both
    refine ⟨cof, ?_⟩
    rw [← fibrations_llp (C := A), ← fibrations_llp (C := B)]
    intro S T j hj U V q hq
    exact (α.hasLiftingProperty_iff j q).mpr (hj _ (fib _ hq))

end Agreement

end HomotopicalAlgebra

end

