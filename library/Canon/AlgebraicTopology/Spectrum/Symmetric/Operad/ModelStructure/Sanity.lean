import Canon.AlgebraicTopology.Spectrum.Symmetric.Operad.ModelStructure
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monad.Coequalizer
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.GroupTheory.Perm.Sign

universe v u v' u'

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

section RelativeTensor

variable {D : Type u'} [Category.{v'} D] {T : Monad C}

/-- A coequalizer of `(g, f)` is a coequalizer of `(f, g)`. -/
def isColimitCoforkSwap {X Y Z : D} {f g : X ⟶ Y} {π : Y ⟶ Z} {w : g ≫ π = f ≫ π}
    (t : IsColimit (Cofork.ofπ π w)) : IsColimit (Cofork.ofπ (f := f) (g := g) π w.symm) :=
  Cofork.IsColimit.mk' _ fun s => ⟨t.desc (Cofork.ofπ s.π s.condition.symm),
    t.fac (Cofork.ofπ s.π s.condition.symm) .one, fun hm => Cofork.IsColimit.hom_ext t
      (hm.trans (t.fac (Cofork.ofπ s.π s.condition.symm) .one).symm)⟩

variable (T) in
/-- The monad `T` as a right module over itself, `(T, μ)` (for an operad, `O₀[-] = O[-]`
with its multiplication). -/
def regularModule : T.RightModule C where
  F := (T : C ⥤ C)
  act := T.μ
  unit X := T.right_unit X
  assoc X := T.assoc X

/-- Test (`n = 0`): `U₀A = A`, i.e. `T ∘_T A ≅ A` for every algebra `A` (Beck's split
coequalizer `TTA ⇉ TA → A`). Catches `U_nA := O_n[A]` (no quotient) and a coequalizer of a
wrong pair (`M(α)` with itself, or `m_A` with itself).
Catalogue: ht-con-the-sigma-n-symmetric-spectrum-u-n-a-associated-to-an-o-alge. -/
theorem relativeTensor_regular [HasCoequalizers C] (A : T.Algebra) :
    Nonempty ((regularModule T).relativeTensor A ≅ A.A) :=
  ⟨(coequalizerIsCoequalizer _ _).coconePointUniqueUpToIso (Monad.beckCoequalizer A)⟩

/-- On a free algebra, `M ∘_T T(X) ≅ M(X)` for every right module `M`; for `M = O_n[-]`,
`U_n(O[X]) ≅ O_n[X]`. Catches a coequalizer of a wrong pair and `U_nA := O_n[A]`.
Catalogue: ht-con-the-sigma-n-symmetric-spectrum-u-n-a-associated-to-an-o-alge. -/
theorem relativeTensor_free [HasCoequalizers D] (M : T.RightModule D) (X : C) :
    Nonempty (M.relativeTensor (T.free.obj X) ≅ M.F.obj X) := by
  let s : IsSplitCoequalizer (M.act.app (T.obj X)) (M.F.map (T.μ.app X)) (M.act.app X) :=
    { rightSection := M.F.map (T.η.app X)
      leftSection := M.F.map (T.map (T.η.app X))
      condition := (M.assoc X).symm
      rightSection_π := M.unit X
      leftSection_bottom := by rw [← M.F.map_comp, T.right_unit]; exact M.F.map_id _
      leftSection_top := M.act.naturality (T.η.app X) }
  exact ⟨(coequalizerIsCoequalizer _ _).coconePointUniqueUpToIso
    (isColimitCoforkSwap s.isCoequalizer)⟩

end RelativeTensor

namespace MonoidalCategory

variable [MonoidalCategory C] {X Y : C} (f : X ⟶ Y)

/-- Degenerate `n = 0`: the punctured `0`-cube is empty, so `Q⁰(f)` is initial. Catches the
colimit of the whole cube (`Q⁰(f) = W(⊤) = 𝟙`).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
theorem tensorCubeLatching_zero_isInitial [HasColimitsOfShape (PuncturedCube (Fin 0)) C] :
    Nonempty (IsInitial (tensorCubeLatching f 0)) := by
  have h : ∀ j : PuncturedCube (Fin 0), False :=
    fun j => j.2 (Finset.eq_univ_of_forall fun i => i.elim0)
  exact ⟨IsInitial.ofUniqueHom
    (fun Z => colimit.desc _ ⟨Z, { app := fun j => (h j).elim, naturality := fun j => (h j).elim }⟩)
    (fun _ _ => colimit.hom_ext fun j => (h j).elim)⟩

/-- `n = 1`: `γ₁ : Q¹(f) → Y^(1)` is `f` (as an arrow, up to isomorphism). Catches the whole
cube in place of the punctured one, swapped roles of `X` and `Y`, and identities for `f`.
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
theorem tensorCubeLatchingMap_one [HasColimitsOfShape (PuncturedCube (Fin 1)) C] :
    Nonempty (Arrow.mk (tensorCubeLatchingMap f 1) ≅ Arrow.mk f) := by
  have hz : ∀ S : Finset (Fin 1), S ≠ Finset.univ → S ⊆ ∅ := by decide
  let z : PuncturedCube (Fin 1) := ⟨∅, by decide⟩
  let t : IsTerminal z := IsTerminal.ofUniqueHom (fun S => homOfLE (hz S.1 S.2))
    (fun _ _ => Subsingleton.elim _ _)
  let F := PuncturedCube.inclusion (Fin 1) ⋙ tensorCube f 1
  let e : colimit F ≅ F.obj z := colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal t F⟩
  have he : colimit.ι F z ≫ e.hom = 𝟙 _ := by
    rw [colimit.isoColimitCocone_ι_hom]
    exact (congrArg F.map (Subsingleton.elim (t.from z) (𝟙 z))).trans (F.map_id z)
  have hι : e.inv = colimit.ι F z := by
    rw [← Category.id_comp e.inv, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have key : ∀ (a b : Fin 2) (ha : a = 0) (hb : b = 1) (φ : a ⟶ b),
      eqToHom (congrArg (ComposableArrows.mk₁ f).obj ha) ≫ f =
        (ComposableArrows.mk₁ f).map φ ≫ eqToHom (congrArg (ComposableArrows.mk₁ f).obj hb) := by
    rintro a b rfl rfl φ
    simp only [eqToHom_refl, Category.comp_id]
    exact Category.id_comp f
  have ha : (subsetIndicator (0 : Fin 1)).obj ∅ = 0 := by decide
  have hb : (subsetIndicator (0 : Fin 1)).obj ⊤ = 1 := by decide
  have h0 : F.obj z = X := congrArg (ComposableArrows.mk₁ f).obj ha
  have h1 : (tensorCube f 1).obj ⊤ = Y := congrArg (ComposableArrows.mk₁ f).obj hb
  let φ := (subsetIndicator (0 : Fin 1)).map
    (isTerminalTop.from ((PuncturedCube.inclusion (Fin 1)).obj z))
  have h2 : e.inv ≫ tensorCubeLatchingMap f 1 = (ComposableArrows.mk₁ f).map φ := by
    rw [hι]
    exact colimit.ι_desc _ _
  have h3 : e.hom ≫ (e.inv ≫ tensorCubeLatchingMap f 1) ≫ eqToHom h1 =
      tensorCubeLatchingMap f 1 ≫ eqToHom h1 :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ eqToHom h1) (e.hom_inv_id_assoc (tensorCubeLatchingMap f 1)))
  exact ⟨Arrow.isoMk (e ≪≫ eqToIso h0) (eqToIso h1) ((Category.assoc e.hom (eqToHom h0) f).trans
    ((congrArg (e.hom ≫ ·) (key _ _ ha hb φ)).trans
      ((congrArg (fun k => e.hom ≫ k ≫ eqToHom h1) h2.symm).trans h3)))⟩

/-- Vertex for `n = 2`: `W({0}) = Y ⊗ X` (the `Y` at the coordinate in `S`, factors in
coordinate order). Catches swapped roles of `X` and `Y`, the reversed tensor order, and a cube
with constant vertices.
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
theorem tensorCube_obj_two : (tensorCube f 2).obj {0} = Y ⊗ X := by
  have h0 : (subsetIndicator (0 : Fin 2)).obj {0} = 1 := by decide
  have h1 : (subsetIndicator (1 : Fin 2)).obj {0} = 0 := by decide
  exact congrArg₂ (fun a b => (ComposableArrows.mk₁ f).obj a ⊗ (ComposableArrows.mk₁ f).obj b)
    h0 h1

/-- The span shape as the punctured square: `zero ↦ ∅`, `left ↦ {0}`, `right ↦ {1}`. -/
def spanToPuncturedSquare : WalkingSpan ⥤ PuncturedCube (Fin 2) where
  obj
    | none => ⟨∅, by decide⟩
    | some WalkingPair.left => ⟨{0}, by decide⟩
    | some WalkingPair.right => ⟨{1}, by decide⟩
  map {a b} φ := homOfLE (by
    cases φ with
    | id => exact le_rfl
    | init j => cases j <;> exact Finset.empty_subset _)

instance : spanToPuncturedSquare.Faithful where
  map_injective _ := Subsingleton.elim _ _

instance : spanToPuncturedSquare.Full where
  map_surjective {a b} φ := by
    have h := leOfHom φ
    refine ⟨?_, Subsingleton.elim _ _⟩
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
      first
        | exact 𝟙 _
        | exact WidePushoutShape.Hom.init _
        | exact absurd h (by decide)

instance : spanToPuncturedSquare.EssSurj where
  mem_essImage S := by
    have : S.1 = ∅ ∨ S.1 = {0} ∨ S.1 = {1} := by
      obtain ⟨T, hT⟩ := S
      revert T
      decide
    rcases this with h | h | h
    · exact ⟨none, ⟨eqToIso (Subtype.ext h.symm :
      spanToPuncturedSquare.obj (none) = S)⟩⟩
    · exact ⟨some WalkingPair.left, ⟨eqToIso (Subtype.ext h.symm :
      spanToPuncturedSquare.obj (some WalkingPair.left) = S)⟩⟩
    · exact ⟨some WalkingPair.right, ⟨eqToIso (Subtype.ext h.symm :
      spanToPuncturedSquare.obj (some WalkingPair.right) = S)⟩⟩

instance : spanToPuncturedSquare.IsEquivalence where

omit [MonoidalCategory C] in
/-- `mk₁ f` on `0 ⟶ 1` is `f`, up to the vertex equalities. -/
theorem mk₁_map_zero_one (a b : Fin 2) (ha : a = 0) (hb : b = 1) (φ : a ⟶ b) :
    (ComposableArrows.mk₁ f).map φ ≫ eqToHom (congrArg (ComposableArrows.mk₁ f).obj hb) =
      eqToHom (congrArg (ComposableArrows.mk₁ f).obj ha) ≫ f := by
  subst ha hb
  exact (Category.comp_id _).trans (Category.id_comp f).symm

omit [MonoidalCategory C] in
/-- `mk₁ f` on an identity is an identity, up to the vertex equalities. -/
theorem mk₁_map_const (a b c : Fin 2) (ha : a = c) (hb : b = c) (φ : a ⟶ b) :
    (ComposableArrows.mk₁ f).map φ ≫ eqToHom (congrArg (ComposableArrows.mk₁ f).obj hb) =
      eqToHom (congrArg (ComposableArrows.mk₁ f).obj ha) := by
  subst ha hb
  obtain rfl : φ = 𝟙 _ := Subsingleton.elim _ _
  rw [Functor.map_id, eqToHom_refl, Category.comp_id]

/-- The square `∅ ⊆ {0}` of the cube is `f ▷ X`. -/
theorem square_fst {a₀ a₁ b₀ b₁ : Fin 2} (φ₀ : a₀ ⟶ b₀) (φ₁ : a₁ ⟶ b₁) (h₀ : a₀ = 0)
    (h₀' : b₀ = 1) (h₁ : a₁ = 0) (h₁' : b₁ = 0) :
    (eqToHom (congrArg (ComposableArrows.mk₁ f).obj h₀) ⊗ₘ
        eqToHom (congrArg (ComposableArrows.mk₁ f).obj h₁)) ≫ (f ▷ X) =
      ((ComposableArrows.mk₁ f).map φ₀ ⊗ₘ (ComposableArrows.mk₁ f).map φ₁) ≫
        (eqToHom (congrArg (ComposableArrows.mk₁ f).obj h₀') ⊗ₘ
          eqToHom (congrArg (ComposableArrows.mk₁ f).obj h₁')) := by
  subst h₀ h₀' h₁ h₁'
  obtain rfl : φ₁ = 𝟙 _ := Subsingleton.elim _ _
  simp only [eqToHom_refl, Functor.map_id, id_tensorHom_id, Category.comp_id]
  exact (Category.id_comp _).trans (tensorHom_id f X).symm

/-- The square `∅ ⊆ {1}` of the cube is `X ◁ f`. -/
theorem square_snd {a₀ a₁ b₀ b₁ : Fin 2} (φ₀ : a₀ ⟶ b₀) (φ₁ : a₁ ⟶ b₁) (h₀ : a₀ = 0)
    (h₀' : b₀ = 0) (h₁ : a₁ = 0) (h₁' : b₁ = 1) :
    (eqToHom (congrArg (ComposableArrows.mk₁ f).obj h₀) ⊗ₘ
        eqToHom (congrArg (ComposableArrows.mk₁ f).obj h₁)) ≫ (X ◁ f) =
      ((ComposableArrows.mk₁ f).map φ₀ ⊗ₘ (ComposableArrows.mk₁ f).map φ₁) ≫
        (eqToHom (congrArg (ComposableArrows.mk₁ f).obj h₀') ⊗ₘ
          eqToHom (congrArg (ComposableArrows.mk₁ f).obj h₁')) := by
  subst h₀ h₀' h₁ h₁'
  obtain rfl : φ₀ = 𝟙 _ := Subsingleton.elim _ _
  simp only [eqToHom_refl, Functor.map_id, id_tensorHom_id, Category.comp_id]
  exact (Category.id_comp _).trans (id_tensorHom X f).symm

/-- Test (`n = 2`): `Q²(f)` is the pushout `X ⊗ Y ∪_{X ⊗ X} Y ⊗ X` of `f ▷ X` and `X ◁ f`
(the source of Mathlib's pushout-product `f □ f`). Catches the whole cube in place of the punctured
one (`Q²(f) = Y ⊗ Y`), a cube with `f` at the wrong coordinates, and swapped roles of `X` and `Y`.
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
theorem tensorCubeLatching_two [HasColimitsOfShape (PuncturedCube (Fin 2)) C]
    [HasPushout (f ▷ X) (X ◁ f)] :
    Nonempty (tensorCubeLatching f 2 ≅ pushout (f ▷ X) (X ◁ f)) := by
  let F := PuncturedCube.inclusion (Fin 2) ⋙ tensorCube f 2
  let i : ∀ (S : Finset (Fin 2)) (a b : C) (ha : (ComposableArrows.mk₁ f).obj
      ((subsetIndicator (0 : Fin 2)).obj S) = a) (hb : (ComposableArrows.mk₁ f).obj
      ((subsetIndicator (1 : Fin 2)).obj S) = b), (tensorCube f 2).obj S ≅ a ⊗ b :=
    fun _ _ _ ha hb => eqToIso ha ⊗ᵢ eqToIso hb
  have hE0 : (subsetIndicator (0 : Fin 2)).obj ∅ = 0 := by decide
  have hE1 : (subsetIndicator (1 : Fin 2)).obj ∅ = 0 := by decide
  have hl0 : (subsetIndicator (0 : Fin 2)).obj {0} = 1 := by decide
  have hl1 : (subsetIndicator (1 : Fin 2)).obj {0} = 0 := by decide
  have hr0 : (subsetIndicator (0 : Fin 2)).obj {1} = 0 := by decide
  have hr1 : (subsetIndicator (1 : Fin 2)).obj {1} = 1 := by decide
  let e : spanToPuncturedSquare ⋙ F ≅ span (f ▷ X) (X ◁ f) :=
    diagramIsoSpan _ ≪≫ spanExt
      (i ∅ X X (congrArg _ hE0) (congrArg _ hE1))
      (i {0} Y X (congrArg _ hl0) (congrArg _ hl1))
      (i {1} X Y (congrArg _ hr0) (congrArg _ hr1))
      (square_fst f ((subsetIndicator 0).map (homOfLE (Finset.empty_subset {0})))
        ((subsetIndicator 1).map (homOfLE (Finset.empty_subset {0}))) hE0 hl0 hE1 hl1)
      (square_snd f ((subsetIndicator 0).map (homOfLE (Finset.empty_subset {1})))
        ((subsetIndicator 1).map (homOfLE (Finset.empty_subset {1}))) hE0 hr0 hE1 hr1)
  exact ⟨(Functor.Final.colimitIso spanToPuncturedSquare F).symm ≪≫ HasColimit.isoOfNatIso e⟩

/-- `piTensor` of a family of identities of a constant family is the identity. -/
theorem piTensorMap_const (Y : C) : ∀ (k : ℕ) (φ : ((fun _ => Y) : Fin k → C) ⟶ fun _ => Y),
    (∀ j, φ j = 𝟙 Y) → (piTensor k).map φ = 𝟙 _ := by
  intro k φ h
  obtain rfl : φ = 𝟙 _ := funext h
  exact (piTensor k).map_id _

section Symmetric

variable [SymmetricCategory C]

/-- The braiding of the first two factors commutes with `Y ◁ Y ◁ g`. -/
theorem braid_assoc_whisker (Y : C) {P R : C} (g : P ⟶ R) (e₁ e₂ : Y ⟶ Y) (m : P ⟶ P)
    (h₁ : e₁ = 𝟙 Y) (h₂ : e₂ = 𝟙 Y) (hm : m = 𝟙 P) :
    ((α_ Y Y P).inv ≫ ((β_ Y Y).hom ▷ P) ≫ (α_ Y Y P).hom ≫ (e₁ ⊗ₘ (e₂ ⊗ₘ m))) ≫
        (Y ◁ Y ◁ g) =
      (Y ◁ Y ◁ g) ≫ ((α_ Y Y R).inv ≫ ((β_ Y Y).hom ▷ R) ≫ (α_ Y Y R).hom) := by
  subst h₁ h₂ hm
  simp only [id_tensorHom_id, Category.comp_id, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

omit [SymmetricCategory C] in
/-- The inductive step of `piTensorSwap_const`. -/
theorem whisker_swap_step (Y : C) {P R : C} (s m : P ⟶ P) (g : P ⟶ R) (t : R ⟶ R)
    (e : Y ⟶ Y) (he : e = 𝟙 Y) (hm : m = 𝟙 P) (hs : s ≫ g = g ≫ t) :
    ((Y ◁ s) ≫ (e ⊗ₘ m)) ≫ (Y ◁ g) = (Y ◁ g) ≫ (Y ◁ t) := by
  subst he hm
  simp only [id_tensorHom_id, Category.comp_id, ← whiskerLeft_comp, hs]

/-- The carrier pins the action: a `Σₙ`-action on the cube agreeing with the braidings on the
adjacent transpositions is unique (they generate `Σₙ`, `Equiv.Perm.mclosure_swap_castSucc_succ`).
Catches a carrier without `act_swap` or `act_mul`.
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
theorem TensorCubePermAction.subsingleton (n : ℕ) (P : TensorPowPermAction Y n) :
    Subsingleton (TensorCubePermAction f n P) := by
  refine ⟨fun W₁ W₂ => ?_⟩
  have key : ∀ σ S S' h, (W₁.act σ S S' h).hom = (W₂.act σ S S' h).hom := by
    let M : Submonoid (Equiv.Perm (Fin n)) :=
      { carrier := {σ | ∀ S S' h, (W₁.act σ S S' h).hom = (W₂.act σ S S' h).hom}
        one_mem' := fun S S' h => by
          obtain rfl : S = S' := Finset.map_refl.symm.trans h
          rw [W₁.act_one, W₂.act_one]
        mul_mem' := fun {σ τ} hσ hτ S S'' h'' => by
          rw [W₁.act_mul σ τ S _ S'' rfl ((Finset.map_map _ _ _).trans h''),
            W₂.act_mul σ τ S _ S'' rfl ((Finset.map_map _ _ _).trans h''),
            Iso.trans_hom, Iso.trans_hom, hσ, hτ] }
    rcases n with _ | m
    · intro σ S S' h
      obtain rfl : σ = 1 := Subsingleton.elim _ _
      exact (M.one_mem : (1 : Equiv.Perm (Fin 0)) ∈ M) S S' h
    · have hM : Submonoid.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) ≤ M :=
        (Submonoid.closure_le).2 fun _ ⟨i, hi⟩ => by
          subst hi
          intro S S' h
          exact (W₁.act_swap i.1 (by omega) S S' h).trans
            (W₂.act_swap i.1 (by omega) S S' h).symm
      intro σ
      exact hM ((Equiv.Perm.mclosure_swap_castSucc_succ m).symm ▸ Submonoid.mem_top σ)
  cases W₁
  cases W₂
  congr
  funext σ S S' h
  exact Iso.ext (key σ S S' h)

/-- On the constant family `(Y, …, Y)`, `piTensorSwap` is the transposition `rightTensorPowSwap`
of `Y^(n)` (through `piTensorConstIso`), as its docstring claims. Catches a braiding at the wrong
position, the wrong ordering of the swapped factors, and a missing associator.
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
theorem piTensorSwap_const (Y : C) : ∀ (n i : ℕ) (h : i + 1 < n),
    piTensorSwap n i h (fun _ => Y) ≫ (piTensorConstIso Y n).hom =
      (piTensorConstIso Y n).hom ≫ rightTensorPowSwap Y n i h
  | 0, _, h => absurd h (by omega)
  | 1, _, h => absurd h (by omega)
  | 2, 0, _ => by
    show ((β_ Y Y).hom ≫ (eqToHom _ ⊗ₘ eqToHom _)) ≫ (Y ◁ 𝟙 Y) = (Y ◁ 𝟙 Y) ≫ (β_ Y Y).hom
    simp only [eqToHom_refl, id_tensorHom_id, whiskerLeft_id, Category.comp_id,
      Category.id_comp]
  | n + 3, 0, _ =>
    braid_assoc_whisker Y (piTensorConstIso Y (n + 1)).hom _ _ _ (eqToHom_refl _ _)
      (eqToHom_refl _ _) (piTensorMap_const Y (n + 1) _ fun _ => eqToHom_refl _ _)
  | 2, _ + 1, h => absurd h (by omega)
  | n + 3, i + 1, h =>
    whisker_swap_step Y _ _ (piTensorConstIso Y (n + 2)).hom _ _ (eqToHom_refl _ _)
      (piTensorMap_const Y (n + 2) _ fun _ => eqToHom_refl _ _)
      (piTensorSwap_const Y (n + 2) i (by omega))

end Symmetric

end MonoidalCategory

section Balanced

variable [MonoidalCategory C] {G : Type*} [Monoid G] [HasColimitsOfShape (SingleObj G) C]

/-- `U ⊗ Q → U ∧_G Q` is an epimorphism coequalising the diagonal action: `U ∧_G Q` is a
quotient of `U ⊗ Q` by `G`. Catches `U ∧_G Q := U ⊗ Q` (no orbits).
Catalogue: ht-con-skeletal-filtration-of-an-operad-algebra-pushout. -/
theorem balancedTensor_quotient (U Q : Action C G) :
    ∃ π : (U ⊗ Q).V ⟶ (Action.balancedTensor U).obj Q,
      Epi π ∧ ∀ γ : G, (U ⊗ Q).ρ γ ≫ π = π :=
  ⟨colimit.ι ((Action.functorCategoryEquivalence C G).functor.obj (U ⊗ Q)) (SingleObj.star G),
    ⟨fun a b h => colimit.hom_ext fun j => by cases j; exact h⟩,
    fun γ => colimit.w ((Action.functorCategoryEquivalence C G).functor.obj (U ⊗ Q))
      (γ : SingleObj.star G ⟶ SingleObj.star G)⟩

/-- Degenerate case: for the trivial group the balanced tensor is the tensor,
`U ∧_G Q ≅ U ⊗ Q` (no orbits to take). Catches a colimit over the wrong category (e.g. the
discrete one on `G`, giving `|G|` copies) and a forgotten factor.
Catalogue: ht-con-skeletal-filtration-of-an-operad-algebra-pushout. -/
theorem balancedTensor_subsingleton [Subsingleton G] (U Q : Action C G) :
    Nonempty ((Action.balancedTensor U).obj Q ≅ U.V ⊗ Q.V) :=
  ⟨colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal
    (IsTerminal.ofUniqueHom (Y := SingleObj.star G) (fun _ => (1 : G))
      fun _ _ => Subsingleton.elim (α := G) _ _)
    ((Action.functorCategoryEquivalence C G).functor.obj (U ⊗ Q))⟩⟩

end Balanced

namespace MonoidalOperad.MonadStructure

variable [MonoidalCategory C] [SymmetricCategory C] {O : MonoidalOperad C}
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] {T : O.MonadStructure}

section Filtration

variable [HasCoequalizers C] [∀ n, HasColimitsOfShape (PuncturedCube (Fin n)) C]
  [∀ n, HasColimitsOfShape (SingleObj (Equiv.Perm (Fin n))) C]
  {M : ∀ n, T.ModuleFunctor n} {A : T.Algebra} {X Y : C} {f : X ⟶ Y}
  {g : T.free.obj X ⟶ A} [HasPushout g (T.free.map f)]

/-- The composite `A₀ → A_n` of the filtration. -/
def PushoutFiltration.fromZero (F : PushoutFiltration M A f g) : ∀ n, F.obj 0 ⟶ F.obj n
  | 0 => 𝟙 _
  | n + 1 => F.fromZero n ≫ F.map n

/-- Cells along an isomorphism are trivial: if `γ_{n+1}` is an isomorphism of `Σ_{n+1}`-objects
then `A_n → A_{n+1}` is an isomorphism (the square (6.9) is a pushout). Catches a filtration
whose squares only commute.
Catalogue: ht-con-skeletal-filtration-of-an-operad-algebra-pushout. -/
theorem PushoutFiltration.isIso_map_of_isIso_γ (F : PushoutFiltration M A f g) (n : ℕ)
    [IsIso (F.cubeAction (n + 1)).latchingHom] : IsIso (F.map n) :=
  (F.isPushout n).isIso_inl_of_isIso

/-- `A = A₀ → A_n → A ∪_{O(X)} O(Y)` is the inclusion of `A` for every `n`: the stages form a
filtration of the pushout under `A`. Catches stages not compatible with the maps to the pushout.
Catalogue: ht-con-skeletal-filtration-of-an-operad-algebra-pushout. -/
theorem PushoutFiltration.fromZero_toPushout (F : PushoutFiltration M A f g) (n : ℕ) :
    F.objZeroIso.inv ≫ F.fromZero n ≫ F.toPushout n = (pushout.inl g (T.free.map f)).f := by
  induction n with
  | zero =>
    simp only [PushoutFiltration.fromZero, Category.id_comp]
    exact F.toPushout_zero
  | succ n ih =>
    simp only [PushoutFiltration.fromZero, Category.assoc, F.map_toPushout]
    exact ih

/-- Exhaustion: the maps `A_n → A ∪_{O(X)} O(Y)` are jointly epimorphic, so two maps out of the
pushout agreeing on every stage agree. Catches a filtration whose stages do not exhaust the
pushout (e.g. `attach = 0` in a pointed `C`, with stages `A ∨ cofib(U ∧ γ)`).
Catalogue: ht-con-skeletal-filtration-of-an-operad-algebra-pushout. -/
theorem PushoutFiltration.toPushout_jointly_epi (F : PushoutFiltration M A f g) {Z : C}
    (u v : (pushout g (T.free.map f)).A ⟶ Z) (h : ∀ n, F.toPushout n ≫ u = F.toPushout n ≫ v) :
    u = v :=
  F.isColimit.hom_ext h

/-- Exhaustion: if every `A_n → A_{n+1}` is an isomorphism (e.g. every `γ_n` is, as for `f` an
isomorphism), then `A → A ∪_{O(X)} O(Y)` is an isomorphism. Catches stages that fall short of the
pushout.
Catalogue: ht-con-skeletal-filtration-of-an-operad-algebra-pushout. -/
theorem PushoutFiltration.isIso_inl_of_isIso_map (F : PushoutFiltration M A f g)
    [∀ n, IsIso (F.map n)] : IsIso (pushout.inl g (T.free.map f)).f := by
  have hI : ∀ n, IsIso (F.fromZero n) := fun n => by
    induction n with
    | zero => exact inferInstanceAs (IsIso (𝟙 _))
    | succ n ih => exact inferInstanceAs (IsIso (F.fromZero n ≫ F.map n))
  let e : ∀ n, F.obj 0 ≅ F.obj n := fun n => @asIso _ _ _ _ (F.fromZero n) (hI n)
  let c : Cocone (Functor.ofSequence F.map) := Cocone.mk (F.obj 0)
    (NatTrans.ofSequence (fun n => (e n).inv) fun n => by
      erw [Functor.ofSequence_map_homOfLE_succ]
      simp only [e, PushoutFiltration.fromZero, asIso_inv, IsIso.inv_comp]
      erw [IsIso.hom_inv_id_assoc, Category.comp_id])
  have hc : ∀ n, (e n).inv ≫ F.toPushout 0 = F.toPushout n := fun n => by
    have h := F.fromZero_toPushout n
    rw [← F.toPushout_zero, cancel_epi] at h
    rw [← h]
    exact (e n).inv_hom_id_assoc _
  have h1 : F.toPushout 0 ≫ F.isColimit.desc c = 𝟙 _ := by
    refine (F.isColimit.fac c 0).trans ?_
    change (e 0).inv = 𝟙 _
    simp only [e, PushoutFiltration.fromZero, asIso_inv, IsIso.inv_id]
  have h2 : F.isColimit.desc c ≫ F.toPushout 0 = 𝟙 (pushout g (T.free.map f)).A :=
    F.isColimit.hom_ext fun n => by
      have h := F.isColimit.fac c n
      simp only [c] at h
      erw [← Category.assoc, h, Category.comp_id, hc n]
      rfl
  rw [← F.toPushout_zero]
  exact ⟨⟨F.isColimit.desc c ≫ F.objZeroIso.hom,
    by rw [Category.assoc, reassoc_of% h1, Iso.inv_hom_id],
    by rw [Category.assoc, Iso.hom_inv_id_assoc, h2]⟩⟩

end Filtration

variable (T)

/-- Characterisation: an `O`-algebra map has the right lifting property against `K_O = O(K)`
iff its underlying map has it against `K` (free ⊣ forget); so `J_O`-injectives are the
underlying fibrations. Catches `K_O` := the algebra maps whose underlying map is in `K`.
Catalogue: ht-con-generating-acyclic-cofibrations-for-the-category-of-o-algebr. -/
theorem generatingMaps_rlp_iff (K : MorphismProperty C) {A B : T.Algebra} (p : A ⟶ B) :
    (T.generatingMaps K).rlp p ↔ K.rlp p.f := by
  constructor
  · intro h X Y j hj
    exact (T.toMonad.adj.hasLiftingProperty_iff j p).1 (h _ (K.map_mem_map T.free j hj))
  · rintro h X Y _ ⟨X', Y', j, hj, ⟨e⟩⟩
    have : HasLiftingProperty (T.free.map j) p :=
      (T.toMonad.adj.hasLiftingProperty_iff j p).2 (h j hj)
    exact HasLiftingProperty.of_arrow_iso_left e p

/-- `O(k) ∈ K_O` for `k ∈ K`: the free algebra maps on the generators are generators. Catches
`K_O` := the algebra maps whose underlying map is in `K` (`O(k)` has underlying `O[k]`, not `k`).
Catalogue: ht-con-generating-acyclic-cofibrations-for-the-category-of-o-algebr. -/
theorem free_map_mem_generatingMaps (K : MorphismProperty C) {X Y : C} (j : X ⟶ Y) (hj : K j) :
    T.generatingMaps K (T.free.map j) :=
  K.map_mem_map T.free j hj

/-- Degenerate case: the empty class generates no maps, `∅_O = O(∅) = ∅`. Catches a `K_O`
containing maps not coming from `K` (e.g. all isomorphisms, or all free maps).
Catalogue: ht-con-generating-acyclic-cofibrations-for-the-category-of-o-algebr. -/
theorem generatingMaps_bot : T.generatingMaps (⊥ : MorphismProperty C) = ⊥ := by
  ext A B p
  simp only [MonoidalOperad.MonadStructure.generatingMaps]
  constructor
  · rintro ⟨X, Y, j, hj, _⟩
    exact hj
  · intro h
    exact h.elim

section Initial

variable [HasInitial C]

/-- The family `oS(k) ⊗ X^(k) → X` of the initial operad, the unitor at `k = 1`. -/
def initialFamily (X : C) : ∀ k, (MonoidalOperad.initial C).ops k ⊗ rightTensorPow X k ⟶ X
  | 0 => (isInitialTensorRight _ initialIsInitial).to X
  | 1 => (λ_ X).hom
  | _ + 2 => (isInitialTensorRight _ initialIsInitial).to X

theorem initialFamily_invariant (T₀ : (MonoidalOperad.initial C).MonadStructure) (X : C) :
    ∀ k σ, (((MonoidalOperad.initial C).act k σ).hom ⊗ₘ ((T₀.powAction X k).act σ).hom) ≫
      initialFamily X k = initialFamily X k
  | 0, _ => (isInitialTensorRight _ initialIsInitial).hom_ext _ _
  | 1, σ => by
    obtain rfl : σ = 1 := Subsingleton.elim _ _
    rw [map_one, map_one]
    exact (congrArg (· ≫ initialFamily X 1) (id_tensorHom_id _ _)).trans (Category.id_comp _)
  | _ + 2, _ => (isInitialTensorRight _ initialIsInitial).hom_ext _ _

/-- For the initial operad, `η : X → oS[X]` is an isomorphism. -/
theorem isIso_η_initial (T₀ : (MonoidalOperad.initial C).MonadStructure) (X : C) :
    IsIso (T₀.toMonad.η.app X) := by
  obtain ⟨r, hr, -⟩ := T₀.existsUnique_desc X X (initialFamily X) (initialFamily_invariant T₀ X)
  have hη : T₀.toMonad.η.app X = (λ_ X).inv ≫ T₀.ι 1 X := by
    rw [T₀.η_app]
    exact congrArg ((λ_ X).inv ≫ ·) ((congrArg (· ≫ T₀.ι 1 X) (id_whiskerRight _ _)).trans
      (Category.id_comp _))
  refine ⟨r, (congrArg (· ≫ r) hη).trans ((Category.assoc _ _ _).trans
    ((congrArg ((λ_ X).inv ≫ ·) (hr 1)).trans (Iso.inv_hom_id (λ_ X)))), ?_⟩
  obtain ⟨_, _, hu⟩ := T₀.existsUnique_desc X (T₀.toMonad.obj X) (fun k => T₀.ι k X)
    (T₀.ι_invariant · X)
  refine (hu _ fun k => ?_).trans (hu _ fun _ => Category.comp_id _).symm
  rcases k with _ | _ | k
  · exact (isInitialTensorRight _ initialIsInitial).hom_ext _ _
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hr 1)).trans
      ((congrArg ((λ_ X).hom ≫ ·) hη).trans (Iso.hom_inv_id_assoc (λ_ X) _)))
  · exact (isInitialTensorRight _ initialIsInitial).hom_ext _ _

/-- For the initial operad `oS` (`oS[X] ≅ X` through `η`), the underlying maps of
`generatingMaps K` are the isomorphism closure of `K`. Catches `K_O` := all free maps, all
isomorphisms added, and a `K_O` missing the maps isomorphic to those of `K`.
Catalogue: ht-con-generating-acyclic-cofibrations-for-the-category-of-o-algebr. -/
theorem generatingMaps_initial (T₀ : (MonoidalOperad.initial C).MonadStructure)
    (K : MorphismProperty C) :
    (T₀.generatingMaps K).map T₀.toMonad.forget = K.isoClosure := by
  have : ∀ X, IsIso (T₀.toMonad.η.app X) := isIso_η_initial T₀
  have : IsIso T₀.toMonad.η := NatIso.isIso_of_isIso_app _
  rw [generatingMaps, free, MorphismProperty.map_map]
  exact (K.map_eq_of_iso (F := T₀.toMonad.free ⋙ T₀.toMonad.forget)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
      (asIso T₀.toMonad.η).symm)).trans (MorphismProperty.map_id_eq_isoClosure K)

end Initial

end MonoidalOperad.MonadStructure

end CategoryTheory

