import Canon.AlgebraicTopology.Spectrum.Symmetric.Operad
import Canon.AlgebraicTopology.HomotopyColimit.Cube
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Pi.Basic

universe v u v' u'

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Monad.RightModule

variable {D : Type u'} [Category.{v'} D] {T : Monad C}

/-- The relative tensor product `M ∘_T A` of a right `T`-module (`T`-functor) `M` with a
`T`-algebra `(A, α)`: the coequalizer of `M(α), m_A : M(TA) ⇉ M(A)`. For `M = O_n[-]` it is
Schwede's `U_nA`; for `M = T` it is `A` (Beck's split coequalizer `TTA ⇉ TA → A`).
See more: Schwede, Symmetric spectra, Construction 6.8.
Catalogue: ht-con-the-sigma-n-symmetric-spectrum-u-n-a-associated-to-an-o-alge. -/
def relativeTensor (M : T.RightModule D) (A : T.Algebra)
    [HasCoequalizer (M.F.map A.a) (M.act.app A.A)] : D :=
  coequalizer (M.F.map A.a) (M.act.app A.A)

end Monad.RightModule

/-- The inclusion `iP(S) → P(S)` of the punctured cube into the cube of subsets of `S`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def PuncturedCube.inclusion (S : Type*) [Fintype S] : PuncturedCube S ⥤ Finset S :=
  Monotone.functor (f := Subtype.val) fun _ _ h => h

namespace MonoidalCategory

variable [MonoidalCategory C]

/-- The tensor product `c₀ ⊗ (c₁ ⊗ (⋯ ⊗ c_{n-1}))` of a family, functorial in the family and
parenthesised like `X^(n)` (`rightTensorPow`): `𝟙` for `n = 0`, `c₀` for `n = 1`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def piTensor : ∀ n : ℕ, (Fin n → C) ⥤ C
  | 0 => (Functor.const _).obj (𝟙_ C)
  | 1 => Pi.eval (fun _ => C) 0
  | n + 2 => (Pi.eval (fun _ => C) 0).prod'
      (Pi.comap (fun _ => C) Fin.succ ⋙ piTensor (n + 1)) ⋙ tensor C

/-- The coordinate `S ↦ [i ∈ S]` of a subset, as a functor `P({0, …, n-1}) → [1] = {0 → 1}`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def subsetIndicator {n : ℕ} (i : Fin n) : Finset (Fin n) ⥤ Fin 2 :=
  Monotone.functor (f := fun S => if i ∈ S then 1 else 0) fun S T h => by
    dsimp only
    split_ifs with hS hT <;>
      first | exact le_rfl | decide | exact absurd (h hS) hT

/-- The `n`-cube `W : P({0, …, n-1}) → C` of `f : X → Y`: `W(S) = C₀ ⊗ (C₁ ⊗ ⋯ ⊗ C_{n-1})` with
`Cᵢ = Y` for `i ∈ S` and `Cᵢ = X` otherwise, `W(S ⊆ T)` the tensor of `f` at the coordinates in
`T - S` and identities elsewhere. `W(∅) = X^(n)`, `W(⊤) = Y^(n)`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def tensorCube {X Y : C} (f : X ⟶ Y) (n : ℕ) : Finset (Fin n) ⥤ C :=
  Functor.pi' (fun i => subsetIndicator i ⋙ ComposableArrows.mk₁ f) ⋙ piTensor n

variable {X Y : C} (f : X ⟶ Y) (n : ℕ) [HasColimitsOfShape (PuncturedCube (Fin n)) C]

/-- `Q^n(f)`: the colimit of the punctured `n`-cube of `f` (the cube `W` with its terminal vertex
`W(⊤) = Y^(n)` removed). `Q⁰(f)` is initial, `Q¹(f) = X`, `Q²(f) = X ⊗ Y ∪_{X ⊗ X} Y ⊗ X`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
abbrev tensorCubeLatching : C :=
  colimit (PuncturedCube.inclusion (Fin n) ⋙ tensorCube f n)

/-- The canonical map `γ_n : Q^n(f) → W(⊤) = Y^(n)` out of the colimit of the punctured cube,
restricting to `W(S ⊆ ⊤)` on the vertex `S`; `γ₁ = f`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def tensorCubeLatchingMap : tensorCubeLatching f n ⟶ (tensorCube f n).obj ⊤ :=
  colimit.desc _ ((coconeOfDiagramTerminal isTerminalTop (tensorCube f n)).whisker
    (PuncturedCube.inclusion (Fin n)))

/-- `(Y, …, Y)^⊗ ≅ Y^(n)`: the tensor of the constant family is the power `rightTensorPow`,
by identities through the common parenthesisation.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def piTensorConstIso (Y : C) : ∀ n, (piTensor n).obj (fun _ => Y) ≅ rightTensorPow Y n
  | 0 => Iso.refl _
  | 1 => Iso.refl _
  | n + 2 => whiskerLeftIso Y (piTensorConstIso Y (n + 1))

/-- `W(⊤) ≅ Y^(n)`: every coordinate of the terminal vertex of the cube is `Y`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def tensorCubeTopIso : (tensorCube f n).obj ⊤ ≅ rightTensorPow Y n :=
  (piTensor n).mapIso (Pi.isoMk fun i => eqToIso (by
    change (ComposableArrows.mk₁ f).obj (if i ∈ (⊤ : Finset (Fin n)) then 1 else 0) = Y
    simp only [Finset.top_eq_univ, Finset.mem_univ, ↓reduceIte]
    rfl)) ≪≫ piTensorConstIso Y n

/-- See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def piTensorSwap [BraidedCategory C] : ∀ (n i : ℕ) (h : i + 1 < n) (c : Fin n → C),
    (piTensor n).obj c ⟶ (piTensor n).obj (c ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩)
  | 0, _, h, _ => absurd h (by omega)
  | 1, _, h, _ => absurd h (by omega)
  | 2, 0, _, c => (β_ (c 0) (c (Fin.succ 0))).hom ≫
      (eqToHom (congrArg c (Equiv.swap_apply_left _ _).symm) ⊗ₘ
        eqToHom (congrArg c (Equiv.swap_apply_right _ _).symm))
  | n + 3, 0, _, c => (α_ _ _ _).inv ≫ ((β_ (c 0) (c (Fin.succ 0))).hom ▷ _) ≫ (α_ _ _ _).hom ≫
      (eqToHom (congrArg c (Equiv.swap_apply_left _ _).symm) ⊗ₘ
        (eqToHom (congrArg c (Equiv.swap_apply_right _ _).symm) ⊗ₘ
        (piTensor (n + 1)).map (fun j => eqToHom (congrArg c (Equiv.swap_apply_of_ne_of_ne
          (fun e => absurd (congrArg Fin.val e) (by simp only [Fin.val_succ]; omega))
          (fun e => absurd (congrArg Fin.val e) (by simp only [Fin.val_succ]; omega))).symm))))
  | n + 2, i + 1, h, c => (c 0 ◁ piTensorSwap (n + 1) i (by omega) (c ∘ Fin.succ)) ≫
      (eqToHom (congrArg c (Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero (⟨i, by omega⟩ : Fin (n + 1))).symm
          (Fin.succ_ne_zero (⟨i + 1, by omega⟩ : Fin (n + 1))).symm).symm) ⊗ₘ
        (piTensor (n + 1)).map (fun j => eqToHom (congrArg c
          ((Fin.succ_injective _).swap_apply _ _ j).symm)))

/-- `Y^(n)` as a `Σₙ`-object, with the permutation action `P` (`σ` moves factor `j` to `σ j`).
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def TensorPowPermAction.toAction [SymmetricCategory C] {Y : C} {n : ℕ}
    (P : TensorPowPermAction Y n) : Action C (Equiv.Perm (Fin n)) where
  V := rightTensorPow Y n
  ρ := (Aut.toEnd _).comp P.act

/-- The `Σₙ`-action on the cube `W` of `f : X → Y`: isomorphisms `σ : W(S) ≅ W(σS)` moving the
factor at position `j` to `σ j`, natural in `S`, a left action (`1`, products), each adjacent
transposition acting by the braiding of the swapped factors (`piTensorSwap`), and agreeing on
`W(⊤) ≅ Y^(n)` with the permutation action `P`. As for `TensorPowPermAction`, the braidings
satisfy the Coxeter relations, so the action exists and is unique; it is carried, not built.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
structure TensorCubePermAction [SymmetricCategory C] (P : TensorPowPermAction Y n) where
  /-- `σ : W(S) ≅ W(S')` for `S' = σS`. -/
  act : ∀ (σ : Equiv.Perm (Fin n)) (S S' : Finset (Fin n)), S.map σ.toEmbedding = S' →
    ((tensorCube f n).obj S ≅ (tensorCube f n).obj S')
  /-- The identity acts trivially. -/
  act_one : ∀ S h, act 1 S S h = Iso.refl _
  /-- `στ` acts by `τ`, then `σ`. -/
  act_mul : ∀ σ τ S S' S'' (h : S.map τ.toEmbedding = S') (h' : S'.map σ.toEmbedding = S'')
    (h'' : S.map (σ * τ).toEmbedding = S''), act (σ * τ) S S'' h'' = act τ S S' h ≪≫ act σ S' S'' h'
  /-- The action is natural in `S` (a map of cubes over `S ↦ σS`). -/
  naturality : ∀ σ {S T S' T' : Finset (Fin n)} (hST : S ≤ T) (hS : S.map σ.toEmbedding = S')
    (hT : T.map σ.toEmbedding = T'), (tensorCube f n).map (homOfLE hST) ≫ (act σ T T' hT).hom =
      (act σ S S' hS).hom ≫ (tensorCube f n).map (homOfLE (by
        subst hS hT; exact Finset.map_subset_map.2 hST))
  /-- The adjacent transposition `(i i+1)` acts by the braiding of the factors `i, i+1`. -/
  act_swap : ∀ (i : ℕ) (h : i + 1 < n) (S S' : Finset (Fin n))
    (hS : S.map (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩).toEmbedding = S'),
    (act (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) S S' hS).hom =
      piTensorSwap n i h (fun j => (ComposableArrows.mk₁ f).obj ((subsetIndicator j).obj S)) ≫
        (piTensor n).map (fun j => eqToHom (congrArg (ComposableArrows.mk₁ f).obj (by
          subst hS
          change (if _ ∈ S then 1 else 0) = if j ∈ _ then 1 else 0
          simp only [Finset.mem_map_equiv, Equiv.symm_swap])))
  /-- On `W(⊤) ≅ Y^(n)` the action is `P`. -/
  act_top : ∀ σ (h : (⊤ : Finset (Fin n)).map σ.toEmbedding = ⊤),
    (act σ ⊤ ⊤ h).hom ≫ (tensorCubeTopIso f n).hom = (tensorCubeTopIso f n).hom ≫ (P.act σ).hom

namespace TensorCubePermAction

variable {f n} [SymmetricCategory C] {P : TensorPowPermAction Y n} (W : TensorCubePermAction f n P)

local notation "𝒲" => PuncturedCube.inclusion (Fin n) ⋙ tensorCube f n

/-- The proper subset `σS` of a proper subset `S`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def _root_.CategoryTheory.PuncturedCube.perm (σ : Equiv.Perm (Fin n)) (S : PuncturedCube (Fin n)) :
    PuncturedCube (Fin n) :=
  ⟨S.1.map σ.toEmbedding, fun h => S.2 (Finset.map_injective σ.toEmbedding
    (h.trans (Finset.map_univ_equiv σ).symm))⟩

/-- The action `σ : Q^n(f) → Q^n(f)` on the colimit of the punctured cube, induced by
`W(S) ≅ W(σS)` on the vertices.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def actLatching (σ : Equiv.Perm (Fin n)) : tensorCubeLatching f n ⟶ tensorCubeLatching f n :=
  colimit.desc 𝒲
    { pt := tensorCubeLatching f n
      ι :=
        { app := fun S => (W.act σ S.1 _ rfl).hom ≫ colimit.ι 𝒲 (S.perm σ)
          naturality := fun S T φ => by
            have hw := colimit.w 𝒲
              (homOfLE (Finset.map_subset_map.2 (leOfHom φ)) : S.perm σ ⟶ T.perm σ)
            simp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
              Functor.const_obj_map, Category.comp_id] at hw ⊢
            refine (Category.assoc _ _ _).symm.trans ?_
            erw [W.naturality σ (leOfHom φ) rfl rfl, Category.assoc]
            exact congrArg _ hw } }

/-- `Q^n(f)` as a `Σₙ`-object: `σ` acts on the colimit of the punctured cube through
`W(S) ≅ W(σS)` (a proper subset goes to a proper subset).
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def latching : Action C (Equiv.Perm (Fin n)) where
  V := tensorCubeLatching f n
  ρ :=
    { toFun := W.actLatching
      map_one' := colimit.hom_ext fun S => by
        have tr : ∀ (R : PuncturedCube (Fin n)) (_ : R = S) h,
            (W.act 1 S.1 R.1 h).hom ≫ colimit.ι 𝒲 R = colimit.ι 𝒲 S := by
          rintro R rfl h
          rw [W.act_one, Iso.refl_hom]
          exact Category.id_comp _
        exact (colimit.ι_desc _ _).trans ((tr (S.perm 1) (Subtype.ext (by exact Finset.map_refl))
          rfl).trans (Category.comp_id _).symm)
      map_mul' := fun σ τ => colimit.hom_ext fun S => by
        have hι : ∀ ρ R, colimit.ι 𝒲 R ≫ W.actLatching ρ =
            (W.act ρ R.1 _ rfl).hom ≫ colimit.ι 𝒲 (R.perm ρ) := fun _ _ => colimit.ι_desc _ _
        have e : S.1.map (σ * τ).toEmbedding = (S.1.map τ.toEmbedding).map σ.toEmbedding :=
          (Finset.map_map τ.toEmbedding σ.toEmbedding S.1).symm
        have tr : ∀ (R R' : PuncturedCube (Fin n)) (_ : R = R') h h',
            (W.act (σ * τ) S.1 R.1 h).hom ≫ colimit.ι 𝒲 R =
              (W.act (σ * τ) S.1 R'.1 h').hom ≫ colimit.ι 𝒲 R' := by
          rintro R R' rfl h h'
          rfl
        change colimit.ι 𝒲 S ≫ W.actLatching (σ * τ) =
          colimit.ι 𝒲 S ≫ W.actLatching τ ≫ W.actLatching σ
        refine (hι (σ * τ) S).trans (Eq.trans ?_ (Category.assoc _ _ _))
        refine Eq.trans ?_ (congrArg (· ≫ W.actLatching σ) (hι τ S)).symm
        refine Eq.trans ?_ (Category.assoc _ _ _).symm
        refine Eq.trans ?_ (congrArg ((W.act τ S.1 _ rfl).hom ≫ ·) (hι σ (S.perm τ))).symm
        refine (tr (S.perm (σ * τ)) ((S.perm τ).perm σ) (Subtype.ext e) rfl e).trans ?_
        rw [W.act_mul σ τ S.1 (S.perm τ).1 ((S.perm τ).perm σ).1 rfl rfl e, Iso.trans_hom]
        exact Category.assoc _ _ _ }

/-- `γ_n : Q^n(f) → Y^(n)` as a map of `Σₙ`-objects, from `Q^n(f)` with the cube's action to
`Y^(n)` with the permutation action `P`: underlying map `Q^n(f) → W(⊤) ≅ Y^(n)`.
See more: Schwede, Symmetric spectra, §6, unnumbered (prose before Definition 6.6).
Catalogue: ht-con-the-n-cube-of-smash-products-of-a-morphism-and-its-punctured. -/
def latchingHom : W.latching ⟶ P.toAction where
  hom := tensorCubeLatchingMap f n ≫ (tensorCubeTopIso f n).hom
  comm σ := colimit.hom_ext fun S => by
    have h1 : colimit.ι 𝒲 S ≫ W.actLatching σ =
        (W.act σ S.1 _ rfl).hom ≫ colimit.ι 𝒲 (S.perm σ) := colimit.ι_desc _ _
    have h2 : ∀ R : PuncturedCube (Fin n), colimit.ι 𝒲 R ≫ tensorCubeLatchingMap f n =
        (tensorCube f n).map (homOfLE (le_top : R.1 ≤ ⊤)) := fun R =>
      (colimit.ι_desc _ _).trans (congrArg (tensorCube f n).map (Subsingleton.elim _ _))
    have h3 := W.naturality σ (le_top : S.1 ≤ ⊤) rfl (Finset.map_univ_equiv σ)
    have h4 := W.act_top σ (Finset.map_univ_equiv σ)
    change colimit.ι 𝒲 S ≫ W.actLatching σ ≫ tensorCubeLatchingMap f n ≫
        (tensorCubeTopIso f n).hom =
      colimit.ι 𝒲 S ≫ (tensorCubeLatchingMap f n ≫ (tensorCubeTopIso f n).hom) ≫ (P.act σ).hom
    erw [Category.assoc (tensorCubeLatchingMap f n), reassoc_of% h1,
      Category.assoc, reassoc_of% (h2 (S.perm σ)),
      reassoc_of% (h2 S), ← h4, reassoc_of% h3]
    rfl

end TensorCubePermAction

end MonoidalCategory

namespace Action

variable [MonoidalCategory C] {G : Type*} [Monoid G] [HasColimitsOfShape (SingleObj G) C]

/-- The balanced tensor product `U ∧_G − : G-objects → C`: `U ∧_G Q` is the colimit over the
one-object category of `G` (the orbits) of `U ⊗ Q` with the diagonal action.
See more: Schwede, Symmetric spectra, §6, unnumbered, including equation (6.9).
Catalogue: ht-con-skeletal-filtration-of-an-operad-algebra-pushout. -/
def balancedTensor (U : Action C G) : Action C G ⥤ C :=
  tensorLeft U ⋙ (Action.functorCategoryEquivalence C G).functor ⋙ colim

/-- The projection of `U ⊗ Q` to `U ∧_G Q`, the orbits of the diagonal action. -/
def toBalancedTensor (U Q : Action C G) : U.V ⊗ Q.V ⟶ (balancedTensor U).obj Q :=
  colimit.ι ((Action.functorCategoryEquivalence C G).functor.obj (U ⊗ Q)) (SingleObj.star G)

end Action

namespace MonoidalOperad.MonadStructure

variable [MonoidalCategory C] [SymmetricCategory C] {O : MonoidalOperad C}
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] {T : O.MonadStructure}

/-- The `Σₙ`-object `U_nA` of an `O`-algebra `(A, α)`: the coequalizer in `Σₙ`-objects of
`O_n(α), m_A : O_n[O[A]] ⇉ O_n[A]`. `U₀A = A`, and `U_n(O[X]) = O_n[X]`.
See more: Schwede, Symmetric spectra, Construction 6.8.
Catalogue: ht-con-the-sigma-n-symmetric-spectrum-u-n-a-associated-to-an-o-alge. -/
def ModuleFunctor.envelope [HasCoequalizers C] {n : ℕ} (M : T.ModuleFunctor n)
    (A : T.Algebra) : Action C (Equiv.Perm (Fin n)) :=
  M.toRightModule.relativeTensor A

/-- The map `O(k+n) ⊗ A^(k) → O_n[A] → U_nA`. -/
def ModuleFunctor.toEnvelope [HasCoequalizers C] {n : ℕ} (M : T.ModuleFunctor n) (A : T.Algebra)
    (k : ℕ) : O.ops (k + n) ⊗ rightTensorPow A.A k ⟶ (M.envelope A).V :=
  M.ι k A.A ≫ (coequalizer.π (M.toRightModule.F.map A.a) (M.toRightModule.act.app A.A)).hom

/-- The product of `k + n` factors in an `O`-algebra `B`, the factors given in two blocks. -/
def blockProduct (B : T.Algebra) (k n : ℕ) :
    O.ops (k + n) ⊗ (rightTensorPow B.A k ⊗ rightTensorPow B.A n) ⟶ B.A :=
  (O.ops (k + n) ◁ (rightTensorPowAdd B.A k n).hom) ≫ T.ι (k + n) B.A ≫ B.a

variable (T) in
/-- The generating maps `K_O = O(K)` of `O`-algebras for a class `K` of maps of `C`: the free
`O`-algebra maps `O[k]`, `k ∈ K`, up to isomorphism. `I_O = O(I)` and `J_O = O(J)` for the
generating (acyclic) cofibrations `I`, `J` of a stable model structure on `Sp^Σ`.
See more: Schwede, Symmetric spectra, p. 379, prose (proof of Theorem 6.1).
Catalogue: ht-con-generating-acyclic-cofibrations-for-the-category-of-o-algebr. -/
def generatingMaps (K : MorphismProperty C) : MorphismProperty T.Algebra :=
  K.map T.free

/-- The filtration `A = A₀ → A₁ → ⋯` of the pushout `A ∪_{O(X)} O(Y)` of `O`-algebras along the
free extension `O(f)` (for `g : O(X) → A`), carried with its laws: the `Σₙ`-action on the cube of
`f` (so `Q^n(f)` carries the cube's action and `γ_n` lands in `Y^(n)` with `T.powAction Y n`),
`A_n` the pushout (6.9) of `U_nA ∧_{Σₙ} Q^n(f) → A_{n-1}` along `U_nA ∧_{Σₙ} γ_n`, mapping
compatibly to the pushout, `A₀ → A ∪_{O(X)} O(Y)` its inclusion, and `A ∪_{O(X)} O(Y)` the
colimit of the `A_n`. These laws do not say where the cells go in `A ∪_{O(X)} O(Y)`: an
automorphism of it in `C` that fixes `A` turns one filtration into another. In the source's
filtration the cells go to products; that is `PushoutFiltration.IsMultiplicative`, to be asked in
addition. The attaching maps are constrained by the laws only: the source's formula for them
(through the summands of `O_n[A ⊔ X]`) is not realised. With `IsMultiplicative` they are as in the
source after the map `A_n → A ∪_{O(X)} O(Y)`.
See more: Schwede, Symmetric spectra, §6, unnumbered, including equation (6.9).
Catalogue: ht-con-skeletal-filtration-of-an-operad-algebra-pushout. -/
structure PushoutFiltration [HasCoequalizers C] [∀ n, HasColimitsOfShape (PuncturedCube (Fin n)) C]
    [∀ n, HasColimitsOfShape (SingleObj (Equiv.Perm (Fin n))) C]
    (M : ∀ n, T.ModuleFunctor n) (A : T.Algebra) {X Y : C} (f : X ⟶ Y)
    (g : T.free.obj X ⟶ A) [HasPushout g (T.free.map f)] where
  /-- The `Σₙ`-action on the cube of `f`, agreeing on `W(⊤) ≅ Y^(n)` with `T.powAction Y n`:
  `Q^n(f)` is `(cubeAction n).latching` and `γ_n` is `(cubeAction n).latchingHom`. -/
  cubeAction : ∀ n, TensorCubePermAction f n (T.powAction Y n)
  /-- The stages `A_n`. -/
  obj : ℕ → C
  /-- `A₀ = A`. -/
  objZeroIso : obj 0 ≅ A.A
  /-- The maps `A_n → A_{n+1}`. -/
  map : ∀ n, obj n ⟶ obj (n + 1)
  /-- The attaching maps `U_{n+1}A ∧_{Σ_{n+1}} Q^{n+1}(f) → A_n`. -/
  attach : ∀ n, (Action.balancedTensor ((M (n + 1)).envelope A)).obj
    (cubeAction (n + 1)).latching ⟶ obj n
  /-- The cells `U_{n+1}A ∧_{Σ_{n+1}} Y^(n+1) → A_{n+1}`. -/
  cell : ∀ n, (Action.balancedTensor ((M (n + 1)).envelope A)).obj
    (T.powAction Y (n + 1)).toAction ⟶ obj (n + 1)
  /-- The square (6.9) is a pushout. -/
  isPushout : ∀ n, IsPushout (attach n)
    ((Action.balancedTensor ((M (n + 1)).envelope A)).map (cubeAction (n + 1)).latchingHom)
    (map n) (cell n)
  /-- The maps `A_n → A ∪_{O(X)} O(Y)`. -/
  toPushout : ∀ n, obj n ⟶ (pushout g (T.free.map f)).A
  /-- `A₀ → A ∪_{O(X)} O(Y)` is the inclusion of `A`. -/
  toPushout_zero : objZeroIso.inv ≫ toPushout 0 = (pushout.inl g (T.free.map f)).f
  /-- The maps to the pushout are compatible with the filtration. -/
  map_toPushout : ∀ n, map n ≫ toPushout (n + 1) = toPushout n
  /-- Exhaustion: `A ∪_{O(X)} O(Y)` is the colimit of `A₀ → A₁ → ⋯` with the maps `toPushout`. -/
  isColimit : IsColimit (Cocone.mk (F := Functor.ofSequence map) (pushout g (T.free.map f)).A
    (NatTrans.ofSequence toPushout fun n => by
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact (map_toPushout n).trans (Category.comp_id _).symm))

/-- The filtration is that of the source: it counts the factors from `Y`. A cell
`[c; a₁, …, a_k; y₁, …, y_{n+1}]` of `A_{n+1}`, with an operation `c` of `O(k+n+1)`, factors `aᵢ` of
`A` and `yⱼ` of `Y`, goes to the product `c(a₁, …, a_k, y₁, …, y_{n+1})` in `A ∪_{O(X)} O(Y)`.
See more: Schwede, Symmetric spectra, §6, unnumbered, including equation (6.9) and Lemma 6.10. -/
def PushoutFiltration.IsMultiplicative [HasCoequalizers C]
    [∀ n, HasColimitsOfShape (PuncturedCube (Fin n)) C]
    [∀ n, HasColimitsOfShape (SingleObj (Equiv.Perm (Fin n))) C]
    {M : ∀ n, T.ModuleFunctor n} {A : T.Algebra} {X Y : C} {f : X ⟶ Y} {g : T.free.obj X ⟶ A}
    [HasPushout g (T.free.map f)] (F : PushoutFiltration M A f g) : Prop :=
  ∀ n k, ((M (n + 1)).toEnvelope A k ▷ rightTensorPow Y (n + 1)) ≫
      Action.toBalancedTensor ((M (n + 1)).envelope A) (T.powAction Y (n + 1)).toAction ≫
        F.cell n ≫ F.toPushout (n + 1) =
    (α_ _ _ _).hom ≫ (O.ops (k + (n + 1)) ◁
      (rightTensorPowMap (pushout.inl g (T.free.map f)).f k ⊗ₘ
        rightTensorPowMap (T.toMonad.η.app Y ≫ (pushout.inr g (T.free.map f)).f) (n + 1))) ≫
      blockProduct (pushout g (T.free.map f)) k (n + 1)

end MonoidalOperad.MonadStructure

end CategoryTheory
