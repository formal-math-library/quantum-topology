import Canon.CategoryTheory.Presentable.DGCategory
import Canon.CategoryTheory.Presentable.DGCategory.Compact
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

universe w v u u'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {X : SSet.{u}}

/-- The vertex of a square `q : □² ⟶ X` at the corner `S ⊆ {0, 1}`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §1.4.1, unnumbered.
Catalogue: rt-con-t-structure-tensor-product-stable-categories. -/
noncomputable def cubeCorner (q : cube 2 ⟶ X) (S : Finset (Fin 2)) : X _⦋0⦌ :=
  q.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (ULift.up S))

/-- `a → b → c` is a fiber sequence: a cartesian square with corners `a` (`∅`), `b`
(`{0}`), a zero object (`{1}`) and `c` (`{0, 1}`).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §1.4.1, unnumbered.
Catalogue: rt-con-t-structure-tensor-product-stable-categories. -/
def IsFiberSequence (a b c : X _⦋0⦌) : Prop :=
  ∃ q : cube 2 ⟶ X, IsCartesianCube q ∧ cubeCorner q ∅ = a ∧ cubeCorner q {0} = b ∧
    IsZeroObject X (cubeCorner q {1}) ∧ cubeCorner q Finset.univ = c

/-- `P` is closed under small colimits and under extensions (middle terms of fiber
sequences).
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §1.4.1, unnumbered.
Catalogue: rt-con-t-structure-tensor-product-stable-categories. -/
def IsClosedUnderColimitsAndExtensions (P : X _⦋0⦌ → Prop) : Prop :=
  (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
    (∀ k : K _⦋0⦌, P (p.app _ k)) → IsColimitCocone c → P (coconeApex c)) ∧
  ∀ a b c : X _⦋0⦌, IsFiberSequence a b c → P a → P c → P b

end SSet

namespace CategoryTheory

variable {A : Type u'} [Ring A] {C : Type u} [Category.{v} C] [Preadditive C]

/-- For `X ∈ A-mod⊗C` (an action `ρ : A →+* End X`), the functor `M ↦ M ⊗_A X` from right
`A`-modules, with `m ↦ m ⊗ -` universal among `φ : M →+ Hom(X, Y)` with `φ(m a) = φ(m) ∘ ρ(a)`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.4, prose.
Catalogue: rt-def-flat-object-derived-tensor-product-functor. -/
structure TensorWithModuleObject {X : C} (ρ : A →+* End X) where
  /-- The functor `M ↦ M ⊗_A X`. -/
  functor : ModuleCat.{u'} Aᵐᵒᵖ ⥤ C
  /-- `m ↦ m ⊗ - : X ⟶ M ⊗_A X`. -/
  unit (M : ModuleCat.{u'} Aᵐᵒᵖ) : M →+ (X ⟶ functor.obj M)
  unit_smul (M : ModuleCat.{u'} Aᵐᵒᵖ) (a : A) (m : M) :
    unit M (MulOpposite.op a • m) = ρ a ≫ unit M m
  unit_naturality {M M' : ModuleCat.{u'} Aᵐᵒᵖ} (g : M ⟶ M') (m : M) :
    unit M' (g.hom m) = unit M m ≫ functor.map g
  universal (M : ModuleCat.{u'} Aᵐᵒᵖ) (Y : C) (φ : M →+ (X ⟶ Y)) :
    (∀ (a : A) (m : M), φ (MulOpposite.op a • m) = ρ a ≫ φ m) →
      ∃! f : functor.obj M ⟶ Y, ∀ m, unit M m ≫ f = φ m

/-- `X ∈ A-mod⊗C` is *`A`-flat*: `M ↦ M ⊗_A X : A^op-mod → C` exists and is exact.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.4, prose.
Catalogue: rt-def-flat-object-derived-tensor-product-functor. -/
def IsFlatModuleObject {X : C} (ρ : A →+* End X) : Prop :=
  ∃ T : TensorWithModuleObject ρ, PreservesFiniteLimits T.functor ∧
    PreservesFiniteColimits T.functor

/-- A category cofibered over `(Δ)` (increasing injections) with fibres `fiber n`:
push-forwards `α·` and comparisons `(αβ)· ≅ α·β·`, `id· ≅ id`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
structure CofiberedOverDelta (fiber : ℕ → Type u) [∀ n, Category.{v} (fiber n)] where
  /-- The push-forward `α·`. -/
  push {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) : fiber n ⥤ fiber m
  /-- `(αβ)· ≅ α· ∘ β·`. -/
  pushComp {l n m : ℕ} (β : Fin (l + 1) ↪o Fin (n + 1)) (α : Fin (n + 1) ↪o Fin (m + 1)) :
    push (β.trans α) ≅ push β ⋙ push α
  /-- `id· ≅ id`. -/
  pushId (n : ℕ) : push (RelEmbedding.refl (· ≤ ·)) ≅ 𝟭 (fiber n)

namespace CofiberedOverDelta

variable {fiber : ℕ → Type u} [∀ n, Category.{v} (fiber n)] (F : CofiberedOverDelta fiber)

/-- The pseudofunctor coherences of the comparisons (associativity, units).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
def IsCoherent : Prop :=
  (∀ {k l n m : ℕ} (γ : Fin (k + 1) ↪o Fin (l + 1)) (β : Fin (l + 1) ↪o Fin (n + 1))
    (α : Fin (n + 1) ↪o Fin (m + 1)) (x : fiber k),
    (F.pushComp (γ.trans β) α).hom.app x ≫ (F.push α).map ((F.pushComp γ β).hom.app x) =
      (F.pushComp γ (β.trans α)).hom.app x ≫ (F.pushComp β α).hom.app ((F.push γ).obj x)) ∧
  (∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) (x : fiber n),
    (F.pushComp (RelEmbedding.refl (· ≤ ·)) α).hom.app x ≫
      (F.push α).map ((F.pushId n).hom.app x) = 𝟙 _) ∧
  ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) (x : fiber n),
    (F.pushComp α (RelEmbedding.refl (· ≤ ·))).hom.app x ≫ (F.pushId m).hom.app _ = 𝟙 _

/-- A (lax) section `(M_n, α_* : α·M_n → M_m)` with `(αβ)_* = α_* ∘ α·(β_*)`, `id_* = id`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
structure Section where
  /-- The component `M_n`. -/
  obj (n : ℕ) : fiber n
  /-- The structure morphism `α_* : α·M_n → M_m`. -/
  str {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) : (F.push α).obj (obj n) ⟶ obj m
  str_trans {l n m : ℕ} (β : Fin (l + 1) ↪o Fin (n + 1)) (α : Fin (n + 1) ↪o Fin (m + 1)) :
    str (β.trans α) = (F.pushComp β α).hom.app (obj l) ≫ (F.push α).map (str β) ≫ str α
  str_refl (n : ℕ) : str (RelEmbedding.refl (· ≤ ·)) = (F.pushId n).hom.app (obj n)

variable {F}

/-- Morphisms of sections: components commuting with the structure morphisms.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
@[ext]
structure Section.Hom (s t : F.Section) where
  /-- The component at `Δ_n`. -/
  app (n : ℕ) : s.obj n ⟶ t.obj n
  comm {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)) :
    (F.push α).map (app n) ≫ t.str α = s.str α ≫ app m

/-- The category of sections.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
instance : Category F.Section where
  Hom := Section.Hom
  id s := ⟨fun _ => 𝟙 _, fun α => by rw [Functor.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨fun n => f.app n ≫ g.app n, fun α => by
    rw [Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp f := Section.Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Section.Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Section.Hom.ext (funext fun _ => Category.assoc _ _ _)

variable (F)

/-- Cocartesian sections: every structure morphism `α_*` is an isomorphism.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
def isCocartesian : ObjectProperty F.Section :=
  fun s => ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)), IsIso (s.str α)

variable {F} in
/-- The isomorphism of sections with components `e n : M_n ≅ N_n` commuting with the
structure morphisms.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
def Section.isoMk {s t : F.Section} (e : ∀ n, s.obj n ≅ t.obj n)
    (comm : ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)),
      (F.push α).map (e n).hom ≫ t.str α = s.str α ≫ (e m).hom) : s ≅ t where
  hom := ⟨fun n => (e n).hom, comm⟩
  inv := ⟨fun n => (e n).inv, fun α => by
    rw [Iso.eq_comp_inv, Category.assoc, ← comm, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      Functor.map_id, Category.id_comp]⟩
  hom_inv_id := Section.Hom.ext (funext fun n => (e n).hom_inv_id)
  inv_hom_id := Section.Hom.ext (funext fun n => (e n).inv_hom_id)

/-- The opposite cofibered category `n ↦ (fiber n)ᵒᵖ`, push-forwards `(α·)ᵒᵖ`; its
sections `(M_n, α^* : M_m → α·M_n)` are BD's `sec⁻` (up to `ᵒᵖ`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
def op : CofiberedOverDelta fun n => (fiber n)ᵒᵖ where
  push α := (F.push α).op
  pushComp β α := NatIso.op (F.pushComp β α).symm
  pushId n := NatIso.op (F.pushId n).symm

end CofiberedOverDelta

/-- BD's `M·`, a coherent `(Δ)`-family of abelian categories with exact `α·`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
structure AbelianDeltaFamily (fiber : ℕ → Type u) [∀ n, Category.{v} (fiber n)]
    [∀ n, Abelian (fiber n)] extends CofiberedOverDelta fiber where
  [additive : ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)), (push α).Additive]
  [preservesFiniteLimits : ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)),
    PreservesFiniteLimits (push α)]
  [preservesFiniteColimits : ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)),
    PreservesFiniteColimits (push α)]
  coherent : CofiberedOverDelta.IsCoherent toCofiberedOverDelta

attribute [instance] AbelianDeltaFamily.additive AbelianDeltaFamily.preservesFiniteLimits
  AbelianDeltaFamily.preservesFiniteColimits

namespace AbelianDeltaFamily

variable {fiber : ℕ → Type u} [∀ n, Category.{v} (fiber n)] [∀ n, Abelian (fiber n)]
  (M : AbelianDeltaFamily fiber)

/-- The `(Δ)`-family `n ↦ C(M_n)` of cochain complexes, `α·` applied termwise.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
noncomputable def complexes : CofiberedOverDelta fun n => CochainComplex (fiber n) ℤ where
  push α := (M.push α).mapHomologicalComplex _
  pushComp β α := NatIso.mapHomologicalComplex (M.pushComp β α) _ ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) _).symm
  pushId n := NatIso.mapHomologicalComplex (M.pushId n) _ ≪≫
    Functor.mapHomologicalComplexIdIso _ _

/-- `Ctot⁺ ⊂ C sec⁺`: complexes of sections all of whose `α_*` are quasi-isomorphisms
(equivalently, `H^i M ∈ Mtot` for all `i`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
def ctotPlus : ObjectProperty M.complexes.Section :=
  fun s => ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)), QuasiIso (s.str α)

/-- The category `Ctot⁺`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
abbrev CtotPlus := M.ctotPlus.FullSubcategory

/-- Homotopy in `C sec⁺`: levelwise homotopies `h_n` compatible with the `α_*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
def homotopic : HomRel M.CtotPlus := fun s t f g =>
  ∃ H : ∀ n, Homotopy (f.hom.app n) (g.hom.app n), ∀ {n m : ℕ}
    (α : Fin (n + 1) ↪o Fin (m + 1)) (i j : ℤ),
    (M.push α).map ((H n).hom i j) ≫ (t.obj.str α).f j = (s.obj.str α).f i ≫ (H m).hom i j

/-- `Ktot⁺`, the homotopy category of `Ctot⁺`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
abbrev KtotPlus := CategoryTheory.Quotient M.homotopic

/-- The weak equivalences of `Ctot⁺`: levelwise quasi-isomorphisms `f_n : M_n → N_n`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
def levelwiseQuasiIso : MorphismProperty M.CtotPlus :=
  fun _ _ f => ∀ n, QuasiIso (f.hom.app n)

/-- `Dtot⁺`: `Ctot⁺` localised at the (levelwise) quasi-isomorphisms.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
abbrev DtotPlus := M.levelwiseQuasiIso.Localization

/-- `C sec⁻`: sections of the opposite family `n ↦ C(M_n)ᵒᵖ`, opposed: complexes `M_n` with
`α^* : M_m → α·M_n` (`sec⁻(M·) = (sec⁺(M·°))°`, applied to `n ↦ C(M_n)`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
abbrev CSecMinus := M.complexes.op.Sectionᵒᵖ

/-- `Ctot⁻ ⊂ C sec⁻`: all `α^*` are quasi-isomorphisms (`Ctot⁺` of the opposite family).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
def ctotMinus : ObjectProperty M.CSecMinus :=
  fun s => ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)), QuasiIso (s.unop.str α).unop

/-- The category `Ctot⁻`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
abbrev CtotMinus := M.ctotMinus.FullSubcategory

/-- The component `f_n : M_n → N_n` of a morphism of `Ctot⁻`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
noncomputable def CtotMinus.app {s t : M.CtotMinus} (f : s ⟶ t) (n : ℕ) :
    (s.obj.unop.obj n).unop ⟶ (t.obj.unop.obj n).unop :=
  (f.hom.unop.app n).unop

/-- Homotopy in `C sec⁻`: levelwise homotopies `h_n` compatible with the `α^*`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
def homotopicMinus : HomRel M.CtotMinus := fun s t f g =>
  ∃ H : ∀ n, Homotopy (CtotMinus.app M f n) (CtotMinus.app M g n), ∀ {n m : ℕ}
    (α : Fin (n + 1) ↪o Fin (m + 1)) (i j : ℤ),
    (s.obj.unop.str α).unop.f i ≫ (M.push α).map ((H n).hom i j) =
      (H m).hom i j ≫ (t.obj.unop.str α).unop.f j

/-- `Ktot⁻`, the homotopy category of `Ctot⁻`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
abbrev KtotMinus := CategoryTheory.Quotient M.homotopicMinus

/-- The weak equivalences of `Ctot⁻`: levelwise quasi-isomorphisms `f_n : M_n → N_n`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
def levelwiseQuasiIsoMinus : MorphismProperty M.CtotMinus :=
  fun _ _ f => ∀ n, QuasiIso (CtotMinus.app M f n)

/-- `Dtot⁻`: `Ctot⁻` localised at the (levelwise) quasi-isomorphisms.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
abbrev DtotMinus := M.levelwiseQuasiIsoMinus.Localization

variable [∀ n, HasDerivedCategory.{w} (fiber n)]

/-- The cofibered category `n ↦ D(M_n)`, push-forwards `α·` derived termwise.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
noncomputable def derived : CofiberedOverDelta fun n => DerivedCategory (fiber n) where
  push α := (M.push α).mapDerivedCategory
  pushComp β α := Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    ((M.push (β.trans α)).mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    (DerivedCategory.Q ⋙ ((M.push β).mapDerivedCategory ⋙ (M.push α).mapDerivedCategory)) _ _
    (Functor.isoWhiskerRight (M.complexes.pushComp β α) DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (M.push α).mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (M.push β).mapDerivedCategoryFactors.symm _ ≪≫
      Functor.associator _ _ _)
  pushId n := Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    ((M.push (RelEmbedding.refl (· ≤ ·))).mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    (DerivedCategory.Q ⋙ 𝟭 _) _ _
    (Functor.isoWhiskerRight (M.complexes.pushId n) DerivedCategory.Q ≪≫
      Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm)

/-- `Dtot^fake`, the category of cocartesian sections of `n ↦ D(M_n)` (not triangulated).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
abbrev DtotFake := M.derived.isCocartesian.FullSubcategory

/-- `Q` applied levelwise, `(M_n, α_*) ↦ (Q M_n, Q(α_*))`, from sections of
`n ↦ C(M_n)` to sections of `n ↦ D(M_n)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
noncomputable def toDerived : M.complexes.Section ⥤ M.derived.Section where
  obj s :=
    { obj n := DerivedCategory.Q.obj (s.obj n)
      str α := (M.push α).mapDerivedCategoryFactors.hom.app _ ≫ DerivedCategory.Q.map (s.str α)
      str_trans {l _ _} β α := by
        have hc : (M.derived.pushComp β α).hom.app (DerivedCategory.Q.obj (s.obj l)) =
            (M.push (β.trans α)).mapDerivedCategoryFactors.hom.app (s.obj l) ≫
              DerivedCategory.Q.map ((M.complexes.pushComp β α).hom.app (s.obj l)) ≫
                (M.push α).mapDerivedCategoryFactors.inv.app _ ≫
                  (M.push α).mapDerivedCategory.map
                    ((M.push β).mapDerivedCategoryFactors.inv.app (s.obj l)) := by
          dsimp only [derived, Localization.liftNatIso]
          rw [Localization.liftNatTrans_app]
          change _ ≫ (DerivedCategory.Q.map ((M.complexes.pushComp β α).hom.app _) ≫ 𝟙 _ ≫
            (M.push α).mapDerivedCategoryFactors.inv.app _ ≫ 𝟙 _ ≫
              (M.push α).mapDerivedCategory.map
                ((M.push β).mapDerivedCategoryFactors.inv.app _) ≫ 𝟙 _) ≫ 𝟙 _ = _
          simp only [Category.id_comp, Category.comp_id]
          rfl
        rw [s.str_trans, hc]
        dsimp only [derived, complexes]
        simp only [Functor.map_comp, Category.assoc]
        rw [← Functor.map_comp_assoc (M.push α).mapDerivedCategory, Iso.inv_hom_id_app]
        erw [Functor.map_id, Category.id_comp]
        rw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc, Iso.inv_hom_id_app_assoc]
      str_refl n := by
        have hc : (M.derived.pushId n).hom.app (DerivedCategory.Q.obj (s.obj n)) =
            (M.push (RelEmbedding.refl (· ≤ ·))).mapDerivedCategoryFactors.hom.app (s.obj n) ≫
              DerivedCategory.Q.map ((M.complexes.pushId n).hom.app (s.obj n)) := by
          dsimp only [derived, Localization.liftNatIso]
          rw [Localization.liftNatTrans_app]
          change _ ≫ (DerivedCategory.Q.map ((M.complexes.pushId n).hom.app _) ≫ 𝟙 _ ≫ 𝟙 _) ≫
            𝟙 _ = _
          simp only [Category.comp_id]
          rfl
        rw [s.str_refl, hc]
        rfl }
  map f :=
    { app n := DerivedCategory.Q.map (f.app n)
      comm α := by
        dsimp only [derived, complexes]
        rw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc, Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun g => _ ≫ DerivedCategory.Q.map g) (f.comm α) }
  map_id s := CofiberedOverDelta.Section.Hom.ext (funext fun _ => DerivedCategory.Q.map_id _)
  map_comp f g :=
    CofiberedOverDelta.Section.Hom.ext (funext fun _ => DerivedCategory.Q.map_comp _ _)

/-- `□⁺ : Dtot⁺ → Dtot^fake`, `M ↦ (Q M_n, α_*)`, induced from `Ctot⁺` (its `α_*` become
isomorphisms in `D(M_m)`) by the universal property of the localisation.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
noncomputable def boxPlus : M.DtotPlus ⥤ M.DtotFake :=
  Localization.Construction.lift
    (M.derived.isCocartesian.lift (M.ctotPlus.ι ⋙ M.toDerived) fun s {_ _} α => by
      have := (DerivedCategory.isIso_Q_map_iff_quasiIso (C := fiber _) (s.obj.str α)).2
        (s.property α)
      exact IsIso.comp_isIso' (Iso.isIso_hom (((M.push α).mapDerivedCategoryFactors).app _)) this)
    fun s t f hf => by
      have : ∀ n, IsIso ((M.toDerived.map f.hom).app n) :=
        fun n => (DerivedCategory.isIso_Q_map_iff_quasiIso (C := fiber n) (f.hom.app n)).2 (hf n)
      have := Iso.isIso_hom (CofiberedOverDelta.Section.isoMk
        (fun n => asIso ((M.toDerived.map f.hom).app n)) (M.toDerived.map f.hom).comm)
      rw [← isIso_iff_of_reflects_iso _ M.derived.isCocartesian.ι]
      exact this

/-- `Q` applied levelwise to `Ctot⁻`, `(M_n, α^*) ↦ (Q M_n, Q(α^*)⁻¹)`, to sections of
`n ↦ D(M_n)`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
noncomputable def toDerivedMinus : M.CtotMinus ⥤ M.derived.Section where
  obj s :=
    { obj n := DerivedCategory.Q.obj (s.obj.unop.obj n).unop
      str α := (M.push α).mapDerivedCategoryFactors.hom.app _ ≫
        inv (I := (DerivedCategory.isIso_Q_map_iff_quasiIso (C := fiber _) _).2 (s.property α))
          (DerivedCategory.Q.map (s.obj.unop.str α).unop)
      str_trans {l _ _} β α := by
        have hQ : ∀ {n m : ℕ} (α : Fin (n + 1) ↪o Fin (m + 1)),
            IsIso (DerivedCategory.Q.map (s.obj.unop.str α).unop) := fun α =>
          (DerivedCategory.isIso_Q_map_iff_quasiIso (C := fiber _) _).2 (s.property α)
        have hc : (M.derived.pushComp β α).hom.app
            (DerivedCategory.Q.obj (s.obj.unop.obj l).unop) =
            (M.push (β.trans α)).mapDerivedCategoryFactors.hom.app (s.obj.unop.obj l).unop ≫
              DerivedCategory.Q.map ((M.complexes.pushComp β α).hom.app (s.obj.unop.obj l).unop) ≫
                (M.push α).mapDerivedCategoryFactors.inv.app _ ≫
                  (M.push α).mapDerivedCategory.map
                    ((M.push β).mapDerivedCategoryFactors.inv.app (s.obj.unop.obj l).unop) := by
          dsimp only [derived, Localization.liftNatIso]
          rw [Localization.liftNatTrans_app]
          change _ ≫ (DerivedCategory.Q.map ((M.complexes.pushComp β α).hom.app _) ≫ 𝟙 _ ≫
            (M.push α).mapDerivedCategoryFactors.inv.app _ ≫ 𝟙 _ ≫
              (M.push α).mapDerivedCategory.map
                ((M.push β).mapDerivedCategoryFactors.inv.app _) ≫ 𝟙 _) ≫ 𝟙 _ = _
          simp only [Category.id_comp, Category.comp_id]
          rfl
        rw [hc]
        dsimp only [derived]
        simp only [Category.assoc]
        congr 1
        have := hQ (β.trans α)
        refine @IsIso.inv_eq_of_hom_inv_id _ _ _ _ _ this _ ?_
        rw [s.obj.unop.str_trans]
        dsimp only [CofiberedOverDelta.op, NatIso.op, Functor.op, Iso.symm_hom]
        simp only [unop_comp, Quiver.Hom.unop_op, Functor.map_comp, Category.assoc]
        erw [Quiver.Hom.unop_op ((M.complexes.pushComp β α).inv.app _)]
        erw [Category.assoc, Category.assoc,
          ← Functor.map_comp_assoc DerivedCategory.Q ((M.complexes.pushComp β α).inv.app _),
          Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
        erw [Category.assoc, ← Functor.map_comp_assoc (M.push α).mapDerivedCategory,
          Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
        have hn := (M.push α).mapDerivedCategoryFactors.inv.naturality (s.obj.unop.str β).unop
        have hb := hQ β
        have ha := hQ α
        erw [reassoc_of% hn, ← Functor.map_comp_assoc (M.push α).mapDerivedCategory,
          @IsIso.hom_inv_id _ _ _ _ _ hb, Functor.map_id, Category.id_comp,
          Iso.inv_hom_id_app_assoc,
          @IsIso.hom_inv_id _ _ _ _ _ ha]
      str_refl n := by
        have hc : (M.derived.pushId n).hom.app (DerivedCategory.Q.obj (s.obj.unop.obj n).unop) =
            (M.push (RelEmbedding.refl (· ≤ ·))).mapDerivedCategoryFactors.hom.app
                (s.obj.unop.obj n).unop ≫
              DerivedCategory.Q.map ((M.complexes.pushId n).hom.app (s.obj.unop.obj n).unop) := by
          dsimp only [derived, Localization.liftNatIso]
          rw [Localization.liftNatTrans_app]
          change _ ≫ (DerivedCategory.Q.map ((M.complexes.pushId n).hom.app _) ≫ 𝟙 _ ≫ 𝟙 _) ≫
            𝟙 _ = _
          simp only [Category.comp_id]
          rfl
        rw [hc]
        congr 1
        have : IsIso (DerivedCategory.Q.map
            (s.obj.unop.str (n := n) (m := n) (RelEmbedding.refl (· ≤ ·))).unop) :=
          (DerivedCategory.isIso_Q_map_iff_quasiIso (C := fiber n) _).2 (s.property _)
        refine @IsIso.inv_eq_of_hom_inv_id _ _ _ _ _ this _ ?_
        erw [← Functor.map_comp, s.obj.unop.str_refl]
        dsimp only [CofiberedOverDelta.op, NatIso.op]
        erw [Quiver.Hom.unop_op, Iso.inv_hom_id_app, Functor.map_id] }
  map {s t} f :=
    { app n := DerivedCategory.Q.map (CtotMinus.app M f n)
      comm {n m} α := by
        have hc := congrArg Quiver.Hom.unop ((f.hom.unop).comm α)
        have hQ : DerivedCategory.Q.map (s.obj.unop.str α).unop ≫
            DerivedCategory.Q.map ((M.push α).mapHomologicalComplex _ |>.map
              (CtotMinus.app M f n)) =
            DerivedCategory.Q.map (CtotMinus.app M f m) ≫
              DerivedCategory.Q.map (t.obj.unop.str α).unop := by
          erw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg DerivedCategory.Q.map hc
        have hs : IsIso (DerivedCategory.Q.map (s.obj.unop.str α).unop) :=
          (DerivedCategory.isIso_Q_map_iff_quasiIso (C := fiber m) _).2 (s.property α)
        have ht : IsIso (DerivedCategory.Q.map (t.obj.unop.str α).unop) :=
          (DerivedCategory.isIso_Q_map_iff_quasiIso (C := fiber m) _).2 (t.property α)
        dsimp only [derived]
        erw [Functor.mapDerivedCategoryFactors_hom_naturality_assoc]
        rw [Category.assoc]
        congr 1
        refine (@IsIso.comp_inv_eq _ _ _ _ _ _ ht _ _).2 ?_
        erw [Category.assoc]
        exact (@IsIso.eq_inv_comp _ _ _ _ _ _ hs _ _).2 hQ }
  map_id s := CofiberedOverDelta.Section.Hom.ext (funext fun _ => DerivedCategory.Q.map_id _)
  map_comp f g :=
    CofiberedOverDelta.Section.Hom.ext (funext fun _ => DerivedCategory.Q.map_comp _ _)

/-- `□⁻ : Dtot⁻ → Dtot^fake`, `M ↦ (Q M_n, (α^*)⁻¹)`, induced from `Ctot⁻` (its `α^*` become
isomorphisms in `D(M_m)`) by the universal property of the localisation.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.5.
Catalogue: rt-def-ctot-ktot-dtot-fake-derived-category-dtot-fake. -/
noncomputable def boxMinus : M.DtotMinus ⥤ M.DtotFake :=
  Localization.Construction.lift
    (M.derived.isCocartesian.lift M.toDerivedMinus fun s {_ m} α => by
      have : IsIso (DerivedCategory.Q.map (s.obj.unop.str α).unop) :=
        (DerivedCategory.isIso_Q_map_iff_quasiIso (C := fiber m) _).2 (s.property α)
      exact IsIso.comp_isIso' (Iso.isIso_hom (((M.push α).mapDerivedCategoryFactors).app _))
        (IsIso.inv_isIso (f := DerivedCategory.Q.map (s.obj.unop.str α).unop)))
    fun s t f hf => by
      have : ∀ n, IsIso ((M.toDerivedMinus.map f).app n) := fun n =>
        (DerivedCategory.isIso_Q_map_iff_quasiIso (C := fiber n) (CtotMinus.app M f n)).2 (hf n)
      have := Iso.isIso_hom (CofiberedOverDelta.Section.isoMk
        (fun n => asIso ((M.toDerivedMinus.map f).app n)) (M.toDerivedMinus.map f).comm)
      rw [← isIso_iff_of_reflects_iso _ M.derived.isCocartesian.ι]
      exact this

end AbelianDeltaFamily

end CategoryTheory
