import Canon.CategoryTheory.Monoidal.Module.InternalEnd
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.SetTheory.Cardinal.Finite

universe w v u u₁ u₂

namespace CategoryTheory.InternalEndSanity

open Limits MonoidalCategory MonoidalCategory.MonoidalRightAction Pr

/-- The trivial right action of a monoidal category `A` on a category `D`, `d ⊙ᵣ a = d`,
every structure isomorphism the identity. -/
abbrev trivialRightAction (A : Type u₁) [Category.{v} A] [MonoidalCategory A] (D : Type u₂)
    [Category.{v} D] : MonoidalRightAction A D where
  actionObj d _ := d
  actionHomLeft f _ := f
  actionHomRight d _ _ _ := 𝟙 d
  actionHom f _ := f
  actionAssocIso d _ _ := Iso.refl d
  actionUnitIso d := Iso.refl d

/-- The one-object category. -/
abbrev Pt := Discrete PUnit.{1}

/-- Its object. -/
def pt : Pt := ⟨⟨⟩⟩

/-- `Type` acting trivially on `Pt`. -/
abbrev typeActionPt : MonoidalRightAction Type Pt := trivialRightAction Type Pt

/-- `Pt` (trivial monoid) acting trivially on `Type`. -/
abbrev ptActionType : MonoidalRightAction Pt Type := trivialRightAction Pt Type

attribute [local instance] typeActionPt ptActionType

/-- `act_pt : Type ⥤ Pt` (constant) is left adjoint to the constant functor at `PUnit`. -/
def ptAdj : actionLeft Type pt ⊣ (Functor.const Pt).obj PUnit :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun _ => ↾(fun _ => PUnit.unit)
          invFun := fun _ => eqToHom (Subsingleton.elim _ _)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => by ext; rfl }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => by ext; rfl }

/-- `act_∅ : Pt ⥤ Type` (constant at `PEmpty`) is left adjoint to the functor to `Pt`. -/
def pEmptyAdj : actionLeft Pt (PEmpty : Type) ⊣ (Functor.const Type).obj pt :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun _ => eqToHom (Subsingleton.elim _ _)
          invFun := fun _ => ↾(fun x => PEmpty.elim x)
          left_inv := fun _ => by ext x; exact PEmpty.elim x
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => by ext x; exact PEmpty.elim x
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

/-- `act_pt` is a left adjoint. -/
theorem isLeftAdjoint_actionLeft_pt : (actionLeft Type pt).IsLeftAdjoint := ptAdj.isLeftAdjoint

/-- `act_∅` (under `Pt`) is a left adjoint. -/
theorem isLeftAdjoint_actionLeft_pEmpty : (actionLeft Pt (PEmpty : Type)).IsLeftAdjoint :=
  pEmptyAdj.isLeftAdjoint

attribute [local instance] isLeftAdjoint_actionLeft_pt isLeftAdjoint_actionLeft_pEmpty

/-- Every functor into `Pt` preserves colimits. -/
lemma preservesColimits_toPt {C : Type u₁} [Category.{0} C] (F : C ⥤ Pt) :
    PreservesColimitsOfSize.{0, 0} F where
  preservesColimitsOfShape :=
    { preservesColimit :=
        { preserves := fun _ =>
            ⟨{ desc := fun _ => eqToHom (Subsingleton.elim _ _)
               fac := fun _ _ => Subsingleton.elim _ _
               uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩ } }

section Action

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [MonoidalRightAction A M]

/-- Characterisation: `Hom_M(m ⊙ᵣ a, n) ≃ Hom_A(a, Hom(m, n))` through the evaluation: every
`g : m ⊙ᵣ a ⟶ n` is `m ⊴ᵣ f ≫ ev` for exactly one `f : a ⟶ Hom(m, n)`. Fails (does not even
typecheck) if `Hom(m, n)` is the value of `act_m^R` at the wrong object, and fails if the
evaluation is not the counit.
Catalogue: qt-def-internal-hom-in-a-module-category. -/
theorem existsUnique_internalHomEv (m n : M) [(actionLeft A m).IsLeftAdjoint] {a : A}
    (g : m ⊙ᵣ a ⟶ n) : ∃! f : a ⟶ internalHom m n, m ⊴ᵣ f ≫ internalHomEv m n = g := by
  have key (f : a ⟶ internalHom (A := A) m n) :
      ((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv a n).symm f =
        m ⊴ᵣ f ≫ internalHomEv m n := by
    simp only [internalHomEv]
    all_goals rfl
  refine ⟨(Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv a n g, ?_, fun f hf => ?_⟩
  · exact (key _).symm.trans
      (((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv a n).symm_apply_apply g)
  · exact (Equiv.symm_apply_eq _).mp ((key f).trans hf)

/-- Characterisation: the composite `Hom(m, n) ⊗ Hom(n, p) ⟶ Hom(m, p)` transposes to
`m ⊙ᵣ (Hom(m, n) ⊗ Hom(n, p)) ≅ (m ⊙ᵣ Hom(m, n)) ⊙ᵣ Hom(n, p) ⟶ n ⊙ᵣ Hom(n, p) ⟶ p` (fails if
the composition skips the associativity constraint or evaluates in the wrong order).
Catalogue: qt-def-internal-hom-in-a-module-category. -/
theorem actionHomRight_internalHomComp_internalHomEv (m n p : M)
    [(actionLeft A m).IsLeftAdjoint] [(actionLeft A n).IsLeftAdjoint] :
    m ⊴ᵣ internalHomComp m n p ≫ internalHomEv m p =
      (αᵣ m ((actionLeft A m).rightAdjoint.obj n) ((actionLeft A n).rightAdjoint.obj p)).hom ≫
        internalHomEv m n ⊵ᵣ _ ≫ internalHomEv n p := by
  have := ((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv _ p).symm_apply_apply
    ((αᵣ m _ _).hom ≫ internalHomEv (A := A) m n ⊵ᵣ _ ≫ internalHomEv n p)
  simp only [Adjunction.homEquiv_counit] at this
  exact this

/-- Characterisation: the carrier of `End(m)` is `Hom(m, m)` (fails if `End(m)` is any other
monoid object, e.g. the trivial one `𝟙_ A`).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem internalEnd_X (m : M) [(actionLeft A m).IsLeftAdjoint] :
    (internalEnd (A := A) m).X = internalHom m m :=
  rfl

/-- Characterisation: the unit `𝟙_ A ⟶ End(m)` is the transpose of `ρᵣ m : m ⊙ᵣ 𝟙 ≅ m` (fails for
any other unit, e.g. a unit transposing `ρᵣ m` followed by a non-identity endomorphism).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem actionHomRight_one_internalHomEv (m : M) [(actionLeft A m).IsLeftAdjoint] :
    m ⊴ᵣ MonObj.one (X := (actionLeft A m).rightAdjoint.obj m) ≫ internalHomEv m m =
      (ρᵣ m).hom := by
  have := ((Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv (𝟙_ A) m).symm_apply_apply
    (ρᵣ m).hom
  simp only [Adjunction.homEquiv_counit] at this
  exact this

/-- Characterisation: the multiplication of `End(m)` is composition of internal homs: it
transposes to `m ⊙ᵣ (E ⊗ E) ≅ (m ⊙ᵣ E) ⊙ᵣ E ⟶ m ⊙ᵣ E ⟶ m` (fails for any other product).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem actionHomRight_mul_internalHomEv (m : M) [(actionLeft A m).IsLeftAdjoint] :
    m ⊴ᵣ MonObj.mul (X := (actionLeft A m).rightAdjoint.obj m) ≫ internalHomEv m m =
      (αᵣ m ((actionLeft A m).rightAdjoint.obj m) ((actionLeft A m).rightAdjoint.obj m)).hom ≫
        internalHomEv m m ⊵ᵣ _ ≫ internalHomEv m m :=
  actionHomRight_internalHomComp_internalHomEv m m m

end Action

section Closed

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A] [MonoidalClosed A]

/-- For `A` closed, `act_m = m ⊗ -` is left adjoint to `[m, -]`. -/
theorem isLeftAdjoint_actionLeft_self (m : A) : (actionLeft A m).IsLeftAdjoint :=
  (ihom.adjunction m).isLeftAdjoint

attribute [local instance] isLeftAdjoint_actionLeft_self

/-- Agreement: for a closed `A` acting on itself, `Hom(m, n) ≅ [m, n]`, Mathlib's internal hom
(fails if `Hom(m, n)` is `act_m^R` at `m` rather than at `n`, or the left adjoint's value).
Catalogue: qt-def-internal-hom-in-a-module-category. -/
theorem nonempty_internalHom_iso_ihom (m n : A) :
    Nonempty (internalHom (A := A) m n ≅ (ihom m).obj n) :=
  ⟨(Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft A m))
    (ihom.adjunction m)).app n⟩

/-- Agreement: for a closed `A` acting on itself, `End(m) ≅ [m, m]` (fails if `End(m)` is the
trivial monoid object).
Catalogue: qt-def-internal-endomorphism-algebra. -/
theorem nonempty_internalEnd_X_iso_ihom (m : A) :
    Nonempty ((internalEnd (A := A) m).X ≅ (ihom m).obj m) :=
  ⟨(Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft A m))
    (ihom.adjunction m)).app m⟩

/-- Non-instance: under `Type` acting on itself, `PEmpty` is not a generator: `act_∅^R = [∅, -]`
is constant at a point, so it identifies `id` and `not` on `Bool` (fails if ⸢generator⸣ asks
`act_m^R` to be full, or asks nothing).
Catalogue: qt-def-generator-of-a-module-category. -/
theorem not_isActionGenerator_pEmpty :
    ¬ IsActionGenerator (A := Type) (M := Type) (PEmpty : Type) := by
  unfold IsActionGenerator
  intro _
  have hne : (𝟙 Bool : Bool ⟶ Bool) ≠ ↾(fun b => !b) := fun e => by
    have h : true = false := congrArg (fun f : Bool ⟶ Bool => f true) e
    exact absurd h (by decide)
  apply hne
  apply (actionLeft Type (PEmpty : Type)).rightAdjoint.map_injective
  apply ((Adjunction.ofIsLeftAdjoint (actionLeft Type (PEmpty : Type))).homEquiv _ _).symm.injective
  ext p
  exact PEmpty.elim (_root_.Prod.fst p)

end Closed

/-- Under `Type` acting trivially on the point, `pt` is a generator, since
`act_pt^R : Pt ⥤ Type` is faithful; `act_pt : Type ⥤ Pt` is not (fails if ⸢generator⸣ asks
`act_m` rather than `act_m^R` to be faithful).
Catalogue: qt-def-generator-of-a-module-category. -/
theorem isActionGenerator_pt : IsActionGenerator (A := Type) pt := by
  unfold IsActionGenerator
  exact ⟨fun _ => Subsingleton.elim _ _⟩

/-- Non-instance: under `Type` acting trivially on the point, `pt` is not projective: `act_pt^R`
sends the initial object `pt` to a one-point type, which is not initial (fails if ⸢projective⸣
asks `act_m` to preserve colimits, or `act_m^R` to preserve limits).
Catalogue: qt-def-projective-object-of-a-module-category-relative-to-a. -/
theorem not_isActionProjective_pt : ¬ IsActionProjective (A := Type) pt := by
  unfold IsActionProjective
  intro _
  have hI : IsInitial pt :=
    IsInitial.ofUniqueHom (fun _ => eqToHom (Subsingleton.elim _ _)) fun _ _ =>
      Subsingleton.elim _ _
  have e := Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft Type pt)) ptAdj
  have hR := hI.isInitialObj (actionLeft Type pt).rightAdjoint
  exact PEmpty.elim ((hR.to PEmpty) ((e.inv.app pt) PUnit.unit))

/-- Under `Pt` acting trivially on `Type`, `PEmpty` is projective: `act_∅^R` lands in the
point, where every cocone is a colimit.
Catalogue: qt-def-projective-object-of-a-module-category-relative-to-a. -/
theorem isActionProjective_pEmpty_pt : IsActionProjective (A := Pt) (PEmpty : Type) := by
  unfold IsActionProjective
  exact preservesColimits_toPt (actionLeft Pt (PEmpty : Type)).rightAdjoint

/-- Non-instance: under `Pt` acting trivially on `Type`, `PEmpty` is not a generator:
`act_∅^R : Type ⥤ Pt` identifies `id` and `not` on `Bool`.
Catalogue: qt-def-generator-of-a-module-category. -/
theorem not_isActionGenerator_pEmpty_pt : ¬ IsActionGenerator (A := Pt) (PEmpty : Type) := by
  unfold IsActionGenerator
  intro _
  have hne : (𝟙 Bool : Bool ⟶ Bool) ≠ ↾(fun b => !b) := fun e => by
    have h : true = false := congrArg (fun f : Bool ⟶ Bool => f true) e
    exact absurd h (by decide)
  exact hne ((actionLeft Pt (PEmpty : Type)).rightAdjoint.map_injective (Subsingleton.elim _ _))

/-- Non-instance: `pt` (under `Type`) is a generator but not projective, so not a progenerator
(fails if ⸢progenerator⸣ is ⸢projective or generator⸣).
Catalogue: qt-def-progenerator-of-a-module-category. -/
theorem not_isActionProgenerator_pt : ¬ IsActionProgenerator (A := Type) pt :=
  fun h => not_isActionProjective_pt h.isActionProjective

/-- Non-instance: `PEmpty` (under `Pt`) is projective but not a generator, so not a progenerator
(fails if ⸢progenerator⸣ drops the generator condition).
Catalogue: qt-def-progenerator-of-a-module-category. -/
theorem not_isActionProgenerator_pEmpty_pt :
    ¬ IsActionProgenerator (A := Pt) (PEmpty : Type) :=
  fun h => not_isActionGenerator_pEmpty_pt h.isActionGenerator

section Unit

variable (A : Type u₁) [Category.{v} A] [MonoidalCategory A]

/-- `act_𝟙 : a ↦ 𝟙 ⊗ a` is isomorphic to the identity, by the left unitor. -/
def actionLeftUnitIso : 𝟭 A ≅ actionLeft A (𝟙_ A) :=
  NatIso.ofComponents (fun a => (λ_ a).symm) fun f => leftUnitor_inv_naturality f

/-- `act_𝟙 ⊣ 𝟭`. -/
def unitAdj : actionLeft A (𝟙_ A) ⊣ 𝟭 A :=
  (Adjunction.id (C := A)).ofNatIsoLeft (actionLeftUnitIso A)

/-- `act_𝟙` is a left adjoint. -/
theorem isLeftAdjoint_actionLeft_tensorUnit : (actionLeft A (𝟙_ A)).IsLeftAdjoint :=
  (unitAdj A).isLeftAdjoint

attribute [local instance] isLeftAdjoint_actionLeft_tensorUnit

/-- For `A` acting on itself, the unit `𝟙_ A` is a progenerator, since `act_𝟙^R ≅ 𝟭`
(fails if ⸢progenerator⸣ or either of its halves asks for something the identity lacks).
Catalogue: qt-def-progenerator-of-a-module-category. -/
theorem isActionProgenerator_tensorUnit : IsActionProgenerator (A := A) (M := A) (𝟙_ A) := by
  have e := Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft A (𝟙_ A)))
    (unitAdj A)
  exact ⟨preservesColimits_of_natIso e.symm, Functor.Faithful.of_iso e.symm⟩

end Unit

section Dual

variable {k : Type w} [CommRing k] {A : Pr.{w, v, u} k} [MonoidalCategory A]
  [IsTensorCategory k A] {M : Pr.{w, v, u} k} [MonoidalLeftAction A M]
  [IsLeftModuleCategory k A M]

/-- Degenerate case: if the coevaluation object is zero then every object of `M` is zero, by the
first zigzag isomorphism (fails if the first zigzag is only a morphism, or is dropped).
Catalogue: qt-def-dualizable-module-over-an-algebra-relative-dualizability. -/
theorem RelativeDual.isZero_of_isZero_coev (D : RelativeDual A M) (h : IsZero D.coev) (m : M) :
    IsZero m :=
  (Functor.map_isZero (D.zigFunctor.obj m).functor h).of_iso (D.zig m).symm

/-- Degenerate case: if the coevaluation object is zero then every object of the dual is zero,
by the second zigzag isomorphism (fails if the second zigzag is dropped).
Catalogue: qt-def-dualizable-module-over-an-algebra-relative-dualizability. -/
theorem RelativeDual.isZero_dual_of_isZero_coev (D : RelativeDual A M) (h : IsZero D.coev)
    (n : D.dual) : IsZero n :=
  (Functor.map_isZero (D.zagFunctor.obj n).functor h).of_iso (D.zag n).symm

/-- Characterisation: a dualizable module with a nonzero object has a relative dual with nonzero
coevaluation (fails if ⸢dualizable⸣ only asks for a candidate dual module with no evaluation,
coevaluation or zigzags).
Catalogue: qt-def-dualizable-module-over-an-algebra-relative-dualizability. -/
theorem IsDualizableModule.exists_not_isZero_coev (hM : IsDualizableModule A M) (m : M)
    (hm : ¬ IsZero m) : ∃ D : RelativeDual A M, ¬ IsZero D.coev := by
  obtain ⟨D⟩ := hM
  exact ⟨D, fun h => hm (RelativeDual.isZero_of_isZero_coev D h m)⟩

end Dual

section Point

variable {k : Type w} [CommRing k] {A : Pr.{w, v, u} k} [MonoidalCategory A]
  [IsTensorCategory k A] {M N : Pr.{w, v, u} k} [MonoidalRightAction A M]
  [MonoidalLeftAction A N] [IsRightModuleCategory k A M] [IsLeftModuleCategory k A N]

/-- Characterisation: for every balanced `G : M ⊠ N ⟶ E`, the induced `F : M ⊠_A N ⟶ E` sends the
point to `G(m₀, n₀)` (fails if the point is `ι(m₀, n)` or `ι(m, n₀)` for any other `n`, `m`, e.g.
the initial object).
Catalogue: qt-con-canonical-pointing-of-the-relative-tensor-product-of-pointed. -/
theorem RelativeDeligneKellyTensor.exists_nonempty_map_point_iso
    (T : RelativeDeligneKellyTensor A M N) (m₀ : M) (n₀ : N) (E : Pr.{w, v, u} k)
    (G : BalancedFunctor A M N E) :
    ∃ F : T.pt ⟶ E, Nonempty (F.functor.obj (T.point m₀ n₀) ≅ (G.functor.obj m₀).obj n₀) := by
  obtain ⟨F, e, -⟩ := T.exists_iso E G
  exact ⟨F, ⟨(e.app m₀).app n₀⟩⟩

/-- Degenerate case: the point of a zero pointing of `N` is zero.
Catalogue: qt-con-canonical-pointing-of-the-relative-tensor-product-of-pointed. -/
theorem RelativeDeligneKellyTensor.isZero_point_of_isZero_right
    (T : RelativeDeligneKellyTensor A M N) (m₀ : M) {n₀ : N} (h : IsZero n₀) :
    IsZero (T.point m₀ n₀) := by
  obtain ⟨_, _, _⟩ := T.ι.isBilinearCocontinuous.1 m₀
  exact Functor.map_isZero (T.ι.functor.obj m₀) h

/-- Degenerate case: the point of a zero pointing of `M` is zero.
Catalogue: qt-con-canonical-pointing-of-the-relative-tensor-product-of-pointed. -/
theorem RelativeDeligneKellyTensor.isZero_point_of_isZero_left
    (T : RelativeDeligneKellyTensor A M N) {m₀ : M} (n₀ : N) (h : IsZero m₀) :
    IsZero (T.point m₀ n₀) := by
  obtain ⟨_, _, _⟩ := T.ι.isBilinearCocontinuous.2 n₀
  exact Functor.map_isZero (T.ι.functor.flip.obj n₀) h

end Point

namespace PrepWitness

open Opposite Cardinal MonoidalCategory.MonoidalLeftAction

section Self

variable {k : Type w} [CommRing k] (A : Pr.{w, v, u} k) [MonoidalCategory A]
  [IsTensorCategory k A]

/-- A tensor category is a left module category over itself. -/
theorem isLeftModuleCategory_self : IsLeftModuleCategory k A A :=
  ⟨IsTensorCategory.isBilinearCocontinuous_tensor⟩

/-- A tensor category is a right module category over itself. -/
theorem isRightModuleCategory_self : IsRightModuleCategory k A A :=
  ⟨IsTensorCategory.isBilinearCocontinuous_tensor⟩

attribute [local instance] isLeftModuleCategory_self isRightModuleCategory_self

/-- `⊗ : A ⊠ A ⟶ A`, balanced by the associator `(m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n)`. -/
@[simps]
def selfBalanced : BalancedFunctor A A A A where
  functor := curriedTensor A
  isBilinearCocontinuous := IsTensorCategory.isBilinearCocontinuous_tensor
  balancing m a n := α_ m a n
  naturality_left f a n := by simp
  naturality_mid m a a' g n := by simp
  naturality_right m a n n' h := by simp
  balancing_assoc m a a' n := by simp
  balancing_unit m n := by simp

section Descend

variable {A} {E : Pr.{w, v, u} k} {F F' : A ⟶ E}
  (η : (precomp (selfBalanced A).functor E).obj F ⟶ (precomp (selfBalanced A).functor E).obj F')

/-- The component `η_{x, n} : F(x ⊗ n) ⟶ F'(x ⊗ n)`. -/
def descendComp (x n : A) : F.functor.obj (x ⊗ n) ⟶ F'.functor.obj (x ⊗ n) :=
  (η.app x).app n

/-- Naturality of `η` in the first variable. -/
@[reassoc]
theorem descendComp_naturality_left {x y : A} (f : x ⟶ y) (n : A) :
    F.functor.map (f ▷ n) ≫ descendComp η y n = descendComp η x n ≫ F'.functor.map (f ▷ n) :=
  congrArg (fun t => NatTrans.app t n) (η.naturality f)

/-- Naturality of `η` in the second variable. -/
@[reassoc]
theorem descendComp_naturality_right (x : A) {n n' : A} (g : n ⟶ n') :
    F.functor.map (x ◁ g) ≫ descendComp η x n' = descendComp η x n ≫ F'.functor.map (x ◁ g) :=
  (η.app x).naturality g

/-- A balanced transformation between `F ∘ ⊗` and `F' ∘ ⊗` descends to `F ⟶ F'`:
`θ_x = F(ρ⁻¹) ≫ η_{x, 𝟙} ≫ F'(ρ)`. -/
@[simps]
def descendNatTrans : F.functor ⟶ F'.functor where
  app x := F.functor.map (ρ_ x).inv ≫ descendComp η x (𝟙_ A) ≫ F'.functor.map (ρ_ x).hom
  naturality x y f := by
    simp only [Category.assoc]
    rw [← F.functor.map_comp_assoc, rightUnitor_inv_naturality, F.functor.map_comp_assoc,
      descendComp_naturality_left_assoc, ← F'.functor.map_comp, ← F'.functor.map_comp,
      rightUnitor_naturality]

/-- `F ∘ ⊗ ⟶ F' ∘ ⊗` balanced descends uniquely to `F ⟶ F'`. -/
theorem existsUnique_descend
    (hη : IsBalancedNatTrans A η (fun m a n => F.functor.mapIso ((selfBalanced A).balancing m a n))
      (fun m a n => F'.functor.mapIso ((selfBalanced A).balancing m a n))) :
    ∃! θ : F ⟶ F', (precomp (selfBalanced A).functor E).map θ = η := by
  refine ⟨descendNatTrans η, ?_, fun θ hθ => ?_⟩
  · ext m n
    have hb : F.functor.map (α_ m n (𝟙_ A)).hom ≫ descendComp η m (n ⊗ 𝟙_ A) =
        descendComp η (m ⊗ n) (𝟙_ A) ≫ F'.functor.map (α_ m n (𝟙_ A)).hom := hη m n (𝟙_ A)
    change (descendNatTrans η).app (m ⊗ n) = descendComp η m n
    have hc : descendComp η (m ⊗ n) (𝟙_ A) =
        F.functor.map (α_ m n (𝟙_ A)).hom ≫ descendComp η m (n ⊗ 𝟙_ A) ≫
          F'.functor.map (α_ m n (𝟙_ A)).inv := by
      rw [reassoc_of% hb, ← F'.functor.map_comp, Iso.hom_inv_id, F'.functor.map_id,
        Category.comp_id]
    rw [descendNatTrans_app, hc, rightUnitor_tensor_inv, rightUnitor_tensor_hom]
    simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
    rw [← descendComp_naturality_right, ← F.functor.map_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      F.functor.map_id, Category.id_comp]
  · have hx (x : A) : θ.app (x ⊗ 𝟙_ A) = descendComp η x (𝟙_ A) :=
      congrArg (fun t => NatTrans.app (NatTrans.app t x) (𝟙_ A)) hθ
    refine NatTrans.ext (funext fun x => ?_)
    rw [descendNatTrans_app, ← hx]
    rw [θ.naturality_assoc, ← F'.functor.map_comp, Iso.inv_hom_id, F'.functor.map_id,
      Category.comp_id]

end Descend

section Ascend

variable {A} {E : Pr.{w, v, u} k} (G : BalancedFunctor A A A E)

/-- The descent `x ↦ G(x, 𝟙)` of a balanced `G : A ⊠ A ⟶ E`. -/
def descendHom : A ⟶ E where
  functor := G.functor.flip.obj (𝟙_ A)
  additive := (G.isBilinearCocontinuous.2 (𝟙_ A)).fst
  linear := (G.isBilinearCocontinuous.2 (𝟙_ A)).snd.1
  preservesColimits := (G.isBilinearCocontinuous.2 (𝟙_ A)).snd.2

/-- `G(m ⊗ n, 𝟙) ≅ G(m, n ⊗ 𝟙) ≅ G(m, n)`, by the balancing and the right unitor. -/
def descendIso : (precomp (selfBalanced A).functor E).obj (descendHom G) ≅ G.functor :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun n => G.balancing m n (𝟙_ A) ≪≫ (G.functor.obj m).mapIso (ρ_ n))
      (fun {n n'} h => by
        change (G.functor.map (m ◁ h)).app (𝟙_ A) ≫ (G.balancing m n' (𝟙_ A)).hom ≫
            (G.functor.obj m).map (ρ_ n').hom =
          ((G.balancing m n (𝟙_ A)).hom ≫ (G.functor.obj m).map (ρ_ n).hom) ≫
            (G.functor.obj m).map h
        have hM : (G.functor.map (m ◁ h)).app (𝟙_ A) ≫ (G.balancing m n' (𝟙_ A)).hom =
            (G.balancing m n (𝟙_ A)).hom ≫ (G.functor.obj m).map (h ▷ 𝟙_ A) :=
          G.naturality_mid m h (𝟙_ A)
        rw [reassoc_of% hM, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
          rightUnitor_naturality]))
    (fun {m m'} f => by
      ext n
      change (G.functor.map (f ▷ n)).app (𝟙_ A) ≫ (G.balancing m' n (𝟙_ A)).hom ≫
          (G.functor.obj m').map (ρ_ n).hom =
        ((G.balancing m n (𝟙_ A)).hom ≫ (G.functor.obj m).map (ρ_ n).hom) ≫
          (G.functor.map f).app n
      have hL : (G.functor.map (f ▷ n)).app (𝟙_ A) ≫ (G.balancing m' n (𝟙_ A)).hom =
          (G.balancing m n (𝟙_ A)).hom ≫ (G.functor.map f).app (n ⊗ 𝟙_ A) :=
        G.naturality_left f n (𝟙_ A)
      rw [reassoc_of% hL, Category.assoc, NatTrans.naturality]
      rfl)

/-- `descendIso` intertwines the associator balancing of `ι` with that of `G`. -/
theorem isBalancedNatTrans_descendIso :
    IsBalancedNatTrans A (descendIso G).hom
      (fun m a n => (descendHom G).functor.mapIso ((selfBalanced A).balancing m a n))
      G.balancing := by
  intro m a n
  change (G.functor.map (α_ m a n).hom).app (𝟙_ A) ≫ (G.balancing m (a ⊗ n) (𝟙_ A)).hom ≫
      (G.functor.obj m).map (ρ_ (a ⊗ n)).hom =
    ((G.balancing (m ⊗ a) n (𝟙_ A)).hom ≫ (G.functor.obj (m ⊗ a)).map (ρ_ n).hom) ≫
      (G.balancing m a n).hom
  have hA : (G.balancing m (a ⊗ n) (𝟙_ A)).hom ≫ (G.functor.obj m).map (α_ a n (𝟙_ A)).hom =
      (G.functor.map (α_ m a n).inv).app (𝟙_ A) ≫ (G.balancing (m ⊗ a) n (𝟙_ A)).hom ≫
        (G.balancing m a (n ⊗ 𝟙_ A)).hom :=
    G.balancing_assoc m a n (𝟙_ A)
  have hR : (G.functor.obj (m ⊗ a)).map (ρ_ n).hom ≫ (G.balancing m a n).hom =
      (G.balancing m a (n ⊗ 𝟙_ A)).hom ≫ (G.functor.obj m).map (a ◁ (ρ_ n).hom) :=
    G.naturality_right m a (ρ_ n).hom
  have hA' : (G.balancing (m ⊗ a) n (𝟙_ A)).hom ≫ (G.balancing m a (n ⊗ 𝟙_ A)).hom =
      (G.functor.map (α_ m a n).hom).app (𝟙_ A) ≫ (G.balancing m (a ⊗ n) (𝟙_ A)).hom ≫
        (G.functor.obj m).map (α_ a n (𝟙_ A)).hom := by
    rw [hA, ← NatTrans.comp_app_assoc, ← G.functor.map_comp, Iso.hom_inv_id,
      G.functor.map_id, NatTrans.id_app, Category.id_comp]
  rw [Category.assoc, hR, reassoc_of% hA', rightUnitor_tensor_hom, Functor.map_comp]

end Ascend

/-- `A ⊠_A A = A`, with `ι(m, n) = m ⊗ n` balanced by the associator; a balanced
`G : A ⊠ A ⟶ E` descends to `x ↦ G(x, 𝟙)`. -/
def selfRelativeTensor : RelativeDeligneKellyTensor A A A where
  pt := A
  ι := selfBalanced A
  existsUnique_hom _ _ _ η hη := existsUnique_descend η hη
  exists_iso _ G := ⟨descendHom G, descendIso G, isBalancedNatTrans_descendIso G⟩

/-- `m ↦ m ⊗ n` is left `A`-linear, `μₗ = α⁻¹ : a ⊗ (m ⊗ n) ≅ (a ⊗ m) ⊗ n`. -/
@[reducible]
def leftLinearTensorRight (n : A) : ((curriedTensor A).flip.obj n).LeftLinear A where
  μₗ a m := (α_ a m n).inv
  δₗ a m := (α_ a m n).hom
  μₗ_naturality_left f m := by simp
  μₗ_naturality_right a m m' f := by simp
  μₗ_associativity a a' m := by simp
  μₗ_unitality m := by simp
  δₗ_naturality_left f m := by simp
  δₗ_naturality_right a m m' f := by simp
  δₗ_associativity a a' m := by simp
  δₗ_unitality_inv m := by simp
  μₗ_comp_δₗ a m := by simp
  δₗ_comp_μₗ a m := by simp

/-- `n ↦ m ⊗ n` is right `A`-linear, `μᵣ = α : (m ⊗ n) ⊗ a ≅ m ⊗ (n ⊗ a)`. -/
@[reducible]
def rightLinearTensorLeft (m : A) : ((curriedTensor A).obj m).RightLinear A where
  μᵣ n a := (α_ m n a).hom
  δᵣ n a := (α_ m n a).inv
  μᵣ_naturality_left f a := by simp
  μᵣ_naturality_right n a a' f := by simp
  μᵣ_associativity n a a' := by simp
  μᵣ_unitality n := by simp
  δᵣ_naturality_left f a := by simp
  δᵣ_naturality_right n a a' f := by simp
  δᵣ_associativity n a a' := by simp
  δᵣ_unitality_inv n := by simp
  μᵣ_comp_δᵣ n a := by simp
  δᵣ_comp_μᵣ n a := by simp

/-- `m ⊗ - : A ⟶ A` as a 1-morphism of `Pr k`. -/
def tensorLeftHom (m : A) : A ⟶ A where
  functor := (curriedTensor A).obj m
  additive := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 m).fst
  linear := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 m).snd.1
  preservesColimits :=
    ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 m).snd.2

/-- `- ⊗ n : A ⟶ A` as a 1-morphism of `Pr k`. -/
def tensorRightHom (n : A) : A ⟶ A where
  functor := (curriedTensor A).flip.obj n
  additive := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 n).fst
  linear := ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 n).snd.1
  preservesColimits :=
    ((IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 n).snd.2

/-- `m ↦ (m ⊗ -)`, a functor into the category of 1-morphisms `A ⟶ A` of `Pr k`. -/
def tensorLeftHomFunctor : A ⥤ (A ⟶ A) where
  obj m := tensorLeftHom A m
  map f := (curriedTensor A).map f
  map_id m := (curriedTensor A).map_id m
  map_comp f g := (curriedTensor A).map_comp f g

/-- `n ↦ (- ⊗ n)`, a functor into the category of 1-morphisms `A ⟶ A` of `Pr k`. -/
def tensorRightHomFunctor : A ⥤ (A ⟶ A) where
  obj n := tensorRightHom A n
  map g := (curriedTensor A).flip.map g
  map_id n := (curriedTensor A).flip.map_id n
  map_comp f g := (curriedTensor A).flip.map_comp f g

open MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- On an object `ι(n, m')`, the lineator `zigLineator` is its restriction along `ι`,
`a ⊙ₗ Φ_m(ι(n, m')) ≅ a ⊙ₗ (ev m n ⊙ₗ m') ⟶ ev (a ⊙ₗ m) n ⊙ₗ m' ≅ Φ_{a ⊙ₗ m}(ι(n, m'))`. -/
theorem zigLineator_app_ι {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] [MonoidalRightAction A N] [IsRightModuleCategory k A N]
    (T : RelativeDeligneKellyTensor A N M) (ev : M ⥤ N ⥤ A)
    [∀ n : N, (ev.flip.obj n).LeftLinear A] [∀ m : M, (ev.obj m).RightLinear A]
    (hnat : ∀ (a : A) (m : M) {n n' : N} (f : n ⟶ n'),
      a ⊴ₗ (ev.obj m).map f ≫ μₗ (ev.flip.obj n') a m =
        μₗ (ev.flip.obj n) a m ≫ (ev.obj (a ⊙ₗ m)).map f)
    (hmid : ∀ (a : A) (m : M) (n : N) (b : A),
      μₗ (ev.flip.obj n) a m ⊵ᵣ b ≫ μᵣ (ev.obj (a ⊙ₗ m)) n b =
        (α_ a ((ev.obj m).obj n) b).hom ≫ a ⊴ₗ μᵣ (ev.obj m) n b ≫ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m)
    (Z : M ⥤ (T.pt ⟶ M))
    (Zι : Z ⋙ precomp T.ι.functor M ≅
      ev ⋙ (Functor.whiskeringRight N A (M ⥤ M)).obj (MonoidalLeftAction.curriedAction A M))
    (hZ : ∀ m : M, IsBalancedNatTrans A (Zι.app m).hom
      (fun n b m' => (Z.obj m).functor.mapIso (T.ι.balancing n b m'))
      (fun n b m' => (MonoidalLeftAction.actionRight A m').mapIso
        (Functor.RightLinear.μᵣIso (ev.obj m) n b).symm ≪≫ αₗ ((ev.obj m).obj n) b m'))
    (a : A) (m : M) (n : N) (m' : M) :
    NatTrans.app (zigLineator A T ev hnat hmid Z Zι hZ a m) ((T.ι.functor.obj n).obj m') =
      a ⊴ₗ (((Zι.app m).app n).app m').hom ≫ ((zigLineatorι A ev hnat a m).app n).app m' ≫
        (((Zι.app (a ⊙ₗ m)).app n).app m').inv := by
  have h : (precomp T.ι.functor M).map (zigLineator A T ev hnat hmid Z Zι hZ a m) =
      Functor.whiskerRight (Zι.app m).hom
          ((Functor.whiskeringRight M M M).obj ((MonoidalLeftAction.curriedAction A M).obj a)) ≫
        zigLineatorι A ev hnat a m ≫ (Zι.app (a ⊙ₗ m)).inv := by
    delta zigLineator
    exact Exists.choose_spec (p := fun θ => (precomp T.ι.functor M).map θ = _) _
  exact NatTrans.congr_app (NatTrans.congr_app h n) m'

open MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear Functor.LaxRightLinear in
/-- On an object `ι(n', m)`, the lineator `zagLineator` is its restriction along `ι`,
`Ψ_n(ι(n', m)) ⊙ᵣ b ≅ (n' ⊙ᵣ ev m n) ⊙ᵣ b ⟶ n' ⊙ᵣ ev m (n ⊙ᵣ b) ≅ Ψ_{n ⊙ᵣ b}(ι(n', m))`. -/
theorem zagLineator_app_ι {M N : Pr.{w, v, u} k} [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] [MonoidalRightAction A N] [IsRightModuleCategory k A N]
    (T : RelativeDeligneKellyTensor A N M) (ev : M ⥤ N ⥤ A)
    [∀ n : N, (ev.flip.obj n).LeftLinear A] [∀ m : M, (ev.obj m).RightLinear A]
    (hnat : ∀ {m m' : M} (f : m ⟶ m') (n : N) (b : A),
      (ev.map f).app n ⊵ᵣ b ≫ μᵣ (ev.obj m') n b = μᵣ (ev.obj m) n b ≫ (ev.map f).app (n ⊙ᵣ b))
    (hmid : ∀ (a : A) (m : M) (n : N) (b : A),
      μₗ (ev.flip.obj n) a m ⊵ᵣ b ≫ μᵣ (ev.obj (a ⊙ₗ m)) n b =
        (α_ a ((ev.obj m).obj n) b).hom ≫ a ⊴ₗ μᵣ (ev.obj m) n b ≫ μₗ (ev.flip.obj (n ⊙ᵣ b)) a m)
    (Z : N ⥤ (T.pt ⟶ N))
    (Zι : Z ⋙ precomp T.ι.functor N ≅
      ev.flip ⋙ (Functor.whiskeringRight M A (N ⥤ N)).obj
        (MonoidalRightAction.curriedAction A N) ⋙ flipFunctor M N N)
    (hZ : ∀ n : N, IsBalancedNatTrans A (Zι.app n).hom
      (fun n' a m => (Z.obj n).functor.mapIso (T.ι.balancing n' a m))
      (fun n' a m => (αᵣ n' a ((ev.obj m).obj n)).symm ≪≫
        (MonoidalRightAction.actionLeft A n').mapIso
          (Functor.LeftLinear.μₗIso (ev.flip.obj n) a m)))
    (b : A) (n : N) (n' : N) (m : M) :
    NatTrans.app (zagLineator A T ev hnat hmid Z Zι hZ b n) ((T.ι.functor.obj n').obj m) =
      (((Zι.app n).app n').app m).hom ⊵ᵣ b ≫ ((zagLineatorι A ev hnat b n).app n').app m ≫
        (((Zι.app (n ⊙ᵣ b)).app n').app m).inv := by
  have h : (precomp T.ι.functor N).map (zagLineator A T ev hnat hmid Z Zι hZ b n) =
      Functor.whiskerRight (Zι.app n).hom
          ((Functor.whiskeringRight M N N).obj ((MonoidalRightAction.curriedAction A N).obj b)) ≫
        zagLineatorι A ev hnat b n ≫ (Zι.app (n ⊙ᵣ b)).inv := by
    delta zagLineator
    exact Exists.choose_spec (p := fun θ => (precomp T.ι.functor N).map θ = _) _
  exact NatTrans.congr_app (NatTrans.congr_app h n') m

/-- A natural transformation at `Y` is its value at an isomorphic `X`, conjugated. -/
theorem natTrans_app_eq_of_iso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (θ : F ⟶ G) {X Y : C} (e : X ≅ Y) : θ.app Y = F.map e.inv ≫ θ.app X ≫ G.map e.hom := by
  rw [← NatTrans.naturality, ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]

/-- The regular left `A`-module `A` is dualizable as an `A`-module: dual the regular right
module `A`, `ev(m, n) = m ⊗ n`, `A ⊠_A A = A`, `coev = 𝟙_ A`, zigzags the unitors. -/
def selfRelativeDual : RelativeDual A A where
  dual := A
  isRightModuleCategory := isRightModuleCategory_self A
  tensor := selfRelativeTensor A
  coev := (𝟙_ A : A)
  ev := curriedTensor A
  isBilinearCocontinuous_ev := IsTensorCategory.isBilinearCocontinuous_tensor
  leftLinear n := leftLinearTensorRight A n
  rightLinear m := rightLinearTensorLeft A m
  μₗ_naturality_dual a m n n' f := by
    change a ◁ (m ◁ f) ≫ (α_ a m n').inv = (α_ a m n).inv ≫ (a ⊗ m) ◁ f
    simp
  μᵣ_naturality_module {m m'} f n a := by
    change (f ▷ n) ▷ a ≫ (α_ m' n a).hom = (α_ m n a).hom ≫ f ▷ (n ⊗ a)
    simp
  μ_middle a m n b := by
    change (α_ a m n).inv ▷ b ≫ (α_ (a ⊗ m) n b).hom =
      (α_ a (m ⊗ n) b).hom ≫ a ◁ (α_ m n b).hom ≫ (α_ a m (n ⊗ b)).inv
    monoidal
  zigFunctor := tensorLeftHomFunctor A
  zigι := NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun n => NatIso.ofComponents (fun m' => (α_ m n m').symm)
        (fun {X Y} f => by
          change m ◁ n ◁ f ≫ (α_ m n Y).inv = (α_ m n X).inv ≫ (m ⊗ n) ◁ f
          simp))
      (fun {X Y} f => by
        ext x
        change m ◁ (f ▷ x) ≫ (α_ m Y x).inv = (α_ m X x).inv ≫ (m ◁ f) ▷ x
        simp))
    (fun {X Y} f => by
      ext x₁ x
      change f ▷ (x₁ ⊗ x) ≫ (α_ Y x₁ x).inv = (α_ X x₁ x).inv ≫ (f ▷ x₁) ▷ x
      simp)
  zigι_balanced m n a m' := by
    change m ◁ (α_ n a m').hom ≫ (α_ m n (a ⊗ m')).inv =
      (α_ m (n ⊗ a) m').inv ≫ (α_ m n a).inv ▷ m' ≫ (α_ (m ⊗ n) a m').hom
    monoidal
  zig m := ρ_ m
  zig_naturality f := rightUnitor_naturality f
  zagFunctor := tensorRightHomFunctor A
  zagι := NatIso.ofComponents
    (fun n => NatIso.ofComponents
      (fun n' => NatIso.ofComponents (fun m => α_ n' m n)
        (fun {X Y} f => by
          change (n' ◁ f) ▷ n ≫ (α_ n' Y n).hom = (α_ n' X n).hom ≫ n' ◁ (f ▷ n)
          simp))
      (fun {X Y} f => by
        ext x
        change (f ▷ x) ▷ n ≫ (α_ Y x n).hom = (α_ X x n).hom ≫ f ▷ (x ⊗ n)
        simp))
    (fun {X Y} f => by
      ext x₁ x
      change (x₁ ⊗ x) ◁ f ≫ (α_ x₁ x Y).hom = (α_ x₁ x X).hom ≫ x₁ ◁ (x ◁ f)
      simp)
  zagι_balanced n n' a m := by
    change (α_ n' a m).hom ▷ n ≫ (α_ n' (a ⊗ m) n).hom =
      (α_ (n' ⊗ a) m n).hom ≫ (α_ n' a (m ⊗ n)).hom ≫ n' ◁ (α_ a m n).inv
    monoidal
  zag n := λ_ n
  zag_naturality g := leftUnitor_naturality g
  zig_leftLinear a m := by
    refine Eq.trans (congrArg (· ≫ _)
      (CategoryTheory.InternalEndSanity.PrepWitness.natTrans_app_eq_of_iso _
        (λ_ (𝟙_ A.carrier)))) ?_
    erw [CategoryTheory.InternalEndSanity.PrepWitness.zigLineator_app_ι]
    change (a ◁ m ◁ (λ_ (𝟙_ A.carrier)).inv ≫ (a ◁ (α_ m (𝟙_ _) (𝟙_ _)).inv ≫
        ((α_ a (m ⊗ 𝟙_ _) (𝟙_ _)).inv ≫ (α_ a m (𝟙_ _)).inv ▷ 𝟙_ _) ≫
          (α_ (a ⊗ m) (𝟙_ _) (𝟙_ _)).hom) ≫ (a ⊗ m) ◁ (λ_ (𝟙_ _)).hom) ≫ (ρ_ (a ⊗ m)).hom =
      a ◁ (ρ_ m).hom
    monoidal
  zag_rightLinear b n := by
    refine Eq.trans (congrArg (· ≫ _)
      (CategoryTheory.InternalEndSanity.PrepWitness.natTrans_app_eq_of_iso _
        (λ_ (𝟙_ A.carrier)))) ?_
    erw [CategoryTheory.InternalEndSanity.PrepWitness.zagLineator_app_ι]
    change (((λ_ (𝟙_ A.carrier)).inv ▷ n) ▷ b ≫ ((α_ (𝟙_ _) (𝟙_ _) n).hom ▷ b ≫
        ((α_ (𝟙_ _) (𝟙_ _ ⊗ n) b).hom ≫ 𝟙_ _ ◁ (α_ (𝟙_ _) n b).hom) ≫
          (α_ (𝟙_ _) (𝟙_ _) (n ⊗ b)).inv) ≫ (λ_ (𝟙_ _)).hom ▷ (n ⊗ b)) ≫ (λ_ (n ⊗ b)).hom =
      (λ_ n).hom ▷ b
    monoidal

end Self

section Vect

attribute [local instance] fact_isRegular_aleph0

/-- `Hom(ℚ, -)` is the forgetful functor of `ModuleCat ℚ`. -/
def coyonedaSelfIsoForget :
    coyoneda.obj (op (ModuleCat.of ℚ ℚ)) ≅ forget (ModuleCat.{0} ℚ) :=
  NatIso.ofComponents fun M => Equiv.toIso
    { toFun := fun f => f.hom 1
      invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ M x)
      left_inv := fun f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp
      right_inv := fun x => by simp }

/-- `ℚ` is a finitely presentable object of `ModuleCat ℚ`. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{0} (ModuleCat.of ℚ ℚ) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso coyonedaSelfIsoForget.symm⟩

/-- `ℚ` is a strong generator of `ModuleCat ℚ`. -/
theorem isStrongGenerator_self :
    (ObjectProperty.ofObj fun _ : Unit => ModuleCat.of ℚ ℚ).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h => ?_, fun X Y i _ hi => ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext fun x => ?_
    have := h _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x))
    simpa using congrArg (fun φ => φ.hom 1) this
  · have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).1 inferInstance
    have hsurj : Function.Surjective i.hom := fun y => by
      obtain ⟨f, hf⟩ := hi _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ Y y))
      exact ⟨f.hom 1, by simpa using congrArg (fun φ => φ.hom 1) hf⟩
    exact (ConcreteCategory.isIso_iff_bijective i).2 ⟨hinj, hsurj⟩

/-- `Vect_ℚ` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_vect :
    IsLocallyFinitelyPresentable.{0} (ModuleCat.{0} ℚ) := by
  rw [IsLocallyFinitelyPresentable, IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  refine ⟨_, inferInstance, isStrongGenerator_self, ?_⟩
  rintro _ ⟨⟨⟩⟩
  exact isFinitelyPresentable_self

/-- `Vect_ℚ` is locally presentable. -/
theorem isLocallyPresentable_vect : IsLocallyPresentable.{0} (ModuleCat.{0} ℚ) :=
  ⟨ℵ₀, inferInstance, isLocallyFinitelyPresentable_vect⟩

/-- `Vect_ℚ = ModuleCat ℚ` as an object of `Pr ℚ`. -/
noncomputable def vectPr : Pr.{0, 0, 1} ℚ :=
  @Pr.mk ℚ _ (ModuleCat.{0} ℚ) _ _ _ isLocallyPresentable_vect

/-- The monoidal structure of `vectPr`, the tensor product of `ModuleCat ℚ`. -/
noncomputable instance instMonoidalCategoryVectPr : MonoidalCategory vectPr :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))

/-- `X ⊗ -` is cocontinuous on `Vect_ℚ` (left adjoint to `Hom(X, -)`). -/
instance preservesColimits_tensorLeft (X : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  (ihom.adjunction X).leftAdjoint_preservesColimits

/-- `- ⊗ Y` is cocontinuous on `Vect_ℚ`. -/
instance preservesColimits_tensorRight (Y : ModuleCat.{0} ℚ) :
    PreservesColimitsOfSize.{0, 0} (tensorRight Y) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

/-- `Vect_ℚ` with its usual tensor product is a tensor category in `Pr ℚ`. -/
instance vectIsTensorCategory : IsTensorCategory ℚ vectPr where
  isBilinearCocontinuous_tensor :=
    ⟨fun (X : ModuleCat.{0} ℚ) => ⟨(inferInstance : (tensorLeft X).Additive),
        (inferInstance : (tensorLeft X).Linear ℚ), preservesColimits_tensorLeft X⟩,
      fun (Y : ModuleCat.{0} ℚ) => ⟨(inferInstance : (tensorRight Y).Additive),
        (inferInstance : (tensorRight Y).Linear ℚ), preservesColimits_tensorRight Y⟩⟩

end Vect

end PrepWitness

section PrepInhabitants

attribute [local instance] isLeftAdjoint_actionLeft_tensorUnit
  PrepWitness.isLeftModuleCategory_self

/-- Inhabitant: the unit `ℚ` of `Vect_ℚ = ModuleCat ℚ`, with `Vect_ℚ` acting on itself by `⊗`, is a
`Vect_ℚ`-progenerator: `act_ℚ^R = Hom(ℚ, -) ≅ 𝟭` is faithful and preserves colimits. The regular
module category with its unit is the standard progenerator (BZBJ Definition 4.5(3)); `Vect_ℚ` is
not the zero category and `ℚ` is not the zero object.
Catalogue: qt-def-progenerator-of-a-module-category. -/
theorem vectQ_prepWitness :
    IsActionProgenerator (A := ModuleCat.{0} ℚ) (M := ModuleCat.{0} ℚ) (𝟙_ (ModuleCat.{0} ℚ)) :=
  isActionProgenerator_tensorUnit (ModuleCat.{0} ℚ)

/-- Inhabitant: `Vect_ℚ`, as a left module over itself, is dualizable as a `Vect_ℚ`-module: its
relative dual is `Vect_ℚ` as a right module, `ev(V, W) = V ⊗ W`,
`Vect_ℚ ⊠_{Vect_ℚ} Vect_ℚ = Vect_ℚ`, `coev = ℚ` (a nonzero object), zigzags the unitors
`V ⊗ ℚ ≅ V`, `ℚ ⊗ W ≅ W` (BJS Definition 5.1; the regular module, Prop. 5.8 with `B = 𝟙`).
Catalogue: qt-def-dualizable-module-over-an-algebra-relative-dualizability. -/
noncomputable def vectQDual_prepWitness :
    RelativeDual PrepWitness.vectPr PrepWitness.vectPr :=
  PrepWitness.selfRelativeDual PrepWitness.vectPr

end PrepInhabitants

section ActionHomTest

attribute [local instance] PrepWitness.isLeftModuleCategory_self
  PrepWitness.isRightModuleCategory_self

/-- On `Vect_ℚ` acting on itself, `leftActionHom a` sends `ℚ` to `a ⊗ ℚ`: a zero object for
`a = 0` and a nonzero one for `a = ℚ`; neither the identity nor the zero functor does both.
Catalogue: qt-def-dualizable-module-over-an-algebra-relative-dualizability. -/
theorem leftActionHom_obj_isZero :
    IsZero ((leftActionHom PrepWitness.vectPr PrepWitness.vectPr
      (ModuleCat.of ℚ PUnit)).functor.obj (ModuleCat.of ℚ ℚ)) ∧
    ¬ IsZero ((leftActionHom PrepWitness.vectPr PrepWitness.vectPr
      (ModuleCat.of ℚ ℚ)).functor.obj (ModuleCat.of ℚ ℚ)) := by
  refine ⟨?_, fun h => ?_⟩
  · exact Functor.map_isZero (tensorRight (ModuleCat.of ℚ ℚ))
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit))
  · exact not_subsingleton ℚ (ModuleCat.isZero_iff_subsingleton.mp
      (IsZero.of_iso h (λ_ (ModuleCat.of ℚ ℚ)).symm))

/-- On `Vect_ℚ` acting on itself, `rightActionHom b` sends `ℚ` to `ℚ ⊗ b`: a zero object for
`b = 0` and a nonzero one for `b = ℚ`; neither the identity nor the zero functor does both.
Catalogue: qt-def-dualizable-module-over-an-algebra-relative-dualizability. -/
theorem rightActionHom_obj_isZero :
    IsZero ((rightActionHom PrepWitness.vectPr PrepWitness.vectPr
      (ModuleCat.of ℚ PUnit)).functor.obj (ModuleCat.of ℚ ℚ)) ∧
    ¬ IsZero ((rightActionHom PrepWitness.vectPr PrepWitness.vectPr
      (ModuleCat.of ℚ ℚ)).functor.obj (ModuleCat.of ℚ ℚ)) := by
  refine ⟨?_, fun h => ?_⟩
  · exact Functor.map_isZero (tensorLeft (ModuleCat.of ℚ ℚ))
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit))
  · exact not_subsingleton ℚ (ModuleCat.isZero_iff_subsingleton.mp
      (IsZero.of_iso h (ρ_ (ModuleCat.of ℚ ℚ)).symm))

end ActionHomTest

section ModAgreement

open scoped MonoidalLeftAction MonObj ModObj

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {N : Type u₂} [Category.{v} N] [MonoidalLeftAction A N] (a : A) [MonObj a]

/-- Agreement (objects): an object of Mathlib's `Mod N a` with underlying object `X` and action
`s : a ⊙ₗ X ⟶ X` exists exactly when `s` satisfies the two laws of an `a`-module in the left
`A`-module category `N` (BZBJ p. 29): the unit `η : 𝟙 ⟶ a` acts as the left unitor, and the
multiplication `μ : a ⊗ a ⟶ a` acts as the two-step action through the associator.
Catalogue: qt-def-modules-over-an-algebra-object-in-a-module-category. -/
theorem mod_agreement (X : N) (s : a ⊙ₗ X ⟶ X) :
    (∃ P : Mod N a, ∃ e : P.X = X,
      γ[a, P.X] = eqToHom (congrArg (fun Y => a ⊙ₗ Y) e) ≫ s ≫ eqToHom e.symm) ↔
      (η ⊵ₗ X ≫ s = (λₗ X).hom ∧ μ ⊵ₗ X ≫ s = (αₗ a a X).hom ≫ a ⊴ₗ s ≫ s) := by
  constructor
  · rintro ⟨⟨Y, inst⟩, rfl, h⟩
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
    subst h
    exact ⟨ModObj.one_smul Y, ModObj.mul_smul Y⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨{ X := X, mod := ⟨s, h₁, h₂⟩ }, rfl, ?_⟩
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- Agreement (morphisms): a morphism `f : P.X ⟶ Q.X` of underlying objects is a morphism of
`Mod N a` exactly when it intertwines the actions, `γ ≫ f = a ⊴ₗ f ≫ γ`.
Catalogue: qt-def-modules-over-an-algebra-object-in-a-module-category. -/
theorem mod_hom_agreement (P Q : Mod N a) (f : P.X ⟶ Q.X) :
    (∃ g : P ⟶ Q, g.hom = f) ↔ γ[a, P.X] ≫ f = a ⊴ₗ f ≫ γ[a, Q.X] :=
  ⟨fun ⟨g, hg⟩ => hg ▸ IsModHom.smul_hom (f := g.hom), fun h => ⟨Mod.Hom.mk' f h, rfl⟩⟩

end ModAgreement

end CategoryTheory.InternalEndSanity

/-!
# Tests for the internal endomorphism algebra, for `Type` acting on itself

For `Type` acting on itself by the product, the elements of `Hom(m, n)` are the functions `m → n`;
`End(m)` is the monoid of self-maps of `m`: its unit is the identity map and its product is
composition; and `End(Bool)` has four elements.
-/

namespace CategoryTheory.InternalEndTypeSanity

open MonoidalCategory MonoidalCategory.MonoidalRightAction

open scoped _root_.CategoryTheory.MonObj

attribute [local instance] InternalEndSanity.isLeftAdjoint_actionLeft_self

section Functions

variable (m n : Type)

/-- For `Type` acting on itself, the elements of `Hom(m, n)` are the functions `m → n`: sending an
element `f` to `x ↦ ev (x, f)` is a bijection. -/
theorem internalHomEv_bijective :
    Function.Bijective fun (f : internalHom (A := Type) m n) (x : m) =>
      internalHomEv (A := Type) m n (x, f) := by
  constructor
  · intro f₁ f₂ h
    obtain ⟨c, -, hc⟩ := InternalEndSanity.existsUnique_internalHomEv (A := Type) m n
      (a := PUnit) (↾fun p : m × PUnit => internalHomEv (A := Type) m n (p.1, f₁))
    have h₁ : (↾fun _ : PUnit => f₁ : PUnit ⟶ internalHom (A := Type) m n) = c := hc _ rfl
    have h₂ : (↾fun _ : PUnit => f₂ : PUnit ⟶ internalHom (A := Type) m n) = c :=
      hc _ (by
        ext p
        exact (congrFun h p.1).symm)
    exact congrFun (congrArg (fun (k : PUnit ⟶ internalHom (A := Type) m n) => (k : PUnit → _))
      (h₁.trans h₂.symm)) PUnit.unit
  · intro φ
    obtain ⟨c, hc, -⟩ := InternalEndSanity.existsUnique_internalHomEv (A := Type) m n
      (a := PUnit) (↾fun p : m × PUnit => φ p.1)
    refine ⟨c PUnit.unit, funext fun x => ?_⟩
    exact congrFun (congrArg (fun (k : m ⊙ᵣ PUnit ⟶ n) => (k : m × PUnit → n)) hc) (x, PUnit.unit)

end Functions

section Counts

/-- For `Type` acting on itself, `Hom(Bool, PUnit)` has one element and `Hom(Bool, Bool)` has
four: the second argument matters. -/
theorem card_internalHom_bool :
    Nat.card (internalHom (A := Type) Bool PUnit) = 1 ∧
      Nat.card (internalHom (A := Type) Bool Bool) = 4 := by
  constructor
  · rw [Nat.card_congr (Equiv.ofBijective _ (internalHomEv_bijective Bool PUnit))]
    simp
  · rw [Nat.card_congr (Equiv.ofBijective _ (internalHomEv_bijective Bool Bool))]
    simp

/-- For `Type` acting on itself, the algebra `End(Bool)` has four elements, the self-maps of
`Bool`; it is not the unit object. -/
theorem card_internalEnd_bool : Nat.card (internalEnd (A := Type) (M := Type) Bool).X = 4 :=
  card_internalHom_bool.2

end Counts

section Monoid

variable (m : Type)

/-- For `Type` acting on itself, the unit of `End(m)` is the identity map of `m`. -/
theorem internalEnd_one_ev (x : m) :
    internalHomEv (A := Type) m m (x, η[(internalEnd (A := Type) m).X] PUnit.unit) = x :=
  congrFun (congrArg (fun (k : m ⊙ᵣ 𝟙_ Type ⟶ m) => (k : m × PUnit → m))
    (InternalEndSanity.actionHomRight_one_internalHomEv (A := Type) m)) (x, PUnit.unit)

/-- For `Type` acting on itself, the product of `End(m)` is composition of maps: `f g` is `f`
followed by `g`. -/
theorem internalEnd_mul_ev (x : m) (f g : (internalEnd (A := Type) m).X) :
    internalHomEv (A := Type) m m (x, μ[(internalEnd (A := Type) m).X] (f, g)) =
      internalHomEv (A := Type) m m (internalHomEv (A := Type) m m (x, f), g) :=
  congrFun (congrArg (fun (k : m ⊙ᵣ ((internalEnd (A := Type) m).X ⊗
      (internalEnd (A := Type) m).X) ⟶ m) => (k : m × _ × _ → m))
    (InternalEndSanity.actionHomRight_mul_internalHomEv (A := Type) m)) (x, f, g)

end Monoid

end CategoryTheory.InternalEndTypeSanity

/-!
# Tests for the composition of internal Homs

For a right action of a monoidal category `A` on `M`, the composition morphisms
`Hom(m, n) ⊗ Hom(n, p) ⟶ Hom(m, p)` are associative and have the units of the algebras `End(m)`
as units on both sides; for a closed monoidal category acting on itself they are Mathlib's
composition of internal homs; for `Type` they are composition of functions, `f` first; and for
vector spaces `Hom(V, W)` is the space of linear maps.
-/

namespace CategoryTheory.InternalHomSanity

open MonoidalCategory MonoidalCategory.MonoidalRightAction

open scoped _root_.CategoryTheory.MonObj

section Laws

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [MonoidalRightAction A M]

/-- Two morphisms into `Hom(m, n)` are equal when their transposes `m ⊙ᵣ a ⟶ n` are. -/
theorem hom_ext_internalHomEv (m n : M) [(actionLeft A m).IsLeftAdjoint] {a : A}
    {f g : a ⟶ (actionLeft A m).rightAdjoint.obj n}
    (h : m ⊴ᵣ f ≫ internalHomEv m n = m ⊴ᵣ g ≫ internalHomEv m n) : f = g :=
  (InternalEndSanity.existsUnique_internalHomEv m n (m ⊴ᵣ g ≫ internalHomEv m n)).unique h rfl

/-- Composition of internal Homs is associative: for four objects `m`, `n`, `p`, `q`, composing
`Hom(m, n) ⊗ Hom(n, p)` first and then with `Hom(p, q)` agrees, through the associator of `A`,
with composing `Hom(n, p) ⊗ Hom(p, q)` first. -/
theorem internalHomComp_assoc (m n p q : M) [(actionLeft A m).IsLeftAdjoint]
    [(actionLeft A n).IsLeftAdjoint] [(actionLeft A p).IsLeftAdjoint] :
    internalHomComp (A := A) m n p ▷ internalHom (A := A) p q ≫ internalHomComp m p q =
      (α_ (internalHom (A := A) m n) (internalHom (A := A) n p)
          (internalHom (A := A) p q)).hom ≫
        internalHom (A := A) m n ◁ internalHomComp n p q ≫ internalHomComp m n q := by
  apply hom_ext_internalHomEv m q
  change m ⊴ᵣ (internalHomComp (A := A) m n p ▷ (actionLeft A p).rightAdjoint.obj q ≫
      internalHomComp m p q) ≫ internalHomEv m q =
    m ⊴ᵣ ((α_ ((actionLeft A m).rightAdjoint.obj n) ((actionLeft A n).rightAdjoint.obj p)
        ((actionLeft A p).rightAdjoint.obj q)).hom ≫
      (actionLeft A m).rightAdjoint.obj n ◁ internalHomComp n p q ≫ internalHomComp m n q) ≫
        internalHomEv m q
  simp only [actionHomRight_comp, Category.assoc,
    InternalEndSanity.actionHomRight_internalHomComp_internalHomEv,
    actionHomRight_whiskerRight, whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← comp_actionHomLeft_assoc,
    InternalEndSanity.actionHomRight_internalHomComp_internalHomEv, action_exchange_assoc,
    InternalEndSanity.actionHomRight_internalHomComp_internalHomEv, actionHomLeft_tensor_assoc,
    Iso.inv_hom_id_assoc, actionHom_associator_assoc]
  simp only [comp_actionHomLeft, Category.assoc]

/-- The unit of the algebra `End(m)` is a left unit for composition: composing it with
`Hom(m, n)` is the left unitor of `A`. -/
theorem one_whiskerRight_internalHomComp (m n : M) [(actionLeft A m).IsLeftAdjoint] :
    η[(internalEnd (A := A) m).X] ▷ internalHom (A := A) m n ≫ internalHomComp m m n =
      (λ_ (internalHom (A := A) m n)).hom := by
  apply hom_ext_internalHomEv m n
  change m ⊴ᵣ (η[(actionLeft A m).rightAdjoint.obj m] ▷ (actionLeft A m).rightAdjoint.obj n ≫
      internalHomComp m m n) ≫ internalHomEv m n =
    m ⊴ᵣ (λ_ ((actionLeft A m).rightAdjoint.obj n)).hom ≫ internalHomEv m n
  simp only [actionHomRight_comp, Category.assoc,
    InternalEndSanity.actionHomRight_internalHomComp_internalHomEv,
    actionHomRight_whiskerRight, Iso.inv_hom_id_assoc, actionHom_leftUnitor]
  rw [← comp_actionHomLeft_assoc, InternalEndSanity.actionHomRight_one_internalHomEv]

/-- The unit of the algebra `End(n)` is a right unit for composition: composing `Hom(m, n)`
with it is the right unitor of `A`. -/
theorem whiskerLeft_one_internalHomComp (m n : M) [(actionLeft A m).IsLeftAdjoint]
    [(actionLeft A n).IsLeftAdjoint] :
    internalHom (A := A) m n ◁ η[(internalEnd (A := A) n).X] ≫ internalHomComp m n n =
      (ρ_ (internalHom (A := A) m n)).hom := by
  apply hom_ext_internalHomEv m n
  change m ⊴ᵣ ((actionLeft A m).rightAdjoint.obj n ◁ η[(actionLeft A n).rightAdjoint.obj n] ≫
      internalHomComp m n n) ≫ internalHomEv m n =
    m ⊴ᵣ (ρ_ ((actionLeft A m).rightAdjoint.obj n)).hom ≫ internalHomEv m n
  simp only [actionHomRight_comp, Category.assoc,
    InternalEndSanity.actionHomRight_internalHomComp_internalHomEv,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc, actionHom_rightUnitor]
  rw [action_exchange_assoc, InternalEndSanity.actionHomRight_one_internalHomEv,
    actionUnitIso_hom_naturality]

end Laws

section Closed

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A] [MonoidalClosed A]

attribute [local instance] InternalEndSanity.isLeftAdjoint_actionLeft_self

/-- For a closed monoidal category acting on itself, the isomorphism from `Hom(m, n)` to
Mathlib's internal hom `[m, n]` given by the uniqueness of right adjoints of `m ⊗ -`. -/
noncomputable def internalHomIsoIhom (m n : A) :
    (actionLeft A m).rightAdjoint.obj n ≅ (ihom m).obj n :=
  (Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft A m))
    (ihom.adjunction m)).app n

/-- The isomorphism `Hom(m, n) ≅ [m, n]` carries the evaluation `m ⊗ Hom(m, n) ⟶ n` to
Mathlib's evaluation `m ⊗ [m, n] ⟶ n`. -/
theorem whiskerLeft_internalHomIsoIhom_hom_ev (m n : A) :
    m ◁ (internalHomIsoIhom m n).hom ≫ (ihom.ev m).app n = internalHomEv (A := A) m n :=
  Adjunction.rightAdjointUniq_hom_app_counit (Adjunction.ofIsLeftAdjoint (actionLeft A m))
    (ihom.adjunction m) n

/-- For a closed monoidal category acting on itself, composition of internal Homs is Mathlib's
composition `[m, n] ⊗ [n, p] ⟶ [m, p]` of internal homs, through the isomorphisms
`Hom(m, n) ≅ [m, n]`. -/
theorem internalHomComp_comp_internalHomIsoIhom (m n p : A) :
    internalHomComp (A := A) m n p ≫ (internalHomIsoIhom m p).hom =
      ((internalHomIsoIhom m n).hom ⊗ₘ (internalHomIsoIhom n p).hom) ≫
        MonoidalClosed.comp m n p := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq,
    MonoidalClosed.uncurry_eq, whiskerLeft_internalHomIsoIhom_hom_ev]
  refine (InternalEndSanity.actionHomRight_internalHomComp_internalHomEv (A := A) m n p).trans ?_
  rw [← whiskerLeft_internalHomIsoIhom_hom_ev m n, ← whiskerLeft_internalHomIsoIhom_hom_ev n p]
  change (α_ m _ _).inv ≫ (m ◁ (internalHomIsoIhom m n).hom ≫ (ihom.ev m).app n) ▷ _ ≫
    n ◁ (internalHomIsoIhom n p).hom ≫ (ihom.ev n).app p = _
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc]
  rfl

end Closed

section Vect

attribute [local instance] InternalEndSanity.isLeftAdjoint_actionLeft_self

/-- For vector spaces over a field `k` acting on themselves by the tensor product, `Hom(V, W)` is
the space of `k`-linear maps from `V` to `W`. -/
theorem nonempty_internalHom_linearEquiv (k : Type u) [Field k] (V W : ModuleCat.{u} k) :
    Nonempty (internalHom (A := ModuleCat.{u} k) V W ≃ₗ[k] (V →ₗ[k] W)) :=
  ⟨((Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint (actionLeft (ModuleCat.{u} k) V))
    (ihom.adjunction V)).app W).toLinearEquiv.trans ModuleCat.homLinearEquiv⟩

/-- For rational vector spaces, `Hom(ℚ², ℚ³)` has dimension six. -/
theorem finrank_internalHom :
    Module.finrank ℚ (internalHom (A := ModuleCat.{0} ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ))
      (ModuleCat.of ℚ (Fin 3 → ℚ))) = 6 := by
  obtain ⟨e⟩ := nonempty_internalHom_linearEquiv ℚ (ModuleCat.of ℚ (Fin 2 → ℚ))
    (ModuleCat.of ℚ (Fin 3 → ℚ))
  rw [e.finrank_eq]
  change Module.finrank ℚ ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) = 6
  rw [Module.finrank_linearMap]
  simp

end Vect

section Functions

attribute [local instance] InternalEndSanity.isLeftAdjoint_actionLeft_self

variable (m n p : Type)

/-- For `Type` acting on itself, composition of internal Homs is composition of functions, the
first factor applied first: the function of the composite of `f` and `g` sends `x` to the value
of the function of `g` at the value of the function of `f` at `x`. -/
theorem internalHomComp_apply_ev (x : m) (f : internalHom (A := Type) m n)
    (g : internalHom (A := Type) n p) :
    internalHomEv (A := Type) m p (x, internalHomComp (A := Type) m n p (f, g)) =
      internalHomEv (A := Type) n p (internalHomEv (A := Type) m n (x, f), g) :=
  congrFun (congrArg (fun (k : m ⊙ᵣ (internalHom (A := Type) m n ⊗
      internalHom (A := Type) n p) ⟶ p) => (k : m × _ × _ → p))
    (InternalEndSanity.actionHomRight_internalHomComp_internalHomEv (A := Type) m n p)) (x, f, g)

end Functions

section Bool

attribute [local instance] InternalEndSanity.isLeftAdjoint_actionLeft_self

/-- Composition of internal Homs depends on the order of its factors: for `Type` acting on
itself there are elements `f`, `g` of `Hom(Bool, Bool)` whose composites in the two orders
differ (the constant map with value `true` and the negation). -/
theorem exists_internalHomComp_ne_swap :
    ∃ f g : internalHom (A := Type) Bool Bool,
      internalHomComp (A := Type) Bool Bool Bool (f, g) ≠
        internalHomComp (A := Type) Bool Bool Bool (g, f) := by
  obtain ⟨f, hf⟩ := (InternalEndTypeSanity.internalHomEv_bijective Bool Bool).2 fun _ => true
  obtain ⟨g, hg⟩ := (InternalEndTypeSanity.internalHomEv_bijective Bool Bool).2 fun b => !b
  refine ⟨f, g, fun h => ?_⟩
  have h₁ := internalHomComp_apply_ev Bool Bool Bool true f g
  have h₂ := internalHomComp_apply_ev Bool Bool Bool true g f
  rw [h, h₂] at h₁
  have e₁ : ∀ x, internalHomEv (A := Type) Bool Bool (x, f) = true := fun x => congrFun hf x
  have e₂ : ∀ x, internalHomEv (A := Type) Bool Bool (x, g) = !x := fun x => congrFun hg x
  rw [e₁, e₂, e₁] at h₁
  exact absurd h₁ (by decide)

end Bool

end CategoryTheory.InternalHomSanity

/-!
# Tests for the algebra structure of the internal endomorphism algebra

The unit and the product of `End(m)` are the transposes, through the evaluation
`m ⊙ᵣ End(m) ⟶ m`, of the unit constraint of the action and of evaluating twice; `End(m)` is
`act_m^R(act_m(𝟙))`, with the unit of the adjunction as its unit; for a closed
monoidal category acting on itself it is Mathlib's internal hom `[m, m]` with Mathlib's identity
and composition; and for modules over a commutative ring `k` acting on themselves by the tensor
product (for `k = ℚ` a tensor category in `Pr`, see `PrepWitness.vectIsTensorCategory`) it is the
algebra of linear endomorphisms, with product `f g` the map `f` followed by the map `g`.
-/

namespace CategoryTheory.InternalEndAlgebraSanity

open MonoidalCategory MonoidalCategory.MonoidalRightAction TensorProduct

open scoped _root_.CategoryTheory.MonObj

section Action

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [MonoidalRightAction A M]

/-- The unit of `End(m)` is the morphism `𝟙 ⟶ End(m)` whose transpose `m ⊙ᵣ 𝟙 ⟶ m` through the
evaluation is the unit constraint of the action. -/
theorem actionHomRight_one_internalEnd (m : M) [(actionLeft A m).IsLeftAdjoint] :
    m ⊴ᵣ η[(internalEnd (A := A) m).X] ≫ internalHomEv m m = (ρᵣ m).hom :=
  InternalEndSanity.actionHomRight_one_internalHomEv m

/-- The product of `End(m)` is the morphism `End(m) ⊗ End(m) ⟶ End(m)` whose transpose through the
evaluation evaluates the first factor and then the second:
`m ⊙ᵣ (End(m) ⊗ End(m)) ≅ (m ⊙ᵣ End(m)) ⊙ᵣ End(m) ⟶ m ⊙ᵣ End(m) ⟶ m`. -/
theorem actionHomRight_mul_internalEnd (m : M) [(actionLeft A m).IsLeftAdjoint] :
    m ⊴ᵣ μ[(internalEnd (A := A) m).X] ≫ internalHomEv m m =
      (αᵣ m (internalEnd (A := A) m).X (internalEnd (A := A) m).X).hom ≫
        internalHomEv m m ⊵ᵣ (internalEnd (A := A) m).X ≫ internalHomEv m m :=
  InternalEndSanity.actionHomRight_mul_internalHomEv m

/-- `End(m)` is `act_m^R(act_m(1)) = act_m^R(m ⊙ᵣ 𝟙)`, and under this identification its unit is
the unit `𝟙 ⟶ act_m^R(act_m(𝟙))` of the adjunction. -/
theorem one_comp_map_actionUnitIso_inv (m : M) [(actionLeft A m).IsLeftAdjoint] :
    η[(internalEnd (A := A) m).X] ≫ (actionLeft A m).rightAdjoint.map (ρᵣ m).inv =
      (Adjunction.ofIsLeftAdjoint (actionLeft A m)).unit.app (𝟙_ A) := by
  have h : η[(internalEnd (A := A) m).X] =
      (Adjunction.ofIsLeftAdjoint (actionLeft A m)).unit.app (𝟙_ A) ≫
        (actionLeft A m).rightAdjoint.map (ρᵣ m).hom :=
    (Adjunction.ofIsLeftAdjoint (actionLeft A m)).homEquiv_unit (𝟙_ A) m (ρᵣ m).hom
  have h' : (actionLeft A m).rightAdjoint.map (ρᵣ[A] m).hom ≫
      (actionLeft A m).rightAdjoint.map (ρᵣ[A] m).inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, Functor.map_id]
  exact (congrArg (· ≫ (actionLeft A m).rightAdjoint.map (ρᵣ m).inv) h).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.comp_id _)))

end Action

section Closed

variable {A : Type u₁} [Category.{v} A] [MonoidalCategory A] [MonoidalClosed A]

attribute [local instance] InternalEndSanity.isLeftAdjoint_actionLeft_self

open InternalHomSanity

/-- For a closed monoidal category acting on itself, the isomorphism `End(m) ≅ [m, m]` carries the
unit of `End(m)` to Mathlib's identity `𝟙 ⟶ [m, m]` of the internal hom. -/
theorem one_comp_internalHomIsoIhom (m : A) :
    η[(internalEnd (A := A) m).X] ≫ (internalHomIsoIhom m m).hom = MonoidalClosed.id m := by
  change η[(actionLeft A m).rightAdjoint.obj m] ≫ (internalHomIsoIhom m m).hom = _
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_eq,
    whiskerLeft_internalHomIsoIhom_hom_ev, MonoidalClosed.id_eq, MonoidalClosed.uncurry_curry]
  exact InternalEndSanity.actionHomRight_one_internalHomEv (A := A) m

/-- For a closed monoidal category acting on itself, the isomorphism `End(m) ≅ [m, m]` carries the
product of `End(m)` to Mathlib's composition `[m, m] ⊗ [m, m] ⟶ [m, m]` of internal homs. -/
theorem mul_comp_internalHomIsoIhom (m : A) :
    μ[(internalEnd (A := A) m).X] ≫ (internalHomIsoIhom m m).hom =
      ((internalHomIsoIhom m m).hom ⊗ₘ (internalHomIsoIhom m m).hom) ≫
        MonoidalClosed.comp m m m :=
  internalHomComp_comp_internalHomIsoIhom m m m

end Closed

section Linear

attribute [local instance] InternalEndSanity.isLeftAdjoint_actionLeft_self

open InternalHomSanity

variable (k : Type u) [CommRing k] (V W : ModuleCat.{u} k)

/-- For modules over `k` acting on themselves by the tensor product, the linear
equivalence from `Hom(V, W)` to the module of linear maps `V → W`. -/
noncomputable def homLinearEquiv : internalHom (A := ModuleCat.{u} k) V W ≃ₗ[k] (V →ₗ[k] W) :=
  (internalHomIsoIhom V W).toLinearEquiv.trans ModuleCat.homLinearEquiv

/-- The linear map of an element `f` of `Hom(V, W)` sends `x` to the evaluation of `x ⊗ f`. -/
theorem homLinearEquiv_apply (f : internalHom (A := ModuleCat.{u} k) V W) (x : V) :
    homLinearEquiv k V W f x = internalHomEv (A := ModuleCat.{u} k) V W (x ⊗ₜ[k] f) := by
  have h := congrArg (fun φ : V ⊗ (actionLeft (ModuleCat.{u} k) V).rightAdjoint.obj W ⟶ W =>
    φ.hom (x ⊗ₜ[k] f)) (whiskerLeft_internalHomIsoIhom_hom_ev V W)
  exact h

/-- For modules over `k` acting on themselves, the linear equivalence from `End(V)` to
the module of linear endomorphisms of `V`. -/
noncomputable def endLinearEquiv : (internalEnd (A := ModuleCat.{u} k) V).X ≃ₗ[k] (V →ₗ[k] V) :=
  homLinearEquiv k V V

/-- The linear endomorphism of an element `f` of `End(V)` sends `x` to the evaluation of
`x ⊗ f`. -/
theorem endLinearEquiv_apply (f : (internalEnd (A := ModuleCat.{u} k) V).X) (x : V) :
    endLinearEquiv k V f x = internalHomEv (A := ModuleCat.{u} k) V V (x ⊗ₜ[k] f) :=
  homLinearEquiv_apply k V V f x

/-- For modules over `k` acting on themselves, the unit of `End(V)` is the identity map of
`V`. -/
theorem endLinearEquiv_one :
    endLinearEquiv k V (η[(internalEnd (A := ModuleCat.{u} k) V).X] (1 : k)) = LinearMap.id := by
  ext x
  refine (endLinearEquiv_apply k V _ x).trans ?_
  have h := congrArg (fun φ : V ⊗ 𝟙_ (ModuleCat.{u} k) ⟶ V => φ.hom (x ⊗ₜ[k] (1 : k)))
    (InternalEndSanity.actionHomRight_one_internalHomEv (A := ModuleCat.{u} k) V)
  refine Eq.trans h ?_
  change (ρ_ V).hom (x ⊗ₜ[k] (1 : k)) = x
  simp

/-- For modules over `k` acting on themselves, the product of `End(V)` is composition of linear
maps, the first factor applied first: the linear map of `f g` is that of `f` followed by that of
`g`. -/
theorem endLinearEquiv_mul (f g : (internalEnd (A := ModuleCat.{u} k) V).X) :
    endLinearEquiv k V (μ[(internalEnd (A := ModuleCat.{u} k) V).X] (f ⊗ₜ[k] g)) =
      endLinearEquiv k V g ∘ₗ endLinearEquiv k V f := by
  ext x
  refine (endLinearEquiv_apply k V _ x).trans ?_
  refine Eq.trans ?_ (endLinearEquiv_apply k V g _).symm
  refine Eq.trans ?_ (congrArg (fun y => internalHomEv (A := ModuleCat.{u} k) V V (y ⊗ₜ[k] g))
    (endLinearEquiv_apply k V f x).symm)
  exact congrArg (fun φ : V ⊗ ((internalEnd (A := ModuleCat.{u} k) V).X ⊗
      (internalEnd (A := ModuleCat.{u} k) V).X) ⟶ V => φ.hom (x ⊗ₜ[k] (f ⊗ₜ[k] g)))
    (InternalEndSanity.actionHomRight_mul_internalHomEv (A := ModuleCat.{u} k) V)

/-- For rational vector spaces, the algebra `End(ℚ²)` has dimension four. -/
theorem finrank_internalEnd :
    Module.finrank ℚ (internalEnd (A := ModuleCat.{0} ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ))).X = 4 := by
  rw [(endLinearEquiv ℚ (ModuleCat.of ℚ (Fin 2 → ℚ))).finrank_eq]
  change Module.finrank ℚ ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) = 4
  rw [Module.finrank_linearMap]
  simp

/-- The product of `End(ℚ²)` is not commutative: there are `f`, `g` with `f g ≠ g f`. -/
theorem exists_mul_tmul_ne_mul_tmul_swap :
    ∃ f g : (internalEnd (A := ModuleCat.{0} ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ))).X,
      μ[(internalEnd (A := ModuleCat.{0} ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ))).X] (f ⊗ₜ[ℚ] g) ≠
        μ[(internalEnd (A := ModuleCat.{0} ℚ) (ModuleCat.of ℚ (Fin 2 → ℚ))).X] (g ⊗ₜ[ℚ] f) := by
  let e := endLinearEquiv ℚ (ModuleCat.of ℚ (Fin 2 → ℚ))
  let a : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := LinearMap.pi ![LinearMap.proj 1, 0]
  let b : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := LinearMap.pi ![0, LinearMap.proj 0]
  refine ⟨e.symm a, e.symm b, fun h => ?_⟩
  have h1 := congrArg e h
  rw [endLinearEquiv_mul, endLinearEquiv_mul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at h1
  have h2 := congrFun (LinearMap.congr_fun h1 ![1, 0]) 0
  simp [a, b] at h2

end Linear

end CategoryTheory.InternalEndAlgebraSanity
