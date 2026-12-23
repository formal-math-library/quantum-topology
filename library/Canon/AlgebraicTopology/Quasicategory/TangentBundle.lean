import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.Presentable.Basic
import Canon.AlgebraicTopology.Quasicategory.Operad.Envelope
import Canon.AlgebraicTopology.Quasicategory.MarkedSimplicial.Bicartesian
import Canon.AlgebraicTopology.ModelCategory.SimplicialAlgebra.AndreQuillen
import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.RingTheory.Kaehler.Basic
/-!
# Square-zero extensions, stable envelopes and tangent bundles

For a commutative ring `A` and an `A`-module `M`, the square-zero extension `A ⊕ M` is a commutative
ring over `A`; `CommRingCat.ModulePair.sqZeroExtFunctor` is the functor `(A, M) ↦ A ⊕ M`. The file
also defines the pair of a ring `A` and its module of differentials, with the map `a ↦ (a, da)`.

Stable envelopes of a presentable ∞-category and of a presentable fibration are the analogue of the
modules over a ring. A tangent bundle to a presentable ∞-category `C` is a stable envelope of the
functor that sends an arrow of `C` to its target (`SSet.IsTangentBundle`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

set_option warn.classDefReducibility false in
/-- The commutative ring `A ⊕ M`, `(a, m)(a', m') = (aa', am' + a'm)`, with
`A` acting on both sides of `M` alike (`Aᵐᵒᵖ` acts through `A`). A plain `def`, not an instance:
the ring `G(A, M)` is `CommRingCat.ModulePair.sqZeroExt`, whose carrier takes its ring structure
from `CommRingCat`.
See more: Lurie, Higher Algebra, §7.3, unnumbered.
See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: ht-con-square-zero-extension. -/
def TrivSqZeroExt.commRingOfModuleCat.{u} {A : CommRingCat.{u}} (M : ModuleCat.{u} A) :
    CommRing (TrivSqZeroExt A M) :=
  letI : Module Aᵐᵒᵖ M := Module.compHom M ((RingHom.id A).fromOpposite mul_comm)
  haveI : IsCentralScalar A M := ⟨fun _ _ => rfl⟩
  inferInstance

set_option warn.classDefReducibility false in
attribute [local instance] TrivSqZeroExt.commRingOfModuleCat

namespace CommRingCat.ModulePair

set_option hygiene false in
local notation "Ring₊" =>
  Pseudofunctor.CoGrothendieck CommRingCat.moduleCatRestrictScalarsPseudofunctor.{u, u}

/-- The module `M` of a pair `(A, M)` of `Ring+`, an object of `ModuleCat A`.
See more: Lurie, Higher Algebra, §7.3, unnumbered.
See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: ht-con-square-zero-extension. -/
abbrev fiberModule.{u} (X : Ring₊) : ModuleCat.{u} X.base := X.fiber

/-- The square-zero extension `G(A, M) = A ⊕ M` of a pair `(A, M)` of `Ring+`: the commutative
ring `A × M` with `(a, m)(a', m') = (aa', am' + a'm)` (Mathlib's `TrivSqZeroExt`, with the ring
structure `TrivSqZeroExt.commRingOfModuleCat`).
See more: Lurie, Higher Algebra, §7.3, unnumbered.
See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: ht-con-square-zero-extension. -/
def sqZeroExt.{u} (X : Ring₊) : CommRingCat.{u} :=
  of (TrivSqZeroExt X.base (fiberModule X))

/-- The `A`-linear `f' : M ⟶ f^* N` of a morphism `(f, f') : (A, M) ⟶ (B, N)`.
See more: Lurie, Higher Algebra, §7.3, unnumbered.
See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: ht-con-square-zero-extension. -/
abbrev fiberFun.{u} {X Y : Ring₊} (φ : X ⟶ Y) : (fiberModule X) →ₗ[X.base]
    (ModuleCat.restrictScalars φ.base.hom).obj (fiberModule Y) :=
  ModuleCat.Hom.hom φ.fiber

/-- The square-zero extension functor `G : Ring+ ⥤ Ring`, `(A, M) ↦ A ⊕ M`, sending `(f, f')` to
`(a, m) ↦ (f a, f' m)`.
See more: Lurie, Higher Algebra, §7.3, unnumbered.
See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: ht-con-square-zero-extension. -/
def sqZeroExtFunctor.{u} : Ring₊ ⥤ CommRingCat.{u} where
  obj := sqZeroExt
  map {X Y} φ := ofHom (show TrivSqZeroExt X.base (fiberModule X) →+*
      TrivSqZeroExt Y.base (fiberModule Y) from
    { toFun x := (φ.base.hom x.fst, fiberFun φ x.snd)
      map_one' := TrivSqZeroExt.ext (map_one φ.base.hom) (map_zero (fiberFun φ))
      map_mul' x y := TrivSqZeroExt.ext (map_mul φ.base.hom _ _) (by
        change fiberFun φ (x.fst • y.snd + y.fst • x.snd) =
          x.fst • fiberFun φ y.snd + y.fst • fiberFun φ x.snd
        rw [map_add, map_smul, map_smul])
      map_zero' := TrivSqZeroExt.ext (map_zero φ.base.hom) (map_zero (fiberFun φ))
      map_add' x y := TrivSqZeroExt.ext (map_add φ.base.hom _ _) (map_add (fiberFun φ) _ _) })
  map_id _ := by ext x <;> rfl
  map_comp _ _ := by ext x <;> rfl

/-- The natural transformation `G ⟶ G0` of the projections `A ⊕ M → A`, exhibiting `G` as a
functor into arrows of `Ring`.
See more: Lurie, Higher Algebra, §7.3, unnumbered.
See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: ht-con-square-zero-extension. -/
def sqZeroExtFst.{u} : sqZeroExtFunctor.{u} ⟶ Pseudofunctor.CoGrothendieck.forget _ where
  app X := ofHom (show TrivSqZeroExt X.base (fiberModule X) →+* X.base from
    { toFun := TrivSqZeroExt.fst, map_one' := rfl, map_mul' _ _ := rfl, map_zero' := rfl,
      map_add' _ _ := rfl })
  naturality _ _ _ := by ext; rfl

/-- The left adjoint `F` of `G` on objects: `F(A) = (A, Ω_A)`, `Ω_A = Ω[A⁄ℤ]` the module of
(absolute) Kähler differentials.
See more: Lurie, Higher Algebra, §7.3, unnumbered.
See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: ht-con-square-zero-extension. -/
abbrev kaehlerPair.{u} (A : CommRingCat.{u}) : Ring₊ :=
  ⟨A, ModuleCat.of A (KaehlerDifferential ℤ A)⟩

/-- The unit `η_A : A ⟶ G(F(A)) = A ⊕ Ω_A`, `a ↦ (a, da)`, of `F ⊣ G`.
See more: Lurie, Higher Algebra, §7.3, unnumbered.
See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: ht-con-square-zero-extension. -/
def kaehlerUnit.{u} (A : CommRingCat.{u}) : A ⟶ sqZeroExt (kaehlerPair A) :=
  letI := TrivSqZeroExt.commRingOfModuleCat (ModuleCat.of A (KaehlerDifferential ℤ A))
  ofHom (show A →+* TrivSqZeroExt A (ModuleCat.of A (KaehlerDifferential ℤ A)) from
    { toFun a := (a, KaehlerDifferential.D ℤ A a)
      map_one' := TrivSqZeroExt.ext rfl (KaehlerDifferential.D ℤ A).map_one_eq_zero
      map_mul' a b := TrivSqZeroExt.ext rfl ((KaehlerDifferential.D ℤ A).leibniz a b)
      map_zero' := TrivSqZeroExt.ext rfl (map_zero (KaehlerDifferential.D ℤ A))
      map_add' a b := TrivSqZeroExt.ext rfl (map_add (KaehlerDifferential.D ℤ A) a b) })

end CommRingCat.ModulePair

namespace SSet

/-- `p : C ⟶ D` is a *presentable fibration*: a biCartesian fibration
(`SSet.IsBicartesianFibration`) whose fibres `C_d` are presentable.
See more: Lurie, Higher Topos Theory, Definition 5.5.3.2.
Catalogue: ht-def-stable-envelope-of-a-presentable-fibration. -/
def IsPresentableFibration.{w, u} {C D : SSet.{u}} (p : C ⟶ D) : Prop :=
  IsBicartesianFibration p ∧ ∀ d : D _⦋0⦌, IsPresentable.{w} (fiber p d)

/-- A *stable envelope* of a presentable ∞-category `C`: a categorical fibration `q : C' ⟶ C`
with `C'` stable and presentable, `q` having a left adjoint, and for every presentable stable
`E`, composition with `q` an equivalence `RFun(E, C') ⟶ RFun(E, C)`.
See more: Lurie, Higher Algebra, Definition 7.3.1.1.
Catalogue: ht-def-stable-envelope. -/
structure IsStableEnvelope.{w, u} {C' C : SSet.{u}} (q : C' ⟶ C) : Prop where
  presentable : IsPresentable.{w} C
  isIsofibration : IsIsofibration q
  stable : IsStableCategory C'
  presentable_source : IsPresentable.{w} C'
  isRightAdjoint : Bicategory.IsRightAdjoint
    (ObjectProperty.homMk q : (⟨C', stable.quasicategory⟩ : QCat.{u}) ⟶ ⟨C, presentable.1⟩)
  equivalence (E : SSet.{u}) (hE : IsStableCategory E) : IsPresentable.{w} E →
    ∃ φ : (funRightAdjoint E C' (hC := hE.quasicategory) (hD := stable.quasicategory) :
        SSet.{u}) ⟶ funRightAdjoint E C (hC := hE.quasicategory) (hD := presentable.1),
      φ ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom E).map q ∧ IsCategoricalEquivalence φ

/-- The map `(C₀)_d ⟶ C_d` of fibres over a vertex `d` induced by `q : C₀ ⟶ C` over `p`.
See more: Lurie, Higher Algebra, Definition 7.3.1.1.
Catalogue: ht-def-stable-envelope-of-a-presentable-fibration. -/
def fiberwiseMap.{u} {C₀ C D : SSet.{u}} (p : C ⟶ D) (q : C₀ ⟶ C) (d : D _⦋0⦌) :
    fiber (q ≫ p) d ⟶ fiber p d :=
  pullback.lift (pullback.fst _ _ ≫ q) (pullback.snd _ _) (by
    rw [Category.assoc]; exact pullback.condition)

/-- A *stable envelope* of a presentable fibration `p : C ⟶ D`: a categorical fibration
`q : C₀ ⟶ C` such that `p ∘ q` is a presentable fibration, `q` carries `(p ∘ q)`-Cartesian edges
to `p`-Cartesian edges, and each `(C₀)_d ⟶ C_d` is a stable envelope of `C_d`.
See more: Lurie, Higher Algebra, Definition 7.3.1.1.
Catalogue: ht-def-stable-envelope-of-a-presentable-fibration. -/
structure IsStableEnvelopeOver.{w, u} {C₀ C D : SSet.{u}} (p : C ⟶ D) (q : C₀ ⟶ C) : Prop where
  presentableFibration : IsPresentableFibration.{w} p
  isIsofibration : IsIsofibration q
  presentableFibration_comp : IsPresentableFibration.{w} (q ≫ p)
  preservesCartesian : PreservesCartesianEdgesOver (fun _ => True) (q ≫ p) p q
  isStableEnvelope_fiber (d : D _⦋0⦌) : IsStableEnvelope.{w} (fiberwiseMap p q d)

/-- A *tangent bundle* to a presentable ∞-category `C`: a functor `τ : T_C ⟶ Fun(Δ¹, C)`
exhibiting `T_C` as a stable envelope of evaluation at the target `Fun(Δ¹, C) ⟶ C`.
See more: Lurie, Higher Algebra, Definition 7.3.1.9.
See more: Lurie, Higher Algebra, p. 1278, prose.
Catalogue: ht-def-tangent-bundle-to-a-presentable-category. -/
structure IsTangentBundle.{w, u} (C : SSet.{u}) {T : SSet.{u}} (τ : T ⟶ (ihom Δ[1]).obj C) :
    Prop where
  presentable : IsPresentable.{w} C
  isStableEnvelopeOver :
    IsStableEnvelopeOver.{w} (evalAt (K := Δ[1]) C (stdSimplex.obj₀Equiv.symm 1)) τ

end SSet
