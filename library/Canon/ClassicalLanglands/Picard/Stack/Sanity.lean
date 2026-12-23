import Canon.ClassicalLanglands.Picard.Stack
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.Picard.AffineClasses
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.StackDescent
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiGlue
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Translation
import Canon.Lemmas.ClassicalLanglands.Picard.StackClasses
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.DegreeSplit
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Isomorphism
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Properties

/-!
# Stacks of line bundles: tests

The objects over `c` are the line bundles on `F c`, the morphisms all their isomorphisms. Up to
isomorphism the objects form commutative groups under the tensor product, over `Spec R` the Picard
group of the ring `R`. The automorphisms of a trivial bundle are the invertible functions, as they
are for `B𝔾_m`. Line bundles, `B𝔾_m` and the Picard stack are stacks for the Zariski topology. The
Picard stack of the base is `B𝔾_m`, that of a pointed curve the product of `B𝔾_m` and the sum of the
Picard schemes of each degree, and over an empty parameter scheme it is a point.
-/

namespace AlgebraicGeometry.LineBundleStackSanity

universe w v u

open CategoryTheory Opposite MonoidalCategory Limits
open scoped CategoryTheory.Bicategory

variable {C : Type w} [Category.{v} C] (F : C ⥤ Scheme.{u})

/-- The objects are the line bundles and the morphisms their isomorphisms. -/
theorem lineBundleStack_objects (c : C) :
    ∃ e : (lineBundleStack F).obj ⟨op c⟩ ≃ (F.obj c).LineBundle,
      ∀ x y, Nonempty ((x ⟶ y) ≃ ((e x).1 ≅ (e y).1)) :=
  ⟨⟨fun x => ⟨x.of.1, x.of.2⟩, fun L => ⟨⟨L.1, L.2⟩⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ =>
    ⟨⟨fun f => (ObjectProperty.ι _).mapIso f.iso, fun e => ⟨ObjectProperty.isoMk _ e⟩,
      fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- All morphisms are invertible. -/
theorem lineBundleStack_isIso (c : C) (x y : (lineBundleStack F).obj ⟨op c⟩) (f : x ⟶ y) :
    IsIso f :=
  IsIso.of_groupoid (C := Core _) f

/-- A map acts by inverse image. -/
theorem lineBundleStack_map_obj {c d : C} (g : c ⟶ d) (L : (F.obj d).LineBundle) :
    Nonempty ((((lineBundleStack F).map g.op.toLoc).toFunctor.obj ⟨⟨L.1, L.2⟩⟩).of.1 ≅
      (Scheme.Modules.pullback (F.map g)).obj L.1) :=
  ⟨Iso.refl _⟩

/-- The zero module is no object. -/
theorem lineBundleStack_not_isZero (c : C) [Nonempty (F.obj c)]
    (x : (lineBundleStack F).obj ⟨op c⟩) : ¬ IsZero (show (F.obj c).Modules from x.of.1) := by
  intro h
  obtain ⟨p⟩ := ‹Nonempty (F.obj c)›
  obtain ⟨U, hp, ⟨e⟩⟩ := x.of.2 p
  have hz : IsZero (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules) :=
    ((Scheme.Modules.restrictFunctor U.ι).map_isZero h).of_iso e.symm
  have : Nonempty (⊤ : U.toScheme.Opens) := ⟨⟨⟨p, hp⟩, trivial⟩⟩
  have h1 : (1 : Γ(U.toScheme, ⊤)) = 0 :=
    congrArg (fun φ => (Scheme.Modules.Hom.app φ ⊤).hom
      (show Γ(SheafOfModules.unit U.toScheme.ringCatSheaf, ⊤) from (1 : Γ(U.toScheme, ⊤))))
      ((IsZero.iff_id_eq_zero _).1 hz)
  exact one_ne_zero h1

open Scheme in
/-- **Tensor products.** Up to isomorphism the objects form commutative groups, in which the product
of `L` and `M` is `L ⊗ M`, and the maps of the stack are homomorphisms. -/
theorem exists_commGrpFunctor_classes :
    ∃ (G : Cᵒᵖ ⥤ CommGrpCat.{u + 1}) (cl : ∀ c, (lineBundleStack F).obj ⟨op c⟩ → G.obj (op c)),
      (∀ c, Function.Surjective (cl c)) ∧
      (∀ c x y z, cl c x * cl c y = cl c z ↔
        Nonempty (Scheme.Modules.tensorObj x.of.1 y.of.1 ≅ z.of.1)) ∧
      ∀ {c d : C} (g : c ⟶ d) (x : (lineBundleStack F).obj ⟨op d⟩),
        cl c (((lineBundleStack F).map g.op.toLoc).toFunctor.obj x) = G.map g.op (cl d x) :=
  ⟨{ obj := fun c => CommGrpCat.of (F.obj c.unop).LineClass
     map := fun f => CommGrpCat.ofHom (LineClass.pullback (F.map f.unop))
     map_id := fun c => CommGrpCat.hom_ext <| DFunLike.ext _ _ fun a =>
       (congrArg (LineClass.pullback · a) (F.map_id c.unop)).trans (LineClass.pullback_id a)
     map_comp := fun f g => CommGrpCat.hom_ext <| DFunLike.ext _ _ fun a =>
       (congrArg (LineClass.pullback · a) (F.map_comp g.unop f.unop)).trans
         (LineClass.pullback_pullback _ _ a).symm }, fun _ => stackClass,
    fun _ => stackClass_surjective, fun _ _ _ _ => LineClass.mk_eq_mk_iff, fun _ _ => rfl⟩

open Scheme in
/-- **Affine schemes.** Up to isomorphism the objects over `Spec R` are the elements of the Picard
group of the ring `R`, where an invertible module gives its sheaf. -/
theorem exists_class_pic (R : CommRingCat.{u}) :
    ∃ cl : (lineBundleStack (𝟭 Scheme.{u})).obj ⟨op (Spec R)⟩ → CommRing.Pic R,
      Function.Surjective cl ∧ (∀ x y, cl x = cl y ↔ Nonempty (x ≅ y)) ∧
        ∀ (M : ModuleCat.{u} R) [Module.Invertible R M] x,
          cl x = CommRing.Pic.mk R M ↔ Nonempty (x.of.1 ≅ tilde M) :=
  ⟨fun x => LineClass.picEquiv (stackClass x),
    LineClass.picEquiv.surjective.comp stackClass_surjective,
    fun _ _ => LineClass.picEquiv.injective.eq_iff.trans stackClass_eq_iff, fun _ _ _ => by
      rw [← LineClass.picEquiv_tilde, LineClass.picEquiv.injective.eq_iff]
      exact LineClass.mk_eq_mk_iff⟩

open Scheme in
/-- Over affine schemes the maps are base changes of modules. -/
theorem lineBundleStack_map_tilde {R S : CommRingCat.{u}} (φ : R ⟶ S) (M : ModuleCat.{u} R)
    [Module.Invertible R M] (x : (lineBundleStack (𝟭 Scheme.{u})).obj ⟨op (Spec R)⟩)
    (h : Nonempty (x.of.1 ≅ tilde M)) :
    Nonempty ((((lineBundleStack (𝟭 Scheme.{u})).map (Spec.map φ).op.toLoc).toFunctor.obj x).of.1 ≅
      tilde ((ModuleCat.extendScalars φ.hom).obj M)) := by
  let := φ.hom.toAlgebra
  let N := (ModuleCat.extendScalars φ.hom).obj M
  have : Module.Invertible S N := inferInstanceAs (Module.Invertible S (TensorProduct R S M))
  have hx : stackClass x = LineClass.mk (tilde M) (Modules.isInvertible_tilde M) :=
    LineClass.mk_eq_mk_iff.2 h
  refine LineClass.mk_eq_mk_iff.1 (LineClass.picEquiv.injective
    (?_ : LineClass.picEquiv (LineClass.pullback (Spec.map φ) (stackClass x)) =
      LineClass.picEquiv (LineClass.mk (tilde N) (Modules.isInvertible_tilde N))))
  rw [LineClass.picEquiv_pullback, hx, LineClass.picEquiv_tilde, LineClass.picEquiv_tilde]
  have e : TensorProduct R S (CommRing.Pic.mk R M).AsModule ≃ₗ[S] TensorProduct R S M :=
    TensorProduct.AlgebraTensorModule.congr (.refl S S) (CommRing.Pic.mk.linearEquiv R M)
  exact CommRing.Pic.mk_eq_mk_iff.2 ⟨e⟩

/-- The automorphisms of the structure sheaf are the invertible functions. -/
theorem nonempty_aut_unit_equiv (Y : Scheme.{u}) :
    Nonempty (((SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≅
      SheafOfModules.unit Y.ringCatSheaf) ≃ (Γ(Y, ⊤))ˣ) := by
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let val : (O ⟶ O) → Γ(Y, ⊤) := fun φ => φ.app ⊤ (show Γ(O, ⊤) from (1 : Γ(Y, ⊤)))
  let mul : Γ(Y, ⊤) → (O ⟶ O) := fun a => O.unitHomEquiv.symm (PresheafOfModules.sectionsMk
    (fun U => Y.presheaf.map (homOfLE le_top).op a) fun {U V} f => by
      change Y.presheaf.map f (Y.presheaf.map _ a) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
  have hval : ∀ a, val (mul a) = a := fun a => by
    change (1 : Γ(Y, ⊤)) * Y.presheaf.map (homOfLE le_top).op a = a
    exact (one_mul _).trans (congrArg (fun q => q a) (Y.presheaf.map_id (op ⊤)))
  have hinj : Function.Injective val := fun φ ψ h => by
    apply O.unitHomEquiv.injective
    ext U
    have e : ∀ χ : O ⟶ O, χ.app U.unop (show Γ(O, U.unop) from (1 : Γ(Y, U.unop))) =
        Y.presheaf.map (homOfLE le_top).op (val χ) := fun χ => by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom
        (χ.mapPresheaf.naturality (homOfLE (le_top (a := U.unop))).op) _)
      exact congrArg (χ.app U.unop) (map_one (Y.presheaf.map (homOfLE le_top).op).hom).symm
    exact (e φ).trans ((congrArg _ h).trans (e ψ).symm)
  have hcomp : ∀ φ ψ : O ⟶ O, val (φ ≫ ψ) = val φ * val ψ := fun φ ψ => by
    refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul ψ (U := ⊤) (val φ) _)
    exact congrArg (ψ.app ⊤) (mul_one (val φ)).symm
  refine ⟨⟨fun e => ⟨val e.hom, val e.inv, ?_, ?_⟩,
    fun a => ⟨mul a, mul (a⁻¹ : (Γ(Y, ⊤))ˣ), hinj ?_, hinj ?_⟩,
    fun e => Iso.ext (hinj (hval _)), fun a => Units.ext (hval _)⟩⟩
  · exact (hcomp _ _).symm.trans (congrArg val e.hom_inv_id)
  · exact (hcomp _ _).symm.trans (congrArg val e.inv_hom_id)
  · exact ((hcomp _ _).trans (congrArg₂ (· * ·) (hval _) (hval _))).trans a.mul_inv
  · exact ((hcomp _ _).trans (congrArg₂ (· * ·) (hval _) (hval _))).trans a.inv_mul

/-- The trivial line bundle is an object, and its automorphisms are the invertible functions. -/
theorem lineBundleStack_trivial (c : C) :
    ∃ x : (lineBundleStack F).obj ⟨op c⟩, Nonempty ((x ⟶ x) ≃ (Γ(F.obj c, ⊤))ˣ) := by
  obtain ⟨g⟩ := nonempty_aut_unit_equiv (F.obj c)
  exact ⟨⟨⟨(Scheme.LineBundle.trivial (F.obj c)).1, (Scheme.LineBundle.trivial (F.obj c)).2⟩⟩,
    ⟨Equiv.trans ⟨fun f => (ObjectProperty.ι _).mapIso f.iso, fun e => ⟨ObjectProperty.isoMk _ e⟩,
      fun _ => rfl, fun _ => rfl⟩ g⟩⟩

/-- On an empty scheme any two line bundles are isomorphic in exactly one way. -/
theorem lineBundleStack_isEmpty (c : C) [IsEmpty (F.obj c)] (x y : (lineBundleStack F).obj ⟨op c⟩) :
    Nonempty (Unique (x ⟶ y)) := by
  have hz : ∀ L : (F.obj c).Modules, IsZero L := fun L => by
    rw [IsZero.iff_id_eq_zero]
    refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext s
    have hU : U = ⊥ := TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun p _ =>
      isEmptyElim p)
    subst hU
    have zero : ∀ t : Γ(L, (⊥ : (F.obj c).Opens)), t = 0 := fun t =>
      (one_smul _ t).symm.trans (((congrArg (· • t)
        (Subsingleton.elim (1 : Γ(F.obj c, ⊥)) 0))).trans (zero_smul _ t))
    exact (zero _).trans (zero _).symm
  exact ⟨⟨⟨⟨ObjectProperty.isoMk _ ((hz x.of.1).iso (hz y.of.1))⟩⟩, fun f =>
    Core.hom_ext (ObjectProperty.hom_ext _ ((hz x.of.1).eq_of_src _ _))⟩⟩

variable {B : Scheme.{u}}

/-- Over `S` the classifying stack has the trivial line bundle, with automorphism group the
invertible functions on `S`. -/
theorem classifyingStackGm_trivial (S : Over B) :
    ∃ x : (classifyingStackGm B).obj ⟨op S⟩, Nonempty ((x ⟶ x) ≃ (Γ(S.left, ⊤))ˣ) :=
  lineBundleStack_trivial _ S

/-- Over `S` the Picard stack of `X` has the line bundles on `X ×_B S`, with inverse images. -/
theorem picardStack_map_obj (X : Over B) {S T : Over B} (g : T ⟶ S)
    (L : (X ⊗ S).left.LineBundle) :
    Nonempty ((((picardStack X).map g.op.toLoc).toFunctor.obj
      ⟨⟨L.1, L.2⟩⟩).of.1 ≅ (Scheme.Modules.pullback (X ◁ g).left).obj L.1) :=
  ⟨Iso.refl _⟩

/-- A line bundle on the empty scheme has no automorphism but the identity, so neither has an
object of the Picard stack of the empty scheme. -/
theorem picardStack_empty (X : Over B) [IsEmpty X.left] (S : Over B)
    (x : (picardStack X).obj ⟨op S⟩) : Subsingleton (x ⟶ x) := by
  have : IsEmpty ((tensorLeft X ⋙ Over.forget B).obj S) :=
    Function.isEmpty (CartesianMonoidalCategory.fst X S).left.base
  obtain ⟨h⟩ := lineBundleStack_isEmpty (tensorLeft X ⋙ Over.forget B) S x x
  exact h.instSubsingleton

/-- The automorphisms of the trivial line bundle on `X ×_B S` are the invertible functions on
`X ×_B S`. -/
theorem picardStack_trivial (X S : Over B) :
    ∃ x : (picardStack X).obj ⟨op S⟩, Nonempty ((x ⟶ x) ≃ (Γ((X ⊗ S).left, ⊤))ˣ) :=
  lineBundleStack_trivial _ S

/-- Over an empty parameter scheme there is one object up to a unique isomorphism, whatever `X`
is. -/
theorem picardStack_over_empty (X S : Over B) [IsEmpty S.left] (x y : (picardStack X).obj ⟨op S⟩) :
    Nonempty (Unique (x ⟶ y)) :=
  have : IsEmpty ((tensorLeft X ⋙ Over.forget B).obj S) :=
    Function.isEmpty (CartesianMonoidalCategory.snd X S).left.base
  lineBundleStack_isEmpty (tensorLeft X ⋙ Over.forget B) S x y

/-- The Picard stack of the base itself is the classifying stack of the multiplicative group. -/
theorem picardStack_base : (picardStack (𝟙_ (Over B))).IsEquivalentTo (classifyingStackGm B) :=
  picardStack_unit_isEquivalentTo B

/-- The Picard stack of a pointed curve is the sum of its Picard schemes `P d`, which classify the
line bundles of degree `d` with a trivialisation along the point, times `B𝔾_m`; there are line
bundles of every degree. -/
theorem picardStack_curve {k : Type u} [Field k] [IsAlgClosed k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ P : ℤ → Over (Spec (CommRingCat.of k)),
      (∀ d, Nonempty ((picardDegreeFunctor x d).RepresentableBy (P d)) ∧ Smooth (P d).hom ∧
        Nonempty (P d).left) ∧
        (picardStack X).IsEquivalentTo
          (Pseudofunctor.discreteProd (yoneda.obj (∐ P)) (classifyingStackGm _)) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  choose P r j hj hcov hju hsm using fun d : ℤ ↦ C.exists_picardScheme x (d := d)
  refine ⟨P, fun d => ⟨⟨r d⟩, ?_, C.nonempty_left_of_representableBy x (r d)⟩,
    C.picardStack_isEquivalentTo_sigma x P r⟩
  have := hsm d
  exact SmoothOfRelativeDimension.smooth
    (ClassicalLanglands.Picard.TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1 (P d).hom

/-- **Descent.** If `F` preserves fibre products, the line bundles along `F` form a stack for the
topology of the families that `F` takes to Zariski covers. -/
theorem lineBundleStack_isStack [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F] :
    (lineBundleStack F).IsStack (Scheme.zariskiPrecoverage.comap F).toGrothendieck :=
  LineBundleStack.isStack_comap F

/-- Line bundles on schemes form a stack for the Zariski topology. -/
theorem lineBundleStack_id_isStack :
    (lineBundleStack (𝟭 Scheme.{u})).IsStack Scheme.zariskiTopology :=
  isStack_lineBundleStack_id

/-- The Picard stack of a scheme over `B` is a stack for the Zariski topology. -/
theorem picardStack_isStack (X : Over B) :
    (picardStack X).IsStack (Scheme.zariskiTopology.over B) :=
  isStack_picardStack X

/-- The classifying stack of the multiplicative group is a stack for the Zariski topology. -/
theorem classifyingStackGm_isStack :
    (classifyingStackGm B).IsStack (Scheme.zariskiTopology.over B) :=
  isStack_classifyingStackGm B

/-- Zariski descent for morphisms: isomorphisms that agree on an open cover are equal. -/
theorem classifyingStackGm_hom_ext {S : Over B} {ι : Type u} {U : ι → Over B} (j : ∀ i, U i ⟶ S)
    [∀ i, IsOpenImmersion (j i).left] (hcov : ⨆ i, (j i).left.opensRange = ⊤)
    {x y : (classifyingStackGm B).obj ⟨op S⟩} (f g : x ⟶ y)
    (h : ∀ i, ((classifyingStackGm B).map (j i).op.toLoc).toFunctor.map f =
      ((classifyingStackGm B).map (j i).op.toLoc).toFunctor.map g) : f = g := by
  refine CoreHom.ext (Iso.ext (ObjectProperty.hom_ext _
    (Scheme.Modules.hom_ext_of_forall_restrict (fun i => (j i).left) hcov fun i => ?_)))
  have hi : (Scheme.Modules.pullback (j i).left).map f.iso.hom.hom =
      (Scheme.Modules.pullback (j i).left).map g.iso.hom.hom :=
    congrArg (fun q => q.iso.hom.hom) (h i)
  have n := fun {M N : S.left.Modules} (φ : M ⟶ N) =>
    (Scheme.Modules.restrictFunctorIsoPullback (j i).left).hom.naturality φ
  exact (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback (j i).left).hom.app _)).1
    ((n f.iso.hom.hom).trans ((congrArg (_ ≫ ·) hi).trans (n g.iso.hom.hom).symm))

/-- Zariski descent for objects: line bundles given on an open cover with compatible maps on the
overlaps glue to an object of the stack. -/
theorem classifyingStackGm_glue {S : Over B} {ι : Type u} {Z : ι → Scheme.{u}}
    {f : ∀ i, Z i ⟶ S.left} [∀ i, IsOpenImmersion (f i)] (D : Scheme.Modules.GlueData f)
    (hcov : ⨆ i, (f i).opensRange = ⊤)
    (h : ∀ i, Scheme.Modules.IsInvertible ((D.obj i).restrict (f i))) :
    ∃ x : (classifyingStackGm B).obj ⟨op S⟩, ∀ i,
      Nonempty ((show S.left.Modules from x.of.1).restrict (f i) ≅ (D.obj i).restrict (f i)) :=
  ⟨⟨⟨D.glued, D.isInvertible_glued hcov h⟩⟩, fun i => ⟨D.gluedIso i⟩⟩

end AlgebraicGeometry.LineBundleStackSanity
