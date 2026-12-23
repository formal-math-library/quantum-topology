import Canon.ClassicalLanglands.StackLineBundle.Tensor
import Canon.Lemmas.AlgebraicGeometry.PullbackComparison
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.PullbackComp
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons
import Canon.Lemmas.FurtherNotions.DualComparison

/-!
# Isomorphism classes of modules on a stack

Modules on a stack are multiplied point by point. The isomorphism classes of those with local
frames at every point form a commutative monoid, in which line bundles are units with inverse
their duals. This is the group in which the formal square root of a determinant is computed.

## Main definitions

* `AlgebraicGeometry.StackModule.unit`, `AlgebraicGeometry.StackModule.IsLineBundle.dual`,
  `AlgebraicGeometry.StackModule.IsoClass`.

## Main results

* `AlgebraicGeometry.StackModule.isUnit_mk`, `AlgebraicGeometry.StackModule.mk_eq_mk_iff`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory
open ClassicalLanglands.CurveBridge (IsFrame HasFrames exists_frame_fin tensorMap_app_tmul)

namespace AlgebraicGeometry

namespace StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- Comparison maps that compose satisfy the law of a module on a stack. -/
theorem map_comp_of_isPullbackComp {obj : ∀ y, (π.obj y).left.Modules}
    {map : ∀ {a b : Y} (f : a ⟶ b),
      (Scheme.Modules.pullback (π.map f).left).obj (obj b) ⟶ obj a}
    (h : ∀ {a b c : Y} (f : a ⟶ b) (g : b ⟶ c)
      (e : (π.map f).left ≫ (π.map g).left = (π.map (f ≫ g)).left),
      IsPullbackComp _ _ e (map g) (map f) (map (f ≫ g))) {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) :
    (Scheme.Modules.pullback (π.map f).left).map (map g) ≫ map f =
      (Scheme.Modules.pullbackComp (π.map f).left (π.map g).left).hom.app (obj c) ≫
        (Scheme.Modules.pullbackCongr (show (π.map f).left ≫ (π.map g).left =
            (π.map (f ≫ g)).left by simp)).hom.app (obj c) ≫
          map (f ≫ g) :=
  (h f g _).map_comp

/-- A module on a stack, from comparison maps that compose. -/
def ofIsPullbackComp (obj : ∀ y, (π.obj y).left.Modules)
    (map : ∀ {a b : Y} (f : a ⟶ b),
      (Scheme.Modules.pullback (π.map f).left).obj (obj b) ⟶ obj a)
    (isIso_map : ∀ {a b : Y} (f : a ⟶ b), IsIso (map f))
    (map_comp : ∀ {a b c : Y} (f : a ⟶ b) (g : b ⟶ c)
      (e : (π.map f).left ≫ (π.map g).left = (π.map (f ≫ g)).left),
      IsPullbackComp _ _ e (map g) (map f) (map (f ≫ g)))
    (isQuasicoherent : ∀ y, (obj y).IsQuasicoherent) : StackModule π where
  obj := obj
  map := @map
  isIso_map := isIso_map
  -- with no further term in it, the proof keeps the type of the field word for word
  map_comp := @map_comp_of_isPullbackComp _ _ _ _ obj @map @map_comp
  isQuasicoherent := isQuasicoherent

/-- The comparison maps of a module on a stack compose. -/
theorem isPullbackComp_map (L : StackModule π) {a b c : Y} (f : a ⟶ b) (g : b ⟶ c)
    (e : (π.map f).left ≫ (π.map g).left = (π.map (f ≫ g)).left) :
    IsPullbackComp _ _ e (L.map g) (L.map f) (L.map (f ≫ g)) :=
  isPullbackComp_iff.2 ((L.map_comp f g).trans
    (congrArg (fun t => (pullbackComp _ _).hom.app _ ≫ t ≫ L.map (f ≫ g))
      (eq_of_heq (Scheme.Modules.heq_pullbackCongr _ rfl HEq.rfl _ _))))

/-- The comparison maps of structure sheaves compose. -/
theorem isPullbackComp_unit {S T U : Scheme.{u}} {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U}
    (e : φ ≫ ψ = χ) :
    IsPullbackComp φ ψ e (unitPullback ψ) (unitPullback φ) (unitPullback χ) :=
  unitPullback_comp φ ψ e

variable (π) in
/-- The structure sheaf as a module on a stack. -/
def unit : StackModule π :=
  ofIsPullbackComp (fun y => structureModule (π.obj y).left)
    (fun f => unitPullback (π.map f).left) (fun _ => isIso_unitPullback _)
    (fun _ _ e => isPullbackComp_unit e) fun _ => inferInstance

/-- The comparison maps of duals compose if those of the modules do. -/
theorem isPullbackComp_dual {S T U : Scheme.{u}} {φ : S ⟶ T} {ψ : T ⟶ U} {χ : S ⟶ U}
    {e : φ ≫ ψ = χ} {L : U.Modules} {M : T.Modules} {N : S.Modules}
    {b : (Scheme.Modules.pullback ψ).obj L ⟶ M} {a : (Scheme.Modules.pullback φ).obj M ⟶ N}
    {c : (Scheme.Modules.pullback χ).obj L ⟶ N} [IsIso a] [IsIso b] [IsIso c]
    (h : IsPullbackComp φ ψ e b a c) :
    IsPullbackComp φ ψ e (dualPullback ψ L ≫ dualMap (inv b)) (dualPullback φ M ≫ dualMap (inv a))
      (dualPullback χ L ≫ dualMap (inv c)) :=
  isPullbackComp_iff.2 (FurtherNotions.DualComparison.map_dualPullback_dualMap e h.map_comp)

/-- The dual of a line bundle on a stack. -/
def IsLineBundle.dual {L : StackModule π} (hL : L.IsLineBundle) : StackModule π :=
  ofIsPullbackComp (fun y => Scheme.Modules.dual (L.obj y))
    (fun f => dualPullback (π.map f).left _ ≫ dualMap (inv (L.map f)))
    (fun {a b} f => by
      have := (hL.isLocallyFree b).isVectorBundle.isIso_dualPullback (π.map f).left
      have : IsIso (dualMap (inv (L.map f))) :=
        ⟨dualMap (L.map f), by
          rw [show dualMap (inv (L.map f)) ≫ dualMap (L.map f) =
            dualMap (L.map f ≫ inv (L.map f)) from rfl, IsIso.hom_inv_id]; rfl, by
          rw [show dualMap (L.map f) ≫ dualMap (inv (L.map f)) =
            dualMap (inv (L.map f) ≫ L.map f) from rfl, IsIso.inv_hom_id]; rfl⟩
      infer_instance)
    (fun f g e => isPullbackComp_dual (L.isPullbackComp_map f g e))
    fun y => (hL.isLocallyFree y).isVectorBundle.dual.isQuasicoherent

theorem tensor_map_pullbackSec (L M : StackModule π) {a b : Y} (f : a ⟶ b)
    {U : (π.obj b).left.Opens} (l : Γ(L.obj b, U)) (m : Γ(M.obj b, U)) :
    ((L.tensor M).map f).app ((π.map f).left ⁻¹ᵁ U)
        (pullbackSec (π.map f).left _ U (tmul l m)) =
      tmul ((L.map f).app _ (pullbackSec (π.map f).left _ U l))
        ((M.map f).app _ (pullbackSec (π.map f).left _ U m)) :=
  (congrArg ((tensorMap (L.map f) (M.map f)).app ((π.map f).left ⁻¹ᵁ U))
    (tensorPullback_pullbackSec (π.map f).left l m)).trans (tensorMap_app_tmul _ _ _ _)

/-- A map of modules on a stack is natural on pulled back sections. -/
theorem naturality_pullbackSec {L M : StackModule π} (α : L ⟶ M) {a b : Y} (f : a ⟶ b)
    {U : (π.obj b).left.Opens} (x : Γ(L.obj b, U)) :
    (M.map f).app _ (pullbackSec (π.map f).left _ U ((α.app b).app U x)) =
      (α.app a).app _ ((L.map f).app _ (pullbackSec (π.map f).left _ U x)) :=
  (pullback_map_comp_pullbackSec (π.map f).left (α.app b) (M.map f) x).symm.trans
    congr(($(α.naturality f)).app ((π.map f).left ⁻¹ᵁ U) (pullbackSec (π.map f).left _ U x))

/-- An isomorphism of modules on a stack at a point. -/
@[simps]
def isoApp {L M : StackModule π} (α : L ≅ M) (y : Y) : L.obj y ≅ M.obj y where
  hom := α.hom.app y
  inv := α.inv.app y
  hom_inv_id := congr($(α.hom_inv_id).app y)
  inv_hom_id := congr($(α.inv_hom_id).app y)

/-- Isomorphisms of the factors give an isomorphism of tensor products. -/
def tensorIsoOfIso {L L' M M' : StackModule π} (α : L ≅ L') (β : M ≅ M') :
    L.tensor M ≅ L'.tensor M' :=
  isoMk (fun y => Scheme.Modules.tensorMapIso (isoApp α y) (isoApp β y)) fun {a b} f => by
    simp only [tensorMapIso_hom, isoApp_hom]
    refine pullback_tensor_hom_ext fun U l m => ?_
    refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
    refine (congrArg (fun z => ((L'.tensor M').map f).app _ (pullbackSec (π.map f).left _ U z))
      (tensorMap_app_tmul (α.hom.app b) (β.hom.app b) l m)).trans ?_
    refine (tensor_map_pullbackSec L' M' f _ _).trans ?_
    rw [naturality_pullbackSec, naturality_pullbackSec, ← tensorMap_app_tmul]
    exact (congrArg ((tensorMap (α.hom.app a) (β.hom.app a)).app _)
      (tensor_map_pullbackSec L M f l m)).symm

/-- The tensor product is commutative. -/
def tensorComm (L M : StackModule π) : L.tensor M ≅ M.tensor L :=
  isoMk (fun y => tensorSwap (L.obj y) (M.obj y)) fun {a b} f => by
    refine pullback_tensor_hom_ext fun U l m => ?_
    refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
    refine (congrArg (fun z => ((M.tensor L).map f).app _ (pullbackSec (π.map f).left _ U z))
      (tensorSwapHom_tmul l m)).trans ?_
    refine (tensor_map_pullbackSec M L f m l).trans ?_
    rw [← tensorSwapHom_tmul]
    exact (congrArg ((tensorSwapHom (L.obj a) (M.obj a)).app _)
      (tensor_map_pullbackSec L M f l m)).symm

/-- The tensor product of modules with frames is associative. -/
def tensorAssoc {L M N : StackModule π} (hL : ∀ y, HasFrames (L.obj y))
    (hM : ∀ y, HasFrames (M.obj y)) (hN : ∀ y, HasFrames (N.obj y)) :
    (L.tensor M).tensor N ≅ L.tensor (M.tensor N) :=
  isoMk (fun y => tensorAssocOfFrames (hL y) (hM y) (hN y)) fun {a b} f => by
    refine pullback_tensor_hom_ext₃ (hL b) (hM b) (hN b) fun U l m n => ?_
    refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
    refine (congrArg (fun z => ((L.tensor (M.tensor N)).map f).app _
      (pullbackSec (π.map f).left _ U z)) (tensorAssocOfFrames_tmul _ _ _ l m n)).trans ?_
    refine (tensor_map_pullbackSec L (M.tensor N) f l (tmul m n)).trans ?_
    refine (congrArg (tmul _) (tensor_map_pullbackSec M N f m n)).trans ?_
    refine (tensorAssocOfFrames_tmul (hL a) (hM a) (hN a) _ _ _).symm.trans ?_
    refine (congrArg ((tensorAssocOfFrames (hL a) (hM a) (hN a)).hom.app _) ?_)
    exact ((tensor_map_pullbackSec (L.tensor M) N f (tmul l m) n).trans
      (congrArg (tmul · _) (tensor_map_pullbackSec L M f l m))).symm

/-- The structure sheaf is a unit. -/
def unitTensor (L : StackModule π) : (unit π).tensor L ≅ L :=
  isoMk (fun y => tensorUnitIso (L.obj y)) fun {a b} f => by
    refine pullback_tensor_hom_ext fun U r l => ?_
    refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
    refine (congrArg (fun z => (L.map f).app _ (pullbackSec (π.map f).left _ U z))
      (tensorUnitHom_tmul r l)).trans ?_
    refine (congrArg ((L.map f).app _) (pullbackSec_smul _ _ _ _ _)).trans ?_
    rw [Hom.app_smul]
    refine ((congrArg ((tensorUnitHom (L.obj a)).app _) ((tensor_map_pullbackSec (unit π) L f r l)
      |>.trans (congrArg (tmul · _) (unitPullback_pullbackSec (π.map f).left r)))).trans
        (tensorUnitHom_tmul _ _)).symm

/-- A line bundle times its dual is the structure sheaf. -/
def IsLineBundle.tensorDual {L : StackModule π} (hL : L.IsLineBundle) :
    L.tensor hL.dual ≅ unit π :=
  isoMk (fun y => @asIso _ _ _ _ (dualEval (L.obj y))
      (isIso_dualEval (exists_frame_fin (hL.isLocallyFree y))))
    fun {a b} f => by
      refine pullback_tensor_hom_ext fun U l φ => ?_
      refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
      refine (congrArg (fun z => (unitPullback (π.map f).left).app _
        (pullbackSec (π.map f).left _ U z)) (dualEval_app_tmul l φ)).trans ?_
      refine (unitPullback_pullbackSec _ _).trans (Eq.symm ?_)
      refine (congrArg ((dualEval (L.obj a)).app _)
        (tensor_map_pullbackSec L hL.dual f l φ)).trans ?_
      refine (dualEval_app_tmul _ _).trans (Eq.trans ?_ (dualPullback_pullbackSec_apply _ l φ))
      refine congrArg ((show functionals _ _ from (dualPullback (π.map f).left (L.obj b)).app _
        (pullbackSec (π.map f).left _ U φ)).1 ⟨(π.map f).left ⁻¹ᵁ U, le_rfl⟩) ?_
      exact congr(($(IsIso.hom_inv_id (L.map f))).app ((π.map f).left ⁻¹ᵁ U)
        (pullbackSec (π.map f).left _ U l))

/-! ### Classes -/

variable (π) in
/-- Modules on a stack with frames at every point. -/
abbrev Framed : Type _ := { L : StackModule π // ∀ y, HasFrames (L.obj y) }

variable (π) in
/-- Being isomorphic, for modules with frames. -/
def framedSetoid : Setoid (Framed π) where
  r L M := Nonempty (L.1 ≅ M.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩

variable (π) in
/-- The isomorphism classes of modules with frames at every point. -/
def IsoClass : Type _ := Quotient (framedSetoid π)

/-- The class of a module with frames. -/
def IsoClass.mk (L : StackModule π) (hL : ∀ y, HasFrames (L.obj y)) : IsoClass π :=
  Quotient.mk _ ⟨L, hL⟩

/-- Two classes are equal exactly when the modules are isomorphic. -/
theorem mk_eq_mk_iff {L M : StackModule π} {hL : ∀ y, HasFrames (L.obj y)}
    {hM : ∀ y, HasFrames (M.obj y)} : IsoClass.mk L hL = IsoClass.mk M hM ↔ Nonempty (L ≅ M) :=
  Quotient.eq

/-- The tensor product on classes. -/
instance : Mul (IsoClass π) :=
  ⟨Quotient.lift₂
    (fun L M => IsoClass.mk (L.1.tensor M.1) fun y => (L.2 y).tensorObj (M.2 y))
    fun _ _ _ _ ⟨e⟩ ⟨e'⟩ => mk_eq_mk_iff.2 ⟨tensorIsoOfIso e e'⟩⟩

/-- The class of the structure sheaf. -/
instance : One (IsoClass π) :=
  ⟨IsoClass.mk (unit π) fun _ => hasFrames_structureModule _⟩

/-- Classes multiply by the tensor product. -/
theorem mk_mul_mk {L M : StackModule π} (hL : ∀ y, HasFrames (L.obj y))
    (hM : ∀ y, HasFrames (M.obj y)) :
    IsoClass.mk L hL * IsoClass.mk M hM =
      IsoClass.mk (L.tensor M) fun y => (hL y).tensorObj (hM y) :=
  rfl

/-- The isomorphism classes form a commutative monoid. -/
instance : CommMonoid (IsoClass π) where
  mul_assoc := by
    rintro ⟨L⟩ ⟨M⟩ ⟨N⟩
    exact mk_eq_mk_iff.2 ⟨tensorAssoc L.2 M.2 N.2⟩
  one_mul := by
    rintro ⟨L⟩
    exact mk_eq_mk_iff.2 ⟨unitTensor L.1⟩
  mul_one := by
    rintro ⟨L⟩
    exact mk_eq_mk_iff.2 ⟨tensorComm L.1 (unit π) ≪≫ unitTensor L.1⟩
  mul_comm := by
    rintro ⟨L⟩ ⟨M⟩
    exact mk_eq_mk_iff.2 ⟨tensorComm L.1 M.1⟩

/-- A line bundle gives a unit, with inverse its dual. -/
theorem isUnit_mk {L : StackModule π} (hL : L.IsLineBundle) (h : ∀ y, HasFrames (L.obj y)) :
    IsUnit (IsoClass.mk L h) := by
  refine isUnit_iff_exists_inv.2 ⟨IsoClass.mk hL.dual fun y => (h y).dual, ?_⟩
  exact mk_eq_mk_iff.2 ⟨hL.tensorDual⟩

/-- A line bundle has frames. -/
theorem IsLineBundle.hasFrames {L : StackModule π} (hL : L.IsLineBundle) (y : Y) :
    HasFrames (L.obj y) := fun x => by
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin (hL.isLocallyFree y) x
  exact ⟨U, hx, 1, e, he⟩

/-- The class of a line bundle, in the group of units. -/
def IsLineBundle.class {L : StackModule π} (hL : L.IsLineBundle) : (IsoClass π)ˣ :=
  (isUnit_mk hL hL.hasFrames).unit

/-- Line bundles have the same class exactly when they are isomorphic. -/
theorem IsLineBundle.class_eq_iff {L M : StackModule π} (hL : L.IsLineBundle)
    (hM : M.IsLineBundle) : hL.class = hM.class ↔ Nonempty (L ≅ M) :=
  Units.ext_iff.trans mk_eq_mk_iff

/-- An isomorphism with a tensor product multiplies classes. -/
theorem IsLineBundle.class_eq_mul {L M N : StackModule π} (hL : L.IsLineBundle)
    (hM : M.IsLineBundle) (hN : N.IsLineBundle) (e : L ≅ M.tensor N) :
    hL.class = hM.class * hN.class :=
  Units.ext (mk_eq_mk_iff.2 ⟨e⟩)

end StackModule

end AlgebraicGeometry
