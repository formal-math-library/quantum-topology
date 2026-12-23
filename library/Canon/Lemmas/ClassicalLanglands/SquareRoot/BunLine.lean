/-
The bundle of the trivial line of a family of torsors.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TensorTrivialPullback
import Canon.Lemmas.Comodule.TrivialInvariant

/-!
# The bundle of the trivial line of a family of torsors

The constant section trivialises the bundle of the trivial line, naturally in the family of torsors,
and so the twists of this bundle by bundles on the curve are bundles from the curve.

## Main definitions

* `ClassicalLanglands.Bun.lineTrivialisation`, `fromCurveStructureIso`, `twistUnitIso`,
  `lineTwistIso`, `lineUnitIso`.

## Main results

* `ClassicalLanglands.Bun.tensorTwistIso_natural`: the bundle of a representation, twisted by a line
  bundle on the curve, is the tensor product with the twist of the trivial line.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DetCohomology TensorProduct

namespace ClassicalLanglands.Bun

open Scheme.Modules (tensorPullback tensorMap unitPullback structureModule)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}
  {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

variable (k H) in
/-- The trivial one-dimensional representation. -/
abbrev trivialLineRep : FDComod.{u, u} k H := FDComod.trivialRep (k := k) H k

/-- The constant section `1` of the bundle of the trivial line, for a family. -/
def lineSection (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    structureModule (Total C.hom a.base) ⟶ a.torsor.associatedBundle (trivialLineRep k H) :=
  SquareRoot.constHom (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
    a.torsor.schemeAct_proj (V := trivialLineRep k H) (fun _ => rfl) (1 : k)

/-- The constant section `1` trivialises the bundle of the trivial line. -/
theorem isIso_lineSection (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    IsIso (lineSection a) := by
  let e : Module.Basis (Fin 1) k (trivialLineRep k H) := Module.Basis.singleton (Fin 1) k
  have htriv : ∀ v : (trivialLineRep k H), (trivialLineRep k H).coact v = v ⊗ₜ[k] (1 : H) :=
    fun _ => rfl
  have hfix := (isTorsorAction a).existsUnique_toTotal
  have he : e 0 = (1 : k) := Module.Basis.singleton_apply (Fin 1) k 0
  have h₁ := SquareRoot.constHom_coordHom (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
    a.torsor.schemeAct_proj htriv e hfix 0 0
  have h₂ := SquareRoot.sum_coordHom_constHom (C ⊗ a.base).hom a.torsor.proj.left
    a.torsor.schemeAct a.torsor.schemeAct_proj htriv e hfix
  rw [if_pos rfl, he] at h₁
  rw [Fin.sum_univ_one, he] at h₂
  exact ⟨_, h₁, h₂⟩

/-- The constant section `1` commutes with the comparison maps of families. -/
theorem lineSection_natural (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (lineSection b) ≫
        associatedBundleMap (trivialLineRep k H) φ =
      unitPullback (totalMap C.hom φ.base) ≫ lineSection a := by
  let c := ((Scheme.Modules.pullbackPushforwardAdjunction (C ◁ φ.base).left).homEquiv _ _).symm
      ((associatedBundleComparison (C ⊗ b.base).hom (C ⊗ a.base).hom b.torsor.proj.left
        a.torsor.proj.left b.torsor.schemeAct b.torsor.schemeAct_proj a.torsor.schemeAct
        a.torsor.schemeAct_proj (C ◁ φ.base).left (Over.w _) φ.map.hom.left
        (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)).app
          (trivialLineRep k H))
  have key : ∀ {q : (C ⊗ a.base).left ⟶ (C ⊗ b.base).left} (e : (C ◁ φ.base).left = q),
      (Scheme.Modules.pullback q).map (lineSection b) ≫
          (Scheme.Modules.pullbackCongr e).inv.app _ ≫ c =
        unitPullback q ≫ lineSection a := by
    rintro q rfl
    simp -implicitDefEqProofs only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv,
      NatTrans.id_app]
    erw [Category.id_comp]
    exact SquareRoot.constHom_comparison (C ⊗ b.base).hom b.torsor.proj.left b.torsor.schemeAct
      b.torsor.schemeAct_proj _ (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
      a.torsor.schemeAct_proj (C ◁ φ.base).left (Over.w _) φ.map.hom.left
      (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ) _
  exact key (whiskerLeft_left_eq_totalMap φ.base)

/-- The bundle of the trivial line is trivial. -/
def lineTrivialisation (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    a.torsor.associatedBundle (trivialLineRep k H) ≅ structureModule (Total C.hom a.base) :=
  haveI := isIso_lineSection a
  (asIso (lineSection a)).symm

/-- The trivialisation of the trivial line commutes with the comparison maps of families. -/
theorem lineTrivialisation_natural (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (lineTrivialisation b).hom ≫
        unitPullback (totalMap C.hom φ.base) =
      associatedBundleMap (trivialLineRep k H) φ ≫ (lineTrivialisation a).hom := by
  rw [← cancel_epi ((Scheme.Modules.pullback (totalMap C.hom φ.base)).map
    (lineTrivialisation b).inv), ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  refine Eq.trans ?_ ((congrArg (· ≫ (lineTrivialisation a).hom)
    (lineSection_natural φ).symm).trans (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).trans ((congrArg (unitPullback _ ≫ ·)
    (lineTrivialisation a).inv_hom_id).trans (Category.comp_id _))).symm

variable (C) in
/-- The structure sheaf of the curve pulls back to that of `C × S`. -/
def fromCurveStructureIso (S : Over (Spec (CommRingCat.of k))) :
    (Scheme.Modules.pullback (X := Total C.hom S) (pullback.fst C.hom S.hom)).obj
        (structureModule C.left) ≅ structureModule (Total C.hom S) :=
  @asIso _ _ _ _ (unitPullback (pullback.fst C.hom S.hom))
    (Scheme.Modules.isIso_unitPullback _)

/-- The identification of structure sheaves commutes with base change. -/
theorem fromCurveStructureIso_natural {S S' : Over (Spec (CommRingCat.of k))} (φ : S' ⟶ S) :
    (Scheme.Modules.pullback (totalMap C.hom φ)).map (fromCurveStructureIso C S).hom ≫
        unitPullback (totalMap C.hom φ) =
      (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ) _).hom ≫
        (fromCurveStructureIso C S').hom :=
  Scheme.Modules.unitPullback_comp _ _ (totalMap_fst φ)

/-- The twist by the structure sheaf does not change the bundle. -/
def twistUnitIso (W : FDComod.{u, u} k H)
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    twistedBundle W (structureModule C.left) a ≅ a.torsor.associatedBundle W :=
  Scheme.Modules.tensorTrivRightIso _ (fromCurveStructureIso C a.base)

/-- Dropping the twist by the structure sheaf commutes with the comparison maps of families. -/
theorem twistUnitIso_natural (W : FDComod.{u, u} k H) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (twistUnitIso W b).hom ≫
        associatedBundleMap W φ =
      twistedBundleComparison W (structureModule C.left) φ ≫ (twistUnitIso W a).hom := by
  rw [twistedBundleComparison_eq]
  exact (Scheme.Modules.map_tensorTrivRightIso _ _ _ _ _
    (fromCurveStructureIso_natural φ.base)).trans (Category.assoc _ _ _).symm

/-- The twist of the trivial line is the line bundle from the curve. -/
def lineTwistIso (θ : C.left.Modules)
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    twistedBundle (trivialLineRep k H) θ a ≅
      (Scheme.Modules.pullback (X := Total C.hom a.base) (pullback.fst C.hom a.base.hom)).obj θ :=
  Scheme.Modules.tensorTrivLeftIso (lineTrivialisation a) _

/-- Dropping the trivial line commutes with the comparison maps of families. -/
theorem lineTwistIso_natural (θ : C.left.Modules) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (lineTwistIso θ b).hom ≫
        (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ.base) θ).hom =
      twistedBundleComparison (trivialLineRep k H) θ φ ≫ (lineTwistIso θ a).hom := by
  rw [twistedBundleComparison_eq]
  exact (Scheme.Modules.map_tensorTrivLeftIso _ _ _ _ _
    (lineTrivialisation_natural φ)).trans (Category.assoc _ _ _).symm

/-- The twist of the trivial line by the structure sheaf is trivial. -/
def lineUnitIso (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    structureModule (Total C.hom a.base) ≅
      twistedBundle (trivialLineRep k H) (structureModule C.left) a :=
  (twistUnitIso (trivialLineRep k H) a ≪≫ lineTrivialisation a).symm

/-- The trivialisation of the twisted trivial line commutes with the comparison maps of
families. -/
theorem lineUnitIso_natural (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (lineUnitIso b).hom ≫
        twistedBundleComparison (trivialLineRep k H) (structureModule C.left) φ =
      unitPullback (totalMap C.hom φ.base) ≫ (lineUnitIso a).hom := by
  have h : twistedBundleComparison (trivialLineRep k H) (structureModule C.left) φ ≫
      (twistUnitIso (trivialLineRep k H) a ≪≫ lineTrivialisation a).hom =
        (Scheme.Modules.pullback (totalMap C.hom φ.base)).map
            (twistUnitIso (trivialLineRep k H) b ≪≫ lineTrivialisation b).hom ≫
          unitPullback (totalMap C.hom φ.base) := by
    rw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Category.assoc,
      lineTrivialisation_natural, ← Category.assoc, ← Category.assoc, twistUnitIso_natural]
  show (Scheme.Modules.pullback _).map (twistUnitIso (trivialLineRep k H) b ≪≫
      lineTrivialisation b).inv ≫ _ =
    _ ≫ (twistUnitIso (trivialLineRep k H) a ≪≫ lineTrivialisation a).inv
  rw [Iso.eq_comp_inv, Category.assoc, h, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The bundle of a tensor product with a line from the curve, compatibly with the comparisons. -/
theorem tensorTwistIso_natural (W : FDComod.{u, u} k H) (θ : C.left.Modules) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map
          (Scheme.Modules.tensorMapIso (twistUnitIso W b) (lineTwistIso θ b)).hom ≫
        twistedBundleComparison W θ φ =
      tensorPullback (totalMap C.hom φ.base) _ _ ≫
        tensorMap (twistedBundleComparison W (structureModule C.left) φ)
            (twistedBundleComparison (trivialLineRep k H) θ φ) ≫
          (Scheme.Modules.tensorMapIso (twistUnitIso W a) (lineTwistIso θ a)).hom := by
  rw [Scheme.Modules.tensorMapIso_hom, Scheme.Modules.tensorMapIso_hom,
    twistedBundleComparison_eq W θ φ, ← Scheme.Modules.tensorMap_comp, ← twistUnitIso_natural,
    ← lineTwistIso_natural, Scheme.Modules.tensorMap_comp]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Scheme.Modules.tensorPullback_natural _ _ _)).trans
      (Category.assoc _ _ _))

end ClassicalLanglands.Bun
