import Canon.DerivedGeometry.DModules
import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.Lemmas.ClassicalLanglands.KFlatUnit
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# D-modules on the base

On `Spec k` over itself the differential operators are the functions: an operator is linear over
`k`, hence over every localisation of `k`, so it is multiplication by its value at `1`.  So every
sheaf of modules on `Spec k` carries an action of differential operators, and this gives
D-modules with prescribed underlying sheaves.

## Main results

* `DerivedGeometry.BaseDModule.mulOn_bijective`
* `DerivedGeometry.BaseDModule.withAction`, `DerivedGeometry.BaseDModule.forgetWithActionIso`
-/

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section

namespace DerivedGeometry.BaseDModule

variable (k : Type u) [CommRing k]

attribute [local instance] sectionsAlgebra

/-- `Spec k` as a scheme over itself. -/
abbrev base : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- A constant is the restriction of the global function that it is. -/
theorem algebraMap_eq (V : (base k).left.Opens) (c : k) :
    algebraMap k Γ((base k).left, V) c =
      restrictSections (base k) le_top
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) := by
  change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (𝟙 (Spec (CommRingCat.of k)) : _ ⟶ _).appLE ⊤ V _).hom c = _
  simp [Scheme.Hom.appLE, restrictSections]

/-- Differential operators on the base are multiplications by functions. -/
theorem mulOn_bijective (U : (base k).left.Opens) : Function.Bijective (mulOn (base k) U) := by
  refine ⟨fun a b h => ?_, fun P => ⟨P.1 ⟨U, le_rfl⟩ 1, ?_⟩⟩
  · have h' : restrictSections (base k) le_rfl a * 1 = restrictSections (base k) le_rfl b * 1 :=
      congrArg (fun P : differentialOperatorsOn (base k) U => P.1 ⟨U, le_rfl⟩ 1) h
    rwa [mul_one, mul_one, restrictSections_self, restrictSections_self] at h'
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
  have h1 : restrictSections (base k) V.2 (P.1 ⟨U, le_rfl⟩ 1) = P.1 V 1 := by
    rw [P.2.1 ⟨U, le_rfl⟩ V V.2 1, map_one]
  change restrictSections (base k) V.2 (P.1 ⟨U, le_rfl⟩ 1) * s = P.1 V s
  rw [h1]
  let ι := {f : Γ((base k).left, ⊤) // (base k).left.basicOpen f ≤ V.1}
  refine (base k).left.sheaf.eq_of_locally_eq' (fun f : ι => (base k).left.basicOpen f.1) V.1
    (fun f => homOfLE f.2) (fun x hx => ?_) _ _ fun f => ?_
  · obtain ⟨f, hf, hxf⟩ := (isAffineOpen_top (Spec (CommRingCat.of k))).exists_basicOpen_le
      ⟨x, hx⟩ (show x ∈ (⊤ : (Spec (CommRingCat.of k)).Opens) from trivial)
    exact Opens.mem_iSup.2 ⟨⟨f, hf⟩, hxf⟩
  change restrictSections (base k) f.2 (P.1 V 1 * s) = restrictSections (base k) f.2 (P.1 V s)
  let W : {W : (base k).left.Opens // W ≤ U} := ⟨(base k).left.basicOpen f.1, f.2.trans V.2⟩
  rw [map_mul, P.2.1 V W f.2 1, P.2.1 V W f.2 s, map_one]
  generalize restrictSections (base k) f.2 s = t
  have : IsLocalization (Submonoid.powers f.1)
      Γ((base k).left, (base k).left.basicOpen f.1) :=
    (isAffineOpen_top (Spec (CommRingCat.of k))).isLocalization_basicOpen f.1
  obtain ⟨⟨c, _, n, rfl⟩, hc⟩ := IsLocalization.surj (Submonoid.powers f.1) t
  obtain ⟨c, rfl⟩ : ∃ c' : k, (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c' = c :=
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom c, by simp⟩
  obtain ⟨d, hd⟩ : ∃ d : k, (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom d = f.1 ^ n :=
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom (f.1 ^ n), by simp⟩
  have hu : IsUnit (algebraMap k Γ((base k).left, W.1) d) := by
    rw [algebraMap_eq, hd, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Γ((base k).left, W.1)) f.1).pow n
  have hc' : t * algebraMap k Γ((base k).left, W.1) d = algebraMap k Γ((base k).left, W.1) c := by
    rw [algebraMap_eq, algebraMap_eq, hd]
    exact hc
  have hR : P.1 W (algebraMap k Γ((base k).left, W.1) c) =
      algebraMap k Γ((base k).left, W.1) c * P.1 W 1 := by
    rw [← Algebra.smul_def, ← map_smul, Algebra.smul_def, mul_one]
  refine hu.mul_left_inj.1 ?_
  have hL : P.1 W t * algebraMap k Γ((base k).left, W.1) d =
      P.1 W (algebraMap k Γ((base k).left, W.1) c) := by
    rw [← hc', mul_comm (P.1 W t), mul_comm t, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  rw [hL, hR, mul_assoc, hc', mul_comm]

/-- Functions on the base are all its differential operators, as sheaves of rings. -/
instance isIso_structureToDifferentialOperatorSheaf :
    IsIso (structureToDifferentialOperatorSheaf (base k)) := by
  have : ∀ U, IsIso ((structureToDifferentialOperatorSheaf (base k)).hom.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).2 (mulOn_bijective k U.unop)
  have : IsIso (structureToDifferentialOperatorSheaf (base k)).hom := NatIso.isIso_of_isIso_app _
  have : IsIso ((sheafToPresheaf _ _).map (structureToDifferentialOperatorSheaf (base k))) := this
  exact (fullyFaithfulSheafToPresheaf _ _).isIso_of_isIso_map _

/-- An operator on the base read as the function by which it multiplies. -/
def toFunctions : differentialOperatorSheaf (base k) ⟶ (base k).left.ringCatSheaf :=
  @inv _ _ _ _ (structureToDifferentialOperatorSheaf (base k))
    (isIso_structureToDifferentialOperatorSheaf k)

/-- A sheaf of modules on the base with its only action of differential operators. -/
def withAction : (base k).left.Modules ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (base k)) :=
  SheafOfModules.restrictScalars (toFunctions k)

instance additive_withAction : (withAction k).Additive :=
  SheafOfModules.instAdditiveRestrictScalars _

/-- Forgetting the action gives the sheaf back. -/
def forgetWithActionIso (N : (base k).left.Modules) :
    (forgetAction (base k)).obj ((withAction k).obj N) ≅ N :=
  have h : ∀ (U : (base k).left.Opensᵒᵖ) (a : (base k).left.ringCatSheaf.obj.obj U),
      (toFunctions k).hom.app U
        ((structureToDifferentialOperatorSheaf (base k)).hom.app U a) = a := fun U a =>
    ConcreteCategory.congr_hom (congr_arg (fun g => g.hom.app U)
      (@IsIso.hom_inv_id _ _ _ _ (structureToDifferentialOperatorSheaf (base k))
        (isIso_structureToDifferentialOperatorSheaf k))) a
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.id Γ(N, U.unop)) }
        fun U a s => by exact congrArg (fun b : (base k).left.ringCatSheaf.obj.obj U =>
          b • (show N.val.obj U from s)) (h U a)
      inv := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.id Γ(N, U.unop)) }
        fun U a s => by exact congrArg (fun b : (base k).left.ringCatSheaf.obj.obj U =>
          b • (show N.val.obj U from s)) (h U a).symm }

instance additive_forgetAction (X : Over (Spec (CommRingCat.of k))) : (forgetAction X).Additive :=
  SheafOfModules.instAdditiveRestrictScalars _

/-- A complex in one degree, with the action, has the complex as underlying complex. -/
def forgetSingleWithActionIso (N : (base k).left.Modules) (m : ℤ) :
    ((forgetAction (base k)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) m).obj ((withAction k).obj N)) ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) m).obj N :=
  (HomologicalComplex.singleMapHomologicalComplex (forgetAction (base k)) (ComplexShape.up ℤ) m).app
      ((withAction k).obj N) ≪≫
    (HomologicalComplex.single _ (ComplexShape.up ℤ) m).mapIso (forgetWithActionIso k N)

end DerivedGeometry.BaseDModule

namespace AlgebraicGeometry.Scheme

/-- Being a K-flat complex of quasi-coherent sheaves is invariant under isomorphism. -/
theorem isKFlatQuasicoherent_of_iso {X : Scheme.{u}} {K L : CochainComplex X.Modules ℤ}
    (e : K ≅ L) (h : isKFlatQuasicoherent X K) : isKFlatQuasicoherent X L :=
  ⟨fun n => (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((HomologicalComplex.eval _ _ n).mapIso e) (h.1 n),
    fun U hU => (h.2 U hU).of_iso
      (((Modules.toPresheafOfModules X ⋙
        PresheafOfModules.evaluation _ (op U)).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e)⟩

end AlgebraicGeometry.Scheme

end
