import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafVolume

/-!
# The volume form and pullback

The trivialisation of `det (E ⊕ E^∨)` by the volume form commutes with pullback: if a map
`c : P ⟶ g_* P'` respects the pairings, then the volume map of `P` pulled back is the volume map
of `P'` after the comparison of determinants.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace PresheafOfModules

variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

local instance exteriorSectionsCommRing (U : Cᵒᵖ) :
    CommRing ((R ⋙ forget₂ _ RingCat).obj U) :=
  inferInstanceAs (CommRing (R.obj U))

/-- Two maps out of an exterior power agree if they agree on wedges. -/
theorem exteriorPower_hom_ext {M Q : PresheafOfModules.{u} (R ⋙ forget₂ _ _)} {n : ℕ}
    {φ ψ : M.exteriorPower n ⟶ Q}
    (h : ∀ (U : Cᵒᵖ) (m : Fin n → M.obj U),
      φ.app U (_root_.exteriorPower.ιMulti _ n m) = ψ.app U (_root_.exteriorPower.ιMulti _ n m)) :
    φ = ψ :=
  hom_ext fun U => ModuleCat.exteriorPower.hom_ext (M := M.obj U)
    (ModuleCat.AlternatingMap.ext fun m => h U m)

end PresheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

/-- The sections of the structure presheaf, read through `forget₂`, form a commutative ring. -/
local instance forgetSectionsCommRing {C : Type u} [Category.{u} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{u}} (U : Cᵒᵖ) :
    CommRing ((R ⋙ forget₂ _ RingCat).obj U) :=
  inferInstanceAs (CommRing (R.obj U))

variable {X Y : Scheme.{u}}

/-- The sections of the structure sheaf of rings form a commutative ring. -/
local instance ringCatSheafSectionsCommRing {Z : Scheme.{u}} (U : (Opens Z)ᵒᵖ) :
    CommRing (Z.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (CommRing Γ(Z, U.unop))

/-- Two maps out of a determinant agree if they agree on wedges of sections. -/
theorem det_hom_ext {M Q : X.Modules} {r : ℕ} {φ ψ : det M r ⟶ Q}
    (h : ∀ (U : X.Opens) (m : Fin r → Γ(M, U)),
      φ.app U (wedge (exteriorPower.ιMulti Γ(X, U) r m)) =
        ψ.app U (wedge (exteriorPower.ιMulti Γ(X, U) r m))) : φ = ψ := by
  refine (_root_.PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).injective ?_
  exact _root_.PresheafOfModules.exteriorPower_hom_ext (R := X.presheaf) fun U m => h U.unop m

/-- A map out of a determinant given on wedges takes those values. -/
theorem sheafifyLift_wedge {M Q : X.Modules} {r : ℕ}
    (φ : _root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val r ⟶ Q.val)
    (U : X.Opens) (x : ⋀[Γ(X, U)]^r Γ(M, U)) :
    (sheafifyLift φ).app U (wedge x) = φ.app (op U) x :=
  congrArg (fun ψ : _root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val r ⟶ Q.val =>
    ψ.app (op U) x)
    (Equiv.apply_symm_apply
      (_root_.PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)) φ)

/-- The map of determinants on wedges. -/
theorem detMap_wedge {M N : X.Modules} (φ : M ⟶ N) {r : ℕ} (U : X.Opens) (m : Fin r → Γ(M, U)) :
    (detMap φ r).app U (wedge (exteriorPower.ιMulti Γ(X, U) r m)) =
      wedge (exteriorPower.ιMulti Γ(X, U) r fun j => φ.app U (m j)) := by
  have h := (_root_.PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).homEquiv_naturality_left
      (_root_.PresheafOfModules.exteriorPowerMap (R := X.presheaf) φ.val r) (𝟙 _)
  rw [Category.comp_id] at h
  refine (congrArg (fun ψ => ψ.app (op U) (exteriorPower.ιMulti Γ(X, U) r m)) h).trans ?_
  exact congrArg wedge (ModuleCat.exteriorPower.map_mk (φ.val.app (op U)) m)

variable (g : X ⟶ Y) {E P : Y.Modules} {E' P' : X.Modules} (r : ℕ)
  (pair : ∀ U : Y.Opens, Γ(P, U) →ₗ[Γ(Y, U)] Γ(E, U) × Module.Dual Γ(Y, U) Γ(E, U))
  (hpair : ∀ (U V : Y.Opens) (i : V ⟶ U) (x y : Γ(P, U)),
    (pair V (P.presheaf.map i.op x)).2 (pair V (P.presheaf.map i.op y)).1 =
      Y.presheaf.map i.op ((pair U x).2 (pair U y).1))
  (pair' : ∀ U : X.Opens, Γ(P', U) →ₗ[Γ(X, U)] Γ(E', U) × Module.Dual Γ(X, U) Γ(E', U))
  (hpair' : ∀ (U V : X.Opens) (i : V ⟶ U) (x y : Γ(P', U)),
    (pair' V (P'.presheaf.map i.op x)).2 (pair' V (P'.presheaf.map i.op y)).1 =
      X.presheaf.map i.op ((pair' U x).2 (pair' U y).1))
  (c : P ⟶ (pushforward g).obj P')
  (hc : ∀ (U : Y.Opens) (x y : Γ(P, U)),
    (pair' (g ⁻¹ᵁ U) (c.app U x)).2 (pair' (g ⁻¹ᵁ U) (c.app U y)).1 =
      g.app U ((pair U x).2 (pair U y).1))

include hc in
/-- The volume map commutes with pullback. -/
theorem exteriorPowerToUnit_pullback :
    (pullback g).map (exteriorPowerToUnit E P r pair hpair) ≫ unitPullback g =
      detPullback g P (r + r) ≫
        detMap (((pullbackPushforwardAdjunction g).homEquiv _ _).symm c) (r + r) ≫
          exteriorPowerToUnit E' P' r pair' hpair' := by
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  refine (Adjunction.homEquiv_naturality_left _ _ _).trans
    (Eq.trans ?_ (Adjunction.homEquiv_naturality_right _ _ _).symm)
  refine Eq.trans ?_ (congrArg
    (· ≫ (pushforward g).map (detMap (((pullbackPushforwardAdjunction g).homEquiv _ _).symm c)
      (r + r) ≫ exteriorPowerToUnit E' P' r pair' hpair'))
    (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction g).homEquiv _ _) _).symm)
  refine det_hom_ext fun U m => ?_
  have hunit : ∀ a : Γ(Y, U), ((pullbackPushforwardAdjunction g).homEquiv _ _
      (unitPullback g)).app U a = g.app U a := fun a =>
    congrArg (fun φ : structureModule Y ⟶ _ => φ.app U a)
      (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction g).homEquiv _ _) _)
  have hvol : ∀ {Z : Scheme.{u}} (E P : Z.Modules)
      (pair : ∀ U : Z.Opens, Γ(P, U) →ₗ[Γ(Z, U)] Γ(E, U) × Module.Dual Γ(Z, U) Γ(E, U))
      (hpair : ∀ (U V : Z.Opens) (i : V ⟶ U) (x y : Γ(P, U)),
        (pair V (P.presheaf.map i.op x)).2 (pair V (P.presheaf.map i.op y)).1 =
          Z.presheaf.map i.op ((pair U x).2 (pair U y).1))
      (U : Z.Opens) (m : Fin (r + r) → Γ(P, U)),
      (exteriorPowerToUnit E P r pair hpair).app U
          (wedge (exteriorPower.ιMulti Γ(Z, U) (r + r) m)) =
        ClassicalLanglands.SquareRoot.symplecticVolume Γ(Z, U) Γ(E, U) r fun j => pair U (m j) :=
    fun E P pair hpair U m =>
      (sheafifyLift_wedge (volumeHom E P r pair hpair) U _).trans
        (ModuleCat.exteriorPower.desc_mk _ _)
  refine (congrArg _ (hvol E P pair hpair U m)).trans ((hunit _).trans ?_)
  refine Eq.trans ?_ (congrArg (fun z => (exteriorPowerToUnit E' P' r pair' hpair').app (g ⁻¹ᵁ U)
    ((detMap (((pullbackPushforwardAdjunction g).homEquiv _ _).symm c) (r + r)).app (g ⁻¹ᵁ U) z))
    (sheafifyLift_wedge _ U (exteriorPower.ιMulti Γ(Y, U) (r + r) m))).symm
  refine Eq.trans ?_ (congrArg _ (congrArg _ (ModuleCat.exteriorPower.desc_mk _ m))).symm
  refine Eq.trans ?_ (congrArg _ (detMap_wedge _ (g ⁻¹ᵁ U) _)).symm
  refine Eq.trans ?_ (hvol E' P' pair' hpair' (g ⁻¹ᵁ U) _).symm
  simp only [ClassicalLanglands.SquareRoot.symplecticVolume_apply, map_sum, Units.smul_def,
    map_zsmul, map_prod, ← hc]
  have hadj : ∀ x : Γ(P, U), (((pullbackPushforwardAdjunction g).homEquiv _ _).symm c).app
      (g ⁻¹ᵁ U) (pullbackSec g P U x) = c.app U x := fun x =>
    congrArg (fun φ : P ⟶ (pushforward g).obj P' => φ.app U x)
      (((pullbackPushforwardAdjunction g).homEquiv_unit _ _ _).symm.trans
        (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction g).homEquiv _ _) c))
  simp only [hadj]
  rfl

end AlgebraicGeometry.Scheme.Modules
