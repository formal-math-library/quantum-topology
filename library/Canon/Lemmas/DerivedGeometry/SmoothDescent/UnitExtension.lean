import Canon.Lemmas.DerivedGeometry.SmoothDescent.SemilinearLift

/-!
# Extensions of rings as modules over themselves

The extension of a ring `R`, as a module over itself, along `R → S` is `S`.  So the extensions of
two rings to a third are identified up to a unit.

## Main definitions and results

* `DerivedGeometry.extendUnitIso f`: the isomorphism with `S`, with `1 ⊗ 1 ↦ 1`.
* `DerivedGeometry.unitIso f f' c`: the isomorphism of two extensions that multiplies by the unit
  `c`, with `unitIso_extendOne`, `unitIso_comp` and `map_comp_unitIso_iff`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry

variable {R R' S : Type u} [CommRing R] [CommRing R'] [CommRing S] (f : R →+* S)

/-- The element `1 ⊗ 1` of the extension of a ring. -/
abbrev extendOne : (ModuleCat.extendScalars f).obj (ModuleCat.of R R) :=
  ModuleCat.oneTmul f (ModuleCat.of R R) (1 : R)

theorem oneTmul_eq_smul (r : R) : ModuleCat.oneTmul f (ModuleCat.of R R) r = f r • extendOne f := by
  refine Eq.trans ?_ ((ModuleCat.oneTmul f (ModuleCat.of R R)).map_smulₛₗ r (1 : R))
  rw [smul_eq_mul, mul_one]

variable {f} in
/-- Linear maps out of the extension of a ring agree when they agree on `1 ⊗ 1`. -/
theorem extendOne_hom_ext {N : ModuleCat.{u} S}
    {ψ ψ' : (ModuleCat.extendScalars f).obj (ModuleCat.of R R) ⟶ N}
    (h : ψ (extendOne f) = ψ' (extendOne f)) : ψ = ψ' :=
  ModuleCat.hom_ext ((ModuleCat.isSemilinearBaseChange_oneTmul f (ModuleCat.of R R)).hom_ext
    fun r => by rw [oneTmul_eq_smul, map_smul, map_smul]; exact congrArg (f r • ·) h)

/-- The map `S ⊗ R ⟶ S` with `1 ⊗ 1 ↦ 1`. -/
def extendUnitHom :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R R) ⟶ ModuleCat.of S S :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
    (ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f).obj (ModuleCat.of S S))
      (LinearMap.toSpanSingleton R ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)) (1 : S)))

/-- It sends `1 ⊗ r` to `f r`. -/
theorem extendUnitHom_oneTmul (r : R) :
    extendUnitHom f (ModuleCat.oneTmul f (ModuleCat.of R R) r) = f r :=
  ((ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (extendUnitHom f) r).symm.trans
    (congrArg (fun φ : ModuleCat.of R R ⟶
      (ModuleCat.restrictScalars f).obj (ModuleCat.of S S) => φ r)
        (Equiv.apply_symm_apply _ _))).trans (mul_one (f r))

theorem extendUnitHom_smul_extendOne (a : S) : extendUnitHom f (a • extendOne f) = a := by
  rw [map_smul, extendUnitHom_oneTmul, map_one]
  exact mul_one a

/-- The extension of a ring as a module over itself is the ring extended to. -/
def extendUnitIso :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R R) ≅ ModuleCat.of S S where
  hom := extendUnitHom f
  inv := ModuleCat.ofHom (Y := (ModuleCat.extendScalars f).obj (ModuleCat.of R R))
    (LinearMap.toSpanSingleton S ((ModuleCat.extendScalars f).obj (ModuleCat.of R R)) (extendOne f))
  hom_inv_id := extendOne_hom_ext ((congrArg (LinearMap.toSpanSingleton S
    ((ModuleCat.extendScalars f).obj (ModuleCat.of R R)) (extendOne f))
      ((extendUnitHom_oneTmul f 1).trans (map_one f))).trans (one_smul S _))
  inv_hom_id := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact (congrArg (extendUnitHom f) (one_smul S _)).trans
      ((extendUnitHom_oneTmul f 1).trans (map_one f))

/-- The extensions of two rings to a third, identified up to a unit. -/
def unitIso (f' : R' →+* S) (c : Sˣ) : (ModuleCat.extendScalars f).obj (ModuleCat.of R R) ≅
    (ModuleCat.extendScalars f').obj (ModuleCat.of R' R') :=
  extendUnitIso f ≪≫ (LinearEquiv.smulOfUnit (R := S) (M := S) c).toModuleIso ≪≫
    (extendUnitIso f').symm

/-- On `1 ⊗ 1` it is multiplication by the unit. -/
theorem unitIso_extendOne (f' : R' →+* S) (c : Sˣ) :
    (unitIso f f' c).hom (extendOne f) = (c : S) • extendOne f' := by
  have h : (LinearEquiv.smulOfUnit (R := S) (M := S) c).toModuleIso.hom
      ((extendUnitIso f).hom (extendOne f)) = (c : S) :=
    (congrArg (fun a : S => (c : S) * a) ((extendUnitHom_oneTmul f 1).trans (map_one f))).trans
      (mul_one _)
  exact congrArg (extendUnitIso f').inv h

variable {f} {f' : R' →+* S}

/-- A map of rings up to units commutes with two identifications when the elements correspond. -/
theorem map_comp_unitIso_iff {t : ModuleCat.of R R ⟶ ModuleCat.of R R}
    {t' : ModuleCat.of R' R' ⟶ ModuleCat.of R' R'} {c c' : Sˣ} :
    (ModuleCat.extendScalars f).map t ≫ (unitIso f f' c').hom =
        (unitIso f f' c).hom ≫ (ModuleCat.extendScalars f').map t' ↔
      f (t (1 : R)) * c' = c * f' (t' (1 : R')) := by
  have e₁ : ((ModuleCat.extendScalars f).map t ≫ (unitIso f f' c').hom) (extendOne f) =
      (f (t (1 : R)) * c') • extendOne f' := by
    refine (congrArg (unitIso f f' c').hom ((ModuleCat.ExtendScalars.map_tmul f t 1 (1 : R)).trans
      (oneTmul_eq_smul f (t (1 : R))))).trans ?_
    rw [map_smul, unitIso_extendOne, smul_smul]
  have e₂ : ((unitIso f f' c).hom ≫ (ModuleCat.extendScalars f').map t') (extendOne f) =
      (c * f' (t' (1 : R'))) • extendOne f' := by
    refine (congrArg ((ModuleCat.extendScalars f').map t') (unitIso_extendOne f f' c)).trans ?_
    rw [map_smul, mul_smul]
    exact congrArg ((c : S) • ·) ((ModuleCat.ExtendScalars.map_tmul f' t' 1 (1 : R')).trans
      (oneTmul_eq_smul f' (t' (1 : R'))))
  refine ⟨fun h => ?_, fun h => extendOne_hom_ext (e₁.trans ((congrArg (· • _) h).trans e₂.symm))⟩
  rw [← extendUnitHom_smul_extendOne f' (f (t (1 : R)) * c'), ← e₁, h, e₂,
    extendUnitHom_smul_extendOne]

/-- Identifications up to units compose. -/
theorem unitIso_comp {R'' : Type u} [CommRing R''] {f'' : R'' →+* S} {c c' c'' : Sˣ}
    (h : c'' = c * c') :
    (unitIso f f'' c'').hom = (unitIso f f' c).hom ≫ (unitIso f' f'' c').hom := by
  refine extendOne_hom_ext ((unitIso_extendOne f f'' c'').trans ?_)
  refine Eq.trans ?_ (congrArg (unitIso f' f'' c').hom (unitIso_extendOne f f' c)).symm
  rw [map_smul, unitIso_extendOne, smul_smul, h, Units.val_mul]

/-- An identification up to a unit is the identity only for the unit one. -/
theorem eq_one_of_unitIso_eq_id {c : Sˣ} (h : (unitIso f f c).hom = 𝟙 _) : (c : S) = 1 := by
  have e := (unitIso_extendOne f f c).symm.trans (ConcreteCategory.congr_hom h (extendOne f))
  rw [← extendUnitHom_smul_extendOne f c, e]
  exact (extendUnitHom_oneTmul f 1).trans (map_one f)

/-- The extension of a ring vanishes only when the ring extended to does. -/
theorem one_eq_zero_of_id_eq_zero
    (h : 𝟙 ((ModuleCat.extendScalars f).obj (ModuleCat.of R R)) = 0) : (1 : S) = 0 := by
  have e := congrArg (extendUnitHom f) (ConcreteCategory.congr_hom h (extendOne f))
  exact ((extendUnitHom_oneTmul f 1).trans (map_one f)).symm.trans (e.trans (map_zero _))

/-- Identifications up to units are natural in the third ring. -/
theorem unitIso_comp_eq {S' : Type u} [CommRing S'] {g : S →+* S'} {e : R →+* S'} {e' : R' →+* S'}
    {c : Sˣ} {c' : S'ˣ} (hc : g c = c')
    {φ : (ModuleCat.extendScalars f).obj (ModuleCat.of R R) ⟶
      (ModuleCat.restrictScalars g).obj ((ModuleCat.extendScalars e).obj (ModuleCat.of R R))}
    {φ' : (ModuleCat.extendScalars f').obj (ModuleCat.of R' R') ⟶
      (ModuleCat.restrictScalars g).obj ((ModuleCat.extendScalars e').obj (ModuleCat.of R' R'))}
    (h : φ (extendOne f) = extendOne e) (h' : φ' (extendOne f') = extendOne e') :
    (unitIso f f' c).hom ≫ φ' =
      φ ≫ (ModuleCat.restrictScalars g).map (unitIso e e' c').hom := by
  refine extendOne_hom_ext ?_
  refine (congrArg φ' (unitIso_extendOne f f' c)).trans ((φ'.hom.map_smul (c : S) _).trans ?_)
  refine Eq.trans ?_ (congrArg (unitIso e e' c').hom h).symm
  refine Eq.trans ?_ (unitIso_extendOne e e' c').symm
  exact congrArg₂ (fun (a : S') (b : (ModuleCat.extendScalars e').obj (ModuleCat.of R' R')) =>
    a • b) hc h'

end DerivedGeometry
