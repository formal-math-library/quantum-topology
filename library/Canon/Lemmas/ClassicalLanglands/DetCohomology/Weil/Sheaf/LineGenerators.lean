import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# Generators of tensor powers and duals of line bundles

A generator of a line gives generators of its tensor powers and of its dual, and the comparison
maps with pullback carry these to the corresponding generators.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.powSection`: the tensor power of a section.
* `AlgebraicGeometry.Scheme.Modules.IsGenerator.dualSection`: the dual generator.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite ClassicalLanglands.CurveBridge

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {M N : X.Modules} {U V : X.Opens} {e : Γ(M, U)} {e' : Γ(N, U)}

/-- The product of two generators is a generator. -/
theorem IsGenerator.tmul (he : IsGenerator M e) (he' : IsGenerator N e') :
    IsGenerator (Scheme.Modules.tensorObj M N) (Scheme.Modules.tmul e e') := by
  refine isGenerator_iff_isFrame.2 ?_
  exact IsFrame.reindex (κ := Fin 1)
    ((isGenerator_iff_isFrame.1 he).tmul (isGenerator_iff_isFrame.1 he'))
    { toFun := fun _ => (0, 0)
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }

/-- A multiple of a generator by a unit is a generator. -/
theorem IsGenerator.smul (he : IsGenerator M e) {c : Γ(X, U)} (hc : IsUnit c) :
    IsGenerator M (c • e) := fun W h => by
  simp only [res_smul, smul_smul]
  exact (he W h).comp (IsUnit.isUnit_iff_mulRight_bijective.1 (hc.map _))

/-- The constant function one generates the structure sheaf. -/
theorem isGenerator_one (U : X.Opens) :
    IsGenerator (structureModule X) (show Γ(structureModule X, U) from (1 : Γ(X, U))) :=
  isGenerator_iff_isFrame.2 (isFrame_structureModule U)

/-- The tensor power of a section. -/
def powSection (e : Γ(M, U)) : (r : ℕ) → Γ(tensorPower M r, U)
  | 0 => (1 : Γ(X, U))
  | r + 1 => Scheme.Modules.tmul (powSection e r) e

/-- A tensor power of a generator is a generator. -/
theorem IsGenerator.powSection (he : IsGenerator M e) :
    ∀ r : ℕ, IsGenerator (tensorPower M r) (Scheme.Modules.powSection e r)
  | 0 => isGenerator_one U
  | r + 1 => (he.powSection r).tmul he

/-- Tensor powers of sections restrict. -/
theorem res_powSection (h : V ≤ U) :
    ∀ r : ℕ, (tensorPower M r).res h (powSection e r) = powSection (M.res h e) r
  | 0 => map_one (X.presheaf.map (homOfLE h).op).hom
  | r + 1 => (res_tmul h (powSection e r) e).trans
      (congrArg (tmul · (M.res h e)) (res_powSection h r))

/-- The tensor power of a multiple. -/
theorem powSection_smul (c : Γ(X, U)) :
    ∀ r : ℕ, powSection (c • e) r = c ^ r • powSection e r
  | 0 => by
    rw [pow_zero, one_smul]
    rfl
  | r + 1 => by
    show tmul (powSection (c • e) r) (c • e) = _
    rw [powSection_smul c r, smul_tmul_left, tmul_smul_right, smul_smul, ← pow_succ]
    rfl

/-- A tensor power of a map on a tensor power of a section. -/
theorem tensorPowerMap_app_powSection (φ : M ⟶ N) :
    ∀ r : ℕ, (tensorPowerMap φ r).app U (powSection e r) = powSection (φ.app U e) r
  | 0 => rfl
  | r + 1 => (tensorMap_app_tmul _ φ _ _).trans
      (congrArg (tmul · (φ.app U e)) (tensorPowerMap_app_powSection φ r))

/-! ### Duals -/

/-- The dual of a generator. -/
def IsGenerator.dualSection (he : IsGenerator M e) : Γ(Scheme.Modules.dual M, U) :=
  (isGenerator_iff_isFrame.1 he).dualFrame 0

/-- The dual of a generator is a generator. -/
theorem IsGenerator.isGenerator_dualSection (he : IsGenerator M e) :
    IsGenerator (Scheme.Modules.dual M) he.dualSection := by
  refine isGenerator_iff_isFrame.2 ?_
  refine (congrArg (IsFrame _) (funext fun i : Fin 1 => ?_)).mp
    (isGenerator_iff_isFrame.1 he).isFrame_dualFrame
  rw [Subsingleton.elim i 0]
  rfl

/-- The dual generator takes the value one at its generator. -/
theorem IsGenerator.dualSection_apply (he : IsGenerator M e) (h : V ≤ U) :
    (show functionals M U from he.dualSection).1 ⟨V, h⟩ (M.res h e) = 1 :=
  ((isGenerator_iff_isFrame.1 he).dualFrame_apply 0 0 ⟨V, h⟩).trans (if_pos rfl)

/-- A functional with value one at the generator is the dual generator. -/
theorem IsGenerator.eq_dualSection (he : IsGenerator M e) {ξ : Γ(Scheme.Modules.dual M, U)}
    (hξ : (show functionals M U from ξ).1 ⟨U, le_rfl⟩ e = 1) : ξ = he.dualSection :=
  (bijective_functionalsEval_of_isFrame (isGenerator_iff_isFrame.1 he)).1 <|
    ((isGenerator_iff_isFrame.1 he).basis le_rfl).ext fun i => by
      rw [IsFrame.basis_apply]
      refine Eq.trans ?_ (he.dualSection_apply le_rfl).symm
      exact (congrArg ((show functionals M U from ξ).1 ⟨U, le_rfl⟩) (res_self e)).trans hξ

/-- Dual generators restrict. -/
theorem IsGenerator.res_dualSection (he : IsGenerator M e) (h : V ≤ U) :
    (Scheme.Modules.dual M).res h he.dualSection = (he.res h).dualSection :=
  (he.res h).eq_dualSection (he.dualSection_apply h)

/-- The dual generator of a multiple by a unit. -/
theorem IsGenerator.dualSection_smul (he : IsGenerator M e) {c c' : Γ(X, U)} (hc : c' * c = 1)
    (hs : IsGenerator M (c • e)) : hs.dualSection = c' • he.dualSection := by
  refine (hs.eq_dualSection ?_).symm
  show (c' • (show functionals M U from he.dualSection)).1 ⟨U, le_rfl⟩ (c • e) = 1
  have h1 : (show functionals M U from he.dualSection).1 ⟨U, le_rfl⟩ e = 1 :=
    (congrArg _ (res_self e).symm).trans (he.dualSection_apply le_rfl)
  rw [functionals_smul_apply, LinearMap.map_smul, h1, smul_eq_mul, mul_one]
  exact (congrArg (· * c) (ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) c')).trans hc

/-- A map carrying one generator to another transposes to one carrying the dual generators. -/
theorem IsGenerator.dualMap_app_dualSection (he : IsGenerator M e) (he' : IsGenerator N e')
    {φ : N ⟶ M} (h : φ.app U e' = e) :
    (dualMap φ).app U he.dualSection = he'.dualSection := by
  refine he'.eq_dualSection ?_
  show (show functionals M U from he.dualSection).1 ⟨U, le_rfl⟩ (φ.app U e') = 1
  rw [h]
  exact (congrArg _ (res_self e).symm).trans (he.dualSection_apply le_rfl)

/-! ### Pullback -/

variable {g : X ⟶ Y} {P Q : Y.Modules} {U₀ : Y.Opens} {a : Γ(P, U₀)} {h : V ≤ g ⁻¹ᵁ U₀}

/-- A map out of a pullback on pulled back sections. -/
theorem app_pullbackSection (φ : (pullback g).obj P ⟶ N) (h : V ≤ g ⁻¹ᵁ U₀) (a : Γ(P, U₀)) :
    φ.app V (pullbackSectionHom g P h a) =
      N.res h (φ.app (g ⁻¹ᵁ U₀) (pullbackSec g P U₀ a)) :=
  (res_app φ h _).symm

/-- The comparison map of tensor products on products of pulled back sections. -/
theorem tensorPullback_app_pullbackSection (h : V ≤ g ⁻¹ᵁ U₀) (a : Γ(P, U₀)) (b : Γ(Q, U₀)) :
    (tensorPullback g P Q).app V (pullbackSectionHom g _ h (tmul a b)) =
      tmul (pullbackSectionHom g P h a) (pullbackSectionHom g Q h b) := by
  rw [app_pullbackSection, tensorPullback_app_tmul]
  exact res_tmul h _ _

/-- The comparison map of structure sheaves on the constant function one. -/
theorem unitPullback_app_one (h : V ≤ g ⁻¹ᵁ U₀) :
    (unitPullback g).app V (pullbackSectionHom g (structureModule Y) h
      (show Γ(structureModule Y, U₀) from (1 : Γ(Y, U₀)))) =
      (show Γ(structureModule X, V) from (1 : Γ(X, V))) := by
  rw [app_pullbackSection]
  refine (congrArg ((structureModule X).res h) ?_).trans
    (map_one (X.presheaf.map (homOfLE h).op).hom)
  refine Eq.trans ?_ (map_one (g.app U₀).hom)
  exact congrArg (fun φ : structureModule Y ⟶ _ => φ.app U₀ (1 : Γ(Y, U₀)))
    (((pullbackPushforwardAdjunction g).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply ((pullbackPushforwardAdjunction g).homEquiv _ _) _))

/-- The comparison map of tensor powers on powers of pulled back sections. -/
theorem tensorPowerPullback_app_powSection (h : V ≤ g ⁻¹ᵁ U₀) (a : Γ(P, U₀)) :
    ∀ r : ℕ, (tensorPowerPullback g P r).app V (pullbackSectionHom g _ h (powSection a r)) =
      powSection (pullbackSectionHom g P h a) r
  | 0 => unitPullback_app_one h
  | r + 1 => (congrArg ((tensorMap (tensorPowerPullback g P r) (𝟙 _)).app V)
      (tensorPullback_app_pullbackSection h (powSection a r) a)).trans
      ((tensorMap_app_tmul _ _ _ _).trans
        (congrArg (tmul · _) (tensorPowerPullback_app_powSection h a r)))

/-- The comparison map of duals on pulled back dual generators. -/
theorem dualPullback_app_dualSection [P.IsQuasicoherent] (ha : IsGenerator P a)
    (h : V ≤ g ⁻¹ᵁ U₀) :
    (dualPullback g P).app V (Scheme.Modules.pullbackSectionHom g _ h ha.dualSection) =
      (ha.pullbackSection_of_le g inferInstance h).dualSection := by
  rw [app_pullbackSection, dualPullback_app_pullbackSec]
  refine (ha.pullbackSection_of_le g inferInstance h).eq_dualSection ?_
  show (pullbackFunctional g _).1 ⟨V, h⟩ (((pullback g).obj P).res h (pullbackSec g P U₀ a)) = 1
  refine ((pullbackFunctional g _).2 (g ⁻¹ᵁ U₀) V le_rfl h _).symm.trans ?_
  rw [pullbackFunctional_pullbackSec]
  have h1 : (show functionals P U₀ from ha.dualSection).1 ⟨U₀, le_rfl⟩ a = 1 :=
    (congrArg _ (res_self a).symm).trans (ha.dualSection_apply le_rfl)
  rw [h1, map_one, map_one]

end AlgebraicGeometry.Scheme.Modules
