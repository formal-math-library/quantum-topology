import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# Trivialisations and the operations on line bundles

A trivialisation of a module is an isomorphism with the structure sheaf. Trivialisations of
modules give trivialisations of their tensor products, tensor powers and duals, and a map
between pullbacks that respects trivialisations still does after these operations.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorTriv`, `tensorPowerTriv`, `dualTriv`.
* `AlgebraicGeometry.Scheme.Modules.TrivCompat`: a map `g^*M → M'` respects trivialisations.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Pulled back sections restrict. -/
theorem sectionRes_rfl (M : X.Modules) {U : X.Opens} (x : Γ(M, U)) :
    sectionRes M (le_refl U) x = x :=
  ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) x

/-- The transpose of an isomorphism. -/
def dualMapIso {M N : X.Modules} (e : M ≅ N) : dual N ≅ dual M where
  hom := dualMap e.hom
  inv := dualMap e.inv
  hom_inv_id := hom_ext _ _ fun U => by
    ext (φ : functionals N U)
    refine Subtype.ext (funext fun V => LinearMap.ext fun m => ?_)
    exact congrArg (φ.1 V) (ConcreteCategory.congr_hom
      (congrArg (fun χ : N ⟶ N => χ.app V.1) e.inv_hom_id) m)
  inv_hom_id := hom_ext _ _ fun U => by
    ext (φ : functionals M U)
    refine Subtype.ext (funext fun V => LinearMap.ext fun m => ?_)
    exact congrArg (φ.1 V) (ConcreteCategory.congr_hom
      (congrArg (fun χ : M ⟶ M => χ.app V.1) e.hom_inv_id) m)

/-- The dual of the structure sheaf is trivial, by evaluation at `1`. -/
def dualUnitIso (X : Scheme.{u}) : dual (structureModule X) ≅ structureModule X :=
  haveI : IsIso (dualEval (structureModule X)) := isIso_dualEval fun x => by
    obtain ⟨U, hx, n, e, he⟩ := hasFrames_structureModule X x
    refine ⟨⊤, trivial, fun _ => (1 : Γ(X, ⊤)), fun V h => ?_⟩
    convert! (Equiv.funUnique (Fin 1) Γ(X, V)).bijective using 1
    funext a
    change ∑ i : Fin 1, a i * resRing h (1 : Γ(X, ⊤)) = a default
    rw [Fin.sum_univ_one, map_one, mul_one]
    rfl
  (tensorUnitIso (dual (structureModule X))).symm ≪≫ asIso (dualEval (structureModule X))

/-- The trivialisation of the dual given by a trivialisation. -/
def dualTriv {M : X.Modules} (t : M ≅ structureModule X) : dual M ≅ structureModule X :=
  dualMapIso t.symm ≪≫ dualUnitIso X

theorem dualTriv_app {M : X.Modules} (t : M ≅ structureModule X) {U : X.Opens}
    (φ : functionals M U) :
    (dualTriv t).hom.app U φ =
      φ.1 ⟨U, le_rfl⟩ (t.inv.app U (show Γ(structureModule X, U) from (1 : Γ(X, U)))) :=
  dualEval_app_tmul (M := structureModule X) (1 : Γ(X, U)) ((dualMap t.inv).app U φ)

/-- The trivialisation of a tensor product given by trivialisations of the factors. -/
def tensorTriv {M N : X.Modules} (t : M ≅ structureModule X) (s : N ≅ structureModule X) :
    tensorObj M N ≅ structureModule X :=
  tensorMapIso t s ≪≫ tensorUnitIso (structureModule X)

theorem tensorTriv_tmul {M N : X.Modules} (t : M ≅ structureModule X) (s : N ≅ structureModule X)
    {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorTriv t s).hom.app U (tmul m n) =
      (show Γ(X, U) from t.hom.app U m) * (show Γ(X, U) from s.hom.app U n) :=
  (congrArg ((tensorUnitHom (structureModule X)).app U)
    ((congrArg ((tensorMap (𝟙 (structureModule X)) s.hom).app U)
      (ClassicalLanglands.CurveBridge.tensorMap_app_tmul t.hom (𝟙 N) m n)).trans (ClassicalLanglands.CurveBridge.tensorMap_app_tmul _ _ _ _))).trans
    (tensorUnitHom_tmul _ _)

/-- The trivialisation of a tensor power given by a trivialisation. -/
def tensorPowerTriv {M : X.Modules} (t : M ≅ structureModule X) :
    (r : ℕ) → (tensorPower M r ≅ structureModule X)
  | 0 => Iso.refl _
  | r + 1 => tensorTriv (tensorPowerTriv t r) t

/-! ### Maps respecting trivialisations -/

/-- A map `β : g^*M → M'` carries the trivialisation of `M` to that of `M'`. -/
def TrivCompat (g : X ⟶ Y) {M : Y.Modules} {M' : X.Modules} (t : M ≅ structureModule Y)
    (t' : M' ≅ structureModule X) (β : (pullback g).obj M ⟶ M') : Prop :=
  β ≫ t'.hom = (pullback g).map t.hom ≫ unitPullback g

section

variable (g : X ⟶ Y) {M N : Y.Modules} {M' N' : X.Modules} {t : M ≅ structureModule Y}
  {s : N ≅ structureModule Y} {t' : M' ≅ structureModule X} {s' : N' ≅ structureModule X}
  {β : (pullback g).obj M ⟶ M'} {γ : (pullback g).obj N ⟶ N'}

/-- The values of a map respecting trivialisations at pulled back sections. -/
theorem TrivCompat.app_pullbackSec (h : TrivCompat g t t' β) {U : Y.Opens} (m : Γ(M, U)) :
    t'.hom.app (g ⁻¹ᵁ U) (β.app (g ⁻¹ᵁ U) (pullbackSec g M U m)) =
      g.app U (show Γ(Y, U) from t.hom.app U m) :=
  (congrArg (fun χ : (pullback g).obj M ⟶ structureModule X => χ.app (g ⁻¹ᵁ U)
      (pullbackSec g M U m)) h).trans
    ((congrArg ((unitPullback g).app (g ⁻¹ᵁ U)) (pullback_map_pullbackSec g t.hom m)).trans
      (unitPullback_pullbackSec g _))

/-- A map with the values of a map respecting trivialisations respects them. -/
theorem trivCompat_of_app_pullbackSec
    (h : ∀ (U : Y.Opens) (m : Γ(M, U)),
      t'.hom.app (g ⁻¹ᵁ U) (β.app (g ⁻¹ᵁ U) (pullbackSec g M U m)) =
        g.app U (show Γ(Y, U) from t.hom.app U m)) : TrivCompat g t t' β :=
  pullback_sec_hom_ext fun U m => (h U m).trans
    ((congrArg ((unitPullback g).app (g ⁻¹ᵁ U)) (pullback_map_pullbackSec g t.hom m)).trans
      (unitPullback_pullbackSec g _)).symm

/-- Maps respecting trivialisations tensor to such maps. -/
theorem TrivCompat.tensor (h : TrivCompat g t t' β) (h' : TrivCompat g s s' γ) :
    TrivCompat g (tensorTriv t s) (tensorTriv t' s') (tensorPullback g M N ≫ tensorMap β γ) := by
  refine ((pullbackPushforwardAdjunction g).homEquiv _ _).injective ?_
  refine tensorObj_hom_ext fun U m n => ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  show (tensorTriv t' s').hom.app _ ((tensorMap β γ).app _ ((tensorPullback g M N).app (g ⁻¹ᵁ U)
      (pullbackSec g (tensorObj M N) U (tmul m n)))) =
    (unitPullback g).app _ (((pullback g).map (tensorTriv t s).hom).app _
      (pullbackSec g (tensorObj M N) U (tmul m n)))
  rw [pullback_map_pullbackSec, unitPullback_pullbackSec, tensorPullback_pullbackSec,
    ClassicalLanglands.CurveBridge.tensorMap_app_tmul, tensorTriv_tmul, tensorTriv_tmul, h.app_pullbackSec g m,
    h'.app_pullbackSec g n]
  exact (map_mul (g.app U).hom _ _).symm

/-- The pullback of the structure sheaf respects the identity trivialisations. -/
theorem trivCompat_unitPullback :
    TrivCompat g (Iso.refl (structureModule Y)) (Iso.refl (structureModule X))
      (unitPullback g) := by
  simp [TrivCompat]

/-- Maps respecting trivialisations have such tensor powers. -/
theorem TrivCompat.tensorPower (h : TrivCompat g t t' β) :
    ∀ r, TrivCompat g (tensorPowerTriv t r) (tensorPowerTriv t' r)
      (tensorPowerPullback g M r ≫ tensorPowerMap β r)
  | 0 => (congrArg (· ≫ _) (Category.comp_id (unitPullback g))).trans (trivCompat_unitPullback g)
  | r + 1 => by
    have key := TrivCompat.tensor g (TrivCompat.tensorPower h r) h
    refine Eq.trans ?_ key
    refine congrArg (· ≫ (tensorPowerTriv t' (r + 1)).hom) ?_
    show (tensorPullback g _ _ ≫ tensorMap (tensorPowerPullback g M r) (𝟙 _)) ≫
        tensorMap (tensorPowerMap β r) β = _
    rw [Category.assoc, ← tensorMap_comp, Category.id_comp]

/-- Maps respecting trivialisations have duals respecting the dual trivialisations. -/
theorem TrivCompat.dual {b : (pullback g).obj M ≅ M'} (h : TrivCompat g t t' b.hom) :
    TrivCompat g (dualTriv t) (dualTriv t') (dualPullback g M ≫ dualMap b.inv) := by
  refine trivCompat_of_app_pullbackSec g fun U (φ : functionals M U) => ?_
  let one : Γ(structureModule Y, U) := (1 : Γ(Y, U))
  let one' : Γ(structureModule X, g ⁻¹ᵁ U) := (1 : Γ(X, g ⁻¹ᵁ U))
  have hone : b.inv.app (g ⁻¹ᵁ U) (t'.inv.app (g ⁻¹ᵁ U) one') =
      pullbackSec g M U (t.inv.app U one) := by
    have h₁ : t'.hom.app (g ⁻¹ᵁ U) (b.hom.app (g ⁻¹ᵁ U) (pullbackSec g M U (t.inv.app U one))) =
        one' := by
      rw [h.app_pullbackSec g, show t.hom.app U (t.inv.app U one) = one from
        ConcreteCategory.congr_hom (congrArg (fun χ : structureModule Y ⟶ structureModule Y =>
          χ.app U) t.inv_hom_id) one]
      exact map_one (g.app U).hom
    rw [← h₁]
    refine (congrArg (b.inv.app (g ⁻¹ᵁ U)) (ConcreteCategory.congr_hom
      (congrArg (fun χ : M' ⟶ M' => χ.app (g ⁻¹ᵁ U)) t'.hom_inv_id) _)).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun χ : (pullback g).obj M ⟶ _ =>
      χ.app (g ⁻¹ᵁ U)) b.hom_inv_id) _
  have hd : (dualPullback g M).app (g ⁻¹ᵁ U) (pullbackSec g (Scheme.Modules.dual M) U φ) =
      (show Γ(Scheme.Modules.dual ((pullback g).obj M), g ⁻¹ᵁ U) from pullbackFunctional g φ) :=
    homEquiv_symm_pullbackSec g (M := Scheme.Modules.dual M) _ φ
  refine (congrArg (fun z => (dualTriv t').hom.app (g ⁻¹ᵁ U) ((dualMap b.inv).app (g ⁻¹ᵁ U) z))
    hd).trans ?_
  refine (dualTriv_app t' _).trans ?_
  refine (congrArg ((pullbackFunctional g φ).1 ⟨g ⁻¹ᵁ U, le_rfl⟩) hone).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => g.app U z) (dualTriv_app t φ)).symm
  refine (congrArg (resRing _) (homEquiv_symm_pullbackSec g (extendFunctional g φ)
    (t.inv.app U one))).trans ?_
  show resRing _ (pullbackValue g φ U (t.inv.app U one)) = _
  rw [pullbackValue, ← φ.2 U (U ⊓ U) le_rfl inf_le_left _, appLE_resRing, resRing_resRing]
  exact ConcreteCategory.congr_hom (X.presheaf.map_id (op (g ⁻¹ᵁ U))) _

end

/-! ### Maps on one base respecting trivialisations -/

section

variable {M N M' N' : X.Modules} {t : M ≅ structureModule X} {s : N ≅ structureModule X}
  {t' : M' ≅ structureModule X} {s' : N' ≅ structureModule X} {φ : M ⟶ M'} {ψ : N ⟶ N'}

/-- Maps respecting trivialisations tensor to such maps. -/
theorem tensorMap_tensorTriv (h : φ ≫ t'.hom = t.hom) (h' : ψ ≫ s'.hom = s.hom) :
    tensorMap φ ψ ≫ (tensorTriv t' s').hom = (tensorTriv t s).hom := by
  refine tensorObj_hom_ext fun U m n => ?_
  refine ((congrArg ((tensorTriv t' s').hom.app U) (ClassicalLanglands.CurveBridge.tensorMap_app_tmul φ ψ m n)).trans
    (tensorTriv_tmul t' s' _ _)).trans ?_
  rw [tensorTriv_tmul, ← h, ← h']
  rfl

/-- Maps respecting trivialisations have such tensor powers. -/
theorem tensorPowerMap_tensorPowerTriv (h : φ ≫ t'.hom = t.hom) :
    ∀ r, tensorPowerMap φ r ≫ (tensorPowerTriv t' r).hom = (tensorPowerTriv t r).hom
  | 0 => Category.id_comp _
  | r + 1 => tensorMap_tensorTriv (tensorPowerMap_tensorPowerTriv h r) h

/-- The transpose of a map respecting trivialisations respects the dual trivialisations. -/
theorem dualMap_dualTriv (e : M ≅ M') (h : e.hom ≫ t'.hom = t.hom) :
    dualMap e.inv ≫ (dualTriv t').hom = (dualTriv t).hom := by
  have hinv : t'.inv ≫ e.inv = t.inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, Iso.inv_comp_eq]
    exact h.symm
  refine hom_ext _ _ fun U => ?_
  ext (χ : functionals M U)
  let one : Γ(structureModule X, U) := (1 : Γ(X, U))
  have h1 : e.inv.app U (t'.inv.app U one) = t.inv.app U one :=
    ConcreteCategory.congr_hom (congrArg (fun θ : structureModule X ⟶ M => θ.app U) hinv) one
  have h2 : (show functionals M' U from (dualMap e.inv).app U χ).1 ⟨U, le_rfl⟩ (t'.inv.app U one) =
      χ.1 ⟨U, le_rfl⟩ (t.inv.app U one) := congrArg (χ.1 ⟨U, le_rfl⟩) h1
  show (dualTriv t').hom.app U ((dualMap e.inv).app U χ) = _
  exact ((dualTriv_app t' (show functionals M' U from (dualMap e.inv).app U χ)).trans h2).trans
    (dualTriv_app t χ).symm

end

end AlgebraicGeometry.Scheme.Modules
