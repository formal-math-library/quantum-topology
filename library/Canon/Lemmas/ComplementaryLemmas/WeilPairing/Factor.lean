import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.UnitAutomorphisms
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons

/-!
# The factor by which a symmetry of a covering multiplies a trivialisation

Let `q : X ⟶ Y` be a morphism of schemes, `L` a module on `Y` and `e : q^*L ≅ 𝒪_X` a
trivialisation of its inverse image. A section `x` of `L` becomes a function `e(q^*x)` on `X`. If
`t : X ⟶ X` is a morphism over `Y`, there is exactly one invertible function `c` on `X` with
`t^*(e(q^*x)) = c · e(q^*x)` for all sections `x` of `L`, the factor of `t`.

## Main definitions and results

* `ComplementaryLemmas.WeilPairing.sectionValue`: the function `e(q^*x)`.
* `ComplementaryLemmas.WeilPairing.factor`: the factor of `t`.
* `ComplementaryLemmas.WeilPairing.factor_eq_of_frames`: it is determined by generating sections.
* `ComplementaryLemmas.WeilPairing.factor_congr`: it does not depend on the trivialisation when `t` fixes
  the global functions.
* `ComplementaryLemmas.WeilPairing.factor_comp`, `ComplementaryLemmas.WeilPairing.factor_tensorTriv`: it is
  multiplicative in `t` and in `L`.
* `ComplementaryLemmas.WeilPairing.factor_baseTriv`: it is compatible with inverse images.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace ComplementaryLemmas.WeilPairing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} {q : X ⟶ Y} {t : X ⟶ X} {L : Y.Modules}

/-- The function on `X` of a section of `L`, for a map `e` from `q^*L` to the functions. -/
def sectionValue (e : (pullback q).obj L ⟶ SheafOfModules.unit X.ringCatSheaf) {U : Y.Opens}
    (x : Γ(L, U)) : Γ(X, q ⁻¹ᵁ U) :=
  Hom.app e (q ⁻¹ᵁ U) (pullbackSectionHom q L le_rfl x)

/-- The translate of a trivialisation of `q^*L` by a morphism `t` over `Y`:
`q^*L = t^*q^*L ≅ t^*𝒪 = 𝒪`. -/
def translateTriv (ht : t ≫ q = q)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) :
    (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf :=
  ((pullbackCongr ht).app L).symm ≪≫ ((pullbackComp t q).app L).symm ≪≫ (pullback t).mapIso e ≪≫
    pullbackUnitIso t

theorem le_comp_preimage (ht : t ≫ q = q) (U : Y.Opens) : q ⁻¹ᵁ U ≤ (t ≫ q) ⁻¹ᵁ U := by
  rw [ht]

theorem le_preimage (ht : t ≫ q = q) (U : Y.Opens) : q ⁻¹ᵁ U ≤ t ⁻¹ᵁ (q ⁻¹ᵁ U) :=
  le_comp_preimage ht U

/-- The translated trivialisation sends a section to the translate of its function. -/
theorem sectionValue_translateTriv (ht : t ≫ q = q)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) {U : Y.Opens} (x : Γ(L, U)) :
    sectionValue (translateTriv ht e).hom x =
      t.appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (le_preimage ht U) (sectionValue e.hom x) := by
  have h₁ : ((pullbackCongr ht).inv.app L).app (q ⁻¹ᵁ U) (pullbackSectionHom q L le_rfl x) =
      pullbackSectionHom (t ≫ q) L (le_comp_preimage ht U) x := by
    refine (congrArg (((pullbackCongr ht).inv.app L).app (q ⁻¹ᵁ U))
      (pullbackCongr_hom_pullbackSection _ ht L (V := q ⁻¹ᵁ U) (le_comp_preimage ht U)
        x).symm).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun s => Hom.app s (q ⁻¹ᵁ U))
      ((pullbackCongr ht).app L).hom_inv_id) _
  have h₂ : ((pullbackComp t q).inv.app L).app (q ⁻¹ᵁ U)
      (pullbackSectionHom (t ≫ q) L (le_comp_preimage ht U) x) =
        pullbackSectionHom t ((pullback q).obj L) (le_preimage ht U)
          (pullbackSectionHom q L (le_refl (q ⁻¹ᵁ U)) x) := by
    refine (congrArg (((pullbackComp t q).inv.app L).app (q ⁻¹ᵁ U))
      (pullbackComp_hom_pullbackSection t q L (le_refl (q ⁻¹ᵁ U)) (le_preimage ht U)
        x).symm).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun s => Hom.app s (q ⁻¹ᵁ U))
      ((pullbackComp t q).app L).hom_inv_id) _
  change (pullbackUnitIso t).hom.app (q ⁻¹ᵁ U) (((pullback t).map e.hom).app (q ⁻¹ᵁ U)
    (((pullbackComp t q).inv.app L).app (q ⁻¹ᵁ U) (((pullbackCongr ht).inv.app L).app (q ⁻¹ᵁ U)
      (pullbackSectionHom q L le_rfl x)))) = _
  rw [h₁, h₂, pullbackSection_naturality]
  exact pullbackUnitIso_app_pullbackSection t (le_preimage ht U) _

/-- An endomorphism of the structure sheaf multiplies by its value at one, over every open. -/
theorem unit_app_eq_mul_res
    (φ : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) {V : X.Opens}
    (x : Γ(X, V)) : (show Γ(X, V) from Hom.app φ V x) =
      x * X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (unitEndEval φ) := by
  have h₁ : Hom.app φ V (1 : Γ(X, V)) =
      X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (unitEndEval φ) := by
    refine Eq.trans ?_
      (ConcreteCategory.congr_hom ((Hom.mapPresheaf φ).naturality (homOfLE (le_top : V ≤ ⊤)).op)
        (1 : Γ(X, ⊤)))
    exact congrArg (Hom.app φ V) (map_one (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom).symm
  refine (congrArg (Hom.app φ V) (mul_one x).symm).trans ?_
  exact (Hom.app_smul φ x (1 : Γ(X, V))).trans (congrArg (x * ·) h₁)

/-- The invertible function by which a morphism `t` over `Y` multiplies a trivialisation of
`q^*L`. -/
def factor (ht : t ≫ q = q) (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) :
    Γ(X, ⊤)ˣ :=
  unitAutEquiv (e.symm ≪≫ translateTriv ht e)

/-- **The factor multiplies the functions of all sections.** -/
theorem appLE_sectionValue (ht : t ≫ q = q)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) {U : Y.Opens} (x : Γ(L, U)) :
    t.appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (le_preimage ht U) (sectionValue e.hom x) =
      sectionValue e.hom x *
        X.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U ≤ ⊤)).op (factor ht e).1 := by
  rw [← sectionValue_translateTriv]
  refine Eq.trans ?_ (unit_app_eq_mul_res (e.symm ≪≫ translateTriv ht e).hom
    (sectionValue e.hom x))
  refine congrArg (Hom.app (translateTriv ht e).hom (q ⁻¹ᵁ U)) ?_
  exact (ConcreteCategory.congr_hom (congrArg (fun s => Hom.app s (q ⁻¹ᵁ U)) e.hom_inv_id)
    (pullbackSectionHom q L le_rfl x)).symm

/-- The function of a generating section is invertible. -/
theorem isUnit_sectionValue (hL : L.IsInvertible)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) {U : Y.Opens} {x : Γ(L, U)}
    (hx : IsGenerator L x) : IsUnit (sectionValue e.hom x) := by
  obtain ⟨r, hr⟩ := ((hx.pullbackSection q hL.isQuasicoherent) (q ⁻¹ᵁ U) le_rfl).2
    (e.inv.app (q ⁻¹ᵁ U) (1 : Γ(X, q ⁻¹ᵁ U)))
  refine IsUnit.of_mul_eq_one_right r ?_
  have h : (show Γ(X, q ⁻¹ᵁ U) from e.hom.app (q ⁻¹ᵁ U) (e.inv.app (q ⁻¹ᵁ U) (1 : Γ(X, q ⁻¹ᵁ U)))) =
      1 :=
    ConcreteCategory.congr_hom (congrArg (fun s => Hom.app s (q ⁻¹ᵁ U)) e.inv_hom_id)
      (1 : Γ(X, q ⁻¹ᵁ U))
  rw [← hr] at h
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (Hom.app_smul e.hom r _).symm
  rw [res_self]
  rfl

/-- **The factor is determined by generating sections.** -/
theorem factor_eq_of_frames (hL : L.IsInvertible) (ht : t ≫ q = q)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) (c : Γ(X, ⊤))
    (h : ∀ y : Y, ∃ (U : Y.Opens) (_ : y ∈ U) (x : Γ(L, U)), IsGenerator L x ∧
      t.appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (le_preimage ht U) (sectionValue e.hom x) =
        sectionValue e.hom x * X.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U ≤ ⊤)).op c) :
    (factor ht e).1 = c := by
  choose U hU x hx hc using h
  refine X.sheaf.eq_of_locally_eq' (fun y : Y => q ⁻¹ᵁ U y) ⊤ (fun _ => homOfLE le_top)
    (fun z _ => Opens.mem_iSup.2 ⟨q z, hU (q z)⟩) _ _ fun y => ?_
  exact (isUnit_sectionValue hL e (hx y)).mul_left_cancel
    ((appLE_sectionValue ht e (x y)).symm.trans (hc y))

/-- A morphism that fixes the global functions fixes their restrictions. -/
theorem appLE_res (ht : t ≫ q = q) (U : Y.Opens) (c : Γ(X, ⊤)) :
    t.appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (le_preimage ht U)
        (X.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U ≤ ⊤)).op c) =
      X.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U ≤ ⊤)).op (t.appTop c) := by
  change (X.presheaf.map _ ≫ t.appLE _ _ _) c = (t.appTop ≫ X.presheaf.map _) c
  rw [Scheme.Hom.map_appLE]
  rfl

/-- The function of a section for two trivialisations. -/
theorem sectionValue_eq_mul (e e' : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf)
    {U : Y.Opens} (x : Γ(L, U)) :
    sectionValue e'.hom x = sectionValue e.hom x *
      X.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U ≤ ⊤)).op (unitEndEval (e.inv ≫ e'.hom)) := by
  refine Eq.trans ?_ (unit_app_eq_mul_res (e.inv ≫ e'.hom) (sectionValue e.hom x))
  refine congrArg (Hom.app e'.hom (q ⁻¹ᵁ U)) ?_
  exact (ConcreteCategory.congr_hom (congrArg (fun s => Hom.app s (q ⁻¹ᵁ U)) e.hom_inv_id)
    (pullbackSectionHom q L le_rfl x)).symm

/-- **The factor does not depend on the trivialisation** if the morphism fixes the global
functions. -/
theorem factor_congr (hL : L.IsInvertible) (ht : t ≫ q = q) (hc : ∀ c : Γ(X, ⊤), t.appTop c = c)
    (e e' : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) :
    factor ht e' = factor ht e := by
  refine Units.ext (factor_eq_of_frames hL ht e' _ fun y => ?_)
  obtain ⟨U, hU, x, hx⟩ := hL.exists_isGenerator y
  refine ⟨U, hU, x, hx, ?_⟩
  rw [sectionValue_eq_mul e e', map_mul, appLE_res ht, hc, appLE_sectionValue ht e, mul_right_comm]

/-- The factor of a composite. -/
theorem factor_comp (hL : L.IsInvertible) {s : X ⟶ X} (hs : s ≫ q = q) (ht : t ≫ q = q)
    (hst : (s ≫ t) ≫ q = q) (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) :
    (factor hst e).1 = (factor hs e).1 * s.appTop (factor ht e).1 := by
  refine factor_eq_of_frames hL hst e _ fun y => ?_
  obtain ⟨U, hU, x, hx⟩ := hL.exists_isGenerator y
  refine ⟨U, hU, x, hx, ?_⟩
  have h : (s ≫ t).appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (le_preimage hst U) (sectionValue e.hom x) =
      s.appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (le_preimage hs U)
        (t.appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (le_preimage ht U) (sectionValue e.hom x)) := by
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
  rw [h, appLE_sectionValue ht, map_mul, appLE_sectionValue hs, appLE_res hs, map_mul, mul_assoc]

section Tensor

variable {M : Y.Modules}

/-- The product of trivialisations of the inverse images of two line bundles. -/
def tensorTriv (hL : L.IsInvertible) (hM : M.IsInvertible)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf)
    (e' : (pullback q).obj M ≅ SheafOfModules.unit X.ringCatSheaf) :
    (pullback q).obj (Scheme.Modules.tensorObj L M) ≅ SheafOfModules.unit X.ringCatSheaf :=
  have := hL.isVectorBundle.isIso_tensorPullback q hM.isVectorBundle
  asIso (tensorPullback q L M) ≪≫ tensorMapIso e e' ≪≫ tensorUnitIso _

theorem sectionValue_tensorTriv (hL : L.IsInvertible) (hM : M.IsInvertible)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf)
    (e' : (pullback q).obj M ≅ SheafOfModules.unit X.ringCatSheaf) {U : Y.Opens} (x : Γ(L, U))
    (y : Γ(M, U)) :
    sectionValue (tensorTriv hL hM e e').hom (Scheme.Modules.tmul x y) =
      sectionValue e.hom x * sectionValue e'.hom y := by
  have h (N : Y.Modules) (z : Γ(N, U)) :
      pullbackSectionHom q N le_rfl z = pullbackSec q N U z := res_self _
  rw [sectionValue, h]
  change (tensorUnitIso _).hom.app (q ⁻¹ᵁ U) ((tensorMapIso e e').hom.app (q ⁻¹ᵁ U)
    ((tensorPullback q L M).app (q ⁻¹ᵁ U) (pullbackSec q _ U (Scheme.Modules.tmul x y)))) = _
  rw [tensorPullback_app_tmul, tensorMapIso_hom,
    ClassicalLanglands.CurveBridge.tensorMap_app_tmul]
  refine (tensorUnitHom_tmul _ _).trans ?_
  rw [sectionValue, sectionValue, h, h]
  rfl

/-- **The factor is multiplicative in the line bundle.** -/
theorem factor_tensorTriv (hL : L.IsInvertible) (hM : M.IsInvertible) (ht : t ≫ q = q)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf)
    (e' : (pullback q).obj M ≅ SheafOfModules.unit X.ringCatSheaf) :
    factor ht (tensorTriv hL hM e e') = factor ht e * factor ht e' := by
  refine Units.ext (factor_eq_of_frames (hL.tensorObj hM) ht _ _ fun y => ?_)
  obtain ⟨U, hU, x, hx⟩ := hL.exists_isGenerator y
  obtain ⟨V, hV, z, hz⟩ := hM.exists_isGenerator y
  refine ⟨U ⊓ V, ⟨hU, hV⟩, _, (hx.res inf_le_left).tmul (hz.res inf_le_right), ?_⟩
  rw [sectionValue_tensorTriv, map_mul, appLE_sectionValue ht, appLE_sectionValue ht,
    Units.val_mul, map_mul]
  exact mul_mul_mul_comm _ _ _ _

end Tensor

/-- The factor does not change under an isomorphism of line bundles. -/
theorem factor_mapIso {L' : Y.Modules} (hL' : L'.IsInvertible) (ht : t ≫ q = q) (i : L' ≅ L)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) :
    factor ht ((pullback q).mapIso i ≪≫ e) = factor ht e := by
  have h : ∀ {U : Y.Opens} (x : Γ(L', U)),
      sectionValue ((pullback q).mapIso i ≪≫ e).hom x = sectionValue e.hom (i.hom.app U x) :=
    fun x => congrArg (Hom.app e.hom _) (pullbackSection_naturality i.hom le_rfl x)
  refine Units.ext (factor_eq_of_frames hL' ht _ _ fun y => ?_)
  obtain ⟨U, hU, x, hx⟩ := hL'.exists_isGenerator y
  exact ⟨U, hU, x, hx, by rw [h]; exact appLE_sectionValue ht e _⟩

section Base

variable {X' Y' : Scheme.{u}} {q' : X' ⟶ Y'} {t' : X' ⟶ X'} {g : X' ⟶ X} {h : Y' ⟶ Y}

/-- The trivialisation of an inverse image that comes from one on another covering. -/
def baseTriv (hs : g ≫ q = q' ≫ h)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) :
    (pullback q').obj ((pullback h).obj L) ≅ SheafOfModules.unit X'.ringCatSheaf :=
  (pullbackComp q' h).app L ≪≫ ((pullbackCongr hs).app L).symm ≪≫ ((pullbackComp g q).app L).symm ≪≫
    (pullback g).mapIso e ≪≫ pullbackUnitIso g

theorem base_le_preimage (hs : g ≫ q = q' ≫ h) (U : Y.Opens) :
    q' ⁻¹ᵁ (h ⁻¹ᵁ U) ≤ g ⁻¹ᵁ (q ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hs]

theorem sectionValue_baseTriv (hs : g ≫ q = q' ≫ h)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) {U : Y.Opens} (x : Γ(L, U)) :
    sectionValue (baseTriv hs e).hom (pullbackSectionHom h L (le_refl (h ⁻¹ᵁ U)) x) =
      g.appLE (q ⁻¹ᵁ U) (q' ⁻¹ᵁ (h ⁻¹ᵁ U)) (base_le_preimage hs U) (sectionValue e.hom x) := by
  have h₀ := pullbackComp_hom_pullbackSection q' h L (le_refl (h ⁻¹ᵁ U))
    (le_refl (q' ⁻¹ᵁ (h ⁻¹ᵁ U))) x
  have hle : q' ⁻¹ᵁ (h ⁻¹ᵁ U) ≤ (g ≫ q) ⁻¹ᵁ U := base_le_preimage hs U
  have h₁ : ((pullbackCongr hs).inv.app L).app (q' ⁻¹ᵁ (h ⁻¹ᵁ U))
      (pullbackSectionHom (q' ≫ h) L (le_refl (q' ⁻¹ᵁ (h ⁻¹ᵁ U))) x) =
        pullbackSectionHom (g ≫ q) L hle x := by
    refine (congrArg (((pullbackCongr hs).inv.app L).app (q' ⁻¹ᵁ (h ⁻¹ᵁ U)))
      (pullbackCongr_hom_pullbackSection _ hs L hle x).symm).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun s => Hom.app s (q' ⁻¹ᵁ (h ⁻¹ᵁ U)))
      ((pullbackCongr hs).app L).hom_inv_id) _
  have h₂ : ((pullbackComp g q).inv.app L).app (q' ⁻¹ᵁ (h ⁻¹ᵁ U))
      (pullbackSectionHom (g ≫ q) L hle x) =
        pullbackSectionHom g ((pullback q).obj L) (base_le_preimage hs U)
          (pullbackSectionHom q L (le_refl (q ⁻¹ᵁ U)) x) := by
    refine (congrArg (((pullbackComp g q).inv.app L).app (q' ⁻¹ᵁ (h ⁻¹ᵁ U)))
      (pullbackComp_hom_pullbackSection g q L (le_refl (q ⁻¹ᵁ U))
        (base_le_preimage hs U) x).symm).trans ?_
    exact ConcreteCategory.congr_hom (congrArg (fun s => Hom.app s (q' ⁻¹ᵁ (h ⁻¹ᵁ U)))
      ((pullbackComp g q).app L).hom_inv_id) _
  change (pullbackUnitIso g).hom.app _ (((pullback g).map e.hom).app _
    (((pullbackComp g q).inv.app L).app _ (((pullbackCongr hs).inv.app L).app _
      (((pullbackComp q' h).hom.app L).app _ (pullbackSectionHom q' _ le_rfl
        (pullbackSectionHom h L (le_refl (h ⁻¹ᵁ U)) x)))))) = _
  rw [h₀, h₁, h₂, pullbackSection_naturality]
  exact pullbackUnitIso_app_pullbackSection g (base_le_preimage hs U) _

/-- **The factor is compatible with inverse images.** -/
theorem factor_baseTriv (hL : L.IsInvertible) (hs : g ≫ q = q' ≫ h) (ht : t ≫ q = q)
    (ht' : t' ≫ q' = q') (htt : t' ≫ g = g ≫ t)
    (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) :
    (factor ht' (baseTriv hs e)).1 = g.appTop (factor ht e).1 := by
  refine factor_eq_of_frames (hL.pullback h) ht' _ _ fun y => ?_
  obtain ⟨U, hU, x, hx⟩ := hL.exists_isGenerator (h y)
  refine ⟨h ⁻¹ᵁ U, hU, _, hx.pullbackSection h hL.isQuasicoherent, ?_⟩
  have h₁ : t'.appLE (q' ⁻¹ᵁ (h ⁻¹ᵁ U)) (q' ⁻¹ᵁ (h ⁻¹ᵁ U)) (le_preimage ht' _)
      (g.appLE (q ⁻¹ᵁ U) (q' ⁻¹ᵁ (h ⁻¹ᵁ U)) (base_le_preimage hs U) (sectionValue e.hom x)) =
        g.appLE (q ⁻¹ᵁ U) (q' ⁻¹ᵁ (h ⁻¹ᵁ U)) (base_le_preimage hs U)
          (t.appLE (q ⁻¹ᵁ U) (q ⁻¹ᵁ U) (le_preimage ht U) (sectionValue e.hom x)) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    simp only [htt]
  have h₂ : g.appLE (q ⁻¹ᵁ U) (q' ⁻¹ᵁ (h ⁻¹ᵁ U)) (base_le_preimage hs U)
      (X.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ U ≤ ⊤)).op (factor ht e).1) =
        X'.presheaf.map (homOfLE (le_top : q' ⁻¹ᵁ (h ⁻¹ᵁ U) ≤ ⊤)).op
          (g.appTop (factor ht e).1) := by
    change (X.presheaf.map _ ≫ g.appLE _ _ _) _ = (g.appTop ≫ X'.presheaf.map _) _
    rw [Scheme.Hom.map_appLE]
    rfl
  rw [sectionValue_baseTriv, h₁, appLE_sectionValue ht, map_mul, h₂]

end Base

end ComplementaryLemmas.WeilPairing
