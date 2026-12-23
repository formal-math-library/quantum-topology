import Canon.AlgebraicGeometry.Modules.KaehlerSheaf
import Mathlib.RingTheory.DualNumber

universe u

open CategoryTheory Opposite

namespace PresheafOfModules

variable {C : Type u} [Category.{u} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- The sections of `R ⋙ forget₂` form a commutative ring (as in the module). -/
local instance (X : Cᵒᵖ) : CommRing ((R ⋙ forget₂ _ RingCat).obj X) :=
  inferInstanceAs (CommRing (R.obj X))

/-- Restriction on `∧^n M` sends `m₁ ∧ ⋯ ∧ mₙ` to `m₁|_V ∧ ⋯ ∧ mₙ|_V`. Catches a restriction map
that is zero or does not restrict each factor, and a degree shift.
Catalogue: nt-def-sheaf-of-differential. -/
theorem exteriorPower_map_mk (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) (n : ℕ)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : Fin n → M.obj X) :
    (M.exteriorPower n).map f (ModuleCat.exteriorPower.mk m) =
      ModuleCat.exteriorPower.mk (M := M.obj Y) (fun i => M.map f (m i)) := by
  exact ModuleCat.exteriorPower.desc_mk _ m

/-- `∧^1 M ≅ M` for every presheaf of modules `M`, by `m ↦ m` on each section module. Catches a
degree shift and a restriction map that is not `m ↦ m|_V` in degree one.
Catalogue: nt-def-sheaf-of-differential. -/
theorem exteriorPower_one_iso (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :
    Nonempty (M.exteriorPower 1 ≅ M) :=
  ⟨isoMk (fun X => ModuleCat.exteriorPower.iso₁ (M.obj X)) fun X Y f => by
    refine ModuleCat.exteriorPower.hom_ext (M := M.obj X) (n := 1) ?_
    ext m
    exact (congrArg (fun x => (ModuleCat.exteriorPower.iso₁ (M.obj Y)).hom x)
      (exteriorPower_map_mk M 1 f m)).trans ((ModuleCat.exteriorPower.iso₁_hom_apply _).trans
        (congrArg (fun x => M.map f x) (ModuleCat.exteriorPower.iso₁_hom_apply m).symm))⟩

/-- `∧^0 M ≅ R` (the unit presheaf of modules) for every presheaf of modules `M`. Catches a degree
shift and a carrier that is `M` itself in degree zero.
Catalogue: nt-def-sheaf-of-differential. -/
theorem exteriorPower_zero_iso (M : PresheafOfModules.{u} (R ⋙ forget₂ _ _)) :
    Nonempty (M.exteriorPower 0 ≅ unit _) :=
  ⟨isoMk (fun X => ModuleCat.exteriorPower.iso₀ (M.obj X)) fun X Y f => by
    refine ModuleCat.exteriorPower.hom_ext (M := M.obj X) (n := 0) ?_
    ext m
    exact (congrArg (fun x => (ModuleCat.exteriorPower.iso₀ (M.obj Y)).hom x)
      (exteriorPower_map_mk M 0 f m)).trans ((ModuleCat.exteriorPower.iso₀_hom_apply _).trans
        ((unit_map_one _ f).symm.trans (congrArg (fun x => (unit _).map f x)
          (ModuleCat.exteriorPower.iso₀_hom_apply m).symm)))⟩

end PresheafOfModules

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

/-- The adjunct `φ : f⁻¹O_S → O_X` of `f^#` recovers `f^#`: `f^#(s) = φ(η s)`, `η` the unit of
`f⁻¹ ⊣ f_*`. -/
theorem Hom.app_eq_adjunct (f : X ⟶ S) (V : S.Opens) (s : Γ(S, V)) :
    f.app V s = (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).homEquiv
      _ _).symm f.c).app (op (f ⁻¹ᵁ V))
        (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).unit.app
          S.presheaf).app (op V) s) := by
  have h : f.c = (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).homEquiv
      _ _ (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).homEquiv
        _ _).symm f.c) := (Equiv.apply_symm_apply _ _).symm
  rw [Adjunction.homEquiv_unit] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) s

/-- The sheafification of an `O_X`-module, viewed as a presheaf, is the module back. -/
noncomputable def sheafificationCounitIso (M : X.Modules) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      ((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
        (𝟙 X.ringCatSheaf.obj)).obj M) ≅ M :=
  haveI : IsIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit :=
    inferInstance
  (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M

/-- A universal derivation `d : M.Derivation' φ` identifies `M ⟶ M'` with `M'.Derivation' φ`,
by `g ↦ g ∘ d`. -/
noncomputable def derivationUniversalEquiv {C : Type u} [SmallCategory C]
    {S' R : Cᵒᵖ ⥤ CommRingCat.{u}} {φ : S' ⟶ R}
    {M : _root_.PresheafOfModules.{u} (R ⋙ forget₂ _ _)} {d : M.Derivation' φ} (h : d.Universal)
    (M' : _root_.PresheafOfModules.{u} (R ⋙ forget₂ _ _)) : (M ⟶ M') ≃ M'.Derivation' φ where
  toFun g := d.postcomp g
  invFun d' := h.desc d'
  left_inv _ := h.postcomp_injective _ _ (h.fac _)
  right_inv d' := h.fac d'

/-- An additive, Leibniz, natural family `d_U : O_X(U) → M(U)` that kills every `f^#(s)` kills
the whole image of the adjunct `f⁻¹O_S → O_X`: its kernel is a sub-presheaf of rings `K` through
which `f^#` factors, so the adjunct factors through `K` too. -/
theorem Hom.adjunct_app_of_app (f : X ⟶ S)
    (M : _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _))
    (d : ∀ {U : X.Opensᵒᵖ}, X.presheaf.obj U →+ M.obj U)
    (d_mul : ∀ {U : X.Opensᵒᵖ} (a b : X.presheaf.obj U), d (a * b) = a • d b + b • d a)
    (d_map : ∀ {U V : X.Opensᵒᵖ} (i : U ⟶ V) (x : X.presheaf.obj U),
      d (X.presheaf.map i x) = M.map i (d x))
    (d_app : ∀ (V : S.Opens) (s : Γ(S, V)), d (U := op (f ⁻¹ᵁ V)) (f.app V s) = 0)
    (U : X.Opensᵒᵖ)
    (b : ((TopCat.Presheaf.pullback CommRingCat.{u} f.base).obj S.presheaf).obj U) :
    d ((((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).homEquiv
      _ _).symm f.c).app U b) = 0 := by
  have d_one : ∀ {U : X.Opensᵒᵖ}, d (U := U) 1 = 0 := fun {U} => by
    have h := d_mul (U := U) 1 1
    rw [one_mul, one_smul] at h
    simpa using h
  let K : X.Opensᵒᵖ ⥤ CommRingCat.{u} :=
    { obj := fun U => CommRingCat.of
        { carrier := {a : X.presheaf.obj U | d a = 0}
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq] at *; rw [d_mul, ha, hb, smul_zero, smul_zero, add_zero]
          one_mem' := d_one
          add_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb, add_zero]
          zero_mem' := map_zero d
          neg_mem' := fun {a} ha => by
            simp only [Set.mem_ofPred_eq] at *; rw [map_neg, ha, neg_zero] : Subring _ }
      map := fun {U V} i => CommRingCat.ofHom ((X.presheaf.map i).hom.restrict _ _
          fun a (ha : d a = 0) => show d _ = 0 by rw [d_map, ha]; exact map_zero (M.map i).hom)
      map_id := fun U => by
        ext ⟨a, _⟩; exact ConcreteCategory.congr_hom (X.presheaf.map_id U) a
      map_comp := fun i j => by
        ext ⟨a, _⟩; exact ConcreteCategory.congr_hom (X.presheaf.map_comp i j) a }
  let ι : K ⟶ X.presheaf :=
    { app := fun U => CommRingCat.ofHom (Subring.subtype _)
      naturality := fun U V i => by ext ⟨a, _⟩; rfl }
  let c : S.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat.{u} f.base).obj K :=
    { app := fun V => CommRingCat.ofHom ((f.app V.unop).hom.codRestrict _
          fun s => d_app V.unop s)
      naturality := fun V W i => by
        ext s; exact Subtype.ext (ConcreteCategory.congr_hom (f.c.naturality i) s) }
  have hc : c ≫ (TopCat.Presheaf.pushforward CommRingCat.{u} f.base).map ι = f.c := by
    ext V s; rfl
  have := (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
    ).homEquiv_naturality_right_symm c ι
  rw [hc] at this
  rw [this]
  exact ((((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).homEquiv
      _ _).symm c).app U b).2

/-- On the one-point scheme `Spec B`, an additive map `δ : B → B` spreads to every open `W`:
on `W = ⊤` it is `δ` read through `Γ(Spec B, ⊤) ≅ B`, and on `W = ∅` it is zero. -/
noncomputable def onePointD {B : CommRingCat.{u}} (δ : B →+ B) (W : (Spec B).Opens) :
    Γ(Spec B, W) →+ Γ(Spec B, W) :=
  open Classical in
  if h : ⊤ ≤ W then
    ((Spec B).presheaf.map (homOfLE le_top).op).hom.toAddMonoidHom.comp
      ((ΓSpecIso B).inv.hom.toAddMonoidHom.comp (δ.comp
        ((ΓSpecIso B).hom.hom.toAddMonoidHom.comp
          ((Spec B).presheaf.map (homOfLE h).op).hom.toAddMonoidHom)))
  else 0

/-- A ring with one prime ideal has a one-point spectrum. -/
theorem subsingleton_Spec_of_primeSpectrum {B : CommRingCat.{u}}
    [Subsingleton (PrimeSpectrum B)] : Subsingleton (Spec B) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum B))

/-- On a one-point `Spec B`, an open not containing the point has zero sections. -/
theorem subsingleton_Γ_of_not_top_le {B : CommRingCat.{u}} [Subsingleton (PrimeSpectrum B)]
    {W : (Spec B).Opens} (h : ¬ ⊤ ≤ W) : Subsingleton Γ(Spec B, W) := by
  have := subsingleton_Spec_of_primeSpectrum (B := B)
  have : W = ⊥ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact h fun y _ => (Subsingleton.elim y x) ▸ hx
  subst this
  infer_instance

/-- On an empty `Spec B`, every open has zero sections. -/
theorem subsingleton_Γ_Spec_of_isEmpty {B : CommRingCat.{u}} [IsEmpty (Spec B)] (W : (Spec B).Opens) :
    Subsingleton Γ(Spec B, W) := by
  obtain rfl : W = ⊥ := by ext x; exact isEmptyElim x
  infer_instance

theorem onePointD_of_top_le {B : CommRingCat.{u}} (δ : B →+ B) {W : (Spec B).Opens}
    (h : ⊤ ≤ W) (a : Γ(Spec B, W)) :
    onePointD δ W a = (Spec B).presheaf.map (homOfLE le_top).op
      ((ΓSpecIso B).inv (δ ((ΓSpecIso B).hom ((Spec B).presheaf.map (homOfLE h).op a)))) := by
  simp [onePointD, h]

theorem Spec_presheaf_map_map {B : CommRingCat.{u}} {U V W : (Spec B).Opensᵒᵖ} (i : U ⟶ V)
    (j : V ⟶ W) (k : U ⟶ W) (a : Γ(Spec B, U.unop)) :
    (Spec B).presheaf.map j ((Spec B).presheaf.map i a) = (Spec B).presheaf.map k a := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Subsingleton.elim (i ≫ j) k]

theorem Spec_presheaf_map_self {B : CommRingCat.{u}} {U : (Spec B).Opensᵒᵖ} (i : U ⟶ U)
    (a : Γ(Spec B, U.unop)) : (Spec B).presheaf.map i a = a := by
  rw [Subsingleton.elim i (𝟙 U)]
  exact ConcreteCategory.congr_hom ((Spec B).presheaf.map_id U) a

/-- `onePointD δ` commutes with restriction. -/
theorem onePointD_map {B : CommRingCat.{u}} [Subsingleton (PrimeSpectrum B)] (δ : B →+ B)
    {W W' : (Spec B).Opens} (i : op W ⟶ op W') (a : Γ(Spec B, W)) :
    onePointD δ W' ((Spec B).presheaf.map i a) = (Spec B).presheaf.map i (onePointD δ W a) := by
  by_cases h' : ⊤ ≤ W'
  · have h : ⊤ ≤ W := h'.trans i.unop.le
    rw [onePointD_of_top_le δ h', onePointD_of_top_le δ h, Spec_presheaf_map_map,
      Spec_presheaf_map_map]
  · have := subsingleton_Γ_of_not_top_le h'
    exact Subsingleton.elim _ _

/-- `onePointD δ` is a derivation when `δ` is. -/
theorem onePointD_mul {B : CommRingCat.{u}} [Subsingleton (PrimeSpectrum B)] (δ : B →+ B)
    (hδ : ∀ x y : B, δ (x * y) = x * δ y + y * δ x) (W : (Spec B).Opens)
    (a b : Γ(Spec B, W)) : onePointD δ W (a * b) = a * onePointD δ W b + b * onePointD δ W a := by
  by_cases h : ⊤ ≤ W
  · have hre : ∀ a : Γ(Spec B, W), (Spec B).presheaf.map (homOfLE le_top).op
        ((ΓSpecIso B).inv ((ΓSpecIso B).hom ((Spec B).presheaf.map (homOfLE h).op a))) = a :=
      fun a => by rw [Iso.hom_inv_id_apply, Spec_presheaf_map_map _ _ (𝟙 _),
        Spec_presheaf_map_self]
    simp only [onePointD_of_top_le δ h, map_mul, hδ, map_add]
    rw [hre, hre]
  · have := subsingleton_Γ_of_not_top_le h
    exact Subsingleton.elim _ _

/-- `Γ(Spec ψ)` on global sections is `ψ`, through `Γ(Spec -, ⊤) ≅ -`. -/
theorem ΓSpecIso_hom_appLE_top {B K : CommRingCat.{u}} (ψ : K ⟶ B)
    (h : ⊤ ≤ Spec.map ψ ⁻¹ᵁ ⊤) (x : Γ(Spec K, ⊤)) :
    (ΓSpecIso B).hom ((Spec.map ψ).appLE ⊤ ⊤ h x) = ψ ((ΓSpecIso K).hom x) := by
  rw [Hom.appLE, ConcreteCategory.comp_apply]
  erw [Spec_presheaf_map_self]
  exact ConcreteCategory.congr_hom (ΓSpecIso_naturality ψ) x

/-- If `δ` kills `ψ : K → B` (both rings with one prime), `onePointD δ` kills `Γ(Spec ψ)`. -/
theorem onePointD_app_eq_zero {B K : CommRingCat.{u}} [Subsingleton (PrimeSpectrum B)]
    [Subsingleton (PrimeSpectrum K)] (ψ : K ⟶ B) (δ : B →+ B) (hδ : ∀ c, δ (ψ c) = 0)
    (W : (Spec K).Opens) (c : Γ(Spec K, W)) :
    onePointD δ (Spec.map ψ ⁻¹ᵁ W) ((Spec.map ψ).app W c) = 0 := by
  have := subsingleton_Spec_of_primeSpectrum (B := K)
  by_cases h : ⊤ ≤ Spec.map ψ ⁻¹ᵁ W
  · rcases isEmpty_or_nonempty (Spec B) with hB | ⟨⟨y⟩⟩
    · have := subsingleton_Γ_Spec_of_isEmpty (Spec.map ψ ⁻¹ᵁ W)
      exact Subsingleton.elim _ _
    have hW : ⊤ ≤ W := fun x _ => Subsingleton.elim ((Spec.map ψ).base y) x ▸ h (Set.mem_univ y)
    rw [onePointD_of_top_le δ h, Hom.app_eq_appLE,
      ← ConcreteCategory.comp_apply (Hom.appLE _ _ _ _), Hom.appLE_map,
      ← Hom.map_appLE (i := (homOfLE hW).op), ConcreteCategory.comp_apply,
      ΓSpecIso_hom_appLE_top, hδ, map_zero, map_zero]
    exact fun _ _ => trivial
  · have := subsingleton_Γ_of_not_top_le h
    exact Subsingleton.elim _ _

/-- The dual numbers `k[ε]` over a field have one prime ideal, `(ε)`. -/
theorem subsingleton_primeSpectrum_dualNumber_of_field (k : Type u) [Field k] :
    Subsingleton (PrimeSpectrum (DualNumber k)) := by
  have key : ∀ p : PrimeSpectrum (DualNumber k),
      p.asIdeal = IsLocalRing.maximalIdeal (DualNumber k) := fun p => by
    refine le_antisymm (IsLocalRing.le_maximalIdeal p.2.ne_top) ?_
    rw [DualNumber.maximalIdeal_eq_span_singleton_eps, Ideal.span_le, Set.singleton_subset_iff]
    exact p.2.mem_of_pow_mem 2 (by rw [pow_two, DualNumber.eps_mul_eps]; exact p.asIdeal.zero_mem)
  exact ⟨fun p q => PrimeSpectrum.ext (by rw [key, key])⟩

/-- The derivation `a + bε ↦ bε` of `k[ε]`. -/
def dualNumberDelta (k : Type u) [Field k] : DualNumber k →+ DualNumber k where
  toFun x := TrivSqZeroExt.inr x.snd
  map_zero' := by simp
  map_add' x y := by simp [add_smul]

theorem dualNumberDelta_mul (k : Type u) [Field k] (x y : DualNumber k) :
    dualNumberDelta k (x * y) = x * dualNumberDelta k y + y * dualNumberDelta k x := by
  ext <;> simp [dualNumberDelta, mul_comm]

/-- `∧^1 M ≅ M` for every sheaf of `O_X`-modules `M`. Catches a degree shift and a carrier that
forgets the module (the zero sheaf, `O_X`).
Catalogue: nt-def-sheaf-of-differential. -/
theorem Modules.exteriorPower_one_iso (M : X.Modules) : Nonempty (M.exteriorPower 1 ≅ M) := by
  obtain ⟨e⟩ := PresheafOfModules.exteriorPower_one_iso (R := X.presheaf) M.val
  exact ⟨(PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso e ≪≫
    sheafificationCounitIso M⟩

/-- `∧^0 M ≅ O_X` for every sheaf of `O_X`-modules `M`. Catches `∧^n M := M` (no exterior power
taken) and a degree shift.
Catalogue: nt-def-sheaf-of-differential. -/
theorem Modules.exteriorPower_zero_iso (M : X.Modules) :
    Nonempty (M.exteriorPower 0 ≅ SheafOfModules.unit X.ringCatSheaf) := by
  obtain ⟨e⟩ := PresheafOfModules.exteriorPower_zero_iso (R := X.presheaf) M.val
  exact ⟨(PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso e ≪≫
    sheafificationCounitIso (SheafOfModules.unit X.ringCatSheaf)⟩

/-- `∧^n M` is Mathlib's `PresheafOfModules.sheafification` of the sectionwise `∧^n`, on the
nose. Catches a carrier that is not the sheafified sectionwise exterior power (e.g. `M` itself).
Catalogue: nt-def-sheaf-of-differential. -/
theorem Modules.exteriorPower_eq_sheafification (M : X.Modules) (n : ℕ) :
    M.exteriorPower n = (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (PresheafOfModules.exteriorPower (R := X.presheaf) M.val n) := rfl

/-- The presheaf of relative differentials is Mathlib's `relativeDifferentials'` of the adjunct
`f⁻¹O_S → O_X` of `f^#`, not of any other base. Catches absolute differentials (base `ℤ`) and a
base that ignores `f`.
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.relativeDifferentialsPresheaf_eq (f : X ⟶ S) :
    f.relativeDifferentialsPresheaf =
      PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).homEquiv
          _ _).symm f.c) := rfl

/-- The universal derivation `d : O_X → Ω_{X/S}` is an `S`-derivation: `d(f^# s) = 0`. Catches
absolute differentials, which do not kill the functions pulled back from `S`.
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.relativeDifferentialsPresheaf_d_app (f : X ⟶ S) (V : S.Opens) (s : Γ(S, V)) :
    (PresheafOfModules.DifferentialsConstruction.derivation' _ :
      f.relativeDifferentialsPresheaf.Derivation' _).d (X := op (f ⁻¹ᵁ V)) (f.app V s) = 0 := by
  rw [Hom.app_eq_adjunct f V s]
  exact PresheafOfModules.Derivation'.d_app _ _

/-- The presheaf `U ↦ Ω_{O_X(U)/(id⁻¹O_X)(U)}` of the identity of `X` is zero. Catches absolute
differentials and `O_X` as the carrier.
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.relativeDifferentialsPresheaf_id_isZero (X : Scheme.{u}) :
    Limits.IsZero (𝟙 X : X ⟶ X).relativeDifferentialsPresheaf := by
  have hsurj : ∀ U : X.Opensᵒᵖ, Function.Surjective
      ((((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} (𝟙 X : X ⟶ X).base).homEquiv
        _ _).symm (𝟙 X : X ⟶ X).c).app U) := fun U b =>
    ⟨_, (Hom.app_eq_adjunct (𝟙 X) U.unop b).symm⟩
  refine (Limits.IsZero.iff_id_eq_zero _).2 (PresheafOfModules.hom_ext fun U => ?_)
  let _alg := ((((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    (𝟙 X : X ⟶ X).base).homEquiv _ _).symm (𝟙 X : X ⟶ X).c).app U).hom.toAlgebra
  have hs := KaehlerDifferential.subsingleton_of_surjective _ _ (hsurj U)
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => @Subsingleton.elim _ hs _ _)

/-- `Ω_{X/S}` is Mathlib's `PresheafOfModules.sheafification` of the presheaf
`U ↦ Ω_{O_X(U)/(f⁻¹O_S)(U)}`, on the nose. Catches a carrier that is not the sheafified presheaf
of differentials (e.g. `O_X`).
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.relativeDifferentialsSheaf_eq (f : X ⟶ S) :
    f.relativeDifferentialsSheaf = (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      f.relativeDifferentialsPresheaf := rfl

/-- The named adjunct `f⁻¹O_S → O_X` recovers `f^#`: `f^#(s) = φ(η s)` for every section `s` of
`O_S`, with `η` the unit of Mathlib's `f⁻¹ ⊣ f_*`. Catches an adjunct that is not the one of
`f^#` (e.g. an arbitrary morphism `f⁻¹O_S → O_X`).
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.inverseImageAdjunct_app_unit (f : X ⟶ S) (V : S.Opens) (s : Γ(S, V)) :
    f.app V s = f.inverseImageAdjunct.app (op (f ⁻¹ᵁ V))
      (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base).unit.app
        S.presheaf).app (op V) s) :=
  Hom.app_eq_adjunct f V s

/-- On sections, `d_{X/S}` is Mathlib's universal derivation `derivation'` of the presheaf of
relative differentials, followed by the sheafification unit. Catches `d := 0` and a `d`
that skips the sheafification unit.
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.relativeDifferentialsSheafDerivation_d (f : X ⟶ S) (U : X.Opensᵒᵖ)
    (x : X.presheaf.obj U) :
    f.relativeDifferentialsSheafDerivation.d x =
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        f.relativeDifferentialsPresheaf).app U).hom
          ((PresheafOfModules.DifferentialsConstruction.derivation' f.inverseImageAdjunct).d x) :=
  rfl

/-- `d_{X/S}` is an `S`-derivation: `d(f^# s) = 0` for every section `s` of `O_S`. Catches
absolute differentials and an adjunct that is not the one of `f^#`.
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.relativeDifferentialsSheafDerivation_d_app (f : X ⟶ S) (V : S.Opens)
    (s : Γ(S, V)) :
    f.relativeDifferentialsSheafDerivation.d (X := op (f ⁻¹ᵁ V)) (f.app V s) = 0 := by
  rw [Hom.inverseImageAdjunct_app_unit f V s]
  exact PresheafOfModules.Derivation'.d_app _ _

/-- Universal property of `(Ω_{X/S}, d_{X/S})`: for every `O_X`-module `F`, `g ↦ g ∘ d_{X/S}` is a
bijection `Hom_{O_X}(Ω_{X/S}, F) ≃ Der_S(O_X, F)` onto the derivations `O_X → F` over the adjunct
`f⁻¹O_S → O_X`. Catches the zero fallback `Ω := 0` and `d := 0`, `Ω := O_X`, absolute
differentials `Ω_{X/ℤ}`, and an adjunct that is not the one of `f^#`.
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.relativeDifferentialsSheaf_homEquiv (f : X ⟶ S) (F : X.Modules) :
    Function.Bijective fun g : f.relativeDifferentialsSheaf ⟶ F =>
      f.relativeDifferentialsSheafDerivation.postcomp
        ((SheafOfModules.forget _ ⋙
          PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).map g) := by
  have : (fun g : f.relativeDifferentialsSheaf ⟶ F =>
      f.relativeDifferentialsSheafDerivation.postcomp
        ((SheafOfModules.forget _ ⋙
          PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).map g)) =
      (PresheafOfModules.DifferentialsConstruction.derivation' f.inverseImageAdjunct).postcomp ∘
        ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ _) := by
    funext g
    change _ = (PresheafOfModules.DifferentialsConstruction.derivation' _).postcomp
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ _ g)
    refine Eq.trans ?_ (congrArg (PresheafOfModules.DifferentialsConstruction.derivation'
      f.inverseImageAdjunct).postcomp ((PresheafOfModules.sheafificationAdjunction
        (𝟙 X.ringCatSheaf.obj)).homEquiv_unit _ _ g).symm)
    rfl
  rw [this]
  exact (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _
    _).trans (derivationUniversalEquiv
      (PresheafOfModules.DifferentialsConstruction.isUniversal' _) _)).bijective

/-- `Ω_{X/X} = 0`: the differentials of the identity vanish. Catches absolute differentials
`Ω_{X/ℤ}` and `Ω := O_X`.
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.relativeDifferentialsSheaf_id_isZero (X : Scheme.{u}) :
    Limits.IsZero (𝟙 X : X ⟶ X).relativeDifferentialsSheaf :=
  Functor.map_isZero (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj))
    (Hom.relativeDifferentialsPresheaf_id_isZero X)

/-- `Ω^0_{X/S} ≅ O_X`. Catches `Ω^j := Ω` (no exterior power) and a degree shift.
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.relativeDifferentialForms_zero_iso (f : X ⟶ S) :
    Nonempty (f.relativeDifferentialForms 0 ≅ SheafOfModules.unit X.ringCatSheaf) :=
  Modules.exteriorPower_zero_iso f.relativeDifferentialsSheaf

/-- `Ω^1_{X/S} ≅ Ω_{X/S}`. Catches a degree shift `Ω^j := ∧^(j+1) Ω` and `Ω^j := O_X`.
Catalogue: nt-def-sheaf-of-differential. -/
theorem Hom.relativeDifferentialForms_one_iso (f : X ⟶ S) :
    Nonempty (f.relativeDifferentialForms 1 ≅ f.relativeDifferentialsSheaf) :=
  Modules.exteriorPower_one_iso f.relativeDifferentialsSheaf

open scoped Polynomial in
/-- The adjunct of `f : Spec R[t] → Spec R` on global sections: it sends the image `η(r)` of a
constant `r ∈ R = Γ(Spec R, ⊤)` to the constant polynomial `r ∈ R[t] = Γ(Spec R[t], ⊤)`. Catches
an adjunct that is not the one of `f^#`.
Catalogue: nt-def-sheaf-of-differential. -/
theorem inverseImageAdjunct_affineLine (R : CommRingCat.{u}) (r : R) :
    (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))).inverseImageAdjunct.app (op ⊤)
      (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))).base).unit.app
          (Spec R).presheaf).app (op ⊤) ((ΓSpecIso R).inv r)) =
      (ΓSpecIso (CommRingCat.of R[X])).inv (Polynomial.C r) :=
  (Hom.inverseImageAdjunct_app_unit _ ⊤ _).symm.trans (ConcreteCategory.congr_hom
    (ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))) r).symm

open scoped Polynomial in
/-- On `f : A¹_R = Spec R[t] → Spec R`, for any ring map `R → k` to a field, `d_{X/S}(t) ≠ 0` on
global sections and `Ω_{X/S} ≠ 0`. Proof: with `g : Spec k[ε] → A¹_R` given by `t ↦ ε`, the
derivation `a + bε ↦ bε` of `k[ε]` gives a derivation `O_X → g_* O_{Spec k[ε]}` that kills
`f⁻¹O_S` and sends `t` to `ε ≠ 0`; it factors through `d_{X/S}`. Catches the zero
fallback `Ω := 0`, `d := 0`, `Ω := O_X`, `Ω_{X/ℤ}` and a wrong adjunct.
Catalogue: nt-def-sheaf-of-differential. -/
theorem relativeDifferentialsSheaf_affineLine_of (R : CommRingCat.{u}) (k : Type u) [Field k]
    (π : R ⟶ CommRingCat.of k) :
    (Hom.relativeDifferentialsSheafDerivation
      (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])))).d
        (X := op ⊤) ((ΓSpecIso (CommRingCat.of R[X])).inv Polynomial.X) ≠ 0 ∧
      ¬ Limits.IsZero
        (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))).relativeDifferentialsSheaf := by
  let B : CommRingCat.{u} := CommRingCat.of (DualNumber k)
  have : Subsingleton (PrimeSpectrum B) := subsingleton_primeSpectrum_dualNumber_of_field k
  have : Subsingleton (PrimeSpectrum (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let ψ : CommRingCat.of k ⟶ B := CommRingCat.ofHom (algebraMap k (DualNumber k))
  let φ : CommRingCat.of R[X] ⟶ B :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (ψ.hom.comp π.hom) DualNumber.eps)
  let f := Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))
  let g := Spec.map φ
  have hgf : g ≫ f = Spec.map ψ ≫ Spec.map π := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    change Polynomial.eval₂ _ _ (Polynomial.C r) = _
    rw [Polynomial.eval₂_C]
    rfl
  let δ : B →+ B := dualNumberDelta k
  have hδ : ∀ x y : B, δ (x * y) = x * δ y + y * δ x := dualNumberDelta_mul k
  let F := (Scheme.Modules.pushforward g).obj (SheafOfModules.unit (Spec B).ringCatSheaf)
  let M : _root_.PresheafOfModules.{u} ((Spec (CommRingCat.of R[X])).presheaf ⋙ forget₂ _ _) :=
    (SheafOfModules.forget _ ⋙
    PresheafOfModules.restrictScalars (𝟙 (Spec (CommRingCat.of R[X])).ringCatSheaf.obj)).obj F
  let d : ∀ {U : (Spec (CommRingCat.of R[X])).Opensᵒᵖ},
      (Spec (CommRingCat.of R[X])).presheaf.obj U →+ M.obj U := fun {U} =>
    (onePointD δ (g ⁻¹ᵁ U.unop)).comp (g.app U.unop).hom.toAddMonoidHom
  have d_mul : ∀ {U : (Spec (CommRingCat.of R[X])).Opensᵒᵖ} (a b), d (U := U) (a * b) =
      a • d b + b • d a := fun {U} a b => by
    show onePointD δ _ (g.app _ (a * b)) = g.app _ a * onePointD δ _ (g.app _ b) +
      g.app _ b * onePointD δ _ (g.app _ a)
    rw [map_mul]
    exact onePointD_mul (B := B) δ hδ _ _ _
  have d_map : ∀ {U V : (Spec (CommRingCat.of R[X])).Opensᵒᵖ} (i : U ⟶ V) (x),
      d ((Spec (CommRingCat.of R[X])).presheaf.map i x) = M.map i (d x) := fun {U V} i x => by
    show onePointD δ _ (g.app _ _) =
      (Spec B).presheaf.map ((TopologicalSpace.Opens.map g.base).map i.unop).op
        (onePointD δ _ (g.app _ x))
    rw [← onePointD_map, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      Hom.naturality]
  have d_app : ∀ (V : (Spec R).Opens) (s : Γ(Spec R, V)),
      d (U := op (f ⁻¹ᵁ V)) (f.app V s) = 0 := fun V s => by
    show onePointD δ _ (g.app _ (f.app V s)) = 0
    have key : ∀ h : Spec B ⟶ Spec R, h = Spec.map ψ ≫ Spec.map π →
        onePointD δ (h ⁻¹ᵁ V) (h.app V s) = 0 := by
      rintro h rfl
      have hk : ∀ c, δ (ψ c) = 0 := fun c => by
        change TrivSqZeroExt.inr (TrivSqZeroExt.snd (algebraMap k (DualNumber k) c)) = 0
        rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.inr_zero]
      exact onePointD_app_eq_zero ψ δ hk (Spec.map π ⁻¹ᵁ V) ((Spec.map π).app V s)
    exact key (g ≫ f) hgf
  let D : M.Derivation' f.inverseImageAdjunct :=
    { d := d, d_mul := d_mul, d_map := d_map,
      d_app := fun {U} b => Hom.adjunct_app_of_app f M d d_mul d_map d_app U b }
  let Z : M.Derivation' f.inverseImageAdjunct :=
    { d := 0, d_mul := by simp, d_map := fun {_ _} i _ => (map_zero (M.map i).hom).symm,
      d_app := by simp }
  obtain ⟨g₀, hg₀⟩ := (Hom.relativeDifferentialsSheaf_homEquiv f F).2 D
  let t : Γ(Spec (CommRingCat.of R[X]), ⊤) := (ΓSpecIso (CommRingCat.of R[X])).inv Polynomial.X
  have htop : ⊤ ≤ g ⁻¹ᵁ ⊤ := fun _ _ => trivial
  have h2 : (ΓSpecIso B).hom ((Spec B).presheaf.map (homOfLE htop).op (g.app ⊤ t)) =
      DualNumber.eps := by
    rw [← ConcreteCategory.comp_apply]
    erw [ΓSpecIso_hom_appLE_top φ htop t]
    simp [t, φ]
  have hDt : D.d (X := op ⊤) t ≠ 0 := by
    intro h1
    change onePointD δ (g ⁻¹ᵁ ⊤) (g.app ⊤ t) = 0 at h1
    rw [onePointD_of_top_le δ htop, h2] at h1
    have h3 := congrArg
      (fun y => (ΓSpecIso B).hom ((Spec B).presheaf.map (homOfLE htop).op y)) h1
    simp only [map_zero] at h3
    rw [Spec_presheaf_map_map _ _ (𝟙 _), Spec_presheaf_map_self, Iso.inv_hom_id_apply] at h3
    have : (δ DualNumber.eps).snd = 0 := by rw [h3]; rfl
    simp [δ, dualNumberDelta] at this
  refine ⟨fun h0 => hDt ?_, fun hZ => hDt ?_⟩
  · rw [← hg₀]
    exact (congrArg (((SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
      (𝟙 (Spec (CommRingCat.of R[X])).ringCatSheaf.obj)).map g₀).app (op ⊤)).hom h0).trans
        (map_zero _)
  · obtain ⟨g₁, hg₁⟩ := (Hom.relativeDifferentialsSheaf_homEquiv f F).2 Z
    have hDZ : D = Z := by rw [← hg₀, ← hg₁, hZ.eq_of_src g₀ g₁]
    rw [hDZ]
    rfl

open scoped Polynomial in
/-- At the derivation: for `R` nontrivial and `f : Spec R[t] → Spec R`,
`d_{X/S}(t) ≠ 0` in `Γ(Ω_{X/S}, ⊤)`. Catches `d := 0`, `Ω := 0` and `Ω := O_X`.
Catalogue: nt-def-sheaf-of-differential. -/
theorem relativeDifferentialsSheafDerivation_affineLine_d_ne_zero (R : CommRingCat.{u})
    [Nontrivial R] :
    (Hom.relativeDifferentialsSheafDerivation
      (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])))).d
        (X := op ⊤) ((ΓSpecIso (CommRingCat.of R[X])).inv Polynomial.X) ≠ 0 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (R : Type u)
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  exact (relativeDifferentialsSheaf_affineLine_of R (R ⧸ m)
    (CommRingCat.ofHom (Ideal.Quotient.mk m))).1

open scoped Polynomial in
/-- `Ω_{Spec R[t]/Spec R} ≠ 0` for `R` nontrivial (it is free on `dt`). Catches
the zero fallback `Ω := 0`, `Ω_{X/X}`-style bases that kill `t`, and absolute differentials read
wrongly.
Catalogue: nt-def-sheaf-of-differential. -/
theorem relativeDifferentialsSheaf_affineLine_not_isZero (R : CommRingCat.{u}) [Nontrivial R] :
    ¬ Limits.IsZero
      (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))).relativeDifferentialsSheaf := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (R : Type u)
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  exact (relativeDifferentialsSheaf_affineLine_of R (R ⧸ m)
    (CommRingCat.ofHom (Ideal.Quotient.mk m))).2

open scoped Polynomial in
/-- At presheaf level, the presheaf `U ↦ Ω_{O_X(U)/(f⁻¹O_S)(U)}` of `Spec R[t] → Spec R`
is not zero for `R` nontrivial (its sheafification is not). Catches a zero presheaf and the
identity base `Ω_{X/X}`.
Catalogue: nt-def-sheaf-of-differential. -/
theorem relativeDifferentialsPresheaf_affineLine_not_isZero (R : CommRingCat.{u})
    [Nontrivial R] :
    ¬ Limits.IsZero
      (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))).relativeDifferentialsPresheaf :=
  fun h => relativeDifferentialsSheaf_affineLine_not_isZero R
    (Functor.map_isZero (PresheafOfModules.sheafification (𝟙 _)) h)

end AlgebraicGeometry.Scheme

