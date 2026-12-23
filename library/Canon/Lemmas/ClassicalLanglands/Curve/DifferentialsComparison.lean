import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Canon.AlgebraicGeometry.Modules.KaehlerSheaf
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Two presentations of the sheaf of differentials over an affine base

For `f : X ⟶ Spec R` the sheafification of `U ↦ Ω[Γ(X, U)⁄R]` and the sheaf of differentials of
`f⁻¹O_{Spec R} ⟶ O_X` are isomorphic, compatibly with the two universal derivations: a derivation
into a sheaf that kills `R` kills every function on the base, as these are locally fractions.

## Main results

* `AlgebraicGeometry.Scheme.DifferentialsComparison.exists_iso`,
  `AlgebraicGeometry.Scheme.DifferentialsComparison.relativeDifferentialsIso_hom_d`
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.DifferentialsComparison

variable {X : Scheme.{u}}

/-- A sheaf of modules as a presheaf of modules over the structure presheaf. -/
abbrev toPresheafModule (F : X.Modules) :
    _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
  (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).obj F

variable {S' : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S' ⟶ X.presheaf)

/-- The sheaf associated to the presheaf of differentials of a map of presheaves of rings. -/
abbrev sheafOfDifferentials : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' φ)

/-- Its derivation. -/
def sheafDerivation : (toPresheafModule (sheafOfDifferentials φ)).Derivation' φ :=
  (PresheafOfModules.DifferentialsConstruction.derivation' φ).postcomp
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app _)

/-- Maps out of the sheaf of differentials are derivations. -/
def homEquiv (F : X.Modules) :
    (sheafOfDifferentials φ ⟶ F) ≃ (toPresheafModule F).Derivation' φ :=
  let h := PresheafOfModules.DifferentialsConstruction.isUniversal' φ
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ _).trans
    { toFun := (PresheafOfModules.DifferentialsConstruction.derivation' φ).postcomp
      invFun := h.desc
      left_inv := fun _ => h.postcomp_injective _ _ (h.fac _)
      right_inv := h.fac }

theorem homEquiv_d {F : X.Modules} (g : sheafOfDifferentials φ ⟶ F) {U : X.Opensᵒᵖ}
    (a : X.presheaf.obj U) :
    (homEquiv φ F g).d a = g.app U.unop ((sheafDerivation φ).d a) := by
  change ((PresheafOfModules.DifferentialsConstruction.derivation' φ).postcomp
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ _ g)).d a = _
  refine (congrArg (fun h => ((PresheafOfModules.DifferentialsConstruction.derivation'
    φ).postcomp h).d a) ((PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.obj)).homEquiv_unit _ _ g)).trans ?_
  rfl

theorem hom_ext {F : X.Modules} {g g' : sheafOfDifferentials φ ⟶ F}
    (h : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      g.app U.unop ((sheafDerivation φ).d a) = g'.app U.unop ((sheafDerivation φ).d a)) :
    g = g' :=
  (homEquiv φ F).injective <| PresheafOfModules.Derivation.ext <| funext fun U =>
    AddMonoidHom.ext fun a => by rw [homEquiv_d, homEquiv_d]; exact h U a

theorem eq_zero_of_isUnit_smul {F : X.Modules} {W : X.Opens} {c : Γ(X, W)} (hc : IsUnit c)
    (x : Γ(F, W)) (h : c • x = 0) : x = 0 :=
  (IsUnit.smul_eq_zero hc).1 h

section InverseImage

variable {S : Scheme.{u}} (g : X ⟶ S)

/-- The adjunct `g⁻¹O_S → O_X` after the unit is `g^#`. -/
theorem inverseImageAdjunct_unit_apply (V : S.Opens) (s : Γ(S, V)) :
    g.inverseImageAdjunct.app (op (g ⁻¹ᵁ V))
      (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).unit.app
        S.presheaf).app (op V) s) = g.app V s := by
  have h : (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base).homEquiv _ _
      g.inverseImageAdjunct = g.c := Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) s

variable {φ} {M : _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat)}
  (d : M.Derivation' φ)

/-- The functions with vanishing derivative form a presheaf of rings. -/
def constants : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of
    ({ carrier := {a | d.d a = 0}
       one_mem' := d.d_one U
       mul_mem' := fun {a b} (ha : d.d a = 0) (hb : d.d b = 0) => show d.d (a * b) = 0 by
         rw [d.d_mul, ha, hb, smul_zero, smul_zero, add_zero]
       zero_mem' := map_zero d.d
       add_mem' := fun {a b} (ha : d.d a = 0) (hb : d.d b = 0) => show d.d (a + b) = 0 by
         rw [map_add, ha, hb, add_zero]
       neg_mem' := fun {a} (ha : d.d a = 0) => show d.d (-a) = 0 by rw [map_neg, ha, neg_zero] } :
      Subring (X.presheaf.obj U))
  map {U V} i := CommRingCat.ofHom ((X.presheaf.map i).hom.restrict _ _ fun a (ha : d.d a = 0) =>
    show d.d _ = 0 from (d.d_map i a).trans ((congrArg _ ha).trans (map_zero _)))
  map_id U := CommRingCat.hom_ext <| RingHom.ext fun a =>
    Subtype.ext (ConcreteCategory.congr_hom (X.presheaf.map_id U) a.1)
  map_comp i j := CommRingCat.hom_ext <| RingHom.ext fun a =>
    Subtype.ext (ConcreteCategory.congr_hom (X.presheaf.map_comp i j) a.1)

/-- The inclusion of the constants. -/
def constantsInclusion : constants d ⟶ X.presheaf where
  app _ := CommRingCat.ofHom (Subring.subtype _)

/-- A derivation that kills the functions pulled back from the base kills the image of the
inverse image of the structure sheaf of the base. -/
theorem d_inverseImageAdjunct_eq_zero
    (hd : ∀ (V : S.Opens) (s : Γ(S, V)), d.d (X := op (g ⁻¹ᵁ V)) (g.app V s) = 0)
    (U : X.Opensᵒᵖ) (b) : d.d (g.inverseImageAdjunct.app U b) = 0 := by
  let adj := TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat.{u} g.base
  let c : S.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat.{u} g.base).obj (constants d) :=
    { app := fun V => CommRingCat.ofHom ((g.app V.unop).hom.codRestrict _ fun s => hd V.unop s)
      naturality := fun _ _ i => CommRingCat.hom_ext <| RingHom.ext fun s =>
        Subtype.ext (ConcreteCategory.congr_hom (g.c.naturality i) s) }
  have hc : g.inverseImageAdjunct = (adj.homEquiv _ _).symm c ≫ constantsInclusion d :=
    (congrArg (adj.homEquiv _ _).symm (show g.c =
        c ≫ (TopCat.Presheaf.pushforward CommRingCat.{u} g.base).map (constantsInclusion d) from
      rfl)).trans (adj.homEquiv_naturality_right_symm c (constantsInclusion d))
  rw [hc]
  exact (((adj.homEquiv _ _).symm c).app U b).2

end InverseImage

variable {R : CommRingCat.{u}} (f : X ⟶ Spec R)

theorem constToPresheaf_app_apply (U : X.Opensᵒᵖ) (r : R) :
    f.constToPresheaf.app U r =
      X.presheaf.map (homOfLE le_top).op (f.appTop ((ΓSpecIso R).inv r)) :=
  rfl

theorem app_restrict_apply {D : (Spec R).Opens} (r : R) :
    f.app D ((Spec R).presheaf.map (homOfLE (le_top : D ≤ ⊤)).op ((ΓSpecIso R).inv r)) =
      f.constToPresheaf.app (op (f ⁻¹ᵁ D)) r :=
  ConcreteCategory.congr_hom (f.naturality (homOfLE (le_top : D ≤ ⊤)).op) _

/-- A function on a basic open `D(r)` becomes constant after multiplication with a power of
`r`, which is invertible there. -/
theorem exists_mul_pow_eq (r : R) (D : (Spec R).Opens) (hD : D = PrimeSpectrum.basicOpen r)
    (t : Γ(Spec R, D)) :
    ∃ (n : ℕ) (a : R), IsUnit (algebraMap R Γ(Spec R, D) r) ∧
      t * algebraMap R Γ(Spec R, D) r ^ n = algebraMap R Γ(Spec R, D) a := by
  have : IsLocalization.Away r Γ(Spec R, D) := by
    subst hD
    let D : (Spec R).Opens := PrimeSpectrum.basicOpen r
    exact (inferInstance : IsLocalization.Away r Γ(Spec R, D))
  obtain ⟨n, a, hn⟩ := IsLocalization.Away.surj r t
  exact ⟨n, a, IsLocalization.Away.algebraMap_isUnit r, hn⟩

/-- A derivation into a sheaf that kills `R` kills the functions pulled back from `Spec R`. -/
theorem d_app_eq_zero {F : X.Modules}
    (d : (toPresheafModule F).Derivation' f.constToPresheaf) (V : (Spec R).Opens)
    (s : Γ(Spec R, V)) : d.d (X := op (f ⁻¹ᵁ V)) (f.app V s) = 0 := by
  let ι := {g : R // PrimeSpectrum.basicOpen g ≤ V}
  let D : ι → (Spec R).Opens := fun g => PrimeSpectrum.basicOpen g.1
  have hcov : f ⁻¹ᵁ V ≤ ⨆ g, f ⁻¹ᵁ D g := fun x hx => by
    obtain ⟨_, ⟨g, rfl⟩, hg, hle⟩ :=
      Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hx
    exact Opens.mem_iSup.2 ⟨⟨g, hle⟩, hg⟩
  let F' : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨F.presheaf, F.isSheaf⟩
  refine F'.eq_of_locally_eq' (fun g => f ⁻¹ᵁ D g) (f ⁻¹ᵁ V)
    (fun g => homOfLE (f.preimage_mono g.2)) hcov _ _ fun g => ?_
  refine Eq.trans ?_ (map_zero _).symm
  refine (d.d_map (homOfLE (f.preimage_mono g.2)).op (f.app V s)).symm.trans ?_
  obtain ⟨t, ht⟩ : ∃ t : Γ(Spec R, D g), t = (Spec R).presheaf.map (homOfLE g.2).op s := ⟨_, rfl⟩
  have hres : X.presheaf.map (homOfLE (f.preimage_mono g.2)).op (f.app V s) = f.app (D g) t := by
    rw [ht]
    exact (ConcreteCategory.congr_hom (f.naturality (homOfLE g.2).op) s).symm
  refine (congrArg _ hres).trans ?_
  obtain ⟨n, a, hu, hn⟩ := exists_mul_pow_eq g.1 (D g) rfl t
  have hconst : ∀ r : R, d.d (X := op (f ⁻¹ᵁ D g)) (f.app (D g) (algebraMap R _ r)) = 0 :=
    fun r => (congrArg _ (app_restrict_apply f r)).trans (d.d_app r)
  have hunit : IsUnit (f.app (D g) (algebraMap R Γ(Spec R, D g) g.1) ^ n) :=
    (hu.map (f.app (D g)).hom).pow n
  have hpow : d.d (X := op (f ⁻¹ᵁ D g))
      (f.app (D g) (algebraMap R Γ(Spec R, D g) g.1) ^ n) = 0 := by
    rw [← map_pow, ← map_pow]
    exact hconst _
  have hmul := d.d_mul (X := op (f ⁻¹ᵁ D g)) (f.app (D g) t)
    (f.app (D g) (algebraMap R Γ(Spec R, D g) g.1) ^ n)
  rw [hpow, smul_zero, zero_add, ← map_pow, ← map_mul, hn, hconst, map_pow] at hmul
  exact eq_zero_of_isUnit_smul hunit _ hmul.symm

/-- The derivation of the sheaf of differentials of `f⁻¹O_{Spec R}`, as a derivation over `R`. -/
def overBaseRing :
    (toPresheafModule f.relativeDifferentialsSheaf).Derivation' f.constToPresheaf :=
  PresheafOfModules.Derivation'.mk
    (fun U => ModuleCat.Derivation.mk (fun a => f.relativeDifferentialsSheafDerivation.d a)
      (fun a b => map_add _ a b) (fun a b => f.relativeDifferentialsSheafDerivation.d_mul a b)
      fun r => (congrArg _ (constToPresheaf_app_apply f U r)).trans
        ((f.relativeDifferentialsSheafDerivation.d_map
          (homOfLE (le_top : U.unop ≤ ⊤)).op _).trans
          ((congrArg _ ((congrArg _ (inverseImageAdjunct_unit_apply f ⊤ _).symm).trans
            (f.relativeDifferentialsSheafDerivation.d_app _))).trans (map_zero _))))
    fun _ _ i a => f.relativeDifferentialsSheafDerivation.d_map i a

/-- The derivation of the sheafified differentials over `R`, as a derivation over
`f⁻¹O_{Spec R}`. -/
def overInverseImage :
    (toPresheafModule (sheafOfDifferentials f.constToPresheaf)).Derivation'
      f.inverseImageAdjunct :=
  PresheafOfModules.Derivation'.mk
    (fun U => ModuleCat.Derivation.mk (fun a => (sheafDerivation f.constToPresheaf).d a)
      (fun a b => map_add _ a b) (fun a b => (sheafDerivation f.constToPresheaf).d_mul a b)
      fun b => d_inverseImageAdjunct_eq_zero f (sheafDerivation f.constToPresheaf)
        (d_app_eq_zero f (sheafDerivation f.constToPresheaf)) U b)
    fun _ _ i a => (sheafDerivation f.constToPresheaf).d_map i a

/-- The sheaf of differentials over `R` is the sheaf of differentials of `f`, by an isomorphism
carrying one derivation to the other. -/
theorem exists_iso : ∃ e : relativeDifferentials f ≅ f.relativeDifferentialsSheaf,
    ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      e.hom.app U.unop ((sheafDerivation f.constToPresheaf).d a) =
        f.relativeDifferentialsSheafDerivation.d a := by
  let hom := (homEquiv f.constToPresheaf f.relativeDifferentialsSheaf).symm (overBaseRing f)
  let inv := (homEquiv f.inverseImageAdjunct (sheafOfDifferentials f.constToPresheaf)).symm
    (overInverseImage f)
  have hhom : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      hom.app U.unop ((sheafDerivation f.constToPresheaf).d a) =
        f.relativeDifferentialsSheafDerivation.d a := fun U a =>
    (homEquiv_d _ hom a).symm.trans
      (PresheafOfModules.Derivation.congr_d (Equiv.apply_symm_apply _ _) a)
  have hinv : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      inv.app U.unop (f.relativeDifferentialsSheafDerivation.d a) =
        (sheafDerivation f.constToPresheaf).d a := fun U a =>
    (homEquiv_d _ inv a).symm.trans
      (PresheafOfModules.Derivation.congr_d (Equiv.apply_symm_apply _ _) a)
  refine ⟨⟨hom, inv, hom_ext _ fun U a => ?_, hom_ext _ fun U a => ?_⟩, hhom⟩
  · exact (congrArg (inv.app U.unop) (hhom U a)).trans (hinv U a)
  · exact (congrArg (hom.app U.unop) (hinv U a)).trans (hhom U a)

/-- The isomorphism of `exists_iso`; by `hom_ext` it is the only map carrying one derivation to
the other. -/
def relativeDifferentialsIso : relativeDifferentials f ≅ f.relativeDifferentialsSheaf :=
  (exists_iso f).choose

theorem relativeDifferentialsIso_hom_d (U : X.Opensᵒᵖ) (a : X.presheaf.obj U) :
    (relativeDifferentialsIso f).hom.app U.unop ((sheafDerivation f.constToPresheaf).d a) =
      f.relativeDifferentialsSheafDerivation.d a :=
  (exists_iso f).choose_spec U a

end AlgebraicGeometry.Scheme.DifferentialsComparison

end
