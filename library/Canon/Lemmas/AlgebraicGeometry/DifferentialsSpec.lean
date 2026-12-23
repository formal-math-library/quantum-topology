import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Differentials of an affine scheme

For a map of commutative rings `R → A`, the sheaf of relative differentials of `Spec A → Spec R`
is the quasi-coherent sheaf of the module `Ω[A⁄R]`; in particular its global sections are `Ω[A⁄R]`.
-/

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {R A : CommRingCat.{u}} (φ : R ⟶ A)

/-- The ring map `A → O(U)` on `Spec A`. -/
noncomputable abbrev specToSections (U : (Spec A).Opens) : A ⟶ Γ(Spec A, U) :=
  (ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op

/-- The basic open `D(g)` of `Spec A`. -/
noncomputable abbrev specBasicOpen (g : A) : (Spec A).Opens := PrimeSpectrum.basicOpen g

/-- The presheaf `U ↦ Ω[O(U)⁄R]` on `Spec A`. -/
noncomputable abbrev specDifferentialsPresheaf :=
  PresheafOfModules.DifferentialsConstruction.relativeDifferentials'
    (Hom.constToPresheaf (Spec.map φ))

theorem constToPresheaf_specMap_app (U : (Spec A).Opens) :
    𝟙 R ≫ (Hom.constToPresheaf (Spec.map φ)).app (op U) = φ ≫ specToSections U := by
  simp only [Hom.constToPresheaf, specToSections, Category.id_comp]
  rw [← Category.assoc φ, ΓSpecIso_inv_naturality, Category.assoc]

/-- The map `Ω[A⁄R] → Ω[O(U)⁄R]`. -/
noncomputable def kaehlerToSectionsPresheaf (U : (Spec A).Opens) :
    CommRingCat.KaehlerDifferential φ ⟶
      (ModuleCat.restrictScalars (specToSections U).hom).obj
        ((specDifferentialsPresheaf φ).obj (op U)) :=
  CommRingCat.KaehlerDifferential.map (constToPresheaf_specMap_app φ U)

/-- The map `Ω[A⁄R] → Γ(U, Ω_{Spec A/R})`. -/
noncomputable def kaehlerToSections (U : (Spec A).Opens) :
    CommRingCat.KaehlerDifferential φ ⟶
      (modulesSpecToSheaf.obj (relativeDifferentials (Spec.map φ))).presheaf.obj (op U) :=
  ModuleCat.ofHom (Y := (modulesSpecToSheaf.obj (relativeDifferentials (Spec.map φ))).presheaf.obj
      (op U))
    { toFun := fun x => (toSheafify (Opens.grothendieckTopology (Spec A))
        (specDifferentialsPresheaf φ).presheaf).app (op U) (kaehlerToSectionsPresheaf φ U x)
      map_add' := fun x y => by
        erw [map_add, map_add]
        rfl
      map_smul' := fun a x => by
        erw [map_smul]
        exact (((PresheafOfModules.sheafificationAdjunction (𝟙 (Spec A).ringCatSheaf.obj)).unit.app
          (specDifferentialsPresheaf φ)).app (op U)).hom.map_smul (specToSections U a)
            (kaehlerToSectionsPresheaf φ U x) }

theorem kaehlerToSectionsPresheaf_res {U V : (Spec A).Opens} (i : V ⟶ U)
    (x : CommRingCat.KaehlerDifferential φ) :
    (specDifferentialsPresheaf φ).map i.op (kaehlerToSectionsPresheaf φ U x) =
      kaehlerToSectionsPresheaf φ V x := by
  let _ : Algebra R A := φ.hom.toAlgebra
  have hs : ∀ a : A, (Spec A).presheaf.map i.op (specToSections U a) = specToSections V a :=
    fun a => by
      rw [← ConcreteCategory.comp_apply]
      simp only [specToSections, Category.assoc, ← Functor.map_comp]
      rfl
  have hD : ∀ (W : (Spec A).Opens) (b : A),
      kaehlerToSectionsPresheaf φ W (CommRingCat.KaehlerDifferential.d b) =
        CommRingCat.KaehlerDifferential.d (f := (Hom.constToPresheaf (Spec.map φ)).app (op W))
          (specToSections W b) :=
    fun W b => CommRingCat.KaehlerDifferential.map_d (constToPresheaf_specMap_app φ W) b
  let f : CommRingCat.KaehlerDifferential φ →+ (specDifferentialsPresheaf φ).obj (op V) :=
    ((specDifferentialsPresheaf φ).map i.op).hom.toAddMonoidHom.comp
      (kaehlerToSectionsPresheaf φ U).hom.toAddMonoidHom
  let g : CommRingCat.KaehlerDifferential φ →+ (specDifferentialsPresheaf φ).obj (op V) :=
    (kaehlerToSectionsPresheaf φ V).hom.toAddMonoidHom
  change f x = g x
  have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine (congrArg ((specDifferentialsPresheaf φ).map i.op).hom (hD U b)).trans ?_
    refine (PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d _ i.op
      (specToSections U b)).trans ?_
    exact (congrArg _ (hs b)).trans (hD V b).symm
  | zero => exact (map_zero f).trans (map_zero g).symm
  | add y z _ _ hy hz => exact (map_add f y z).trans ((congrArg₂ (· + ·) hy hz).trans
      (map_add g y z).symm)
  | smul a y _ hy =>
    refine (congrArg ((specDifferentialsPresheaf φ).map i.op).hom
      ((kaehlerToSectionsPresheaf φ U).hom.map_smul a y)).trans ?_
    refine ((specDifferentialsPresheaf φ).map_smul i.op (specToSections U a) _).trans ?_
    refine Eq.trans ?_ ((kaehlerToSectionsPresheaf φ V).hom.map_smul a y).symm
    exact congrArg₂ (· • ·) (hs a) hy

theorem kaehlerToSections_res {U V : (Spec A).Opens} (i : V ⟶ U) :
    kaehlerToSections φ U ≫
        (modulesSpecToSheaf.obj (relativeDifferentials (Spec.map φ))).presheaf.map i.op =
      kaehlerToSections φ V := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine Eq.trans (ConcreteCategory.congr_hom ((toSheafify (Opens.grothendieckTopology (Spec A))
    (specDifferentialsPresheaf φ).presheaf).naturality i.op) _).symm ?_
  exact congrArg _ (kaehlerToSectionsPresheaf_res φ i x)

/-- The comparison map `Ω[A⁄R]~ → Ω_{Spec A/R}`. -/
noncomputable def tildeToRelativeDifferentials :
    tilde (CommRingCat.KaehlerDifferential φ) ⟶ relativeDifferentials (Spec.map φ) :=
  tilde.map (kaehlerToSections φ ⊤) ≫ Modules.fromTildeΓ _

theorem toOpen_tildeToRelativeDifferentials (U : (Spec A).Opens) :
    tilde.toOpen _ U ≫ (modulesSpecToSheaf.map (tildeToRelativeDifferentials φ)).1.app (op U) =
      kaehlerToSections φ U := by
  rw [tildeToRelativeDifferentials, Functor.map_comp]
  erw [tilde.toOpen_map_app_assoc, Modules.toOpen_fromTildeΓ_app]
  exact kaehlerToSections_res φ _

theorem isLocalizedModule_kaehlerToSectionsPresheaf (g : A) :
    IsLocalizedModule.Away g
      (kaehlerToSectionsPresheaf φ (specBasicOpen g)).hom := by
  let D : (Spec A).Opens := specBasicOpen g
  let ψ := (Hom.constToPresheaf (Spec.map φ)).app (op D)
  let _ : Algebra R A := φ.hom.toAlgebra
  let _ : Algebra R Γ(Spec A, D) := ψ.hom.toAlgebra
  have : IsScalarTower R A Γ(Spec A, D) := IsScalarTower.of_algebraMap_eq' <| by
    exact congrArg CommRingCat.Hom.hom
      (Category.id_comp ψ ▸ constToPresheaf_specMap_app φ D)
  have h := KaehlerDifferential.isLocalizedModule_map (R := R) (S := A) (T := Γ(Spec A, D))
    (Submonoid.powers g)
  have e : ∀ x, (kaehlerToSectionsPresheaf φ D).hom x =
      KaehlerDifferential.map R R A Γ(Spec A, D) x := fun x => by
    have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact (CommRingCat.KaehlerDifferential.map_d (constToPresheaf_specMap_app φ D) b).trans
        (KaehlerDifferential.map_D R R A Γ(Spec A, D) b).symm
    | zero => exact (map_zero (kaehlerToSectionsPresheaf φ D).hom).trans (map_zero _).symm
    | add y z _ _ hy hz =>
      exact (map_add (kaehlerToSectionsPresheaf φ D).hom y z).trans
        ((congrArg₂ (· + ·) hy hz).trans (map_add _ y z).symm)
    | smul a y _ hy =>
      exact (map_smul (kaehlerToSectionsPresheaf φ D).hom a y).trans
        ((congrArg (specToSections D a • ·) hy).trans
          (((KaehlerDifferential.map R R A Γ(Spec A, D)).map_smul a y).trans
            (algebraMap_smul Γ(Spec A, D) a _).symm).symm)
  let L : Ω[Γ(Spec A, D)⁄R] ≃ₗ[A] (ModuleCat.restrictScalars (specToSections D).hom).obj
      ((specDifferentialsPresheaf φ).obj (op D)) :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => (algebraMap_smul Γ(Spec A, D) a x).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : (kaehlerToSectionsPresheaf φ D).hom =
      L.toLinearMap ∘ₗ KaehlerDifferential.map R R A Γ(Spec A, D) := LinearMap.ext e
  exact this ▸ @IsLocalizedModule.of_linearEquiv _ _ (Submonoid.powers g) _ _ _ _ _ _ _ _ _
    (KaehlerDifferential.map R R A Γ(Spec A, D)) L h

/-- A power of `g` acts injectively on the sections over `U ≤ D(g)`. -/
theorem Modules.eq_of_pow_smul_eq {M : (Spec A).Modules} {U : (Spec A).Opens} {g : A} {n : ℕ}
    (hU : U ≤ specBasicOpen g) {x y : Γ(M, U)} (h : g ^ n • x = g ^ n • y) : x = y :=
  (M.isSMulRegular_of_le_basicOpen hU).pow n h

/-- A morphism of modules on `Spec A` is `A`-linear on sections. -/
theorem Modules.app_smul_Spec {M M' : (Spec A).Modules} (ψ : M ⟶ M') {U : (Spec A).Opens}
    (a : A) (x : Γ(M, U)) : ψ.app U (a • x) = a • ψ.app U x := by
  rw [smul_Spec_def, smul_Spec_def, Modules.Hom.app_smul]

/-- A morphism out of `N~` is an isomorphism if an element of `N` whose image vanishes is zero
near each point and if every section is, near each point, the image of a fraction. -/
theorem Modules.isIso_of_tilde {N : ModuleCat.{u} A} {M : (Spec A).Modules} (ψ : tilde N ⟶ M)
    (inj : ∀ (g : A) (n : N), ψ.app (specBasicOpen g) (tilde.toOpen N _ n) = 0 →
      ∀ pt ∈ (specBasicOpen g), ∃ g' : A,
        pt ∈ (specBasicOpen g') ∧
        specBasicOpen g' ≤ specBasicOpen g ∧
        tilde.toOpen N (specBasicOpen g') n = 0)
    (surj : ∀ (U : (Spec A).Opens) (s : Γ(M, U)), ∀ pt ∈ U,
      ∃ (g : A) (n : N) (k : ℕ) (hle : specBasicOpen g ≤ U),
        pt ∈ (specBasicOpen g) ∧
        g ^ k • M.presheaf.map (homOfLE hle).op s =
          ψ.app (specBasicOpen g) (tilde.toOpen N (specBasicOpen g) n)) :
    IsIso ψ := by
  suffices h : IsIso ((SheafOfModules.toSheaf (Spec A).ringCatSheaf).map ψ) from
    @isIso_of_reflects_iso _ _ _ _ _ _ ψ (Modules.toPresheaf (Spec A))
      ((sheafToPresheaf _ _).map_isIso ((SheafOfModules.toSheaf (Spec A).ringCatSheaf).map ψ)) _
  refine (Sheaf.isLocallyBijective_iff_isIso
    ((SheafOfModules.toSheaf (Spec A).ringCatSheaf).map ψ)).1 ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro ⟨U⟩ (x : Γ(tilde N, U)) (y : Γ(tilde N, U)) (hxy : ψ.app U x = ψ.app U y) pt hpt
    obtain ⟨_, ⟨g, rfl⟩, hg, hle⟩ :=
      Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hpt
    let D : (Spec A).Opens := specBasicOpen g
    let ρ := (tilde N).presheaf.map (homOfLE (show D ≤ U from hle)).op
    have hz : ψ.app D (ρ (x - y)) = 0 := by
      have hnat : ψ.app D (ρ (x - y)) =
          M.presheaf.map (homOfLE (show D ≤ U from hle)).op (ψ.app U (x - y)) :=
        NatTrans.naturality_apply ψ.mapPresheaf (homOfLE (show D ≤ U from hle)).op (x - y)
      rw [hnat, map_sub (ψ.app U).hom, hxy, sub_self, map_zero]
    obtain ⟨⟨n, ⟨_, k, rfl⟩⟩, hn : g ^ k • ρ (x - y) = tilde.toOpen N D n⟩ :=
      IsLocalizedModule.surj (Submonoid.powers g) (tilde.toOpen N D).hom (ρ (x - y))
    obtain ⟨g', hg', hle', h0⟩ := inj g n (by rw [← hn, app_smul_Spec, hz, smul_zero]) pt hg
    refine ⟨specBasicOpen g', homOfLE (hle'.trans hle), ?_, hg'⟩
    have h1 := congrArg ((tilde N).presheaf.map (homOfLE hle').op) hn
    rw [map_smul_Spec] at h1
    erw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1
    have h2 := eq_of_pow_smul_eq (M := tilde N) (n := k) hle'
      (y := (0 : Γ(tilde N, specBasicOpen g')))
      ((h1.trans h0).trans (smul_zero (A := Γ(tilde N, specBasicOpen g')) (g ^ k)).symm)
    exact sub_eq_zero.1 ((map_sub _ x y).symm.trans h2)
  · intro U (s : Γ(M, U)) pt hpt
    obtain ⟨g, n, k, hle, hg, h⟩ := surj U s pt hpt
    let D : (Spec A).Opens := specBasicOpen g
    obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).1
      (IsLocalizedModule.map_units (tilde.toOpen N D).hom
        (⟨g ^ k, k, rfl⟩ : Submonoid.powers g))).2 (tilde.toOpen N D n)
    refine ⟨D, homOfLE hle, ⟨y, ?_⟩, hg⟩
    refine eq_of_pow_smul_eq (M := M) (n := k) le_rfl ?_
    refine (app_smul_Spec ψ (g ^ k) y).symm.trans ?_
    exact (congrArg (ψ.app D) hy).trans h.symm

/-- The sheaf of relative differentials of `Spec A → Spec R` is the quasi-coherent sheaf of the
module `Ω[A⁄R]`. -/
theorem isIso_tildeToRelativeDifferentials : IsIso (tildeToRelativeDifferentials φ) := by
  let N := CommRingCat.KaehlerDifferential φ
  let η := toSheafify (Opens.grothendieckTopology (Spec A))
    (specDifferentialsPresheaf φ).presheaf
  have key : ∀ (U : (Spec A).Opens) (x : N),
      (tildeToRelativeDifferentials φ).app U (tilde.toOpen N U x) =
      η.app (op U) (kaehlerToSectionsPresheaf φ U x) :=
    fun U x => ConcreteCategory.congr_hom (toOpen_tildeToRelativeDifferentials φ U) x
  refine Modules.isIso_of_tilde _ (fun g n h0 pt hg => ?_) (fun U s pt hpt => ?_)
  · have h1 : η.app _ (kaehlerToSectionsPresheaf φ _ n) = η.app _ 0 :=
      (key _ n).symm.trans (h0.trans (map_zero (η.app _).hom).symm)
    obtain ⟨V, i, hi, hptV⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology (Spec A)) η _ _ h1 pt hg
    obtain ⟨_, ⟨g', rfl⟩, hg', hle'⟩ :=
      Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hptV
    let D' : (Spec A).Opens := specBasicOpen g'
    have hn' : kaehlerToSectionsPresheaf φ D' n = 0 := by
      refine (kaehlerToSectionsPresheaf_res φ (homOfLE hle' ≫ i) n).symm.trans ?_
      refine (ConcreteCategory.congr_hom ((specDifferentialsPresheaf φ).presheaf.map_comp
        i.op (homOfLE hle').op) _).trans ?_
      exact (congrArg ((specDifferentialsPresheaf φ).presheaf.map (homOfLE hle').op) hi).trans
        ((congrArg _ (map_zero ((specDifferentialsPresheaf φ).presheaf.map i.op).hom)).trans
          (map_zero _))
    have := isLocalizedModule_kaehlerToSectionsPresheaf φ g'
    obtain ⟨m, hm⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g')
      (kaehlerToSectionsPresheaf φ D').hom).1 hn'
    exact ⟨g', hg', hle'.trans i.le, (IsLocalizedModule.eq_zero_iff (Submonoid.powers g')
      (tilde.toOpen N D').hom).2 ⟨m, hm⟩⟩
  · obtain ⟨V, i, ⟨p, hp⟩, hptV⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology (Spec A)) η s pt hpt
    obtain ⟨_, ⟨g, rfl⟩, hg, hle⟩ :=
      Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hptV
    let D : (Spec A).Opens := specBasicOpen g
    have := isLocalizedModule_kaehlerToSectionsPresheaf φ g
    obtain ⟨⟨n, ⟨_, k, rfl⟩⟩, hn⟩ := IsLocalizedModule.surj (Submonoid.powers g)
      (kaehlerToSectionsPresheaf φ D).hom
      ((specDifferentialsPresheaf φ).presheaf.map (homOfLE hle).op p)
    refine ⟨g, n, k, hle.trans i.le, hg, ?_⟩
    let Ω' := relativeDifferentials (Spec.map φ)
    have hp' : η.app (op D) ((specDifferentialsPresheaf φ).presheaf.map (homOfLE hle).op p) =
        Ω'.presheaf.map (homOfLE (hle.trans i.le)).op s :=
      (NatTrans.naturality_apply η (homOfLE hle).op p).trans <|
        (congrArg _ hp).trans
          (ConcreteCategory.congr_hom (Ω'.presheaf.map_comp i.op (homOfLE hle).op) s).symm
    refine Eq.trans ?_ ((key D n).trans rfl).symm
    refine Eq.trans (congrArg (g ^ k • ·) hp'.symm) ?_
    refine Eq.trans ?_ (congrArg (η.app (op D)) hn)
    exact ((((PresheafOfModules.sheafificationAdjunction (𝟙 (Spec A).ringCatSheaf.obj)).unit.app
      (specDifferentialsPresheaf φ)).app (op D)).hom.map_smul (specToSections D (g ^ k))
        ((specDifferentialsPresheaf φ).presheaf.map (homOfLE hle).op p)).symm

/-- The global sections of the sheaf of relative differentials of `Spec A → Spec R` are
`Ω[A⁄R]`. -/
theorem isIso_kaehlerToSections_top : IsIso (kaehlerToSections φ ⊤) := by
  have := isIso_tildeToRelativeDifferentials φ
  rw [← toOpen_tildeToRelativeDifferentials φ ⊤]
  exact IsIso.comp_isIso' inferInstance
    (moduleSpecΓFunctor.map_isIso (tildeToRelativeDifferentials φ))

/-- `Ω_{Spec A/R} ≅ Ω[A⁄R]~`, and its global sections are `Ω[A⁄R]`. -/
theorem nonempty_relativeDifferentials_iso_tilde :
    Nonempty (relativeDifferentials (Spec.map φ) ≅ tilde (CommRingCat.KaehlerDifferential φ)) ∧
      Nonempty ((moduleSpecΓFunctor (R := A)).obj (relativeDifferentials (Spec.map φ)) ≅
        CommRingCat.KaehlerDifferential φ) := by
  have := isIso_tildeToRelativeDifferentials φ
  have := isIso_kaehlerToSections_top φ
  exact ⟨⟨(asIso (tildeToRelativeDifferentials φ)).symm⟩,
    ⟨(asIso (kaehlerToSections φ ⊤)).symm⟩⟩

end AlgebraicGeometry.Scheme
