import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Twist
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Flat.Basic

/-!
# Examples around K-flat complexes of sheaves of modules

The functions on the point `Spec 𝔽₂` of `Spec ℤ` give a quasi-coherent sheaf whose global
sections, as a complex in degree zero, are not K-flat.  The functions on the infinite disjoint
union of the `Spec ℤ/2ⁿ` give a sheaf on `Spec ℤ` that is not quasi-coherent: the global function
`1` dies where `2` is invertible without being killed by a power of `2`.  The cone of its
identity has K-flat sections and terms that are not all quasi-coherent.

## Main results

* `CochainComplex.IsKFlat.cone_id`
* `AlgebraicGeometry.KFlatExamples.isQuasicoherent_pointSheaf`,
  `AlgebraicGeometry.KFlatExamples.not_isKFlat_pointSections`
* `AlgebraicGeometry.KFlatExamples.not_isQuasicoherent_cone`
-/

open CategoryTheory Limits MonoidalCategory Opposite HomologicalComplex

noncomputable section

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R]

/-- The cone of the identity of any complex of modules is K-flat. -/
theorem IsKFlat.cone_id (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (CochainComplex.mappingCone (𝟙 K)).IsKFlat := by
  intro L _ _
  have h : QuasiIso (CochainComplex.leftMap (curriedTensor (ModuleCat.{u} R)) L (𝟙 K)) := by
    have e : CochainComplex.leftMap (curriedTensor (ModuleCat.{u} R)) L (𝟙 K) = 𝟙 _ :=
      HomologicalComplex.hom_ext _ _ fun n ↦ mapBifunctor.hom_ext fun p q h ↦ by simp
    rw [e]
    infer_instance
  exact fun n ↦ ((quasiIso_iff_acyclic_mappingCone _).1 h n).of_iso (mapBifunctorConeIso _ L (𝟙 K))

end CochainComplex

namespace ModuleCat

variable {R S : Type} [CommRing R] [CommRing S]

/-- The module `ℤ/4` over a ring mapping to it. -/
abbrev fourModule (ψ : R →+* ZMod 4) : ModuleCat.{0} R :=
  (restrictScalars ψ).obj (ModuleCat.of (ZMod 4) (ZMod 4))

/-- Four times the identity of `ℤ/4` vanishes. -/
theorem nsmul_two_nsmul_two (ψ : R →+* ZMod 4) :
    ((2 : ℕ) • 𝟙 (fourModule ψ)) ≫ ((2 : ℕ) • 𝟙 (fourModule ψ)) = 0 := by
  ext (x : ZMod 4)
  change 2 • (2 • x) = (0 : ZMod 4)
  revert x
  decide

/-- The unbounded complex `⋯ → ℤ/4 → ℤ/4 → ⋯` of multiplications by two. -/
def doublingComplex (ψ : R →+* ZMod 4) : CochainComplex (ModuleCat.{0} R) ℤ where
  X _ := fourModule ψ
  d i j := if i + 1 = j then (2 : ℕ) • 𝟙 _ else 0
  shape i j h := if_neg h
  d_comp_d' i j k hij hjk := by
    rw [if_pos (show i + 1 = j from hij), if_pos (show j + 1 = k from hjk)]
    exact nsmul_two_nsmul_two ψ

/-- Multiplication by two on `ℤ/4` is exact. -/
theorem acyclic_doublingComplex (ψ : R →+* ZMod 4) : (doublingComplex ψ).Acyclic := by
  intro n
  rw [exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro (x : ZMod 4) hx
  have hd : ∀ i j, i + 1 = j → ((doublingComplex ψ).d i j).hom =
      ((2 : ℕ) • 𝟙 (fourModule ψ) : fourModule ψ ⟶ fourModule ψ).hom := fun i j h ↦
    congrArg ModuleCat.Hom.hom (if_pos h)
  have hx' : 2 • x = (0 : ZMod 4) := Eq.trans (congr($(hd n (n + 1) rfl) x)).symm hx
  obtain ⟨y, hy⟩ : ∃ y : ZMod 4, 2 • y = x := by
    clear hd hx
    revert x
    decide
  exact ⟨y, (congr($(hd (n - 1) n (by omega)) y)).trans hy⟩

/-- A ring of characteristic two that maps to `ℤ/2`, as a module in degree zero over a ring that
maps to `ℤ/4` compatibly, is not K-flat. -/
theorem not_isKFlat_restrict_unit (φ : R →+* S) (ψ : R →+* ZMod 4) (χ : S →+* ZMod 2)
    (h : χ.comp φ = (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).comp ψ) (h2 : (2 : S) = 0) :
    ¬ (CochainComplex.restrict φ (HomologicalComplex.tensorUnit (ModuleCat.{0} S)
      (ComplexShape.up ℤ))).IsKFlat := by
  intro hK
  let L := doublingComplex ψ
  have hE : ∀ n, (CochainComplex.extend φ L).ExactAt n := fun n ↦ by
    have h' : (CochainComplex.restrict φ (CochainComplex.extend φ L)).ExactAt n :=
      ((hK L (acyclic_doublingComplex ψ) n).of_iso
        (CochainComplex.tensorExtendScalarsIso φ _ L).symm).of_iso
          (((ModuleCat.restrictScalars φ).mapHomologicalComplex _).mapIso
            (HomologicalComplex.leftUnitor (CochainComplex.extend φ L)))
    exact (ShortComplex.exact_map_iff_of_faithful _ (ModuleCat.restrictScalars φ)).1 h'
  have h0 : ∀ {M N : ModuleCat.{0} S} (f : M ⟶ N), (2 : ℕ) • f = 0 := fun f ↦ by
    ext x
    change 2 • f x = 0
    rw [← Nat.cast_smul_eq_nsmul S, Nat.cast_two, h2, zero_smul]
  have hd : ∀ i j, (CochainComplex.extend φ L).d i j = 0 := fun i j ↦ by
    change (extendScalars φ).map (L.d i j) = 0
    by_cases hij : i + 1 = j
    · subst hij
      exact (congrArg (extendScalars φ).map
        (show L.d i (i + 1) = (2 : ℕ) • 𝟙 (fourModule ψ) from if_pos rfl)).trans
          (((extendScalars φ).map_nsmul (n := 2) (f := 𝟙 (fourModule ψ))).trans (h0 _))
    · rw [L.shape i j (by simpa using hij), Functor.map_zero]
  have hZ : IsZero ((CochainComplex.extend φ L).X 0) :=
    ((exactAt_iff' _ (-1) 0 1 (by simp) (by simp)).1 (hE 0)).isZero_X₂ (hd _ _) (hd _ _)
  let c := ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)
  let g : fourModule ψ ⟶ (restrictScalars φ).obj
      ((restrictScalars χ).obj (ModuleCat.of (ZMod 2) (ZMod 2))) :=
    ModuleCat.ofHom (X := fourModule ψ) (Y := (restrictScalars φ).obj
      ((restrictScalars χ).obj (ModuleCat.of (ZMod 2) (ZMod 2))))
      { toFun := fun x : ZMod 4 ↦ c x
        map_add' := map_add c
        map_smul' := fun r (x : ZMod 4) ↦ by
          change c (ψ r * x) = χ (φ r) * c x
          rw [map_mul, ← RingHom.comp_apply χ, h]
          rfl }
  let e := (extendRestrictScalarsAdj φ).homEquiv (L.X 0)
    ((restrictScalars χ).obj (ModuleCat.of (ZMod 2) (ZMod 2)))
  have hZ' : IsZero ((extendScalars φ).obj (L.X 0)) := hZ
  have hg : g = 0 := by
    rw [← e.apply_symm_apply g, hZ'.eq_of_src (e.symm g) 0]
    exact (Adjunction.homEquiv_unit ..).trans (by rw [Functor.map_zero, Limits.comp_zero]; rfl)
  have h1 : g.hom (1 : ZMod 4) = 0 := by rw [hg]; rfl
  change c (1 : ZMod 4) = 0 at h1
  exact one_ne_zero ((map_one c).symm.trans h1)

end ModuleCat

namespace AlgebraicGeometry.KFlatExamples

/-- The integers. -/
abbrev base : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The functor of sections over an open. -/
def sectionsFunctor (U : base.Opens) : base.Modules ⥤ ModuleCat.{0} Γ(base, U) :=
  Scheme.Modules.toPresheafOfModules base ⋙ PresheafOfModules.evaluation _ (op U)

instance additive_sectionsFunctor (U : base.Opens) : (sectionsFunctor U).Additive where
  map_add := rfl

/-- The complex of sections over an open of a complex of sheaves on `Spec ℤ`. -/
abbrev sectionsOn (U : base.Opens) (K : CochainComplex base.Modules ℤ) :
    CochainComplex (ModuleCat.{0} Γ(base, U)) ℤ :=
  ((sectionsFunctor U).mapHomologicalComplex _).obj K

/-- The morphism to `Spec ℤ` of the spectrum of `ℤ/n`. -/
abbrev toBase (n : ℕ) : Spec (CommRingCat.of (ZMod n)) ⟶ base :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod n)))

/-- The functions on the point `Spec 𝔽₂`, as a sheaf on `Spec ℤ`. -/
def pointSheaf : base.Modules :=
  (Scheme.Modules.pushforward (toBase 2)).obj
    (SheafOfModules.unit (Spec (CommRingCat.of (ZMod 2))).ringCatSheaf)

/-- The sheaf of the point is quasi-coherent. -/
theorem isQuasicoherent_pointSheaf : pointSheaf.IsQuasicoherent := by
  have : (SheafOfModules.unit (Spec (CommRingCat.of (ZMod 2))).ringCatSheaf :
      (Spec (CommRingCat.of (ZMod 2))).Modules).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_functionsModule
  exact Scheme.Modules.isQuasicoherent_pushforward_obj (toBase 2)

/-- Two maps out of the functions on `Spec ℤ` are equal. -/
theorem ringHom_ext {T : Type} [CommRing T] (f g : Γ(base, ⊤) →+* T) : f = g := by
  let e : Γ(base, ⊤) ≃+* ℤ := (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv
  refine RingHom.ext fun r ↦ ?_
  have h := congr($(RingHom.ext_int (f.comp e.symm.toRingHom) (g.comp e.symm.toRingHom)) (e r))
  change f (e.symm (e r)) = g (e.symm (e r)) at h
  rwa [e.symm_apply_apply] at h

/-- The global sections of the sheaf of the point, in degree zero, are not K-flat. -/
theorem not_isKFlat_pointSections :
    ¬ (sectionsOn ⊤ ((single base.Modules (ComplexShape.up ℤ) 0).obj pointSheaf)).IsKFlat := by
  intro h
  let φ := ((toBase 2).app ⊤).hom
  let B : ModuleCat.{0} Γ(base, ⊤) := (ModuleCat.restrictScalars φ).obj
    (ModuleCat.of Γ(Spec (CommRingCat.of (ZMod 2)), toBase 2 ⁻¹ᵁ ⊤)
      Γ(Spec (CommRingCat.of (ZMod 2)), toBase 2 ⁻¹ᵁ ⊤))
  let l : ↥((sectionsFunctor ⊤).obj pointSheaf) ≃ₗ[Γ(base, ⊤)] ↥B :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : (sectionsFunctor ⊤).obj pointSheaf ≅ B := l.toModuleIso
  let χ : Γ(Spec (CommRingCat.of (ZMod 2)), toBase 2 ⁻¹ᵁ ⊤) →+* ZMod 2 :=
    (Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))).hom.hom
  refine ModuleCat.not_isKFlat_restrict_unit φ
    ((Int.castRingHom (ZMod 4)).comp (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom.hom) χ
    (ringHom_ext _ _) ?_ (h.of_iso ?_)
  · have hinj : Function.Injective χ :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))).hom).injective
    exact hinj (by rw [map_ofNat, map_zero]; decide)
  · exact (singleMapHomologicalComplex _ (ComplexShape.up ℤ) 0).app pointSheaf ≪≫
      (single _ (ComplexShape.up ℤ) 0).mapIso e ≪≫
        ((singleMapHomologicalComplex (ModuleCat.restrictScalars φ) (ComplexShape.up ℤ) 0).app _).symm

/-- The infinite disjoint union of the spectra of the `ℤ/2ⁿ⁺¹`. -/
abbrev towerScheme : Scheme.{0} := ∐ fun n : ℕ ↦ Spec (CommRingCat.of (ZMod (2 ^ (n + 1))))

/-- Its morphism to `Spec ℤ`. -/
abbrev towerMap : towerScheme ⟶ base := Sigma.desc fun n ↦ toBase (2 ^ (n + 1))

/-- The functions on the tower, as a sheaf on `Spec ℤ`. -/
def towerSheaf : base.Modules :=
  (Scheme.Modules.pushforward towerMap).obj (SheafOfModules.unit towerScheme.ringCatSheaf)

/-- The sheaf of the tower is not quasi-coherent. -/
theorem not_isQuasicoherent_towerSheaf : ¬ towerSheaf.IsQuasicoherent := by
  intro hqc
  let f : Γ(base, ⊤) := (2 : Γ(base, ⊤))
  have hpre : towerMap ⁻¹ᵁ base.basicOpen f = ⊥ := by
    ext y
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    obtain ⟨n, z, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
      (Discrete.functor fun n : ℕ ↦ Spec (CommRingCat.of (ZMod (2 ^ (n + 1))))) y
    intro hy
    have hz : z ∈ toBase (2 ^ (n.as + 1)) ⁻¹ᵁ base.basicOpen f := by
      have := Sigma.ι_desc (fun n ↦ toBase (2 ^ (n + 1))) n.as
      rw [← this]
      exact hy
    rw [Scheme.preimage_basicOpen] at hz
    have hnil : IsNilpotent ((toBase (2 ^ (n.as + 1))).app ⊤ f) := by
      let χ : Γ(Spec (CommRingCat.of (ZMod (2 ^ (n.as + 1)))),
          toBase (2 ^ (n.as + 1)) ⁻¹ᵁ ⊤) →+* ZMod (2 ^ (n.as + 1)) :=
        (Scheme.ΓSpecIso (CommRingCat.of (ZMod (2 ^ (n.as + 1))))).hom.hom
      refine ⟨n.as + 1, (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of (ZMod (2 ^ (n.as + 1))))).hom).injective
          (show χ _ = χ 0 from ?_)⟩
      rw [map_pow, map_ofNat, map_ofNat, map_zero]
      exact_mod_cast ZMod.natCast_self (2 ^ (n.as + 1))
    exact (((Spec (CommRingCat.of (ZMod (2 ^ (n.as + 1))))).toLocallyRingedSpace
      |>.basicOpen_eq_bot_of_isNilpotent _ _ hnil).le hz)
  have h1 : towerSheaf.res (base.basicOpen_le f)
      ((1 : Γ(towerScheme, towerMap ⁻¹ᵁ ⊤)) : Γ(towerSheaf, ⊤)) = 0 := by
    have : Subsingleton Γ(towerScheme, towerMap ⁻¹ᵁ base.basicOpen f) := by
      rw [hpre]
      infer_instance
    exact Subsingleton.elim (α := Γ(towerScheme, towerMap ⁻¹ᵁ base.basicOpen f)) _ _
  obtain ⟨k, hk⟩ := (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := towerSheaf)
    (isAffineOpen_top base)).exists_torsion f _ h1
  have h' : (2 : Γ(towerScheme, towerMap ⁻¹ᵁ ⊤)) ^ k = 0 := by
    refine (Eq.trans ?_ hk)
    change _ = towerMap.app ⊤ (f ^ k) * 1
    rw [mul_one, map_pow, map_ofNat]
  have h'' := congr((Scheme.ΓSpecIso (CommRingCat.of (ZMod (2 ^ (k + 1))))).hom
    ((Sigma.ι (fun n : ℕ ↦ Spec (CommRingCat.of (ZMod (2 ^ (n + 1))))) k).app
      (towerMap ⁻¹ᵁ ⊤) $h'))
  simp only [map_pow, map_ofNat, map_zero] at h''
  let χ : Γ(Spec (CommRingCat.of (ZMod (2 ^ (k + 1)))),
      (Sigma.ι (fun n : ℕ ↦ Spec (CommRingCat.of (ZMod (2 ^ (n + 1))))) k) ⁻¹ᵁ
        (towerMap ⁻¹ᵁ ⊤)) →+* ZMod (2 ^ (k + 1)) :=
    (Scheme.ΓSpecIso (CommRingCat.of (ZMod (2 ^ (k + 1))))).hom.hom
  have h3 : (2 : ZMod (2 ^ (k + 1))) ^ k = 0 := by
    have h4 : χ (2 ^ k) = χ 0 := h''
    rwa [map_pow, map_ofNat, map_zero] at h4
  have : ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by exact_mod_cast h3
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd (by positivity) this)
    (Nat.not_le.2 (Nat.pow_lt_pow_right (by norm_num) k.lt_succ_self))

/-- The cone of the identity of the sheaf of the tower in degree zero. -/
def towerCone : CochainComplex base.Modules ℤ :=
  CochainComplex.mappingCone (𝟙 ((single base.Modules (ComplexShape.up ℤ) 0).obj towerSheaf))

/-- The cone is not a complex of quasi-coherent sheaves. -/
theorem not_isQuasicoherent_cone : ¬ ∀ n, (towerCone.X n).IsQuasicoherent := fun h ↦
  not_isQuasicoherent_towerSheaf
    ((Scheme.Modules.qcProp base).prop_of_iso
      (homotopyCofiber.XIsoBiprod
        (𝟙 ((single base.Modules (ComplexShape.up ℤ) 0).obj towerSheaf)) 0 1 rfl ≪≫
        (isoZeroBiprod (isZero_single_obj_X _ _ _ _ one_ne_zero)).symm ≪≫
          singleObjXSelf _ _ _) (h 0))

/-- The sections of the cone over every open are K-flat. -/
theorem isKFlat_cone_sections (U : base.Opens) : (sectionsOn U towerCone).IsKFlat := by
  refine CochainComplex.IsKFlat.of_iso ?_
    (CochainComplex.mappingCone.mapHomologicalComplexIso _ (sectionsFunctor U)).symm
  rw [CategoryTheory.Functor.map_id]
  exact CochainComplex.IsKFlat.cone_id _

end AlgebraicGeometry.KFlatExamples

end
