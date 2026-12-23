import Canon.ClassicalLanglands.Picard.IdealModule
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.Overlap
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.InvertibleCriterion
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.ToBundleHom
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.TensorIso

/-!
# The ideal sheaf of a point on two charts

The sections of the ideal sheaf of a morphism `i` are the functions killed by `i`, and it is
quasi-coherent when `i` is affine. For a section of a curve over `Spec R` lying in the second
chart these functions are, on the charts and on their intersection, the ideals of the point, so
the ideal sheaf has the bundle of the point on the two charts.

## Main results

* `AlgebraicGeometry.Scheme.Modules.mem_range_idealModuleι_app`,
  `isQuasicoherent_idealModule`.
* `ClassicalLanglands.Picard.TwoChartCurve.Model.mem_sectionIdeal₀_iff`, `mem_sectionIdeal_iff`.
* `ClassicalLanglands.Picard.TwoChartCurve.Model.isInvertible_idealModule`,
  `nonempty_toBundle_idealModule_iso`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {Z Y : Scheme.{u}} (i : Z ⟶ Y)

/-- The inclusion of the ideal sheaf of a morphism into the structure sheaf. -/
def idealModuleι : idealModule i ⟶ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  kernel.ι _

theorem idealModuleι_app_injective (W : Y.Opens) :
    Function.Injective ((idealModuleι i).app W) :=
  have : Mono (idealModuleι i) := equalizer.ι_mono
  app_injective_of_mono _ W

/-- The sections of the ideal sheaf of a morphism are the functions it kills. -/
theorem mem_range_idealModuleι_app {W : Y.Opens} (a : Γ(Y, W)) :
    a ∈ Set.range ((idealModuleι i).app W) ↔ i.app W a = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact congr(Hom.app $(kernel.condition (unitToPushforward i)) W y)
  · exact fun h ↦ @exists_app_eq_of_exact _ (ShortComplex.mk _ _
      (kernel.condition (unitToPushforward i)))
        (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) equalizer.ι_mono W a h

/-- The ideal sheaf of an affine morphism is quasi-coherent. -/
theorem isQuasicoherent_idealModule [IsAffineHom i] : (idealModule i).IsQuasicoherent :=
  have := (isInvertible_unit Y).isQuasicoherent
  have := (isInvertible_unit Z).isQuasicoherent
  have : ((pushforward i).obj
      (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)).IsQuasicoherent :=
    isQuasicoherent_pushforward_obj i
  isQuasicoherent_kernel _

/-- Over an open, the ideal sheaf is the ideal of the functions killed, in any ring isomorphic to
the functions there. -/
theorem exists_idealModule_equiv {W : Y.Opens} {A : Type*} [CommRing A] (ε : A ≃+* Γ(Y, W))
    (I : Ideal A) (h : ∀ a, a ∈ I ↔ i.app W (ε a) = 0) :
    letI := Module.compHom Γ(idealModule i, W) ε.toRingHom
    ∃ φ : Γ(idealModule i, W) ≃ₗ[A] I, ∀ x, ε (φ x).1 = (idealModuleι i).app W x := by
  let := Module.compHom Γ(idealModule i, W) ε.toRingHom
  let v : Γ(idealModule i, W) → Γ(Y, W) := fun x ↦ (idealModuleι i).app W x
  let φ : Γ(idealModule i, W) →ₗ[A] I :=
    { toFun := fun x ↦ ⟨ε.symm (v x), (h _).2 <| by
        rw [ε.apply_symm_apply]
        exact (mem_range_idealModuleι_app i _).1 ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext <|
        (congrArg ε.symm (map_add ((idealModuleι i).app W).hom x y)).trans (map_add ε.symm _ _)
      map_smul' := fun a x ↦ Subtype.ext <| ε.injective <| by
        refine (ε.apply_symm_apply _).trans (((idealModuleι i).app_smul (ε a) x).trans ?_)
        change ε a * v x = ε (a * ε.symm (v x))
        rw [map_mul, ε.apply_symm_apply] }
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ idealModuleι_app_injective i W (ε.symm.injective ?_), fun a ↦ ?_⟩
    · exact congrArg Subtype.val hxy
    · obtain ⟨x, hx⟩ := (mem_range_idealModuleι_app i (ε a.1)).2 ((h _).1 a.2)
      exact ⟨x, Subtype.ext ((congrArg ε.symm hx).trans (ε.symm_apply_apply _))⟩
  exact ⟨LinearEquiv.ofBijective φ hφ, fun x ↦ ε.apply_symm_apply _⟩

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.Picard.TwoChartCurve.Model

open AlgebraicGeometry

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {Y : Scheme.{u}} (M : C.Model R Y) {e : C.A₁ →ₐ[k] R} {i : Spec (.of R) ⟶ Y}
  (hi : ⊤ ≤ i ⁻¹ᵁ M.U₁)
  (he : ∀ x, i.appLE M.U₁ ⊤ hi (M.e₁ x) = (Scheme.ΓSpecIso (.of R)).inv (C.evalSection₁ e x))

include he in
/-- A point of the second chart kills a function there exactly when it vanishes at it. -/
theorem mem_sectionIdeal₁_iff (x : R ⊗[k] C.A₁) :
    x ∈ C.sectionIdeal₁ e ↔ i.app M.U₁ (M.e₁ x) = 0 := by
  have hiso := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv
  have hres := Scheme.map_bijective_of_le (Spec (.of R)) hi le_top
  rw [sectionIdeal₁, RingHom.mem_ker, ← map_eq_zero_iff _ hiso.1, ← he,
    Scheme.Hom.appLE, ConcreteCategory.comp_apply, map_eq_zero_iff _ hres.1]

include he in
/-- Where the point lies in the intersection is where the value of the inverse coordinate there is
invertible. -/
theorem preimage_inf_eq :
    i ⁻¹ᵁ (M.U₀ ⊓ M.U₁) =
      (Spec (.of R)).basicOpen ((Scheme.ΓSpecIso (.of R)).inv (e C.s)) := by
  rw [← M.basicOpen₁, Scheme.preimage_basicOpen]
  have h := Scheme.basicOpen_res (Spec (.of R)) (i.app M.U₁ (M.e₁ (1 ⊗ₜ C.s))) (homOfLE hi).op
  rw [top_inf_eq, ← ConcreteCategory.comp_apply] at h
  refine h.symm.trans (congrArg _ ((he _).trans ?_))
  simp [evalSection₁]

include he in
/-- A point of the second chart kills a function on the intersection exactly when it vanishes at
the point where it lies there. -/
theorem mem_sectionIdeal_iff (x : R ⊗[k] C.A) :
    x ∈ C.sectionIdeal e ↔ i.app (M.U₀ ⊓ M.U₁) (M.e x) = 0 := by
  obtain ⟨n, y, hy⟩ := C.exists_pow_res₁ R x
  let φ := (C.evalSection e).toRingHom
  let ψ := (i.app (M.U₀ ⊓ M.U₁)).hom.comp M.e.toRingHom
  have hu : IsUnit (((C.coord R)⁻¹ : _ˣ) : R ⊗[k] C.A) := Units.isUnit _
  rw [sectionIdeal, RingHom.mem_ker]
  change φ x = 0 ↔ ψ x = 0
  rw [← ((hu.pow n).map φ).mul_right_eq_zero, ← ((hu.pow n).map ψ).mul_right_eq_zero (b := ψ x),
    ← map_mul, ← map_mul, ← hy]
  let ρ := (Spec (.of R)).presheaf.map
    (homOfLE (le_top : i ⁻¹ᵁ (M.U₀ ⊓ M.U₁) ≤ ⊤)).op
  have hψ : ψ (C.res₁ R y) = ρ ((Scheme.ΓSpecIso (.of R)).inv (C.evalSection₁ e y)) := by
    rw [← he]
    change i.app _ (M.e (C.res₁ R y)) = _
    rw [← M.map_e₁]
    simp only [ρ, Scheme.Hom.appLE, ← ConcreteCategory.comp_apply, Category.assoc]
    refine ConcreteCategory.congr_hom ?_ _
    rw [i.naturality, ← Functor.map_comp]
    rfl
  change φ (C.res₁ R y) = 0 ↔ ψ (C.res₁ R y) = 0
  rw [hψ]
  change C.evalSection e (C.res₁ R y) = 0 ↔ _
  rw [C.evalSection_res₁,
    IsLocalization.map_eq_zero_iff (Submonoid.powers (e C.s)) (Localization.Away (e C.s))]
  let := ρ.hom.toAlgebra
  have : IsLocalization.Away ((Scheme.ΓSpecIso (.of R)).inv (e C.s))
      Γ(Spec (.of R), i ⁻¹ᵁ (M.U₀ ⊓ M.U₁)) :=
    (isAffineOpen_top _).isLocalization_of_eq_basicOpen _ (homOfLE le_top)
      (M.preimage_inf_eq hi he)
  refine Iff.trans ?_
    (IsLocalization.map_eq_zero_iff (Submonoid.powers ((Scheme.ΓSpecIso (.of R)).inv (e C.s)))
      Γ(Spec (.of R), i ⁻¹ᵁ (M.U₀ ⊓ M.U₁)) _).symm
  have hinv := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv
  constructor
  · rintro ⟨⟨_, m, rfl⟩, hm⟩
    exact ⟨⟨_, m, rfl⟩, by simpa using congrArg (Scheme.ΓSpecIso (.of R)).inv hm⟩
  · rintro ⟨⟨_, m, rfl⟩, hm⟩
    exact ⟨⟨_, m, rfl⟩, hinv.1 (by simpa using hm)⟩

include he in
/-- A point of the second chart kills a function on the first chart exactly when it vanishes at
the point where it lies there. -/
theorem mem_sectionIdeal₀_iff (x : R ⊗[k] C.A₀) :
    x ∈ C.sectionIdeal₀ e ↔ i.app M.U₀ (M.e₀ x) = 0 := by
  rw [sectionIdeal₀, RingHom.mem_ker, AlgHom.comp_apply, ← RingHom.mem_ker]
  refine (M.mem_sectionIdeal_iff hi he _).trans ?_
  rw [← M.map_e₀, ← ConcreteCategory.comp_apply, i.naturality, ConcreteCategory.comp_apply]
  refine map_eq_zero_iff _ ?_
  exact (Scheme.map_bijective_of_le (Spec (.of R)) (i.preimage_mono inf_le_left)
    (le_inf le_rfl (le_top.trans hi))).1

variable [IsAlgClosed k]

include he in
/-- The ideal sheaf of a point of the second chart is a line bundle. -/
theorem isInvertible_idealModule [IsAffineHom i] :
    (Scheme.Modules.idealModule i).IsInvertible := by
  have := Scheme.Modules.isQuasicoherent_idealModule i
  have key : ∀ {W : Y.Opens} {A : Type u} [CommRing A] (ε : A ≃+* Γ(Y, W)) (I : Ideal A)
      [Module.Invertible A I], (∀ a, a ∈ I ↔ i.app W (ε a) = 0) →
      Module.Invertible Γ(Y, W) Γ(Scheme.Modules.idealModule i, W) := fun {W A} _ ε I _ hI ↦ by
    obtain ⟨φ, -⟩ := Scheme.Modules.exists_idealModule_equiv i ε I hI
    let := Module.compHom Γ(Scheme.Modules.idealModule i, W) ε.toRingHom
    have : Module.Invertible A Γ(Scheme.Modules.idealModule i, W) := .congr φ.symm
    refine .of_ringEquiv ε.symm fun b m ↦ ?_
    change b • m = ε (ε.symm b) • m
    rw [ε.apply_symm_apply]
  have := C.invertible_sectionIdeal₀ e
  have := C.invertible_sectionIdeal₁ e
  refine Scheme.Modules.isInvertible_of_invertible_sections fun x ↦ ?_
  rcases Opens.mem_sup.1 (M.sup_eq_top ▸ Opens.mem_top x) with hx | hx
  · exact ⟨_, M.isAffineOpen₀, hx, key M.e₀ _ (M.mem_sectionIdeal₀_iff hi he)⟩
  · exact ⟨_, M.isAffineOpen₁, hx, key M.e₁ _ (M.mem_sectionIdeal₁_iff hi he)⟩

include he in
/-- The bundle on two charts of the ideal sheaf of a point of the second chart is the bundle of
the point. -/
theorem nonempty_toBundle_idealModule_iso
    (hL : (Scheme.Modules.idealModule i).IsInvertible) :
    Nonempty (Bundle.Iso (M.toBundle _ hL) (Bundle.ofSection C e)) := by
  obtain ⟨φ₀, h₀⟩ := Scheme.Modules.exists_idealModule_equiv i M.e₀ _
    (M.mem_sectionIdeal₀_iff hi he)
  obtain ⟨φ₁, h₁⟩ := Scheme.Modules.exists_idealModule_equiv i M.e₁ _
    (M.mem_sectionIdeal₁_iff hi he)
  obtain ⟨φ, h⟩ := Scheme.Modules.exists_idealModule_equiv i M.e _
    (M.mem_sectionIdeal_iff hi he)
  exact ⟨{
    equiv₀ := φ₀
    equiv₁ := φ₁
    equiv := φ
    equiv_ι₀ := fun x ↦ Subtype.ext <| M.e.injective <| by
      refine (h _).trans ?_
      refine (Scheme.Modules.res_app (Scheme.Modules.idealModuleι i) inf_le_left x).symm.trans ?_
      exact (congrArg (Y.presheaf.map (homOfLE inf_le_left).op) (h₀ x)).symm.trans (M.map_e₀ _)
    equiv_ι₁ := fun x ↦ Subtype.ext <| M.e.injective <| by
      refine (h _).trans ?_
      refine (Scheme.Modules.res_app (Scheme.Modules.idealModuleι i) inf_le_right x).symm.trans ?_
      exact (congrArg (Y.presheaf.map (homOfLE inf_le_right).op) (h₁ x)).symm.trans (M.map_e₁ _) }⟩

end ClassicalLanglands.Picard.TwoChartCurve.Model
