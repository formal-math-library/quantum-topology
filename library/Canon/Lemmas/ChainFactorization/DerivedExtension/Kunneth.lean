/-
Split up to homology means split on homology.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.GradedHomology
import Canon.Lemmas.ChainFactorization.DerivedExtension.Transfer

/-!
# Künneth: split up to homology

Over a field a module is h-split exactly when the maps `H (M a) ⊗ H (M a') ⟶ H (M (a ⊗ a'))`
that the comparison maps induce are bijective, that is, when its homology is split.

* `homologyProduct`: the induced map on total homology.
* `isHSplit_iff_bijective_homologyProduct`: the equivalence.
-/

universe u v

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex ClosedSector
open scoped TensorProduct DirectSum

section TotalHomology

variable {R : Type u} [CommRing R] {X Y : Type v} [AddCommGroup X] [Module R X] [AddCommGroup Y]
  [Module R Y]

/-- The kernel of a differential modulo its range. -/
abbrev TotalHomology (d : Y →ₗ[R] Y) :=
  LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype

/-- A map from a complex with differential zero is a quasi-isomorphism exactly when it is
bijective onto the homology. -/
theorem isHomologyIso_zero_iff_bijective {d : Y →ₗ[R] Y} {F : X →ₗ[R] Y}
    (hF : ∀ x, F x ∈ LinearMap.ker d) :
    IsHomologyIso (0 : X →ₗ[R] X) d F ↔
      Function.Bijective (Submodule.mkQ _ ∘ₗ F.codRestrict (LinearMap.ker d) hF :
        X →ₗ[R] TotalHomology d) := by
  constructor
  · rintro ⟨-, hi, hs⟩
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩
    · have hx' : (⟨F x, hF x⟩ : LinearMap.ker d) ∈
          (LinearMap.range d).comap (LinearMap.ker d).subtype :=
        (Submodule.Quotient.mk_eq_zero _).1 hx
      obtain ⟨w, hw⟩ := hi x rfl hx'
      exact hw.symm
    · obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨x, -, hx⟩ := hs z hz
      exact ⟨x, Eq.symm ((Submodule.Quotient.eq _).2 hx)⟩
  · intro h
    refine ⟨LinearMap.ext fun x => ?_, fun x _ hx => ⟨0, ?_⟩, fun z hz => ?_⟩
    · simpa using (LinearMap.mem_ker.1 (hF x)).symm
    · exact ((injective_iff_map_eq_zero _).1 h.1 x ((Submodule.Quotient.mk_eq_zero _).2 hx)).symm
    · obtain ⟨x, hx⟩ := h.2 (Submodule.Quotient.mk ⟨z, hz⟩)
      have hx' : (⟨z, hz⟩ : LinearMap.ker d) - ⟨F x, hF x⟩ ∈
          (LinearMap.range d).comap (LinearMap.ker d).subtype :=
        (Submodule.Quotient.eq _).1 hx.symm
      exact ⟨x, rfl, hx'⟩

end TotalHomology

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  (M : LeftModule.{u, u, u, u} R A) (a a' : A)

theorem d_μ_tmul (x : M.obj a) (y : M.obj a') :
    M.d (tensorObj a a') (M.μ a a' (x ⊗ₜ y)) =
      M.μ a a' (M.d a x ⊗ₜ y + degreeSign M.toComplexFamily a x ⊗ₜ M.d a' y) := by
  simpa [tensorD] using (LinearMap.congr_fun (μ_comp_tensorD M a a') (x ⊗ₜ y)).symm

/-- The product of two cycles. -/
def cyclesProduct : LinearMap.ker (M.d a) →ₗ[R] LinearMap.ker (M.d a') →ₗ[R]
    TotalHomology (M.d (tensorObj a a')) :=
  LinearMap.mk₂ R
    (fun x y => Submodule.Quotient.mk ⟨M.μ a a' (x.1 ⊗ₜ y.1), by
      rw [LinearMap.mem_ker, d_μ_tmul, LinearMap.mem_ker.1 x.2, LinearMap.mem_ker.1 y.2]
      simp⟩)
    (fun x x' y => by
      rw [← Submodule.Quotient.mk_add]
      exact congrArg _ (Subtype.ext (by simp [TensorProduct.add_tmul])))
    (fun c x y => by
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext (by simp [← TensorProduct.smul_tmul'])))
    (fun x y y' => by
      rw [← Submodule.Quotient.mk_add]
      exact congrArg _ (Subtype.ext (by simp [TensorProduct.tmul_add])))
    (fun c x y => by
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext (by simp [TensorProduct.tmul_smul])))

theorem cyclesProduct_boundary (x : LinearMap.ker (M.d a)) {y : LinearMap.ker (M.d a')}
    (hy : y.1 ∈ LinearMap.range (M.d a')) : cyclesProduct M a a' x y = 0 := by
  obtain ⟨w, hw⟩ := hy
  refine (Submodule.Quotient.mk_eq_zero _).2
    ⟨M.μ a a' (degreeSign M.toComplexFamily a x.1 ⊗ₜ w), ?_⟩
  have h : M.d a (degreeSign M.toComplexFamily a x.1) = 0 := by
    have := LinearMap.congr_fun (d_degreeSign M a) x.1
    simpa [LinearMap.mem_ker.1 x.2] using this
  have h' : degreeSign M.toComplexFamily a (degreeSign M.toComplexFamily a x.1) = x.1 :=
    LinearMap.congr_fun (degreeSign_sq M a) x.1
  rw [d_μ_tmul, h, h', hw]
  simp

theorem cyclesProduct_boundary_left {x : LinearMap.ker (M.d a)}
    (hx : x.1 ∈ LinearMap.range (M.d a)) (y : LinearMap.ker (M.d a')) :
    cyclesProduct M a a' x y = 0 := by
  obtain ⟨w, hw⟩ := hx
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨M.μ a a' (w ⊗ₜ y.1), ?_⟩
  rw [d_μ_tmul, hw, LinearMap.mem_ker.1 y.2]
  simp

/-- The map `H (M a) ⊗ H (M a') ⟶ H (M (a ⊗ a'))` induced by the comparison map. -/
def homologyProduct :
    TotalHomology (M.d a) ⊗[R] TotalHomology (M.d a') →ₗ[R]
      TotalHomology (M.d (tensorObj a a')) :=
  TensorProduct.lift (LinearMap.flip (Submodule.liftQ _
    (LinearMap.flip (Submodule.liftQ _ (cyclesProduct M a a') fun _ hx =>
      LinearMap.ext fun y => cyclesProduct_boundary_left M a a' hx y))
    fun y hy => LinearMap.ext fun z => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      exact cyclesProduct_boundary M a a' x hy))

theorem homologyProduct_mk (x : LinearMap.ker (M.d a)) (y : LinearMap.ker (M.d a')) :
    homologyProduct M a a' (Submodule.Quotient.mk x ⊗ₜ Submodule.Quotient.mk y) =
      cyclesProduct M a a' x y :=
  rfl

/-- **Over a field h-split means split on homology.** -/
theorem isHSplit_iff_bijective_homologyProduct :
    IsHSplit M ↔ ∀ a a' : A, Function.Bijective (homologyProduct M a a') := by
  refine forall₂_congr fun a a' => ?_
  classical
  obtain ⟨f, hf, hqf⟩ := hasHomology_homology M.toComplexFamily a
  obtain ⟨f', -, hqf'⟩ := hasHomology_homology M.toComplexFamily a'
  set F := DirectSum.toModule R ℤ (M.obj a) f with hFdef
  set F' := DirectSum.toModule R ℤ (M.obj a') f'
  have hT : IsHomologyIso 0 (tensorD M.toComplexFamily M.toComplexFamily a a')
      (TensorProduct.map F F') := by
    have hfε : F ∘ₗ DirectSum.lmap (fun n => GComplex.koszul R n • LinearMap.id) =
        degreeSign M.toComplexFamily a ∘ₗ F :=
      DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => by
        simp only [F, LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.toModule_lof,
          LinearMap.smul_apply, LinearMap.id_apply, map_smul,
          degreeSign_apply M.toComplexFamily (hf n y)]
        exact (GComplex.negOnePow_smul n _).symm
    have h := IsHomologyIso.tensorMap
      (εA := DirectSum.lmap fun n => GComplex.koszul R n • LinearMap.id) (by simp)
      (LinearMap.ext M.d_d) (by simp) (LinearMap.ext M.d_d) (by simp) (d_degreeSign M a)
      (degreeSign_sq M a) hfε hqf hqf'
    convert h using 1
    · simp
    · rfl
  have hFk : ∀ t, F t ∈ LinearMap.ker (M.d a) := fun t => by
    simpa using (LinearMap.congr_fun hqf.1 t).symm
  have hFk' : ∀ t, F' t ∈ LinearMap.ker (M.d a') := fun t => by
    simpa using (LinearMap.congr_fun hqf'.1 t).symm
  let e := LinearEquiv.ofBijective _ ((isHomologyIso_zero_iff_bijective hFk).1 hqf)
  let e' := LinearEquiv.ofBijective _ ((isHomologyIso_zero_iff_bijective hFk').1 hqf')
  let G := M.μ a a' ∘ₗ TensorProduct.map F F'
  have hG : ∀ t, G t ∈ LinearMap.ker (M.d (tensorObj a a')) := fun t => by
    have h₁ := LinearMap.congr_fun (μ_comp_tensorD M a a') (TensorProduct.map F F' t)
    have h₂ := LinearMap.congr_fun hT.1 t
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] at h₁ h₂
    rw [LinearMap.mem_ker]
    exact h₁.symm.trans (by rw [← h₂, map_zero])
  have hfac : (Submodule.mkQ _ ∘ₗ G.codRestrict (LinearMap.ker (M.d (tensorObj a a'))) hG :
      _ →ₗ[R] TotalHomology (M.d (tensorObj a a'))) =
      homologyProduct M a a' ∘ₗ (TensorProduct.congr e e').toLinearMap :=
    TensorProduct.ext' fun s t =>
      (congrArg Submodule.Quotient.mk (Subtype.ext rfl)).trans
        (homologyProduct_mk M a a' ⟨F s, hFk s⟩ ⟨F' t, hFk' t⟩).symm
  refine Iff.trans ⟨fun h => hT.comp h, fun h =>
    IsHomologyIso.of_comp_right (μ_comp_tensorD M a a') hT h⟩ ?_
  rw [isHomologyIso_zero_iff_bijective hG, hfac, LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact Function.Bijective.of_comp_iff _ (TensorProduct.congr e e').bijective

end ChainFactorization.DerivedExtension
