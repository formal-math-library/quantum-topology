import Canon.AlgebraicTopology.Spectrum.Symmetric.RationalLocalization
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

open CategoryTheory Limits MonoidalCategory OnePoint

noncomputable section

namespace RationalLocalizationSanity

open SymmetricRingSpectrum

/-- For `m = 1` the unit `ι₁ = φ₁` of `S[1/m]` is the identity: `S[1/1] = S`.
Catalogue: ht-con-sphere-spectrum-with-an-integer-inverted. -/
theorem sphereInvert_one_ι₁ : (sphereInvert 1).ι₁ = sphereSpectrum.ι₁ := by
  ext y
  obtain ⟨q, rfl⟩ := circleHomeomorph.surjective y
  induction q using Quotient.inductionOn with
  | h p =>
    have hs : p.1 0 + p.1 1 = 1 := by simpa [Fin.sum_univ_two] using p.2.2
    have h0 := p.2.1 0
    have h1 := p.2.1 1
    show Quotient.lift _ _ (circleHomeomorph.symm (circleHomeomorph ⟦p⟧)) = circleHomeomorph ⟦p⟧
    rw [Homeomorph.symm_apply_apply]
    show SymmetricSpectrum.circleCoord.1 (Set.projIcc 0 1 zero_le_one
      (Int.fract (((1 : ℤ) : ℝ) * p.1 0))) = circleHomeomorph ⟦p⟧
    rw [Int.cast_one, one_mul]
    rcases lt_or_eq_of_le (show p.1 0 ≤ 1 by linarith) with hlt | heq
    · rw [Int.fract_eq_self.2 ⟨h0, hlt⟩, Set.projIcc_of_mem _ ⟨h0, hlt.le⟩]
      show circleHomeomorph ⟦stdSimplexHomeomorphUnitInterval.symm
        (unitInterval.symm ⟨p.1 0, h0, hlt.le⟩)⟧ = circleHomeomorph ⟦p⟧
      congr 2
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i
      · show 1 - (1 - p.1 0) = p.1 0
        ring
      · show 1 - p.1 0 = p.1 1
        linarith
    · rw [heq, Int.fract_one, Set.projIcc_left]
      refine SymmetricSpectrum.circleCoord.2.1.trans ?_
      have hp : ¬(0 < p.1 0 ∧ 0 < p.1 1) := fun h => by linarith [h.2]
      exact (by refine dif_neg ?_; exact hp : circleHomeomorph ⟦p⟧ = ∞).symm

/-- For `m = 0` the unit `ι₁ = φ₀` of `S[1/m]` is the constant map to the basepoint.
Catalogue: ht-con-sphere-spectrum-with-an-integer-inverted. -/
theorem sphereInvert_zero_ι₁ (t : sphere 1) : (sphereInvert 0).ι₁ t = ∞ := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (circleHomeomorph.symm t)
  show Quotient.lift _ _ (circleHomeomorph.symm t) = ∞
  rw [← hp]
  show SymmetricSpectrum.circleCoord.1 (Set.projIcc 0 1 zero_le_one
    (Int.fract (((0 : ℤ) : ℝ) * p.1 0))) = ∞
  rw [Int.cast_zero, zero_mul, Int.fract_zero, Set.projIcc_left]
  exact SymmetricSpectrum.circleCoord.2.1

open CategoryTheory.Pretriangulated

universe v u

/-- An integer that is a unit in `R` acts bijectively on every `R`-module.
Catalogue: ht-def-r-equivalence. -/
theorem isUnit_algebraMap_end {R : Subring ℚ} (N : Type*) [AddCommGroup N] [Module R N]
    [Module ℤ N] (s : ℤ) (hs : IsUnit (s : R)) : IsUnit (algebraMap ℤ (Module.End ℤ N) s) := by
  obtain ⟨u, hu⟩ := hs
  refine (Module.End.isUnit_iff _).2 ?_
  convert (MulAction.bijective u : Function.Bijective fun x : N => u • x) using 1
  funext x
  show s • x = u • x
  rw [Units.smul_def, hu, Int.cast_smul_eq_zsmul]

/-- If `g : A → A'` is a localization at `S` and every element of `S` is a unit in `R`,
then `R ⊗ g : R ⊗ A → R ⊗ A'` is bijective.
Catalogue: ht-def-r-equivalence. -/
theorem lTensor_bijective_of_isLocalizedModule (R : Subring ℚ) (S : Submonoid ℤ)
    (hS : ∀ s ∈ S, IsUnit (s : R)) {A A' : Type*} [AddCommGroup A] [AddCommGroup A']
    (g : A →ₗ[ℤ] A') [IsLocalizedModule S g] : Function.Bijective (LinearMap.lTensor R g) := by
  set l := IsLocalizedModule.lift S g (TensorProduct.mk ℤ R A 1)
    (fun s => isUnit_algebraMap_end _ _ (hS s s.2))
  have hl : ∀ a, l (g a) = (1 : R) ⊗ₜ a := fun a =>
    LinearMap.congr_fun (IsLocalizedModule.lift_comp S g _
      (fun s => isUnit_algebraMap_end _ _ (hS s s.2))) a
  set Φ := (LinearMap.liftBaseChange R l).restrictScalars ℤ
  have hΨ : ∀ (r : R) (x : TensorProduct ℤ R A),
      LinearMap.lTensor R g (r • x) = r • LinearMap.lTensor R g x := fun r x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s a => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp [smul_add, hx, hy]
  have hk : (LinearMap.lTensor R g) ∘ₗ l = TensorProduct.mk ℤ R A' 1 :=
    IsLocalizedModule.ext S g (fun s => by exact isUnit_algebraMap_end _ _ (hS s s.2))
      (LinearMap.ext fun a => by simp [hl])
  refine Function.bijective_iff_has_inverse.2 ⟨Φ, fun x => ?_, fun y => ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r a => simp [Φ, hl, TensorProduct.smul_tmul']
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul r a =>
      simp only [Φ, LinearMap.restrictScalars_apply, LinearMap.liftBaseChange_tmul, hΨ]
      rw [show LinearMap.lTensor R g (l a) = (1 : R) ⊗ₜ a from LinearMap.congr_fun hk a,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- The identity of any spectrum is an `R`-equivalence.
Catalogue: ht-def-r-equivalence. -/
theorem isREquivalence_id (R : Subring ℚ) (X : C) : IsREquivalence R (𝟙 X) := by
  intro k
  have h : (Preadditive.rightComp ((𝟙_ C)⟦k⟧) (𝟙 X)).toIntLinearMap = LinearMap.id :=
    LinearMap.ext fun a => Category.comp_id a
  rw [h, LinearMap.lTensor_id]
  exact Function.bijective_id

/-- Multiplication by an integer `n` invertible in `R` is an `R`-equivalence `X → X`.
Catalogue: ht-def-r-equivalence. -/
theorem isREquivalence_nsmul (R : Subring ℚ) (X : C) (n : ℕ) (hn : IsUnit (n : R)) :
    IsREquivalence R (n • 𝟙 X) := by
  intro k
  have h : (Preadditive.rightComp ((𝟙_ C)⟦k⟧) (n • 𝟙 X)).toIntLinearMap =
      (n : ℤ) • LinearMap.id := LinearMap.ext fun a => by
    show a ≫ (n • 𝟙 X) = (n : ℤ) • a
    rw [Preadditive.comp_nsmul, Category.comp_id, natCast_zsmul]
  rw [h, LinearMap.lTensor_smul, LinearMap.lTensor_id]
  obtain ⟨u, hu⟩ := hn
  convert MulAction.bijective u using 1
  funext x
  rw [LinearMap.smul_apply, LinearMap.id_apply, Units.smul_def, hu,
    show ((n : ℕ) : R) = ((n : ℤ) : R) from (Int.cast_natCast n).symm,
    Int.cast_smul_eq_zsmul]

/-- For `R = ℤ` the unit `𝕊 → S_ℤ` is bijective on every homotopy group.
Catalogue: ht-def-r-equivalence. -/
theorem SubringMooreSpectrum.unit_bijective_bot (M : SubringMooreSpectrum C ⊥) (k : ℤ) :
    Function.Bijective (Preadditive.rightComp ((𝟙_ C)⟦k⟧) M.unit) := by
  have hL := M.isLocalizedModule k
  have hS : ∀ c : (IsUnit.submonoid (⊥ : Subring ℚ)).comap (Int.castRingHom (⊥ : Subring ℚ)),
      (c : ℤ) = 1 ∨ (c : ℤ) = -1 := by
    rintro ⟨c, hc⟩
    rw [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, isUnit_iff_exists_inv] at hc
    obtain ⟨y, hy⟩ := hc
    obtain ⟨m, hm⟩ := Subring.mem_bot.1 y.2
    have h1 : (c : ℚ) * (m : ℚ) = 1 := by
      have := congrArg Subtype.val hy
      simpa [hm] using this
    exact Int.eq_one_or_neg_one_of_mul_eq_one (v := m) (by exact_mod_cast h1)
  constructor
  · intro a b hab
    obtain ⟨c, hc⟩ := hL.exists_of_eq (by simpa using hab)
    rcases hS c with h | h <;> simpa [Submonoid.smul_def, h] using hc
  · intro y
    obtain ⟨⟨x, c⟩, hc⟩ := hL.surj y
    rcases hS c with h | h
    · exact ⟨x, by simpa [Submonoid.smul_def, h] using hc.symm⟩
    · refine ⟨-x, ?_⟩
      simp [Submonoid.smul_def, h] at hc
      simp [← hc]

/-- Any map `f : S_ℤ → S_R` under `𝕊` (`ι ≫ f = ι'`) is an `R`-equivalence; for
`R = ℤ_(p)` this is the map `S_ℤ → S_ℤ_(p)` of Moore spectra.
Catalogue: ht-def-r-equivalence. -/
theorem SubringMooreSpectrum.isREquivalence_of_unit_comp {R : Subring ℚ}
    (M : SubringMooreSpectrum C ⊥) (M' : SubringMooreSpectrum C R) (f : M.obj ⟶ M'.obj)
    (hf : M.unit ≫ f = M'.unit) : IsREquivalence R f := by
  intro k
  have hL := M'.isLocalizedModule k
  have h' := lTensor_bijective_of_isLocalizedModule R
    ((IsUnit.submonoid R).comap (Int.castRingHom R)) (fun s hs => hs)
    (Preadditive.rightComp ((𝟙_ C)⟦k⟧) M'.unit).toIntLinearMap
  let e := LinearEquiv.ofBijective (Preadditive.rightComp ((𝟙_ C)⟦k⟧) M.unit).toIntLinearMap
    (SubringMooreSpectrum.unit_bijective_bot M k)
  have hcomp : LinearMap.lTensor R (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap ∘
      LinearMap.lTensor R e.toLinearMap =
      LinearMap.lTensor R (Preadditive.rightComp ((𝟙_ C)⟦k⟧) M'.unit).toIntLinearMap := by
    rw [← LinearMap.coe_comp, ← LinearMap.lTensor_comp]
    congr 2
    ext a
    show (a ≫ M.unit) ≫ f = a ≫ M'.unit
    rw [Category.assoc, hf]
  rw [← hcomp] at h'
  exact (Function.Bijective.of_comp_iff _ (LinearEquiv.lTensor R e).bijective).1 h'

/-- A torsion spectrum (all homotopy groups torsion) is `ℚ`-acyclic.
Catalogue: ht-def-r-acyclic-spectrum. -/
theorem isRAcyclic_top_of_isTorsion (X : C)
    (h : ∀ (k : ℤ) (a : (𝟙_ C)⟦k⟧ ⟶ X), ∃ n : ℕ, 0 < n ∧ n • a = 0) : IsRAcyclic ⊤ X := by
  intro k
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul r a =>
    obtain ⟨n, hn, ha⟩ := h k a
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hr : r = (n : ℤ) • (⟨(r : ℚ) / n, Subring.mem_top _⟩ : (⊤ : Subring ℚ)) :=
      Subtype.ext (by
        show (r : ℚ) = (n : ℤ) • ((r : ℚ) / n)
        rw [zsmul_eq_mul, Int.cast_natCast]
        field_simp)
    rw [hr, TensorProduct.smul_tmul, natCast_zsmul, ha, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- A zero object is `R`-acyclic.
Catalogue: ht-def-r-acyclic-spectrum. -/
theorem isRAcyclic_of_isZero (R : Subring ℚ) {X : C} (hX : IsZero X) : IsRAcyclic R X := by
  intro k
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul r a => rw [hX.eq_of_tgt a 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- If every homotopy group of `X` is a `ℚ`-vector space, `X` is rational.
Catalogue: ht-def-rational-spectrum. -/
theorem isRational_of_module (X : C) [∀ k : ℤ, Module ℚ ((𝟙_ C)⟦k⟧ ⟶ X)] : IsRational X := by
  intro k n hn
  have e : (fun a : (𝟙_ C)⟦k⟧ ⟶ X => n • a) =
      fun a => Units.mk0 (n : ℚ) (Nat.cast_ne_zero.2 hn) • a := funext fun a => by
    rw [Units.smul_def, Units.val_mk0, Nat.cast_smul_eq_nsmul]
  rw [e]
  exact MulAction.bijective _

/-- A zero object is rational (degenerate case).
Catalogue: ht-def-rational-spectrum. -/
theorem isRational_of_isZero {Z : C} (hZ : IsZero Z) : IsRational Z :=
  fun _ _ _ => ⟨fun a b _ => hZ.eq_of_tgt a b, fun b => ⟨b, hZ.eq_of_tgt _ _⟩⟩

/-- The homotopy groups of a rational spectrum are torsion-free (the injective half of the
definition, unfolded).
Catalogue: ht-def-rational-spectrum. -/
theorem IsRational.eq_zero_of_nsmul_eq_zero {X : C} (hX : IsRational X) (k : ℤ)
    (a : (𝟙_ C)⟦k⟧ ⟶ X) (n : ℕ) (hn : n ≠ 0) (h : n • a = 0) : a = 0 :=
  (hX k n hn).1 (h.trans (smul_zero n).symm)

/-- The homotopy groups of a rational spectrum are divisible (the surjective half of the
definition, unfolded).
Catalogue: ht-def-rational-spectrum. -/
theorem IsRational.exists_nsmul_eq {X : C} (hX : IsRational X) (k : ℤ) (n : ℕ) (hn : n ≠ 0)
    (b : (𝟙_ C)⟦k⟧ ⟶ X) : ∃ a, n • a = b :=
  (hX k n hn).2 b

/-- A Moore spectrum `S_ℚ` for `ℚ` is rational.
Catalogue: ht-con-localization-of-a-spectrum-at-a-subring-of-the-rationals. -/
theorem SubringMooreSpectrum.isRational_top (M : SubringMooreSpectrum C ⊤) :
    IsRational M.obj := by
  intro k n hn
  have hmem : (n : ℤ) ∈ (IsUnit.submonoid (⊤ : Subring ℚ)).comap
      (Int.castRingHom (⊤ : Subring ℚ)) := by
    show IsUnit (Int.castRingHom (⊤ : Subring ℚ) n)
    refine isUnit_iff_exists_inv.2 ⟨⟨(n : ℚ)⁻¹, Subring.mem_top _⟩, Subtype.ext ?_⟩
    simp [hn]
  have hu := (M.isLocalizedModule k).map_units ⟨(n : ℤ), hmem⟩
  have e : (fun a : (𝟙_ C)⟦k⟧ ⟶ M.obj => n • a) =
      ⇑(algebraMap ℤ (Module.End ℤ ((𝟙_ C)⟦k⟧ ⟶ M.obj)) (n : ℤ)) := funext fun a => by
    rw [Module.algebraMap_end_apply, natCast_zsmul]
  rw [e]
  exact (Module.End.isUnit_iff _).1 hu

/-- The integers invertible in `⊤ = ℚ` are the non-zero integers.
Catalogue: ht-def-rational-spectrum. -/
theorem mem_comap_isUnit_top_iff (n : ℤ) :
    n ∈ (IsUnit.submonoid (⊤ : Subring ℚ)).comap (Int.castRingHom (⊤ : Subring ℚ)) ↔ n ≠ 0 := by
  show IsUnit (Int.castRingHom (⊤ : Subring ℚ) n) ↔ n ≠ 0
  constructor
  · intro h hn
    subst hn
    simp at h
  · intro hn
    refine isUnit_iff_exists_inv.2 ⟨⟨(n : ℚ)⁻¹, Subring.mem_top _⟩, Subtype.ext ?_⟩
    simp [hn]

/-- Test, in hypothesis form: if `π_0 𝕊 ≅ ℤ` and `π_k 𝕊` is torsion for `k ≠ 0` (Serre), then
`S_ℚ` is rational, `π_0 S_ℚ ≅ ℚ` and `π_k S_ℚ = 0` for `k ≠ 0`.
Catalogue: ht-def-rational-spectrum. -/
theorem SubringMooreSpectrum.homotopy_top_of_serre (M : SubringMooreSpectrum C ⊤)
    (h0 : Nonempty (((𝟙_ C)⟦(0 : ℤ)⟧ ⟶ 𝟙_ C) ≃+ ℤ))
    (htors : ∀ k : ℤ, k ≠ 0 → ∀ a : (𝟙_ C)⟦k⟧ ⟶ 𝟙_ C, IsOfFinAddOrder a) :
    IsRational M.obj ∧ Nonempty (((𝟙_ C)⟦(0 : ℤ)⟧ ⟶ M.obj) ≃+ ℚ) ∧
      ∀ k : ℤ, k ≠ 0 → Subsingleton ((𝟙_ C)⟦k⟧ ⟶ M.obj) := by
  set S := (IsUnit.submonoid (⊤ : Subring ℚ)).comap (Int.castRingHom (⊤ : Subring ℚ))
  have hS : S = nonZeroDivisors ℤ := by
    ext n
    rw [mem_comap_isUnit_top_iff, mem_nonZeroDivisors_iff_ne_zero]
  refine ⟨SubringMooreSpectrum.isRational_top M, ?_, fun k hk => ?_⟩
  · obtain ⟨e⟩ := h0
    have hL := M.isLocalizedModule 0
    have : IsLocalizedModule S
        ((Preadditive.rightComp ((𝟙_ C)⟦(0 : ℤ)⟧) M.unit).toIntLinearMap ∘ₗ
          e.symm.toIntLinearEquiv.toLinearMap) :=
      IsLocalizedModule.of_linearEquiv_right _ _ _
    have : IsLocalization S ℚ := by rw [hS]; infer_instance
    exact ⟨(IsLocalizedModule.linearEquiv S (Algebra.linearMap ℤ ℚ)
      ((Preadditive.rightComp ((𝟙_ C)⟦(0 : ℤ)⟧) M.unit).toIntLinearMap ∘ₗ
          e.symm.toIntLinearEquiv.toLinearMap)).symm.toAddEquiv⟩
  · refine ⟨fun y z => ?_⟩
    suffices h : ∀ y : (𝟙_ C)⟦k⟧ ⟶ M.obj, y = 0 by rw [h y, h z]
    intro y
    have hL := M.isLocalizedModule k
    obtain ⟨⟨x, s⟩, hs⟩ := hL.surj y
    obtain ⟨n, hn, hx⟩ := (htors k hk x).exists_nsmul_eq_zero
    have hmem : ((n : ℤ) * s : ℤ) ∈ S := by
      rw [mem_comap_isUnit_top_iff]
      exact mul_ne_zero (by exact_mod_cast hn.ne') ((mem_comap_isUnit_top_iff _).1 s.2)
    have hu := (Module.End.isUnit_iff _).1 (hL.map_units ⟨_, hmem⟩)
    refine hu.1 ?_
    simp only [Module.algebraMap_end_apply, map_zero]
    rw [mul_smul]
    have : (s : ℤ) • y = s • y := rfl
    rw [this, hs]
    show (n : ℤ) • (x ≫ M.unit) = 0
    rw [natCast_zsmul, ← Preadditive.nsmul_comp, hx, zero_comp]

/-- The Hurewicz map of the sphere, `𝕊 → S_R ∧ 𝕊 ≅ S_R`, is the unit `ι`.
Catalogue: ht-con-localization-of-a-spectrum-at-a-subring-of-the-rationals. -/
theorem SubringMooreSpectrum.hurewicz_unit {R : Subring ℚ} (M : SubringMooreSpectrum C R) :
    M.hurewicz (𝟙_ C) ≫ (ρ_ M.obj).hom = M.unit := by
  rw [SubringMooreSpectrum.hurewicz, Category.assoc, rightUnitor_naturality, unitors_inv_equal,
    Iso.inv_hom_id_assoc]

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {p : ℕ} [Fact p.Prime] {X : C}

/-- `[𝟙⟦k⟧, H⟦1⟧] → [𝟙⟦k - 1⟧, H]`, apply `⟦-1⟧` and the shift isomorphisms (additive,
and injective by `shiftHomDown_injective`).
Catalogue: ht-con-mod-p-moore-spectrum-relative-version-x-p. -/
def shiftHomDown (k : ℤ) (H : C) : ((𝟙_ C)⟦k⟧ ⟶ H⟦(1 : ℤ)⟧) →+ ((𝟙_ C)⟦k - 1⟧ ⟶ H) :=
  (Preadditive.leftComp _ ((shiftFunctorAdd' C k (-1) (k - 1) (by omega)).hom.app (𝟙_ C))).comp
    ((Preadditive.rightComp _ ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).hom.app H)).comp
      (shiftFunctor C (-1 : ℤ)).mapAddHom)

omit [HasZeroObject C] [Pretriangulated C] in
/-- `shiftHomDown` is injective.
Catalogue: ht-con-mod-p-moore-spectrum-relative-version-x-p. -/
theorem shiftHomDown_injective (k : ℤ) (H : C) : Function.Injective (shiftHomDown k H) := by
  intro x y h
  apply (shiftFunctor C (-1 : ℤ)).map_injective
  refine (cancel_mono ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).hom.app H)).1 ?_
  simpa [shiftHomDown, Preadditive.leftComp, Preadditive.rightComp] using h

omit [MonoidalCategory C] in
/-- `X/p` of a zero spectrum is zero.
Catalogue: ht-con-mod-p-moore-spectrum-relative-version-x-p. -/
theorem ModPCofiber.isZero_obj (Y : ModPCofiber p X) (hX : IsZero X) : IsZero Y.obj :=
  Triangle.isZero₃_of_isZero₁₂ _ Y.distinguished hX hX

omit [MonoidalCategory C] in
/-- If `p · 𝟙_X = 0`, then `i : X → X/p` is a monomorphism (`X/p ≅ X ⊕ X⟦1⟧`).
Catalogue: ht-con-mod-p-moore-spectrum-relative-version-x-p. -/
theorem ModPCofiber.mono_incl (Y : ModPCofiber p X) (h : p • 𝟙 X = 0) : Mono Y.incl :=
  Triangle.mono₂ _ Y.distinguished h

/-- `p²` kills the homotopy groups of `X/p` (Example 9.4).
Catalogue: ht-con-mod-p-moore-spectrum-relative-version-x-p. -/
theorem ModPCofiber.nsmul_nsmul_eq_zero (Y : ModPCofiber p X) (k : ℤ)
    (a : (𝟙_ C)⟦k⟧ ⟶ Y.obj) : p • p • a = 0 := by
  have hT := Y.distinguished
  have hmap : (shiftFunctor C (1 : ℤ)).map (p • 𝟙 X) = p • 𝟙 (X⟦(1 : ℤ)⟧) := by
    exact (map_nsmul (shiftFunctor C (1 : ℤ)).mapAddHom p (𝟙 X)).trans
      (congrArg (p • ·) ((shiftFunctor C (1 : ℤ)).map_id X))
  have h3 : p • Y.bdry = 0 := by
    have h : Y.bdry ≫ (shiftFunctor C (1 : ℤ)).map (p • 𝟙 X) = 0 :=
      comp_distTriang_mor_zero₃₁ _ hT
    rwa [hmap, Preadditive.comp_nsmul, Category.comp_id] at h
  have h' : (p • a) ≫ Y.bdry = 0 := by
    rw [Preadditive.nsmul_comp, ← Preadditive.comp_nsmul, h3, Limits.comp_zero]
  obtain ⟨g, hg⟩ : ∃ g : (𝟙_ C)⟦k⟧ ⟶ X, p • a = g ≫ Y.incl :=
    Triangle.coyoneda_exact₃ _ hT (p • a) h'
  have h12 : p • Y.incl = 0 := by
    have h : (p • 𝟙 X) ≫ Y.incl = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rwa [Preadditive.nsmul_comp, Category.id_comp] at h
  rw [hg, ← Preadditive.comp_nsmul, h12, Limits.comp_zero]

/-- Test, in hypothesis form (`HZ` given by its homotopy): if `π_0 H ≅ ℤ` and `π_k H = 0` for
`k ≠ 0`, then `π_0(H/p) ≅ ℤ/p` and `π_k(H/p) = 0` for `k ≠ 0`.
Catalogue: ht-con-mod-p-moore-spectrum-relative-version-x-p. -/
theorem ModPCofiber.homotopy_of_eilenbergMacLane {H : C} (Y : ModPCofiber p H)
    (h0 : Nonempty (((𝟙_ C)⟦(0 : ℤ)⟧ ⟶ H) ≃+ ℤ))
    (hk : ∀ k : ℤ, k ≠ 0 → Subsingleton ((𝟙_ C)⟦k⟧ ⟶ H)) :
    Nonempty (((𝟙_ C)⟦(0 : ℤ)⟧ ⟶ Y.obj) ≃+ ZMod p) ∧
      ∀ k : ℤ, k ≠ 0 → Subsingleton ((𝟙_ C)⟦k⟧ ⟶ Y.obj) := by
  obtain ⟨e⟩ := h0
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hT := Y.distinguished
  have htf : ∀ (j : ℤ) (y : (𝟙_ C)⟦j⟧ ⟶ H), p • y = 0 → y = 0 := by
    intro j y hy
    by_cases hj : j = 0
    · subst hj
      apply e.injective
      have := congrArg e hy
      rw [map_nsmul, map_zero, nsmul_eq_mul] at this
      rw [map_zero]
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hp)
    · exact (hk j hj).elim _ _
  have hmap : (shiftFunctor C (1 : ℤ)).map (p • 𝟙 H) = p • 𝟙 (H⟦(1 : ℤ)⟧) := by
    exact (map_nsmul (shiftFunctor C (1 : ℤ)).mapAddHom p (𝟙 H)).trans
      (congrArg (p • ·) ((shiftFunctor C (1 : ℤ)).map_id H))
  have h3 : p • Y.bdry = 0 := by
    have h : Y.bdry ≫ (shiftFunctor C (1 : ℤ)).map (p • 𝟙 H) = 0 :=
      comp_distTriang_mor_zero₃₁ _ hT
    rwa [hmap, Preadditive.comp_nsmul, Category.comp_id] at h
  have hlift : ∀ (k : ℤ) (b : (𝟙_ C)⟦k⟧ ⟶ Y.obj), ∃ g : (𝟙_ C)⟦k⟧ ⟶ H, b = g ≫ Y.incl := by
    intro k b
    refine Triangle.coyoneda_exact₃ _ hT b (shiftHomDown_injective k H ?_)
    change shiftHomDown k H (b ≫ Y.bdry) = shiftHomDown k H 0
    rw [map_zero]
    apply htf
    rw [← map_nsmul, ← Preadditive.comp_nsmul, h3, Limits.comp_zero, map_zero]
  refine ⟨?_, fun k hk' => ⟨fun a b => ?_⟩⟩
  · let ψ : ℤ →+ ((𝟙_ C)⟦(0 : ℤ)⟧ ⟶ Y.obj) :=
      (Preadditive.rightComp _ Y.incl).comp e.symm.toAddMonoidHom
    have hsurj : Function.Surjective ψ := fun b => by
      obtain ⟨g, rfl⟩ := hlift 0 b
      exact ⟨e g, by simp [ψ, Preadditive.rightComp]⟩
    have hker : ψ.ker = AddSubgroup.zmultiples (p : ℤ) := by
      ext n
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]
      constructor
      · intro hn
        obtain ⟨c, hc⟩ : ∃ c : (𝟙_ C)⟦(0 : ℤ)⟧ ⟶ H, e.symm n = c ≫ (p • 𝟙 H) :=
          Triangle.coyoneda_exact₂ _ hT (e.symm n) hn
        refine ⟨e c, ?_⟩
        apply e.symm.injective
        rw [hc]
        rw [smul_eq_mul, mul_comm, ← smul_eq_mul, map_zsmul, AddEquiv.symm_apply_apply,
          natCast_zsmul, Preadditive.comp_nsmul, Category.comp_id]
      · rintro ⟨m, rfl⟩
        show (e.symm (m • (p : ℤ))) ≫ Y.incl = 0
        have h12 : p • Y.incl = 0 := by
          have h : (p • 𝟙 H) ≫ Y.incl = 0 := comp_distTriang_mor_zero₁₂ _ hT
          rwa [Preadditive.nsmul_comp, Category.id_comp] at h
        rw [smul_eq_mul, mul_comm, ← smul_eq_mul, map_zsmul, natCast_zsmul,
          Preadditive.nsmul_comp, ← Preadditive.comp_nsmul, h12, Limits.comp_zero]
    exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq hker).trans (Int.quotientZMultiplesNatEquivZMod p))⟩
  · obtain ⟨g, rfl⟩ := hlift k a
    obtain ⟨g', rfl⟩ := hlift k b
    rw [(hk k hk').elim g g']

end RationalLocalizationSanity

namespace RationalLocalizationSanity

namespace PrepWitness

/-- Every subring `R ⊆ ℚ` is the localization of `ℤ` at the integers invertible in `R`. -/
theorem isLocalization_subring (R : Subring ℚ) :
    IsLocalization ((IsUnit.submonoid R).comap (Int.castRingHom R)) R where
  map_units y := by
    rw [algebraMap_int_eq]
    exact y.2
  surj z := by
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (z : ℚ).num * u + ((z : ℚ).den : ℤ) * v = 1 := by
      refine ⟨Int.gcdA (z : ℚ).num (z : ℚ).den, Int.gcdB (z : ℚ).num (z : ℚ).den, ?_⟩
      rw [← Int.gcd_eq_gcd_ab]
      exact_mod_cast (z : ℚ).reduced
    have hd : ((z : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (z : ℚ).den_ne_zero
    have hinv : ((z : ℚ).den : ℚ)⁻¹ ∈ R := by
      have e : ((z : ℚ).den : ℚ)⁻¹ = u • (z : ℚ) + v • (1 : ℚ) := by
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
        nth_rw 2 [← Rat.num_div_den (z : ℚ)]
        field_simp
        exact_mod_cast (by linarith : (1 : ℤ) = u * (z : ℚ).num + ((z : ℚ).den : ℤ) * v)
      rw [e]
      exact R.add_mem (R.zsmul_mem z.2 u) (R.zsmul_mem R.one_mem v)
    refine ⟨⟨(z : ℚ).num, ⟨((z : ℚ).den : ℤ), ?_⟩⟩, ?_⟩
    · show IsUnit ((((z : ℚ).den : ℤ) : R))
      exact IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (by simp [hd]))
    · apply Subtype.ext
      simp only [algebraMap_int_eq, eq_intCast, Subring.coe_mul, Subring.coe_intCast]
      push_cast
      exact Rat.mul_den_eq_num (z : ℚ)
  exists_of_eq {x y} h := by
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [algebraMap_int_eq] at h
    have := congrArg (fun r : R => (r : ℚ)) h
    simpa using this

/-- Cochain complexes of abelian groups: preadditive, shifted, monoidal (Mathlib). -/
abbrev Ch : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- An abelian group placed in degree `0`. -/
abbrev deg0 (A : ModuleCat.{0} ℤ) : Ch := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A

/-- `IsLocalizedModule` holds trivially between subsingleton modules. -/
theorem isLocalizedModule_of_subsingleton (S : Submonoid ℤ) {M M' : Type*} [AddCommGroup M]
    [AddCommGroup M'] [Subsingleton M] [Subsingleton M'] (f : M →ₗ[ℤ] M') :
    IsLocalizedModule S f where
  map_units _ := isUnit_of_subsingleton _
  surj _ := ⟨(0, 1), Subsingleton.elim _ _⟩
  exists_of_eq _ := ⟨1, Subsingleton.elim _ _⟩

/-- In nonzero shift, `𝟙⟦k⟧ = ℤ[-k]` has no nonzero map to a complex concentrated in degree `0`. -/
theorem subsingleton_hom_shift (k : ℤ) (hk : k ≠ 0) (A : ModuleCat.{0} ℤ) :
    Subsingleton ((𝟙_ Ch)⟦k⟧ ⟶ deg0 A) := by
  constructor
  intro f g
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases hi : i = 0
  · subst hi
    apply IsZero.eq_of_src
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} ℤ))
      (0 + k) (by simpa using hk)
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _

/-- `A ≅ Hom(ℤ, A)`, `a ↦ (1 ↦ a)`. -/
def pointEquiv (A : ModuleCat.{0} ℤ) : A ≃+ (𝟙_ (ModuleCat.{0} ℤ) ⟶ A) where
  toFun a := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)
  invFun f := f.hom (1 : ℤ)
  left_inv a := (LinearMap.toSpanSingleton_apply ℤ A a 1).trans (A.isModule.one_smul a)
  right_inv f := by ext; exact A.isModule.one_smul _
  map_add' a b := by ext; simp

/-- `A ≅ [𝟙⟦0⟧, A[0]]`, `a ↦ (𝟙⟦0⟧ ≅ ℤ[0] --(1 ↦ a)[0]--> A[0])`. -/
def homZeroEquiv (A : ModuleCat.{0} ℤ) : A ≃+ ((𝟙_ Ch)⟦(0 : ℤ)⟧ ⟶ deg0 A) :=
  (pointEquiv A).trans
    ((AddEquiv.ofBijective
      ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).mapAddHom
        (X := 𝟙_ (ModuleCat.{0} ℤ)) (Y := A))
      ⟨Functor.map_injective _, Functor.map_surjective _⟩).trans
      { toFun := fun x => ((shiftFunctorZero Ch ℤ).app (𝟙_ Ch)).hom ≫ x
        invFun := fun y => ((shiftFunctorZero Ch ℤ).app (𝟙_ Ch)).inv ≫ y
        left_inv := fun x => by simp
        right_inv := fun y => by simp
        map_add' := fun x y => Preadditive.comp_add _ _ _ _ _ _ })

/-- The inclusion `ℤ → R` as a map of abelian groups. -/
def castHom (R : Subring ℚ) : 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ R :=
  ModuleCat.ofHom (Algebra.linearMap ℤ R)

/-- `homZeroEquiv` is natural along `ℤ → R`. -/
theorem homZeroEquiv_comp (R : Subring ℚ) (n : ℤ) :
    homZeroEquiv (𝟙_ (ModuleCat.{0} ℤ)) n ≫
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (castHom R) =
      homZeroEquiv (ModuleCat.of ℤ R) (n : R) := by
  have happ (A : ModuleCat.{0} ℤ) (a : A) : homZeroEquiv A a =
      ((shiftFunctorZero Ch ℤ).app (𝟙_ Ch)).hom ≫
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)) := rfl
  rw [happ, happ, Category.assoc, ← Functor.map_comp]
  congr 2
  ext
  simp only [castHom]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
    one_smul, one_smul]
  show (((algebraMap ℤ R n : R)) : ℚ) = ((n : R) : ℚ)
  rw [algebraMap_int_eq, eq_intCast]

/-- The homotopy category `K(Ab)` of cochain complexes of abelian groups, pretriangulated by
mapping cones (Mathlib). -/
abbrev KAb : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

/-- `ℤ[0]` in `K(Ab)`, the algebraic counterpart of the sphere. -/
abbrev kInt : KAb := (HomotopyCategory.quotient _ _).obj (deg0 (ModuleCat.of ℤ ℤ))

end PrepWitness

open CategoryTheory.Pretriangulated PrepWitness

/-- The Moore object `S_R = R[0]` for a subring `R ⊆ ℚ`, in cochain complexes of abelian groups
(with `𝟙 = ℤ[0]`, `π_k X = [ℤ[k], X]`), with unit `ι = (ℤ ↪ R)[0]`: `π_0 ι` is `ℤ → R`, the
localization at the integers invertible in `R`; `π_k ι : 0 → 0` for `k ≠ 0`.
Catalogue: ht-con-localization-of-a-spectrum-at-a-subring-of-the-rationals. -/
def subringMoore_prepWitness (R : Subring ℚ) : SubringMooreSpectrum Ch R where
  obj := deg0 (ModuleCat.of ℤ R)
  unit := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (castHom R)
  isLocalizedModule k := by
    by_cases hk : k = 0
    · subst hk
      have := isLocalization_subring R
      have e : (Preadditive.rightComp ((𝟙_ Ch)⟦(0 : ℤ)⟧)
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (castHom R))).toIntLinearMap =
          (homZeroEquiv (ModuleCat.of ℤ R)).toIntLinearEquiv.toLinearMap ∘ₗ
            (Algebra.linearMap ℤ R ∘ₗ
              (homZeroEquiv (𝟙_ (ModuleCat.{0} ℤ))).symm.toIntLinearEquiv.toLinearMap) := by
        refine LinearMap.ext fun x => ?_
        obtain ⟨n, rfl⟩ := (homZeroEquiv (𝟙_ (ModuleCat.{0} ℤ))).surjective x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AddEquiv.coe_toIntLinearEquiv,
          AddEquiv.symm_apply_apply]
        exact homZeroEquiv_comp R n
      rw [e]
      have := IsLocalizedModule.of_linearEquiv_right
        ((IsUnit.submonoid R).comap (Int.castRingHom R)) (Algebra.linearMap ℤ R)
        (homZeroEquiv (𝟙_ (ModuleCat.{0} ℤ))).symm.toIntLinearEquiv
      exact IsLocalizedModule.of_linearEquiv _ _ _
    · have := subsingleton_hom_shift k hk (𝟙_ _)
      have := subsingleton_hom_shift k hk (ModuleCat.of ℤ R)
      exact isLocalizedModule_of_subsingleton _ _

/-- The rationalization Moore object `S_ℚ = ℚ[0]` with unit `ℤ[0] → ℚ[0]` (`R = ⊤ = ℚ`), in
cochain complexes of abelian groups; non-degenerate: `π_0 S_ℚ ≅ ℚ ≠ 0`
(`ratMoore_prepWitness_not_isZero`).
Catalogue: ht-con-localization-of-a-spectrum-at-a-subring-of-the-rationals. -/
def ratMoore_prepWitness : SubringMooreSpectrum Ch ⊤ :=
  subringMoore_prepWitness ⊤

/-- Non-degeneracy: `S_ℚ = ℚ[0]` is not a zero object (`π_0 S_ℚ ≅ ℚ ≠ 0`).
Catalogue: ht-con-localization-of-a-spectrum-at-a-subring-of-the-rationals. -/
theorem ratMoore_prepWitness_not_isZero : ¬ IsZero ratMoore_prepWitness.obj := fun h => by
  have h10 := (homZeroEquiv (ModuleCat.of ℤ (⊤ : Subring ℚ))).injective
    (h.eq_of_tgt (homZeroEquiv _ 1) (homZeroEquiv _ 0))
  exact one_ne_zero h10

/-- `ℤ[0]/p`: the mapping cone of `p : ℤ[0] → ℤ[0]` in `K(Ab)` (the complex `ℤ --p--> ℤ` in
degrees `-1, 0`, quasi-isomorphic to `ℤ/p`), with its standard triangle `ℤ → ℤ → ℤ/p → ℤ[1]`.
Catalogue: ht-con-mod-p-moore-spectrum-relative-version-x-p. -/
def modPMoore_prepWitness (p : ℕ) [Fact p.Prime] : ModPCofiber p kInt where
  obj := (CochainComplex.mappingCone.triangleh (p • 𝟙 (deg0 (ModuleCat.of ℤ ℤ)))).obj₃
  incl := (CochainComplex.mappingCone.triangleh (p • 𝟙 (deg0 (ModuleCat.of ℤ ℤ)))).mor₂
  bdry := (CochainComplex.mappingCone.triangleh (p • 𝟙 (deg0 (ModuleCat.of ℤ ℤ)))).mor₃
  distinguished := by
    have h : p • 𝟙 kInt = (HomotopyCategory.quotient _ _).map (p • 𝟙 _) := by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rw [h]
    exact HomotopyCategory.mappingCone_triangleh_distinguished _

/-- The mod `2` Moore object `ℤ[0]/2` in `K(Ab)`; non-degenerate: `H⁰(ℤ[0]/2) ≅ ℤ/2 ≠ 0`
(`modTwoMooreComplex_prepWitness_not_isZero`).
Catalogue: ht-con-mod-p-moore-spectrum-relative-version-x-p. -/
def modTwoMooreComplex_prepWitness : ModPCofiber 2 kInt :=
  modPMoore_prepWitness 2

/-- Non-degeneracy: `ℤ[0]/2` is not a zero object of `K(Ab)`: otherwise `2 : ℤ[0] → ℤ[0]` would
be an isomorphism, hence so would `2 = H⁰(2) : ℤ → ℤ`, which misses `1`.
Catalogue: ht-con-mod-p-moore-spectrum-relative-version-x-p. -/
theorem modTwoMooreComplex_prepWitness_not_isZero :
    ¬ IsZero modTwoMooreComplex_prepWitness.obj := fun h => by
  have hiso : IsIso (2 • 𝟙 kInt) :=
    (Triangle.isZero₃_iff_isIso₁ _ modTwoMooreComplex_prepWitness.distinguished).1 h
  let e : HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0 ⋙
      HomotopyCategory.quotient _ _ ⋙ HomotopyCategory.homologyFunctor _ _ 0 ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft _ (HomotopyCategory.homologyFunctorFactors _ _ 0) ≪≫
      HomologicalComplex.homologyFunctorSingleIso _ _ 0
  have h1 : IsIso ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0 ⋙
      HomotopyCategory.quotient _ _ ⋙ HomotopyCategory.homologyFunctor _ _ 0).map
        (2 • 𝟙 (ModuleCat.of ℤ ℤ))) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    have := (HomotopyCategory.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_isIso
      (2 • 𝟙 kInt)
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at this
    exact this
  have h2 : IsIso (2 • 𝟙 (ModuleCat.of ℤ ℤ)) := (NatIso.isIso_map_iff e _).1 h1
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (2 • 𝟙 (ModuleCat.of ℤ ℤ))).1 inferInstance 1
  simp at hx
  omega

end RationalLocalizationSanity

open CategoryTheory Limits MonoidalCategory CategoryTheory.Pretriangulated

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.RationalLocalization

/-- Every subring `R ⊆ ℚ` is the localization of `ℤ` at the integers invertible in `R`. -/
theorem isLocalization_subring (R : Subring ℚ) :
    IsLocalization ((IsUnit.submonoid R).comap (Int.castRingHom R)) R where
  map_units y := by
    rw [algebraMap_int_eq]
    exact y.2
  surj z := by
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (z : ℚ).num * u + ((z : ℚ).den : ℤ) * v = 1 := by
      refine ⟨Int.gcdA (z : ℚ).num (z : ℚ).den, Int.gcdB (z : ℚ).num (z : ℚ).den, ?_⟩
      rw [← Int.gcd_eq_gcd_ab]
      exact_mod_cast (z : ℚ).reduced
    have hd : ((z : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (z : ℚ).den_ne_zero
    have hinv : ((z : ℚ).den : ℚ)⁻¹ ∈ R := by
      have e : ((z : ℚ).den : ℚ)⁻¹ = u • (z : ℚ) + v • (1 : ℚ) := by
        rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
        nth_rw 2 [← Rat.num_div_den (z : ℚ)]
        field_simp
        exact_mod_cast (by linarith : (1 : ℤ) = u * (z : ℚ).num + ((z : ℚ).den : ℤ) * v)
      rw [e]
      exact R.add_mem (R.zsmul_mem z.2 u) (R.zsmul_mem R.one_mem v)
    refine ⟨⟨(z : ℚ).num, ⟨((z : ℚ).den : ℤ), ?_⟩⟩, ?_⟩
    · show IsUnit ((((z : ℚ).den : ℤ) : R))
      exact IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (by simp [hd]))
    · apply Subtype.ext
      simp only [algebraMap_int_eq, eq_intCast, Subring.coe_mul, Subring.coe_intCast]
      push_cast
      exact Rat.mul_den_eq_num (z : ℚ)
  exists_of_eq {x y} h := by
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    rw [algebraMap_int_eq] at h
    have := congrArg (fun r : R => (r : ℚ)) h
    simpa using this

/-- Cochain complexes of abelian groups: preadditive, shifted, monoidal (Mathlib). -/
abbrev Ch : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- An abelian group placed in degree `0`. -/
abbrev deg0 (A : ModuleCat.{0} ℤ) : Ch := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A

/-- `IsLocalizedModule` holds trivially between subsingleton modules. -/
theorem isLocalizedModule_of_subsingleton (S : Submonoid ℤ) {M M' : Type*} [AddCommGroup M]
    [AddCommGroup M'] [Subsingleton M] [Subsingleton M'] (f : M →ₗ[ℤ] M') :
    IsLocalizedModule S f where
  map_units _ := isUnit_of_subsingleton _
  surj _ := ⟨(0, 1), Subsingleton.elim _ _⟩
  exists_of_eq _ := ⟨1, Subsingleton.elim _ _⟩

/-- In nonzero shift, `𝟙⟦k⟧ = ℤ[-k]` has no nonzero map to a complex concentrated in degree `0`. -/
theorem subsingleton_hom_shift (k : ℤ) (hk : k ≠ 0) (A : ModuleCat.{0} ℤ) :
    Subsingleton ((𝟙_ Ch)⟦k⟧ ⟶ deg0 A) := by
  constructor
  intro f g
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases hi : i = 0
  · subst hi
    apply IsZero.eq_of_src
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{0} ℤ))
      (0 + k) (by simpa using hk)
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _

/-- `A ≅ Hom(ℤ, A)`, `a ↦ (1 ↦ a)`. -/
def pointEquiv (A : ModuleCat.{0} ℤ) : A ≃+ (𝟙_ (ModuleCat.{0} ℤ) ⟶ A) where
  toFun a := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)
  invFun f := f.hom (1 : ℤ)
  left_inv a := (LinearMap.toSpanSingleton_apply ℤ A a 1).trans (A.isModule.one_smul a)
  right_inv f := by ext; exact A.isModule.one_smul _
  map_add' a b := by ext; simp

/-- `A ≅ [𝟙⟦0⟧, A[0]]`, `a ↦ (𝟙⟦0⟧ ≅ ℤ[0] --(1 ↦ a)[0]--> A[0])`. -/
def homZeroEquiv (A : ModuleCat.{0} ℤ) : A ≃+ ((𝟙_ Ch)⟦(0 : ℤ)⟧ ⟶ deg0 A) :=
  (pointEquiv A).trans
    ((AddEquiv.ofBijective
      ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).mapAddHom
        (X := 𝟙_ (ModuleCat.{0} ℤ)) (Y := A))
      ⟨Functor.map_injective _, Functor.map_surjective _⟩).trans
      { toFun := fun x => ((shiftFunctorZero Ch ℤ).app (𝟙_ Ch)).hom ≫ x
        invFun := fun y => ((shiftFunctorZero Ch ℤ).app (𝟙_ Ch)).inv ≫ y
        left_inv := fun x => by simp
        right_inv := fun y => by simp
        map_add' := fun x y => Preadditive.comp_add _ _ _ _ _ _ })

theorem homZeroEquiv_apply (A : ModuleCat.{0} ℤ) (a : A) :
    homZeroEquiv A a = ((shiftFunctorZero Ch ℤ).app (𝟙_ Ch)).hom ≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)) :=
  rfl

/-- The inclusion `ℤ → R` as a map of abelian groups. -/
def castHom (R : Subring ℚ) : 𝟙_ (ModuleCat.{0} ℤ) ⟶ ModuleCat.of ℤ R :=
  ModuleCat.ofHom (Algebra.linearMap ℤ R)

theorem homZeroEquiv_comp (R : Subring ℚ) (n : ℤ) :
    homZeroEquiv (𝟙_ (ModuleCat.{0} ℤ)) n ≫
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (castHom R) =
      homZeroEquiv (ModuleCat.of ℤ R) (n : R) := by
  rw [homZeroEquiv_apply, homZeroEquiv_apply, Category.assoc, ← Functor.map_comp]
  congr 2
  ext
  simp only [castHom]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
    one_smul, one_smul]
  show (((algebraMap ℤ R n : R)) : ℚ) = ((n : R) : ℚ)
  rw [algebraMap_int_eq, eq_intCast]

/-- The Moore object `S_R = R[0]` for a subring `R ⊆ ℚ`, in cochain complexes of abelian groups
(with `𝟙 = ℤ[0]`, `π_k X = [ℤ[k], X]`), with unit `ι = (ℤ ↪ R)[0]`: `π_0 ι` is `ℤ → R`, the
localization at the integers invertible in `R`; `π_k ι : 0 → 0` for `k ≠ 0`. -/
def subringMooreComplex (R : Subring ℚ) : SubringMooreSpectrum Ch R where
  obj := deg0 (ModuleCat.of ℤ R)
  unit := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (castHom R)
  isLocalizedModule k := by
    by_cases hk : k = 0
    · subst hk
      have := isLocalization_subring R
      have e : (Preadditive.rightComp ((𝟙_ Ch)⟦(0 : ℤ)⟧)
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map (castHom R))).toIntLinearMap =
          (homZeroEquiv (ModuleCat.of ℤ R)).toIntLinearEquiv.toLinearMap ∘ₗ
            (Algebra.linearMap ℤ R ∘ₗ
              (homZeroEquiv (𝟙_ (ModuleCat.{0} ℤ))).symm.toIntLinearEquiv.toLinearMap) := by
        refine LinearMap.ext fun x => ?_
        obtain ⟨n, rfl⟩ := (homZeroEquiv (𝟙_ (ModuleCat.{0} ℤ))).surjective x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AddEquiv.coe_toIntLinearEquiv,
          AddEquiv.symm_apply_apply]
        exact homZeroEquiv_comp R n
      rw [e]
      have := IsLocalizedModule.of_linearEquiv_right
        ((IsUnit.submonoid R).comap (Int.castRingHom R)) (Algebra.linearMap ℤ R)
        (homZeroEquiv (𝟙_ (ModuleCat.{0} ℤ))).symm.toIntLinearEquiv
      exact IsLocalizedModule.of_linearEquiv _ _ _
    · have := subsingleton_hom_shift k hk (𝟙_ _)
      have := subsingleton_hom_shift k hk (ModuleCat.of ℤ R)
      exact isLocalizedModule_of_subsingleton _ _

/-- The rationalization Moore object `S_ℚ = ℚ[0]` with unit `ℤ[0] → ℚ[0]` (`R = ⊤ = ℚ`). -/
def rationalMooreComplex : SubringMooreSpectrum Ch ⊤ :=
  subringMooreComplex ⊤

/-- Non-degeneracy: `S_ℚ = ℚ[0]` is not a zero object (`π_0 S_ℚ ≅ ℚ ≠ 0`). -/
theorem rationalMooreComplex_not_isZero : ¬ IsZero rationalMooreComplex.obj := fun h => by
  have h10 := (homZeroEquiv (ModuleCat.of ℤ (⊤ : Subring ℚ))).injective
    (h.eq_of_tgt (homZeroEquiv _ 1) (homZeroEquiv _ 0))
  exact one_ne_zero h10

/-- The homotopy category `K(Ab)` of cochain complexes of abelian groups, pretriangulated by
mapping cones (Mathlib). -/
abbrev KAb : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

/-- `ℤ[0]` in `K(Ab)`, the algebraic counterpart of the sphere. -/
abbrev kInt : KAb := (HomotopyCategory.quotient _ _).obj (deg0 (ModuleCat.of ℤ ℤ))

/-- `ℤ[0]/p`: the mapping cone of `p : ℤ[0] → ℤ[0]` (the complex `ℤ --p--> ℤ` in degrees `-1, 0`,
quasi-isomorphic to `ℤ/p`), with its standard triangle `ℤ --p--> ℤ → ℤ/p → ℤ[1]`. -/
def modPMooreComplex (p : ℕ) [Fact p.Prime] : ModPCofiber p kInt where
  obj := (CochainComplex.mappingCone.triangleh (p • 𝟙 (deg0 (ModuleCat.of ℤ ℤ)))).obj₃
  incl := (CochainComplex.mappingCone.triangleh (p • 𝟙 (deg0 (ModuleCat.of ℤ ℤ)))).mor₂
  bdry := (CochainComplex.mappingCone.triangleh (p • 𝟙 (deg0 (ModuleCat.of ℤ ℤ)))).mor₃
  distinguished := by
    have h : p • 𝟙 kInt = (HomotopyCategory.quotient _ _).map (p • 𝟙 _) := by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rw [h]
    exact HomotopyCategory.mappingCone_triangleh_distinguished _

/-- The mod `2` Moore object `ℤ[0]/2`. -/
def modTwoMooreComplex : ModPCofiber 2 kInt :=
  modPMooreComplex 2

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.RationalLocalization

namespace RationalLocalizationSanity

open CategoryTheory.Pretriangulated PrepWitness

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- The unit `ι : 𝕊 → S_R` of a Moore spectrum `S_R` (the Hurewicz map of `𝕊`, Theorem 9.2(i)
at `X = 𝕊`) is an `R`-equivalence.
Catalogue: ht-def-r-equivalence. -/
theorem SubringMooreSpectrum.isREquivalence_unit {R : Subring ℚ} (M : SubringMooreSpectrum C R) :
    IsREquivalence R M.unit := by
  intro k
  have hL := M.isLocalizedModule k
  exact lTensor_bijective_of_isLocalizedModule R
    ((IsUnit.submonoid R).comap (Int.castRingHom R)) (fun s hs => hs)
    (Preadditive.rightComp ((𝟙_ C)⟦k⟧) M.unit).toIntLinearMap

/-- The subring `⊥ ⊆ ℚ` is `ℤ`, as an abelian group.
Catalogue: ht-def-r-equivalence. -/
def botIntEquiv : ℤ ≃ₗ[ℤ] (⊥ : Subring ℚ) :=
  (AddEquiv.ofBijective (Int.castAddHom (⊥ : Subring ℚ))
    ⟨fun a b h => by
      have h' := congrArg (fun r : (⊥ : Subring ℚ) => (r : ℚ)) h
      simp only [Int.coe_castAddHom, Subring.coe_intCast, Int.cast_inj] at h'
      exact h',
    fun r => by
      obtain ⟨n, hn⟩ := Subring.mem_bot.1 r.2
      refine ⟨n, Subtype.ext ?_⟩
      rw [Int.coe_castAddHom, Subring.coe_intCast, hn]⟩).toIntLinearEquiv

/-- `⊥ ⊗ A ≅ A`, `r ⊗ a ↦ r • a`, for the subring `⊥ = ℤ ⊆ ℚ`.
Catalogue: ht-def-r-equivalence. -/
def botTensorEquiv (A : Type*) [AddCommGroup A] : TensorProduct ℤ (⊥ : Subring ℚ) A ≃ₗ[ℤ] A :=
  (TensorProduct.congr botIntEquiv.symm (LinearEquiv.refl ℤ A)).trans (TensorProduct.lid ℤ A)

/-- `botTensorEquiv` is natural.
Catalogue: ht-def-r-equivalence. -/
theorem botTensorEquiv_lTensor {A A' : Type*} [AddCommGroup A] [AddCommGroup A']
    (g : A →ₗ[ℤ] A') (x : TensorProduct ℤ (⊥ : Subring ℚ) A) :
    botTensorEquiv A' (LinearMap.lTensor (⊥ : Subring ℚ) g x) = g (botTensorEquiv A x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul r a =>
    rw [LinearMap.lTensor_tmul]
    exact (map_zsmul g (botIntEquiv.symm r) a).symm
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

/-- At the edge `R = ⊥ = ℤ` (every abelian group is `ℤ`-local), a `ℤ`-equivalence is exactly a
`π_*`-isomorphism: `π_k f` bijective for every `k`.
Catalogue: ht-def-r-equivalence. -/
theorem isREquivalence_bot_iff {A B : C} (f : A ⟶ B) :
    IsREquivalence ⊥ f ↔ ∀ k : ℤ, Function.Bijective (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f) := by
  refine forall_congr' fun k => ?_
  have h : (botTensorEquiv ((𝟙_ C)⟦k⟧ ⟶ B)) ∘
      LinearMap.lTensor (⊥ : Subring ℚ) (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap =
      (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f) ∘ botTensorEquiv ((𝟙_ C)⟦k⟧ ⟶ A) :=
    funext fun x => botTensorEquiv_lTensor _ x
  rw [← (Function.Bijective.of_comp_iff' (botTensorEquiv ((𝟙_ C)⟦k⟧ ⟶ B)).bijective _), h,
    Function.Bijective.of_comp_iff _ (botTensorEquiv ((𝟙_ C)⟦k⟧ ⟶ A)).bijective]

/-- At the edge `R = ⊥ = ℤ`, `X` is `ℤ`-acyclic exactly when every `π_k X` is zero.
Catalogue: ht-def-r-acyclic-spectrum. -/
theorem isRAcyclic_bot_iff (X : C) :
    IsRAcyclic ⊥ X ↔ ∀ k : ℤ, Subsingleton ((𝟙_ C)⟦k⟧ ⟶ X) :=
  forall_congr' fun k => (botTensorEquiv ((𝟙_ C)⟦k⟧ ⟶ X)).toEquiv.subsingleton_congr

/-- `X` is `R`-acyclic exactly when `X → 0` to a zero object is an `R`-equivalence.
Catalogue: ht-def-r-acyclic-spectrum. -/
theorem isRAcyclic_iff_isREquivalence_toZero (R : Subring ℚ) (X : C) {Z : C} (hZ : IsZero Z) :
    IsRAcyclic R X ↔ IsREquivalence R (0 : X ⟶ Z) := by
  refine forall_congr' fun k => ?_
  have hT := isRAcyclic_of_isZero R hZ k
  constructor
  · intro h
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · intro h
    exact ⟨fun x y => h.1 (Subsingleton.elim _ _)⟩

/-- In the model, the unit `ℤ[0] → ℚ[0]` of `S_ℚ` is a `ℚ`-equivalence and not a `ℤ`-equivalence:
on `π_0` it is `ℤ → ℚ`, which misses `1/2`.
Catalogue: ht-def-r-equivalence. -/
theorem ratMoore_prepWitness_unit_isREquivalence :
    IsREquivalence ⊤ ratMoore_prepWitness.unit ∧ ¬ IsREquivalence ⊥ ratMoore_prepWitness.unit := by
  refine ⟨SubringMooreSpectrum.isREquivalence_unit _, fun h => ?_⟩
  obtain ⟨x, hx⟩ := ((isREquivalence_bot_iff _).1 h 0).2
    (homZeroEquiv (ModuleCat.of ℤ (⊤ : Subring ℚ)) ⟨1 / 2, Subring.mem_top _⟩)
  obtain ⟨n, rfl⟩ := (homZeroEquiv (𝟙_ (ModuleCat.{0} ℤ))).surjective x
  have h1 : homZeroEquiv (ModuleCat.of ℤ (⊤ : Subring ℚ)) (n : (⊤ : Subring ℚ)) =
      homZeroEquiv (ModuleCat.of ℤ (⊤ : Subring ℚ)) ⟨1 / 2, Subring.mem_top _⟩ :=
    (homZeroEquiv_comp ⊤ n).symm.trans hx
  have h2 : ((n : (⊤ : Subring ℚ)) : ℚ) = 1 / 2 :=
    congrArg (fun r : (⊤ : Subring ℚ) => (r : ℚ)) ((homZeroEquiv _).injective h1)
  rw [Subring.coe_intCast] at h2
  have h3 : ((2 * n : ℤ) : ℚ) = 1 := by rw [Int.cast_mul, h2]; norm_num
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * m = 1 := ⟨n, by exact_mod_cast h3⟩
  omega

end RationalLocalizationSanity
