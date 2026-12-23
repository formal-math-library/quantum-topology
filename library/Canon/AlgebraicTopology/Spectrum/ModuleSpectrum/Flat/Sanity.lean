import Canon.AlgebraicTopology.Spectrum.ModuleSpectrum.Flat
import Canon.QT.Witnesses.AlgebraicTopology.Spectrum.ModuleSpectrum.Tor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RingTheory.Localization.FractionRing

universe v₁ v₂ v₃ u₁ u₂ u₃ v u

open CategoryTheory Limits

/-- If `[X[n], Y[n]]` is a subsingleton, so is `[X, Y]` (the shift is faithful). -/
theorem CategoryTheory.subsingleton_hom_of_shift {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {X Y : C} (n : ℤ) (h : Subsingleton (X⟦n⟧ ⟶ Y⟦n⟧)) : Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => (shiftFunctor C n).map_injective (@Subsingleton.elim _ h _ _)⟩

/-- If `[X[-1], Y]` is a subsingleton, so is `[X, Y[1]]`. -/
theorem CategoryTheory.subsingleton_hom_shift_one {C : Type u} [Category.{v} C] [HasShift C ℤ]
    {X Y : C} (h : Subsingleton (X⟦(-1 : ℤ)⟧ ⟶ Y)) : Subsingleton (X ⟶ Y⟦(1 : ℤ)⟧) :=
  ⟨fun _ _ => (shiftFunctor C (-1 : ℤ)).map_injective <|
    (cancel_mono ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)).hom.app Y)).1
      (@Subsingleton.elim _ h _ _)⟩

/-- `ℤ[S^{-1}] ≅ ℚ` for `S = ℤ ∖ {0}`, and the fraction `1/2` goes to `1/2`. -/
theorem localization_int_mk_one_two :
    IsLocalization.algEquiv (nonZeroDivisors ℤ) (Localization (nonZeroDivisors ℤ)) ℚ
      (Localization.mk 1 ⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩) = 1 / 2 := by
  rw [Localization.mk_eq_mk'_apply, IsLocalization.algEquiv_mk', IsFractionRing.mk'_eq_div]
  simp

namespace ModuleSpectrum.HomotopyData

variable {RMod : Type u₁} {LMod : Type u₂} {Sp : Type u₃} [Category.{v₁} RMod]
  [Category.{v₂} LMod] [Category.{v₃} Sp] [Preadditive RMod] [Preadditive LMod] [Preadditive Sp]
  [HasShift RMod ℤ] [HasShift LMod ℤ] [HasShift Sp ℤ] [∀ n : ℤ, (shiftFunctor Sp n).Additive]
  (D : HomotopyData RMod LMod Sp)

/-- `R`, as a left module over itself, is free: `R = ∐_{PUnit} R`. -/
theorem isFree_unitLeft : D.IsFree D.unitLeft :=
  ⟨PUnit.{v₂ + 1}, Cofan.mk D.unitLeft fun _ => 𝟙 _,
    ⟨Cofan.IsColimit.mk _ (fun t => t.inj PUnit.unit) (fun t j => by cases j; simp)
      (fun t m hm => by simpa using hm PUnit.unit)⟩, ⟨Iso.refl _⟩⟩

/-- The zero module is free, on the empty family. -/
theorem isFree_of_isZero {M : LMod} (hM : IsZero M) : D.IsFree M :=
  ⟨PEmpty.{v₂ + 1}, Cofan.mk M fun j => j.elim,
    ⟨Cofan.IsColimit.mk _ (fun t => hM.to_ t.pt) (fun _ j => j.elim)
      (fun _ _ _ => hM.eq_of_src _ _)⟩, ⟨Iso.refl _⟩⟩

/-- `R`, as a left module over itself, is finitely generated free: `R = R^{⊕ 1}`. -/
theorem isFinitelyGeneratedFree_unitLeft : D.IsFinitelyGeneratedFree D.unitLeft :=
  ⟨1, Cofan.mk D.unitLeft fun _ => 𝟙 _,
    ⟨Cofan.IsColimit.mk _ (fun t => t.inj 0) (fun t j => by rw [Subsingleton.elim j 0]; simp)
      (fun t m hm => by simpa using hm 0)⟩, ⟨Iso.refl _⟩⟩

/-- The zero module is finitely generated free: `0 = R^{⊕ 0}`. -/
theorem isFinitelyGeneratedFree_of_isZero {M : LMod} (hM : IsZero M) :
    D.IsFinitelyGeneratedFree M :=
  ⟨0, Cofan.mk M fun j => Fin.elim0 j,
    ⟨Cofan.IsColimit.mk _ (fun t => hM.to_ t.pt) (fun _ j => Fin.elim0 j)
      (fun _ _ _ => hM.eq_of_src _ _)⟩, ⟨Iso.refl _⟩⟩

/-- Over a connective `R`, a finitely generated free module `R^{⊕ n}` is connective. -/
theorem connective_of_isFinitelyGeneratedFree
    (hR : ∀ n : ℤ, n < 0 → Subsingleton (D.unitLeft⟦n⟧ ⟶ D.unitLeft)) {M : LMod}
    (hM : D.IsFinitelyGeneratedFree M) (m : ℤ) (hm : m < 0) : Subsingleton (D.unitLeft⟦m⟧ ⟶ M) := by
  obtain ⟨n, c, ⟨hc⟩, ⟨e⟩⟩ := hM
  have hs := hR m hm
  have hb := biconeIsBilimitOfColimitCoconeOfIsColimit hc
  exact ⟨fun f g => (cancel_mono e.inv).1
    (hb.isLimit.hom_ext fun _ => @Subsingleton.elim _ hs _ _)⟩

/-- Over a connective `R`, `R` is projective. -/
theorem isProjective_unitLeft (hR : ∀ n : ℤ, n < 0 → Subsingleton (D.unitLeft⟦n⟧ ⟶ D.unitLeft)) :
    D.IsProjective D.unitLeft :=
  ⟨hR, fun _ hQ => subsingleton_hom_shift_one (hQ (-1) (by norm_num))⟩

/-- The zero module is projective. -/
theorem isProjective_of_isZero {P : LMod} (hP : IsZero P) : D.IsProjective P :=
  ⟨fun _ _ => ⟨hP.eq_of_tgt⟩, fun _ _ => ⟨hP.eq_of_src⟩⟩

/-- Over a connective `R ≠ 0`, the suspension `R[1]` is not projective: `Ext^1(R[1], R) = π_0 R`.
-/
theorem not_isProjective_shift_one
    (hR : ∀ n : ℤ, n < 0 → Subsingleton (D.unitLeft⟦n⟧ ⟶ D.unitLeft))
    [Nontrivial (D.unitLeft ⟶ D.unitLeft)] : ¬ D.IsProjective (D.unitLeft⟦(1 : ℤ)⟧) := fun h =>
  haveI := subsingleton_hom_of_shift (1 : ℤ) (h.2 D.unitLeft hR)
  false_of_nontrivial_of_subsingleton (D.unitLeft ⟶ D.unitLeft)

/-- For `R ≠ 0`, the desuspension `R[-1]` is not projective: it is not connective. -/
theorem not_isProjective_shift_neg_one [Nontrivial (D.unitLeft ⟶ D.unitLeft)] :
    ¬ D.IsProjective (D.unitLeft⟦(-1 : ℤ)⟧) := fun h =>
  haveI := subsingleton_hom_of_shift (-1 : ℤ) (h.1 (-1) (by norm_num))
  false_of_nontrivial_of_subsingleton (D.unitLeft ⟶ D.unitLeft)

/-- `R` is its own dual, `R^∨ = R_R`, through
`[R, N] ≃ [R[0], N] ≃ [𝕊[0], N] ≃ [𝕊, R ⊗_R N]` (`unit_free_left`, the left unitor). -/
noncomputable def unitDualModule : D.DualModule D.unitLeft where
  dual := D.unitRight
  homEquiv N := ((((shiftFunctorZero LMod ℤ).app D.unitLeft).symm.homCongr (Iso.refl N)).trans
    (Equiv.ofBijective _ (D.unit_free_left N 0))).trans
    (((shiftFunctorZero Sp ℤ).app D.sphere).homCongr (D.leftUnitor.app N).symm)
  homEquiv_naturality g f := by
    simp [Iso.homCongr_apply]

/-- `R` has a dual, and it is `R` as a right module over itself. -/
theorem exists_dualModule_unitLeft : ∃ d : D.DualModule D.unitLeft, d.dual = D.unitRight :=
  ⟨D.unitDualModule, rfl⟩

/-- Yoneda: the bijection `[M, N] ≃ π_0(M^∨ ⊗_R N)` is determined by the coevaluation class
`c = homEquiv (𝟙 M) ∈ π_0(M^∨ ⊗_R M)`: `g ↦ (id ⊗ g) ∘ c`. -/
theorem DualModule.homEquiv_eq_comp {M N : LMod} (d : D.DualModule M) (g : M ⟶ N) :
    d.homEquiv N g = d.homEquiv M (𝟙 M) ≫ (D.tensor.obj d.dual).map g := by
  rw [← d.homEquiv_naturality, Category.id_comp]

/-- For a zero module `M`, every `π_0(M^∨ ⊗_R N)` is trivial. -/
theorem DualModule.subsingleton_of_isZero {M : LMod} (hM : IsZero M) (d : D.DualModule M)
    (N : LMod) : Subsingleton (D.sphere ⟶ (D.tensor.obj d.dual).obj N) :=
  haveI : Subsingleton (M ⟶ N) := ⟨hM.eq_of_src⟩
  (d.homEquiv N).symm.subsingleton

/-- `R` has Tor-amplitude `≤ 0`: `N ⊗_R R ≃ N` for discrete `N`. -/
theorem hasTorAmplitudeLE_zero_unitLeft : D.HasTorAmplitudeLE 0 D.unitLeft := by
  intro N hN i hi
  have h₁ := hN i hi.ne'
  have h₂ : Subsingleton (D.sphere⟦i⟧ ⟶ D.forgetRight.obj N) := (D.unit_free N i).2.subsingleton
  exact ⟨fun f g => (cancel_mono (D.rightUnitor.hom.app N)).1 (@Subsingleton.elim _ h₂ _ _)⟩

/-- Over a discrete `R ≠ 0`, `R` does not have Tor-amplitude `≤ -1`: `π_0(R ⊗_R R) = π_0 R`. -/
theorem not_hasTorAmplitudeLE_neg_one_unitLeft
    (hR : ∀ i : ℤ, i ≠ 0 → Subsingleton (D.unitRight⟦i⟧ ⟶ D.unitRight))
    [Nontrivial (D.unitRight⟦(0 : ℤ)⟧ ⟶ D.unitRight)] :
    ¬ D.HasTorAmplitudeLE (-1) D.unitLeft := by
  intro h
  have h₀ := h D.unitRight hR 0 (by norm_num)
  have h₁ : Subsingleton (D.sphere⟦(0 : ℤ)⟧ ⟶ D.forgetRight.obj D.unitRight) :=
    ⟨fun f g => (cancel_mono (D.rightUnitor.inv.app D.unitRight)).1
      (@Subsingleton.elim _ h₀ _ _)⟩
  have h₂ := (D.unit_free D.unitRight 0).1.subsingleton
  exact false_of_nontrivial_of_subsingleton (D.unitRight⟦(0 : ℤ)⟧ ⟶ D.unitRight)

/-- Tor-amplitude `≤ n` implies Tor-amplitude `≤ m` for `n ≤ m`. -/
theorem HasTorAmplitudeLE.mono {n m : ℤ} {M : LMod} (h : D.HasTorAmplitudeLE n M) (hnm : n ≤ m) :
    D.HasTorAmplitudeLE m M :=
  fun N hN i hi => h N hN i (lt_of_le_of_lt hnm hi)

/-- `R` has finite Tor-amplitude. -/
theorem hasFiniteTorAmplitude_unitLeft : D.HasFiniteTorAmplitude D.unitLeft :=
  ⟨0, D.hasTorAmplitudeLE_zero_unitLeft⟩

end ModuleSpectrum.HomotopyData

open QT.Witnesses.AlgebraicTopology.Spectrum.ModuleSpectrum.Tor in
/-- In the `Hℚ` model, `R = Hℚ` has a dual (itself). -/
theorem ModuleSpectrum.HomotopyData.nonempty_dualModule_hq :
    Nonempty (homotopyDataHQ.DualModule homotopyDataHQ.unitLeft) :=
  ⟨homotopyDataHQ.unitDualModule⟩

