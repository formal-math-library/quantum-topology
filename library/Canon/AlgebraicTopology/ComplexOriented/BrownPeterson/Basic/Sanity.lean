import Canon.AlgebraicTopology.ComplexOriented.BrownPeterson.Basic

section

noncomputable section

open CategoryTheory Opposite TopPair SequentialPrespectrum

namespace FormalGroup

theorem hazewinkelPsi_two_X_four :
    hazewinkelPsi 2 ℤ (MvPolynomial.X ⟨4, by norm_num⟩) = MvPolynomial.X ⟨4, by norm_num⟩ := by
  rw [hazewinkelPsi, MvPolynomial.aeval_X, if_pos]
  show 2 ^ Nat.log 2 (2 ^ 2) = 2 ^ 2
  rw [Nat.log_pow (by norm_num)]

theorem hazewinkelPsi_two_X_six :
    hazewinkelPsi 2 ℤ (MvPolynomial.X ⟨6, by norm_num⟩) = 0 := by
  rw [hazewinkelPsi, MvPolynomial.aeval_X, if_neg]
  intro h
  have h3 : 3 ∣ 2 ^ Nat.log 2 6 := h ▸ (by norm_num : 3 ∣ 6)
  exact absurd (Nat.prime_three.dvd_of_dvd_pow h3) (by norm_num)

theorem hazewinkelPsi_comp_self (p : ℕ) (R : Type*) [CommRing R] :
    (hazewinkelPsi p R).comp (hazewinkelPsi p R) = hazewinkelPsi p R := by
  ext i
  simp only [hazewinkelPsi, AlgHom.comp_apply, MvPolynomial.aeval_X]
  split_ifs with h <;> simp [h]

theorem hazewinkelPsi_two_eq_aeval :
    hazewinkelPsi 2 ℤ (MvPolynomial.X ⟨6, by norm_num⟩ + MvPolynomial.X ⟨4, by norm_num⟩) =
      MvPolynomial.aeval (fun i : {n : ℕ // 2 ≤ n} ↦ if i.1 = 6 then 0 else MvPolynomial.X i)
        (MvPolynomial.X ⟨6, by norm_num⟩ + MvPolynomial.X ⟨4, by norm_num⟩ :
          MvPolynomial {n : ℕ // 2 ≤ n} ℤ) := by
  rw [map_add, hazewinkelPsi_two_X_six, hazewinkelPsi_two_X_four, map_add, MvPolynomial.aeval_X,
    MvPolynomial.aeval_X, if_pos rfl, if_neg (by norm_num)]

theorem coeff_two_hazewinkelLogVU_two :
    PowerSeries.coeff 2 (hazewinkelLogVU 2) =
      MvPolynomial.C (2⁻¹ : ℚ) * MvPolynomial.X ⟨2, le_rfl⟩ := by
  simp [hazewinkelLogVU, hazewinkelLogV, PowerSeries.functionalEquationSeries,
    PowerSeries.functionalEquationSeries.go, Finset.sum_range_succ, PowerSeries.coeff_X]

theorem hazewinkelLogVU_subst_hazewinkelAlphaUV (χ : HazewinkelChoice) (p : ℕ) [Fact p.Prime] :
    (hazewinkelLogVU p).subst (hazewinkelAlphaUV χ p) = hazewinkelLog χ := by
  have hp : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hu : IsUnit (PowerSeries.coeff 1 (hazewinkelLogVU p)) := by
    simp [hazewinkelLogVU, hazewinkelLogV, PowerSeries.functionalEquationSeries,
      PowerSeries.functionalEquationSeries.go, hp]
  have h0 : (hazewinkelLogVU p).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [hazewinkelLogVU, hazewinkelLogV, PowerSeries.functionalEquationSeries,
      PowerSeries.functionalEquationSeries.go]
  have hU0 : (hazewinkelLog χ).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hazewinkelLog, PowerSeries.coeff_mk]
    have : {l : List ℕ | (∀ i ∈ l, 2 ≤ i) ∧ l.prod = 0} = ∅ := by
      ext l
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h h0
      exact absurd (h 0 (List.prod_eq_zero_iff.mp h0)) (by omega)
    rw [this]
    simp
  have hU : PowerSeries.HasSubst (hazewinkelLog χ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hU0
  rw [hazewinkelAlphaUV, ← PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.substInvOfIsUnit _ hu) hU,
    PowerSeries.subst_substInvOfIsUnit_right _ h0 hu, PowerSeries.subst_X hU]

theorem constantCoeff_hazewinkelAlphaUV (χ : HazewinkelChoice) (p : ℕ) [Fact p.Prime] :
    (hazewinkelAlphaUV χ p).constantCoeff = 0 := by
  have hU0 : (hazewinkelLog χ).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hazewinkelLog, PowerSeries.coeff_mk]
    have : {l : List ℕ | (∀ i ∈ l, 2 ≤ i) ∧ l.prod = 0} = ∅ := by
      ext l
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h h0
      exact absurd (h 0 (List.prod_eq_zero_iff.mp h0)) (by omega)
    rw [this]
    simp
  exact PowerSeries.constantCoeff_subst_eq_zero hU0 _
    (PowerSeries.constantCoeff_substInvOfIsUnit _ _)

namespace FGL

theorem HazewinkelUCoordinates.eq_of_equiv_eq {L : Type*} [CommRing L] {F₁ F₂ : FGL L}
    {χ : HazewinkelChoice} (e₁ : F₁.HazewinkelUCoordinates χ) (e₂ : F₂.HazewinkelUCoordinates χ)
    (h : e₁.equiv = e₂.equiv) : F₁ = F₂ := by
  have hinj : Function.Injective
      ((MvPolynomial.map (Int.castRingHom ℚ)).comp e₁.equiv.toRingHom) :=
    (MvPolynomial.map_injective _ (RingHom.injective_int _)).comp e₁.equiv.injective
  have h₂ := e₂.map_eq
  rw [← h] at h₂
  have hF : MvPowerSeries.map ((MvPolynomial.map (Int.castRingHom ℚ)).comp e₁.equiv.toRingHom)
      F₁.toFormalGroup.toPowerSeries =
      MvPowerSeries.map ((MvPolynomial.map (Int.castRingHom ℚ)).comp e₁.equiv.toRingHom)
      F₂.toFormalGroup.toPowerSeries :=
    congrArg (fun G : FGL _ ↦ G.toFormalGroup.toPowerSeries) (e₁.map_eq.trans h₂.symm)
  have hP : F₁.toFormalGroup.toPowerSeries = F₂.toFormalGroup.toPowerSeries := by
    ext n
    exact hinj (by simpa only [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff n) hF)
  have hG : F₁.toFormalGroup = F₂.toFormalGroup := _root_.FormalGroup.ext hP
  cases F₁; cases F₂; cases hG; rfl

theorem HazewinkelUCoordinates.isEmpty_punit (F : FGL PUnit.{1}) (χ : HazewinkelChoice) :
    IsEmpty (F.HazewinkelUCoordinates χ) :=
  ⟨fun e ↦ zero_ne_one (e.equiv.symm.injective (Subsingleton.elim _ _))⟩

theorem HazewinkelUCoordinates.equiv_generator_one {L : Type*} [CommRing L] {F : FGL L}
    {χ : HazewinkelChoice} (e : F.HazewinkelUCoordinates χ) :
    e.equiv (e.generator 1) = MvPolynomial.X ⟨2, le_rfl⟩ := by
  rw [HazewinkelUCoordinates.generator, RingEquiv.apply_symm_apply]
  rfl

theorem HazewinkelUCoordinates.generator_injective {L : Type*} [CommRing L] {F : FGL L}
    {χ : HazewinkelChoice} (e : F.HazewinkelUCoordinates χ) : Function.Injective e.generator := by
  intro i j h
  have h' := MvPolynomial.X_injective (e.equiv.symm.injective h)
  simp only [Subtype.mk.injEq, add_left_inj, PNat.coe_inj] at h'
  exact h'

theorem HazewinkelVCoordinates.isUnit_two {L : Type*} [CommRing L] {F : FGL L}
    (e : HazewinkelVCoordinates 3 F) : IsUnit (2 : L) := by
  have h2 : (2 : ℤ) ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primeCompl := by
    simp only [Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
      SetLike.mem_coe, Ideal.mem_span_singleton]
    decide
  have hu : IsUnit (algebraMap ℤ (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) 2) :=
    IsLocalization.map_units _ ⟨2, h2⟩
  have h := (hu.map (MvPolynomial.C : _ →+* MvPolynomial ℕ+ _)).map e.equiv.symm
  simp only [map_ofNat] at h
  exact h

theorem HazewinkelVCoordinates.eq_of_equiv_eq {p : ℕ} [Fact p.Prime] {L : Type*} [CommRing L]
    {F₁ F₂ : FGL L} (e₁ : HazewinkelVCoordinates p F₁) (e₂ : HazewinkelVCoordinates p F₂)
    (h : e₁.equiv = e₂.equiv) : F₁ = F₂ := by
  have h₂ := e₂.map_eq
  rw [← h] at h₂
  have hF : MvPowerSeries.map e₁.equiv.toRingHom F₁.toFormalGroup.toPowerSeries =
      MvPowerSeries.map e₁.equiv.toRingHom F₂.toFormalGroup.toPowerSeries :=
    congrArg (fun G : FGL _ ↦ G.toFormalGroup.toPowerSeries) (e₁.map_eq.trans h₂.symm)
  have hP : F₁.toFormalGroup.toPowerSeries = F₂.toFormalGroup.toPowerSeries := by
    ext n
    exact (show Function.Injective e₁.equiv.toRingHom from e₁.equiv.injective)
      (by simpa only [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff n) hF)
  have hG : F₁.toFormalGroup = F₂.toFormalGroup := _root_.FormalGroup.ext hP
  cases F₁; cases F₂; cases hG; rfl

theorem HazewinkelVCoordinates.equiv_generator {p : ℕ} [Fact p.Prime] {L : Type*} [CommRing L]
    {F : FGL L} (e : HazewinkelVCoordinates p F) (i : ℕ+) :
    e.equiv (e.generator i) = MvPolynomial.X i := by
  rw [HazewinkelVCoordinates.generator, RingEquiv.apply_symm_apply]

theorem HazewinkelVCoordinates.generator_injective {p : ℕ} [Fact p.Prime] {L : Type*}
    [CommRing L] {F : FGL L} (e : HazewinkelVCoordinates p F) : Function.Injective e.generator :=
  fun _ _ h ↦ MvPolynomial.X_injective (e.equiv.symm.injective h)

theorem HazewinkelVCoordinates.bijective_eval₂Hom_generator {p : ℕ} [Fact p.Prime] {L : Type*}
    [CommRing L] {F : FGL L} (e : HazewinkelVCoordinates p F) :
    Function.Bijective (MvPolynomial.eval₂Hom (e.equiv.symm.toRingHom.comp MvPolynomial.C)
      e.generator) := by
  have h : MvPolynomial.eval₂Hom (e.equiv.symm.toRingHom.comp MvPolynomial.C) e.generator =
      e.equiv.symm.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
    · simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.coe_comp,
        Function.comp_apply]
    · simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, HazewinkelVCoordinates.generator,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [h]
  exact e.equiv.symm.bijective

theorem baseChange_refl_obj {R : Type*} [CommRing R] (G : FGL R) :
    (baseChange (RingEquiv.refl R).toRingHom).obj G = G := by
  have hG : ((baseChange (RingEquiv.refl R).toRingHom).obj G).toFormalGroup = G.toFormalGroup :=
    _root_.FormalGroup.ext (by
      show MvPowerSeries.map (RingHom.id R) G.toFormalGroup.toPowerSeries = _
      rw [MvPowerSeries.map_id]; rfl)
  revert hG
  generalize (baseChange (RingEquiv.refl R).toRingHom).obj G = G₁
  intro hG
  cases G₁; cases G; cases hG; rfl

def hazewinkelVCoordinatesTwo : HazewinkelVCoordinates 2
    ((baseChange (MvPolynomial.map (Int.castRingHom
      (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)}))))).obj (hazewinkelV 2)) where
  equiv := RingEquiv.refl _
  map_eq := baseChange_refl_obj _

theorem hazewinkelVCoordinatesTwo_generator_three :
    hazewinkelVCoordinatesTwo.generator 3 = MvPolynomial.X 3 := rfl

end FGL

end FormalGroup

end
end
