import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Divisibility

/-!
# Homomorphisms of formal group laws of finite height are rigid

Let `φ : R → S` be a surjective local ring homomorphism with nilpotent kernel, `S` of characteristic
`p`. If `F` has finite height over `S`, then a homomorphism `F → G` over `R` is determined by its
image over `S`.
-/

noncomputable section

open MvPowerSeries ComplementaryLemmas.FunctionalEquation

namespace ComplementaryLemmas.FormalGroup

variable {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}

/-- A series that is `X ^ q` times a unit modulo a nilpotent ideal is no zero divisor. -/
theorem eq_zero_of_mul_eq_zero [IsLocalHom φ] (hφ : Function.Surjective φ) {N : ℕ}
    (hN : RingHom.ker φ ^ N = ⊥) {P : PowerSeries R} {q : ℕ} {w : (PowerSeries S)ˣ}
    (hP : PowerSeries.map φ P = PowerSeries.X ^ q * (w : PowerSeries S)) {f : PowerSeries R}
    (hf : f * P = 0) : f = 0 := by
  choose g hg using hφ
  set W : PowerSeries R := PowerSeries.mk fun n ↦ g (PowerSeries.coeff n (w : PowerSeries S))
  have hW : PowerSeries.map φ W = w := PowerSeries.ext fun n ↦ by
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hg]
  obtain ⟨u, hu⟩ : IsUnit W := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    refine IsUnit.of_map φ _ ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_map, hW,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.isUnit_constantCoeff _ w.isUnit
  have hε : P - PowerSeries.X ^ q * W ∈ coeffIdeal Unit (RingHom.ker φ) := by
    refine sub_mem_coeffIdeal_ker ?_
    change PowerSeries.map φ P = PowerSeries.map φ _
    rw [hP, map_mul, map_pow, PowerSeries.map_X, hW]
  have key (j : ℕ) : f ∈ coeffIdeal Unit (RingHom.ker φ ^ j) := by
    induction j with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact mem_coeffIdeal.2 fun _ ↦ Submodule.mem_top
    | succ j ih =>
      have h1 : f * PowerSeries.X ^ q =
          -(f * (P - PowerSeries.X ^ q * W)) * ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
        rw [Units.eq_mul_inv_iff_mul_eq, hu, mul_sub, hf, zero_sub, neg_neg, mul_assoc]
      have h2 : f * PowerSeries.X ^ q ∈ coeffIdeal Unit (RingHom.ker φ ^ (j + 1)) := by
        rw [h1, pow_succ]
        exact Ideal.mul_mem_right _ _ (Submodule.neg_mem _ (mul_mem_coeffIdeal ih hε))
      refine mem_coeffIdeal.2 fun d ↦ ?_
      have h3 : PowerSeries.coeff (d () + q) (f * PowerSeries.X ^ q) ∈ RingHom.ker φ ^ (j + 1) :=
        mem_coeffIdeal.1 h2 _
      rw [PowerSeries.coeff_mul_X_pow] at h3
      rw [Finsupp.unique_single d]
      exact h3
  refine MvPowerSeries.ext fun n ↦ ?_
  have := mem_coeffIdeal.1 (key N) n
  rwa [hN] at this

/-- Let `P` be a series without constant term that is no zero divisor. Then `δ(P) = 0` only for
`δ = 0`. -/
theorem eq_zero_of_subst_eq_zero {P : PowerSeries R} (h0 : P.constantCoeff = 0)
    (hP : ∀ f : PowerSeries R, f * P = 0 → f = 0) {δ : PowerSeries R} (h : δ.subst P = 0) :
    δ = 0 := by
  by_contra hδ
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have hpow (m : ℕ) (f : PowerSeries R) (hf : f * P ^ m = 0) : f = 0 := by
    induction m with
    | zero => rwa [pow_zero, mul_one] at hf
    | succ m ih => exact ih (hP _ (by rwa [mul_assoc, ← pow_succ]))
  have e := PowerSeries.X_pow_order_mul_divXPowOrder (f := δ)
  rw [← e, PowerSeries.subst_mul hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs,
    mul_comm] at h
  have h1 : constantCoeff (MvPowerSeries.subst (fun _ : Unit ↦ P) δ.divXPowOrder) = 0 := by
    have h2 : MvPowerSeries.subst (fun _ : Unit ↦ P) δ.divXPowOrder = 0 := hpow _ _ h
    rw [h2, map_zero]
  rw [constantCoeff_subst_of_forall hs.const fun _ ↦ h0] at h1
  exact hδ (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 h1)

variable {F G : FormalGroup R} [G.IsComm] {p n : ℕ} [hp : Fact p.Prime] [CharP S p]

/-- Let `φ : R → S` be a surjective local ring homomorphism with nilpotent kernel, `S` of
characteristic `p`, and `F` of finite height over `S`. A homomorphism `F → G` over `R` is determined
by its image over `S`. -/
theorem hom_ext_of_map [IsLocalHom φ] (hφ : Function.Surjective φ) {s : ℕ}
    (hs : RingHom.ker φ ^ (s + 1) = ⊥) (hF : (F.map φ).HasHeight p n) {α β : F.Hom G}
    (h : PowerSeries.map φ α.toPowerSeries = PowerSeries.map φ β.toPowerSeries) : α = β := by
  obtain ⟨γ, u, hγ, hu⟩ := exists_hom_sub α β
  have hp0 : (p : R) ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have h0 : p ^ s • pointOfHom γ = 0 := by
    rw [pow_nsmul_eq_of_sub_mem G (y := 0) hp0 hs, nsmul_zero]
    rw [FormalGroup.zero_apply, sub_zero]
    change γ.toPowerSeries ∈ _
    rw [hu]
    exact Ideal.mul_mem_right _ _ (sub_mem_coeffIdeal_ker h)
  set P := p ^ s • pointOfHom (FormalGroup.Hom.id F) with hP
  have hP0 : PowerSeries.constantCoeff P.val = 0 :=
    (coeff_nsmul_of_constantCoeff F (constantCoeff_pointOfHom _) _).1
  obtain ⟨w, hw⟩ := exists_pow_nsmul_eq_mul hF s
  have hPφ : PowerSeries.map φ P.val = PowerSeries.X ^ p ^ (n * s) * (w : PowerSeries S) := by
    rw [← hw]
    refine congrArg Subtype.val (a₁ := mapPoint F φ Unit P) ?_
    rw [hP, map_nsmul]
    congr 1
    exact Subtype.ext (PowerSeries.map_X φ)
  have h1 : γ.toPowerSeries.subst P.val = 0 := by
    refine congrArg Subtype.val (a₁ := homPoint γ Unit P) (a₂ := 0) ?_
    rw [hP, map_nsmul, ← h0]
    congr 1
    exact Subtype.ext (PowerSeries.X_subst _)
  have h2 := eq_zero_of_subst_eq_zero hP0 (fun f hf ↦ eq_zero_of_mul_eq_zero hφ hs hPφ hf) h1
  refine FormalGroup.Hom.ext ?_
  refine congrArg Subtype.val (a₁ := pointOfHom α) (a₂ := pointOfHom β) ?_
  rw [hγ, show pointOfHom γ = 0 from Subtype.ext h2, _root_.zero_add]

end ComplementaryLemmas.FormalGroup
