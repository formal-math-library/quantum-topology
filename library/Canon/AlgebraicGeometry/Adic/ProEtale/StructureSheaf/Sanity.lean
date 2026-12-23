import Canon.AlgebraicGeometry.Adic.ProEtale.StructureSheaf

universe u

open TensorProduct WittVector PeriodSheaf

noncomputable section

section PeriodRing

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- `p` is invertible in `B_inf` (which is therefore not `A_inf`). -/
theorem binf_isUnit_natCast : IsUnit (p : Binf O p) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := Binf O p) (p : Ainf O p)

/-- `p` is a non-zero-divisor of `A_inf = W(O♭)`: `p = V ∘ F` with `F` bijective on the perfect
`O♭` and `V` injective. -/
theorem p_mem_nonZeroDivisors_ainf : (p : Ainf O p) ∈ nonZeroDivisors (Ainf O p) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  rw [← WittVector.verschiebung_frobenius] at hx
  have hF : WittVector.frobenius x = WittVector.frobenius (0 : Ainf O p) := by
    rw [map_zero]
    ext n
    have := congrArg (fun y => WittVector.coeff y (n + 1)) hx
    simpa [WittVector.verschiebung_coeff_succ] using this
  exact (WittVector.frobenius_bijective p (PreTilt O p)).injective hF

/-- Characterisation 3: `A_inf → B_inf` is injective (`W(O♭)` is `p`-torsion free). -/
theorem ainf_to_binf_injective : Function.Injective (algebraMap (Ainf O p) (Binf O p)) :=
  IsLocalization.injective (M := Submonoid.powers (p : Ainf O p)) (Binf O p)
    (Submonoid.powers_le.mpr (p_mem_nonZeroDivisors_ainf O p))

/-- Boundary case: `B_inf` is never the zero ring, since `p` is not nilpotent in `W(O♭)`. -/
theorem binf_nontrivial : Nontrivial (Binf O p) := by
  have : Nontrivial (PreTilt O p) := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  exact (ainf_to_binf_injective O p).nontrivial

variable [IsAdicComplete (Ideal.span {(p : O)}) O]

/-- `θ` on `B_inf` is Mathlib's `fontaineThetaInvertP`. -/
theorem binf_theta_eq_fontaineThetaInvertP : Binf.theta O p = fontaineThetaInvertP O p :=
  rfl

/-- `θ([x]) = x♯` for `x ∈ O♭`: `θ` on `B_inf` extends Fontaine's `θ` on `A_inf`. -/
theorem binf_theta_teichmuller (x : PreTilt O p) :
    Binf.theta O p (algebraMap (Ainf O p) (Binf O p) (teichmuller p x)) =
      algebraMap O (Localization.Away (p : O)) (PreTilt.untilt x) := by
  simp [Binf.theta, fontaineThetaInvertP, Localization.awayLift, IsLocalization.Away.lift_eq,
    fontaineTheta_teichmuller]

end PeriodRing

section Tilted

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : CompletedPlus R p)]

/-- Frobenius is bijective on `Ô_{X♭}⁺(U)`: it is the limit along Frobenius, not `Ô_X⁺(U)/p`. -/
theorem tiltedPlus_bijective_frobenius : Function.Bijective (frobenius (TiltedPlus R p) p) :=
  PerfectRing.bijective_frobenius

variable (K : Type u) [CommRing K] [Fact ¬IsUnit (p : K)] [Algebra K R]

/-- If every non-zero-divisor of `K♭⁺` is a unit (`K♭⁺ = K♭`), then `Ô_{X♭}(U) = Ô_{X♭}⁺(U)`:
extending scalars to `K♭` inverts only elements coming from `K♭⁺`. -/
theorem tiltedCompleted_bijective_of_isUnit
    (h : ∀ s ∈ nonZeroDivisors (PreTilt K p), IsUnit s) :
    Function.Bijective (algebraMap (TiltedPlus R p) (TiltedCompleted R p K)) := by
  have H : (nonZeroDivisors (PreTilt K p)).map (tiltMap R p K) ≤ IsUnit.submonoid _ := by
    rintro _ ⟨s, hs, rfl⟩
    exact (h s hs).map _
  exact (IsLocalization.atUnits (TiltedPlus R p) _ (S := TiltedCompleted R p K) H).bijective

/-- If `K♭⁺ → Ô_{X♭}⁺(U)` is injective between domains, `Ô_{X♭}(U)` is not the zero ring. -/
theorem tiltedCompleted_nontrivial [IsDomain (PreTilt K p)] [IsDomain (TiltedPlus R p)]
    (hinj : Function.Injective (tiltMap R p K)) : Nontrivial (TiltedCompleted R p K) := by
  have H : (nonZeroDivisors (PreTilt K p)).map (tiltMap R p K) ≤
      nonZeroDivisors (TiltedPlus R p) := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
      nonZeroDivisors.ne_zero hs (hinj (h0.trans (map_zero _).symm))
  exact (IsLocalization.injective (S := TiltedCompleted R p K) H).nontrivial

/-- Lemma 5.10(i), rational half: for a pseudo-uniformiser `ϖ` of `K♭⁺` (a
non-zero-divisor that every non-zero-divisor divides a power of), `Ô_{X♭}(U) = R♭ = R♭⁺[1/ϖ]`,
upstream's `CompletedTilt R p (tiltMap ϖ)`. -/
theorem nonempty_tiltedCompleted_algEquiv_completedTilt (ϖ : PreTilt K p)
    (hϖ : ϖ ∈ nonZeroDivisors (PreTilt K p))
    (hdvd : ∀ s ∈ nonZeroDivisors (PreTilt K p), ∃ n : ℕ, s ∣ ϖ ^ n) :
    Nonempty (TiltedCompleted R p K ≃ₐ[TiltedPlus R p] CompletedTilt R p (tiltMap R p K ϖ)) := by
  classical
  have hle : Submonoid.powers (tiltMap R p K ϖ) ≤
      (nonZeroDivisors (PreTilt K p)).map (tiltMap R p K) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨ϖ ^ n, pow_mem hϖ n, map_pow _ _ _⟩
  have hdv : ∀ x ∈ (nonZeroDivisors (PreTilt K p)).map (tiltMap R p K),
      ∃ m ∈ Submonoid.powers (tiltMap R p K ϖ), x ∣ m := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨n, hn⟩ := hdvd s hs
    exact ⟨tiltMap R p K ϖ ^ n, ⟨n, rfl⟩, map_pow (tiltMap R p K) ϖ n ▸ map_dvd _ hn⟩
  have : IsLocalization ((nonZeroDivisors (PreTilt K p)).map (tiltMap R p K))
      (CompletedTilt R p (tiltMap R p K ϖ)) :=
    IsLocalization.of_le_of_exists_dvd _ _ hle hdv
  exact ⟨IsLocalization.algEquiv ((nonZeroDivisors (PreTilt K p)).map (tiltMap R p K)) _ _⟩

end Tilted

section Differentials

variable (S A : Type u) [CommRing S] [CommRing A] [Algebra S A] (ΩX : Type u) [AddCommGroup ΩX]
  [Module S ΩX]

/-- On `U = X` (`O_X(U) = S`), `Ω¹_X(X) = Ω¹_{X_ét}(X)`. -/
theorem proEtaleOmega_self : Nonempty (ProEtaleOmega S S ΩX ≃ₗ[S] ΩX) :=
  ⟨TensorProduct.lid S ΩX⟩

/-- `Ω¹_X(U)` is free of the rank of `Ω¹_{X_ét}(X)` (the dimension, for `X` smooth). -/
theorem finrank_proEtaleOmega [Nontrivial S] [Nontrivial A] [Module.Free S ΩX] :
    Module.finrank A (ProEtaleOmega S A ΩX) = Module.finrank S ΩX :=
  Module.finrank_baseChange

/-- `Ω⁰_X = O_X`: the zeroth exterior power is the unit submodule. -/
theorem proEtaleOmegaPow_zero : proEtaleOmegaPow S A ΩX 0 = 1 :=
  pow_zero _

/-- `Ω¹_X` is the first exterior power: the image of `Ω¹_X(U)` in the exterior algebra. -/
theorem proEtaleOmegaPow_one :
    proEtaleOmegaPow S A ΩX 1 = LinearMap.range (ExteriorAlgebra.ι A) :=
  pow_one _

/-- Dimension zero: if `Ω¹_{X_ét}(X) = 0`, then `Ω^i_X = 0` for every `i ≠ 0`. -/
theorem proEtaleOmegaPow_eq_bot_of_subsingleton [Subsingleton ΩX] (i : ℕ) (hi : i ≠ 0) :
    proEtaleOmegaPow S A ΩX i = ⊥ := by
  have h : LinearMap.range (ExteriorAlgebra.ι A (M := ProEtaleOmega S A ΩX)) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    exact Subsingleton.elim _ _
  simp only [proEtaleOmegaPow, ExteriorAlgebra.exteriorPower, h]
  exact Submodule.bot_pow hi

/-- Rank one: if `Ω¹_{X_ét}(X) ≅ S` (a curve), then `Ω²_X = 0`. This is what tells exterior
powers from symmetric or tensor powers. -/
theorem proEtaleOmegaPow_two_eq_bot_of_linearEquiv (e : ΩX ≃ₗ[S] S) :
    proEtaleOmegaPow S A ΩX 2 = ⊥ := by
  have hg : ∀ z : ProEtaleOmega S A ΩX, ∃ a : A, z = a • ((1 : A) ⊗ₜ e.symm 1) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, (zero_smul _ _).symm⟩
    | tmul a ω =>
      refine ⟨e ω • a, ?_⟩
      conv_lhs => rw [← e.symm_apply_apply ω, ← mul_one (e ω), ← smul_eq_mul, map_smul]
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (add_smul _ _ _).symm⟩
  rw [proEtaleOmegaPow, ExteriorAlgebra.exteriorPower, eq_bot_iff, pow_two]
  refine Submodule.mul_le.2 ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨a, rfl⟩ := hg x
  obtain ⟨b, rfl⟩ := hg y
  rw [Submodule.mem_bot, map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
    smul_zero]

end Differentials

section Structural

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : CompletedPlus R p)]
  (κ A : Type u) [CommRing κ] [CommRing A] [Algebra (WittVector p κ) A]
  [Algebra (WittVector p κ) (Binf (CompletedPlus R p) p)]

/-- `p` is invertible in `OB_inf`. -/
theorem oBinf_isUnit_natCast : IsUnit (p : OBinf R p κ A) := by
  simpa using (binf_isUnit_natCast (CompletedPlus R p) p).map
    (Algebra.TensorProduct.includeRight (R := WittVector p κ) (A := A))

/-- The tensor product is over `W(κ)`: `w a ⊗ b = a ⊗ w b`, so `w ⊗ 1 = 1 ⊗ w`. -/
theorem oBinf_algebraMap_tmul_one (w : WittVector p κ) :
    (algebraMap (WittVector p κ) A w ⊗ₜ (1 : Binf (CompletedPlus R p) p) : OBinf R p κ A) =
      1 ⊗ₜ algebraMap (WittVector p κ) (Binf (CompletedPlus R p) p) w := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one w, TensorProduct.smul_tmul]

/-- Degenerate case: if `O_X(U) = 0`, then `OB_inf(U) = O_X(U) ⊗_{W(κ)} B_inf(U) = 0`. -/
theorem oBinf_subsingleton [Subsingleton A] : Subsingleton (OBinf R p κ A) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [Algebra.TensorProduct.one_def, Subsingleton.elim (1 : A) 0, zero_tmul]

variable {R p κ A}

/-- `θ_O(a ⊗ [x]) = ι(a) x♯`: `θ_O` is `ι ⊗ θ` with Fontaine's `θ`. -/
theorem oBinf_theta_tmul_teichmuller [Algebra (WittVector p κ) (Completed R p)]
    (ι : A →ₐ[WittVector p κ] Completed R p)
    (hθ : ∀ w : WittVector p κ, Binf.theta (CompletedPlus R p) p (algebraMap _ _ w) =
      algebraMap _ (Completed R p) w) (a : A) (x : TiltedPlus R p) :
    OBinf.theta ι hθ (a ⊗ₜ algebraMap (Ainf (CompletedPlus R p) p) _ (teichmuller p x)) =
      ι a * algebraMap (CompletedPlus R p) (Completed R p) (PreTilt.untilt x) := by
  rw [OBinf.theta, Algebra.TensorProduct.productMap_apply_tmul]
  exact congrArg (ι a * ·) (binf_theta_teichmuller (CompletedPlus R p) p x)

variable (S : Type u) [CommRing S] [Algebra (WittVector p κ) S] [Algebra S A]
  [IsScalarTower (WittVector p κ) S A] (ΩX : Type u) [AddCommGroup ΩX] [Module S ΩX]
  (d : Derivation (WittVector p κ) A (ProEtaleOmega S A ΩX))

/-- `∇(a ⊗ b) = (1 ⊗ b) ⊗ d a`: `∇` extends `d` on `O_X` and kills `B_inf`. -/
theorem oBinf_connection_tmul (a : A) (b : Binf (CompletedPlus R p) p) :
    OBinf.connection S ΩX d (a ⊗ₜ b) = ((1 : A) ⊗ₜ b) ⊗ₜ d a := by
  simp only [OBinf.connection, connectionInfOB, LinearEquiv.restrictScalars_toLinearMap,
    LinearMap.coe_comp, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.rTensor_tmul, Derivation.coeFn_coe, LinearEquiv.trans_apply,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, comm_tmul]

/-- `B_inf` is horizontal: `∇(1 ⊗ b) = 0`. -/
theorem oBinf_connection_one_tmul (b : Binf (CompletedPlus R p) p) :
    OBinf.connection S ΩX d ((1 : A) ⊗ₜ b) = 0 := by
  rw [oBinf_connection_tmul, Derivation.map_one_eq_zero, tmul_zero]

/-- `∇` is `B_inf`-linear: `∇((1 ⊗ b) x) = (1 ⊗ b) ∇x`. -/
theorem oBinf_connection_one_tmul_mul (b : Binf (CompletedPlus R p) p) (x : OBinf R p κ A) :
    OBinf.connection S ΩX d (((1 : A) ⊗ₜ b : OBinf R p κ A) * x) =
      ((1 : A) ⊗ₜ b : OBinf R p κ A) • OBinf.connection S ΩX d x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, smul_zero]
  | tmul a b' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, oBinf_connection_tmul,
      oBinf_connection_tmul, smul_tmul', smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, smul_add]

/-- Remark 6.9: `∇` is the unique `W(κ)`-linear map on `OB_inf` satisfying the Leibniz rule that
extends `d` on `O_X` and kills `B_inf`. -/
theorem oBinf_connection_unique
    (D : OBinf R p κ A →ₗ[WittVector p κ] OBinf R p κ A ⊗[A] ProEtaleOmega S A ΩX)
    (hL : ∀ x y : OBinf R p κ A, D (x * y) = x • D y + y • D x)
    (hA : ∀ a : A, D (a ⊗ₜ 1) = (1 : OBinf R p κ A) ⊗ₜ d a)
    (hB : ∀ b : Binf (CompletedPlus R p) p, D ((1 : A) ⊗ₜ b) = 0) :
    D = OBinf.connection S ΩX d := by
  apply TensorProduct.ext'
  intro a b
  have hab : (a ⊗ₜ b : OBinf R p κ A) =
      (a ⊗ₜ (1 : Binf (CompletedPlus R p) p) : OBinf R p κ A) * ((1 : A) ⊗ₜ b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hab, hL, hA, hB, smul_zero, zero_add, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    ← hab, oBinf_connection_tmul]

/-- Degenerate case: for `d = 0`, `∇ = 0`. -/
theorem oBinf_connection_zero :
    OBinf.connection (R := R) S ΩX
      (0 : Derivation (WittVector p κ) A (ProEtaleOmega S A ΩX)) = 0 := by
  apply TensorProduct.ext'
  intro a b
  rw [oBinf_connection_tmul, Derivation.zero_apply, tmul_zero, LinearMap.zero_apply]

end Structural
