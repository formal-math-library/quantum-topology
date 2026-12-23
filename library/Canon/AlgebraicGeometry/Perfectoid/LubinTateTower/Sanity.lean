import Canon.AlgebraicGeometry.Perfectoid.LubinTateTower
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Padics.Complex

noncomputable section

namespace LubinTateModule.TowerSanity

open Filter Topology

section MultiplicativeInt

/-- `1 + X`, a unit of `ℤ⟦X⟧`. -/
def onePlusX : (PowerSeries ℤ)ˣ where
  val := 1 + PowerSeries.X
  inv := PowerSeries.mk fun k ↦ (-1 : ℤ) ^ k
  val_inv := by
    ext n
    rw [mul_comm, mul_add, mul_one, map_add]
    rcases n with _ | n
    · simp only [Int.reduceNeg, PowerSeries.coeff_mk, pow_zero,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_mk,
        PowerSeries.constantCoeff_X, mul_zero, add_zero, PowerSeries.coeff_one, ↓reduceIte]
    · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, if_neg n.succ_ne_zero, pow_succ]
      ring
  inv_val := by
    ext n
    rw [mul_add, mul_one, map_add]
    rcases n with _ | n
    · simp only [Int.reduceNeg, PowerSeries.coeff_mk, pow_zero,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_mk,
        PowerSeries.constantCoeff_X, mul_zero, add_zero, PowerSeries.coeff_one, ↓reduceIte]
    · rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, if_neg n.succ_ne_zero, pow_succ]
      ring

lemma coe_onePlusX : (onePlusX : PowerSeries ℤ) = 1 + PowerSeries.X := rfl

lemma constantCoeff_onePlusX_zpow (a : ℤ) :
    PowerSeries.constantCoeff ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  have h : Units.map (PowerSeries.constantCoeff (R := ℤ)).toMonoidHom onePlusX = 1 :=
    Units.ext (by
      simp only [RingHom.toMonoidHom_eq_coe, Units.coe_map, coe_onePlusX, MonoidHom.coe_coe,
        map_add, PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_X, add_zero,
        Units.val_one])
  rw [show PowerSeries.constantCoeff ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
    ((Units.map (PowerSeries.constantCoeff (R := ℤ)).toMonoidHom (onePlusX ^ a) : ℤˣ) : ℤ) from rfl,
    map_zpow, h, one_zpow, Units.val_one]

/-- `((1 + X)^a - 1)(g) = (1 + g)^a - 1`, computed in the units. -/
lemma subst_onePlusX_zpow {τ : Type} {g : MvPowerSeries τ ℤ} (hg : PowerSeries.HasSubst g)
    (a : ℤ) : (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1).subst g =
      (((Units.map (PowerSeries.substAlgHom hg).toMonoidHom onePlusX) ^ a :
        (MvPowerSeries τ ℤ)ˣ) : MvPowerSeries τ ℤ) - 1 := by
  rw [← PowerSeries.coe_substAlgHom hg, map_sub, map_one, ← map_zpow]
  rfl

lemma coe_map_onePlusX {τ : Type} {g : MvPowerSeries τ ℤ} (hg : PowerSeries.HasSubst g) :
    ((Units.map (PowerSeries.substAlgHom hg).toMonoidHom onePlusX : (MvPowerSeries τ ℤ)ˣ) :
      MvPowerSeries τ ℤ) = 1 + g := by
  show PowerSeries.substAlgHom hg (1 + PowerSeries.X) = 1 + g
  rw [map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hg]

lemma constantCoeff_onePlusX_zpow_sub_one (a : ℤ) :
    PowerSeries.constantCoeff (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1) = 0 := by
  rw [map_sub, constantCoeff_onePlusX_zpow, map_one, sub_self]

lemma hasSubst_onePlusX_zpow (a : ℤ) :
    PowerSeries.HasSubst (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_onePlusX_zpow_sub_one a)

/-- `𝔾̂_m(f, g) = f + g + f g`. -/
lemma subst_𝔾ₘ_int {τ : Type} (f : Fin 2 → MvPowerSeries τ ℤ) (hf : MvPowerSeries.HasSubst f) :
    (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries.subst f = f 0 + f 1 + f 0 * f 1 := by
  rw [FormalGroup.𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hf, MvPowerSeries.subst_add hf,
    MvPowerSeries.subst_mul hf, MvPowerSeries.subst_X hf, MvPowerSeries.subst_X hf]

lemma coeff_one_mul_onePlusX (P : PowerSeries ℤ) :
    PowerSeries.coeff 1 (P * (1 + PowerSeries.X)) = PowerSeries.coeff 1 P +
      PowerSeries.constantCoeff P := by
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma coeff_one_onePlusX_zpow (a : ℤ) :
    PowerSeries.coeff 1 ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = a := by
  induction a using Int.induction_on with
  | zero =>
    simp only [zpow_ofNat, pow_zero, Units.val_one, PowerSeries.coeff_one, one_ne_zero,
      ↓reduceIte]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, coe_onePlusX, coeff_one_mul_onePlusX, ih,
      constantCoeff_onePlusX_zpow]
  | pred n ih =>
    have h := coeff_one_mul_onePlusX ((onePlusX ^ (-(n : ℤ) - 1) : (PowerSeries ℤ)ˣ) :
      PowerSeries ℤ)
    rw [← coe_onePlusX, ← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih,
      constantCoeff_onePlusX_zpow] at h
    linarith

/-- The formal `ℤ`-module `𝔾̂_m(X, Y) = X + Y + XY` over `ℤ`, `[a](X) = (1 + X)^a - 1`
(a polynomial for `a ≥ 0`, `[-1](X) = ∑_{n ≥ 1} (-X)^n`). -/
def multiplicativeInt : FormalAModule ℤ ℤ where
  law := { toFormalGroup := FormalGroup.𝔾ₘ }
  smul a := ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1
  constantCoeff_smul := constantCoeff_onePlusX_zpow_sub_one
  smul_map_add a := by
    have hF : PowerSeries.HasSubst (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries :=
      PowerSeries.HasSubst.of_constantCoeff_zero (FormalGroup.𝔾ₘ (R := ℤ)).zero_constantCoeff
    have hs : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        (((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1).subst
          (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _
          (constantCoeff_onePlusX_zpow_sub_one a)
    show _ = (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries.subst _
    rw [subst_𝔾ₘ_int _ hs, subst_onePlusX_zpow hF, subst_onePlusX_zpow (.X 0),
      subst_onePlusX_zpow (.X 1)]
    have hV : Units.map (PowerSeries.substAlgHom hF).toMonoidHom onePlusX =
        Units.map (PowerSeries.substAlgHom
          (PowerSeries.HasSubst.X (S := ℤ) (0 : Fin 2))).toMonoidHom
          onePlusX *
        Units.map (PowerSeries.substAlgHom
          (PowerSeries.HasSubst.X (S := ℤ) (1 : Fin 2))).toMonoidHom
          onePlusX := by
      ext1
      rw [Units.val_mul, coe_map_onePlusX, coe_map_onePlusX, coe_map_onePlusX,
        FormalGroup.𝔾ₘ_toPowerSeries]
      ring
    rw [hV, mul_zpow, Units.val_mul]
    ring
  smul_add a b := by
    have hs : MvPowerSeries.HasSubst
        ![((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1,
          ((onePlusX ^ b : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        exacts [constantCoeff_onePlusX_zpow_sub_one a, constantCoeff_onePlusX_zpow_sub_one b]
    show _ = (FormalGroup.𝔾ₘ (R := ℤ)).toPowerSeries.subst _
    rw [subst_𝔾ₘ_int _ hs, zpow_add, Units.val_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  smul_mul a b := by
    rw [subst_onePlusX_zpow (hasSubst_onePlusX_zpow b)]
    have hW : Units.map (PowerSeries.substAlgHom (hasSubst_onePlusX_zpow b)).toMonoidHom
        onePlusX = onePlusX ^ b := by
      ext1
      rw [coe_map_onePlusX, add_sub_cancel]
    rw [hW, ← zpow_mul, mul_comm]
  smul_one := by rw [zpow_one, coe_onePlusX, add_sub_cancel_left]
  coeff_one_smul a := by
    rw [map_sub, coeff_one_onePlusX_zpow, PowerSeries.coeff_one, if_neg one_ne_zero, sub_zero,
      Algebra.algebraMap_self_apply]

/-- `[n](X) = (1 + X)^n - 1` is a polynomial for `n ∈ ℕ`. -/
lemma multiplicativeInt_smul_natCast (n : ℕ) : multiplicativeInt.smul (n : ℤ) =
    (((1 + Polynomial.X) ^ n - 1 : Polynomial ℤ) : PowerSeries ℤ) := by
  show ((onePlusX ^ (n : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1 = _
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_onePlusX]
  simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_X]

lemma card_quot_two : Nat.card (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv, Nat.card_zmod]

lemma multiplicativeInt_smul_two : multiplicativeInt.smul 2 =
    (((1 + Polynomial.X) ^ 2 - 1 : Polynomial ℤ) : PowerSeries ℤ) := by
  have h := multiplicativeInt_smul_natCast 2
  rwa [Nat.cast_ofNat] at h

/-- `𝔾̂_m` as the Lubin–Tate `ℤ`-module for `ϖ = 2`: `[2](X) = 2X + X² ∈ ℰ_2`. -/
def gmTwo : LubinTateModule ℤ 2 where
  toFormalAModule := multiplicativeInt
  smul_mem_lubinTateSeries := by
    refine ⟨multiplicativeInt.constantCoeff_smul 2, multiplicativeInt.coeff_one_smul 2,
      fun n ↦ ?_⟩
    rw [card_quot_two, ← map_sub, multiplicativeInt_smul_two]
    have h : (((1 + Polynomial.X) ^ 2 - 1 : Polynomial ℤ) : PowerSeries ℤ) - PowerSeries.X ^ 2 =
        PowerSeries.C (2 : ℤ) * PowerSeries.X := by
      rw [map_ofNat]
      push_cast
      ring
    rw [h, PowerSeries.coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end MultiplicativeInt

section Agreement

variable {A : Type*} [CommRing A] {ϖ : A} (M : LubinTateModule A ϖ) (R : Type*) [CommRing R]
  [UniformSpace R] [Algebra A R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsLinearTopology R R] [CompleteSpace R] [T2Space R]

/-- Agreement (alias): the Lubin–Tate tower `LT̃_C` is the universal cover
`G̃(R) = lim_{×ϖ} G(R)` of the underlying formal `A`-module
(`Canon.NumberTheory.LocalField.LubinTate.Perfectoid`, node
nt-con-universal-cover-of-a-lubin-tate-formal-group), read at the test rings `R = R⁺`. -/
theorem perfectoidTower_eq_universalCover :
    M.perfectoidTower R = M.toFormalAModule.universalCover R ϖ := rfl

/-- Agreement with the tower's own description: `x ∈ LT̃_C(R, R⁺)` iff every `x_n` is
topologically nilpotent and `[ϖ]_F(x_{n+1}) = x_n` with `[ϖ]_F` evaluated by `smulEval`. -/
theorem mem_perfectoidTower_iff (x : ℕ → R) : x ∈ M.perfectoidTower R ↔
    (∀ n, IsTopologicallyNilpotent (x n)) ∧ ∀ n, M.smulEval R ϖ (x (n + 1)) = x n := Iff.rfl

end Agreement

section Eval

variable {R : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsLinearTopology R R] [CompleteSpace R] [T2Space R] [Algebra ℤ R]

/-- `[2](x) = (1 + x)^2 - 1` in any test ring (a polynomial, so no convergence). -/
lemma smulEval_two (x : R) : gmTwo.smulEval R 2 x = (1 + x) ^ 2 - 1 := by
  change PowerSeries.eval₂ (RingHom.id R) x
    (PowerSeries.map (algebraMap ℤ R) (multiplicativeInt.smul 2)) = _
  rw [multiplicativeInt_smul_two, ← Polynomial.polynomial_map_coe, PowerSeries.eval₂_coe]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_X, Polynomial.eval₂_sub, Polynomial.eval₂_id, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval₂_one]

/-- `[1](x) = x`. -/
lemma smulEval_one (x : R) : gmTwo.smulEval R 1 x = x := by
  change PowerSeries.eval₂ (RingHom.id R) x
    (PowerSeries.map (algebraMap ℤ R) (multiplicativeInt.smul 1)) = _
  rw [multiplicativeInt.smul_one, PowerSeries.map_X, PowerSeries.eval₂_X]

omit [IsUniformAddGroup R] [IsTopologicalRing R] [IsLinearTopology R R] [CompleteSpace R]
  [T2Space R] in
/-- `x +_{𝔾̂_m} y = x + y + xy`. -/
lemma evalAdd_𝔾ₘ (a b : R) : (FormalGroup.𝔾ₘ (R := ℤ)).evalAdd a b = a + b + a * b := by
  have h : ((FormalGroup.𝔾ₘ (R := ℤ)).map (algebraMap ℤ R)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) R) : MvPowerSeries (Fin 2) R) := by
    simp only [FormalGroup.map_toPowerSeries, FormalGroup.𝔾ₘ_toPowerSeries, Fin.isValue, map_add,
      MvPowerSeries.map_X, map_mul, MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_mul]
  rw [FormalGroup.evalAdd, h, MvPowerSeries.eval₂_coe]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    MvPolynomial.eval₂_mul]

omit [IsUniformAddGroup R] [IsTopologicalRing R] [IsLinearTopology R R] [CompleteSpace R]
  [T2Space R] in
/-- `[2]_{𝔾̂_m}(x) = (1 + x)^2 - 1`, computed by `nsmulEval`. -/
lemma nsmulEval_𝔾ₘ_two (x : R) : (FormalGroup.𝔾ₘ (R := ℤ)).nsmulEval x 2 = (1 + x) ^ 2 - 1 := by
  have h : ∀ n, (FormalGroup.𝔾ₘ (R := ℤ)).nsmulEval x (n + 1) =
      (FormalGroup.𝔾ₘ (R := ℤ)).evalAdd x ((FormalGroup.𝔾ₘ (R := ℤ)).nsmulEval x n) :=
    fun n ↦ rfl
  rw [h, h, show (FormalGroup.𝔾ₘ (R := ℤ)).nsmulEval x 0 = 0 from rfl, evalAdd_𝔾ₘ, evalAdd_𝔾ₘ]
  ring

lemma mem_perfectoidTower_gmTwo (x : ℕ → R) : x ∈ gmTwo.perfectoidTower R ↔
    (∀ n, IsTopologicallyNilpotent (x n)) ∧ ∀ n, (1 + x (n + 1)) ^ 2 - 1 = x n := by
  rw [mem_perfectoidTower_iff]
  simp only [smulEval_two]

end Eval

lemma natCast_two_mem_span : ((2 : ℕ) : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
  Ideal.mem_span_singleton_self _

/-- `|ℤ / 2| = 2 ^ 1`: `d = [ℚ_2 : ℚ_2] = 1`. -/
lemma card_quot_two_natCast : Nat.card (ℤ ⧸ Ideal.span {((2 : ℕ) : ℤ)}) = 2 ^ 1 := by
  rw [Nat.cast_ofNat, pow_one]
  exact card_quot_two

/-- `ℤ` with the discrete uniform structure; `ℤ°° = 0`. -/
def DiscreteInt : Type := ℤ

instance : CommRing DiscreteInt := inferInstanceAs (CommRing ℤ)
instance : IsDomain DiscreteInt := inferInstanceAs (IsDomain ℤ)
instance : UniformSpace DiscreteInt := inferInstanceAs (UniformSpace ℤ)
instance : DiscreteTopology DiscreteInt := inferInstanceAs (DiscreteTopology ℤ)
instance : IsUniformAddGroup DiscreteInt := inferInstanceAs (IsUniformAddGroup ℤ)
instance : IsTopologicalRing DiscreteInt := inferInstanceAs (IsTopologicalRing ℤ)
instance : CompleteSpace DiscreteInt := inferInstanceAs (CompleteSpace ℤ)
instance : T2Space DiscreteInt := inferInstanceAs (T2Space ℤ)

lemma eq_zero_of_isTopologicallyNilpotent {a : DiscreteInt} (h : IsTopologicallyNilpotent a) :
    a = 0 := by
  rw [IsTopologicallyNilpotent, nhds_discrete, Filter.tendsto_pure] at h
  obtain ⟨n, hn, h1⟩ := (h.and (Filter.eventually_ge_atTop 1)).exists
  exact (pow_eq_zero_iff (by omega)).1 hn

lemma mem_padicComplexInt_iff (x : ℂ_[2]) : x ∈ 𝓞_ℂ_[2] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[2]) (Γ₀ := NNReal)).symm

lemma norm_coe_le_one (x : 𝓞_ℂ_[2]) : ‖(x : ℂ_[2])‖ ≤ 1 := (mem_padicComplexInt_iff _).1 x.2

/-- `𝒪_C` is complete: it is the closed unit ball of `C`. -/
instance : CompleteSpace 𝓞_ℂ_[2] := by
  have h : ((𝓞_ℂ_[2] : ValuationSubring ℂ_[2]) : Set ℂ_[2]) = Metric.closedBall 0 1 := by
    ext x
    rw [SetLike.mem_coe, mem_padicComplexInt_iff, mem_closedBall_zero_iff]
  exact completeSpace_coe_iff_isComplete.2 (h ▸ Metric.isClosed_closedBall.isComplete)

/-- The ideal `{x | ‖x‖ < ε}` of `𝒪_C` (ultrametric inequality). -/
def ballIdeal (ε : ℝ) (hε : 0 < ε) : Ideal 𝓞_ℂ_[2] where
  carrier := {x | ‖(x : ℂ_[2])‖ < ε}
  add_mem' {a b} ha hb :=
    (IsUltrametricDist.norm_add_le_max (a : ℂ_[2]) b).trans_lt (max_lt ha hb)
  zero_mem' := by
    show ‖((0 : 𝓞_ℂ_[2]) : ℂ_[2])‖ < ε
    rwa [ZeroMemClass.coe_zero, norm_zero]
  smul_mem' c x hx := by
    show ‖(c : ℂ_[2]) * x‖ < ε
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_le_one c)).trans_lt hx

/-- `𝒪_C` is linearly topologised: the ideals `{‖x‖ < ε}` form a basis at `0`. -/
instance : IsLinearTopology 𝓞_ℂ_[2] 𝓞_ℂ_[2] := by
  rw [isLinearTopology_iff_hasBasis_ideal]
  refine ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨I, hI, hIt⟩ ↦ Filter.mem_of_superset hI hIt⟩⟩
  obtain ⟨u, hu, hut⟩ := (mem_nhds_subtype _ _ _).1 ht
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨ballIdeal ε hε, (mem_nhds_subtype _ _ _).2 ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε,
    fun x hx ↦ ?_⟩, fun x hx ↦ hut (hb ?_)⟩
  · rw [Set.mem_preimage, mem_ball_zero_iff] at hx
    exact hx
  · rw [ZeroMemClass.coe_zero, mem_ball_zero_iff]
    exact hx

lemma isTopologicallyNilpotent_of_norm_lt_one {x : 𝓞_ℂ_[2]} (hx : ‖(x : ℂ_[2])‖ < 1) :
    IsTopologicallyNilpotent x := by
  rw [IsTopologicallyNilpotent, tendsto_subtype_rng]
  simpa only [SubmonoidClass.coe_pow, ZeroMemClass.coe_zero] using
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx

lemma norm_two : ‖(2 : ℂ_[2])‖ = 1 / 2 := by
  have h := PadicComplex.norm_extends' (p := 2) ((2 : ℕ) : ℚ_[2])
  rw [Padic.norm_p] at h
  have hc : (((2 : ℕ) : ℚ_[2]) : ℂ_[2]) = 2 := by
    rw [PadicComplex.coe_eq, map_natCast, map_natCast, Nat.cast_ofNat]
  rw [hc] at h
  rw [h]
  norm_num

/-- `[2]_{𝔾̂_m}` is onto `C`: a square root of `1 + z`, minus `1`. -/
lemma exists_sq_root (z : ℂ_[2]) : ∃ w : ℂ_[2], (1 + w) ^ 2 - 1 = z := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (1 + z) two_pos
  exact ⟨y - 1, by rw [add_sub_cancel, hy, add_sub_cancel_left]⟩

/-- A `[2]`-preimage of `z`. -/
def sqRoot (z : ℂ_[2]) : ℂ_[2] := (exists_sq_root z).choose

lemma sqRoot_spec (z : ℂ_[2]) : (1 + sqRoot z) ^ 2 - 1 = z := (exists_sq_root z).choose_spec

/-- A `[2]`-preimage of a point of the open unit ball lies in the open unit ball. -/
lemma norm_sqRoot_lt_one {z : ℂ_[2]} (hz : ‖z‖ < 1) : ‖sqRoot z‖ < 1 := by
  by_contra h
  push Not at h
  have h2 : ‖sqRoot z + 2‖ = ‖sqRoot z‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_two]; linarith),
      max_eq_left (by rw [norm_two]; linarith)]
  have hz' : z = sqRoot z * (sqRoot z + 2) := by
    have h' := sqRoot_spec z
    linear_combination -h'
  rw [hz', norm_mul, h2] at hz
  nlinarith

/-- `y_n = ζ_{2^{n+1}} - 1 ∈ C`, with `y_0 = -2` and `[2](y_{n+1}) = y_n`. -/
def rootSeqC : ℕ → ℂ_[2]
  | 0 => -2
  | n + 1 => sqRoot (rootSeqC n)

lemma norm_rootSeqC_lt_one (n : ℕ) : ‖rootSeqC n‖ < 1 := by
  induction n with
  | zero =>
    show ‖(-2 : ℂ_[2])‖ < 1
    rw [norm_neg, norm_two]
    norm_num
  | succ n ih => exact norm_sqRoot_lt_one ih

/-- `y_n = ζ_{2^{n+1}} - 1` as a point of `𝒪_C°°`. -/
def rootSeq (n : ℕ) : 𝓞_ℂ_[2] :=
  ⟨rootSeqC n, (mem_padicComplexInt_iff _).2 (norm_rootSeqC_lt_one n).le⟩

lemma rootSeq_succ (n : ℕ) : (1 + rootSeq (n + 1)) ^ 2 - 1 = rootSeq n :=
  Subtype.ext (sqRoot_spec (rootSeqC n))

lemma rootSeq_zero_ne : rootSeq 0 ≠ 0 := by
  intro h
  have h' : (-2 : ℂ_[2]) = 0 := congrArg Subtype.val h
  norm_num at h'

lemma rootSeq_zero_rel : (1 + rootSeq 0) ^ 2 - 1 = 0 := by
  refine Subtype.ext ?_
  show (1 + (-2 : ℂ_[2])) ^ 2 - 1 = 0
  norm_num

lemma isTopologicallyNilpotent_rootSeq (n : ℕ) : IsTopologicallyNilpotent (rootSeq n) :=
  isTopologicallyNilpotent_of_norm_lt_one (norm_rootSeqC_lt_one n)

/-- The Tate-module point `(0, ζ₂ - 1, ζ₄ - 1, …)` of `𝔾̂_m` over `𝒪_C`. -/
def tateSeq : ℕ → 𝓞_ℂ_[2]
  | 0 => 0
  | n + 1 => rootSeq n

lemma tateSeq_mem : tateSeq ∈ gmTwo.perfectoidTower 𝓞_ℂ_[2] := by
  rw [mem_perfectoidTower_gmTwo]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rcases n with _ | n
    · exact IsTopologicallyNilpotent.zero
    · exact isTopologicallyNilpotent_rootSeq n
  · rcases n with _ | n
    · exact rootSeq_zero_rel
    · exact rootSeq_succ n

lemma rootSeq_mem : rootSeq ∈ gmTwo.perfectoidTower 𝓞_ℂ_[2] :=
  (mem_perfectoidTower_gmTwo _).2 ⟨isTopologicallyNilpotent_rootSeq, rootSeq_succ⟩

/-- The constant sequence `-1` satisfies `[2](-1) = -1` but is not in `LT̃(ℤ)`: its terms are
not topologically nilpotent. -/
theorem neg_one_not_mem_perfectoidTower :
    (fun _ ↦ (-1 : DiscreteInt)) ∉ gmTwo.perfectoidTower DiscreteInt := by
  intro h
  have h0 := eq_zero_of_isTopologicallyNilpotent (h.1 0)
  exact neg_ne_zero.2 (one_ne_zero (α := DiscreteInt)) h0

/-- Over discrete `ℤ`, `R°° = 0`, so `LT̃(ℤ)` is the single point `0`. -/
theorem perfectoidTower_discreteInt : gmTwo.perfectoidTower DiscreteInt = {0} := by
  ext x
  rw [mem_perfectoidTower_gmTwo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, -⟩
    funext n
    exact eq_zero_of_isTopologicallyNilpotent (h n)
  · rintro rfl
    refine ⟨fun n ↦ IsTopologicallyNilpotent.zero, fun n ↦ ?_⟩
    simp only [Pi.zero_apply, add_zero, one_pow, sub_self]

/-- `LT̃` is the universal cover, not the Tate module: over `𝒪_C` (`C = ℂ_2`),
`(ζ₂ - 1, ζ₄ - 1, …) ∈ LT̃(𝒪_C)` with `x_0 = -2 ≠ 0`. -/
theorem exists_mem_perfectoidTower_ne_zero :
    ∃ x ∈ gmTwo.perfectoidTower 𝓞_ℂ_[2], x 0 ≠ 0 :=
  ⟨rootSeq, rootSeq_mem, rootSeq_zero_ne⟩

/-- The norm-map datum of `F = ℚ_2` over `R = 𝒪_C`, `C = ℂ_2` (Scholze–Weinstein, Berkeley
lectures, §15.1, pp. 132-133): `LT = 𝔾̂_m`, `ϖ = p = 2`, `d = 1`,
`λ_S : LT̃(S) → 𝔾̂̃_m(S)` the identity on every test ring `S` over `𝒪_C` (so natural). It lands
in `𝔾̂̃_m`, is continuous and additive, (vacuously) alternating, maps `T(LT)` into `T(𝔾̂_m)`, and
is non-degenerate on the Tate module, witnessed by
`(0, ζ₂ - 1, ζ₄ - 1, …)` with `λ(x)_0 = 0`, `λ(x)_1 = -2 ≠ 0`. This is an instance of the
source's own case `F = ℚ_p`. -/
def normOC2 : gmTwo.NormMap 𝓞_ℂ_[2] 2 1 where
  toFun _ _ _ _ _ _ _ _ _ _ _ _ x := x 0
  natCast_mem_span := natCast_two_mem_span
  card_quotient_natCast := card_quot_two_natCast
  continuousOn _ _ _ _ _ _ _ _ _ _ _ _ := (continuous_apply 0).continuousOn
  mapsTo S _ _ _ _ _ _ _ _ _ iZ _ x hx := by
    obtain rfl := Subsingleton.elim iZ (Ring.toIntAlgebra S)
    exact ⟨(hx 0).1, fun n ↦ by rw [nsmulEval_𝔾ₘ_two, ← smulEval_two]; exact (hx 0).2 n⟩
  map_add S _ _ _ _ _ _ _ _ _ iZ _ x i y hx hy := by
    obtain rfl := Subsingleton.elim iZ (Ring.toIntAlgebra S)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    funext n
    simp only [Function.update_self]
    exact (evalAdd_𝔾ₘ _ _).trans (evalAdd_𝔾ₘ _ _).symm
  map_eq_zero_of_eq _ _ _ _ _ _ _ _ _ _ _ _ x hx i j hij h := absurd (Subsingleton.elim i j) hij
  map_tateModule _ _ _ _ _ _ _ _ _ _ _ _ x hx := (hx 0).2
  toFun_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  exists_tateModule_ne_zero _ := ⟨fun _ ↦ tateSeq, fun _ ↦ ⟨tateSeq_mem, rfl⟩, rfl, rootSeq_zero_ne⟩

/-- For `F = ℚ_2` (`LT = 𝔾̂_m`, `ϖ = p = 2`, `d = 1`) the identity `λ : LT̃ → 𝔾̂̃_m` over
`𝒪_{ℂ_2}` is a norm-map datum: it lands in `𝔾̂̃_m`, is continuous, additive, (vacuously)
alternating, and non-degenerate on the Tate module, witnessed by `(0, ζ₂ - 1, ζ₄ - 1, …)`. -/
theorem exists_normMap_id :
    ∃ Λ : gmTwo.NormMap 𝓞_ℂ_[2] 2 1, ∀ x, Λ.toFun 𝓞_ℂ_[2] x = x 0 :=
  ⟨{ toFun := fun _ _ _ _ _ _ _ _ _ _ _ _ x ↦ x 0
     natCast_mem_span := natCast_two_mem_span
     card_quotient_natCast := card_quot_two_natCast
     continuousOn := fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ (continuous_apply 0).continuousOn
     mapsTo := fun S _ _ _ _ _ _ _ _ _ iZ _ x hx ↦ by
       obtain rfl := Subsingleton.elim iZ (Ring.toIntAlgebra S)
       exact ⟨(hx 0).1, fun n ↦ by rw [nsmulEval_𝔾ₘ_two, ← smulEval_two]; exact (hx 0).2 n⟩
     map_add := fun S _ _ _ _ _ _ _ _ _ iZ _ x i y hx hy ↦ by
       obtain rfl := Subsingleton.elim iZ (Ring.toIntAlgebra S)
       obtain rfl : i = 0 := Subsingleton.elim _ _
       funext n
       simp only [Function.update_self]
       exact (evalAdd_𝔾ₘ _ _).trans (evalAdd_𝔾ₘ _ _).symm
     map_eq_zero_of_eq := fun _ _ _ _ _ _ _ _ _ _ _ _ x hx i j hij h ↦
       absurd (Subsingleton.elim i j) hij
     map_tateModule := fun _ _ _ _ _ _ _ _ _ _ _ _ x hx ↦ (hx 0).2
     toFun_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ rfl
     exists_tateModule_ne_zero := fun _ ↦
       ⟨fun _ ↦ tateSeq, fun _ ↦ ⟨tateSeq_mem, rfl⟩, rfl, rootSeq_zero_ne⟩ },
    fun _ ↦ rfl⟩

/-- `λ` lands in `𝔾̂̃_m = lim_{[2]} 𝔾̂_m`: for every norm-map datum of `F = ℚ_2` over `𝒪_{ℂ_2}`
(`d = 1`), the image `y = λ(0, ζ₂ - 1, ζ₄ - 1, …)` of the Tate point satisfies
`[2]_{𝔾̂_m}(y_{n+1}) = (1 + y_{n+1})^2 - 1 = y_n` for every `n`. -/
theorem toFun_tateSeq_succ (Λ : gmTwo.NormMap 𝓞_ℂ_[2] 2 1) (n : ℕ) :
    (1 + Λ.toFun 𝓞_ℂ_[2] (fun _ ↦ tateSeq) (n + 1)) ^ 2 - 1 =
      Λ.toFun 𝓞_ℂ_[2] (fun _ ↦ tateSeq) n := by
  rw [← nsmulEval_𝔾ₘ_two]
  exact (Λ.mapsTo 𝓞_ℂ_[2] (fun _ ↦ tateSeq) fun _ ↦ tateSeq_mem).2 n

/-- Characterisation (it quantifies over `NormMap`): for `F = ℚ_2` (`d = 1`,
basis `α₁ = 1`), every datum whose base component is `λ = id` has norm map the identity of
`LT̃(𝒪_{ℂ_2})`. -/
theorem norm_eq_self (Λ : gmTwo.NormMap 𝓞_ℂ_[2] 2 1) (hΛ : ∀ x, Λ.toFun 𝓞_ℂ_[2] x = x 0)
    (x : ℕ → 𝓞_ℂ_[2]) : Λ.norm (Module.Basis.singleton (Fin 1) ℤ) x = x := by
  funext n
  rw [NormMap.norm, hΛ]
  change gmTwo.smulEval 𝓞_ℂ_[2] (Module.Basis.singleton (Fin 1) ℤ 0) (x n) = x n
  rw [Module.Basis.singleton_apply, smulEval_one]

/-- `p · λ = [2]_{𝔾̂_m} ∘ λ` is never a norm-map datum: it kills the Tate module modulo `p`. -/
theorem toFun_ne_two_nsmul (Λ : gmTwo.NormMap 𝓞_ℂ_[2] 2 1) :
    Λ.toFun 𝓞_ℂ_[2] ≠ fun x n ↦ (FormalGroup.𝔾ₘ (R := ℤ)).nsmulEval (x 0 n) 2 := by
  intro h
  obtain ⟨x, hx, -, hne⟩ := Λ.exists_tateModule_ne_zero inferInstance
  apply hne
  rw [h]
  dsimp only
  rw [nsmulEval_𝔾ₘ_two]
  exact (((mem_perfectoidTower_gmTwo _).1 (hx 0).1).2 0).trans (hx 0).2

/-- `p⁻¹ · λ`, the shift `x ↦ (x_{n+1})_n` (`2⁻¹ · id` on `LT̃(𝒪_{ℂ_2})`), is never a norm-map
datum: it sends the Tate point `(0, ζ₂ - 1, ζ₄ - 1, …)` to `(ζ₂ - 1, …) ∉ T(𝔾̂_m)`. -/
theorem toFun_ne_shift (Λ : gmTwo.NormMap 𝓞_ℂ_[2] 2 1) :
    Λ.toFun 𝓞_ℂ_[2] ≠ fun x n ↦ x 0 (n + 1) := by
  intro h
  have h0 := Λ.map_tateModule 𝓞_ℂ_[2] (fun _ ↦ tateSeq) fun _ ↦ ⟨tateSeq_mem, rfl⟩
  rw [h] at h0
  exact rootSeq_zero_ne h0

/-- Degenerate case `R°° = 0`, `d = 1` (the model's `d = [ℚ_2 : ℚ_2]`, so the field
`card_quotient_natCast` holds): over discrete `ℤ` every Tate module is zero, so there is no norm-map
datum; non-degeneracy empties the type, not the degree field. -/
theorem isEmpty_normMap_discreteInt : IsEmpty (gmTwo.NormMap DiscreteInt 2 1) := by
  refine ⟨fun Λ ↦ ?_⟩
  obtain ⟨x, hx, -, hne⟩ := Λ.exists_tateModule_ne_zero inferInstance
  exact hne (eq_zero_of_isTopologicallyNilpotent
    ((Λ.mapsTo DiscreteInt x fun i ↦ (hx i).1).1 1))

/-- Degenerate case `d = 0`: `d` is tied to `[F : ℚ_p]` by `|A / p| = p ^ d`, and for the model
(`A = ℤ`, `p = 2`) `|ℤ / 2| = 2 ≠ 2 ^ 0`, so there is no norm-map datum with `d = 0` even over
`𝒪_{ℂ_2}` (the empty tuple is not the source's `λ`). -/
theorem isEmpty_normMap_zero : IsEmpty (gmTwo.NormMap 𝓞_ℂ_[2] 2 0) := by
  refine ⟨fun Λ ↦ ?_⟩
  have h := Λ.card_quotient_natCast
  rw [Nat.cast_ofNat, card_quot_two, pow_zero] at h
  exact absurd h (by norm_num)

/-- For `F = ℚ_2` (`d = 1`, basis `α₁ = 1`) the norm map of the datum `normOC2`
(`λ = id` over `𝒪_{ℂ_2}`) is the identity of `LT̃(𝒪_{ℂ_2})`. -/
theorem normOC2_norm_singleton (x : ℕ → 𝓞_ℂ_[2]) :
    normOC2.norm (Module.Basis.singleton (Fin 1) ℤ) x = x := by
  funext n
  change gmTwo.smulEval 𝓞_ℂ_[2] (Module.Basis.singleton (Fin 1) ℤ 0) (x n) = x n
  rw [Module.Basis.singleton_apply, smulEval_one]

/-- At the basis `α₁ = -1` of `ℤ` over `ℤ`, the norm map of `normOC2` sends the point
`(ζ₂ - 1, ζ₄ - 1, …)` to a sequence with `0`-th term `[-1]_{𝔾̂_m}(-2) = (1 - 2)⁻¹ - 1 = -2`, the
sum of the series `∑_{k ≥ 1} 2^k` in `𝒪_{ℂ_2}` (scalar multiplication by `-1` would give `2`). -/
theorem normOC2_norm_neg_rootSeq :
    normOC2.norm ((Module.Basis.singleton (Fin 1) ℤ).map (LinearEquiv.neg ℤ)) rootSeq 0 = -2 := by
  have hy : PowerSeries.HasEval (rootSeq 0) := isTopologicallyNilpotent_rootSeq 0
  have hev : ∀ f, PowerSeries.eval₂ (RingHom.id 𝓞_ℂ_[2]) (rootSeq 0) f =
      PowerSeries.eval₂Hom (φ := RingHom.id 𝓞_ℂ_[2]) continuous_id hy f := fun f ↦ by
    rw [PowerSeries.coe_eval₂Hom]
  have h0 : rootSeq 0 = -2 := Subtype.ext rfl
  have h1 : PowerSeries.eval₂Hom (φ := RingHom.id 𝓞_ℂ_[2]) continuous_id hy
      (PowerSeries.map (algebraMap ℤ 𝓞_ℂ_[2]) (onePlusX : PowerSeries ℤ)) = -1 := by
    rw [coe_onePlusX, map_add, map_one, PowerSeries.map_X, map_add, map_one, ← hev,
      PowerSeries.eval₂_X, h0]
    norm_num
  have hu : PowerSeries.eval₂Hom (φ := RingHom.id 𝓞_ℂ_[2]) continuous_id hy
      (PowerSeries.map (algebraMap ℤ 𝓞_ℂ_[2]) ((onePlusX⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) *
      -1 = 1 := by
    rw [← h1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  change gmTwo.smulEval 𝓞_ℂ_[2]
    ((Module.Basis.singleton (Fin 1) ℤ).map (LinearEquiv.neg ℤ) 0) (rootSeq 0) = -2
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply, LinearEquiv.neg_apply]
  change PowerSeries.eval₂ (RingHom.id 𝓞_ℂ_[2]) (rootSeq 0) (PowerSeries.map (algebraMap ℤ _)
    (((onePlusX ^ (-1 : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) - 1)) = -2
  rw [zpow_neg_one, hev, map_sub, map_sub, map_one, map_one]
  linear_combination -hu

end LubinTateModule.TowerSanity
