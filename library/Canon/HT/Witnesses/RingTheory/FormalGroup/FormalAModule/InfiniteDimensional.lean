import Canon.RingTheory.FormalGroup.FormalAModule.InfiniteDimensional
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse

noncomputable section

open MvPowerSeries InfiniteDimFormalAModule

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.InfiniteDimensional

/-- `γ₀(t) = (t, 0, 0, …)` in `W^ℤ_{2,∞}` over `ℤ`. -/
def gammaW : (wittModule ℤ ℚ 2 2).Curve ℤ where
  toFun i := if i = 0 then PowerSeries.X else 0
  constantCoeff_toFun i := by
    split_ifs
    · exact constantCoeff_X ()
    · exact map_zero _
  hasSubst :=
    ⟨fun i ↦ by
        split_ifs
        · rw [show constantCoeff (PowerSeries.X : PowerSeries ℤ) = 0 from constantCoeff_X ()]
          exact IsNilpotent.zero
        · rw [map_zero]; exact IsNilpotent.zero,
      fun d ↦ (Set.finite_singleton 0).subset fun i hi ↦ by
        by_contra h
        rw [Set.mem_singleton_iff] at h
        exact hi (by rw [if_neg h]; exact map_zero _)⟩

example : (wittModule ℤ ℚ 2 2).Curve ℤ := gammaW

theorem two_eq_zero {σ : Type*} : (2 : MvPowerSeries σ (ZMod 2)) = 0 := by
  rw [show (2 : MvPowerSeries σ (ZMod 2)) = C (2 : ZMod 2) from (map_ofNat C 2).symm]
  rw [show (2 : ZMod 2) = 0 from rfl, map_zero]

theorem add_sq_two {σ : Type*} (a b : MvPowerSeries σ (ZMod 2)) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [add_sq, mul_assoc, two_eq_zero, zero_mul, add_zero]

theorem subst_X_sq {σ τ : Type*} (j : σ) (g : σ → MvPowerSeries τ (ZMod 2)) :
    (X j ^ 2 : MvPowerSeries σ (ZMod 2)).subst g = g j ^ 2 := by
  rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_pow, subst_coe]
  simp

theorem subst_C_mul_X {σ τ : Type*} (b : ZMod 2) (j : σ) (g : σ → MvPowerSeries τ (ZMod 2)) :
    (C b * X j : MvPowerSeries σ (ZMod 2)).subst g = C b * g j := by
  rw [← MvPolynomial.coe_C, ← MvPolynomial.coe_X, ← MvPolynomial.coe_mul, subst_coe]
  simp [MvPowerSeries.algebraMap_apply]

theorem subst_add_X {τ : Type*} (j : ℕ) (a b : ℕ → MvPowerSeries τ (ZMod 2)) :
    subst₂ (fun i ↦ X (0, i) + X (1, i)) a b j = a j + b j := by
  rw [subst₂, ← MvPolynomial.coe_X, ← MvPolynomial.coe_X, ← MvPolynomial.coe_add, subst_coe]
  simp

/-- The Frobenius `X_j ↦ X_j²` of the additive formal `ℤ`-module over `𝔽₂`, index set `ℕ`:
a non-identity endomorphism in `FG^ℤ_{𝔽₂}` (`(X + Y)² = X² + Y²`, `(aX)² = aX²` over `𝔽₂`).
See more: Hazewinkel, Formal Groups and Applications, Definition (29.1.19).
Catalogue: ht-def-category-of-formal-a-modules. -/
def frobHom : Hom (additive ℤ (ZMod 2) ℕ) (additive ℤ (ZMod 2) ℕ) where
  toFun j := X j ^ 2
  constantCoeff_toFun j := by simp
  hasSubst := HasSubst.X_pow two_ne_zero
  map_add := by
    funext j
    change (X j ^ 2 : MvPowerSeries ℕ (ZMod 2)).subst (fun i ↦ X (0, i) + X (1, i)) =
      subst₂ (fun i ↦ X (0, i) + X (1, i)) _ _ j
    rw [subst_add_X, subst_X_sq, subst_X_sq, subst_X_sq, add_sq_two]
  map_smul a := by
    funext j
    change (X j ^ 2 : MvPowerSeries ℕ (ZMod 2)).subst
        (fun i ↦ C (algebraMap ℤ (ZMod 2) a) * X i) =
      (C (algebraMap ℤ (ZMod 2) a) * X j : MvPowerSeries ℕ (ZMod 2)).subst fun i ↦ X i ^ 2
    rw [subst_X_sq, subst_C_mul_X, mul_pow, ← map_pow, ZMod.pow_card]

example : Hom (additive ℤ (ZMod 2) ℕ) (additive ℤ (ZMod 2) ℕ) := frobHom

/-- `1 + X_j`, a unit of `ℤ⟦X_k, k ∈ τ⟧` (its constant coefficient is `1`). -/
def onePlusX {τ : Type*} (j : τ) : (MvPowerSeries τ ℤ)ˣ :=
  (isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 + X j : MvPowerSeries τ ℤ)).unit

theorem coe_onePlusX {τ : Type*} (j : τ) :
    (onePlusX j : MvPowerSeries τ ℤ) = 1 + X j :=
  IsUnit.unit_spec _

/-- A ring map sending `X` to `s` sends `(1 + X)^a - 1` to `(1 + s)^a - 1`. -/
theorem map_zpow_sub_one {S : Type*} [CommRing S] (φ : MvPowerSeries Unit ℤ →+* S) (V : Sˣ)
    (hV : (V : S) = 1 + φ (X ())) (a : ℤ) :
    φ ((↑(onePlusX () ^ a) : MvPowerSeries Unit ℤ) - 1) = ↑(V ^ a) - 1 := by
  have h : Units.map φ.toMonoidHom (onePlusX ()) = V :=
    Units.ext (by rw [Units.coe_map, coe_onePlusX, hV]; simp)
  rw [map_sub, map_one, ← h, ← map_zpow, Units.coe_map]
  rfl

/-- The law `F(X, Y) = X + Y + XY` of `𝔾̂ₘ`. -/
def mulLaw : Unit → MvPowerSeries (Fin 2 × Unit) ℤ :=
  fun i ↦ X (0, i) + X (1, i) + X (0, i) * X (1, i)

theorem subst₂_mulLaw {τ : Type*} (a b : Unit → MvPowerSeries τ ℤ) :
    subst₂ mulLaw a b = fun i ↦ a i + b i + a i * b i := by
  funext i
  have h : mulLaw i = ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) +
      MvPolynomial.X (0, i) * MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Unit) ℤ) :
        MvPowerSeries (Fin 2 × Unit) ℤ) := by
    simp [mulLaw]
  rw [subst₂, h, subst_coe]
  simp

theorem coeff_X_mul_X {σ : Type*} (e : σ →₀ ℕ) (he : e.degree < 2) (s t : σ) :
    coeff e (X s * X t : MvPowerSeries σ ℤ) = 0 := by
  classical
  rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, if_neg]
  rintro rfl
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at he
  omega

/-- The endomorphisms `[a](X) = (1 + X)^a - 1` of `𝔾̂ₘ`, `a ∈ ℤ`. -/
def mulSmul (a : ℤ) : Unit → MvPowerSeries Unit ℤ :=
  fun _ ↦ ↑(onePlusX () ^ a) - 1

theorem constantCoeff_mulSmul (a : ℤ) (i : Unit) : constantCoeff (mulSmul a i) = 0 := by
  rw [mulSmul, map_zpow_sub_one constantCoeff 1 (by simp) a, one_zpow, Units.val_one, sub_self]

theorem constantCoeff_onePlusX_zpow (a : ℤ) :
    constantCoeff (↑(onePlusX () ^ a) : MvPowerSeries Unit ℤ) = 1 := by
  have h := constantCoeff_mulSmul a ()
  rw [mulSmul, map_sub, map_one, sub_eq_zero] at h
  exact h

theorem hasSubst_mulSmul (a : ℤ) : HasSubst (mulSmul a) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_mulSmul a)

theorem subst_mulSmul {τ : Type*} {g : Unit → MvPowerSeries τ ℤ} (hg : HasSubst g)
    (V : (MvPowerSeries τ ℤ)ˣ) (hV : (V : MvPowerSeries τ ℤ) = 1 + g ()) (a : ℤ) (i : Unit) :
    (mulSmul a i).subst g = ↑(V ^ a) - 1 := by
  have h := map_zpow_sub_one (substAlgHom (R := ℤ) hg).toRingHom V
    (by rw [hV]; simp [subst_X hg]) a
  change (↑(onePlusX () ^ a) - 1 : MvPowerSeries Unit ℤ).subst g = _
  rw [← coe_substAlgHom hg]
  exact h

/-- The linear coefficient of `(1 + X)^a` is `a`. -/
theorem coeff_one_onePlusX_zpow (a : ℤ) :
    coeff (Finsupp.single () 1) (↑(onePlusX () ^ a) : MvPowerSeries Unit ℤ) = a := by
  have hstep (n : ℤ) :
      coeff (Finsupp.single () 1) (↑(onePlusX () ^ (n + 1)) : MvPowerSeries Unit ℤ) =
        coeff (Finsupp.single () 1) (↑(onePlusX () ^ n) : MvPowerSeries Unit ℤ) + 1 := by
    have hm := coeff_add_mul_monomial (m := 0) (n := Finsupp.single () 1)
      (φ := (↑(onePlusX () ^ n) : MvPowerSeries Unit ℤ)) (1 : ℤ)
    rw [zero_add, mul_one, coeff_zero_eq_constantCoeff_apply, constantCoeff_onePlusX_zpow]
      at hm
    rw [zpow_add_one, Units.val_mul, coe_onePlusX, mul_add, mul_one, map_add, X_def, hm]
  induction a using Int.induction_on with
  | zero => simp [coeff_one]
  | succ n ih => rw [hstep, ih]
  | pred n ih =>
    have h := hstep (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    linarith

theorem hasSubst_X_fst {τ : Type*} (k : τ) :
    HasSubst fun j : Unit ↦ (X (k, j) : MvPowerSeries (τ × Unit) ℤ) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _

/-- The multiplicative formal group `𝔾̂ₘ`, `F(X, Y) = X + Y + XY`, as a formal `ℤ`-module over `ℤ`
(index set a point) with `[a]_F(X) = (1 + X)^a - 1`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.1) (a one-dimensional formal `A`-module).
Catalogue: ht-def-formal-a-module-3. -/
def multiplicative : InfiniteDimFormalAModule ℤ ℤ Unit where
  law := mulLaw
  coeff_law i e he := by rw [mulLaw, map_add, map_add, coeff_X_mul_X e he, add_zero]
  hasSubst_law := hasSubst_of_constantCoeff_zero fun i ↦ by simp [mulLaw]
  assoc := by
    simp only [subst₂_mulLaw]
    funext i
    ring
  comm := by
    rw [subst₂_mulLaw]
    funext i
    simp only [mulLaw]
    ring
  smul := mulSmul
  constantCoeff_smul := constantCoeff_mulSmul
  hasSubst_smul := hasSubst_mulSmul
  smul_map_add a := by
    funext i
    have hl : HasSubst mulLaw := hasSubst_of_constantCoeff_zero fun i ↦ by simp [mulLaw]
    rw [subst_mulSmul hl (onePlusX (0, ()) * onePlusX (1, ()))
      (by rw [Units.val_mul, coe_onePlusX, coe_onePlusX, mulLaw]; ring) a i, subst₂_mulLaw]
    simp only []
    rw [subst_mulSmul (hasSubst_X_fst 0) (onePlusX (0, ())) (coe_onePlusX _) a i,
      subst_mulSmul (hasSubst_X_fst 1) (onePlusX (1, ())) (coe_onePlusX _) a i, mul_zpow,
      Units.val_mul]
    ring
  smul_add a b := by
    rw [subst₂_mulLaw]
    funext i
    simp only [mulSmul]
    rw [zpow_add, Units.val_mul]
    ring
  smul_mul a b := by
    funext i
    rw [subst_mulSmul (hasSubst_mulSmul b) (onePlusX () ^ b) (by simp [mulSmul]) a i]
    simp only [mulSmul]
    rw [mul_comm a b, zpow_mul]
  smul_one := by
    funext ⟨⟩
    simp [mulSmul, coe_onePlusX]
  coeff_smul a i e he := by
    obtain ⟨⟩ := i
    rw [Finsupp.unique_single e] at he ⊢
    rw [Finsupp.degree_single] at he
    generalize e default = n at he ⊢
    interval_cases n
    · rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_mulSmul]
      simp
    · rw [mulSmul, map_sub, coeff_one_onePlusX_zpow, coeff_C_mul, coeff_X, if_pos rfl]
      simp [coeff_one]

/-- The curve `γ(t) = t` of `𝔾̂ₘ` over `ℤ`, an element of `𝒞(𝔾̂ₘ; ℤ)`.
See more: Hazewinkel, Formal Groups and Applications, (29.1.5).
Catalogue: ht-def-a-module-structure-on-the-group-of-curves-of-a-formal-a-modu. -/
def multiplicativeCurveT : multiplicative.Curve ℤ where
  toFun _ := PowerSeries.X
  constantCoeff_toFun _ := constantCoeff_X ()
  hasSubst := hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X ()

/-- `𝔾̂ₘ` as an object of the category `FG^ℤ_ℤ` of formal `ℤ`-modules over `ℤ`.
See more: Hazewinkel, Formal Groups and Applications, Definition (29.1.19).
Catalogue: ht-def-category-of-formal-a-modules. -/
def multiplicativeObj : FormalAModuleCat.{0} ℤ ℤ := ⟨Unit, multiplicative⟩

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.InfiniteDimensional
