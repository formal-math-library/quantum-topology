/-
Specialisation of the values of words in τ₊ and τ₋.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.ParameterLift
import Canon.Lemmas.FieldTheory.RationalFunctionValue

/-!
# Specialisation of word values

Let the units `R`, `V` lift `r`, `v` in a subring `S` of pairs of values, for instance the pairs
of a rational function regular at a point and its value.  The images of the generators under a
word in `τ₊`, `τ₋` are words in the generators with scalars in `R^±1`, so they lift as well, and
with them the image of `f(X)` and its value at `t^(-ρ)`.

## Main results

* `DAHA.TypeA.algebraLifts_tauWord`: the image of `f(X)` under a word lifts when `f` does.
* `DAHA.TypeA.evaluation_tauWord_mem`: so does its evaluation.
* `DAHA.TypeA.isRationalValue_evaluation_tauWord`: the word values specialise at a point.
-/

noncomputable section

namespace DAHA.TypeA

variable {K₀ K : Type*} [Field K₀] [Field K] {n : ℕ} {S : Subring (K₀ × K)}
  {q₀ e₀ v₀ r₀ : K₀ˣ} {q e v r : Kˣ}

/-- A monoid map on invertible elements, on the element `Y_1`. -/
theorem map_y_zero_eq {K₁ : Type*} [Field K₁] {q₁ e₁ v₁ : K₁ˣ} {G : Type*} [Group G]
    (φ : (ScaledAlgebra n q₁ e₁ v₁)ˣ →* G) :
    φ (y 0) = φ piUnit * Words.down (φ ∘ tUnit) n := by
  rw [y, map_mul, Words.map_down]

/-- An evaluation at `t^(-ρ)` respects lifts. -/
theorem LaurentLifts.evalRho_mem (hv : UnitLifts S v₀ v) {f : Laurent K₀ n} {g : Laurent K n}
    (h : LaurentLifts S f g) : (evalRho v₀ f, evalRho v g) ∈ S :=
  h.map_mem fun a => by
    have e₀ : evalRho v₀ (mon a : Laurent K₀ n) = (rhoScalar v₀ a : K₀) := by simp [evalRho, mon]
    have e₁ : evalRho v (mon a : Laurent K n) = (rhoScalar v a : K) := by simp [evalRho, mon]
    rw [e₀, e₁]
    exact (hv.zpow _).1

/-- One lifts one. -/
theorem laurentLifts_one : LaurentLifts S (1 : Laurent K₀ n) 1 := by
  simpa only [mon_zero] using laurentLifts_mon (S := S) (0 : Exponent n)

/-- The actions on `1` of lifting elements lift. -/
theorem AlgebraLifts.apply_one {H : ScaledAlgebra n q₀ e₀ v₀} {H' : ScaledAlgebra n q e v}
    (h : AlgebraLifts S H H') :
    LaurentLifts S (scaledRep n q₀ e₀ v₀ H 1) (scaledRep n q e v H' 1) :=
  h 1 1 laurentLifts_one

/-- The evaluations of lifting elements are pairs. -/
theorem AlgebraLifts.evaluation_mem (hv : UnitLifts S v₀ v) {H : ScaledAlgebra n q₀ e₀ v₀}
    {H' : ScaledAlgebra n q e v} (h : AlgebraLifts S H H') :
    (scaledEvaluation n q₀ e₀ v₀ H, scaledEvaluation n q e v H') ∈ S :=
  h.apply_one.evalRho_mem hv

/-- The monoid map of a word on the invertible elements. -/
def tauUnits (n : ℕ) {F : Type*} [Field F] (r v : Fˣ) (g : FreeGroup (Fin 2)) :
    (ScaledAlgebra n (r ^ 2) 1 v)ˣ →* (ScaledAlgebra n (r ^ 2) 1 v)ˣ :=
  Units.map ((tauWord n r v g).toAlgHom : ScaledAlgebra n (r ^ 2) 1 v →* ScaledAlgebra n (r ^ 2) 1 v)

/-- The map of a product of words is the composite. -/
theorem tauUnits_mul {F : Type*} [Field F] (r v : Fˣ) (g h : FreeGroup (Fin 2))
    (u : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) :
    tauUnits n r v (g * h) u = tauUnits n r v g (tauUnits n r v h u) := by
  refine Units.ext ?_
  show tauWord n r v (g * h) u = tauWord n r v g (tauWord n r v h u)
  rw [map_mul, AlgEquiv.mul_apply]

/-- The images of scalars under a word. -/
theorem tauUnits_scalar {F : Type*} [Field F] (r v c : Fˣ) (g : FreeGroup (Fin 2)) :
    tauUnits n r v g (scalar _ c) = scalar _ c :=
  map_scalar _ c

/-- The images of the generators under the letters and their inverses. -/
theorem tauUnits_letters {F : Type*} [Field F] (r v : Fˣ) :
    (tauUnits n r v (.of 0) xUnit = xUnit ∧
        tauUnits n r v (.of 0) piUnit = scalar _ r⁻¹ * xUnit * piUnit ∧
        ∀ i, tauUnits n r v (.of 0) (tUnit i) = tUnit i) ∧
      (tauUnits n r v (.of 0)⁻¹ xUnit = xUnit ∧
        tauUnits n r v (.of 0)⁻¹ piUnit = scalar _ r⁻¹⁻¹ * xUnit⁻¹ * piUnit ∧
        ∀ i, tauUnits n r v (.of 0)⁻¹ (tUnit i) = tUnit i) ∧
      (tauUnits n r v (.of 1) xUnit = scalar _ r * y 0 * xUnit ∧
        tauUnits n r v (.of 1) piUnit = piUnit ∧
        ∀ i, tauUnits n r v (.of 1) (tUnit i) = tUnit i) ∧
      (tauUnits n r v (.of 1)⁻¹ xUnit = scalar _ r⁻¹ * (y 0)⁻¹ * xUnit ∧
        tauUnits n r v (.of 1)⁻¹ piUnit = piUnit ∧
        ∀ i, tauUnits n r v (.of 1)⁻¹ (tUnit i) = tUnit i) := by
  have h0 : tauUnits n r v (.of 0) = Units.map ((piHom r⁻¹ : ScaledAlgebra n (r ^ 2) 1 v →ₐ[F]
      ScaledAlgebra n (r ^ 2) 1 v) : ScaledAlgebra n (r ^ 2) 1 v →* ScaledAlgebra n (r ^ 2) 1 v) :=
    MonoidHom.ext fun u => Units.ext (by
      simp [tauUnits, tauWord, tauPlus, plusEquiv])
  have h0' : tauUnits n r v (.of 0)⁻¹ = Units.map ((piInvHom r⁻¹⁻¹ : ScaledAlgebra n (r ^ 2) 1 v →ₐ[F]
      ScaledAlgebra n (r ^ 2) 1 v) : ScaledAlgebra n (r ^ 2) 1 v →* ScaledAlgebra n (r ^ 2) 1 v) :=
    MonoidHom.ext fun u => Units.ext (by
      simp only [tauUnits, tauWord, map_inv, FreeGroup.lift_apply_of, Units.coe_map,
        Matrix.cons_val_zero]
      rfl)
  have h1 : tauUnits n r v (.of 1) = Units.map ((xHom r : ScaledAlgebra n (r ^ 2) 1 v →ₐ[F]
      ScaledAlgebra n (r ^ 2) 1 v) : ScaledAlgebra n (r ^ 2) 1 v →* ScaledAlgebra n (r ^ 2) 1 v) :=
    MonoidHom.ext fun u => Units.ext (by
      simp [tauUnits, tauWord, tauMinus, minusEquiv])
  have h1' : tauUnits n r v (.of 1)⁻¹ = Units.map ((xInvHom r⁻¹ : ScaledAlgebra n (r ^ 2) 1 v →ₐ[F]
      ScaledAlgebra n (r ^ 2) 1 v) : ScaledAlgebra n (r ^ 2) 1 v →* ScaledAlgebra n (r ^ 2) 1 v) :=
    MonoidHom.ext fun u => Units.ext (by
      simp only [tauUnits, tauWord, map_inv, FreeGroup.lift_apply_of, Units.coe_map,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      rfl)
  rw [h0, h0', h1, h1']
  exact ⟨piHom_apply _, piInvHom_apply _, xHom_apply _, xInvHom_apply _⟩

variable (S r₀ v₀ r v n) in
/-- The images of the generators under the word `g` lift. -/
def GeneratorsLift (g : FreeGroup (Fin 2)) : Prop :=
  UnitAlgebraLifts S (tauUnits n r₀ v₀ g xUnit) (tauUnits n r v g xUnit) ∧
    UnitAlgebraLifts S (tauUnits n r₀ v₀ g piUnit) (tauUnits n r v g piUnit) ∧
    ∀ i, UnitAlgebraLifts S (tauUnits n r₀ v₀ g (tUnit i)) (tauUnits n r v g (tUnit i))

/-- The image of `Y_1` lifts with those of the generators. -/
theorem GeneratorsLift.y_zero {g : FreeGroup (Fin 2)} (h : GeneratorsLift n S v₀ r₀ v r g) :
    UnitAlgebraLifts S (tauUnits n r₀ v₀ g (y 0)) (tauUnits n r v g (y 0)) := by
  rw [map_y_zero_eq, map_y_zero_eq]
  exact h.2.1.mul (unitAlgebraLifts_down h.2.2 n)

/-- **The images of the generators under every word lift.** -/
theorem generatorsLift (hr : UnitLifts S r₀ r) (hv : UnitLifts S v₀ v) (g : FreeGroup (Fin 2)) :
    GeneratorsLift n S v₀ r₀ v r g := by
  obtain ⟨a₀, a₀', a₁, a₁'⟩ := tauUnits_letters (n := n) r₀ v₀
  obtain ⟨b₀, b₀', b₁, b₁'⟩ := tauUnits_letters (n := n) r v
  suffices key : ∀ g h, GeneratorsLift n S v₀ r₀ v r h → GeneratorsLift n S v₀ r₀ v r (h * g) by
    have hq : UnitLifts S (r₀ ^ 2) (r ^ 2) := by
      rw [pow_two, pow_two]
      exact hr.mul hr
    have h1 : GeneratorsLift n S v₀ r₀ v r 1 := by
      have e₀ : tauUnits n r₀ v₀ 1 = MonoidHom.id _ :=
        MonoidHom.ext fun u => Units.ext (by simp [tauUnits])
      have e₁ : tauUnits n r v 1 = MonoidHom.id _ :=
        MonoidHom.ext fun u => Units.ext (by simp [tauUnits])
      simp only [GeneratorsLift, e₀, e₁, MonoidHom.id_apply]
      exact unitAlgebraLifts_generators hq unitLifts_one hv
    simpa using key g 1 h1
  intro g
  induction g using FreeGroup.induction_on with
  | C1 =>
    intro h hh
    rw [mul_one]
    exact hh
  | of i =>
    intro h hh
    fin_cases i
    · refine ⟨?_, ?_, fun j => ?_⟩
      · simp only [tauUnits_mul, Fin.zero_eta, a₀.1, b₀.1]
        exact hh.1
      · simp only [tauUnits_mul, Fin.zero_eta, a₀.2.1, b₀.2.1, map_mul, tauUnits_scalar]
        exact ((unitAlgebraLifts_scalar hr.inv).mul hh.1).mul hh.2.1
      · simp only [tauUnits_mul, Fin.zero_eta, a₀.2.2, b₀.2.2]
        exact hh.2.2 j
    · refine ⟨?_, ?_, fun j => ?_⟩
      · simp only [tauUnits_mul, Fin.mk_one, a₁.1, b₁.1, map_mul, tauUnits_scalar]
        exact ((unitAlgebraLifts_scalar hr).mul hh.y_zero).mul hh.1
      · simp only [tauUnits_mul, Fin.mk_one, a₁.2.1, b₁.2.1]
        exact hh.2.1
      · simp only [tauUnits_mul, Fin.mk_one, a₁.2.2, b₁.2.2]
        exact hh.2.2 j
  | inv_of i _ =>
    intro h hh
    fin_cases i
    · refine ⟨?_, ?_, fun j => ?_⟩
      · simp only [tauUnits_mul, Fin.zero_eta, a₀'.1, b₀'.1]
        exact hh.1
      · simp only [tauUnits_mul, Fin.zero_eta, a₀'.2.1, b₀'.2.1, map_mul, map_inv,
          tauUnits_scalar]
        exact ((unitAlgebraLifts_scalar hr.inv.inv).mul hh.1.inv).mul hh.2.1
      · simp only [tauUnits_mul, Fin.zero_eta, a₀'.2.2, b₀'.2.2]
        exact hh.2.2 j
    · refine ⟨?_, ?_, fun j => ?_⟩
      · simp only [tauUnits_mul, Fin.mk_one, a₁'.1, b₁'.1, map_mul, map_inv, tauUnits_scalar]
        exact ((unitAlgebraLifts_scalar hr.inv).mul hh.y_zero.inv).mul hh.1
      · simp only [tauUnits_mul, Fin.mk_one, a₁'.2.1, b₁'.2.1]
        exact hh.2.1
      · simp only [tauUnits_mul, Fin.mk_one, a₁'.2.2, b₁'.2.2]
        exact hh.2.2 j
  | mul g g' ih ih' =>
    intro h hh
    rw [← mul_assoc]
    exact ih' _ (ih h hh)

/-- **The image of `f(X)` under a word lifts when `f` does.** -/
theorem algebraLifts_tauWord (hr : UnitLifts S r₀ r) (hv : UnitLifts S v₀ v)
    {f : Laurent K₀ n} {g : Laurent K n} (h : LaurentLifts S f g) (w : FreeGroup (Fin 2)) :
    AlgebraLifts S (tauWord n r₀ v₀ w (scaledOfLaurent f)) (tauWord n r v w (scaledOfLaurent g)) := by
  obtain ⟨hx, -, ht⟩ := generatorsLift (n := n) hr hv w
  refine algebraLifts_of_eps (F₀ := (tauWord n r₀ v₀ w).toAlgHom.comp scaledOfLaurent)
    (F := (tauWord n r v w).toAlgHom.comp scaledOfLaurent) (fun j => ?_) h
  have hj := unitAlgebraLifts_lift ht hx (j : ℕ)
  have e₀ : Words.lift (fun i => tauUnits n r₀ v₀ w (tUnit i)) (tauUnits n r₀ v₀ w xUnit) j =
      tauUnits n r₀ v₀ w (x j) := (Words.map_lift _ _ _ _).symm
  have e₁ : Words.lift (fun i => tauUnits n r v w (tUnit i)) (tauUnits n r v w xUnit) j =
      tauUnits n r v w (x j) := (Words.map_lift _ _ _ _).symm
  rw [e₀, e₁] at hj
  refine ⟨?_, ?_⟩
  · show AlgebraLifts S (tauWord n r₀ v₀ w (scaledOfLaurent (mon (eps j))))
      (tauWord n r v w (scaledOfLaurent (mon (eps j))))
    rw [ofLaurent_mon_eps, ofLaurent_mon_eps]
    exact hj.1
  · show AlgebraLifts S (tauWord n r₀ v₀ w (scaledOfLaurent (mon (-eps j))))
      (tauWord n r v w (scaledOfLaurent (mon (-eps j))))
    rw [algHom_mon_neg scaledOfLaurent (ofLaurent_mon_eps j),
      algHom_mon_neg scaledOfLaurent (ofLaurent_mon_eps j)]
    exact hj.2

/-- Word values at `f(X)` are pairs when the coefficients of `f` are. -/
theorem evaluation_tauWord_mem (hr : UnitLifts S r₀ r) (hv : UnitLifts S v₀ v)
    {f : Laurent K₀ n} {g : Laurent K n} (h : LaurentLifts S f g) (w : FreeGroup (Fin 2)) :
    (scaledEvaluation n (r₀ ^ 2) 1 v₀ (tauWord n r₀ v₀ w (scaledOfLaurent f)),
      scaledEvaluation n (r ^ 2) 1 v (tauWord n r v w (scaledOfLaurent g))) ∈ S :=
  (algebraLifts_tauWord hr hv h w).evaluation_mem hv

section RationalValues

open MvPolynomial

variable {σ k : Type*} [Field k] [_root_.Algebra k K] {p : σ → K}
  {R V : (FractionRing (MvPolynomial σ k))ˣ}
  {G : Laurent (FractionRing (MvPolynomial σ k)) n} {P : Laurent K n}

/-- A regular unit with an invertible value lifts it. -/
theorem unitLifts_valuePairs (hR : IsRationalValue p (R : FractionRing (MvPolynomial σ k)) (r : K)) :
    UnitLifts (valuePairs (k := k) p) R r :=
  ⟨hR, mem_valuePairs.2 (by simpa using hR.inv r.ne_zero)⟩

/-- **Coefficients of word images specialise at a point.** -/
theorem isRationalValue_coeff_tauWord
    (hR : IsRationalValue p (R : FractionRing (MvPolynomial σ k)) (r : K))
    (hV : IsRationalValue p (V : FractionRing (MvPolynomial σ k)) (v : K))
    (hP : ∀ a, IsRationalValue p (G.coeff a) (P.coeff a)) (g : FreeGroup (Fin 2))
    (a : Exponent n) :
    IsRationalValue p
      ((scaledRep n (R ^ 2) 1 V (tauWord n R V g (scaledOfLaurent G)) 1).coeff a)
      ((scaledRep n (r ^ 2) 1 v (tauWord n r v g (scaledOfLaurent P)) 1).coeff a) :=
  (algebraLifts_tauWord (S := valuePairs (k := k) p) (unitLifts_valuePairs hR)
    (unitLifts_valuePairs hV) (f := G) (g := P) hP g).apply_one a

/-- **Word values specialise at a point.**  If the coefficients of `G` are regular with those of
`P` as values, the value `ε(ĝ(G(X)))` is regular with the value `ε(ĝ(P(X)))`. -/
theorem isRationalValue_evaluation_tauWord
    (hR : IsRationalValue p (R : FractionRing (MvPolynomial σ k)) (r : K))
    (hV : IsRationalValue p (V : FractionRing (MvPolynomial σ k)) (v : K))
    (hP : ∀ a, IsRationalValue p (G.coeff a) (P.coeff a)) (g : FreeGroup (Fin 2)) :
    IsRationalValue p (scaledEvaluation n (R ^ 2) 1 V (tauWord n R V g (scaledOfLaurent G)))
      (scaledEvaluation n (r ^ 2) 1 v (tauWord n r v g (scaledOfLaurent P))) :=
  evaluation_tauWord_mem (S := valuePairs (k := k) p) (unitLifts_valuePairs hR)
    (unitLifts_valuePairs hV) (f := G) (g := P) hP g

/-- The values at `t^(-ρ)` specialise at a point. -/
theorem isRationalValue_evalRho
    (hV : IsRationalValue p (V : FractionRing (MvPolynomial σ k)) (v : K))
    (hP : ∀ a, IsRationalValue p (G.coeff a) (P.coeff a)) :
    IsRationalValue p (evalRho V G) (evalRho v P) :=
  LaurentLifts.evalRho_mem (S := valuePairs (k := k) p) (unitLifts_valuePairs hV) (f := G)
    (g := P) hP

/-- Jones values specialise at a point where the denominator does not vanish. -/
theorem isRationalValue_jonesValue
    (hR : IsRationalValue p (R : FractionRing (MvPolynomial σ k)) (r : K))
    (hV : IsRationalValue p (V : FractionRing (MvPolynomial σ k)) (v : K))
    (hP : ∀ a, IsRationalValue p (G.coeff a) (P.coeff a)) (hne : evalRho v P ≠ 0)
    (g : FreeGroup (Fin 2)) :
    IsRationalValue p ((evaluation n (R ^ 2) V (tauWord n R V g (ofLaurent G)) /
        evalRho V G)) ((evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) /
        evalRho v P)) :=
  (isRationalValue_evaluation_tauWord hR hV hP g).div (isRationalValue_evalRho hV hP) hne

end RationalValues

end DAHA.TypeA
