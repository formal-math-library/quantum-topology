/-
The fibre BV integral as an integral over the Lagrangian subspace.
-/
import Canon.Lemmas.FieldTheory.BVBFV.MixedIntegral.Integral
import Canon.Lemmas.FieldTheory.BVBFV.FormalIntegral.Existence
import Canon.Lemmas.FurtherNotions.BVBFV.FibreStokes

/-!
# The fibre BV integral is an integral

The fibre BV integral of a half-density over a Lagrangian subspace `L` is defined by Wick's rule.
Here it is shown to be the integral over `L` of the restriction of the half-density: the Berezin
integral over the coordinates of odd degree, and the oscillatory integral of the result over those
of even degree.

## Main results

* `Supplements.MixedIntegral.exists_sign_isBVPushforward`: for a half-density that is a polynomial
  times the quadratic weight on the fibres.
* `Supplements.MixedIntegral.exists_sign_isBVPushforward_exp_mul`,
  `Supplements.MixedIntegral.exists_sign_isPushforward_exp_mul`: for a half-density `T eˢ P` with
  a quadratic function `S` and a polynomial `P`.
-/

open BVBFV Finset Filter MeasureTheory Topology
open scoped Nat Matrix

noncomputable section

namespace Supplements.MixedIntegral

variable {m : ℕ} {deg : Fin m → ℤ} {W : GradedSpace.{0}} {q : Matrix (Fin m) (Fin m) ℝ}

variable (deg) in
/-- The coordinates of odd degree, in their order. -/
def oddLines : List (Fin m) := (List.finRange m).filter fun r => Odd (deg r)

/-- The terms of the Taylor series of the **Berezin integral** of a function `F` over the
coordinates of odd degree, at a point `x` of those of even degree and on a list `l` of parameters:
the coefficient of the product of the odd coordinates and of the `n`-th power of `x`. -/
def berezinTerm {K : Type*} [CommRing K] [Algebra ℝ K] (F : List (W.prod (lineSpace deg)).Point → K)
    (l : List W.Point) (x : {r // Even (deg r)} → ℝ) (n : ℕ) : K :=
  (n ! : ℝ)⁻¹ • ∑ j : Fin n → {r // Even (deg r)}, (∏ i, x (j i)) •
    F (l.map (parameterPoint deg W) ++ List.ofFn (fun i => linePoint deg W (j i).1) ++
      (oddLines deg).map (linePoint deg W))

/-- Derivatives along an even point in coordinates. -/
theorem iterate_along_eq_sum {R : Type*} [CommRing R] (x : {r // Even (deg r)} → R)
    (f : List (W.prod (lineSpace deg)).Point → R) (n : ℕ)
    (l : List (W.prod (lineSpace deg)).Point) :
    (along x)^[n] f l = ∑ j : Fin n → {r // Even (deg r)}, (∏ i, x (j i)) *
      f (List.ofFn (fun i => linePoint deg W (j i).1) ++ l) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', along_apply, ← (Fin.snocEquiv fun _ => _).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [ih, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h : List.ofFn (fun i => linePoint deg W
        ((Fin.snocEquiv fun _ => {r // Even (deg r)}) (r, j) i).1) =
          List.ofFn (fun i => linePoint deg W (j i).1) ++ [linePoint deg W r.1] := by
      rw [List.ofFn_succ']
      simp [Fin.snocEquiv]
    rw [h, List.append_assoc, Fin.prod_univ_castSucc]
    simp [Fin.snocEquiv]
    ring

/-! ### Parameters -/

section Parameters

variable (deg W) in
/-- A function on the lines alone: the value on given parameters. -/
def atParameters (l : List W.Point) (f : List (W.prod (lineSpace deg)).Point → ℂ) :
    List (noParameters.prod (lineSpace deg)).Point → ℂ :=
  fun k => f (l.map (parameterPoint deg W) ++ k.map (lineInclusion deg W deg id))

variable {f g : List (W.prod (lineSpace deg)).Point → ℂ}

/-- The value on given parameters is a formal function. -/
theorem atParameters_mem (l : List W.Point) (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) :
    atParameters deg W l g ∈ formalFunctions (noParameters.prod (lineSpace deg)) ℂ := by
  refine comp_lineInclusion_mem (σ := id) (deg' := deg) (fun _ => rfl)
    (g := fun k => g (l.map (parameterPoint deg W) ++ k)) ⟨fun pre post => ?_, fun pre post => ?_,
      fun pre post => ?_⟩
  · simpa only [List.append_assoc] using hg.1 (l.map (parameterPoint deg W) ++ pre) post
  · simpa only [List.append_assoc] using hg.2.1 (l.map (parameterPoint deg W) ++ pre) post
  · simpa only [List.append_assoc] using hg.2.2 (l.map (parameterPoint deg W) ++ pre) post

/-- **The weight does not depend on the parameters.** -/
theorem atParameters_exp_mul (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s)) (c : ℂ)
    (l : List W.Point) : atParameters deg W l (mul (exp (lineQuadratic deg q c W)) g) =
      mul (exp (lineQuadratic deg q c _)) (atParameters deg W l g) := by
  have h := twist_lineQuadratic (W := W) hpar c
  funext k
  refine (mul_append_of_insertion_eq_zero (twist_exp h) g (fun y hy => ?_) _).trans
    (mul_exp_map_lineInclusion (σ := id) (deg' := deg) (fun _ => rfl) hpar c _ k)
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  exact insertion_exp_eq_zero h (funext fun l => by rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩ <;> rfl)

/-- **Contractions do not depend on the parameters.** -/
theorem iterate_contraction_atParameters (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hdet : q.det ≠ 0) (hg : g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ) (l : List W.Point)
    (k : ℕ) : (contraction deg q noParameters)^[k] (atParameters deg W l g) [] =
      (contraction deg q W)^[k] g (l.map (parameterPoint deg W)) := by
  have h1 (f : List (W.prod (lineSpace deg)).Point → ℂ) :
      (contraction deg q noParameters)^[k] (fun k => f (k.map (lineInclusion deg W deg id))) =
        fun l => (contraction deg q W)^[k] f (l.map (lineInclusion deg W deg id)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  refine (congrFun (h1 fun k => g (l.map (parameterPoint deg W) ++ k)) []).trans ?_
  induction l generalizing g with
  | nil => rfl
  | cons x l ih =>
    refine (ih (insertion_mem hg (parameterPoint deg W x))).trans ?_
    rw [FurtherNotions.WickParts.iterate_contraction_insertion (fun r s =>
      even_of_inv_apply_ne_zero hdet hpar) hg]
    rfl

/-- The terms of the Berezin integral as derivatives. -/
theorem berezinTerm_eq (l : List W.Point) (x : {r // Even (deg r)} → ℝ) (n : ℕ) :
    berezinTerm f l x n = (n ! : ℂ)⁻¹ * (along fun r => (x r : ℂ))^[n] (atParameters deg W l f)
      (List.ofFn fun i => linePoint deg noParameters ((oddLines deg).get i)) := by
  rw [iterate_along_eq_sum, berezinTerm, Complex.real_smul]
  push_cast
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  rw [Complex.real_smul, atParameters, List.map_append, List.map_ofFn, List.map_ofFn,
    List.append_assoc]
  push_cast
  refine congrArg₂ (· * ·) rfl (congrArg f (congrArg₂ (· ++ ·) rfl (congrArg₂ (· ++ ·) rfl ?_)))
  conv_lhs => rw [← List.ofFn_get (oddLines deg), List.map_ofFn]
  rfl

/-- **The integral over the fibre**: the Berezin integral over the odd coordinates of a Gaussian
weight times a polynomial, as a function of the even ones, has damped integrals that tend, up to a
sign that depends on the weight alone, to the Gaussian integral times the value of Wick's rule. -/
theorem exists_sign_berezinTerm (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hdet : q.det ≠ 0) (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ (W : GradedSpace.{0}),
      ∀ g ∈ formalFunctions (W.prod (lineSpace deg)) ℂ, ∀ (l : List W.Point) (N : ℕ),
      (∀ k, N < k.length → atParameters deg W l g k = 0) → ∀ ħ : ℝ, 0 < ħ →
      ∃ H : ({r // Even (deg r)} → ℝ) → ℂ,
        (∀ x, HasSum (berezinTerm (mul (exp (lineQuadratic deg q (Complex.I / ħ) W)) g) l x)
          (H x)) ∧
        Tendsto (fun δ : ℝ => ∫ x : {r // Even (deg r)} → ℝ,
          Complex.exp (-(δ * (x ⬝ᵥ x : ℝ))) * H x) (𝓝[>] 0) (𝓝 (ε * gaussianIntegral deg q ħ *
            ∑ k ∈ range (N + 1), (Complex.I * ħ / 2) ^ k / k ! *
              (contraction deg q W)^[k] g (l.map (parameterPoint deg W)))) := by
  obtain ⟨ε, hε, h⟩ := exists_sign_integral (W := noParameters) (σ := (oddLines deg).get)
    (fun i => by simpa [oddLines] using (oddLines deg).get_mem i)
    (List.nodup_iff_injective_get.1 ((List.nodup_finRange m).filter _))
    (fun r hr => List.mem_iff_get.1 (by simpa [oddLines] using hr)) hpar hdet hsymm
  refine ⟨ε, hε, fun W g hg l N hN ħ hħ => ?_⟩
  obtain ⟨H, hH, hlim⟩ := h N ⟨atParameters deg W l g, atParameters_mem l hg, hN⟩ ħ hħ
  refine ⟨H, fun x => (hH x).congr_fun fun n => ?_, ?_⟩
  · rw [berezinTerm_eq, atParameters_exp_mul hpar]
  · simpa only [iterate_contraction_atParameters hpar hdet hg] using hlim

end Parameters

/-! ### The fibre integral -/

section Fibre

open Supplements.FibreIntegral (phaseTerm)

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}
  {u : GradedBasis V₀} {e f : Fin m → Σ g, V g} {v : GradedBasis V} {Q : ∀ g h, V g → V h → ℝ}

/-- A finite stationary phase series, for a number `ħ`. -/
theorem eq_sum_of_hasSum_phaseTerm (hpar : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))
    (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r) {p : GL (Fin m) ℝ}
    (hp : (p : Matrix (Fin m) (Fin m) ℝ) = q) {ħ : ℝ} (hħ : 0 < ħ)
    {g : List (W.prod (lineSpace deg)).Point → ℂ} {l : List W.Point} {a : ℂ}
    (h : HasSum (phaseTerm deg p (√ħ : ℂ) g l) a) {N : ℕ}
    (hN : ∀ k, N ≤ k → (contraction deg q W)^[k] g (l.map (parameterPoint deg W)) = 0) :
    a = gaussianIntegral deg q ħ * ∑ k ∈ range N, (Complex.I * ħ / 2) ^ k / k ! *
      (contraction deg q W)^[k] g (l.map (parameterPoint deg W)) := by
  subst hp
  have hs : (√ħ : ℂ) ^ 2 = ħ := by rw [← Complex.ofReal_pow, Real.sq_sqrt hħ.le]
  have hs₀ : (√ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hħ).ne'
  have h1 (k : ℕ) : phaseTerm deg p (√ħ : ℂ) g l k = gaussianIntegral deg p ħ *
      ((Complex.I * ħ / 2) ^ k / k ! *
        (contraction deg p W)^[k] g (l.map (parameterPoint deg W))) := by
    rw [phaseTerm, coeff_expectationValue, gaussianIntegral_eq_of_det_ne_zero hħ hpar hsymm
      p.det_ne_zero, gaussianIntegral_eq_of_det_ne_zero one_pos hpar hsymm p.det_ne_zero,
      gaussianNormalisation_eq_mul_zpow hħ
        (even_card_odd_of_det_ne_zero hpar hsymm p.det_ne_zero), zpow_add₀ hs₀, _root_.zpow_mul,
      zpow_ofNat, hs, zpow_natCast, smul_eq_mul]
    ring
  rw [Finset.mul_sum, ← sum_congr rfl fun k _ => h1 k]
  refine h.unique (hasSum_sum_of_ne_finset_zero fun k hk => ?_)
  rw [h1, hN k (by simpa using hk), mul_zero, mul_zero]

/-- The matrix of a form on some vectors. -/
abbrev formMatrix (Q : ∀ g h, V g → V h → ℝ) (e : Fin m → Σ g, V g) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2

/-- A function with boundedly many more lines than parameters in its arguments is a polynomial on
the lines for given parameters. -/
theorem atParameters_eq_zero {N : ℤ} {g : List (W.prod (lineSpace deg)).Point → ℂ}
    (hg : FurtherNotions.WickParts.IsBounded N g) (l : List W.Point)
    (k : List (noParameters.prod (lineSpace deg)).Point) (hk : (N + l.length).toNat < k.length) :
    atParameters deg W l g k = 0 := by
  refine hg _ ?_
  have h1 (k : List (noParameters.prod (lineSpace deg)).Point) :
      ((k.map (lineInclusion deg W deg id)).map FurtherNotions.WickParts.excess).sum = k.length := by
    induction k with
    | nil => rfl
    | cons x k ih =>
      obtain ⟨i | r, t⟩ := x
      · exact i.elim
      rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons]
      push_cast
      simp only [FurtherNotions.WickParts.excess, lineInclusion]
      ring
  rw [List.map_append, List.sum_append, FurtherNotions.WickParts.sum_excess_parameters, h1]
  omega

/-- **The fibre integral is the integral over the fibre**, in a frame and for a number `ħ`. -/
theorem exists_sign_isBVPushforward (Q : ∀ g h, V g → V h → ℝ) (e : Fin m → Σ g, V g) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
      {L : ∀ g, Submodule ℝ (V g)} {u : GradedBasis V₀} {f : Fin m → Σ g, V g} {v : GradedBasis V},
      IsFibreFrame b Φ L u e f v → ∀ {ħ : ℝ}, 0 < ħ →
      ∀ {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
        {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ},
      IsBVPushforward b Φ L Q (√ħ : ℂ) Ψ Ψ₀ → ∀ {N : ℤ} {g}, FurtherNotions.WickParts.IsBounded N g →
      (fibreMap Φ e).comap (Ψ v) =
        mul (exp (lineQuadratic (fun r => (e r).1) (formMatrix Q e) (Complex.I / ħ) _)) g →
      ∀ l, ∃ H : ({r // Even (e r).1} → ℝ) → ℂ,
        (∀ x, HasSum (berezinTerm ((fibreMap Φ e).comap (Ψ v)) l x) (H x)) ∧
        Tendsto (fun δ : ℝ => ∫ x : {r // Even (e r).1} → ℝ,
          Complex.exp (-(δ * (x ⬝ᵥ x : ℝ))) * H x) (𝓝[>] 0) (𝓝 (ε * Ψ₀ u l)) := by
  by_cases hQ : IsEvenForm Q ∧ (formMatrix Q e).det ≠ 0
  · obtain ⟨⟨Q', hQ', hQ⟩, hdet⟩ := hQ
    have hpar (r s : Fin m) (h : formMatrix Q e r s ≠ 0) : Even ((e r).1 + (e s).1) :=
      (hQ _ _ _ _).2 (by rwa [← hQ'])
    have hsymm (r s : Fin m) :
        formMatrix Q e r s = koszulSign ℝ (e r).1 (e s).1 * formMatrix Q e s r :=
      (hQ' _ _ _ _).trans ((hQ _ _ _ _).1.trans (congrArg _ (hQ' _ _ _ _).symm))
    obtain ⟨ε, hε, h⟩ := exists_sign_berezinTerm hpar hdet hsymm
    refine ⟨ε, hε, fun {b Φ L u f v} hf {ħ} hħ {Ψ Ψ₀} hΨ {N g} hN hg l => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, hval⟩ := hΨ
    obtain ⟨p, hp, g', hg', hg'', hsum⟩ := hval u m e f v hf
    have hp' : (p : Matrix (Fin m) (Fin m) ℝ) = formMatrix Q e := Matrix.ext hp
    obtain rfl : g' = g := eq_of_exp_mul_eq (twist_lineQuadratic hpar (Complex.I / ħ)) <| by
      refine Eq.trans (congrArg (mul · g') ?_) (hg''.symm.trans hg)
      refine ((exponential_eq_exp _).trans (congrArg exp (funext fun k => ?_))).symm
      rw [hp', ← Complex.ofReal_pow, Real.sq_sqrt hħ.le, smul_eq_mul]
      unfold lineQuadratic
      split
      · exact mul_right_comm _ _ _
      · exact zero_mul _
    obtain ⟨H, hH, hlim⟩ := h _ g' hg' l _ (fun k => atParameters_eq_zero hN l k) ħ hħ
    refine ⟨H, fun x => by rw [hg]; exact hH x, ?_⟩
    rw [eq_sum_of_hasSum_phaseTerm hpar hsymm hp' hħ (hsum l)
      (N := (N + l.length).toNat + 1) fun k hk => hN.iterate_contraction_eq_zero l ?_, ← mul_assoc]
    · exact hlim
    · omega
  · refine ⟨1, Or.inl rfl, fun {b Φ L u f v} hf {ħ} _ {Ψ Ψ₀} hΨ => (hQ ⟨hΨ.2.2.2.2.1, ?_⟩).elim⟩
    obtain ⟨p, hp, -⟩ := hΨ.2.2.2.2.2.2.2.2 u m e f v hf
    rw [← show (p : Matrix (Fin m) (Fin m) ℝ) = formMatrix Q e from Matrix.ext hp]
    exact p.det_ne_zero

/-- **The fibre BV integral is the integral over the Lagrangian.**  Let `Ψ₀` be the fibre integral
of the half-density `T eˢ P` with a quadratic function `S`, equal to `i Q / ħ` on the Lagrangian
`L`, and a polynomial `P`.  Restrict it to `V₀ × L` and take the Berezin integral over the
coordinates of odd degree of `L`.  This is a function `H` of those of even degree, whose integral
with a damping factor that tends to one has the limit `Ψ₀`, up to a sign that depends on `Q` and on
the basis `e` of `L` alone. -/
theorem exists_sign_isBVPushforward_exp_mul (Q : ∀ g h, V g → V h → ℝ) (e : Fin m → Σ g, V g) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
      {L : ∀ g, Submodule ℝ (V g)} {u : GradedBasis V₀} {f : Fin m → Σ g, V g} {v : GradedBasis V},
      IsFibreFrame b Φ L u e f v → ∀ {ħ : ℝ}, 0 < ħ →
      ∀ {S P : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}, S ∈ formalFunctions _ ℂ →
      HasDegree 0 S → (∀ l, l.length ≠ 2 → S l = 0) →
      (∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
        S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ)) →
      ∀ {n : ℕ}, (∀ l, n < l.length → P l = 0) → ∀ {T : GradedBasis V → ℂ}
        {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ},
      IsBVPushforward b Φ L Q (√ħ : ℂ) (fun v => T v • mul (exp S) P) Ψ₀ →
      ∀ l, ∃ H : ({r // Even (e r).1} → ℝ) → ℂ,
        (∀ x, HasSum (berezinTerm ((fibreMap Φ e).comap (T v • mul (exp S) P)) l x) (H x)) ∧
        Tendsto (fun δ : ℝ => ∫ x : {r // Even (e r).1} → ℝ,
          Complex.exp (-(δ * (x ⬝ᵥ x : ℝ))) * H x) (𝓝[>] 0) (𝓝 (ε * Ψ₀ u l)) := by
  obtain ⟨ε, hε, h⟩ := exists_sign_isBVPushforward (V₀ := V₀) (B := B) Q e
  refine ⟨ε, hε, fun {b Φ L u f v} hf {ħ} hħ {S P} hS hdeg h2 hQS {n} hn {T Ψ₀} hΨ => ?_⟩
  have hSe (r s : Fin m) : S [leftPoint B (e r).2, leftPoint B (e s).2] =
      Complex.I / ħ * (formMatrix Q e r s : ℂ) := hQS _ _ _ (hf.1 r) _ (hf.1 s)
  have hne : (Complex.I / ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ.ne')
  have hbd := (FurtherNotions.FibreStokes.isBounded_cofactor (Φ := Φ) hS h2 hSe hn).smul (T v)
  have h1 : (fibreMap Φ e).comap (T v • mul (exp S) P) =
      mul (exp (lineQuadratic (fun r => (e r).1) (formMatrix Q e) (Complex.I / ħ) _))
        (T v • FurtherNotions.FibreStokes.cofactor Φ e (formMatrix Q e) (Complex.I / ħ) S P) := by
    rw [Supplements.FibreIntegral.comap_fibreMap e (hΨ.2.2.2.2.2.2.1 v)]
    refine (comap_smul _ _ _).trans ?_
    rw [FurtherNotions.FibreStokes.comap_exp_mul (FurtherNotions.FibreStokes.twist_of_hasDegree_zero hdeg)
      fun r s => (FurtherNotions.FibreStokes.even_and_symm hS hdeg hne hSe r s).1, BVBFV.mul_smul']
  have h3 := h hf hħ hΨ hbd h1
  exact fun l => h3 l

/-- **The Gaussian fibre integral is the integral over the Lagrangian**, as in
`Supplements.MixedIntegral.exists_sign_isBVPushforward_exp_mul`. -/
theorem exists_sign_isPushforward_exp_mul (Q : ∀ g h, V g → V h → ℝ) (e : Fin m → Σ g, V g) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
      {L : ∀ g, Submodule ℝ (V g)} {u : GradedBasis V₀} {f : Fin m → Σ g, V g} {v : GradedBasis V},
      IsFibreFrame b Φ L u e f v → ∀ {ħ : ℝ}, 0 < ħ →
      ∀ {S P : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}, S ∈ formalFunctions _ ℂ →
      HasDegree 0 S → (∀ l, l.length ≠ 2 → S l = 0) →
      (∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
        S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ)) →
      ∀ {n : ℕ}, (∀ l, n < l.length → P l = 0) → ∀ {T : GradedBasis V → ℂ}
        {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ},
      IsPushforward b Φ L Q ħ (fun v => T v • mul (exp S) P) Ψ₀ →
      ∀ l, ∃ H : ({r // Even (e r).1} → ℝ) → ℂ,
        (∀ x, HasSum (berezinTerm ((fibreMap Φ e).comap (T v • mul (exp S) P)) l x) (H x)) ∧
        Tendsto (fun δ : ℝ => ∫ x : {r // Even (e r).1} → ℝ,
          Complex.exp (-(δ * (x ⬝ᵥ x : ℝ))) * H x) (𝓝[>] 0) (𝓝 (ε * Ψ₀ u l)) := by
  obtain ⟨ε, hε, h⟩ := exists_sign_isBVPushforward_exp_mul (V₀ := V₀) (B := B) Q e
  exact ⟨ε, hε, fun hf _ hħ _ _ hS hdeg h2 hQS _ hn _ _ hΨ =>
    h hf hħ hS hdeg h2 hQS hn (hΨ.isBVPushforward hħ)⟩

end Fibre

end Supplements.MixedIntegral
