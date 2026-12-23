/-
Existence of fibre BV integrals of exponentials of quadratic functionals.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.AdaptedBasis
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Exponential

/-!
# Existence of the fibre integral

Let `Ψ v = T v eˢ` with `S` of degree zero and quadratic, and let the restriction of `S` to `L`
be `i Q / ħ` with `Q` nondegenerate.  In every adapted basis the matrix of `Q` is invertible and
the cofactor of the weight is an exponential, so the fibre integral exists.

## Main results

* `BVBFV.IsAdapted.det_ne_zero`: the matrix of a nondegenerate form is invertible.
* `BVBFV.IsAdapted.exists_cofactor`: the data of a fibre integral in an adapted basis.
* `BVBFV.exists_isPushforward_exp`: the fibre integral of an exponential exists.
-/

open Module
open scoped Matrix

noncomputable section

namespace BVBFV

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {L : ∀ g, Submodule ℝ (V g)}
  {Q : ∀ g h, V g → V h → ℝ} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}

/-- A functional of degree zero vanishes on pairs of vectors of degrees with nonzero sum. -/
theorem apply_pair_of_hasDegree (hdeg : HasDegree 0 S) {g h : ℤ} (x : V g) (y : V h)
    (hgh : g + h ≠ 0) : S [leftPoint B x, leftPoint B y] = 0 :=
  hdeg _ (by simpa [GradedSpace.listDegree, leftPoint, GradedSpace.prod,
    GradedSpace.ofDegrees] using hgh)

/-- The value on a pair is linear in the first vector. -/
def pairLeft (hS : S ∈ formalFunctionals _ ℂ) (g : ℤ) {h : ℤ} (y : V h) : V g →ₗ[ℝ] ℂ where
  toFun x := S [leftPoint B x, leftPoint B y]
  map_add' x x' := hS.1 [] [leftPoint B y] (Sum.inl ⟨g⟩) x x'
  map_smul' c x := hS.2.1 [] [leftPoint B y] (Sum.inl ⟨g⟩) c x

/-- The value on a pair is linear in the second vector. -/
def pairRight (hS : S ∈ formalFunctionals _ ℂ) {g : ℤ} (x : V g) (h : ℤ) : V h →ₗ[ℝ] ℂ where
  toFun y := S [leftPoint B x, leftPoint B y]
  map_add' y y' := hS.1 [leftPoint B x] [] (Sum.inl ⟨h⟩) y y'
  map_smul' c y := hS.2.1 [leftPoint B x] [] (Sum.inl ⟨h⟩) c y

namespace IsAdapted

variable {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g} {v : GradedBasis V}
  {q : Matrix (Fin m) (Fin m) ℝ}

/-- **The matrix of a nondegenerate form in an adapted basis is invertible.** -/
theorem det_ne_zero (had : IsAdapted b Φ L u e f v) (hħ : ħ ≠ 0)
    (hS : S ∈ formalFunctionals _ ℂ) (hdeg : HasDegree 0 S)
    (hQS : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ))
    (hQ : ∀ g, ∀ x ∈ L g, (∀ h, ∀ w ∈ L h, Q g h x w = 0) → x = 0)
    (hq : ∀ r s, q r s = Q (e r).1 (e s).1 (e r).2 (e s).2) : q.det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hc, hcq⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hne : (Complex.I / ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  set x : ∀ k, V k := fun k => ∑ r, c r • componentMap k (e r).1 (e r).2
  have hx : ∀ k, x k ∈ L k := fun k => Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ <| by
    have key : ∀ (p : Σ g, V g), p.2 ∈ L p.1 → componentMap k p.1 p.2 ∈ L k := fun p hp => by
      obtain ⟨g, z⟩ := p
      by_cases hg : g = k
      · subst hg
        simpa using hp
      · simp [componentMap, hg]
    exact key _ (had.mem r)
  have hzero : ∀ k s, S [leftPoint B (x k), leftPoint B (e s).2] = 0 := fun k s => by
    show pairLeft hS k (e s).2 (x k) = 0
    have hterm : ∀ r, pairLeft hS k (e s).2 (componentMap k (e r).1 (e r).2) =
        if (e r).1 = k then Complex.I / ħ * (q r s : ℂ) else 0 := fun r => by
      have key : ∀ (p : Σ g, V g), pairLeft hS k (e s).2 (componentMap k p.1 p.2) =
          if p.1 = k then S [leftPoint B p.2, leftPoint B (e s).2] else 0 := fun p => by
        obtain ⟨g, z⟩ := p
        by_cases hg : g = k
        · subst hg
          rw [componentMap_self, if_pos rfl]
          rfl
        · simp [componentMap, hg]
      rw [key, hq, ← hQS _ _ _ (had.mem r) _ (had.mem s)]
    simp only [x, map_sum, map_smul, hterm]
    by_cases hk : k + (e s).1 = 0
    · have hsum : (∑ r, c r * q r s) = 0 := congrFun hcq s
      rw [Finset.sum_congr rfl (g := fun r => Complex.I / ħ * ((c r * q r s : ℝ) : ℂ))
        fun r _ => ?_, ← Finset.mul_sum, ← Complex.ofReal_sum, hsum]
      · simp
      · split_ifs with hr
        · rw [Complex.real_smul]
          push_cast
          ring
        · rw [smul_zero, hq, Complex.ofReal_mul]
          have := hQS _ _ _ (had.mem r) _ (had.mem s)
          rw [apply_pair_of_hasDegree hdeg _ _ (by omega)] at this
          linear_combination (c r : ℂ) * this
    · refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hr
      · have := hQS _ _ _ (had.mem r) _ (had.mem s)
        rw [apply_pair_of_hasDegree hdeg _ _ (by omega), ← hq] at this
        rw [← this, smul_zero]
      · rw [smul_zero]
  refine hc (funext fun t => ?_)
  have hx0 : x (e t).1 = 0 := hQ _ _ (hx _) fun h w hw => by
    have hw0 : S [leftPoint B (x (e t).1), leftPoint B w] = 0 := by
      show pairRight hS (x (e t).1) h w = 0
      rw [had.linear_expansion (fun h => pairRight hS (x (e t).1) h) hw]
      exact Finset.sum_eq_zero fun s _ => by
        rw [show pairRight hS (x (e t).1) (e s).1 (e s).2 = 0 from hzero _ s, smul_zero]
    rw [hQS _ _ _ (hx _) _ hw] at hw0
    exact Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 hw0).resolve_left hne)
  have hval : b (e t).1 (f t).1 (x (e t).1) (f t).2 = c t := by
    have key : ∀ p : Σ g, V g, b (e t).1 (f t).1 (componentMap (e t).1 p.1 p.2) (f t).2 =
        if p.1 = (e t).1 then b p.1 (f t).1 p.2 (f t).2 else 0 := fun p => by
      split_ifs with hp
      · exact pairing_componentMap p hp (f t).2
      · simp [componentMap, hp]
    simp only [x, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, key, smul_eq_mul]
    rw [Finset.sum_eq_single t (fun r _ hr => by simp [had.dual, hr]) (by simp)]
    simp [had.dual]
  simpa [hx0] using hval.symm

/-- **The data of the fibre integral of an exponential in an adapted basis**, with its value. -/
theorem exists_cofactor (had : IsAdapted b Φ L u e f v) (hħ : ħ ≠ 0)
    (hS : S ∈ formalFunctionals _ ℂ) (hdeg : HasDegree 0 S) (h2 : ∀ l, l.length ≠ 2 → S l = 0)
    (hQS : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ))
    (hq : ∀ r s, q r s = Q (e r).1 (e s).1 (e r).2 (e s).2) (hdet : q.det ≠ 0) (c : ℂ) :
    ∃ g ∈ formalFunctionals (((GradedSpace.ofDegrees V₀).prod B).prod
        (lineSpace fun r => (e r).1)) ℂ,
      comap (fibreInclusion Φ e) (c • exp S) =
        mul (exp (lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _)) g ∧
      (∀ l, Summable (wickTerm (fun r => (e r).1) q ħ _ g l)) ∧
      gaussianExpectation (fun r => (e r).1) q ħ _ g =
        c • exp fun l : List ((GradedSpace.ofDegrees V₀).prod B).Point =>
          let f := comap (fibreInclusion Φ e) S -
            lineQuadratic (fun r => (e r).1) q (Complex.I / ħ) _
          (f + (Complex.I * ħ / 2) • sourceSquare q f) (l.map (parameterPoint _ _)) := by
  have hne : (Complex.I / ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  have hSe : ∀ r s, S [leftPoint B (e r).2, leftPoint B (e s).2] =
      Complex.I / ħ * (q r s : ℂ) := fun r s => by
    rw [hq, hQS _ _ _ (had.mem r) _ (had.mem s)]
  refine exists_cofactor_exp Φ e ħ hS (fun a => ?_) h2 hSe hdet (fun r s hrs => ?_)
    (fun r s => ?_) c
  · rw [twist_of_hasDegree hdeg, koszulSign, mul_zero]
    simp
  · by_contra hodd
    have := hSe r s
    rw [apply_pair_of_hasDegree hdeg _ _ fun h0 => hodd (by simp [h0])] at this
    exact hrs (Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hne))
  · have h : S [leftPoint B (e r).2, leftPoint B (e s).2] =
        koszulSign ℂ (e r).1 (e s).1 * S [leftPoint B (e s).2, leftPoint B (e r).2] :=
      hS.2.2 [] [] _ _
    rw [hSe, hSe, show koszulSign ℂ (e r).1 (e s).1 =
      ((koszulSign ℝ (e r).1 (e s).1 : ℝ) : ℂ) by simp [koszulSign], mul_left_comm,
      ← Complex.ofReal_mul] at h
    exact Complex.ofReal_injective (mul_left_cancel₀ hne h)

end IsAdapted

/-- **The fibre integral of an exponential of a quadratic functional exists.** -/
theorem exists_isPushforward_exp (hb : IsOddSymplectic b)
    {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ} (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) (hħ : ħ ≠ 0)
    (hS : S ∈ formalFunctionals _ ℂ) (hdeg : HasDegree 0 S) (h2 : ∀ l, l.length ≠ 2 → S l = 0)
    (hQS : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ))
    (hQ : ∀ g, ∀ x ∈ L g, (∀ h, ∀ w ∈ L h, Q g h x w = 0) → x = 0) (hQe : IsEvenForm Q)
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    (hΨd : IsHalfDensity Ψ) (T : GradedBasis V → ℂ) (hΨ : ∀ v, Ψ v = T v • exp S) :
    ∃ Ψ₀, IsPushforward b Φ L Q ħ Ψ Ψ₀ := by
  choose m e f v hv using fun u => hb.exists_adapted_basis hb₀ hΦ hL u
  have hdet := fun u => (hv u).det_ne_zero hħ hS hdeg hQS hQ (q := fun r s =>
    Q (e u r).1 (e u s).1 (e u r).2 (e u s).2) fun _ _ => rfl
  choose g hg hcomap hfin _ using fun u => (hv u).exists_cofactor hħ hS hdeg h2 hQS
    (q := fun r s => Q (e u r).1 (e u s).1 (e u r).2 (e u s).2) (fun _ _ => rfl) (hdet u)
    (T (v u))
  refine ⟨fun u => gaussianNormalisation (fun r => (e u r).1)
      (fun r s => Q (e u r).1 (e u s).1 (e u r).2 (e u s).2) ħ •
      gaussianExpectation (fun r => (e u r).1)
        (fun r s => Q (e u r).1 (e u s).1 (e u r).2 (e u s).2) ħ _ (g u),
    hb, hb₀.pullback hΦ, hL, hQe, hΨd, fun v => hΨ v ▸ Submodule.smul_mem _ _ (exp_mem hS),
    fun u => ⟨m u, e u, f u, v u, g u, (hv u).mem, (hv u).span_eq, (hv u).orth, (hv u).dual,
      (hv u).range_iff, hdet u, hg u, ?_, hfin u, rfl⟩⟩
  rw [hΨ]
  exact hcomap u

end BVBFV
