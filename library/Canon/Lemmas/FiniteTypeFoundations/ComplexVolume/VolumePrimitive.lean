/-
A primitive of the difference of the imaginary Chern–Simons density and the volume.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.MovedPoint
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PrimitiveAlgebra

/-!
# A primitive of the imaginary part of the density minus the volume

For a smooth map `g` to `SL(2, ℂ)` the 1-forms `ζ`, `ω`, `s`, `e` are built from `g⁻¹ dg` and
from the point `g(p)⁻¹ p`. A sum of seven of their wedges has as exterior derivative the imaginary
part of the density of `-1/6 tr ((g⁻¹ dg)³)` minus the form `(i/2) ζ ∧ ζ̄ ∧ ω`.

## Main definitions and results

* `FiniteTypeFoundations.primitiveLeft`, `primitiveRight`: the factors of the wedges.
* `FiniteTypeFoundations.divergence_primitive`: the exterior derivative.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace ComplexConjugate
open scoped MatrixGroups ContDiff

namespace FiniteTypeFoundations

/-- The conjugate of the components. -/
def conjVec (v : Fin 3 → ℂ) : Fin 3 → ℂ := fun i => conj (v i)

/-- Conjugates of sums. -/
@[simp] theorem conjVec_add (v w : Fin 3 → ℂ) : conjVec (v + w) = conjVec v + conjVec w :=
  funext fun _ => map_add _ _ _

/-- Conjugates of differences. -/
@[simp] theorem conjVec_sub (v w : Fin 3 → ℂ) : conjVec (v - w) = conjVec v - conjVec w :=
  funext fun _ => map_sub _ _ _

/-- Conjugates of negatives. -/
@[simp] theorem conjVec_neg (v : Fin 3 → ℂ) : conjVec (-v) = -conjVec v :=
  funext fun _ => map_neg _ _

/-- Conjugates of multiples. -/
@[simp] theorem conjVec_smul (a : ℂ) (v : Fin 3 → ℂ) : conjVec (a • v) = conj a • conjVec v :=
  funext fun _ => map_mul _ _ _

/-- Conjugating twice. -/
@[simp] theorem conjVec_conjVec (v : Fin 3 → ℂ) : conjVec (conjVec v) = v :=
  funext fun _ => Complex.conj_conj _

/-- Conjugates of wedges. -/
@[simp] theorem conjVec_cross (v w : Fin 3 → ℂ) :
    conjVec (v ⨯₃ w) = conjVec v ⨯₃ conjVec w := by
  funext i
  fin_cases i <;> simp [conjVec, cross_apply]

/-- Conjugates of dot products. -/
theorem conj_dotProduct (v w : Fin 3 → ℂ) : conj (v ⬝ᵥ w) = conjVec v ⬝ᵥ conjVec w := by
  simp [conjVec, dotProduct, map_sum]

/-- Wedges of differentiable forms are differentiable. -/
theorem differentiableAt_cross {α β : ℂ × ℝ → Fin 3 → ℂ} {x : ℂ × ℝ}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    DifferentiableAt ℝ (fun y => α y ⨯₃ β y) x := by
  have a := differentiableAt_pi.1 hα
  have b := differentiableAt_pi.1 hβ
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i <;> simp only [cross_apply] <;>
    exact ((a _).fun_mul (b _)).fun_sub ((a _).fun_mul (b _))

/-- The exterior derivative of the conjugate of a form. -/
theorem curl_conjVec {α : ℂ × ℝ → Fin 3 → ℂ} {x : ℂ × ℝ} (hα : DifferentiableAt ℝ α x) :
    curl (fun y => conjVec (α y)) x = conjVec (curl α x) := curl_conj hα

/-- The conjugate of a differentiable form is differentiable. -/
theorem differentiableAt_conjVec {α : ℂ × ℝ → Fin 3 → ℂ} {x : ℂ × ℝ}
    (hα : DifferentiableAt ℝ α x) : DifferentiableAt ℝ (fun y => conjVec (α y)) x :=
  differentiableAt_pi.2 fun i =>
    Complex.conjCLE.differentiableAt.comp x (differentiableAt_pi.1 hα i)

/-- Two is real. -/
theorem conj_two : conj (2 : ℂ) = 2 := map_ofNat _ 2

/-- Smooth maps are twice differentiable. -/
theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

variable (g : UpperHalfSpace → SL(2, ℂ))

/-- The form `ζ`: the differential of the moved point, covariant, over its height. -/
def zetaForm (x : ℂ × ℝ) : Fin 3 → ℂ :=
  (movedHeightC g x)⁻¹ • (gradient (movedZ g) x + mcForm g 0 1 x +
    (2 * movedZ g x) • mcForm g 0 0 x - movedZ g x ^ 2 • mcForm g 1 0 x +
      movedHeightC g x ^ 2 • conjVec (mcForm g 1 0 x))

/-- The form `s = a - z c`. -/
def diagForm (x : ℂ × ℝ) : Fin 3 → ℂ := mcForm g 0 0 x - movedZ g x • mcForm g 1 0 x

/-- The form `ω`: the covariant differential of the height over the height. -/
def omegaForm (x : ℂ × ℝ) : Fin 3 → ℂ :=
  (movedHeightC g x)⁻¹ • gradient (movedHeightC g) x + diagForm g x + conjVec (diagForm g x)

/-- The form `e = t c`. -/
def lowerForm (x : ℂ × ℝ) : Fin 3 → ℂ := movedHeightC g x • mcForm g 1 0 x

/-- The left factors of the wedges of the primitive. -/
def primitiveLeft : Fin 7 → ℂ × ℝ → Fin 3 → ℂ :=
  ![fun x => (Complex.I / 4) • zetaForm g x,
    fun x => (-(Complex.I / 4)) • omegaForm g x,
    fun x => (Complex.I / 2 * (1 - movedLogHeight g x)) • lowerForm g x,
    fun x => (Complex.I / 4) • mcForm g 1 0 x,
    fun x => (-(Complex.I / 4)) • conjVec (mcForm g 1 0 x),
    fun x => (Complex.I / 4 * movedLogHeight g x) • lowerForm g x,
    fun x => (-(Complex.I / 4) * movedLogHeight g x) • conjVec (lowerForm g x)]

/-- The right factors of the wedges of the primitive. -/
def primitiveRight : Fin 7 → ℂ × ℝ → Fin 3 → ℂ :=
  ![fun x => conjVec (zetaForm g x),
    fun x => diagForm g x - conjVec (diagForm g x),
    fun x => conjVec (lowerForm g x),
    gradient (movedZ g),
    fun x => conjVec (gradient (movedZ g) x),
    zetaForm g,
    fun x => conjVec (zetaForm g x)]

variable {g} {x : ℂ × ℝ}

/-- The entries of `g⁻¹ dg` are smooth. -/
theorem contDiffAt_mcForm {m m' : WithTop ℕ∞} (hm : m + 1 ≤ m') (hx : 0 < x.2) {n : ℕ}
    {f : UpperHalfSpace → SL(n, ℂ)} (hf : ContDiffOn ℝ m' (matrixEntries f) {x | 0 < x.2})
    (i j : Fin n) :
    ContDiffAt ℝ m (mcForm f i j) x := by
  have hU := isOpen_halfSpace.mem_nhds (show 0 < x.2 from hx)
  refine ContDiffAt.sum fun k _ => ContDiffAt.smul (contDiffAt_pi.1 (contDiffAt_pi.1
    (((contDiffOn_matrixEntries_inv hf).contDiffAt hU).of_le (le_self_add.trans hm)) i) k) ?_
  exact contDiffAt_pi.2 fun a => ((contDiffAt_pi.1 (contDiffAt_pi.1 (hf.contDiffAt hU) k)
    j).fderiv_right hm).clm_apply contDiffAt_const

section Smooth

variable {m m' : WithTop ℕ∞} (hg : ContDiffOn ℝ m' (matrixEntries g) {x | 0 < x.2})
  (hm : m + 1 ≤ m') (hx : 0 < x.2)
include hg hm hx

/-- The differential of the moved point is smooth. -/
theorem contDiffAt_gradient_movedZ : ContDiffAt ℝ m (gradient (movedZ g)) x :=
  contDiffAt_pi.2 fun _ => ((contDiffAt_movedZ hg hx).fderiv_right hm).clm_apply contDiffAt_const

/-- The differential of the height is smooth. -/
theorem contDiffAt_gradient_movedHeightC : ContDiffAt ℝ m (gradient (movedHeightC g)) x :=
  contDiffAt_pi.2 fun _ =>
    ((contDiffAt_movedHeightC hg hx).fderiv_right hm).clm_apply contDiffAt_const

/-- The forms `s`, `e`, `ω`, `ζ` are smooth. -/
theorem contDiffAt_frameForms :
    ContDiffAt ℝ m (diagForm g) x ∧ ContDiffAt ℝ m (lowerForm g) x ∧
      ContDiffAt ℝ m (omegaForm g) x ∧ ContDiffAt ℝ m (zetaForm g) x := by
  have hmc := contDiffAt_mcForm hm hx hg
  have hc : ∀ {α : ℂ × ℝ → Fin 3 → ℂ}, ContDiffAt ℝ m α x →
      ContDiffAt ℝ m (fun y => conjVec (α y)) x := fun hα => contDiffAt_pi.2 fun i =>
    Complex.conjCLE.contDiff.contDiffAt.comp x (contDiffAt_pi.1 hα i)
  have hle : m ≤ m' := le_self_add.trans hm
  have hZ := (contDiffAt_movedZ hg hx).of_le hle
  have hT := (contDiffAt_movedHeightC hg hx).of_le hle
  have hTi := hT.inv (movedHeightC_ne_zero g x)
  have hs : ContDiffAt ℝ m (diagForm g) x := (hmc 0 0).sub (hZ.smul (hmc 1 0))
  exact ⟨hs, hT.smul (hmc 1 0),
    ((hTi.smul (contDiffAt_gradient_movedHeightC hg hm hx)).add hs).add (hc hs),
    hTi.smul ((((contDiffAt_gradient_movedZ hg hm hx).add (hmc 0 1)).add
      ((contDiffAt_const.mul hZ).smul (hmc 0 0))).sub ((hZ.pow 2).smul (hmc 1 0)) |>.add
        ((hT.pow 2).smul (hc (hmc 1 0))))⟩

/-- The factors of the primitive are smooth. -/
theorem contDiffAt_primitive (k : Fin 7) :
    ContDiffAt ℝ m (primitiveLeft g k) x ∧ ContDiffAt ℝ m (primitiveRight g k) x := by
  have hc : ∀ {α : ℂ × ℝ → Fin 3 → ℂ}, ContDiffAt ℝ m α x →
      ContDiffAt ℝ m (fun y => conjVec (α y)) x := fun hα => contDiffAt_pi.2 fun i =>
    Complex.conjCLE.contDiff.contDiffAt.comp x (contDiffAt_pi.1 hα i)
  obtain ⟨hs, he, hω, hζ⟩ := contDiffAt_frameForms hg hm hx
  have hmc := contDiffAt_mcForm hm hx hg 1 0
  have hL := (contDiffAt_movedLogHeight hg hx).of_le (le_self_add.trans hm)
  have hz := contDiffAt_gradient_movedZ hg hm hx
  fin_cases k
  exacts [⟨hζ.const_smul _, hc hζ⟩, ⟨hω.const_smul _, hs.sub (hc hs)⟩,
    ⟨(contDiffAt_const.mul (contDiffAt_const.sub hL)).smul he, hc he⟩,
    ⟨hmc.const_smul _, hz⟩, ⟨(hc hmc).const_smul _, hc hz⟩,
    ⟨(contDiffAt_const.mul hL).smul he, hζ⟩, ⟨(contDiffAt_const.mul hL).smul (hc he), hc hζ⟩]

end Smooth

/-- The exterior derivative of a constant multiple. -/
theorem curl_const_smul (c : ℂ) {α : ℂ × ℝ → Fin 3 → ℂ} (hα : DifferentiableAt ℝ α x) :
    curl (fun y => c • α y) x = c • curl α x := by
  rw [curl_smul (differentiableAt_const c) hα, gradient_const]
  simp

/-- The gradient of a constant multiple. -/
theorem gradient_const_mul (c : ℂ) {u : ℂ × ℝ → ℂ} (hu : DifferentiableAt ℝ u x) :
    gradient (fun y => c * u y) x = c • gradient u x := by
  rw [gradient_mul (differentiableAt_const c) hu, gradient_const]
  simp

/-- The gradient of a square. -/
theorem gradient_sq {u : ℂ × ℝ → ℂ} (hu : DifferentiableAt ℝ u x) :
    gradient (fun y => u y ^ 2) x = (2 * u x) • gradient u x := by
  simp only [pow_two]
  rw [gradient_mul hu hu, ← add_smul, ← two_mul]

variable (hg : ContDiffOn ℝ ∞ (matrixEntries g) {x | 0 < x.2}) (hx : 0 < x.2)
include hg hx

/-- **The structure equations of the frame forms.** -/
theorem curl_frameForms :
    curl (zetaForm g) x = -(omegaForm g x ⨯₃ zetaForm g x) +
        (conjVec (diagForm g x) - diagForm g x) ⨯₃ zetaForm g x -
          (2 : ℂ) • (conjVec (lowerForm g x) ⨯₃ omegaForm g x) ∧
      curl (diagForm g) x = lowerForm g x ⨯₃ zetaForm g x -
        lowerForm g x ⨯₃ conjVec (lowerForm g x) ∧
      curl (omegaForm g) x = lowerForm g x ⨯₃ zetaForm g x +
        conjVec (lowerForm g x) ⨯₃ conjVec (zetaForm g x) ∧
      curl (lowerForm g) x = omegaForm g x ⨯₃ lowerForm g x +
        (diagForm g x - conjVec (diagForm g x)) ⨯₃ lowerForm g x := by
  have hm : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨ha, hb, hc⟩ := curl_mcForm_two (g := g) hx (hg.of_le two_le_infty)
  have dmc : ∀ i j, DifferentiableAt ℝ (mcForm g i j) x := fun i j =>
    (contDiffAt_mcForm hm hx hg i j).differentiableAt one_ne_zero
  have dZ : DifferentiableAt ℝ (movedZ g) x :=
    (contDiffAt_movedZ hg hx).differentiableAt (by simp)
  have dT : DifferentiableAt ℝ (movedHeightC g) x :=
    (contDiffAt_movedHeightC hg hx).differentiableAt (by simp)
  have dTi : DifferentiableAt ℝ (fun y => (movedHeightC g y)⁻¹) x :=
    dT.inv (movedHeightC_ne_zero g x)
  have dgZ : DifferentiableAt ℝ (gradient (movedZ g)) x :=
    (contDiffAt_gradient_movedZ hg hm hx).differentiableAt one_ne_zero
  have dgT : DifferentiableAt ℝ (gradient (movedHeightC g)) x :=
    (contDiffAt_gradient_movedHeightC hg hm hx).differentiableAt one_ne_zero
  have cZ : curl (gradient (movedZ g)) x = 0 :=
    curl_gradient ((contDiffAt_movedZ hg hx).of_le two_le_infty)
  have cT : curl (gradient (movedHeightC g)) x = 0 :=
    curl_gradient ((contDiffAt_movedHeightC hg hx).of_le two_le_infty)
  have hTr : conj (movedHeightC g x) = movedHeightC g x := Complex.conj_ofReal _
  have ds : DifferentiableAt ℝ (diagForm g) x := (dmc 0 0).fun_sub (dZ.fun_smul (dmc 1 0))
  have hζ' : curl (zetaForm g) x = -(omegaForm g x ⨯₃ zetaForm g x) +
      (conjVec (diagForm g x) - diagForm g x) ⨯₃ zetaForm g x -
        (2 : ℂ) • (conjVec (lowerForm g x) ⨯₃ omegaForm g x) := by
    refine Eq.trans ?_ (curl_zeta_eq (mcForm g 0 0 x) (mcForm g 0 1 x) (mcForm g 1 0 x)
      (gradient (movedZ g) x) (conjVec (mcForm g 0 0 x)) (conjVec (mcForm g 1 0 x))
      (gradient (movedHeightC g) x) (zetaForm g x) (omegaForm g x) (diagForm g x)
      (conjVec (diagForm g x)) (conjVec (lowerForm g x)) (movedZ g x) (conj (movedZ g x))
      (movedHeightC g x) (movedHeightC_ne_zero g x) rfl (by simp [omegaForm, diagForm]) rfl
      (by simp [diagForm]) (by simp [lowerForm, hTr]))
    have n1 := dgZ.fun_add (dmc 0 1)
    have n2 := n1.fun_add ((dZ.const_mul (2 : ℂ)).fun_smul (dmc 0 0))
    have n3 := n2.fun_sub ((dZ.fun_pow 2).fun_smul (dmc 1 0))
    have n4 := (dT.fun_pow 2).fun_smul (differentiableAt_conjVec (dmc 1 0))
    unfold zetaForm
    rw [curl_smul dTi (n3.fun_add n4), gradient_inv dT (movedHeightC_ne_zero g x), neg_smul,
      curl_add n3 n4, curl_sub n2 ((dZ.fun_pow 2).fun_smul (dmc 1 0)),
      curl_add n1 ((dZ.const_mul (2 : ℂ)).fun_smul (dmc 0 0)), curl_add dgZ (dmc 0 1),
      curl_smul (dZ.const_mul (2 : ℂ)) (dmc 0 0), curl_smul (dZ.fun_pow 2) (dmc 1 0),
      curl_smul (dT.fun_pow 2) (differentiableAt_conjVec (dmc 1 0)), gradient_const_mul 2 dZ,
      gradient_sq dZ, gradient_sq dT, curl_conjVec (dmc 1 0), cZ, zero_add, ha, hb, hc]
    simp [conj_two]
  have hs' : curl (diagForm g) x = lowerForm g x ⨯₃ zetaForm g x -
      lowerForm g x ⨯₃ conjVec (lowerForm g x) := by
    refine Eq.trans ?_ (curl_diag_eq (mcForm g 0 0 x) (mcForm g 0 1 x) (mcForm g 1 0 x)
      (gradient (movedZ g) x) (conjVec (mcForm g 1 0 x)) (zetaForm g x) (lowerForm g x)
      (conjVec (lowerForm g x)) (movedZ g x) (movedHeightC g x) (movedHeightC_ne_zero g x) rfl rfl
      (by simp [lowerForm, hTr]))
    unfold diagForm
    rw [curl_sub (dmc 0 0) (dZ.fun_smul (dmc 1 0)), curl_smul dZ (dmc 1 0), ha, hc]
  refine ⟨hζ', hs', ?_, ?_⟩
  · unfold omegaForm
    rw [curl_add ((dTi.fun_smul dgT).fun_add ds) (differentiableAt_conjVec ds),
      curl_add (dTi.fun_smul dgT) ds, curl_smul dTi dgT, gradient_inv dT (movedHeightC_ne_zero g x),
      cT, curl_conjVec ds, hs']
    simp only [smul_zero, add_zero, LinearMap.map_neg₂, LinearMap.map_smul₂, cross_self, neg_zero,
      zero_add, conjVec_sub, conjVec_cross, conjVec_conjVec]
    rw [← cross_anticomm (lowerForm g x) (conjVec (lowerForm g x))]
    abel
  · refine Eq.trans ?_ (curl_height_eq (mcForm g 0 0 x) (mcForm g 1 0 x)
      (conjVec (mcForm g 0 0 x)) (conjVec (mcForm g 1 0 x)) (gradient (movedHeightC g) x)
      (omegaForm g x) (diagForm g x) (conjVec (diagForm g x)) (lowerForm g x) (movedZ g x)
      (conj (movedZ g x)) (movedHeightC g x) (movedHeightC_ne_zero g x)
      (by simp [omegaForm, diagForm]) rfl (by simp [diagForm]) rfl)
    unfold lowerForm
    rw [curl_smul dT (dmc 1 0), hc]

/-- The exterior derivative of the primitive in terms of those of the frame forms. -/
theorem divergence_primitive_eq_frame :
    divergence (fun y => ∑ k, primitiveLeft g k y ⨯₃ primitiveRight g k y) x =
      Complex.I / 4 * ((curl (zetaForm g) x ⬝ᵥ conjVec (zetaForm g x) -
          zetaForm g x ⬝ᵥ conjVec (curl (zetaForm g) x)) -
        (curl (omegaForm g) x ⬝ᵥ (diagForm g x - conjVec (diagForm g x)) -
          omegaForm g x ⬝ᵥ (curl (diagForm g) x - conjVec (curl (diagForm g) x))) +
        (-2 * (movedHeightC g x)⁻¹ *
            (gradient (movedHeightC g) x ⬝ᵥ (lowerForm g x ⨯₃ conjVec (lowerForm g x))) +
          2 * (1 - movedLogHeight g x) * (curl (lowerForm g) x ⬝ᵥ conjVec (lowerForm g x) -
            lowerForm g x ⬝ᵥ conjVec (curl (lowerForm g) x))) +
        (-(2 : ℂ) * (mcForm g 1 0 x ⨯₃ mcForm g 0 0 x) ⬝ᵥ gradient (movedZ g) x -
          (-(2 : ℂ) * (conjVec (mcForm g 1 0 x) ⨯₃ conjVec (mcForm g 0 0 x)) ⬝ᵥ
            conjVec (gradient (movedZ g) x))) +
        ((movedHeightC g x)⁻¹ * (gradient (movedHeightC g) x ⬝ᵥ (lowerForm g x ⨯₃ zetaForm g x -
            conjVec (lowerForm g x) ⨯₃ conjVec (zetaForm g x))) +
          movedLogHeight g x *
            ((curl (lowerForm g) x ⬝ᵥ zetaForm g x - lowerForm g x ⬝ᵥ curl (zetaForm g) x) -
              (conjVec (curl (lowerForm g) x) ⬝ᵥ conjVec (zetaForm g x) -
                conjVec (lowerForm g x) ⬝ᵥ conjVec (curl (zetaForm g) x))))) := by
  have hm : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top
  have hkd : ∀ k, DifferentiableAt ℝ (primitiveLeft g k) x ∧
      DifferentiableAt ℝ (primitiveRight g k) x := fun k =>
    ⟨(contDiffAt_primitive hg hm hx k).1.differentiableAt one_ne_zero,
      (contDiffAt_primitive hg hm hx k).2.differentiableAt one_ne_zero⟩
  have hcd : ∀ k, DifferentiableAt ℝ
      (fun y => primitiveLeft g k y ⨯₃ primitiveRight g k y) x := fun k =>
    differentiableAt_cross (hkd k).1 (hkd k).2
  obtain ⟨hs, he, hω, hζ⟩ := contDiffAt_frameForms hg hm hx
  have ds := hs.differentiableAt one_ne_zero
  have de := he.differentiableAt one_ne_zero
  have dω := hω.differentiableAt one_ne_zero
  have dζ := hζ.differentiableAt one_ne_zero
  have dc : DifferentiableAt ℝ (mcForm g 1 0) x :=
    (contDiffAt_mcForm hm hx hg 1 0).differentiableAt one_ne_zero
  have dgZ : DifferentiableAt ℝ (gradient (movedZ g)) x :=
    (contDiffAt_gradient_movedZ hg hm hx).differentiableAt one_ne_zero
  have cZ : curl (gradient (movedZ g)) x = 0 :=
    curl_gradient ((contDiffAt_movedZ hg hx).of_le two_le_infty)
  have dTr : DifferentiableAt ℝ (movedHeight g) x :=
    (contDiffAt_movedHeight hg hx).differentiableAt (by simp)
  have dL : DifferentiableAt ℝ (movedLogHeight g) x :=
    (contDiffAt_movedLogHeight hg hx).differentiableAt (by simp)
  obtain ⟨-, -, cc⟩ := curl_mcForm_two (g := g) hx (hg.of_le two_le_infty)
  rw [divergence_sum _ fun k _ => hcd k]
  simp only [Fin.sum_univ_seven]
  rw [divergence_cross (hkd 0).1 (hkd 0).2, divergence_cross (hkd 1).1 (hkd 1).2,
    divergence_cross (hkd 2).1 (hkd 2).2, divergence_cross (hkd 3).1 (hkd 3).2,
    divergence_cross (hkd 4).1 (hkd 4).2, divergence_cross (hkd 5).1 (hkd 5).2,
    divergence_cross (hkd 6).1 (hkd 6).2]
  simp only [primitiveLeft, primitiveRight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [curl_const_smul _ dζ, curl_conjVec dζ, curl_const_smul _ dω,
    curl_sub ds (differentiableAt_conjVec ds), curl_conjVec ds,
    curl_smul ((dL.const_sub (1 : ℂ)).const_mul (Complex.I / 2)) de, curl_conjVec de,
    curl_const_smul _ dc, cZ, curl_const_smul _ (differentiableAt_conjVec dc), curl_conjVec dc,
    curl_conjVec dgZ, cZ, curl_smul (dL.const_mul (Complex.I / 4)) de,
    curl_smul (dL.const_mul (-(Complex.I / 4))) (differentiableAt_conjVec de), curl_conjVec de,
    gradient_const_mul _ (dL.const_sub (1 : ℂ)), gradient_sub (differentiableAt_const _) dL,
    gradient_const, gradient_const_mul _ dL, gradient_const_mul _ dL,
    gradient_movedLogHeight dTr, cc, conjVec_smul, conjVec_cross, map_neg, conj_two,
    show conjVec (0 : Fin 3 → ℂ) = 0 from funext fun _ => map_zero _]
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **The exterior derivative of the primitive.** -/
theorem divergence_primitive :
    divergence (fun y => ∑ k, primitiveLeft g k y ⨯₃ primitiveRight g k y) x =
      Complex.I / 2 * (conj (cubicDensity g x) - cubicDensity g x) -
        Complex.I / 2 * (zetaForm g x ⬝ᵥ (conjVec (zetaForm g x) ⨯₃ omegaForm g x)) := by
  obtain ⟨cζ, cs, cω, ce⟩ := curl_frameForms hg hx
  have dgr : conjVec (gradient (movedHeightC g) x) = gradient (movedHeightC g) x :=
    funext fun i => conj_gradient_movedHeightC
      ((contDiffAt_movedHeight hg hx).differentiableAt (by simp)) i
  have hTr : conj (movedHeightC g x) = movedHeightC g x := Complex.conj_ofReal _
  have key := primitive_identity (mcForm g 0 0 x) (mcForm g 0 1 x) (mcForm g 1 0 x)
    (gradient (movedZ g) x) (conjVec (mcForm g 0 0 x)) (conjVec (mcForm g 0 1 x))
    (conjVec (mcForm g 1 0 x)) (conjVec (gradient (movedZ g) x)) (gradient (movedHeightC g) x)
    (zetaForm g x) (conjVec (zetaForm g x)) (omegaForm g x) (diagForm g x)
    (conjVec (diagForm g x)) (lowerForm g x) (conjVec (lowerForm g x)) (curl (zetaForm g) x)
    (conjVec (curl (zetaForm g) x)) (curl (omegaForm g) x) (curl (diagForm g) x)
    (conjVec (curl (diagForm g) x)) (curl (lowerForm g) x) (conjVec (curl (lowerForm g) x))
    (movedZ g x) (conj (movedZ g x)) (movedHeightC g x) (movedLogHeight g x)
    (movedHeightC_ne_zero g x) rfl (by simp [zetaForm, hTr, conj_two])
    (by simp [omegaForm, diagForm]) rfl (by simp [diagForm]) rfl (by simp [lowerForm, hTr])
    cζ (by rw [cζ]; simp [omegaForm, dgr, hTr, conj_two, add_comm, add_left_comm])
    cs (by rw [cs]; simp) cω ce
    (by rw [ce]; simp [omegaForm, dgr, hTr, add_comm, add_left_comm])
  rw [divergence_primitive_eq_frame hg hx, key, cubicDensity_two hx ((hg.differentiableOn
    (by simp)).differentiableAt (isOpen_halfSpace.mem_nhds hx)), map_neg, conj_dotProduct,
    conjVec_cross]
  ring

end FiniteTypeFoundations

end
