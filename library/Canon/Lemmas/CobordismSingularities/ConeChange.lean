import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.CobordismSingularities.ConeCurve
import Canon.Lemmas.CobordismSingularities.PlaneChange

/-!
# A change of the time near a singular stratum

Near a singular stratum the time of a bordism is changed in two steps: it is stretched from `1 / 2`
on, and then it rises with the radial coordinate, so that only points with radial coordinates less
than `1` keep times less than `1`.

## Main definitions

* `CobordismSingularities.outerRise`: the rise of the time over the radial coordinate.
* `CobordismSingularities.coneChange C w`: the old radial coordinate and time, where the steps have
  been made in the proportions `w`.
* `CobordismSingularities.coneWeight s`: the proportions at the parameter `s` of a path.

## Main results

* `CobordismSingularities.isPlaneChange_coneChange`: the change is regular.
* `CobordismSingularities.exists_planeGraph_coneChange`: the vectors at the new points.
-/

open Bundle Function HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

/-- An even smooth function that is zero up to `1 / 2`, grows from there on and is at least one from
`1` on. -/
def outerRise (x : ℝ) : ℝ := coneRise (2 * x) ^ 2

/-- The old values of a radial coordinate and a time before the two steps.  The time is stretched
from `1 / 2` by the factor `1 + w 0 * C`, and it rises by `w 1` times the outer rise. -/
def coneChange (C : ℝ) (w : Fin 2 → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, 1 / 2 + (p.2 - 1 / 2 - w 1 * outerRise p.1) / (1 + w 0 * C))

/-- The proportions of the two steps at a parameter: they are made one after the other. -/
def coneWeight (s : Fin 2 → ℝ) (i : Fin 2) : ℝ := Real.smoothTransition (2 * s 1 - (i : ℕ))

section Functions

/-- The outer rise is smooth. -/
theorem contDiff_outerRise : ContDiff ℝ ∞ outerRise :=
  (contDiff_coneRise.comp (contDiff_const.mul contDiff_id)).pow 2

/-- The outer rise is even. -/
theorem outerRise_neg (x : ℝ) : outerRise (-x) = outerRise x := by
  rw [outerRise, mul_neg, coneRise_neg, neg_sq, outerRise]

/-- The outer rise is not negative. -/
theorem outerRise_nonneg (x : ℝ) : 0 ≤ outerRise x := sq_nonneg _

/-- The outer rise vanishes up to `1 / 2`. -/
theorem outerRise_eq_zero {x : ℝ} (h : |x| ≤ 1 / 2) : outerRise x = 0 := by
  rw [outerRise, coneRise_eq_zero (by rw [abs_mul, abs_two]; linarith), zero_pow two_ne_zero]

/-- The outer rise is at least one from `1` on. -/
theorem one_le_outerRise {x : ℝ} (h : 1 ≤ x) : 1 ≤ outerRise x := by
  rw [outerRise, coneRise_of_le (by linarith)]
  nlinarith

/-- The outer rise grows from `1 / 2` on. -/
theorem deriv_outerRise_pos {x : ℝ} (h : 1 / 2 < x) : 0 < deriv outerRise x := by
  have h₁ : HasDerivAt (fun y => coneRise (2 * y)) (deriv coneRise (2 * x) * 2) x :=
    HasDerivAt.comp (h₂ := coneRise) x (contDiff_coneRise.differentiable (by simp) _).hasDerivAt
      (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))
  have h₂ : 0 < coneRise (2 * x) := by
    rw [coneRise_of_neg_one_le (by linarith)]
    exact mul_pos (by linarith) (Real.smoothTransition.pos_of_pos (by linarith))
  have h₃ : 0 < deriv coneRise (2 * x) := deriv_coneRise_pos (by linarith)
  have h₄ : HasDerivAt outerRise _ x := h₁.pow 2
  rw [h₄.deriv]
  positivity

/-- The proportions of the steps are not negative. -/
theorem coneWeight_nonneg (s : Fin 2 → ℝ) (i : Fin 2) : 0 ≤ coneWeight s i :=
  Real.smoothTransition.nonneg _

/-- The proportions of the steps are smooth functions of the parameter. -/
theorem contDiff_coneWeight (i : Fin 2) : ContDiff ℝ ∞ fun s => coneWeight s i :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_apply ℝ ℝ 1)).sub
    contDiff_const)

/-- When the second step has begun, the first one is complete. -/
theorem coneWeight_zero_eq_one {s : Fin 2 → ℝ} (h : coneWeight s 1 ≠ 0) : coneWeight s 0 = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  by_contra h'
  refine h (Real.smoothTransition.zero_of_nonpos ?_)
  simp at h' ⊢
  linarith

variable {C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → Fin 2 → ℝ}

/-- The change of the time is smooth when the proportions of its steps are. -/
theorem contDiff_coneChange (hC : 0 ≤ C) (hw : ∀ i, ContDiff ℝ ∞ fun s => w s i)
    (hw₀ : ∀ s, 0 ≤ w s 0) : ContDiff ℝ ∞
      fun q : ℝ × ℝ × E => coneChange C (w q.2.2) (q.1, q.2.1) := by
  have hw' : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × E => w q.2.2 i := fun i =>
    (hw i).comp (contDiff_snd.comp contDiff_snd)
  exact contDiff_fst.prodMk (contDiff_const.add (((((contDiff_fst.comp contDiff_snd).sub
    contDiff_const).sub ((hw' 1).mul (contDiff_outerRise.comp contDiff_fst)))).div
    (contDiff_const.add ((hw' 0).mul contDiff_const)) fun q =>
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hw₀ _) hC)).ne'))

/-- The derivative of the change of the time for a fixed parameter. -/
theorem fderiv_coneChange (hC : 0 ≤ C) (hw : ∀ i, ContDiff ℝ ∞ fun s => w s i)
    (hw₀ : ∀ s, 0 ≤ w s 0) (x t : ℝ) (s : E) (v u : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × E => coneChange C (w q.2.2) (q.1, q.2.1)) (x, t, s) (v, u, 0) =
      (v, (u - w s 1 * (deriv outerRise x * v)) / (1 + w s 0 * C)) := by
  have hx : HasDerivAt (fun r : ℝ => x + r * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
  have ht : HasDerivAt (fun r : ℝ => t + r * u - 1 / 2) u 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const u).const_add t).sub_const (1 / 2)
  have hr : HasDerivAt (fun r : ℝ => outerRise (x + r * v)) (deriv outerRise x * v) 0 :=
    HasDerivAt.comp (h₂ := outerRise) 0 (by
      simpa using (contDiff_outerRise.differentiable (by simp) x).hasDerivAt) hx
  have h : HasDerivAt (fun r : ℝ => coneChange C (w s) (x + r * v, t + r * u)) _ 0 := hx.prodMk
    (((ht.sub (hr.const_mul (w s 1))).div_const (1 + w s 0 * C)).const_add (1 / 2))
  exact fderiv_apply_eq_of_hasDerivAt_line
    ((contDiff_coneChange hC hw hw₀).differentiable (by simp) (x, t, s)) (by simpa using h)

/-- When the old time is at least `1 / 2` the new time is at least `1 / 2` plus the rise. -/
theorem le_of_half_le_coneChange (hC : 0 ≤ C) {w : Fin 2 → ℝ} (hw : 0 ≤ w 0) {x t : ℝ}
    (h : 1 / 2 ≤ (coneChange C w (x, t)).2) : w 1 * outerRise x ≤ t - 1 / 2 := by
  have h₁ : 0 < 1 + w 0 * C := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hw hC)
  linarith [(le_div_iff₀ h₁).1 ((le_add_iff_nonneg_right (1 / 2 : ℝ)).1 h)]

end Functions

variable {n : ℕ} {K : Fin n → ℕ} {e : Fin n} {C : ℝ}

/-- The change of the time is regular. -/
theorem isPlaneChange_coneChange (hC : 0 ≤ C) {I : ∀ d, IntSimplex (K d) 1}
    (hI : ∀ s, (I e).a 0 s = 0 ∧ (I e).b (Fin.last _) s = 1) :
    IsPlaneChange e (fun q => coneChange C (coneWeight q.2.2) (q.1, q.2.1)) (1 / 2) I I where
  smooth := contDiff_coneChange hC contDiff_coneWeight fun s => coneWeight_nonneg s 0
  symm x t s := by simp only [coneChange, outerRise_neg]
  near_zero := ⟨1 / 2, by norm_num, fun x t s hx => by
    simp only [coneChange]
    rw [outerRise_eq_zero hx.le, outerRise_eq_zero (x := 0) (by norm_num)]⟩
  eq_of_ne _ _ := rfl
  mapsTo x t s _ h₁ h := by
    rw [(hI s).2] at h₁
    rw [(hI s).1, (hI s).2]
    have hw := coneWeight_nonneg s.1
    have h₂ := mul_nonneg (hw 1) (outerRise_nonneg x)
    have h₃ := le_of_half_le_coneChange hC (hw 0) h
    have h₄ : (t - 1 / 2 - coneWeight s.1 1 * outerRise x) / (1 + coneWeight s.1 0 * C) ≤
        t - 1 / 2 :=
      (div_le_self (by linarith) (by linarith [mul_nonneg (hw 0) hC])).trans (by linarith)
    exact ⟨lt_of_lt_of_le (by norm_num) h, lt_of_le_of_lt (add_le_add_right h₄ _) (by linarith)⟩
  bounded := ⟨0, fun x t s _ _ _ => (add_zero _).ge⟩
  nonneg x t s _ _ _ hx := hx
  regular x t s _ _ _ v u hv := by
    have hw := coneWeight_nonneg s.1
    rw [fderiv_coneChange hC contDiff_coneWeight fun s => coneWeight_nonneg s 0] at hv
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 hv
    have h₁ : 0 < 1 + coneWeight s.1 0 * C :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hw 0) hC)
    simpa [h₁.ne'] using h

section Graph

variable {l : ℕ} {F B : Type} {E : B → Type}

/-- The old values of the identity are the new ones. -/
theorem planeGraph_id {c : ℕ} {g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ × ℝ}
    (hg : ∀ q, g q = (q.1, q.2.1)) (z : GraphInf F E n l) : planeGraph c e g z = z := by
  have h : g = (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin (l + 1) → ℝ))).prod
      ((ContinuousLinearMap.fst ℝ ℝ (Fin (l + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin (l + 1) → ℝ)))) := funext hg
  have hd : ∀ q v w, fderiv ℝ g q (v, w, 0) = (v, w) := fun q v w => by
    rw [h, ContinuousLinearMap.fderiv]
    rfl
  refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_)) rfl
  · simp [planeGraph, hg, planePoint]
  · simp [planeGraph, hg, planePoint]
  · simp [planeGraph, hd]
  · simp [planeGraph, hd]

/-- The parameter of the path of changes at a vertex. -/
theorem coneWeight_map (i : Fin 2) (y : ExtSimplex 0) :
    coneWeight (ExtSimplex.map (fun _ : Fin 1 => i) y).1 = fun _ => ((i : ℕ) : ℝ) := by
  have hy : y.1 0 = 1 := by simpa using y.2
  have h : (ExtSimplex.map (fun _ : Fin 1 => i) y).1 1 = ((i : ℕ) : ℝ) := by
    refine (ExtSimplex.pushforward_apply (fun _ : Fin 1 => i) y.1 1).trans ?_
    fin_cases i <;> simp [hy]
  funext j
  rw [coneWeight, h]
  have hj : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have hj' : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  fin_cases i
  · exact (Real.smoothTransition.zero_of_nonpos (by push_cast; linarith)).trans Nat.cast_zero.symm
  · exact (Real.smoothTransition.one_of_one_le (by push_cast; linarith)).trans Nat.cast_one.symm

/-- At a vertex the path of changes is the change with constant proportions. -/
theorem map_planeGraph_coneChange (hC : 0 ≤ C) {c : ℕ} (i : Fin 2) (z : GraphInf F E n 0) :
    GraphInf.map (fun _ : Fin 2 => (0 : Fin 1)) (planeGraph c e (fun q =>
        coneChange C (coneWeight q.2.2) (q.1, q.2.1)) (GraphInf.map (fun _ : Fin 1 => i) z)) =
      planeGraph c e (fun q => coneChange C (fun _ => ((i : ℕ) : ℝ)) (q.1, q.2.1)) z := by
  have hw := coneWeight_map i z.1.1.2.2
  have hd := fderiv_coneChange hC contDiff_coneWeight (fun s => coneWeight_nonneg s 0)
    (z.1.1.1 c) (z.1.1.2.1 e) (ExtSimplex.map (fun _ : Fin 1 => i) z.1.1.2.2).1
    (z.1.2.1 c) (z.1.2.2 e)
  have hd' := fderiv_coneChange (w := fun _ : Fin 1 → ℝ => fun _ => ((i : ℕ) : ℝ)) hC
    (fun _ => contDiff_const) (fun _ => Nat.cast_nonneg _) (z.1.1.1 c) (z.1.1.2.1 e) z.1.1.2.2.1
    (z.1.2.1 c) (z.1.2.2 e)
  rw [hw] at hd
  have h := hd.trans hd'.symm
  refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    (Prod.ext ?_ ?_)) rfl
  · exact congrArg (fun w => update z.1.1.2.1 e (coneChange C w (z.1.1.1 c, z.1.1.2.1 e)).2) hw
  · exact congrArg (fun w : ℝ × ℝ => update z.1.2.1 c w.1) h
  · exact congrArg (fun w : ℝ × ℝ => update z.1.2.2 e w.2) h

/-- When the time has been stretched enough, the old times are close to `1 / 2`. -/
theorem coneChange_lt (hC : 0 ≤ C) {w : Fin 2 → ℝ} (hw₀ : w 0 = 1) (hw₁ : 0 ≤ w 1) {x t δ : ℝ}
    (hδ : 1 / 2 ≤ δ * (1 + C)) (ht : t < 1) : (coneChange C w (x, t)).2 < 1 / 2 + δ := by
  rw [coneChange, hw₀, one_mul, add_lt_add_iff_left, div_lt_iff₀ (by linarith)]
  linarith [mul_nonneg hw₁ (outerRise_nonneg x)]

/-- A vector at the old place of a point comes from a vector at this point. -/
theorem exists_planeGraph_coneChange (hC : 0 ≤ C) {w : (Fin (l + 1) → ℝ) → Fin 2 → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ fun s => w s i) (hw₀ : ∀ s, 0 ≤ w s 0) {c : ℕ}
    {z z₁ : GraphInf F E n l}
    (hz : z₁.1.1 = (planeGraph c e (fun q => coneChange C (w q.2.2) (q.1, q.2.1)) z).1.1) :
    ∃ z' : GraphInf F E n l, planeGraph c e (fun q => coneChange C (w q.2.2) (q.1, q.2.1)) z' = z₁ ∧
      z'.1.1 = z.1.1 ∧ z'.1.2.2 e = (1 + w z.1.1.2.2.1 0 * C) * z₁.1.2.2 e +
        w z.1.1.2.2.1 1 * (deriv outerRise (z.1.1.1 c) * z₁.1.2.1 c) ∧
      ∀ d ≠ e, z'.1.2.2 d = z₁.1.2.2 d := by
  obtain ⟨⟨⟨y, t, s⟩, u⟩, φ⟩ := z
  obtain ⟨⟨x₁, u₁, v₁⟩, φ₁⟩ := z₁
  obtain rfl := hz
  have h : 0 < 1 + w s.1 0 * C := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hw₀ _) hC)
  refine ⟨(((y, t, s), (u₁, update v₁ e ((1 + w s.1 0 * C) * v₁ e +
    w s.1 1 * (deriv outerRise (y c) * u₁ c)))), φ₁), ?_, rfl, update_self _ _ _,
    fun d hd => update_of_ne hd _ _⟩
  have hd := fderiv_coneChange hC hw hw₀ (y c) (t e) s.1 (u₁ c)
    ((1 + w s.1 0 * C) * v₁ e + w s.1 1 * (deriv outerRise (y c) * u₁ c))
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ h.ne'] at hd
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
  · simp [planeGraph, planePoint, hd]
  · simp [planeGraph, planePoint, hd]

end Graph

end CobordismSingularities
