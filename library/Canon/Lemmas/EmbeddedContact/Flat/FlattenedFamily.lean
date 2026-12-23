/-
The bounds for contact forms that are changed in narrow tubes.
-/
import Canon.Lemmas.EmbeddedContact.Flat.QuadraticPart

/-!
# Contact forms that are changed in narrow tubes

The contact form `(1 - H) dt + (x dy - y dx) / 2` is changed in narrow tubes until `H` is quadratic
there.  We show that the form, its differential, its Reeb field and a frame that is changed to the
coordinate vectors are families of functions with bounds on narrow tubes.

## Main definition

* `EmbeddedContact.Flat.blend δ e`: the frame `e`, changed to the coordinate vectors near the axis.

## Main results

* `EmbeddedContact.Flat.isTubeFamily_fderiv_flattened`: the differential.
* `EmbeddedContact.Flat.isTubeFamily_reebField`: the Reeb field.
-/

open Complex
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Flat

variable {T c : ℝ} {H : ℝ × ℂ → ℝ} {e : ℝ × ℂ → Fin 3 → ℝ × ℂ}

/-- The vectors of the frame `e`, changed to the coordinate vectors near the axis. -/
def blend (δ : ℝ) (e : ℝ × ℂ → Fin 3 → ℝ × ℂ) (j : Fin 3) (q : ℝ × ℂ) : ℝ × ℂ :=
  stdFrame j + cutoff δ q.2 • (e q j - stdFrame j)

theorem isTubeFamily_blend (hc : 0 < c) (hT : 0 < T) (he : ContDiff ℝ ∞ e)
    (hp : ∀ t z, e (t + T, z) = e (t, z)) (h0 : ∀ t, e (t, 0) = stdFrame) (j : Fin 3) :
    IsTubeFamily c (stdFrame j) fun δ => blend δ e j := by
  have h1 : IsTubeFamily c 0 fun δ q => cutoff 1 (δ⁻¹ • q.2) • (e q j - stdFrame j) :=
    isTubeFamily_smul hc (contDiff_cutoff 1) hT ((contDiff_pi.1 he j).sub contDiff_const)
      (fun t z => by rw [hp]) fun t => by rw [h0, sub_self]
  have h2 := (h1.comp_contDiff hc (F := fun x => stdFrame j + x) (by fun_prop)).of_eq (add_zero _)
  refine h2.congr ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  funext q
  rw [blend, cutoff_eq_cutoff_one hδ]

variable (hc : 0 < c) (hT : 0 < T) (hH : ContDiff ℝ ∞ H) (hp : ∀ t z, H (t + T, z) = H (t, z))
  (h0 : ∀ t, H (t, 0) = 0) (h1 : ∀ t, fderiv ℝ H (t, 0) = 0)
include hc hT hH hp h0 h1

theorem isTubeFamily_fderiv_flattened : IsTubeFamily c 0 fun δ => fderiv ℝ (flattened δ H) := by
  have hQ := contDiff_quadraticPart hH
  have hk := hH.sub hQ
  have h2 := isTubeFamily_fderiv_smul hc (contDiff_cutoff 1) hT hk
    (fun t z => by rw [hp, quadraticPart_add_period hp])
    (fun t => by rw [h0, quadraticPart_axis, sub_self]) fun t => by
      rw [fderiv_fun_sub (hH.differentiable (by simp) _) (hQ.differentiable (by simp) _), h1,
        fderiv_quadraticPart hH, sub_self]
  have h3 : IsTubeFamily c 0 fun _ => fderiv ℝ (quadraticPart H) :=
    isTubeFamily_const hc hT (hQ.fderiv_right (by simp))
      (periodic_fderiv (quadraticPart_add_period hp)) (fderiv_quadraticPart hH)
  refine ((h3.add hc h2).of_eq (add_zero _)).congr ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  funext p
  have h4 : flattened δ H = fun q : ℝ × ℂ =>
      quadraticPart H q + cutoff 1 (δ⁻¹ • q.2) • (H q - quadraticPart H q) := funext fun q => by
    rw [← cutoff_eq_cutoff_one hδ]
    rfl
  have h5 : ContDiff ℝ ∞ fun q : ℝ × ℂ => cutoff 1 (δ⁻¹ • q.2) • (H q - quadraticPart H q) :=
    ((contDiff_cutoff 1).comp (by fun_prop)).smul hk
  rw [h4, fderiv_fun_add (hQ.differentiable (by simp) _) (h5.differentiable (by simp) _)]

theorem isTubeFamily_flattened : IsTubeFamily c 0 fun δ => flattened δ H :=
  IsTubeFamily.of_fderiv hc (contDiff_flattened hH)
    (fun δ t => by simp [flattened, quadraticPart_axis, h0])
    (isTubeFamily_fderiv_flattened hc hT hH hp h0 h1)

/-- The Reeb fields. -/
theorem isTubeFamily_reebField : IsTubeFamily c (1, 0) fun δ => reebField (flattened δ H) := by
  have h2 : IsTubeFamily c (0 : ℂ) fun _ => Prod.snd :=
    isTubeFamily_const hc hT contDiff_snd (fun _ _ => rfl) fun _ => rfl
  have h3 := (h2.prodMk hc ((isTubeFamily_flattened hc hT hH hp h0 h1).prodMk hc
    (isTubeFamily_fderiv_flattened hc hT hH hp h0 h1))).comp hc eventually_contDiffAt_reebVec
  refine (h3.of_eq ?_).congr (.of_forall fun δ => funext fun q => ?_)
  · simp [reebVec]
  · exact (reebField_eq (contDiff_flattened hH δ) q).symm

/-- The values of the forms on a frame. -/
theorem IsTubeFamily.form {E : ℝ → ℝ × ℂ → Fin 3 → ℝ × ℂ} (hE : IsTubeFamily c stdFrame E) :
    IsTubeFamily c (fun k => (stdFrame k).1) fun δ p (k : Fin 3) =>
      (1 - flattened δ H p) * (E δ p k).1 + ⟪I * p.2, (E δ p k).2⟫ / 2 := by
  have h2 : IsTubeFamily c (0 : ℂ) fun _ => Prod.snd :=
    isTubeFamily_const hc hT contDiff_snd (fun _ _ => rfl) fun _ => rfl
  have h3 : ContDiff ℝ ∞ fun x : (ℂ × ℝ) × (Fin 3 → ℝ × ℂ) => fun k : Fin 3 =>
      (1 - x.1.2) * (x.2 k).1 + ⟪I * x.1.1, (x.2 k).2⟫ / 2 := contDiff_pi.2 fun k =>
    ContDiff.add (by fun_prop) ((ContDiff.inner ℝ (by fun_prop) (by fun_prop)).div_const 2)
  refine (((h2.prodMk hc (isTubeFamily_flattened hc hT hH hp h0 h1)).prodMk hc hE).comp_contDiff hc
    h3).of_eq (funext fun k => ?_)
  simp

end EmbeddedContact.Flat
