/-
The projective plane as a band and a disc.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ProjectiveBand
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Order.ProjIcc

/-!
# The projective plane as a band and a disc

The upper hemisphere, projected centrally on its tangent plane at the pole, is a disc of the
projective plane.  The discs of radius `r` leave a band round the equator, the quotient of a
cylinder by `(σ, t) ↦ (-σ, -t)`.

## Main definitions

* `Manifold3.projectiveDisc`: the disc.

## Main results

* `Manifold3.exists_projective_band`: the band.
* `Manifold3.exists_homeomorph_projectivePlane_eq`: any point can be moved to the pole.
-/

open Set Function Metric Topology WithLp
open Canon (RealProjectivePlane)
open Canon.RealProjectivePlane (mk mk_eq_mk_iff mk_neg)
open Canon.Witnesses.ProjectiveBand (band isOpenEmbedding_band pole)

noncomputable section

namespace Manifold3

/-- A homeomorphism with the projective plane can be chosen with a given point over the pole. -/
theorem exists_homeomorph_projectivePlane_eq {B : Type*} [TopologicalSpace B]
    (h : B ≃ₜ RealProjectivePlane) (b : B) :
    ∃ h' : B ≃ₜ RealProjectivePlane, h' b = mk pole := by
  obtain ⟨x, hx⟩ := Canon.RealProjectivePlane.surjective_mk (h b)
  let R := (ℝ ∙ ((pole : EuclideanSpace ℝ (Fin 3)) - x))ᗮ.reflection
  have hn : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      R y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  let F : RealProjectivePlane → RealProjectivePlane := Quot.map (fun y => ⟨R y, hn y⟩) (by
    rintro y z (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Subtype.ext (by simp)))
  have hFc : Continuous F := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    exact (R.continuous.comp continuous_subtype_val).subtype_mk _
  have hFF : Involutive F := by
    intro q
    induction q using Quot.ind with
    | mk y => exact congrArg (Quot.mk _) (Subtype.ext (Submodule.reflection_reflection _ _))
  refine ⟨h.trans ⟨hFF.toPerm F, hFc, hFc⟩, ?_⟩
  show F (h b) = _
  rw [← hx]
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  show R (x : EuclideanSpace ℝ (Fin 3)) = pole
  have h1 : R (pole : EuclideanSpace ℝ (Fin 3)) = x :=
    Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere])
  rw [← h1]
  exact Submodule.reflection_reflection _ _

/-- The inverse central projection of the plane onto the upper hemisphere. -/
def hemisphere (v : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨toLp 2 ![(√(1 + ‖v‖ ^ 2))⁻¹ * v.re, (√(1 + ‖v‖ ^ 2))⁻¹ * v.im, (√(1 + ‖v‖ ^ 2))⁻¹], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_pow, inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖v‖ ^ 2 by positivity)]
    have h : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    field_simp
    linarith⟩

/-- The last coordinate of a point of the upper hemisphere. -/
theorem hemisphere_two (v : ℂ) :
    (hemisphere v : EuclideanSpace ℝ (Fin 3)) 2 = (√(1 + ‖v‖ ^ 2))⁻¹ := by
  simp [hemisphere]

/-- The disc of the projective plane centred at the pole. -/
def projectiveDisc (v : ℂ) : RealProjectivePlane := mk (hemisphere v)

/-- The disc is centred at the pole. -/
theorem projectiveDisc_zero : projectiveDisc 0 = mk pole := by
  refine congrArg mk (Subtype.ext (PiLp.ext fun i => ?_))
  fin_cases i <;> simp [hemisphere, pole, EuclideanSpace.single]

/-- The disc is open and embedded. -/
theorem isOpenEmbedding_projectiveDisc : IsOpenEmbedding projectiveDisc := by
  have hp : ∀ v : ℂ, 0 < (√(1 + ‖v‖ ^ 2))⁻¹ := fun v => by positivity
  let e : ℂ ≃ₜ {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 //
      0 < (x : EuclideanSpace ℝ (Fin 3)) 2} :=
    { toFun := fun v => ⟨hemisphere v, by rw [hemisphere_two]; exact hp v⟩
      invFun := fun x => ⟨(x.1 : EuclideanSpace ℝ (Fin 3)) 0 / (x.1 : EuclideanSpace ℝ (Fin 3)) 2,
        (x.1 : EuclideanSpace ℝ (Fin 3)) 1 / (x.1 : EuclideanSpace ℝ (Fin 3)) 2⟩
      left_inv := fun v => by
        apply Complex.ext <;> simp [hemisphere] <;> field_simp
      right_inv := fun x => by
        obtain ⟨⟨y, hy⟩, hy2⟩ := x
        simp only at hy2
        refine Subtype.ext (Subtype.ext ?_)
        set w : ℂ := ⟨y 0 / y 2, y 1 / y 2⟩
        have h : (√(1 + ‖w‖ ^ 2))⁻¹ = y 2 := by
          have hy' := mem_sphere_zero_iff_norm.1 hy
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hy'
          simp only [Real.norm_eq_abs, sq_abs] at hy'
          have : 1 + ‖w‖ ^ 2 = ((y 2)⁻¹) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [w]
            field_simp
            linarith
          rw [this, Real.sqrt_sq (by positivity), inv_inv]
        refine PiLp.ext fun i => ?_
        fin_cases i <;> simp [hemisphere, h, w] <;> field_simp
      continuous_toFun := by
        refine (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _).subtype_mk _
        refine continuous_pi fun i => ?_
        have hc : Continuous fun v : ℂ => (√(1 + ‖v‖ ^ 2))⁻¹ :=
          (by fun_prop : Continuous fun v : ℂ => √(1 + ‖v‖ ^ 2)).inv₀ fun v => by positivity
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
      continuous_invFun := by
        have hco : ∀ i, Continuous fun x : {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 //
            0 < (x : EuclideanSpace ℝ (Fin 3)) 2} => (x.1 : EuclideanSpace ℝ (Fin 3)) i :=
          fun i => (PiLp.continuous_apply 2 _ i).comp
            (continuous_subtype_val.comp continuous_subtype_val)
        exact Complex.equivRealProdCLM.symm.continuous.comp
          (((hco 0).div (hco 2) fun x => x.2.ne').prodMk ((hco 1).div (hco 2) fun x => x.2.ne')) }
  have ho : IsOpenEmbedding hemisphere :=
    (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 2).comp
      continuous_subtype_val)).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  refine .of_continuous_injective_isOpenMap (Canon.RealProjectivePlane.continuous_mk.comp
    ho.continuous) (fun v w h => ?_) (Canon.RealProjectivePlane.isOpenMap_mk.comp ho.isOpenMap)
  rcases mk_eq_mk_iff.1 h with h | h
  · exact ho.injective h
  · have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (x : EuclideanSpace ℝ (Fin 3)) 2) h
    simp only [coe_neg_sphere, PiLp.neg_apply, hemisphere_two] at h2
    linarith [hp v, hp w]

/-- **The band.**  Outside the open disc of radius `r` at the pole the projective plane is the
cylinder `S¹ × [-1, 1]` with `(σ, t)` identified with `(-σ, -t)`. -/
theorem exists_projective_band {r : ℝ} (hr : 0 < r) :
    ∃ w : Circle × ℝ → RealProjectivePlane, Continuous w ∧
      (∀ σ t, w (-σ, -t) = w (σ, t)) ∧
      (∀ x y : Circle × ℝ, |x.2| ≤ 1 → |y.2| ≤ 1 → w x = w y →
        y = x ∨ y = (-x.1, -x.2)) ∧
      (∀ x, w x ≠ mk pole) ∧
      (∀ b, (∃ x : Circle × ℝ, |x.2| ≤ 1 ∧ w x = b) ∨ ∃ v, ‖v‖ ≤ r ∧ projectiveDisc v = b) ∧
      (∀ (x : Circle × ℝ) v, |x.2| ≤ 1 → ‖v‖ ≤ r → w x = projectiveDisc v →
        |x.2| = 1 ∧ ‖v‖ = r) ∧
      ∀ u : Circle, projectiveDisc ((r : ℂ) * u) = w (u, 1) := by
  set k : ℝ := (√(1 + r ^ 2))⁻¹ with hk
  have hk0 : 0 < k := by positivity
  have hk2 : k ^ 2 * (1 + r ^ 2) = 1 := by
    rw [hk, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hk1 : k < 1 := by nlinarith [mul_pos (pow_pos hk0 2) (pow_pos hr 2)]
  let c : ℝ → ℝ := fun t => (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ)
  have hcb : ∀ t, |c t| ≤ 1 := fun t => abs_le.2 (projIcc (-1 : ℝ) 1 _ t).2
  have hcid : ∀ t, |t| ≤ 1 → c t = t := fun t ht => by
    simp only [c, projIcc_of_mem _ (abs_le.1 ht : t ∈ Icc (-1 : ℝ) 1)]
  have hcn : ∀ t, c (-t) = -c t := fun t => by
    simp only [c, coe_projIcc, max_def, min_def]
    split_ifs <;> linarith
  have hmem : ∀ t, k * c t ∈ Ioo (-1 : ℝ) 1 := fun t => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hcb t)
    constructor <;> nlinarith
  let pt : Circle × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
    band (x.1, ⟨k * c x.2, hmem x.2⟩)
  have hpt2 : ∀ x, (pt x : EuclideanSpace ℝ (Fin 3)) 2 = k * c x.2 := fun x => by simp [pt, band]
  have hneg : ∀ σ t, pt (-σ, -t) = -pt (σ, t) := fun σ t => by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [pt, band, hcn]
  refine ⟨mk ∘ pt, ?_, fun σ t => ?_, fun x y hx hy h => ?_, fun x h => ?_, fun b => ?_,
    fun x v hx hv h => ?_, fun u => congrArg mk (Subtype.ext (PiLp.ext fun i => ?_))⟩
  · refine Canon.RealProjectivePlane.continuous_mk.comp (isOpenEmbedding_band.continuous.comp
      (continuous_fst.prodMk (Continuous.subtype_mk ?_ _)))
    exact continuous_const.mul
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  · simp only [comp_apply, hneg, mk_neg]
  · have key : ∀ a b : Circle × ℝ, |a.2| ≤ 1 → |b.2| ≤ 1 → pt a = pt b → a = b := by
      intro a b ha hb h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (isOpenEmbedding_band.injective h)
      refine Prod.ext h1 ?_
      have h3 := mul_left_cancel₀ hk0.ne' (congrArg Subtype.val h2 :)
      rwa [hcid _ ha, hcid _ hb] at h3
    rcases mk_eq_mk_iff.1 h with h | h
    · exact Or.inl (key _ _ hy hx h.symm)
    · refine Or.inr (key _ _ hy (by simpa using hx) ?_)
      rw [hneg, h, neg_neg]
  · have h2 : |(pt x : EuclideanSpace ℝ (Fin 3)) 2| = 1 := by
      rcases mk_eq_mk_iff.1 h with h | h <;> simp [h, pole]
    rw [hpt2, abs_mul, abs_of_pos hk0] at h2
    nlinarith [hcb x.2, abs_nonneg (c x.2)]
  · obtain ⟨x, rfl⟩ := Canon.RealProjectivePlane.surjective_mk b
    set y := (x : EuclideanSpace ℝ (Fin 3)) with hy
    have hn : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      have := mem_sphere_zero_iff_norm.1 x.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
      simpa only [Real.norm_eq_abs, sq_abs] using this
    rcases le_or_gt |y 2| k with h | h
    · left
      have hlt : 0 < 1 - y 2 ^ 2 := by
        have := sq_abs (y 2)
        nlinarith [abs_nonneg (y 2)]
      set s := √(1 - y 2 ^ 2) with hs
      have hs0 : 0 < s := Real.sqrt_pos.2 hlt
      have hs2 : s ^ 2 = 1 - y 2 ^ 2 := Real.sq_sqrt hlt.le
      have hσ : (⟨y 0 / s, y 1 / s⟩ : ℂ) ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
        field_simp
        linarith
      have ht : |y 2 / k| ≤ 1 := by rw [abs_div, abs_of_pos hk0, div_le_one hk0]; exact h
      refine ⟨(⟨_, hσ⟩, y 2 / k), ht, congrArg mk (Subtype.ext (PiLp.ext fun i => ?_))⟩
      have e : k * c (y 2 / k) = y 2 := by rw [hcid _ ht, mul_div_cancel₀ _ hk0.ne']
      fin_cases i <;> simp [pt, band, e, ← hs, ← hy] <;> field_simp
    · right
      have key : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          k < (z : EuclideanSpace ℝ (Fin 3)) 2 → ∃ v, ‖v‖ ≤ r ∧ hemisphere v = z := by
        intro z hz
        set w := (z : EuclideanSpace ℝ (Fin 3)) with hw
        have hw2 : 0 < w 2 := hk0.trans hz
        have hwn : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
          have := mem_sphere_zero_iff_norm.1 z.2
          rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
          simpa only [Real.norm_eq_abs, sq_abs] using this
        obtain ⟨v, hv⟩ : ∃ v : ℂ, v = ⟨w 0 / w 2, w 1 / w 2⟩ := ⟨_, rfl⟩
        have hv2 : 1 + ‖v‖ ^ 2 = (w 2)⁻¹ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [hv]
          field_simp
          linarith
        refine ⟨v, ?_, Subtype.ext (PiLp.ext fun i => ?_)⟩
        · refine (sq_le_sq₀ (norm_nonneg _) hr.le).1 ?_
          have h1 : 1 + ‖v‖ ^ 2 ≤ k⁻¹ ^ 2 := by
            rw [hv2]; gcongr
          have h2 : k⁻¹ ^ 2 = 1 + r ^ 2 := by rw [inv_pow]; field_simp; linarith
          linarith
        · have e : (√(1 + ‖v‖ ^ 2))⁻¹ = w 2 := by
            rw [hv2, Real.sqrt_sq (inv_pos.2 hw2).le, inv_inv]
          fin_cases i <;> simp [hemisphere, e] <;> simp [hv, ← hw] <;> field_simp
      rcases lt_or_gt_of_ne (show y 2 ≠ 0 by
        intro h0; rw [h0, abs_zero] at h; linarith) with h0 | h0
      · obtain ⟨v, hv, hvx⟩ := key (-x) (by
          rw [coe_neg_sphere, PiLp.neg_apply, ← hy, ← abs_of_neg h0]; exact h)
        exact ⟨v, hv, by rw [projectiveDisc, hvx, mk_neg]⟩
      · obtain ⟨v, hv, hvx⟩ := key x (by rwa [abs_of_pos h0] at h)
        exact ⟨v, hv, by rw [projectiveDisc, hvx]⟩
  · have hv2 : (√(1 + ‖v‖ ^ 2))⁻¹ = |k * c x.2| := by
      rcases mk_eq_mk_iff.1 h with h | h <;>
        simp [← hpt2, h, hemisphere_two, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hcid _ hx, abs_mul, abs_of_pos hk0] at hv2
    have h1 : k ≤ (√(1 + ‖v‖ ^ 2))⁻¹ := by
      rw [hk]
      exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by gcongr))
    have h2 : |x.2| = 1 := le_antisymm hx (by nlinarith)
    refine ⟨h2, ?_⟩
    rw [h2, mul_one, hk, inv_inj, Real.sqrt_inj (by positivity) (by positivity),
      add_right_inj, sq_eq_sq₀ (norm_nonneg _) hr.le] at hv2
    exact hv2
  · have hn : ‖(r : ℂ) * u‖ = r := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hs : √(1 - k ^ 2) = k * r := by
      rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)]
      linarith
    have h1 : c 1 = 1 := hcid 1 (by simp)
    have he : (√(1 + ‖(r : ℂ) * u‖ ^ 2))⁻¹ = k := by rw [hn]
    fin_cases i <;> simp only [hemisphere, pt, band, he, h1, mul_one, hs] <;>
      simp [mul_assoc]

end Manifold3

end
