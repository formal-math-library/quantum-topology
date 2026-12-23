/-
Products of the circle with contractible curves are built by collar-gluings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Slit
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Annuli

The product of the circle with a contractible curve is cut by the real part of the circle
coordinate: the two pieces are products of arcs with the curve, and the collar is a pair of
products of the curve with the line.

## Main results

* `FactorizationHomology.IsCollarBuilt.circle_prod`
-/

universe u v

open Set TopologicalSpace

noncomputable section

namespace FactorizationHomology

variable {C : Type v} [TopologicalSpace C]

/-- A product of a contractible space with the open half circle `σ * re z > 0`. -/
private theorem contractibleSpace_halfCircle_prod [ContractibleSpace C] (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) : ContractibleSpace ({z : Circle // 0 < σ * (z : ℂ).re} × C) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs : ∀ y : Ioo (-1 : ℝ) 1, 0 < √(1 - (y : ℝ) ^ 2) := fun y =>
    Real.sqrt_pos.2 (by nlinarith [y.2.1, y.2.2])
  have him : ∀ z : {z : Circle // 0 < σ * (z : ℂ).re}, (z.1 : ℂ).im ∈ Ioo (-1 : ℝ) 1 := fun z => by
    have h := z.1.normSq_coe
    rw [Complex.normSq_apply] at h
    have h' : (z.1 : ℂ).re ≠ 0 := fun h' => by simpa [h'] using z.2
    have := mul_self_pos.2 h'
    constructor <;> nlinarith
  have hmem : ∀ y : Ioo (-1 : ℝ) 1,
      (⟨σ * √(1 - (y : ℝ) ^ 2), y⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := fun y => by
    show (⟨σ * √(1 - (y : ℝ) ^ 2), y⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    have h1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 - (y : ℝ) ^ 2 by nlinarith [y.2.1, y.2.2])
    have h2 : (σ * √(1 - (y : ℝ) ^ 2)) * (σ * √(1 - (y : ℝ) ^ 2)) + (y : ℝ) * y = 1 := by
      rw [mul_mul_mul_comm, hσσ, h1]
      ring
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply]
    rw [h2, Real.sqrt_one]
  have hcont : Continuous fun y : Ioo (-1 : ℝ) 1 =>
      (⟨σ * √(1 - (y : ℝ) ^ 2), y⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (show Continuous fun y : Ioo (-1 : ℝ) 1 => ((σ * √(1 - (y : ℝ) ^ 2), (y : ℝ)) : ℝ × ℝ) by
        fun_prop)
  let e : {z : Circle // 0 < σ * (z : ℂ).re} ≃ₜ Ioo (-1 : ℝ) 1 :=
    { toFun := fun z => ⟨_, him z⟩
      invFun := fun y => ⟨⟨_, hmem y⟩, by
        show 0 < σ * (σ * √(1 - (y : ℝ) ^ 2))
        rw [← mul_assoc, hσσ, one_mul]
        exact hs y⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Complex.ext (by
        show σ * √(1 - (z.1 : ℂ).im ^ 2) = (z.1 : ℂ).re
        have h := z.1.normSq_coe
        rw [Complex.normSq_apply] at h
        rw [show 1 - (z.1 : ℂ).im ^ 2 = (σ * (z.1 : ℂ).re) ^ 2 by
          rw [mul_pow, sq σ, hσσ]; linarith, Real.sqrt_sq z.2.le, ← mul_assoc, hσσ, one_mul]) rfl))
      right_inv := fun y => rfl
      continuous_toFun := Continuous.subtype_mk (by fun_prop) him
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk hcont hmem) fun y => by
        show 0 < σ * (σ * √(1 - (y : ℝ) ^ 2))
        rw [← mul_assoc, hσσ, one_mul]
        exact hs y }
  have : ContractibleSpace (Ioo (-1 : ℝ) 1) :=
    (convex_Ioo (-1 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 (by norm_num))
  exact (e.prodCongr (Homeomorph.refl C)).contractibleSpace

/-- Two copies of a curve are a curve. -/
theorem isManifoldWithCorners_bool_prod {n : ℕ} (hC : IsManifoldWithCorners n C) :
    IsManifoldWithCorners n (Bool × C) := by
  obtain ⟨hT, hP, hc⟩ := hC
  refine ⟨inferInstance, inferInstance, fun ⟨b, x⟩ => ?_⟩
  obtain ⟨k, l, c, hkl, hx⟩ := hc x
  have hb : Topology.IsOpenEmbedding (Prod.mk b : C → Bool × C) :=
    ⟨isEmbedding_prodMkRight b, by
      rw [show range (Prod.mk b : C → Bool × C) = {b} ×ˢ univ by ext ⟨b', y⟩; simp [eq_comm]]
      exact (isOpen_discrete _).prod isOpen_univ⟩
  have : Nonempty C := ⟨x⟩
  refine ⟨k, l, (hb.toOpenPartialHomeomorph _).symm.trans c, hkl, ⟨x, mem_univ x, rfl⟩, ?_⟩
  show (hb.toOpenPartialHomeomorph _).symm (b, x) ∈ c.source
  rwa [show (b, x) = hb.toOpenPartialHomeomorph _ x from rfl,
    OpenPartialHomeomorph.left_inv _ (mem_univ x)]

namespace IsCollarBuilt

variable {s : Bool}

/-- The product of the circle with a contractible curve is built by collar-gluings. -/
theorem circle_prod [ContractibleSpace C] (hC : IsManifoldWithCorners 1 C) :
    IsCollarBuilt.{u} s (Circle × C) := by
  let f : C(Circle × C, ℝ) := ⟨fun p => (p.1 : ℂ).re, by fun_prop⟩
  have hf : ∀ p, f p ∈ Icc (-1 : ℝ) 1 := fun p => abs_le.1
    ((Complex.abs_re_le_norm _).trans p.1.norm_coe.le)
  let ψ : ℝ ≃o Ioo (-1 : ℝ) 1 := orderIsoIooNegOneOne ℝ
  let pt : Bool → ℝ → ℂ := fun b t => ⟨t, if b then √(1 - t ^ 2) else -√(1 - t ^ 2)⟩
  have hpt : ∀ (b : Bool) (t : Ioo (-1 : ℝ) 1), pt b t ∈ Submonoid.unitSphere ℂ := fun b t => by
    show pt b t ∈ Metric.sphere (0 : ℂ) 1
    have h1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 - (t : ℝ) ^ 2 by nlinarith [t.2.1, t.2.2])
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    cases b <;> simp [pt, h1] <;> ring
  have hptc : ∀ b, Continuous (pt b) := fun b => Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun t : ℝ => ((t, if b then √(1 - t ^ 2) else -√(1 - t ^ 2)) : ℝ × ℝ) by
      cases b <;> dsimp <;> fun_prop)
  have hne : ∀ q : {p : Circle × C // f p ∈ Ioo (-1 : ℝ) 1}, (q.1.1 : ℂ).im ≠ 0 := fun q h => by
    have h1 := q.1.1.normSq_coe
    rw [Complex.normSq_apply, h, mul_zero, add_zero] at h1
    have h2 : f q.1 = (q.1.1 : ℂ).re := rfl
    nlinarith [q.2.1, q.2.2]
  let sgn : {p : Circle × C // f p ∈ Ioo (-1 : ℝ) 1} → Bool := fun q => decide (0 < (q.1.1 : ℂ).im)
  have hsgn : Continuous sgn := by
    refine continuous_discrete_rng.2 fun b => ?_
    have hi : Continuous fun q : {p : Circle × C // f p ∈ Ioo (-1 : ℝ) 1} => (q.1.1 : ℂ).im := by
      fun_prop
    cases b
    · convert isOpen_Iio.preimage hi (t := Iio (0 : ℝ)) using 1
      ext q
      simpa [sgn] using (hne q).le_iff_lt
    · convert isOpen_Ioi.preimage hi (t := Ioi (0 : ℝ)) using 1
      ext q
      simp [sgn]
  have hin : ∀ (y : Bool × C) (t : ℝ), f (⟨pt y.1 (ψ t), hpt y.1 (ψ t)⟩, y.2) ∈ Ioo (-1 : ℝ) 1 :=
    fun y t => (ψ t).2
  have hpair : Continuous fun y : Bool × ℝ => pt y.1 (ψ y.2) :=
    continuous_prod_of_discrete_left.2 fun b =>
      (hptc b).comp (continuous_subtype_val.comp ψ.toHomeomorph.continuous)
  let g : {p : Circle × C // f p ∈ Ioo (-1 : ℝ) 1} ≃ₜ (Bool × C) × ℝ :=
    { toFun := fun q => ((sgn q, q.1.2), ψ.symm ⟨f q.1, q.2⟩)
      invFun := fun y => ⟨(⟨pt y.1.1 (ψ y.2), hpt y.1.1 (ψ y.2)⟩, y.1.2), hin y.1 y.2⟩
      left_inv := fun q => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        show pt (sgn q) (ψ (ψ.symm ⟨f q.1, q.2⟩)) = (q.1.1 : ℂ)
        rw [ψ.apply_symm_apply]
        have h := q.1.1.normSq_coe
        rw [Complex.normSq_apply] at h
        refine Complex.ext rfl ?_
        show (if sgn q then √(1 - (q.1.1 : ℂ).re ^ 2) else -√(1 - (q.1.1 : ℂ).re ^ 2)) = _
        rw [show 1 - (q.1.1 : ℂ).re ^ 2 = (q.1.1 : ℂ).im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
        by_cases h0 : 0 < (q.1.1 : ℂ).im
        · simp [sgn, h0, abs_of_pos]
        · simp [sgn, h0, abs_of_nonpos (not_lt.1 h0)]
      right_inv := fun y => by
        have hs : 0 < √(1 - (ψ y.2 : ℝ) ^ 2) :=
          Real.sqrt_pos.2 (by nlinarith [(ψ y.2).2.1, (ψ y.2).2.2])
        obtain ⟨⟨b, x⟩, t⟩ := y
        refine Prod.ext (Prod.ext ?_ rfl) ?_
        · cases b
          · exact decide_eq_false (not_lt.2 (neg_nonpos.2 hs.le))
          · exact decide_eq_true hs
        · exact (congrArg ψ.symm (Subtype.ext rfl)).trans (ψ.symm_apply_apply t)
      continuous_toFun := (hsgn.prodMk (by fun_prop)).prodMk
        (ψ.symm.toHomeomorph.continuous.comp
          (Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _))
      continuous_invFun := Continuous.subtype_mk ((Continuous.subtype_mk
        (hpair.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) _).prodMk
          (continuous_snd.comp continuous_fst)) _ }
  refine of_gluing_zero f hf (isManifoldWithCorners_bool_prod hC) g ψ
    (fun q => (congrArg Subtype.val (ψ.apply_symm_apply ⟨f q.1, q.2⟩)).symm) ?_ ?_ ?_
  · have := contractibleSpace_halfCircle_prod (C := C) (-1) (Or.inr rfl)
    refine (of_contractible (X := {z : Circle // 0 < (-1) * (z : ℂ).re} × C)).congr ?_
    exact { toFun := fun q => ⟨(q.1.1, q.2), by simpa [f] using q.1.2⟩
            invFun := fun q => (⟨q.1.1, by simpa [f] using q.2⟩, q.1.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
  · have := contractibleSpace_halfCircle_prod (C := C) 1 (Or.inl rfl)
    refine (of_contractible (X := {z : Circle // 0 < 1 * (z : ℂ).re} × C)).congr ?_
    exact { toFun := fun q => ⟨(q.1.1, q.2), by simpa [f] using q.1.2⟩
            invFun := fun q => (⟨q.1.1, by simpa [f] using q.2⟩, q.1.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
  · refine of_partition (fun b : Bool => {y : (Bool × C) × ℝ | y.1.1 = b}) (fun b =>
      (isOpen_discrete ({b} : Set Bool)).preimage (continuous_fst.comp continuous_fst))
      (fun b b' h => Set.disjoint_left.2 fun y hy hy' => h (hy.symm.trans hy'))
      (eq_univ_of_forall fun y => mem_iUnion.2 ⟨_, rfl⟩) fun b => ?_
    refine (of_contractible (X := C × ℝ)).congr
      { toFun := fun q => ⟨((b, q.1), q.2), rfl⟩
        invFun := fun q => (q.1.1.2, q.1.2)
        left_inv := fun _ => rfl
        right_inv := fun q => Subtype.ext (Prod.ext (Prod.ext q.2.symm rfl) rfl)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }

end IsCollarBuilt

end FactorizationHomology
