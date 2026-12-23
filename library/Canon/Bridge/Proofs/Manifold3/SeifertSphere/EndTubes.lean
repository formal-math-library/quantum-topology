/-
Tubes over small discs about the ends of a punctured sphere of regular fibres.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.RegularBand
import Canon.Bridge.Proofs.Manifold3.SeifertFibred.HoleModel
import Canon.Lemmas.Manifold3.SeifertFibred.TubeAdapt
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Surface.Homogeneous
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarModel

/-!
# Tubes at the ends of the punctured sphere

The plane without `0, 1, …, n - 1` has `n + 1` ends.  Charts of the sphere about the ends carry
small circles to the circles of `Canon.AxisPunctures.endPoint`; over each chart a Seifert
fibration has a tube, which has type `(p, 1)` at an end that is regular.

## Main results

* `Manifold3.exists_homeomorph_onePoint_nat`: finitely many points go to `0, 1, …, n - 1`.
* `Manifold3.endChart`: the charts about the ends.
* `Manifold3.SeifertFibration.exists_endTube`: the tubes.
-/

open Set Function Metric Topology
open scoped Manifold OnePoint ComplexConjugate
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInvHomeomorph sphereInv_coe_of_ne)
open Canon.AxisPunctures (complement endPoint)

noncomputable section

namespace Manifold3

/-- Finitely many points of the sphere are carried to `0, 1, …, n - 1` by a homeomorphism. -/
theorem exists_homeomorph_onePoint_nat {n : ℕ} {x : Fin n → OnePoint ℂ} (hx : Injective x) :
    ∃ ψ : OnePoint ℂ ≃ₜ OnePoint ℂ, ∀ k, ψ (x k) = (((k : ℕ) : ℂ) : OnePoint ℂ) := by
  have hC : ∀ z : ℂ, Surface.IsPlanarAt z := fun z =>
    (Surface.isPlanarAt_homeomorph_iff Complex.orthonormalBasisOneI.repr.toHomeomorph).1
      (Surface.isPlanarAt_euclideanSpace _)
  have hS : ∀ y : OnePoint ℂ, Surface.IsPlanarAt y := by
    intro y
    induction y using OnePoint.rec with
    | infty =>
      have h := ((hC 0).map OnePoint.isOpenEmbedding_coe).map sphereInvHomeomorph.isOpenEmbedding
      simpa [sphereInvHomeomorph] using h
    | coe z => exact (hC z).map OnePoint.isOpenEmbedding_coe
  exact Surface.exists_homeomorph_map_family hS (Fin n) x _ hx fun i j h =>
    Fin.ext (Nat.cast_injective (OnePoint.coe_injective h))

variable {n : ℕ}

/-- The chart of the sphere about an end of the punctured plane. -/
def endChart : Option (Fin n) → ℂ → OnePoint ℂ
  | some k => fun v => ((discMap (k : ℕ) (1 / ((n : ℝ) + 4)) v : ℂ) : OnePoint ℂ)
  | none => fun v => sphereInv ((conj (discMap 0 (1 / ((n : ℝ) + 4)) v) : ℂ) : OnePoint ℂ)

/-- The charts about the ends are open embeddings. -/
theorem isOpenEmbedding_endChart (l : Option (Fin n)) : IsOpenEmbedding (endChart l) := by
  cases l with
  | some k => exact OnePoint.isOpenEmbedding_coe.comp (isOpenEmbedding_discMap _ (by positivity))
  | none => exact sphereInvHomeomorph.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp
      (Complex.conjCLE.toHomeomorph.isOpenEmbedding.comp
        (isOpenEmbedding_discMap _ (by positivity))))

/-- Off its centre a chart about an end lies in the punctured plane, near the end. -/
theorem endChart_of_ne_zero (l : Option (Fin n)) {v : ℂ} (hv : v ≠ 0) :
    ∃ z ∈ complement n, endChart l v = (z : OnePoint ℂ) ∧
      match l with
      | some k => ‖z - (k : ℕ)‖ < 1 / ((n : ℝ) + 4)
      | none => (n : ℝ) + 4 < ‖z‖ := by
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
  cases l with
  | some k =>
    have hz : discMap (k : ℕ) (1 / ((n : ℝ) + 4)) v ≠ ((k : ℕ) : ℂ) := fun h =>
      hv ((isOpenEmbedding_discMap _ hδ).injective (h.trans (discMap_zero _ _).symm))
    have hb := discMap_mem_ball ((k : ℕ) : ℂ) hδ v
    rw [mem_ball, dist_eq_norm] at hb
    refine ⟨_, fun j hj => ?_, rfl, hb⟩
    rcases eq_or_ne j k with rfl | hjk
    · exact hz hj
    · rw [hj] at hb
      have h1 : (1 : ℝ) ≤ ‖((j : ℕ) : ℂ) - ((k : ℕ) : ℂ)‖ := by
        rw [show ((j : ℕ) : ℂ) - ((k : ℕ) : ℂ) = (((j : ℕ) : ℤ) - (k : ℕ) : ℤ) by push_cast; ring,
          Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2
          fun h : ((j : ℕ) : ℤ) = (k : ℕ) => hjk (Fin.ext (Int.ofNat_inj.1 h)))
      have h2 : 1 / ((n : ℝ) + 4) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
  | none =>
    have hd : discMap 0 (1 / ((n : ℝ) + 4)) v ≠ 0 := fun h =>
      hv ((isOpenEmbedding_discMap _ hδ).injective (h.trans (discMap_zero _ _).symm))
    have hb := mem_ball_zero_iff.1 (discMap_mem_ball 0 hδ v)
    set d := discMap 0 (1 / ((n : ℝ) + 4)) v
    have hn : (n : ℝ) + 4 < ‖(conj d)⁻¹‖ := by
      rw [norm_inv, Complex.norm_conj, lt_inv_comm₀ (by positivity) (norm_pos_iff.2 hd)]
      simpa [one_div] using hb
    refine ⟨(conj d)⁻¹, fun j hj => ?_, sphereInv_coe_of_ne ((map_ne_zero _).2 hd), hn⟩
    rw [hj, Complex.norm_natCast] at hn
    have : ((j : ℕ) : ℝ) ≤ n := by exact_mod_cast j.2.le
    linarith

/-- The centre of a chart about an end is not in the punctured plane. -/
theorem endChart_zero_notMem (l : Option (Fin n)) :
    endChart l 0 ∉ ((↑) : ℂ → OnePoint ℂ) '' complement n := by
  rintro ⟨z, hz, h⟩
  cases l with
  | some k => exact hz k ((OnePoint.coe_injective h).trans (discMap_zero _ _))
  | none =>
    simp [endChart, discMap_zero] at h

/-- Every point of the sphere is in the punctured plane or at an end. -/
theorem mem_complement_or_eq_endChart_zero (y : OnePoint ℂ) :
    y ∈ ((↑) : ℂ → OnePoint ℂ) '' complement n ∨ ∃ l : Option (Fin n), y = endChart l 0 := by
  induction y using OnePoint.rec with
  | infty => exact Or.inr ⟨none, by simp [endChart, discMap_zero]⟩
  | coe z =>
    by_cases hz : z ∈ complement n
    · exact Or.inl ⟨z, hz, rfl⟩
    · simp only [complement, mem_ofPred_eq, not_forall, not_not] at hz
      obtain ⟨k, rfl⟩ := hz
      exact Or.inr ⟨some k, by simp [endChart, discMap_zero]⟩

/-- The charts about two ends meet only in the punctured plane. -/
theorem mem_complement_of_endChart_eq {l m : Option (Fin n)} (hlm : l ≠ m) {u v : ℂ}
    (h : endChart l u = endChart m v) : endChart l u ∈ ((↑) : ℂ → OnePoint ℂ) '' complement n := by
  rcases eq_or_ne u 0 with rfl | hu
  · rcases eq_or_ne v 0 with rfl | hv
    · exfalso
      cases l <;> cases m <;> simp [endChart, discMap_zero] at h <;> simp_all [Fin.val_inj]
    · obtain ⟨z, hz, hz', -⟩ := endChart_of_ne_zero m hv
      exact ⟨z, hz, (h.trans hz').symm⟩
  · obtain ⟨z, hz, hz', -⟩ := endChart_of_ne_zero l hu
    exact ⟨z, hz, hz'.symm⟩

/-- A circle about the centre of a chart about an end is the circle at the end. -/
theorem exists_endChart_circle (l : Option (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r * (n + 4) ≤ 1 ∧ ∀ t : ℝ,
      endChart l (discMap 0 ρ (Circle.exp (2 * Real.pi * t) : ℂ)) =
        ((endPoint l r t : ℂ) : OnePoint ℂ) := by
  set a : ℝ := ρ * (√2)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set r : ℝ := 1 / ((n : ℝ) + 4) * ((√(1 + a ^ 2))⁻¹ * a) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨r, hr0, ?_, fun t => ?_⟩
  · have h1 : (√(1 + a ^ 2))⁻¹ * a ≤ 1 := by
      rw [inv_mul_le_one₀ (by positivity)]
      exact Real.le_sqrt_of_sq_le (by linarith)
    rw [hr, mul_comm, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    exact h1
  · have hd : ∀ c : ℂ, discMap c (1 / ((n : ℝ) + 4))
        (discMap 0 ρ (Circle.exp (2 * Real.pi * t) : ℂ)) =
        c + (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
      intro c
      rw [discMap_zero_smul _ rfl, ← ha, ← Circle.coe_exp, hr]
      simp only [discMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ha0.le]
      push_cast
      ring
    cases l with
    | some k => simp only [endChart, endPoint, hd]
    | none =>
      simp only [endChart, endPoint, hd, zero_add]
      have hc : conj ((r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) =
          (r : ℂ) * (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))⁻¹ := by
        rw [map_mul, Complex.conj_ofReal, ← Circle.coe_exp, ← Circle.coe_inv_eq_conj,
          Circle.coe_inv]
      rw [hc, sphereInv_coe_of_ne (mul_ne_zero (by exact_mod_cast hr0.ne')
        (inv_ne_zero (Complex.exp_ne_zero _))), mul_inv, inv_inv, Complex.ofReal_inv]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Over the chart about an end there is a tube; at an irregular end its order is at least `2`,
at a regular end it is `1`. -/
theorem SeifertFibration.exists_endTube (S : SeifertFibration M)
    (ψ : Quotient S.fibres ≃ₜ OnePoint ℂ) (l : Option (Fin n)) :
    ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (ρ : ℝ),
      IsOpenEmbedding φ ∧ IsCoprime p q ∧ q ≠ 0 ∧ 0 < ρ ∧
        (∀ a, ψ (S.fibreMk (φ a)) = endChart l (discMap 0 ρ (tubeProj p q a))) ∧
        range φ = (fun x => ψ (S.fibreMk x)) ⁻¹'
          range (fun v => endChart l (discMap 0 ρ v)) ∧
        (ψ.symm (endChart l 0) ∈ S.regularPart → q = 1) ∧
        (ψ.symm (endChart l 0) ∉ S.regularPart → 2 ≤ q) := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  by_cases hreg : ψ.symm (endChart l 0) ∈ S.regularPart
  · -- a product over a disc of regular points
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (S.isOpen_regularPart.preimage
      (ψ.symm.continuous.comp (isOpenEmbedding_endChart l).continuous)) 0 hreg
    let d : ℂ → Quotient S.fibres := fun v => ψ.symm (endChart l (discMap 0 ρ v))
    have hd : IsOpenEmbedding d := ψ.symm.isOpenEmbedding.comp
      ((isOpenEmbedding_endChart l).comp (isOpenEmbedding_discMap 0 hρ))
    let κ : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
    have hloc : ∀ b, ∃ A ∈ 𝓝 b, ∃ (Φ : M × (ℝ × ℝ) → Circle) (Ψ : (ℝ × ℝ) × Circle → M),
        IsTrivialPullback S.fibreMk (d ∘ κ.symm) A Φ Ψ := by
      intro b
      obtain ⟨A, hA, Φ, Ψ, h⟩ := S.exists_isTrivialPullback_nhds
        (hball (discMap_mem_ball 0 hρ (κ.symm b)))
      have hc : Continuous (d ∘ κ.symm) := hd.continuous.comp κ.symm.continuous
      exact ⟨_, hc.continuousAt.preimage_mem_nhds hA, _, _, h.comp hc⟩
    obtain ⟨Φ, Ψ, hΨ⟩ := exists_isTrivialPullback_univ hloc
    let φ : ℂ × Circle → M := fun q => Ψ (κ q.1, q.2)
    have hφc : Continuous φ := by
      have h : Continuous Ψ := by
        rw [← continuousOn_univ, ← univ_prod_univ]
        exact hΨ.continuousOn_param
      exact h.comp ((κ.continuous.comp continuous_fst).prodMk continuous_snd)
    have hp : ∀ q, S.fibreMk (φ q) = d q.1 := fun q =>
      (hΨ.proj_param _ (mem_univ _) _).trans (by simp)
    have := S.t2Space_fibreSpace
    obtain ⟨he, hr⟩ := isOpenEmbedding_of_comp_eq S.continuous_fibreMk hd hφc hp
      (fun b v w h => by
        simpa [φ, hΨ.coord_param _ (mem_univ _)] using congrArg (fun x => Φ (x, κ b)) h)
      (fun b x hx => ⟨Φ (x, κ b), hΨ.param_coord x (κ b) (mem_univ _) (by simpa using hx)⟩)
    refine ⟨0, 1, φ, ρ, he, isCoprime_one_right, one_ne_zero, hρ, fun a => ?_, ?_,
      fun _ => rfl, fun h => absurd hreg h⟩
    · rw [hp]
      simp [d, tubeProj]
    · rw [hr]
      ext x
      simp only [mem_preimage, mem_range, d]
      exact exists_congr fun v => ψ.symm_apply_eq
  · -- an adapted tube
    obtain ⟨p, q, φ, ρ, hρ, hφ, hφp⟩ := S.exists_adapted_tube hM
      (ψ.symm.isOpenEmbedding.comp (isOpenEmbedding_endChart l))
    have hφp' : ∀ a, ψ (S.fibreMk (φ a)) = endChart l (discMap 0 ρ (tubeProj p q a)) := fun a => by
      rw [hφp, Function.comp_apply, Homeomorph.apply_symm_apply]
    refine ⟨p, q, φ, ρ, hφ.isOpenEmbedding, hφ.isCoprime, hφ.ne_zero, hρ, hφp', ?_,
      fun h => absurd h hreg, fun _ => ?_⟩
    · ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨_, (hφp' a).symm⟩
      · rintro ⟨v, hv⟩
        obtain ⟨a, rfl⟩ := tubeProj_surjective (p := p) hφ.ne_zero v
        exact hφ.mem_range a (S.fibreMk_eq_iff.1 (ψ.injective ((hφp' a).trans hv)))
    · by_contra hq
      obtain rfl : q = 1 := by have := hφ.ne_zero; omega
      have h := hφ.mem_regularPart ((0, 1) : ℂ × Circle)
      rw [hφp, (tubeProj_eq_zero_iff (p := p) one_ne_zero).2 rfl, discMap_zero] at h
      exact hreg h

end Manifold3
