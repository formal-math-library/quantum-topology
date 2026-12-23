/-
Curves in an annulus that is crossed by an arc of a given curve.
-/
import Canon.Trisection.Proofs.Move.BlockCurves

/-!
# Curves in a crossed annulus

A curve that meets an annulus in one fibre is vertical where it meets a circle of the annulus
that runs once round it as a graph, so it crosses this circle once and transversely.

## Main results

* `HandleCalculus.exists_graphCurve`: the circles.
* `HandleCalculus.exists_vertical_velocity`: the crossings.
-/

open Set Function Filter Module Metric Canon Canon.CodeValue
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HandleCalculus

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {A : Circle × ℝ → F}

/-- A function that grows by one over the unit grows by integers over integers. -/
theorem apply_add_int_of_apply_add_one {φ : ℝ → ℝ} (h1 : ∀ x, φ (x + 1) = φ x + 1) (x : ℝ)
    (m : ℤ) : φ (x + m) = φ x + m := by
  have := (show Periodic (fun x => φ x - x) 1 from fun x => by simp only [h1]; ring).int_mul m x
  simp only [mul_one] at this
  linarith

/-- If it is continuous, it takes every value. -/
theorem surjective_of_apply_add_one {φ : ℝ → ℝ} (h1 : ∀ x, φ (x + 1) = φ x + 1)
    (hc : Continuous φ) : Surjective φ := fun y => by
  have h := apply_add_int_of_apply_add_one h1 0 ⌊y - φ 0⌋
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by simp) hc.continuousOn
    (show y ∈ Icc (φ (0 + ⌊y - φ 0⌋)) (φ (0 + ⌊y - φ 0⌋ + 1)) by
      rw [h1, h]
      constructor <;> linarith [Int.floor_le (y - φ 0), Int.lt_floor_add_one (y - φ 0)])
  exact ⟨x, hx⟩

/-- If its derivative is positive, it takes integral differences at integral differences only. -/
theorem eq_add_int_of_apply_eq_add_int {φ : ℝ → ℝ} (h1 : ∀ x, φ (x + 1) = φ x + 1)
    (hd : ∀ x, 0 < deriv φ x) {x y : ℝ} {m : ℤ} (h : φ y = φ x + m) : y = x + m :=
  (strictMono_of_deriv_pos hd).injective (h.trans (apply_add_int_of_apply_add_one h1 x m).symm)

/-- A circle which runs once round the annulus as a graph over the angle. -/
theorem exists_graphCurve
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)) {φ η : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hη : ContDiff ℝ ∞ η) (hφ1 : ∀ x, φ (x + 1) = φ x + 1) (hη1 : ∀ x, η (x + 1) = η x)
    (hd : ∀ x, 0 < deriv φ x) (hI : ∀ x, η x ∈ Icc (0 : ℝ) 1) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, (∀ x, γ x = turnChart A (φ x, η x)) ∧
      ∀ x, γ.velocity x = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (φ x, η x)
        (deriv φ x, deriv η x) := by
  have hv : ∀ x, (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun x => turnChart A (φ x, η x)) x) 1 =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (φ x, η x) (deriv φ x, deriv η x) :=
    fun x => by
    have hdx : HasDerivAt (fun x => (φ x, η x)) (deriv φ x, deriv η x) x :=
      ((hφ.differentiable (by simp) x).hasDerivAt).prodMk
        (hη.differentiable (by simp) x).hasDerivAt
    have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) x (g := turnChart A)
      (f := fun x => (φ x, η x))
      ((isLocalDiffeomorphAt_turnChart hA (q := (φ x, η x)) (hI x)).mdifferentiableAt (by simp))
      hdx.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hdx.hasFDerivAt.fderiv] at hc
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) hc).trans ?_
    exact congrArg (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (φ x, η x)) (one_smul ℝ _)
  refine ⟨{ toFun := fun x => turnChart A (φ x, η x)
            contMDiff_toFun := fun x => ?_
            periodic := fun x => ?_
            injective_mod := fun x y e => ?_
            immersion := fun x e => ?_ }, fun _ => rfl, hv⟩
  · exact ContMDiffAt.comp (g := turnChart A) (f := fun x => (φ x, η x)) x
      (isLocalDiffeomorphAt_turnChart hA (q := (φ x, η x)) (hI x)).contMDiffAt
      (hφ.prodMk hη).contMDiff.contMDiffAt
  · show A (Circle.exp (2 * π * φ (x + 1)), η (x + 1)) = A (Circle.exp (2 * π * φ x), η x)
    rw [hφ1, hη1, mul_add, mul_one, Circle.periodic_exp]
  · have := congrArg Prod.fst (hAi ⟨mem_univ _, hI x⟩ ⟨mem_univ _, hI y⟩ e)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 this.symm
    refine ⟨m, eq_add_int_of_apply_eq_add_int hφ1 hd ?_⟩
    have h2 : (0 : ℝ) < 2 * π := by positivity
    nlinarith [hm, h2]
  · have := congrArg Prod.fst ((bijective_differential_turnChart hA
      (q := (φ x, η x)) (hI x)).1 (((hv x).symm.trans e).trans (map_zero _).symm))
    exact (hd x).ne' this

/-- The curve meets the annulus only at angle zero. -/
theorem exists_int_of_apply_eq_turnChart (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1))
    {a : SimpleClosedCurve (𝓡 2) F}
    (ha : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ a.range = A '' ({1} ×ˢ Icc (0 : ℝ) 1)) {t : ℝ}
    {q : ℝ × ℝ} (hq : q.2 ∈ Icc (0 : ℝ) 1) (h : a t = turnChart A q) : ∃ m : ℤ, q.1 = m := by
  obtain ⟨⟨z, r⟩, ⟨rfl, hr⟩, hz⟩ := ha.le ⟨⟨_, ⟨mem_univ _, hq⟩, h.symm⟩, mem_range_self t⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (congrArg Prod.fst
    (hAi ⟨mem_univ _, hr⟩ ⟨mem_univ _, hq⟩ (hz.trans h))).symm
  have h2 : (0 : ℝ) < 2 * π := by positivity
  exact ⟨m, by nlinarith⟩

variable [T2Space F]

/-- There its velocity is vertical. -/
theorem exists_vertical_velocity
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)) {a : SimpleClosedCurve (𝓡 2) F}
    (ha : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ a.range = A '' ({1} ×ˢ Icc (0 : ℝ) 1)) {t h : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) (hat : a t = turnChart A (0, h)) :
    ∃ c : ℝ, c ≠ 0 ∧
      a.velocity t = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (0, h) (0, c) := by
  obtain ⟨t₀, t₁, H, hlt, -, hHc, -, hval, hends⟩ := exists_arcTimes hA hAi a ha
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc t₀ t₁, H u = h := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact intermediate_value_Icc hlt.le hHc (by rwa [e₀, e₁])
    · exact intermediate_value_Icc' hlt.le hHc (by rwa [e₀, e₁])
  obtain ⟨m, rfl⟩ := a.injective_mod u t ((hval u hu).symm.trans hat.symm)
  obtain ⟨c, hc, -, hv⟩ := exists_velocity_of_segment hA a (uniqueDiffOn_Icc hlt u hu)
    (hHc u hu) rfl hh (eventually_of_mem self_mem_nhdsWithin hval) (hval u hu)
  exact ⟨c, hc, (a.velocity_add_int u m).trans hv⟩

/-- A linear map onto the space `V` takes two vectors of the plane, one vertical and one not, to
vectors that span `V`. -/
private theorem span_pair_eq_top {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {L : ℝ × ℝ →L[ℝ] V} (hL : Surjective L) {c p q : ℝ} (hc : c ≠ 0) (hp : p ≠ 0) :
    Submodule.span ℝ {L (0, c), L (p, q)} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := hL v
  refine Submodule.mem_span_pair.2 ⟨(y - x / p * q) / c, x / p, ?_⟩
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext
  · simp [hp]
  · simp [hc]

/-- The curve crosses a circle which runs once round the annulus as a graph once, and
transversely. -/
theorem isTransverse_graphCurve
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1)) {a : SimpleClosedCurve (𝓡 2) F}
    (ha : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ a.range = A '' ({1} ×ˢ Icc (0 : ℝ) 1)) {φ η : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφ1 : ∀ x, φ (x + 1) = φ x + 1) (hd : ∀ x, 0 < deriv φ x)
    (hI : ∀ x, η x ∈ Icc (0 : ℝ) 1) {γ : SimpleClosedCurve (𝓡 2) F}
    (hγ : ∀ x, γ x = turnChart A (φ x, η x))
    (hγv : ∀ x, γ.velocity x = differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (turnChart A) (φ x, η x)
      (deriv φ x, deriv η x)) :
    a.IsTransverse γ ∧ ∀ s t, a s = γ t → ∃ m : ℤ, t = m := by
  have hone : ∀ s t, a s = γ t → ∃ m : ℤ, t = m := fun s t h => by
    obtain ⟨m, hm⟩ := exists_int_of_apply_eq_turnChart hAi ha (hI t) (h.trans (hγ t))
    exact ⟨m, (eq_add_int_of_apply_eq_add_int hφ1 hd (hm.trans
      (by rw [hφ0, zero_add] : (m : ℝ) = φ 0 + m))).trans (zero_add _)⟩
  refine ⟨fun s t h => ?_, hone⟩
  obtain ⟨m, rfl⟩ := hone s t h
  have hm : γ m = γ 0 := by simpa using γ.periodic.int_mul m 0
  obtain ⟨c, hc, hv⟩ := exists_vertical_velocity hA hAi ha (hI 0)
    (h.trans (hm.trans ((hγ 0).trans (by rw [hφ0]))))
  have hm' := γ.velocity_add_int 0 m
  rw [zero_add] at hm'
  rw [hm', hv, hγv, hφ0]
  exact span_pair_eq_top (bijective_differential_turnChart hA (hI 0)).2 hc (hd 0).ne'

end HandleCalculus

end
