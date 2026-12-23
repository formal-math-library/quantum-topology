/-
Ends of curves in the coordinates of covers of the orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.TubeCover
import Canon.Lemmas.EmbeddedContact.Ends.Winding

/-!
# Ends in the coordinates of covers

An end at the `m`-fold cover of a closed orbit, a graph over the cylinder of height and angle in
the coordinates of this cover, gives `m` graphs in those of the cover of degree `m b`: the strands
of the end.  The operators of the covers and their eigenvectors are related in the same way.

## Main definitions

* `EmbeddedContact.Ends.coveredMap m b k u`: the half-cylinder `u` in the coordinates of the cover
  of degree `m b`, from the strand with number `k` on.
* `EmbeddedContact.Ends.coveredLoop b c e`: the loop `e`, run through `b` times from `c` on.

## Main results

* `EmbeddedContact.Ends.IsHalfCylinder.cover`, `EmbeddedContact.Ends.IsSheet.cover`: half-cylinders
  and graphs in the coordinates of covers.
* `EmbeddedContact.Ends.loopOperator_coveredLoop`: eigenvectors for covers.
* `EmbeddedContact.Ends.injective_loopOperator_pulledBack`: nondegenerate covers.
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {m b : ℕ} {s₀ : ℝ} {u : ℝ × ℝ → ℝ × ℝ × ℂ}
  {h : ℝ × ℝ → ℂ}

/-- The half-cylinder `u` in the coordinates of the `m`-fold cover of an orbit, read in those of the
cover of degree `m * b`: it runs `b` times through the angle, from the strand with number `k` on. -/
def coveredMap (m b k : ℕ) (u : ℝ × ℝ → ℝ × ℝ × ℂ) (z : ℝ × ℝ) : ℝ × ℝ × ℂ :=
  ((u (b * z.1, b * z.2 + k / m)).1 / b, ((u (b * z.1, b * z.2 + k / m)).2.1 - k / m) / b,
    (u (b * z.1, b * z.2 + k / m)).2.2)

theorem tendsto_mul_add (hb : 0 < b) (c : ℝ) : Tendsto (fun z : ℝ × ℝ => (b * z.1, b * z.2 + c))
    (comap Prod.fst atTop) (comap Prod.fst atTop) :=
  tendsto_comap_iff.2 ((tendsto_id.const_mul_atTop (Nat.cast_pos.2 hb)).comp tendsto_comap)

theorem fderiv_coveredMap (hb : 0 < b) {k : ℕ} {z : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u (b * z.1, b * z.2 + k / m)) (v : ℝ × ℝ) :
    fderiv ℝ (coveredMap m b k u) z v =
      ((fderiv ℝ u (b * z.1, b * z.2 + k / m) v).1,
        (fderiv ℝ u (b * z.1, b * z.2 + k / m) v).2.1,
        b * (fderiv ℝ u (b * z.1, b * z.2 + k / m) v).2.2) := by
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have hA : HasFDerivAt (fun z : ℝ × ℝ => ((b : ℝ) * z.1, (b : ℝ) * z.2 + k / m))
      ((b : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) z := by
    refine ((((b : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt (x := z)).add_const
      ((0 : ℝ), (k / m : ℝ))).congr_of_eventuallyEq (.of_forall fun z => ?_)
    ext <;> simp
  have h₁ := hu.hasFDerivAt.comp z hA
  have h₂ : HasFDerivAt (coveredMap m b k u) _ z := (h₁.fst.mul_const (b : ℝ)⁻¹).prodMk
    (((h₁.snd.fst.sub_const (k / m : ℝ)).mul_const (b : ℝ)⁻¹).prodMk h₁.snd.snd)
  rw [h₂.fderiv]
  simp [hb']

/-- A half-cylinder near a cover of an orbit in the coordinates of a cover of higher degree. -/
theorem IsHalfCylinder.cover (hK : IsTubeStructure K) (hm : 0 < m) (hb : 0 < b)
    (hu : IsHalfCylinder (pulledBack m K) s₀ u) (k : ℕ) :
    IsHalfCylinder (pulledBack (m * b : ℕ) K) (s₀ / b) (coveredMap m b k u) := by
  have hb' : (0 : ℝ) < b := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hz (z : ℝ × ℝ) (h : s₀ / b < z.1) : s₀ < b * z.1 := by rwa [div_lt_iff₀' hb'] at h
  refine ⟨?_, fun z h => ?_, fun s t hs => ?_, ?_⟩
  · have h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => u (b * z.1, b * z.2 + k / m)) {z | s₀ / b < z.1} :=
      hu.contDiffOn.comp (f := fun z : ℝ × ℝ => ((b : ℝ) * z.1, (b : ℝ) * z.2 + k / m))
        (by fun_prop) hz
    exact (h₁.fst.div_const _).prodMk (((h₁.snd.fst.sub contDiffOn_const).div_const _).prodMk
      h₁.snd.snd)
  · have hd : DifferentiableAt ℝ u (b * z.1, b * z.2 + k / m) :=
      (hu.contDiffOn.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (hz z h))).differentiableAt (by simp)
    have h₁ := hu.holomorphic (b * z.1, b * z.2 + k / m) (hz z h)
    rw [fderiv_coveredMap hb hd, fderiv_coveredMap hb hd, pulledBack_apply, stretch_apply,
      stretch_apply]
    rw [pulledBack_apply, stretch_apply, stretch_apply] at h₁
    set X := fderiv ℝ u (b * z.1, b * z.2 + k / m) (1, 0)
    set Y := fderiv ℝ u (b * z.1, b * z.2 + k / m) (0, 1)
    set p := u (b * z.1, b * z.2 + k / m) with hp
    have e₁ : K (((m * b : ℕ) : ℤ) * (coveredMap m b k u z).2.1, (coveredMap m b k u z).2.2) =
        K ((m : ℤ) * p.2.1, p.2.2) := by
      have h₂ : Function.Periodic (fun θ => K (θ, p.2.2)) 1 := fun θ => hK.periodic θ p.2.2
      refine Eq.trans ?_ (h₂.sub_nat_mul_eq k (x := (m : ℤ) * p.2.1))
      simp only [coveredMap, ← hp]
      congr 2
      push_cast
      field_simp
    have e₂ : ((((m * b : ℕ) : ℤ) * Y.1, ((m * b : ℕ) : ℤ) * Y.2.1, b * Y.2.2) : ℝ × ℝ × ℂ) =
        (b : ℝ) • ((m : ℤ) * Y.1, (m : ℤ) * Y.2.1, Y.2.2) := by
      ext <;> simp <;> ring
    rw [e₁, e₂, map_smul]
    set q := K ((m : ℤ) * p.2.1, p.2.2) ((m : ℤ) * Y.1, (m : ℤ) * Y.2.1, Y.2.2)
    obtain ⟨h₂, h₃, h₄⟩ : X.1 + (m : ℝ)⁻¹ * q.1 = 0 ∧ X.2.1 + (m : ℝ)⁻¹ * q.2.1 = 0 ∧
        X.2.2 + q.2.2 = 0 := by
      simpa [Prod.ext_iff] using h₁
    have h₅ (x : ℝ) : (b : ℝ)⁻¹ * (m : ℝ)⁻¹ * (b * x) = (m : ℝ)⁻¹ * x := by field_simp
    ext1
    · simp [h₅, h₂]
    ext1
    · simp [h₅, h₃]
    · simp [← mul_add, h₄]
  · have h₁ (n : ℕ) : u (b * s, b * t + k / m + n) =
        u (b * s, b * t + k / m) + (0, (n : ℝ), 0) := by
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        rw [← add_assoc, hu.map_add_one _ _ (hz (s, t) hs), ih, add_assoc]
        simp
    have h₂ := h₁ b
    rw [show (b : ℝ) * t + k / m + b = b * (t + 1) + k / m by ring] at h₂
    simp only [coveredMap, h₂]
    ext <;> simp
    field_simp
    ring
  · have h₁ : Continuous fun x : ℝ × ℂ => (x.1 / (b : ℝ), x.2) := by fun_prop
    refine (((h₁.tendsto 0).comp (hu.tendsto.comp (tendsto_mul_add hb (k / m)))).congr
      fun z => ?_).trans (by simp)
    ext1
    · simp [coveredMap]
      field_simp
      ring
    · simp [coveredMap]

/-- The graph of an end in the coordinates of a cover of higher degree. -/
theorem IsSheet.cover (hb : 0 < b) (hh : IsSheet u h) (k : ℕ) :
    IsSheet (coveredMap m b k u) fun z => h (b * z.1, b * z.2 + k / m) := by
  have hb' : (0 : ℝ) < b := by positivity
  obtain ⟨σ₀, hσ⟩ := hh.exists_periodic
  refine ⟨⟨σ₀ / b, fun σ τ h₀ => ?_⟩, ?_, fun s₀ => ?_⟩
  · rw [div_lt_iff₀' hb'] at h₀
    have h₁ : Function.Periodic (fun τ => h (b * σ, τ)) 1 := fun τ => hσ _ τ h₀
    have h₂ := h₁.nat_mul b (b * τ + k / m)
    rwa [mul_one, add_right_comm, ← mul_add_one] at h₂
  · filter_upwards [(tendsto_mul_add hb (k / m)).eventually hh.eventually_eq] with z hz
    simp only [coveredMap, hz]
    congr 2 <;> field_simp
    ring
  · filter_upwards [(tendsto_mul_add hb (k / m)).eventually (hh.eventually_exists (b * s₀))]
      with y hy
    obtain ⟨z, hz, hzu⟩ := hy
    refine ⟨(z.1 / b, (z.2 - k / m) / b), by rwa [lt_div_iff₀' hb'], ?_⟩
    have e : ((b : ℝ) * (z.1 / b), (b : ℝ) * ((z.2 - k / m) / b) + k / m) = z := by
      ext <;> field_simp
      ring
    simp only [coveredMap, e, hzu]
    ext <;> simp
    · field_simp
    · field_simp

/-- The cylinder over the orbit. -/
theorem isHalfCylinder_cylinder (hK : IsTubeStructure K) :
    IsHalfCylinder K 0 fun z => (z.1, z.2, 0) where
  contDiffOn := by fun_prop
  holomorphic z _ := by
    have h : HasFDerivAt (fun z : ℝ × ℝ => ((z.1, z.2, 0) : ℝ × ℝ × ℂ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) z :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const 0 z))
    have h₁ := hK.apply_apply (z.2, 0) (1, 0, 0)
    rw [hK.apply_height] at h₁
    rw [h.fderiv]
    simp [h₁]
  map_add_one s t _ := by simp
  tendsto := by simp

theorem isSheet_cylinder : IsSheet (fun z => (z.1, z.2, 0)) 0 where
  exists_periodic := ⟨0, fun _ _ _ => rfl⟩
  eventually_eq := .of_forall fun _ => rfl
  eventually_exists s₀ := ((eventually_gt_atTop s₀).comap Prod.fst).mono fun z hz => ⟨z, hz, rfl⟩

/-- The loop `e`, run through `b` times from `c` on. -/
def coveredLoop (b : ℕ) (c : ℝ) (e : loops) : loops :=
  ⟨fun t => (e : ℝ → ℂ) (b * t + c), (contDiff_loop e).comp (by fun_prop), fun t => by
    have h := (periodic_loop e).nat_mul b (b * t + c)
    rwa [mul_one, add_right_comm, ← mul_add_one] at h⟩

variable {S S' : ℝ → ℂ →L[ℝ] ℂ} {Φ : ℝ → ℂ →L[ℝ] ℂ}

/-- Eigenvectors of the operator of an orbit give eigenvectors for its covers. -/
theorem loopOperator_coveredLoop (hS : IsSymmetricLoop S) (hS' : IsSymmetricLoop S') {c : ℝ}
    (h : ∀ t, S' t = (b : ℝ) • S (b * t + c)) {e : loops} {μ : ℝ} (he : loopOperator hS e = μ • e) :
    loopOperator hS' (coveredLoop b c e) = (b * μ) • coveredLoop b c e := by
  refine Subtype.ext (funext fun t => ?_)
  have h₁ : deriv (coveredLoop b c e : ℝ → ℂ) t = (b : ℝ) • deriv (e : ℝ → ℂ) (b * t + c) :=
    (deriv_comp_mul_left (b : ℝ) (fun t => (e : ℝ → ℂ) (t + c)) t).trans (by
      rw [deriv_comp_add_const])
  have h₂ := congrArg (fun f : loops => (f : ℝ → ℂ) (b * t + c)) he
  have h₃ : (coveredLoop b c e : ℝ → ℂ) t = (e : ℝ → ℂ) (b * t + c) := rfl
  simp only [loopOperator_apply, Submodule.coe_smul, Pi.smul_apply, real_smul] at h₂ ⊢
  rw [h₁, h, h₃]
  simp
  linear_combination b * h₂

/-- An orbit is nondegenerate if its return map has no fixed vectors. -/
theorem injective_loopOperator_of_flow (hS : IsSymmetricLoop S)
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t)
    (hn : ∀ v, Φ 1 v = v → v = 0) : Function.Injective (loopOperator hS) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h₁ (t : ℝ) := hasDerivAt_eigenvector hS (e := f) (μ := 0) (by rw [hf, zero_smul]) t
  have h₂ := eq_zero_of_apply_eq_zero (x := fun t => (f : ℝ → ℂ) t - Φ t ((f : ℝ → ℂ) 0)) (μ := 0)
    (t := 0) hS (fun t => ((h₁ t).sub (hasDerivAt_flow_apply hΦ _ t)).congr_deriv
      (by simp; ring)) (by simp [h0])
  have h₃ := congrFun h₂ 1
  have h₄ : (f : ℝ → ℂ) 1 = (f : ℝ → ℂ) 0 := by simpa using periodic_loop f 0
  simp only [Pi.zero_apply, h₄, sub_eq_zero] at h₃
  exact Subtype.ext (eq_zero_of_apply_eq_zero hS h₁ (hn _ h₃.symm))

/-- The linearised flow along a cover of the orbit. -/
theorem hasDerivAt_flow_pulledBack (hK : IsTubeStructure K)
    (hΦ : ∀ t, HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t => Φ (m * t)) (I • (normalTerm (pulledBack m K) t).comp (Φ (m * t))) t := by
  refine ((hΦ (m * t)).scomp t ((hasDerivAt_id t).const_mul (m : ℝ))).congr_deriv ?_
  rw [normalTerm_pulledBack hK]
  ext
  simp
  ring

/-- A cover is nondegenerate if its return map has no fixed vectors. -/
theorem injective_loopOperator_pulledBack (hK : IsTubeStructure K)
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t)
    (hn : ∀ v, Φ m v = v → v = 0) (hS : IsSymmetricLoop (normalTerm (pulledBack m K))) :
    Function.Injective (loopOperator hS) :=
  injective_loopOperator_of_flow (Φ := fun t => Φ (m * t)) hS (by simp [h0])
    (hasDerivAt_flow_pulledBack hK hΦ m) (by simpa using hn)

/-- The Conley–Zehnder index after a change of the unit of time. -/
theorem conleyZehnderIndex_comp_mul (hΦ : Continuous Φ) (hi : ∀ t, Function.Injective (Φ t)) {T : ℝ}
    (hT : 0 < T) : conleyZehnderIndex (fun t => Φ (T * t)) 1 = conleyZehnderIndex Φ T := by
  have h : EqOn (turns (fun t => Φ (T * t)) 1) (turns Φ T) (Metric.sphere 0 1) := fun v hv => by
    obtain ⟨φ, hφ, hφv⟩ := exists_argument (Φ := Φ) (v := v) hT.le hΦ.continuousOn fun t _ h =>
      Metric.ne_of_mem_sphere hv one_ne_zero (hi t (h.trans (map_zero _).symm))
    have h₁ : MapsTo (fun t : ℝ => T * t) (Icc 0 1) (Icc 0 T) := fun t ht =>
      ⟨mul_nonneg hT.le ht.1, mul_le_of_le_one_right hT.le ht.2⟩
    rw [turns_eq hT.le hφ hφv, turns_eq (φ := fun t => φ (T * t)) zero_le_one
      (hφ.comp (by fun_prop) h₁) fun t ht => hφv _ (h₁ ht)]
    simp
  rw [conleyZehnderIndex, conleyZehnderIndex, h.image_eq]

end EmbeddedContact.Ends
