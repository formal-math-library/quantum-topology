/-
The Conley–Zehnder index of a closed Reeb orbit in two frames.
-/
import Canon.Lemmas.EmbeddedContact.FramedFlow
import Canon.Lemmas.EmbeddedContact.FrameTurns

/-!
# The Conley–Zehnder index and the trivialisation

The index of the `k`-fold cover of a closed Reeb orbit depends on the trivialisation of the contact
planes: a frame that makes `w` turns with respect to another one has an index smaller by `2 k w`.
It does not depend on the point of the orbit from which the flow is read.

## Main results

* `EmbeddedContact.HasOrbitIndex.eq_sub`: the change of the trivialisation.
* `EmbeddedContact.HasOrbitIndex.unique`: the index in one trivialisation.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Module

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {C : Set M} {k : ℕ} {n n' w : ℤ} {φ : ℝ → M → M}
  {γ : ℝ → M} {T : ℝ}

/-- A field that frames an orbit gives positive frames, for a complex structure on the planes. -/
theorem isPositiveFrame_of_isFrameOn (hJ : ∀ x v, α x (fun _ => J x v) = 0)
    (h : IsFrameOn α ψ C)
    (hpos : ∀ y ∈ C, 0 < Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)]) :
    ∀ y ∈ C, IsPositiveFrame α J ψ y := fun y hy =>
  ⟨(GaugeAnalysis.covector_apply _ _).trans (h y hy).1, (GaugeAnalysis.covector_apply _ _).trans (hJ y _),
    (hpos y hy).trans_eq (GaugeAnalysis.bilinear_apply _ _ _).symm⟩

/-- Two fields in the contact plane, one of them in a positive frame, have a direction. -/
theorem isFrameDirection_frameCoord (hα : Manifold3.IsContactForm o α) {x : M}
    (h : IsPositiveFrame α J ψ x) (h' : GaugeAnalysis.formAt α x (ψ' x) = 0)
    (h0 : frameCoord α J ψ x (ψ' x) ≠ 0) :
    IsFrameDirection α x (ψ x) (ψ' x) (Circle.exp (frameCoord α J ψ x (ψ' x)).arg) := by
  refine ⟨‖frameCoord α J ψ x (ψ' x)‖, J x (ψ x), norm_pos_iff.2 h0, h.right, h.pos, ?_⟩
  refine (planeVector_planeCoord (GaugeAnalysis.isContactPair hα x) finrank_euclideanSpace_fin
    h.pos.ne' h.left h.right h').symm.trans (planeVector_eq_norm_smul _ _ _)

variable [T2Space M]

section

variable (hα : Manifold3.IsContactForm o α) (hφ : Manifold3.IsReebFlow α φ)
  (hγ : Manifold3.IsReebOrbit α γ T) (h : ∀ y ∈ range γ, IsPositiveFrame α J ψ y)

include hα hφ hγ

theorem flow_orbit (t r : ℝ) : φ t (γ r) = γ (t + r) :=
  Manifold3.Reeb.flow_trajectory hα hφ hγ.2.1 t r

include h

theorem isPositiveFrame_flow_orbit (t r : ℝ) : IsPositiveFrame α J ψ (φ t (γ r)) :=
  flow_orbit hα hφ hγ t r ▸ h _ (mem_range_self _)

/-- The linearised flow along an orbit keeps the orientation. -/
theorem det_framedFlow_orbit_pos (t r : ℝ) : 0 < (framedFlow α J ψ φ (γ r) t).det :=
  have hf := isPositiveFrame_flow_orbit hα hφ hγ h t r
  (mul_pos_iff_of_pos_right hf.pos).1 ((h _ (mem_range_self r)).pos.trans_eq
    (det_framedFlow hα hφ (h _ (mem_range_self r)) hf).symm)

variable (h₁ : ContinuousOn (fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) M)) (range γ))
  (h₂ : ContinuousOn (fun y => (⟨y, J y (ψ y)⟩ : TangentBundle (𝓡 3) M)) (range γ))

include h₁ h₂

/-- The linearised flow along an orbit is continuous in the starting point and the time. -/
theorem continuous_framedFlow_orbit :
    Continuous fun p : ℝ × ℝ => framedFlow α J ψ φ (γ p.1) p.2 := by
  have hg : Continuous fun p : ℝ × ℝ => γ p.1 := hγ.2.1.1.continuous.comp continuous_fst
  have hg' : Continuous fun p : ℝ × ℝ => φ p.2 (γ p.1) :=
    hφ.1.continuous.comp (continuous_snd.prodMk hg)
  have hm : ∀ p : ℝ × ℝ, φ p.2 (γ p.1) ∈ range γ := fun p =>
    flow_orbit hα hφ hγ p.2 p.1 ▸ mem_range_self _
  exact continuous_framedFlow hα.1 hφ continuous_snd
    (h₁.comp_continuous hg fun p => mem_range_self _)
    (h₂.comp_continuous hg fun p => mem_range_self _) (h₁.comp_continuous hg' hm)
    (h₂.comp_continuous hg' hm) fun p => isPositiveFrame_flow_orbit hα hφ hγ h _ _

/-- **The starting point.**  The index of a cover in a frame is the same from every point of the
orbit. -/
theorem conleyZehnderIndex_framedFlow_eq
    (hnd : ∀ v, framedFlow α J ψ φ (γ 0) (k * T) v = v → v = 0) (a : ℝ) :
    Manifold3.conleyZehnderIndex (framedFlow α J ψ φ (γ 0)) (k * T) =
      Manifold3.conleyZehnderIndex (framedFlow α J ψ φ (γ a)) (k * T) := by
  have hback : ∀ r, φ (k * T) (γ r) = γ r := fun r => by
    rw [flow_orbit hα hφ hγ, add_comm]
    exact hγ.2.2.1.nat_mul k r
  have hf : ∀ r, IsPositiveFrame α J ψ (γ r) := fun r => h _ (mem_range_self r)
  have hf' := isPositiveFrame_flow_orbit hα hφ hγ h
  have hdet := det_framedFlow_orbit_pos hα hφ hγ h
  have key := Manifold3.conleyZehnderIndex_eq_of_family
    (Ψ := fun s t => framedFlow α J ψ φ (γ (a * s)) t) (T := k * T)
    (mul_nonneg k.cast_nonneg hγ.1.le)
    ((continuous_framedFlow_orbit hα hφ hγ h h₁ h₂).comp
      (g := fun p : ℝ × ℝ => framedFlow α J ψ φ (γ p.1) p.2)
      (f := fun p : ℝ × ℝ => (a * p.1, p.2)) (by fun_prop)).continuousOn (fun s _ t _ => hdet t _)
    (fun s _ => framedFlow_zero hα hφ (hf _)) (fun s _ => ?_) fun s _ v hv => ?_
  · simpa using key
  · have h3 := det_framedFlow hα hφ (hf (a * s)) (hf' (k * T) (a * s))
    rw [hback] at h3
    exact mul_right_cancel₀ (hf _).pos.ne' (h3.trans (one_mul _).symm)
  · have hA : φ (a * s) (γ 0) = γ (a * s) := by rw [flow_orbit hα hφ hγ, add_zero]
    let A := LinearMap.equivOfDetNeZero (framedFlow α J ψ φ (γ 0) (a * s) : ℂ →ₗ[ℝ] ℂ)
      (hdet (a * s) 0).ne'
    obtain ⟨u, rfl⟩ := A.surjective v
    have e₁ := framedFlow_add hα hφ (hf 0) (hf' (a * s) 0) (k * T) u
    have e₂ := framedFlow_add hα hφ (hf 0) (hf' (k * T) 0) (a * s) u
    rw [hA] at e₁
    rw [hback, add_comm] at e₂
    rw [hnd u (A.injective (e₂.symm.trans (e₁.trans hv))), map_zero]

end

/-- **The change of the trivialisation.**  If over the orbit the field `ψ'` makes `w` turns with
respect to `ψ`, the index of the `k`-fold cover is smaller by `2 k w` in the frame of `ψ'`. -/
theorem HasOrbitIndex.eq_sub [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (h : HasOrbitIndex α J ψ C k n)
    (h' : HasOrbitIndex α J ψ' C k n') (hw : HasFrameTurns α ψ ψ' C w) : n' = n - 2 * (k * w) := by
  obtain ⟨-, hf, hp, h₁, h₂, φ, γ, T, hφ, hγ, hC, hnd, rfl⟩ := h
  obtain ⟨-, hf', hp', h₁', h₂', φ', γ', T', hφ', hγ', hC', -, rfl⟩ := h'
  obtain rfl := Manifold3.Reeb.flow_unique hα hφ hφ'
  obtain ⟨rfl, a, ha⟩ := exists_eq_shift hα hγ hγ' (hC.trans hC'.symm)
  subst hC'
  have hP := isPositiveFrame_of_isFrameOn hJ.2.2.1 hf hp
  have hP' := isPositiveFrame_of_isFrameOn hJ.2.2.1 hf' hp'
  have h0 : γ' 0 = γ a := by rw [ha, add_zero]
  rw [conleyZehnderIndex_framedFlow_eq hα hφ hγ (hC ▸ hP) (hC ▸ h₁) (hC ▸ h₂) hnd a, ← h0]
  let c : M → ℂ := fun y => frameCoord α J ψ y (ψ' y)
  have hγc : Continuous γ' := hγ'.2.1.1.continuous
  have hm : ∀ t, γ' t ∈ range γ' := mem_range_self
  have hc : Continuous fun t => c (γ' t) := continuous_frameCoord hα.1 (h₁.comp_continuous hγc hm)
    (h₂.comp_continuous hγc hm) (h₁'.comp_continuous hγc hm) fun t => hP _ (hm t)
  have hc0 : ∀ t, c (γ' t) ≠ 0 := fun t ht => (hf' _ (hm t)).2 <| by
    have e := planeVector_planeCoord (GaugeAnalysis.isContactPair hα (γ' t)) finrank_euclideanSpace_fin
      (hP _ (hm t)).pos.ne' (hP _ (hm t)).left (hP _ (hm t)).right (hP' _ (hm t)).left
    exact e.symm.trans ((congrArg _ ht).trans (map_zero _))
  obtain ⟨w', D, hD, hDw⟩ := Circle.exists_hasTurns
    (f := fun t => Circle.exp (c (γ' (T' * t))).arg)
    (ContinuousLog.continuousOn_exp_arg.comp_continuous
      (hc.comp (continuous_const.mul continuous_id)) fun t => hc0 _) fun t => by
      have : γ' (T' * (t + 1)) = γ' (T' * t) := by rw [mul_add, mul_one, hγ'.2.2.1]
      exact congrArg (fun y => Circle.exp (c y).arg) this
  obtain rfl : w' = w := HasFrameTurns.unique hα ⟨γ', T', _, hγ', rfl, ⟨D, hD, hDw⟩, fun t =>
    isFrameDirection_frameCoord hα (hP _ (hm _)) (hP' _ (hm _)).left (hc0 _)⟩ hw
  have hDk : ∀ k : ℕ, D k = D 0 + k * w' * (2 * Real.pi) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, hDw, ih]
      ring
  have hT := hγ'.1
  have hmove : ∀ t, φ t (γ' 0) = γ' t := fun t => by rw [flow_orbit hα hφ hγ', add_zero]
  refine (Manifold3.conleyZehnderIndex_of_mul_eq (c := fun t => c (γ' t)) (D := fun t => D (t / T'))
    (m := k * w') (mul_nonneg k.cast_nonneg hT.le)
    ((continuous_framedFlow_orbit hα hφ hγ' hP h₁ h₂).comp
      (g := fun p : ℝ × ℝ => framedFlow α J ψ φ (γ' p.1) p.2)
      (f := fun t : ℝ => (0, t)) (by fun_prop)).continuousOn
    (fun t _ => (LinearMap.equivOfDetNeZero (framedFlow α J ψ φ (γ' 0) t : ℂ →ₗ[ℝ] ℂ)
      (det_framedFlow_orbit_pos hα hφ hγ' hP t 0).ne').injective)
    (by fun_prop) (fun t _ => ?_) ?_ fun t _ v => ?_)
  · refine ⟨‖c (γ' t)‖, norm_pos_iff.2 (hc0 t), ?_⟩
    have e : Circle.exp (D (t / T')) = Circle.exp (c (γ' t)).arg :=
      (hD _).trans (by dsimp only; rw [mul_div_cancel₀ _ hT.ne'])
    rw [← Circle.coe_exp, e, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  · rw [mul_div_cancel_right₀ _ hT.ne', zero_div, hDk]
    push_cast
    ring
  · have hmem : ∀ y ∈ ({γ' 0, φ t (γ' 0)} : Set M), y ∈ range γ' := by
      rintro y (rfl | rfl)
      exacts [hm 0, hmove t ▸ hm t]
    exact (congrArg (fun y => c y * framedFlow α J ψ' φ (γ' 0) t v) (hmove t).symm).trans
      (frameCoord_mul_framedFlow hα hφ (fun y hy => hP y (hmem y hy))
        (fun y hy => (hJ.2.2.2 y _ (hf y (hmem y hy)).1).1) (fun y hy => hP' y (hmem y hy)) v)

/-- A cover of a closed orbit has one index in each trivialisation. -/
theorem HasOrbitIndex.unique [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (h : HasOrbitIndex α J ψ C k n)
    (h' : HasOrbitIndex α J ψ C k n') : n = n' := by
  obtain ⟨-, hf, hp, -, -, -, γ, T, -, hγ, rfl, -⟩ := id h
  have hP := isPositiveFrame_of_isFrameOn hJ.2.2.1 hf hp
  have e : ∀ v v' : EuclideanSpace ℝ (Fin 3),
      v = (1 : ℝ) • (((1 : Circle) : ℂ).re • v + ((1 : Circle) : ℂ).im • v') := by simp
  have hw : HasFrameTurns α ψ ψ (range γ) 0 := ⟨γ, T, 1, hγ, rfl, ⟨0, by simp, by simp⟩, fun t =>
    ⟨1, J _ (ψ _), one_pos, (hP _ (mem_range_self _)).right, (hP _ (mem_range_self _)).pos, e _ _⟩⟩
  simpa using (h.eq_sub hα hJ h' hw).symm

end EmbeddedContact

end
