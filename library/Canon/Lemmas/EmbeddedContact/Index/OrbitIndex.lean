/-
The Conley–Zehnder indices of closed orbits and their covers.
-/
import Canon.Lemmas.EmbeddedContact.Index.FramedFlow
import Canon.Lemmas.EmbeddedContact.Index.PlanarIndex
import Canon.Lemmas.EmbeddedContact.Index.Turns
import Canon.Lemmas.EmbeddedContact.Stable

/-!
# The indices of closed orbits

All covers of the closed orbits of a nondegenerate contact form have Conley–Zehnder indices.  For
the `k`-fold cover the index falls by `2 k` for every turn of a new frame in the old one.

## Main results

* `EmbeddedContact.exists_hasOrbitIndex`: the indices exist.
* `EmbeddedContact.HasOrbitIndex.eq_sub`: the index in another frame.
-/

open EmbeddedContact.Ends Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x}

omit [T2Space M] in
/-- A smooth field of endomorphisms takes continuous vector fields to continuous ones. -/
theorem IsSmoothEndomorphism.continuousAt_apply (hJ : IsSmoothEndomorphism J) {x : M}
    (hψ : ContinuousAt (fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) M)) x) :
    ContinuousAt (fun y => (⟨y, J y (ψ y)⟩ : TangentBundle (𝓡 3) M)) x := by
  let e := extChartAt (𝓡 3) x
  let A (y : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (tangentCoordChange (𝓡 3) y x y).comp
      ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J y).comp
        (tangentCoordChange (𝓡 3) x y y))
  have he : ∀ᶠ y in 𝓝 x, y ∈ e.source := extChartAt_source_mem_nhds x
  have hA : ContinuousAt A x := by
    have h : ContinuousAt (fun y => A (e.symm (e y))) x :=
      ((hJ x).continuousOn.continuousAt (extChartAt_target_mem_nhds x)).comp
        (continuousAt_extChartAt x)
    exact h.congr (he.mono fun y hy => congrArg A (e.left_inv hy))
  have hψ' := ((FiberBundle.continuousAt_totalSpace _ _).1 hψ).2
  refine (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuousAt_id, (hA.clm_apply hψ').congr
    (he.mono fun y hy => congrArg (fun w => tangentCoordChange (𝓡 3) y x y (J y w)) ?_)⟩
  exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source y))

/-- The indices of the covers of an orbit, read from a parametrisation. -/
theorem exists_hasOrbitIndex_range (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T) (hψC : IsFrameOn α ψ (range γ)) :
    ∃ φ, IsReebFlow α φ ∧ ∀ k : ℕ, 0 < k → HasOrbitIndex α J ψ (range γ) k
      (conleyZehnderIndex (framedFlow α J ψ φ (γ 0)) (k * T)) := by
  obtain ⟨φ, hφ, hn⟩ := hn
  refine ⟨φ, hφ, fun k hk => ⟨hk, hψC, fun y hy => (hJ.2.2.2 y _ (hψC y hy).1).2 (hψC y hy).2,
    hψ.continuous.continuousOn, fun y _ => (IsSmoothEndomorphism.continuousAt_apply hJ.1
      hψ.continuous.continuousAt).continuousWithinAt, φ, γ, T, hφ, hγ, rfl, fun v hv => ?_, rfl⟩⟩
  have hγT : φ (k * T) (γ 0) = γ 0 := by
    rw [flow_trajectory hα hφ hγ.2.1, add_zero, (hγ.2.2.1.nat_mul k).eq]
  have hx : γ 0 ∈ range γ := mem_range_self 0
  have h := frameVector_framedFlow hα hJ hφ hψC hx (t := k * T) (hγT.symm ▸ hx) v
  rw [hv, hγT] at h
  have h₁ := hn (γ 0) (k * T) (mul_pos (Nat.cast_pos.2 hk) hγ.1).ne' hγT _
    (apply_frameVector hα hJ hψC hx v) h.symm
  have h₂ := frameCoord_frameVector hα hJ hψC hx
  rw [← h₂ v, h₁, ← map_zero (frameVector J ψ (γ 0)), h₂]

/-- **Orbits have indices.** -/
theorem exists_hasOrbitIndex (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    {C : Set M} (hC : C ∈ reebOrbits α) (hψC : IsFrameOn α ψ C) {k : ℕ} (hk : 0 < k) :
    ∃ n, HasOrbitIndex α J ψ C k n := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  obtain ⟨φ, -, h⟩ := exists_hasOrbitIndex_range hα hn hJ hψ hγ hψC
  exact ⟨_, h k hk⟩

/-- **The index in another frame.** -/
theorem HasOrbitIndex.eq_sub (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {C : Set M} {k : ℕ} {n n' d : ℤ} (h : HasOrbitIndex α J ψ C k n)
    (h' : HasOrbitIndex α J ψ' C k n') (hd : HasTurns α J ψ ψ' C d) : n' = n - 2 * k * d := by
  obtain ⟨-, hψ, -, hψc, -, φ, γ, T, hφ, hγ, rfl, -, rfl⟩ := h
  obtain ⟨-, hψ', -, -, -, φ', γ', T', hφ', hγ', hC', -, rfl⟩ := h'
  obtain ⟨γ₀, T₀, θ, hγ₀, hC₀, hθ, hq, hθd⟩ := hd
  obtain rfl := Reeb.flow_unique hα hφ hφ'
  obtain ⟨rfl, s, hs⟩ := exists_shift hα hγ hγ' hC'
  obtain ⟨rfl, s₀, hs₀⟩ := exists_shift hα hγ₀ hγ' (hC'.trans hC₀.symm)
  have hx (t : ℝ) : φ t (γ 0) ∈ range γ := flow_trajectory hα hφ hγ.2.1 t 0 ▸ mem_range_self _
  have hx₀ : γ' 0 ∈ range γ := hC' ▸ mem_range_self 0
  have hx' (t : ℝ) : φ t (γ' 0) ∈ range γ :=
    flow_trajectory hα hφ hγ'.2.1 t 0 ▸ hC' ▸ mem_range_self _
  have hkT : φ (k * T') (γ 0) = γ 0 := by
    rw [flow_trajectory hα hφ hγ.2.1, add_zero, (hγ.2.2.1.nat_mul k).eq]
  have hs' : φ s (γ 0) = γ' 0 := by rw [flow_trajectory hα hφ hγ.2.1, add_zero, hs, zero_add]
  let q (y : M) : ℂ := frameCoord α J ψ y (ψ' y)
  have hq0 {y : M} (hy : y ∈ range γ) : q y ≠ 0 :=
    frameCoord_ne_zero hα hJ (hψ y hy) (hψ' y hy).1 (hψ' y hy).2
  have hw : HasWinding (fun t => q (φ t (γ' 0))) (k * T') (k * d) := by
    have h : HasWinding (fun t => q (γ₀ t)) T' d :=
      ⟨fun t => hq0 (hC₀ ▸ mem_range_self t), θ, hθ, hq, hθd⟩
    have e (t : ℝ) : φ t (γ' 0) = γ₀ (t + s₀) := by
      rw [flow_trajectory hα hφ hγ'.2.1, add_zero, hs₀]
    simpa only [e] using h.comp_add_const (fun t => congrArg q (hγ₀.2.2.1 t)) k s₀
  rw [mul_assoc]
  refine conleyZehnderIndex_eq_sub (s := s) (P := (q (γ' 0))⁻¹ • framedFlow α J ψ φ (γ 0) s)
    (continuous_framedFlow hα hJ hφ hψ hx hψc) (injective_framedFlow hα hJ hφ hψ hx)
    (mul_nonneg k.cast_nonneg hγ.1.le) (fun t v => ?_) hw fun t v => ?_
  · rw [framedFlow_add hα hJ hφ hψ hx, hkT]
  · rw [frameCoord_mul_framedFlow hα hJ hφ hψ hψ' hx₀ (hx' t), framedFlow_add hα hJ hφ hψ hx, hs',
      smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hq0 hx₀)]

/-- The index of an orbit depends on the section along the orbit alone. -/
theorem HasOrbitIndex.eq_of_eqOn (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {C : Set M} {k : ℕ} {n n' : ℤ} (h : HasOrbitIndex α J ψ C k n)
    (h' : HasOrbitIndex α J ψ' C k n') (hψ : EqOn ψ' ψ C) : n' = n := by
  obtain ⟨-, hψC, -, -, -, φ, γ, T, -, hγ, hγC, -⟩ := id h
  simpa using h.eq_sub hα hJ h' (hasTurns_zero hα hJ ⟨γ, T, hγ, hγC⟩ hψC hψ)

end EmbeddedContact
