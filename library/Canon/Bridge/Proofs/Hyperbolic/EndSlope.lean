/-
Curves on boundary tori and elements of cusp groups.
-/
import Canon.Bridge.Proofs.Hyperbolic.EndCusp
import Canon.Hyperbolic.CurveClass
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold.InteriorPush
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Curves on boundary tori and cusp groups

A curve on a boundary torus is freely homotopic, through the collar, to a loop deep in the end,
whose lift into the horoball of the cusp shows which covering transformation it represents. In a
smooth manifold a free homotopy can be pushed into the interior, so the transformation is
determined up to conjugation, and for a nontrivial element of a cusp group outright.

## Main results

* `Hyperbolic.CompleteStructure.represents_of_torus_path`: the class of a curve on a torus from a
  lift of the curve to the plane.
* `Hyperbolic.CompleteStructure.Represents.exists_mul_eq_mul`: transformations represented by one
  curve are conjugate.
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.eq_of_mul_eq_mul`: conjugate elements of cusp
  groups are equal and belong to one cusp.
-/

noncomputable section

open Set Matrix Topology
open scoped Manifold

namespace Hyperbolic

/-- The circle map `x ↦ exp (2 π i x)` turns integer multiples into powers. -/
theorem exp_two_pi_mul_intCast_mul (p : ℤ) (x : ℝ) :
    Circle.exp (2 * Real.pi * (p * x)) = Circle.exp (2 * Real.pi * x) ^ p := by
  rw [← Circle.exp_zsmul, zsmul_eq_mul]
  ring_nf

/-- A closed curve of the circle squared lifts to a path of the plane whose ends differ by
integers. -/
theorem exists_plane_lift (κ : C(Circle, Circle × Circle)) :
    ∃ (v : C(unitInterval, ℝ × ℝ)) (p q : ℤ),
      (∀ s : unitInterval, κ (Circle.exp (2 * Real.pi * s)) =
        (Circle.exp (2 * Real.pi * (v s).1), Circle.exp (2 * Real.pi * (v s).2))) ∧
      v 1 = ((v 0).1 + p, (v 0).2 + q) := by
  let z₁ : C(unitInterval, Circle) := ⟨fun s => (κ (Circle.exp (2 * Real.pi * s))).1, by fun_prop⟩
  let z₂ : C(unitInterval, Circle) := ⟨fun s => (κ (Circle.exp (2 * Real.pi * s))).2, by fun_prop⟩
  have h10 : z₁ 1 = z₁ 0 ∧ z₂ 1 = z₂ 0 := by
    simp only [z₁, z₂, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero,
      Circle.exp_zero, Circle.exp_two_pi, and_self]
  obtain ⟨θ₁, hθ₁⟩ := Circle.exp_surjective (z₁ 0)
  obtain ⟨θ₂, hθ₂⟩ := Circle.exp_surjective (z₂ 0)
  set l₁ := Circle.isCoveringMap_exp.liftPath z₁ θ₁ hθ₁.symm
  set l₂ := Circle.isCoveringMap_exp.liftPath z₂ θ₂ hθ₂.symm
  have h₁ : ∀ s, Circle.exp (l₁ s) = z₁ s :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts z₁ θ₁ hθ₁.symm)
  have h₂ : ∀ s, Circle.exp (l₂ s) = z₂ s :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts z₂ θ₂ hθ₂.symm)
  obtain ⟨p, hp⟩ := Circle.exp_eq_exp.1 (show Circle.exp (l₁ 1) = Circle.exp (l₁ 0) by
    rw [h₁, h₁, h10.1])
  obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 (show Circle.exp (l₂ 1) = Circle.exp (l₂ 0) by
    rw [h₂, h₂, h10.2])
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨⟨fun s => (l₁ s / (2 * Real.pi), l₂ s / (2 * Real.pi)), by fun_prop⟩, p, q,
    fun s => ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, mul_div_cancel₀ _ hpi, h₁, h₂]
    rfl
  · simp only [ContinuousMap.coe_mk, hp, hq, Prod.mk.injEq]
    constructor <;> field_simp

namespace CompleteStructure

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {S : CompleteStructure X}

/-- A curve on a torus that has a collar, whose end lifts to `H³` equivariantly under `M` and `L`,
represents `M ^ p * L ^ q`, where `p` and `q` are the integers by which a lift of the curve to the
plane advances. -/
theorem represents_of_torus_path {ι : X → N} {τ : Circle × Circle → N}
    {c : (Circle × Circle) × Ico (0 : ℝ) 1 → N} (hc : Continuous c)
    (hc0 : ∀ x, c (x, ⟨0, le_rfl, one_pos⟩) = τ x) {e : (Circle × Circle) × ℝ → X}
    (he : ∀ q, ι (e q) = c (q.1, Manifold3.collarHeight q.2)) {F : C(ℝ × ℝ × ℝ, UpperHalfSpace)}
    {t₀ : ℝ} {M L : S.Γ}
    (hproj : ∀ x y t : ℝ, S.proj (F (x, y, t)) =
      e ((Circle.exp (2 * Real.pi * x), Circle.exp (2 * Real.pi * y)), t₀ + Real.exp t))
    (hequiv : ∀ (p q : ℤ) (x y t : ℝ), F (x + p, y + q, t) =
      ((M : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p * (L : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q)
        (F (x, y, t)))
    (κ : C(Circle, Circle × Circle)) {v : C(unitInterval, ℝ × ℝ)} {p q : ℤ}
    (hv : ∀ s : unitInterval, κ (Circle.exp (2 * Real.pi * s)) =
      (Circle.exp (2 * Real.pi * (v s).1), Circle.exp (2 * Real.pi * (v s).2)))
    (hv1 : v 1 = ((v 0).1 + p, (v 0).2 + q)) :
    S.Represents ι (fun u => τ (κ u)) (M ^ p * L ^ q) := by
  set h₀ : ℝ := (Manifold3.collarHeight (t₀ + Real.exp 0)).val with hh₀
  have hmem : ∀ t : unitInterval, (t : ℝ) * h₀ ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg t.2.1 (Manifold3.collarHeight_pos _).le,
      (mul_le_of_le_one_left (Manifold3.collarHeight_pos _).le t.2.2).trans_lt
        (Manifold3.collarHeight (t₀ + Real.exp 0)).2.2⟩
  refine ⟨⟨fun s => F ((v s).1, (v s).2, 0), by fun_prop⟩,
    ⟨fun w => c (κ w.1, ⟨(w.2 : ℝ) * h₀, hmem w.2⟩), hc.comp (by fun_prop)⟩, ?_, fun w => ?_,
    fun s => ?_⟩
  · simp only [ContinuousMap.coe_mk, hv1, Subgroup.coe_mul, Subgroup.coe_zpow]
    exact hequiv p q _ _ _
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul]
    exact hc0 _
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul, hproj, he, hv s, hh₀]

/-- In a smooth 3-manifold two closed curves of the interior that are freely homotopic in the
manifold are freely homotopic in the interior. -/
theorem homotopic_of_homotopic_interior [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) 1 N] {ι : X → N} (hι : IsEmbedding ι)
    (hr : range ι = (𝓡∂ 3).interior N) {f f' : C(Circle, X)} (H : C(Circle × unitInterval, N))
    (h0 : ∀ u, H (u, 0) = ι (f u)) (h1 : ∀ u, H (u, 1) = ι (f' u)) : f.Homotopic f' := by
  have hmem : ∀ x, (𝓡∂ 3).IsInteriorPoint (ι x) := fun x => hr.subset (mem_range_self x)
  obtain ⟨h, hcont, hid, -, hint, hK⟩ :=
    Manifold.exists_interiorPush (I := 𝓡∂ 3) (hmem (f 1)) (isCompact_range H.continuous)
  have mk : ∀ G : Circle × unitInterval → N, Continuous G →
      (∀ w, (𝓡∂ 3).IsInteriorPoint (G w)) →
      ∃ G' : C(Circle × unitInterval, X), ∀ w, ι (G' w) = G w := fun G hG hGi => by
    choose G' hG' using fun w => hr.superset (hGi w)
    exact ⟨⟨G', hι.isInducing.continuous_iff.2 (by
      rw [show ι ∘ G' = G from funext hG']; exact hG)⟩, hG'⟩
  obtain ⟨A, hA⟩ := mk (fun w => h (w.2, ι (f w.1)))
    (hcont.comp (continuous_snd.prodMk (hι.continuous.comp (f.continuous.comp continuous_fst))))
    fun w => hint _ _ (hmem _)
  obtain ⟨B, hB⟩ := mk (fun w => h (1, H w))
    (hcont.comp (continuous_const.prodMk H.continuous)) fun w => hK _ (mem_range_self w)
  obtain ⟨C, hC⟩ := mk (fun w => h (w.2, ι (f' w.1)))
    (hcont.comp (continuous_snd.prodMk (hι.continuous.comp (f'.continuous.comp continuous_fst))))
    fun w => hint _ _ (hmem _)
  let flip : ∀ G : C(Circle × unitInterval, X),
      ContinuousMap.Homotopy ⟨fun u => G (u, 0), by fun_prop⟩ ⟨fun u => G (u, 1), by fun_prop⟩ :=
    fun G => ⟨⟨fun w => G (w.2, w.1), by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩
  have e1 : (⟨fun u => A (u, 0), by fun_prop⟩ : C(Circle, X)) = f :=
    ContinuousMap.ext fun u => hι.injective (by simp [hA, hid])
  have e2 : (⟨fun u => A (u, 1), by fun_prop⟩ : C(Circle, X)) = ⟨fun u => B (u, 0), by fun_prop⟩ :=
    ContinuousMap.ext fun u => hι.injective (by simp [hA, hB, h0])
  have e3 : (⟨fun u => B (u, 1), by fun_prop⟩ : C(Circle, X)) = ⟨fun u => C (u, 1), by fun_prop⟩ :=
    ContinuousMap.ext fun u => hι.injective (by simp [hC, hB, h1])
  have e4 : (⟨fun u => C (u, 0), by fun_prop⟩ : C(Circle, X)) = f' :=
    ContinuousMap.ext fun u => hι.injective (by simp [hC, hid])
  have hAB : ContinuousMap.Homotopic f ⟨fun u => B (u, 0), by fun_prop⟩ := by
    rw [← e1, ← e2]
    exact ⟨flip A⟩
  have hBC : ContinuousMap.Homotopic (⟨fun u => B (u, 0), by fun_prop⟩ : C(Circle, X)) f' := by
    rw [← e4]
    exact (ContinuousMap.Homotopic.trans ⟨flip B⟩ (e3 ▸ ⟨(flip C).symm⟩))
  exact hAB.trans hBC

/-- In a smooth 3-manifold with interior `X` the covering transformations that one closed curve
represents are conjugate. -/
theorem Represents.exists_mul_eq_mul [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) 1 N] {ι : X → N} (hι : IsEmbedding ι)
    (hr : range ι = (𝓡∂ 3).interior N) {c : Circle → N} {γ γ' : S.Γ}
    (h : S.Represents ι c γ) (h' : S.Represents ι c γ') :
    ∃ δ ∈ S.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * δ =
      δ * (γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace) := by
  obtain ⟨σ, H, hσ, hσγ, hH0, hH1⟩ := S.represents_iff_exists_equivariant.1 h
  obtain ⟨σ', H', hσ', hσγ', hH0', hH1'⟩ := S.represents_iff_exists_equivariant.1 h'
  have loop : ∀ (G : C(Circle × unitInterval, N)) (ρ : ℝ → UpperHalfSpace),
      (∀ s : ℝ, G (Circle.exp (2 * Real.pi * s), 1) = ι (S.proj (ρ s))) →
      ∃ f : C(Circle, X), (∀ u, ι (f u) = G (u, 1)) ∧
        ∀ s : ℝ, f (Circle.exp (2 * Real.pi * s)) = S.proj (ρ s) := by
    intro G ρ hG
    have : ∀ u, ∃ x, ι x = G (u, 1) := fun u => by
      obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq u
      exact ⟨_, (hG s).symm⟩
    choose f hf using this
    refine ⟨⟨f, hι.isInducing.continuous_iff.2 ?_⟩, hf, fun s => hι.injective ?_⟩
    · rw [show ι ∘ f = fun u => G (u, 1) from funext hf]
      fun_prop
    · rw [← hG s]
      exact hf _
  obtain ⟨f, hf, hfσ⟩ := loop H σ hH1
  obtain ⟨f', hf', hfσ'⟩ := loop H' σ' hH1'
  have hN : ContinuousMap.Homotopic (⟨fun u => H (u, 1), by fun_prop⟩ : C(Circle, N))
      ⟨fun u => H' (u, 1), by fun_prop⟩ := by
    let K : ∀ G : C(Circle × unitInterval, N),
        ContinuousMap.Homotopy ⟨fun u => G (u, 0), by fun_prop⟩ ⟨fun u => G (u, 1), by fun_prop⟩ :=
      fun G => ⟨⟨fun w => G (w.2, w.1), by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩
    have e : (⟨fun u => H' (u, 0), by fun_prop⟩ : C(Circle, N)) =
        ⟨fun u => H (u, 0), by fun_prop⟩ :=
      ContinuousMap.ext fun u => (hH0' u).trans (hH0 u).symm
    exact (ContinuousMap.Homotopic.symm ⟨K H⟩).trans (e ▸ ⟨K H'⟩)
  obtain ⟨G⟩ := hN
  obtain ⟨G'⟩ := homotopic_of_homotopic_interior hι hr
    ⟨fun w => G (w.2, w.1), by fun_prop⟩ (f := f) (f' := f')
    (fun u => by simp [hf]) (fun u => by simp [hf'])
  exact S.exists_mem_mul_eq_mul_of_homotopy hσ hσ' γ.2 γ'.2 hσγ hσγ'
    ⟨fun w => G' (unitInterval.symm w.2, w.1), by fun_prop⟩ ⟨fun w => f' w.1, by fun_prop⟩
    (fun u => by simp) (fun s => by simp [hfσ]) fun s => hfσ' s

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SpecialLinearGroup (Fin 2) ℂ} {a b : Fin k → ℂ}

/-- Elements of cusp groups that are conjugate in the group, one of them nontrivial, are equal and
belong to one cusp. -/
theorem IsCuspCoordinates.eq_of_mul_eq_mul (h : S.IsCuspCoordinates m l g a b) {i j : Fin k}
    {γ γ' δ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    (hγ' : γ' ∈ Subgroup.closure
      {(m j : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l j : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    (hne : γ ≠ 1) (hδ : δ ∈ S.Γ) (heq : γ * δ = δ * γ') : i = j ∧ γ = γ' := by
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure (h.shift_meridian i) (h.shift_longitude i) hγ
  obtain ⟨w', hw'⟩ := exists_shift_of_mem_closure (h.shift_meridian j) (h.shift_longitude j) hγ'
  have hne' : γ' ≠ 1 := fun h1 => hne (by simpa [h1] using heq)
  have hwne : ∀ {n : Fin k} {η : UpperHalfSpace ≃ᵢ UpperHalfSpace} {u : ℂ},
      (∀ p, η (g n • p) = g n • UpperHalfSpace.shift u p) → η ≠ 1 → 0 < ‖u‖ := by
    intro n η u hu hη
    refine norm_pos_iff.2 fun hu0 => hη (IsometryEquiv.ext fun p => ?_)
    have := hu ((g n)⁻¹ • p)
    rw [smul_inv_smul] at this
    rw [this, hu0, show UpperHalfSpace.shift 0 ((g n)⁻¹ • p) = (g n)⁻¹ • p from
      UpperHalfSpace.ext (by simp [UpperHalfSpace.shift]) rfl, smul_inv_smul]
    rfl
  let ψ : UpperHalfSpace → UpperHalfSpace := fun p => (g i)⁻¹ • δ (g j • p)
  have hψd : ∀ p q, dist (ψ p) (ψ q) = dist p q := fun p q => by
    simp only [ψ, dist_smul, δ.dist_eq]
  have hint : ∀ p : UpperHalfSpace, ψ (UpperHalfSpace.mk (p.z + w') p.t p.t_pos) =
      UpperHalfSpace.mk ((ψ p).z + w) (ψ p).t (ψ p).t_pos := fun p => by
    have e1 : δ (γ' (g j • p)) = γ (δ (g j • p)) :=
      congrFun (congrArg DFunLike.coe heq.symm) _
    have e2 := hw ((g i)⁻¹ • δ (g j • p))
    rw [smul_inv_smul] at e2
    show (g i)⁻¹ • δ (g j • UpperHalfSpace.mk (p.z + w') p.t p.t_pos) = _
    rw [show (g j) • UpperHalfSpace.mk (p.z + w') p.t p.t_pos = γ' (g j • p) from (hw' p).symm, e1,
      e2, inv_smul_smul]
    rfl
  have hw0 := hwne hw hne
  have hw0' := hwne hw' hne'
  set T : ℝ := max 1 (‖w'‖ / ‖w‖) + 1 with hT
  have hT0 : 0 < T := by positivity
  set P : UpperHalfSpace := UpperHalfSpace.mk 0 T hT0
  have hscale : ‖w‖ * T = ‖w'‖ * (ψ P).t := norm_mul_t_eq_of_conj_translation hψd hint P
  have hψP : 1 < (ψ P).t := by
    have h1 : ‖w'‖ / ‖w‖ < T := (le_max_right _ _).trans_lt (lt_add_one _)
    rw [div_lt_iff₀ hw0] at h1
    by_contra hle
    nlinarith [not_lt.1 hle, mul_nonneg hw0'.le (sub_nonneg.2 (not_lt.1 hle))]
  obtain ⟨hji, hmem⟩ := h.eq_of_apply_eq hδ (p := P) (q := ψ P)
    (show (1 : ℝ) < T from (le_max_left _ _).trans_lt (lt_add_one _)) hψP (smul_inv_smul _ _).symm
  subst hji
  refine ⟨rfl, ?_⟩
  obtain ⟨u, hu⟩ := exists_shift_of_mem_closure (h.shift_meridian j) (h.shift_longitude j) hmem
  have hcomm : δ * γ' = γ' * δ := commute_of_shift hu hw'
  rw [hcomm] at heq
  exact mul_right_cancel heq

end CompleteStructure

end Hyperbolic
