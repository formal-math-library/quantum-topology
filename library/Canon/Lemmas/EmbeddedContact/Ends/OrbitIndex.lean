/-
The Conley–Zehnder index of a closed orbit in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.EmbeddedContact.Ends.Winding

/-!
# The Conley–Zehnder index in coordinates

In coordinates near a closed orbit that extend a frame of the contact planes up to positive factors,
the index of the orbit in this frame is that of the flow of the equation `h' = i S h`, where `S` is
the normal term of the almost complex structure.

## Main results

* `EmbeddedContact.Ends.IsTube.exists_conleyZehnderIndex_eq`
-/

open Complex Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

/-- Positive factors and another unit of time do not change the number of turns. -/
theorem turns_eq_turns_one {Φ Φ' : ℝ → ℂ →L[ℝ] ℂ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn Φ (Icc 0 1)) {v : ℂ} (hne : ∀ t ∈ Icc (0 : ℝ) 1, Φ t v ≠ 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ Φ' (T * t) v = r • Φ t v) :
    turns Φ' T v = turns Φ 1 v := by
  obtain ⟨φ, hφ, hφe⟩ := exists_argument zero_le_one hc hne
  have hm : MapsTo (fun t => t / T) (Icc 0 T) (Icc 0 1) := fun t ht =>
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  rw [turns_eq zero_le_one hφ hφe, turns_eq hT.le (φ := fun t => φ (t / T))
    (hφ.comp (by fun_prop) hm) fun t ht => ?_, div_self hT.ne', zero_div]
  obtain ⟨r, hr, e⟩ := h _ (hm ht)
  obtain ⟨s, hs, e'⟩ := hφe _ (hm ht)
  refine ⟨r * s, mul_pos hr hs, ?_⟩
  rw [← mul_div_cancel₀ t hT.ne', e, mul_div_cancel₀ t hT.ne', e', real_smul, ofReal_mul, mul_assoc]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- The linearised flow in a frame, read off from a vector and its image. -/
theorem framedFlow_apply_eq {φ : ℝ → M → M} {x y : M} {t : ℝ} (hy : φ t x = y)
    (hne : Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] ≠ 0) {z ζ : ℂ}
    (h : flowDifferential φ t x (z.re • (show EuclideanSpace ℝ (Fin 3) from ψ x) +
        z.im • (show EuclideanSpace ℝ (Fin 3) from J x (ψ x))) =
      ζ.re • (show EuclideanSpace ℝ (Fin 3) from ψ y) +
        ζ.im • (show EuclideanSpace ℝ (Fin 3) from J y (ψ y))) :
    framedFlow α J ψ φ x t z = ζ := by
  subst hy
  let D : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α (φ t x)
  let A : EuclideanSpace ℝ (Fin 3) := ψ (φ t x)
  let B : EuclideanSpace ℝ (Fin 3) := J (φ t x) (ψ (φ t x))
  have e (v w : EuclideanSpace ℝ (Fin 3)) : D.toContinuousLinearMap ![v, 0] 1 w = D ![v, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have h0 (v : EuclideanSpace ℝ (Fin 3)) : D ![v, v] = 0 :=
    D.map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl (by decide)
  have hBA : D ![B, A] = -D ![A, B] := by
    refine (congrArg D ?_).trans (D.toAlternatingMap.map_swap ![A, B] (i := 0) (j := 1) (by decide))
    funext i
    fin_cases i <;> rfl
  have hf : framedFlow α J ψ φ x t z =
      (-(D ![A, B])⁻¹ * D.toContinuousLinearMap ![B, 0] 1 (ζ.re • A + ζ.im • B)) • (1 : ℂ) +
        ((D ![A, B])⁻¹ * D.toContinuousLinearMap ![A, 0] 1 (ζ.re • A + ζ.im • B)) • I := by
    rw [← h]
    rfl
  have hD : D ![A, B] ≠ 0 := hne
  rw [hf, map_add, map_add, map_smul, map_smul, map_smul, map_smul, e, e, e, e, h0, h0, hBA]
  apply Complex.ext <;> simp <;> field_simp

/-- **The Conley–Zehnder index in coordinates.** -/
theorem IsTube.exists_conleyZehnderIndex_eq [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {γ : ℝ → M} {T : ℝ} (hT : 0 < T)
    (hγ : IsReebTrajectory α γ)
    (hpos : ∀ t, 0 < Manifold.extDeriv (𝓡 3) α (γ t) ![ψ (γ t), J (γ t) (ψ (γ t))])
    {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
    (hK : IsTube (FarFloer.Taubes.complexStructure α J) γ T Ψ K)
    (hc : ∀ θ, ∃ c : ℝ, 0 < c ∧ (tubeDeriv T Ψ (θ, 0) (0, 0, 1)).2 = c • ψ (γ (T * θ))) :
    ∃ Φ : ℝ → ℂ →L[ℝ] ℂ, Φ 0 = ContinuousLinearMap.id ℝ ℂ ∧
      (∀ t, HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t) ∧
        conleyZehnderIndex Φ 1 = conleyZehnderIndex (framedFlow α J ψ φ (γ 0)) T := by
  choose h h0 hd hh using hK.exists_flowDifferential_eq hα hφ hγ
  choose c hc0 hc using hc
  let Φ (t : ℝ) : ℂ →L[ℝ] ℂ := reCLM.smulRight (h 1 t) + imCLM.smulRight (h I t)
  have hΦ (t : ℝ) (z : ℂ) : Φ t z = z.re • h 1 t + z.im • h I t := rfl
  have hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ := by
    ext1 z
    rw [hΦ, h0, h0]
    simp
  have hΦd (t : ℝ) : HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t := by
    refine (((ContinuousLinearMap.smulRightL ℝ ℂ ℂ reCLM).hasFDerivAt.comp_hasDerivAt t
      (hd 1 t)).add ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ imCLM).hasFDerivAt.comp_hasDerivAt t
        (hd I t))).congr_deriv ?_
    ext1 z
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hΦ, map_add, map_smul]
    simp [mul_add, mul_left_comm]
  refine ⟨Φ, hΦ0, hΦd, ?_⟩
  let j (x : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := J x
  let u (x : M) : EuclideanSpace ℝ (Fin 3) := ψ x
  have hsplit (w : ℂ) : ((0 : ℝ), w) = w.re • (0, 1) + w.im • (0, I) := by ext <;> simp
  have hframe (t : ℝ) (w : ℂ) : modelDeriv Ψ (t, 0) (0, w) =
      c t • (w.re • u (γ (T * t)) + w.im • j (γ (T * t)) (u (γ (T * t)))) := by
    have h1 : modelDeriv Ψ (t, 0) (0, 1) = c t • u (γ (T * t)) := hc t
    have h2 : modelDeriv Ψ (t, 0) (0, I * 1) = j (Ψ (t, 0)) (modelDeriv Ψ (t, 0) (0, 1)) :=
      (hK.modelDeriv_eq t 1).2.2
    rw [mul_one, hK.map_zero, h1, map_smul] at h2
    rw [hsplit w, map_add, map_smul, map_smul, h1, h2, smul_add, smul_comm, smul_comm (c t) w.im]
  have hflow (t : ℝ) (z : ℂ) :
      framedFlow α J ψ φ (γ 0) (T * t) z = (c t / c 0) • Φ t z := by
    refine framedFlow_apply_eq (congrFun (Reeb.trajectory_eq hα hφ (hφ.2.2 (γ 0)) hγ (t₀ := 0)
      (hφ.2.1 _)) (T * t)) (hpos _).ne' ?_
    have h1 : z.re • u (γ 0) + z.im • j (γ 0) (u (γ 0)) =
        (c 0)⁻¹ • modelDeriv Ψ (0, 0) (0, z) := by
      rw [hframe, mul_zero, inv_smul_smul₀ (hc0 0).ne']
    have h2 : flowDifferential φ (T * t) (γ 0) (modelDeriv Ψ (0, 0) (0, z)) =
        modelDeriv Ψ (t, 0) (0, Φ t z) := by
      have h3 : ((0 : ℝ), Φ t z) = z.re • (0, h 1 t) + z.im • (0, h I t) := by
        rw [hΦ]
        ext <;> simp
      rw [hsplit z, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hh, hh, h3, map_add,
        map_smul, map_smul]
    refine (congrArg (flowDifferential φ (T * t) (γ 0)) h1).trans ?_
    rw [map_smul, h2, hframe, smul_smul, inv_mul_eq_div, smul_add, smul_smul, smul_smul]
    simp only [smul_re, smul_im, smul_eq_mul]
    rfl
  have hturn (v : ℂ) (hv : v ∈ Metric.sphere (0 : ℂ) 1) :
      turns Φ 1 v = turns (framedFlow α J ψ φ (γ 0)) T v := by
    refine (turns_eq_turns_one hT (fun t _ => (hΦd t).continuousAt.continuousWithinAt)
      (fun t _ h => Metric.ne_of_mem_sphere hv one_ne_zero ?_) fun t _ =>
        ⟨c t / c 0, div_pos (hc0 t) (hc0 0), hflow t v⟩).symm
    exact injective_flow hK.isTubeStructure.isSymmetricLoop hΦ0 hΦd t
      (h.trans (_root_.map_zero _).symm)
  rw [conleyZehnderIndex, conleyZehnderIndex, image_congr hturn]

/-- The index of an orbit is read from coordinates along one of its parametrisations. -/
theorem exists_conleyZehnderIndex_eq [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) {C : Set M} {m : ℕ} {n : ℤ} (hn : HasOrbitIndex α J ψ C m n) :
    ∃ (γ : ℝ → M) (T : ℝ), IsReebOrbit α γ T ∧ range γ = C ∧ ∀ Ψ K,
      IsTube (FarFloer.Taubes.complexStructure α J) γ (m * T) Ψ K →
      (∀ θ, ∃ c : ℝ, 0 < c ∧
        (tubeDeriv (m * T) Ψ (θ, 0) (0, 0, 1)).2 = c • ψ (γ (m * T * θ))) →
      ∃ Φ : ℝ → ℂ →L[ℝ] ℂ, Φ 0 = ContinuousLinearMap.id ℝ ℂ ∧
        (∀ t, HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t) ∧ conleyZehnderIndex Φ 1 = n := by
  obtain ⟨hm, -, hpos, -, -, φ, γ, T, hφ, hγ, rfl, -, rfl⟩ := hn
  exact ⟨γ, T, hγ, rfl, fun Ψ K hK hc => hK.exists_conleyZehnderIndex_eq hα hφ
    (mul_pos (Nat.cast_pos.2 hm) hγ.1) hγ.2.1 (fun t => hpos _ (mem_range_self t)) hc⟩

end EmbeddedContact.Ends
