/-
The sign of a crossing on a Heegaard surface, read from a frame of the three-manifold.
-/
import Canon.Lemmas.Manifold3.CrossingFrame

/-!
# The frame of a crossing in a three-manifold

Kuperberg, *Non-involutory Hopf algebras and 3-manifold invariants*, Section 2, orients a Heegaard
surface so that a positive frame of the surface followed by a normal vector from the lower to the
upper side is a positive frame of the manifold.  For two curves on the surface which cross with
sign `ε` this gives back the sign: the velocities of the two curves, followed by that of a path
which enters the upper handlebody, form a positive frame exactly when `ε = 1`.

## Main results

* `Checks.Heegaard.orientation_frame_eq_iff`: the sign of a crossing is that of its frame.
* `Checks.Heegaard.exists_frame`: every crossing of two regular curves has such a frame.
-/

open Set Filter Topology Module Manifold3
open scoped Manifold ContDiff Real

namespace Checks.Heegaard

/-- A function which is `≥ 0` to the right of one of its zeros has a derivative `≥ 0` there. -/
theorem deriv_nonneg_of_eventually_nonneg {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (h0 : f 0 = 0) (h : ∀ᶠ x in 𝓝[>] 0, 0 ≤ f x) : 0 ≤ d := by
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [h, self_mem_nhdsWithin] with x hx (hx0 : 0 < x)
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact div_nonneg hx hx0.le

/-- Let `A` send the first two basis vectors of `ℝ³` into the plane of the first two vectors of the
basis `B`, and let the third vector of `B` lie on the side of the third basis vector.  Then the
images of the basis vectors form a positive frame for `B` exactly when the first two of them do so
in that plane. -/
theorem det_apply_basisFun_pos_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E) (B : Basis (Fin 3) ℝ E) {k l m n : ℝ}
    (h0 : A (EuclideanSpace.single 0 1) = k • B 0 + l • B 1)
    (h1 : A (EuclideanSpace.single 1 1) = m • B 0 + n • B 1) (h2 : 0 ≤ A.symm (B 2) 2) :
    0 < B.det (fun i => A ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) ↔
      0 < k * n - m * l := by
  set r := B.repr (A (EuclideanSpace.single 2 1)) 2
  have hr : A.symm (B 2) 2 * r = 1 := by
    have h : ∑ i, A.symm (B 2) i • A (EuclideanSpace.single i 1) = B 2 := by
      have h := congrArg A ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (A.symm (B 2)))
      simpa using h
    have h' := congrArg (fun v => B.repr v 2) h
    simpa [Fin.sum_univ_three, h0, h1] using h'
  have hdet : B.det (fun i => A ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      (k * n - m * l) * r := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, h0, h1, r]
    ring
  have hr0 : 0 < r := by
    by_contra hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos h2 (not_lt.1 hneg)]
  rw [hdet, mul_pos_iff_of_pos_right hr0]

/-- Let a map `ψ` from `ℝ³` run along the curve `c` on its `j`-th axis, forwards or backwards as `κ`
is positive or negative.  If `ψ` has the derivative `A`, an isomorphism, at the origin and `c` the
velocity `g ≠ 0`, then `A` sends the `j`-th basis vector to a multiple `l g` with `κ l > 0`. -/
theorem exists_apply_single_eq_smul {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {χ : X → E} {ψ : EuclideanSpace ℝ (Fin 3) → X} (hψ : Continuous ψ)
    (hψi : Function.Injective ψ) {A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E}
    (hA : HasFDerivAt (fun v => χ (ψ v)) (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) 0)
    {c : Circle → X} (hc : IsEmbedding c) {s : Circle} (h0 : ψ 0 = c s) {g : E}
    (hg : HasDerivAt (fun θ : ℝ => χ (c (s * Circle.exp θ))) g 0) (hg0 : g ≠ 0) (j : Fin 3) {κ : ℝ}
    (hκ : κ ≠ 0) (h : ∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ κ * x * θ ∧
      ψ (EuclideanSpace.single j x) = c (s * Circle.exp θ)) :
    ∃ l : ℝ, 0 < κ * l ∧ A (EuclideanSpace.single j 1) = l • g := by
  have hsm : (fun z : ℝ => (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3))) =
      fun z => z • EuclideanSpace.single j (1 : ℝ) := by
    ext z k
    simp
  have hs0 : (EuclideanSpace.single j (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 := by simp
  have hsc : Continuous fun z : ℝ => (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3)) := by
    rw [hsm]
    exact continuous_id.smul continuous_const
  have hline : HasDerivAt (fun z : ℝ => χ (ψ (EuclideanSpace.single j z)))
      (A (EuclideanSpace.single j 1)) 0 := by
    have h1 : HasDerivAt (fun z : ℝ => (EuclideanSpace.single j z : EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single j 1) 0 := by
      rw [hsm]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [hs0]; exact hA) h1
  choose T hTπ hTs hT using h
  have hT0 : T 0 = 0 := by
    have h1 := hT 0
    rw [hs0, h0] at h1
    have h2 : Circle.exp (T 0) = 1 := mul_eq_left.1 (hc.injective h1).symm
    have h4 := Circle.arg_exp (x := T 0) (by linarith [(abs_lt.1 (hTπ 0)).1])
      (abs_lt.1 (hTπ 0)).2.le
    rw [h2] at h4
    simpa using h4.symm
  obtain ⟨l, hl, e⟩ := deriv_eq_smul_of_comp hline hg hg0
    (continuous_angle_of_isEmbedding hc s (hψ.comp hsc) hTπ hT).continuousAt hT0 (fun x hx => by
      have h1 := hT x
      rw [hx, Circle.exp_zero, mul_one, ← h0] at h1
      simpa using hψi h1) hTs fun x => by rw [hT x]
  refine ⟨l, hl.lt_of_ne' (mul_ne_zero hκ fun hl0 => ?_), e⟩
  rw [hl0, zero_smul] at e
  have := A.injective (e.trans A.map_zero.symm)
  simp at this

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]

/-- Let the open embedding `ψ` of `ℝ³` carry the upper half space to the part of `H₂` in its image,
and let `A`, an isomorphism, be its derivative at the origin in the chart of the manifold.  Then the
velocity of a path which starts at `ψ 0` and enters `H₂` lies in the image of the upper half
space. -/
theorem symm_velocity_two_nonneg {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsOpenEmbedding ψ)
    {H₂ : Set M} (hψ2 : ∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) {A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E}
    (hA : HasFDerivAt (fun v => chartAt E (ψ 0) (ψ v))
      (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) 0) {c : ℝ → M} (hc : ContinuousAt c 0)
    (hc0 : c 0 = ψ 0) (hc₂ : ∀ᶠ x in 𝓝[>] 0, c x ∈ H₂) {w : E}
    (hw : HasDerivAt (fun x : ℝ => chartAt E (ψ 0) (c x)) w 0) : 0 ≤ A.symm w 2 := by
  set e := hψ.toOpenPartialHomeomorph ψ
  set χ := chartAt E (ψ 0)
  -- the inverse of `ψ`, in the chart of the manifold
  have hmem : ψ 0 ∈ e.target := ⟨0, mem_univ _, rfl⟩
  have h0 : e.symm (ψ 0) = 0 := hψ.toOpenPartialHomeomorph_left_inv ψ
  have hχ : χ.symm (χ (ψ 0)) = ψ 0 := χ.left_inv (mem_chart_source E (ψ 0))
  have hG : HasFDerivAt (fun y => e.symm (χ.symm y)) (A.symm : E →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (χ (ψ 0)) := by
    have hχc : ContinuousAt χ.symm (χ (ψ 0)) := χ.continuousAt_symm (mem_chart_target E (ψ 0))
    refine HasFDerivAt.of_local_left_inverse (f := fun v => χ (ψ v)) ?_
      (by rw [hχ, h0]; exact hA) ?_
    · exact ContinuousAt.comp' (by rw [hχ]; exact e.continuousAt_symm hmem) hχc
    · filter_upwards [χ.open_target.mem_nhds (mem_chart_target E (ψ 0)),
        hχc.eventually_mem (by rw [hχ]; exact e.open_target.mem_nhds hmem)] with y hy hy'
      exact (congrArg χ (e.right_inv hy')).trans (χ.right_inv hy)
  -- the third coordinate of the path
  have h1 : HasDerivAt ((fun y => e.symm (χ.symm y)) ∘ fun x => χ (c x)) (A.symm w) 0 :=
    hG.comp_hasDerivAt_of_eq 0 hw (by rw [hc0])
  refine deriv_nonneg_of_eventually_nonneg
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1) ?_ ?_
  · change e.symm (χ.symm (χ (c 0))) 2 = 0
    rw [hc0, hχ, h0, PiLp.zero_apply]
  · have hcs : ∀ᶠ x in 𝓝[>] 0, c x ∈ χ.source ∧ c x ∈ e.target :=
      nhdsWithin_le_nhds ((hc.eventually_mem (χ.open_source.mem_nhds
        (hc0 ▸ mem_chart_source E (ψ 0)))).and
          (hc.eventually_mem (e.open_target.mem_nhds (hc0 ▸ hmem))))
    filter_upwards [hcs, hc₂] with x hx hx2
    change 0 ≤ e.symm (χ.symm (χ (c x))) 2
    rw [χ.left_inv hx.1, ← hψ2]
    exact (congrArg (· ∈ H₂) (e.right_inv hx.2)).mpr hx2

variable [IsManifold 𝓘(ℝ, E) ∞ M] {o : Manifold.Orientation 𝓘(ℝ, E) M} {H₁ H₂ : Set M}
  {a b : Circle → M} {s t : Circle} {ε : ℤˣ}

/-- A smooth injective map `ψ` of `ℝ³` which preserves the orientation is an open embedding, and its
derivative at the origin, in the chart of the manifold, carries the standard frame to a positive
one. -/
theorem exists_hasFDerivAt_of_preserves {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψs : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ ψ) (hψi : Function.Injective ψ)
    (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) :
    IsOpenEmbedding ψ ∧ ∃ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E,
      (∀ v, A v = mfderiv (𝓡 3) 𝓘(ℝ, E) ψ 0 v) ∧
      HasFDerivAt (fun v => chartAt E (ψ 0) (ψ v)) (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) 0 ∧
      ∀ (hE : 3 = finrank ℝ E) (B : Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E) (ψ 0))),
        (B.reindex (finCongr hE)).orientation = o.toFun (ψ 0) ↔
          0 < B.det fun i => A ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡 3) 𝓘(ℝ, E) ψ x) := fun x => by
    obtain ⟨A, hA, -⟩ := hψo x
    rw [show ⇑(mfderiv (𝓡 3) 𝓘(ℝ, E) ψ x) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  obtain ⟨A₀, hA₀, hAo⟩ := hψo 0
  have : FiniteDimensional ℝ E := by
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) (0 : EuclideanSpace ℝ (Fin 3))) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    exact LinearEquiv.finiteDimensional A₀
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨.of_continuous_injective_isOpenMap hψs.continuous hψi
    (Manifold.isOpenMap_of_bijective_mfderiv (hψs.of_le (by norm_num)) hbij),
    (show EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E from A₀).toContinuousLinearEquiv, hA₀, ?_,
    fun hE B => ?_⟩
  · have h1 := ((hψs 0).mdifferentiableAt (by simp)).hasMFDerivAt.2
    have h2 : writtenInExtChartAt (𝓡 3) 𝓘(ℝ, E) 0 ψ = fun v => chartAt E (ψ 0) (ψ v) := by
      funext v
      simp [chartAt_self_eq]
    rw [h2] at h1
    simp only [chartAt_self_eq, mfld_simps] at h1
    exact (hasFDerivWithinAt_univ.1 h1).congr_fderiv (ContinuousLinearMap.ext hA₀).symm
  · have hs : (Manifold.Orientation.euclidean 3).toFun 0 =
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr
          (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation :=
      (Basis.orientation_reindex _ _).symm
    rw [hs] at hAo
    exact Iff.trans ⟨fun h => hAo.trans h.symm, fun h => (hAo.symm.trans h).symm⟩
      (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin hE.symm A₀.finrank_eq
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis B A₀)

/-- The straightening map `ψ` of a crossing carries its first two axes to the lines of the
velocities of the two curves. -/
theorem exists_straightening (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ ψ ∧ Function.Injective ψ ∧
      (Manifold.Orientation.euclidean 3).Preserves o ψ ∧ ψ 0 = a s ∧ (∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) ∧
      ∀ A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E,
        HasFDerivAt (fun v => chartAt E (ψ 0) (ψ v)) (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) 0 →
        (∀ u : E, HasDerivAt (fun θ : ℝ => chartAt E (a s) (a (s * Circle.exp θ))) u 0 → u ≠ 0 →
          ∃ l : ℝ, 0 < l ∧ A (EuclideanSpace.single 0 1) = l • u) ∧
        ∀ u : E, HasDerivAt (fun θ : ℝ => chartAt E (a s) (b (t * Circle.exp θ))) u 0 → u ≠ 0 →
          ∃ m : ℝ, 0 < ((ε : ℤ) : ℝ) * m ∧ A (EuclideanSpace.single 1 1) = m • u := by
  obtain ⟨-, ha, hb, -, -, ψ, hψs, hψi, hψo, hψa, hψb, -, hψ2, hψx, hψy⟩ := h
  refine ⟨ψ, hψs, hψi, hψo, hψa, hψ2, fun A hA => ?_⟩
  rw [hψa] at hA
  refine ⟨fun u hu hu0 => ?_, fun u hu hu0 => ?_⟩
  · obtain ⟨l, hl, e⟩ := exists_apply_single_eq_smul hψs.continuous hψi hA ha hψa hu hu0 0
      one_ne_zero fun x => by
        obtain ⟨θ, h1, h2, h3⟩ := hψx x
        exact ⟨θ, h1, by simpa using h2, by rw [← vec_eq_single_zero]; exact h3⟩
    exact ⟨l, by simpa using hl, e⟩
  · exact exists_apply_single_eq_smul hψs.continuous hψi hA hb hψb hu hu0 1
      (Int.cast_ne_zero.2 ε.ne_zero) fun y => by
        obtain ⟨θ, h1, h2, h3⟩ := hψy y
        exact ⟨θ, h1, h2, by rw [← vec_eq_single_one]; exact h3⟩

/-- **The sign of a crossing is that of its frame.** Let the curves `a` and `b` on the Heegaard
surface of a splitting `(H₁, H₂)` of an oriented three-manifold cross with sign `ε` at `a s = b t`,
and let `c` be a path from this point which enters `H₂`.  If the velocities of `a`, `b` and `c`,
read in the chart at the point, are a basis `B` of the tangent space, this basis is positive
exactly when `ε = 1`. -/
theorem orientation_frame_eq_iff (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) {c : ℝ → M}
    (hc : ContinuousAt c 0) (hc0 : c 0 = a s) (hc₂ : ∀ᶠ x in 𝓝[>] 0, c x ∈ H₂)
    (hE : 3 = finrank ℝ E) (B : Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E) (a s)))
    (hBa : HasDerivAt (fun θ : ℝ => chartAt E (a s) (a (s * Circle.exp θ))) (B 0) 0)
    (hBb : HasDerivAt (fun θ : ℝ => chartAt E (a s) (b (t * Circle.exp θ))) (B 1) 0)
    (hBc : HasDerivAt (fun x : ℝ => chartAt E (a s) (c x)) (B 2) 0) :
    (B.reindex (finCongr hE)).orientation = o.toFun (a s) ↔ ε = 1 := by
  obtain ⟨ψ, hψs, hψi, hψo, hψa, hψ2, hψ⟩ := exists_straightening h
  obtain ⟨hemb, A, -, hA, hor⟩ := exists_hasFDerivAt_of_preserves hψs hψi hψo
  obtain ⟨l, hl, el⟩ := (hψ A hA).1 _ hBa (B.ne_zero 0)
  obtain ⟨m, hm, em⟩ := (hψ A hA).2 _ hBb (B.ne_zero 1)
  have ho : (o.toFun (ψ 0) : _root_.Orientation ℝ E (Fin (finrank ℝ E))) = o.toFun (a s) := by
    rw [hψa]
  rw [← hψa] at hc0 hBc
  refine Iff.trans ⟨fun h => h.trans ho.symm, fun h => h.trans ho⟩ ((hor hE B).trans
    ((det_apply_basisFun_pos_iff A B (k := l) (l := 0) (m := 0) (n := m)
      (by rw [zero_smul, add_zero]; exact el) (by rw [zero_smul, zero_add]; exact em)
      (symm_velocity_two_nonneg hemb hψ2 hA hc hc0 hc₂ hBc)).trans ?_))
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [hl] using hm
  · simpa [hl] using hm.le

/-- At a crossing of two curves with velocities `u` and `v`, not zero, there is a path into the
upper handlebody whose velocity completes `u, v` to a basis. -/
theorem exists_frame (h : IsHeegaardCrossing o H₁ H₂ a b s t ε) {u v : E}
    (hu : HasDerivAt (fun θ : ℝ => chartAt E (a s) (a (s * Circle.exp θ))) u 0) (hu0 : u ≠ 0)
    (hv : HasDerivAt (fun θ : ℝ => chartAt E (a s) (b (t * Circle.exp θ))) v 0) (hv0 : v ≠ 0) :
    ∃ (c : ℝ → M) (B : Basis (Fin 3) ℝ E), ContinuousAt c 0 ∧ c 0 = a s ∧
      (∀ᶠ x in 𝓝[>] 0, c x ∈ H₂) ∧ B 0 = u ∧ B 1 = v ∧
      HasDerivAt (fun x : ℝ => chartAt E (a s) (c x)) (B 2) 0 := by
  obtain ⟨ψ, hψs, hψi, hψo, hψa, hψ2, hψ⟩ := exists_straightening h
  obtain ⟨hemb, A, -, hA, -⟩ := exists_hasFDerivAt_of_preserves hψs hψi hψo
  obtain ⟨l, hl, el⟩ := (hψ A hA).1 u hu hu0
  obtain ⟨m, hm, em⟩ := (hψ A hA).2 v hv hv0
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hm.ne'
  have hline : HasDerivAt (fun x : ℝ => x • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 2 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  refine ⟨fun x => ψ (x • EuclideanSpace.single 2 1),
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map A.toLinearEquiv).unitsSMul
      ![(Units.mk0 l hl.ne')⁻¹, (Units.mk0 m hm0)⁻¹, 1],
    (hemb.continuous.comp (continuous_id.smul continuous_const)).continuousAt, by simp [hψa], ?_,
    ?_, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp [hψ2, hx.le]
  · simp [Basis.unitsSMul_apply, el, Units.smul_def, smul_smul, hl.ne']
  · simp [Basis.unitsSMul_apply, em, Units.smul_def, smul_smul, hm0]
  · have h2 := hA.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    simpa [Basis.unitsSMul_apply, Function.comp_def, hψa] using h2

end Checks.Heegaard
