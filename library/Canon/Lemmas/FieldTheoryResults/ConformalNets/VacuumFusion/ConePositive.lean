/-
Modular conjugations pulled back along isometries that respect natural cones.
-/
import Canon.Lemmas.VonNeumann.SpatialTensor.StandardForm
import Canon.Lemmas.VonNeumann.StandardForm.Corner

/-!
# Natural cones along isometries and tensor products

A vector of a natural cone that `a J a J` kills is killed by `a`, so a weighted sum of vectors of
the cone sees all of them. An isometry into a standard space that carries the generators of an
algebra `N` into the algebra there and a total countable family into the cone pulls the modular
conjugation back: it is the modular conjugation of `N` at a weighted sum, as soon as it carries
the commutant of `N` into `N`. On spatial tensor products `f ⊗ η` is completely positive between
natural cones when both factors are, so `1 ⊗ η` preserves natural cones.

## Main results

* `FieldTheoryResults.ConformalNets.apply_eq_zero_of_conjOp`: `a J a J ξ = 0` gives `a ξ = 0` on the cone.
* `FieldTheoryResults.ConformalNets.exists_conjugation_of_isometry`,
  `FieldTheoryResults.ConformalNets.exists_cyclicSeparating_of_isometry`: the pulled back conjugation.
* `FieldTheoryResults.ConformalNets.id_generators_nonneg`: the identity of a cone is completely positive.
* `FieldTheoryResults.ConformalNets.tensor_nonneg`: tensor products of completely positive maps.
* `FieldTheoryResults.ConformalNets.map_one_nonneg`, `FieldTheoryResults.ConformalNets.map_one_mem_naturalCone`:
  completely positive maps tensored with one.
-/

open Filter Topology TomitaTakesaki VonNeumannAlgebra
open HilbertTensor (inner_tensorVector map_tensorVector)
open scoped InnerProductSpace ComplexOrder MatrixOrder

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [CompleteSpace T]
  {M : VonNeumannAlgebra T} {Ω : T} (hΩ : IsCyclicSeparating M Ω)

/-- A complex number that a line keeps in the nonnegative reals has no slope. -/
theorem eq_zero_of_nonneg_line {c z : ℂ} (h : ∀ s : ℝ, 0 ≤ c + (s : ℂ) * z) : z = 0 := by
  have h0 := h 0
  have him : ∀ s : ℝ, c.im + s * z.im = 0 := fun s => by
    simpa using (Complex.nonneg_iff.1 (h s)).2.symm
  have hre : ∀ s : ℝ, 0 ≤ c.re + s * z.re := fun s => by
    simpa using (Complex.nonneg_iff.1 (h s)).1
  refine Complex.ext ?_ ?_
  · by_contra hz
    simp only [Complex.zero_re] at hz
    have := hre (-(c.re + 1) / z.re)
    rw [div_mul_cancel₀ _ hz] at this
    linarith
  · have h₁ := him 1
    have h₂ := him 0
    simp only [Complex.zero_im]
    linarith

include hΩ

/-- The natural cone spans a dense subspace. -/
theorem dense_span_naturalCone : Dense (Submodule.span ℂ hΩ.naturalCone : Set T) :=
  hΩ.standardForm.dense_span_cone

/-- A vector orthogonal to the natural cone is zero. -/
theorem eq_zero_of_inner_naturalCone {v : T} (h : ∀ η ∈ hΩ.naturalCone, ⟪η, v⟫_ℂ = 0) :
    v = 0 :=
  (dense_span_naturalCone hΩ).eq_zero_of_inner_right (𝕜 := ℂ) fun w hw =>
    Submodule.span_induction (p := fun x _ => ⟪x, v⟫_ℂ = 0) h (inner_zero_left _)
      (fun x y _ _ hx hy => by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx => by rw [inner_smul_left, hx, mul_zero]) hw

/-- **A vector of the cone that `a J a J` kills is killed by `a`.** -/
theorem apply_eq_zero_of_conjOp {a : T →L[ℂ] T} (ha : a ∈ M) {ξ : T} (hξ : ξ ∈ hΩ.naturalCone)
    (h : a (hΩ.subspace.conjOp a ξ) = 0) : a ξ = 0 := by
  refine eq_zero_of_inner_naturalCone hΩ fun η hη => ?_
  set B := hΩ.subspace.conjOp a ξ with hB
  have key : ∀ t : ℂ, 0 ≤ ⟪η, ξ⟫_ℂ + t * ⟪η, a ξ⟫_ℂ + (starRingEnd ℂ) t * ⟪η, B⟫_ℂ := fun t => by
    have hm := hΩ.inner_naturalCone_nonneg hη (hΩ.mul_conjOp_mem_naturalCone
      (add_mem (one_mem M) (VonNeumannAlgebra.smul_mem M t ha)) hξ)
    have e : hΩ.subspace.conjOp (1 + t • a) ξ = ξ + (starRingEnd ℂ) t • B := by
      rw [hB, StandardSubspace.conjOp_apply, StandardSubspace.conjOp_apply]
      simp only [add_apply, one_apply_eq_self, smul_apply, map_add, StandardSubspace.J_smul,
        StandardSubspace.J_J, RCLike.star_def]
    rw [e] at hm
    simp only [add_apply, one_apply_eq_self, smul_apply, map_add, map_smul, h, smul_zero,
      add_zero, inner_add_right, inner_smul_right] at hm
    convert hm using 1
  have h1 : ⟪η, a ξ⟫_ℂ + ⟪η, B⟫_ℂ = 0 := eq_zero_of_nonneg_line (c := ⟪η, ξ⟫_ℂ) fun s => by
    have := key s
    rw [Complex.conj_ofReal] at this
    convert this using 1
    ring
  have h2 : Complex.I * (⟪η, a ξ⟫_ℂ - ⟪η, B⟫_ℂ) = 0 :=
    eq_zero_of_nonneg_line (c := ⟪η, ξ⟫_ℂ) fun s => by
      have := key ((s : ℂ) * Complex.I)
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I] at this
      convert this using 1
      ring
  have h3 := (mul_eq_zero.1 h2).resolve_left Complex.I_ne_zero
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h3

omit hΩ

section Isometry

variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (w : L →ₗᵢ[ℂ] T)

/-- The adjoint of an isometry is a left inverse. -/
theorem adjoint_apply_isometry (v : L) : w.toContinuousLinearMap.adjoint (w v) = v :=
  ext_inner_left ℂ fun u => by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact w.inner_map_map u v

/-- **Generators intertwined by an isometry make the generated algebra intertwined.** -/
theorem exists_intertwined_of_generated {N : VonNeumannAlgebra L} {G : Set (L →L[ℂ] L)}
    (hN : N ≤ generated G)
    (hG : ∀ g ∈ G, ∃ m ∈ M, (∀ v, w (g v) = m (w v)) ∧ ∀ v, w (star g v) = star m (w v))
    {z : L →L[ℂ] L} (hz : z ∈ N) :
    ∃ m ∈ M, (∀ v, w (z v) = m (w v)) ∧ ∀ v, w (star z v) = star m (w v) := by
  let c := w.toContinuousLinearMap
  let P := c ∘L c.adjoint
  have hPs : star P = P := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  let M₀ := ofCommutant ((M.commutant : Set (T →L[ℂ] T)) ∪ {P})
  have hle : ∀ m ∈ M₀, m ∈ M := fun m hm => by
    rw [← commutant_commutant M, mem_commutant_iff]
    exact fun g hg => (mem_ofCommutant.1 hm g (Or.inl hg)).1
  have hP : ∀ m ∈ M₀, P * m = m * P := fun m hm => (mem_ofCommutant.1 hm P (Or.inr rfl)).1
  have hinv : ∀ m ∈ M₀, ∀ v, ∃ u, w u = m (w v) := fun m hm v =>
    ⟨c.adjoint (m (w v)), (DFunLike.congr_fun (hP m hm) (w v)).trans
      (congrArg (fun x => m (w x)) (adjoint_apply_isometry w v))⟩
  obtain ⟨f, hf, hfw⟩ := exists_rep_of_isometry (S := (M₀ : Set (T →L[ℂ] T)))
    (fun x hx => subset_generated _ hx) M₀.toStarSubalgebra.subtype
    ⟨fun _ => le_rfl, fun _ _ => tendsto_comap.mono_left inf_le_left⟩ w fun s hs =>
      ⟨⟨s, hs⟩, rfl, fun v => ⟨hinv s hs v, hinv _ (star_mem hs) v⟩⟩
  have hNf : N ≤ IsNormalMap.range f hf := fun x hx => generated_le (fun g hg => by
    obtain ⟨m, hm, hmw, hmw'⟩ := hG g hg
    have e1 : c ∘L g = m ∘L c := ContinuousLinearMap.ext hmw
    have e2 : c.adjoint ∘L m = g ∘L c.adjoint := by
      have h2 : c ∘L star g = star m ∘L c := ContinuousLinearMap.ext hmw'
      have := congrArg ContinuousLinearMap.adjoint h2
      simpa only [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
        star_star] using this.symm
    have hPm : P * m = m * P := by
      show (c ∘L c.adjoint) ∘L m = m ∘L c ∘L c.adjoint
      rw [ContinuousLinearMap.comp_assoc, e2, ← ContinuousLinearMap.comp_assoc, e1,
        ContinuousLinearMap.comp_assoc]
    have hm₀ : m ∈ M₀ := mem_ofCommutant.2 fun y hy => by
      rcases hy with hy | hy
      · exact ⟨(mem_commutant_iff.1 hy m hm).symm,
          (mem_commutant_iff.1 (star_mem hy) m hm).symm⟩
      · rw [Set.mem_singleton_iff.1 hy, hPs]
        exact ⟨hPm, hPm⟩
    exact IsNormalMap.mem_range.2 ⟨⟨m, hm₀⟩, ContinuousLinearMap.ext fun v => w.injective <| by
      rw [hfw, hmw]
      rfl⟩) (hN hx)
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 (hNf hz)
  refine ⟨x, hle _ x.2, hfw x, fun v => ?_⟩
  rw [← map_star, hfw]
  rfl

include hΩ

/-- **The conjugation pulls back along an isometry that carries a total family into the cone.** -/
theorem exists_conjugation_of_isometry {κ : Type} {Φ : κ → L}
    (hΦ : ∀ k, w (Φ k) ∈ hΩ.naturalCone) (hd : Dense (Submodule.span ℂ (Set.range Φ) : Set L)) :
    ∃ j : L ≃ₗᵢ⋆[ℂ] L, (∀ v, j (j v) = v) ∧ ∀ v, w (j v) = hΩ.subspace.J (w v) := by
  let K := hΩ.subspace
  have hmem : ∀ v, ∃ u, w u = K.J (w v) := fun v => by
    refine hd.induction (P := fun v => ∃ u, w u = K.J (w v)) (fun x hx => ?_) ?_ v
    · induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact ⟨Φ k, (hΩ.J_of_mem_naturalCone (hΦ k)).symm⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨u, hu⟩ := hx
        obtain ⟨u', hu'⟩ := hy
        exact ⟨u + u', by rw [map_add, map_add, map_add, hu, hu']⟩
      | smul c x _ hx =>
        obtain ⟨u, hu⟩ := hx
        exact ⟨(starRingEnd ℂ) c • u, by rw [map_smul, map_smul, StandardSubspace.J_smul, hu,
          RCLike.star_def]⟩
    · exact w.isometry.isClosedEmbedding.isClosed_range.preimage
        (K.J.continuous.comp w.continuous)
  choose j hj using hmem
  have hjj : ∀ v, j (j v) = v := fun v => w.injective (by rw [hj, hj, StandardSubspace.J_J])
  refine ⟨⟨⟨⟨⟨j, fun x y => w.injective ?_⟩, fun c x => w.injective ?_⟩, j, hjj, hjj⟩,
    fun x => ?_⟩, hjj, hj⟩
  · rw [map_add, hj, hj, hj, map_add, map_add]
  · show w (j (c • x)) = w ((starRingEnd ℂ) c • j x)
    rw [map_smul, hj, hj, map_smul, StandardSubspace.J_smul, RCLike.star_def]
  · show ‖j x‖ = ‖x‖
    rw [← w.norm_map, hj, StandardSubspace.norm_J, w.norm_map]

/-- **The pulled back conjugation is modular.** If every element of `N` is intertwined by the
isometry with one of `M` and the pulled back conjugation carries the commutant of `N` into `N`,
then it is the modular conjugation of a cyclic separating vector of `N`. -/
theorem exists_cyclicSeparating_of_isometry {κ : Type} [Countable κ] {Φ : κ → L}
    (hΦ : ∀ k, w (Φ k) ∈ hΩ.naturalCone) (hd : Dense (Submodule.span ℂ (Set.range Φ) : Set L))
    {j : L ≃ₗᵢ⋆[ℂ] L} (hjj : ∀ v, j (j v) = v) (hj : ∀ v, w (j v) = hΩ.subspace.J (w v))
    {N : VonNeumannAlgebra L} (hN : ∀ z ∈ N, ∃ m ∈ M, ∀ v, w (z v) = m (w v))
    (hN' : ∀ b ∈ N.commutant, antiConj j b ∈ N) :
    ∃ (Φ₀ : L) (h : IsCyclicSeparating N Φ₀), w Φ₀ ∈ hΩ.naturalCone ∧
      ∀ v, h.subspace.J v = j v := by
  classical
  have : Encodable κ := Encodable.ofCountable κ
  obtain ⟨ε, hε, C, hC, -⟩ := posSumOfEncodable zero_lt_one κ
  let c : κ → ℝ := fun k => ε k / (1 + ‖Φ k‖)
  have hc : ∀ k, 0 < c k := fun k => div_pos (hε k) (by positivity)
  have hsum : Summable fun k => (c k : ℂ) • Φ k := by
    refine Summable.of_norm_bounded hC.summable fun k => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc k)]
    show ε k / (1 + ‖Φ k‖) * ‖Φ k‖ ≤ ε k
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (Φ k)]) (hε k).le
  set Φ₀ := ∑' k, (c k : ℂ) • Φ k with hΦ₀
  have hw0 : HasSum (fun k => (c k : ℂ) • w (Φ k)) (w Φ₀) := by
    refine (hsum.hasSum.mapL w.toContinuousLinearMap).congr_fun fun k => ?_
    exact (map_smul w.toContinuousLinearMap _ _).symm
  have hcone : w Φ₀ ∈ hΩ.naturalCone := by
    refine hΩ.mem_naturalCone_iff.2 fun η hη => ?_
    have h1 := (hw0.mapL (innerSL ℂ η))
    have h0 : 0 ≤ ⟪η, w Φ₀⟫_ℂ := h1.nonneg fun k => by
      rw [innerSL_apply_apply, inner_smul_right]
      exact mul_nonneg (Complex.zero_le_real.2 (hc k).le)
        (hΩ.inner_naturalCone_nonneg hη (hΦ k))
    rw [← inner_conj_symm, Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 h0).2.symm]
    exact h0
  have hkill : ∀ m ∈ M, m (w Φ₀) = 0 → ∀ k, m (w (Φ k)) = 0 := fun m hm h k => by
    refine apply_eq_zero_of_conjOp hΩ hm (hΦ k) (eq_zero_of_inner_naturalCone hΩ fun η hη => ?_)
    let R := (innerSL ℂ η).comp (m ∘L hΩ.subspace.conjOp m)
    have hterm : ∀ l, 0 ≤ R ((c l : ℂ) • w (Φ l)) := fun l => by
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (Complex.zero_le_real.2 (hc l).le)
        (hΩ.inner_naturalCone_nonneg hη (hΩ.mul_conjOp_mem_naturalCone hm (hΦ l)))
    have h0 : R (w Φ₀) = 0 := by
      show ⟪η, m (hΩ.subspace.conjOp m (w Φ₀))⟫_ℂ = 0
      rw [← hΩ.conjOp_comm hm hm, h, map_zero, inner_zero_right]
    have hR := hw0.mapL R
    rw [h0] at hR
    have := congrFun ((hasSum_zero_iff_of_nonneg hterm).1 hR) k
    rw [map_smul, Pi.zero_apply, smul_eq_zero] at this
    exact this.resolve_left (Complex.ofReal_ne_zero.2 (hc k).ne')
  have hsep : ∀ z ∈ N, z Φ₀ = 0 → z = 0 := fun z hz h => by
    obtain ⟨m, hm, hmw⟩ := hN z hz
    refine ContinuousLinearMap.ext_on hd fun x hx => ?_
    obtain ⟨k, rfl⟩ := hx
    refine w.injective ?_
    rw [hmw, hkill m hm (by rw [← hmw, h, map_zero]) k, zero_apply, map_zero]
  have hjΦ : j Φ₀ = Φ₀ := w.injective (by rw [hj, hΩ.J_of_mem_naturalCone hcone])
  have hsep' : ∀ b ∈ N.commutant, b Φ₀ = 0 → b = 0 := fun b hb h => by
    have h0 := hsep _ (hN' b hb) (by rw [antiConj_apply, hjΦ, h, map_zero])
    refine ContinuousLinearMap.ext fun v => j.injective ?_
    have := DFunLike.congr_fun h0 (j v)
    rw [antiConj_apply, hjj, zero_apply] at this
    rw [this, zero_apply, map_zero]
  have h := IsCyclicSeparating.of_separating (dense_apply_of_commutant_separating N hsep') hsep
  refine ⟨Φ₀, h, hcone, fun v => (h.J_eq_of_positive j hjj hjΦ (fun a ha => ?_) hN'
    (fun a ha has => ?_) v).symm⟩
  · obtain ⟨m, hm, hmw⟩ := hN a ha
    refine mem_commutant_iff.2 fun g hg => ?_
    obtain ⟨m', hm', hmw'⟩ := hN g hg
    refine ContinuousLinearMap.ext fun u => w.injective ?_
    simp only [mul_apply_eq_comp, antiConj_apply]
    rw [hmw', hj, hj, hmw, hmw, hj, hj, hmw', ← StandardSubspace.conjOp_apply,
      ← StandardSubspace.conjOp_apply, hΩ.conjOp_comm hm hm']
  · obtain ⟨m, hm, hmw⟩ := hN a ha
    rw [inner_isSelfAdjoint has, ← w.inner_map_map, hmw, hj, hmw]
    have hJ : hΩ.subspace.J (m (w Φ₀)) = hΩ.subspace.conjOp m (w Φ₀) := by
      rw [StandardSubspace.conjOp_apply, hΩ.J_of_mem_naturalCone hcone]
    rw [hJ]
    exact hΩ.inner_naturalCone_nonneg hcone (hΩ.mul_conjOp_mem_naturalCone hm hcone)

end Isometry

omit hΩ

section Tensor

variable {X H : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : VonNeumannAlgebra X} {M₁ : VonNeumannAlgebra H} {ξ : X} {t₁ : H}

/-- The standard form of a cyclic separating vector has that algebra as image. -/
theorem algebra_standardForm (hξ : IsCyclicSeparating A ξ) : hξ.standardForm.algebra = A :=
  SetLike.ext fun z => ⟨fun h => by
    obtain ⟨x, hx⟩ := IsNormalMap.mem_range.1 h
    exact hx ▸ x.2, fun h => IsNormalMap.mem_range.2 ⟨⟨z, h⟩, rfl⟩⟩

/-- Tensor products of cyclic separating vectors are cyclic separating. -/
theorem isCyclicSeparating_tensorVector (hξ : IsCyclicSeparating A ξ)
    (ht : IsCyclicSeparating M₁ t₁) :
    IsCyclicSeparating (spatialTensor A M₁) (tensorVector ξ t₁) :=
  ⟨dense_apply_tensorVector hξ.dense ht.dense, by
    rw [commutant_spatialTensor A M₁]
    exact dense_apply_tensorVector hξ.dense_commutant ht.dense_commutant⟩

/-- The modular conjugation of a tensor product is the product of the conjugations. -/
theorem J_tensorVector (hξ : IsCyclicSeparating A ξ) (ht : IsCyclicSeparating M₁ t₁)
    (hΩ₁ : IsCyclicSeparating (spatialTensor A M₁) (tensorVector ξ t₁)) (x : X) (y : H) :
    hΩ₁.subspace.J (tensorVector x y) = tensorVector (hξ.subspace.J x) (ht.subspace.J y) := by
  let S := hξ.standardForm
  let T' := ht.standardForm
  obtain ⟨J, hJJ, hJ⟩ := exists_conjugation_tensor S.J T'.J S.J_J T'.J_J
  have key : ∀ (A' : VonNeumannAlgebra X) (B' : VonNeumannAlgebra H), A' = A → B' = M₁ →
      ∀ h : IsCyclicSeparating (spatialTensor A' B') (tensorVector ξ t₁),
        h.subspace.J (tensorVector x y) = hΩ₁.subspace.J (tensorVector x y) := by
    rintro _ _ rfl rfl h
    rfl
  have hΩ' : IsCyclicSeparating (spatialTensor S.algebra T'.algebra) (tensorVector ξ t₁) := by
    rw [show S.algebra = A from algebra_standardForm hξ,
      show T'.algebra = M₁ from algebra_standardForm ht]
    exact hΩ₁
  rw [← key S.algebra T'.algebra (algebra_standardForm hξ) (algebra_standardForm ht) hΩ']
  exact (S.J_tensor_eq T' J hJJ hJ hξ.self_mem_naturalCone ht.self_mem_naturalCone hΩ' _).trans
    (hJ x y)

/-- An element of a bicommutant is approximated together with its adjoint at finitely many
vectors. -/
theorem exists_approx {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {R : VonNeumannAlgebra E} (S : StarSubalgebra ℂ (E →L[ℂ] E))
    (hS : (R : Set (E →L[ℂ] E)) ⊆ Set.centralizer (Set.centralizer (S : Set (E →L[ℂ] E))))
    {a : E →L[ℂ] E} (ha : a ∈ R) {ι : Type} [Fintype ι] (u v : ι → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ S, ∀ i, ‖a (u i) - b (u i)‖ < ε ∧ ‖star a (v i) - star b (v i)‖ < ε := by
  set a₁ := (2⁻¹ : ℂ) • (a + star a) with ha₁
  set a₂ := (2⁻¹ * Complex.I : ℂ) • (star a - a) with ha₂
  have hs₁ : IsSelfAdjoint a₁ := by
    rw [ha₁, isSelfAdjoint_iff, star_smul, star_add, star_star, RCLike.star_def, map_inv₀,
      map_ofNat, add_comm (star a) a]
  have hs₂ : IsSelfAdjoint a₂ := by
    rw [ha₂, isSelfAdjoint_iff, star_smul, star_sub, star_star, RCLike.star_def, map_mul,
      map_inv₀, map_ofNat, Complex.conj_I, mul_neg, neg_smul, ← smul_neg, neg_sub]
  have hsum : a = a₁ + Complex.I • a₂ := by
    rw [ha₁, ha₂, smul_smul, mul_left_comm, Complex.I_mul_I]
    module
  have hm₁ : a₁ ∈ R := R.smul_mem _ (add_mem ha (star_mem ha))
  have hm₂ : a₂ ∈ R := R.smul_mem _ (sub_mem (star_mem ha) ha)
  obtain ⟨b₁, hb₁, hb₁s, hb₁'⟩ :=
    Bicommutant.exists_isSelfAdjoint_forall_norm_apply_sub_lt S (hS hm₁) hs₁ (Sum.elim u v)
      (half_pos hε)
  obtain ⟨b₂, hb₂, hb₂s, hb₂'⟩ :=
    Bicommutant.exists_isSelfAdjoint_forall_norm_apply_sub_lt S (hS hm₂) hs₂ (Sum.elim u v)
      (half_pos hε)
  refine ⟨b₁ + Complex.I • b₂, add_mem hb₁ (SMulMemClass.smul_mem _ hb₂), fun i => ⟨?_, ?_⟩⟩
  · conv_lhs => rw [hsum]
    simp only [add_apply, smul_apply, add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have := hb₁' (Sum.inl i)
    have := hb₂' (Sum.inl i)
    simp only [Sum.elim_inl] at *
    linarith
  · conv_lhs => rw [hsum]
    simp only [star_add, star_smul, hs₁.star_eq, hs₂.star_eq, hb₁s.star_eq, hb₂s.star_eq,
      add_apply, smul_apply, add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_star, Complex.norm_I, one_mul]
    have := hb₁' (Sum.inr i)
    have := hb₂' (Sum.inr i)
    simp only [Sum.elim_inr] at *
    linarith

/-- A family of generators is paired nonnegatively with a family of vectors once the elements of
a dense subalgebra give families that are. -/
theorem inner_generators_nonneg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {R : VonNeumannAlgebra E} {Ψ : E} (hΨ : IsCyclicSeparating R Ψ)
    (S : StarSubalgebra ℂ (E →L[ℂ] E))
    (hS : (R : Set (E →L[ℂ] E)) ⊆ Set.centralizer (Set.centralizer (S : Set (E →L[ℂ] E))))
    {P : Type} [Fintype P] (u : P → P → E)
    (h : ∀ b : P → E →L[ℂ] E, (∀ p, b p ∈ S) →
      0 ≤ ∑ p, ∑ q, ⟪u p q, b p (hΨ.subspace.J (b q Ψ))⟫_ℂ)
    {a : P → E →L[ℂ] E} (ha : ∀ p, a p ∈ R) :
    0 ≤ ∑ p, ∑ q, ⟪u p q, a p (hΨ.subspace.J (a q Ψ))⟫_ℂ := by
  have hpair : ∀ (b : E →L[ℂ] E) (v w : E), ⟪v, b w⟫_ℂ = ⟪star b v, w⟫_ℂ := fun b v w => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  choose b hb hba using fun (n : ℕ) (p : P) =>
    exists_approx S hS (ha p) (fun _ : P => Ψ) (u p) (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
  have hlim : Tendsto (fun n => ∑ p, ∑ q, ⟪star (b n p) (u p q), hΨ.subspace.J (b n q Ψ)⟫_ℂ)
      atTop (𝓝 (∑ p, ∑ q, ⟪star (a p) (u p q), hΨ.subspace.J (a q Ψ)⟫_ℂ)) := by
    refine tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_
    refine Tendsto.inner ?_ ((hΨ.subspace.J.continuous.tendsto _).comp ?_) <;>
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat) <;>
      rw [norm_sub_rev]
    · exact (hba n p q).2.le
    · exact (hba n q p).1.le
  simp only [hpair]
  exact ge_of_tendsto' hlim fun n => (h (b n) (hb n)).trans_eq (by simp only [hpair])

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {M₂ : VonNeumannAlgebra V} {t₂ : V}

/-- A complex kernel with a nonnegative quadratic form is positive semidefinite. -/
theorem posSemidef_of_sum_nonneg {ι : Type} [Fintype ι] {K : ι → ι → ℂ}
    (h : ∀ c : ι → ℂ, 0 ≤ ∑ i, ∑ j, star (c i) * K i j * c j) : (Matrix.of K).PosSemidef := by
  classical
  rw [← Matrix.isPositive_toEuclideanLin_iff, LinearMap.isPositive_iff_complex]
  intro c
  have e₀ : ⟪c, (Matrix.of K).toEuclideanLin c⟫_ℂ = ∑ i, ∑ j, star (c i) * K i j * c j := by
    simp only [PiLp.inner_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply, RCLike.inner_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [RCLike.star_def]; ring
  have e : ⟪(Matrix.of K).toEuclideanLin c, c⟫_ℂ = ∑ i, ∑ j, star (c i) * K i j * c j := by
    rw [← inner_conj_symm, e₀, Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 (h c)).2.symm]
  rw [e]
  exact ⟨Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.1 (h c)).2),
    (Complex.nonneg_iff.1 (h c)).1⟩

variable {X' : Type} [NormedAddCommGroup X'] [InnerProductSpace ℂ X'] [CompleteSpace X']
  {A' : VonNeumannAlgebra X'} {ξ' : X'}

/-- **A tensor product of completely positive maps is completely positive between the natural
cones of the tensor products.** -/
theorem tensor_nonneg (hξ : IsCyclicSeparating A ξ) (hξ' : IsCyclicSeparating A' ξ')
    (h₁ : IsCyclicSeparating M₁ t₁) (h₂ : IsCyclicSeparating M₂ t₂)
    (hΩ₁ : IsCyclicSeparating (spatialTensor A M₁) (tensorVector ξ t₁))
    (hΩ₂ : IsCyclicSeparating (spatialTensor A' M₂) (tensorVector ξ' t₂))
    (f : X →L[ℂ] X')
    (hf : ∀ {P : Type} [Fintype P] (y : P → X →L[ℂ] X) (z : P → X' →L[ℂ] X'),
      (∀ p, y p ∈ A) → (∀ p, z p ∈ A') →
        0 ≤ ∑ p, ∑ q, ⟪z p (hξ'.subspace.J (z q ξ')), f (y p (hξ.subspace.J (y q ξ)))⟫_ℂ)
    (η : H →L[ℂ] V)
    (hη : ∀ {P : Type} [Fintype P] (y : P → H →L[ℂ] H) (z : P → V →L[ℂ] V),
      (∀ p, y p ∈ M₁) → (∀ p, z p ∈ M₂) →
        0 ≤ ∑ p, ∑ q, ⟪z p (h₂.subspace.J (z q t₂)), η (y p (h₁.subspace.J (y q t₁)))⟫_ℂ)
    {P : Type} [Fintype P] (a : P → HilbertTensor X H →L[ℂ] HilbertTensor X H)
    (b : P → HilbertTensor X' V →L[ℂ] HilbertTensor X' V) (ha : ∀ p, a p ∈ spatialTensor A M₁)
    (hb : ∀ p, b p ∈ spatialTensor A' M₂) :
    0 ≤ ∑ p, ∑ q, ⟪b p (hΩ₂.subspace.J (b q (tensorVector ξ' t₂))),
      HilbertTensor.map f η (a p (hΩ₁.subspace.J (a q (tensorVector ξ t₁))))⟫_ℂ := by
  let F := HilbertTensor.map f η
  -- families in the algebraic tensor products
  have halg : ∀ a : P → HilbertTensor X H →L[ℂ] HilbertTensor X H, (∀ p, a p ∈ tensorSpan A M₁) →
      ∀ b : P → HilbertTensor X' V →L[ℂ] HilbertTensor X' V, (∀ p, b p ∈ tensorSpan A' M₂) →
      0 ≤ ∑ p, ∑ q, ⟪b p (hΩ₂.subspace.J (b q (tensorVector ξ' t₂))),
        F (a p (hΩ₁.subspace.J (a q (tensorVector ξ t₁))))⟫_ℂ := by
    classical
    intro a ha b hb
    choose n c g hga using fun p => Submodule.mem_span_set'.1 (ha p)
    choose n' c' g' hgb using fun p => Submodule.mem_span_set'.1 (hb p)
    choose x₀ hx₀ y hy hxy using fun p i => (g p i).2
    choose x'₀ hx'₀ z hz hxz using fun p i => (g' p i).2
    let x : ∀ p, Fin (n p) → X →L[ℂ] X := fun p i => c p i • x₀ p i
    let x' : ∀ p, Fin (n' p) → X' →L[ℂ] X' := fun p i => c' p i • x'₀ p i
    have hx : ∀ p i, x p i ∈ A := fun p i => A.smul_mem _ (hx₀ p i)
    have hx' : ∀ p i, x' p i ∈ A' := fun p i => A'.smul_mem _ (hx'₀ p i)
    have ea : ∀ p, a p = ∑ i, HilbertTensor.map (x p i) (y p i) := fun p =>
      (hga p).symm.trans (Finset.sum_congr rfl fun i _ => by
        rw [← hxy, HilbertTensor.map_smul_left])
    have eb : ∀ p, b p = ∑ i, HilbertTensor.map (x' p i) (z p i) := fun p =>
      (hgb p).symm.trans (Finset.sum_congr rfl fun i _ => by
        rw [← hxz, HilbertTensor.map_smul_left])
    simp only [ea, eb]
    -- the two kernels
    let K : (Σ p, Fin (n' p) × Fin (n p)) → (Σ p, Fin (n' p) × Fin (n p)) → ℂ := fun i j =>
      ⟪x' i.1 i.2.1 (hξ'.subspace.J (x' j.1 j.2.1 ξ')),
        f (x i.1 i.2.2 (hξ.subspace.J (x j.1 j.2.2 ξ)))⟫_ℂ
    have hK := posSemidef_of_sum_nonneg (K := K) fun c => by
      have h := hf (fun i => x i.1 i.2.2) (fun i => c i • x' i.1 i.2.1) (fun i => hx _ _)
        (fun i => A'.smul_mem _ (hx' _ _))
      convert h using 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [K, smul_apply, StandardSubspace.J_smul, map_smul, inner_smul_left,
        RCLike.star_def, Complex.conj_conj]
      ring
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Σ p, Fin (n' p) × Fin (n p)) (Σ p, Fin (n' p) × Fin (n p)) ℂ,
        ∀ i j, K i j = ∑ k, star (B k i) * B k j := by
      obtain ⟨S, hS, hSS⟩ : ∃ S : Matrix (Σ p, Fin (n' p) × Fin (n p))
          (Σ p, Fin (n' p) × Fin (n p)) ℂ, 0 ≤ S ∧ S * S = Matrix.of K :=
        ⟨_, CFC.sqrt_nonneg _, CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hK)⟩
      refine ⟨S, fun i j => ?_⟩
      have h2 : star S * S = _ := (congrArg (· * S) hS.isSelfAdjoint.star_eq).trans hSS
      exact (congrFun (congrFun h2 i) j).symm
    let L : (Σ p, Fin (n' p) × Fin (n p)) → (Σ p, Fin (n' p) × Fin (n p)) → ℂ := fun i j =>
      ⟪z i.1 i.2.1 (h₂.subspace.J (z j.1 j.2.1 t₂)),
        η (y i.1 i.2.2 (h₁.subspace.J (y j.1 j.2.2 t₁)))⟫_ℂ
    have key : ∀ k, 0 ≤ ∑ i, ∑ j, star (B k i) * B k j * L i j := fun k => by
      have h := hη (fun i => y i.1 i.2.2) (fun i => B k i • z i.1 i.2.1) (fun i => hy _ _)
        (fun i => M₂.smul_mem _ (hz _ _))
      convert h using 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [L, smul_apply, StandardSubspace.J_smul, map_smul, inner_smul_left,
        RCLike.star_def, Complex.conj_conj]
      ring
    have hfirst : ∀ p q (j : Fin (n' p)) (i : Fin (n p)) (j' : Fin (n' q)) (i' : Fin (n q)),
        ⟪x' p j (hξ'.subspace.J (x' q j' ξ')), f (x p i (hξ.subspace.J (x q i' ξ)))⟫_ℂ =
          ∑ k, star (B k ⟨p, j, i⟩) * B k ⟨q, j', i'⟩ := fun p q j i j' i' =>
      hB ⟨p, j, i⟩ ⟨q, j', i'⟩
    have htot : ∑ p, ∑ q, ⟪(∑ j, HilbertTensor.map (x' p j) (z p j)) (hΩ₂.subspace.J
          ((∑ j, HilbertTensor.map (x' q j) (z q j)) (tensorVector ξ' t₂))),
        F ((∑ i, HilbertTensor.map (x p i) (y p i)) (hΩ₁.subspace.J
          ((∑ i, HilbertTensor.map (x q i) (y q i)) (tensorVector ξ t₁))))⟫_ℂ =
        ∑ k, ∑ i, ∑ j, star (B k i) * B k j * L i j := by
      have e : ∀ p q, ⟪(∑ j, HilbertTensor.map (x' p j) (z p j)) (hΩ₂.subspace.J
            ((∑ j, HilbertTensor.map (x' q j) (z q j)) (tensorVector ξ' t₂))),
          F ((∑ i, HilbertTensor.map (x p i) (y p i)) (hΩ₁.subspace.J
            ((∑ i, HilbertTensor.map (x q i) (y q i)) (tensorVector ξ t₁))))⟫_ℂ =
          ∑ r : Fin (n' p) × Fin (n p), ∑ r' : Fin (n' q) × Fin (n q),
            ∑ k, star (B k ⟨p, r⟩) * B k ⟨q, r'⟩ * L ⟨p, r⟩ ⟨q, r'⟩ := fun p q => by
        simp only [sum_apply, map_sum, map_tensorVector, F, inner_sum, sum_inner,
          J_tensorVector hξ h₁ hΩ₁, J_tensorVector hξ' h₂ hΩ₂, inner_tensorVector,
          hfirst, Finset.sum_mul, L]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Eq.trans ?_ Finset.sum_comm
        exact Finset.sum_congr rfl fun i _ => ((Finset.sum_congr rfl fun i' _ =>
          Finset.sum_comm).trans Finset.sum_comm).trans
            (Finset.sum_congr rfl fun j _ => Finset.sum_comm)
      simp only [e]
      refine Eq.trans ?_ (Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
        Finset.sum_comm)
      refine Eq.trans ?_ (Fintype.sum_sigma _).symm
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun r _ => ?_)
      exact (Fintype.sum_sigma (fun j => ∑ k, star (B k ⟨p, r⟩) * B k j * L ⟨p, r⟩ j)).symm
    rw [htot]
    exact Finset.sum_nonneg fun k _ => key k
  have hflip : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : P → P → E),
      0 ≤ ∑ p, ∑ q, ⟪u p q, v p q⟫_ℂ → 0 ≤ ∑ p, ∑ q, ⟪v p q, u p q⟫_ℂ := by
    intro E _ _ u v h
    have e : ∑ p, ∑ q, ⟪v p q, u p q⟫_ℂ = star (∑ p, ∑ q, ⟪u p q, v p q⟫_ℂ) := by
      simp only [RCLike.star_def, map_sum, inner_conj_symm]
    rw [e]
    exact star_nonneg_iff.2 h
  have hsub : ∀ a : P → HilbertTensor X H →L[ℂ] HilbertTensor X H, (∀ p, a p ∈ tensorSpan A M₁) →
      0 ≤ ∑ p, ∑ q, ⟪b p (hΩ₂.subspace.J (b q (tensorVector ξ' t₂))),
        F (a p (hΩ₁.subspace.J (a q (tensorVector ξ t₁))))⟫_ℂ := fun a ha =>
    hflip _ _ (inner_generators_nonneg hΩ₂ _ spatialTensor_subset_centralizer_tensorSpan _
      (fun b hb => hflip _ _ (halg a ha b hb)) hb)
  have h := inner_generators_nonneg hΩ₁ _ spatialTensor_subset_centralizer_tensorSpan
    (fun p q => F.adjoint (b p (hΩ₂.subspace.J (b q (tensorVector ξ' t₂)))))
    (fun a ha => by simpa only [ContinuousLinearMap.adjoint_inner_left] using hsub a ha) ha
  simpa only [ContinuousLinearMap.adjoint_inner_left] using h

/-- The identity of a natural cone is completely positive. -/
theorem id_generators_nonneg (hξ : IsCyclicSeparating A ξ) {P : Type} [Fintype P] (y z : P → X →L[ℂ] X)
    (hy : ∀ p, y p ∈ A) (hz : ∀ p, z p ∈ A) :
    0 ≤ ∑ p, ∑ q, ⟪z p (hξ.subspace.J (z q ξ)),
      (1 : X →L[ℂ] X) (y p (hξ.subspace.J (y q ξ)))⟫_ℂ := by
  have hK := hξ.standardForm.posSemidef_inner_J (fun p => star (z p) * y p)
    (fun p => hξ.standardForm.rep_mem_algebra ⟨_, mul_mem (star_mem (hz p)) (hy p)⟩)
    hξ.self_mem_naturalCone
  have h := hK.dotProduct_mulVec_nonneg (fun _ => 1)
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_one, one_mul,
    mul_one] at h
  refine h.trans_eq (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
  have e : ∀ {a b : X →L[ℂ] X}, a ∈ A → b ∈ A →
      a (hξ.subspace.J (b ξ)) = hξ.subspace.conjOp b (a ξ) := fun {a b} ha hb => by
    rw [hξ.conjOp_comm hb ha, hξ.conjOp_apply_self]
  show ⟪star (star (z p) * y p) ξ, hξ.subspace.J ((star (z q) * y q) ξ)⟫_ℂ =
    ⟪z p (hξ.subspace.J (z q ξ)), y p (hξ.subspace.J (y q ξ))⟫_ℂ
  have hm := mul_mem (star_mem (hz q)) (hy q)
  symm
  rw [e (hz p) (hz q), e (hy p) (hy q), StandardSubspace.conjOp_apply,
    StandardSubspace.conjOp_apply, StandardSubspace.inner_J_J, star_mul, star_star,
    ← ContinuousLinearMap.adjoint_inner_left (z q), ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp (star (z q)), e hm (hy p), StandardSubspace.conjOp_apply,
    StandardSubspace.inner_J_J, mul_apply_eq_comp (star (y p)),
    ContinuousLinearMap.star_eq_adjoint (y p), ContinuousLinearMap.adjoint_inner_left]

/-- **A completely positive map between natural cones tensored with one is completely positive
between those of the tensor products.** -/
theorem map_one_nonneg (hξ : IsCyclicSeparating A ξ) (h₁ : IsCyclicSeparating M₁ t₁)
    (h₂ : IsCyclicSeparating M₂ t₂)
    (hΩ₁ : IsCyclicSeparating (spatialTensor A M₁) (tensorVector ξ t₁))
    (hΩ₂ : IsCyclicSeparating (spatialTensor A M₂) (tensorVector ξ t₂))
    (η : H →L[ℂ] V)
    (hη : ∀ {P : Type} [Fintype P] (y : P → H →L[ℂ] H) (z : P → V →L[ℂ] V),
      (∀ p, y p ∈ M₁) → (∀ p, z p ∈ M₂) →
        0 ≤ ∑ p, ∑ q, ⟪z p (h₂.subspace.J (z q t₂)), η (y p (h₁.subspace.J (y q t₁)))⟫_ℂ)
    {P : Type} [Fintype P] (a : P → HilbertTensor X H →L[ℂ] HilbertTensor X H)
    (b : P → HilbertTensor X V →L[ℂ] HilbertTensor X V) (ha : ∀ p, a p ∈ spatialTensor A M₁)
    (hb : ∀ p, b p ∈ spatialTensor A M₂) :
    0 ≤ ∑ p, ∑ q, ⟪b p (hΩ₂.subspace.J (b q (tensorVector ξ t₂))),
      HilbertTensor.map (1 : X →L[ℂ] X) η
        (a p (hΩ₁.subspace.J (a q (tensorVector ξ t₁))))⟫_ℂ :=
  tensor_nonneg hξ hξ h₁ h₂ hΩ₁ hΩ₂ 1 (id_generators_nonneg hξ) η hη a b ha hb

/-- **A completely positive map between natural cones tensored with one preserves the cones of
the tensor products.** -/
theorem map_one_mem_naturalCone (hξ : IsCyclicSeparating A ξ) (h₁ : IsCyclicSeparating M₁ t₁)
    (h₂ : IsCyclicSeparating M₂ t₂)
    (hΩ₁ : IsCyclicSeparating (spatialTensor A M₁) (tensorVector ξ t₁))
    (hΩ₂ : IsCyclicSeparating (spatialTensor A M₂) (tensorVector ξ t₂))
    (η : H →L[ℂ] V)
    (hη : ∀ {P : Type} [Fintype P] (y : P → H →L[ℂ] H) (z : P → V →L[ℂ] V),
      (∀ p, y p ∈ M₁) → (∀ p, z p ∈ M₂) →
        0 ≤ ∑ p, ∑ q, ⟪z p (h₂.subspace.J (z q t₂)), η (y p (h₁.subspace.J (y q t₁)))⟫_ℂ)
    {v : HilbertTensor X H} (hv : v ∈ hΩ₁.naturalCone) :
    HilbertTensor.map (1 : X →L[ℂ] X) η v ∈ hΩ₂.naturalCone := by
  let F := HilbertTensor.map (1 : X →L[ℂ] X) η
  have hgen : ∀ a ∈ spatialTensor A M₁, ∀ b ∈ spatialTensor A M₂,
      0 ≤ ⟪b (hΩ₂.subspace.J (b (tensorVector ξ t₂))),
        F (a (hΩ₁.subspace.J (a (tensorVector ξ t₁))))⟫_ℂ := fun a ha b hb => by
    simpa using map_one_nonneg hξ h₁ h₂ hΩ₁ hΩ₂ η hη (P := Unit) (fun _ => a) (fun _ => b)
      (fun _ => ha) fun _ => hb
  refine hΩ₂.mem_naturalCone_iff.2 fun w hw => ?_
  suffices h : 0 ≤ ⟪w, F v⟫_ℂ by
    rw [← inner_conj_symm, Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 h).2.symm]
    exact h
  have closure_step : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] {R : VonNeumannAlgebra E} {Ψ : E} (hΨ : IsCyclicSeparating R Ψ) (u : E),
      (∀ a ∈ R, 0 ≤ ⟪u, a (hΨ.subspace.J (a Ψ))⟫_ℂ) → ∀ x ∈ hΨ.naturalCone, 0 ≤ ⟪u, x⟫_ℂ := by
    intro E _ _ _ R Ψ hΨ u h x hx
    have hc : Convex ℝ {x : E | 0 ≤ ⟪u, x⟫_ℂ} := fun p hp q hq s t hs ht _ => by
      simp only [Set.mem_ofPred_eq] at hp hq ⊢
      rw [inner_add_right, ← Complex.coe_smul s, ← Complex.coe_smul t, inner_smul_right,
        inner_smul_right]
      exact add_nonneg (mul_nonneg (Complex.zero_le_real.2 hs) hp)
        (mul_nonneg (Complex.zero_le_real.2 ht) hq)
    refine (isClosed_Ici.preimage (continuous_const.inner continuous_id :
      Continuous fun w : E => ⟪u, w⟫_ℂ)).closure_subset_iff.2 (convexHull_min ?_ hc) hx
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  have hflip : ∀ u₁ u₂ : HilbertTensor X V, 0 ≤ ⟪u₁, u₂⟫_ℂ → 0 ≤ ⟪u₂, u₁⟫_ℂ := fun u₁ u₂ h => by
    rw [← inner_conj_symm, Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 h).2.symm]
    exact h
  rw [← ContinuousLinearMap.adjoint_inner_left]
  refine closure_step hΩ₁ _ (fun a ha => ?_) v hv
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact hflip _ _ (closure_step hΩ₂ _ (fun b hb => hflip _ _ (hgen a ha b hb)) w hw)

end Tensor

end FieldTheoryResults.ConformalNets
