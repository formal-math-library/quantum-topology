/-
Links in a small piece of an immersed surface of Euclidean 3-space have diagrams without crossings.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Knot.Complement

/-!
# Links in a small piece of a surface

Let `G` be a map of a plane into `ℝ³` which is smooth at a point `x₀` with injective differential
there.  After a cyclic permutation of the coordinates of `ℝ³` the vertical projection is injective
on the tangent plane of the surface at `G x₀`, and then, by strict differentiability, it contracts
the distances between the points of the image of a small neighbourhood `U` of `x₀` at most by a
factor.  Hence the vertical projection of a link lying in `G '' U` is an embedded curve with
nonvanishing velocity: a plane diagram without crossings.

## Main results

* `Knot.coordShift k`: the cyclic permutation of the coordinates of `ℝ³` by `k` places; its
  determinant is positive (`Knot.det_coordShift_pos`).
* `Knot.exists_mul_norm_sub_le_of_hasStrictFDerivAt`: a continuous linear map which is injective
  on the range of the derivative of `G` at `x₀` contracts the distances between the values of `G`
  near `x₀` at most by a factor.
* `Knot.exists_forall_isDiagramOf_crossings_eq_empty`: every link in the image of a small
  neighbourhood of `x₀` has a plane diagram without crossings.
* `Knot.Link.eq_one_of_isConnected_carrier`: a link with connected image has one component.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- The cyclic permutation of the coordinates of `ℝ³` by `k` places. -/
def coordShift (k : Fin 3) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight k)).toContinuousLinearEquiv

/-- The coordinates of a point moved by a cyclic permutation of the coordinates. -/
theorem coordShift_apply (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    coordShift k x i = x (i - k) := by
  simp [coordShift, sub_eq_add_neg]

/-- A cyclic permutation of the coordinates of `ℝ³` has positive determinant: its third power is
the identity. -/
theorem det_coordShift_pos (k : Fin 3) :
    0 < (coordShift k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det := by
  have hc : (coordShift k : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
      (coordShift k : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
      (coordShift k : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        LinearMap.id := by
    ext x i
    have hi : i - k - k - k = i := by revert i k; decide
    simp [coordShift_apply, hi]
  have h3 :
      (coordShift k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det ^ 3 = 1 := by
    have h := congrArg LinearMap.det hc
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_id] at h
    rw [ContinuousLinearMap.det, pow_succ, pow_two, mul_assoc]
    exact h
  by_contra hneg
  have h := Odd.pow_nonpos (n := 3) (by decide) (not_lt.1 hneg)
  rw [h3] at h
  exact absurd h (by norm_num)

/-- For an injective linear map of a plane into `ℝ³`, the vertical projection becomes injective
on its range after a cyclic permutation of the coordinates. -/
theorem exists_injective_vertProjL_comp_coordShift {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = 2) (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : Function.Injective A) :
    ∃ k : Fin 3, Function.Injective fun v => Diagram.vertProjL (coordShift k (A v)) := by
  -- a vector of the standard basis lies outside the range, which is a plane
  have h1 : ∃ j : Fin 3, EuclideanSpace.single j (1 : ℝ) ∉ LinearMap.range A := by
    by_contra hall
    push Not at hall
    have htop : LinearMap.range A = ⊤ := by
      rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simpa using hall j
    have h2 := LinearMap.finrank_range_le A
    rw [htop, finrank_top, finrank_euclideanSpace_fin, hV] at h2
    omega
  obtain ⟨j, hj⟩ := h1
  refine ⟨2 - j, ?_⟩
  have hker : ∀ v, Diagram.vertProjL (coordShift (2 - j) (A v)) = 0 → v = 0 := by
    intro v hv
    have i0 : ∀ j : Fin 3, (0 : Fin 3) - (2 - j) = j + 1 := by decide
    have i1 : ∀ j : Fin 3, (1 : Fin 3) - (2 - j) = j + 2 := by decide
    have i2 : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
    have i3 : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j := by decide
    have e0 : A v (j + 1) = 0 := by
      have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hv
      simpa [Diagram.vertProjL_apply, Diagram.vertProj, coordShift_apply, i0 j] using h
    have e1 : A v (j + 2) = 0 := by
      have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hv
      simpa [Diagram.vertProjL_apply, Diagram.vertProj, coordShift_apply, i1 j] using h
    obtain ⟨c, hc⟩ : ∃ c : ℝ, A v = c • EuclideanSpace.single j (1 : ℝ) := by
      refine ⟨A v j, ?_⟩
      ext i
      rcases i2 i j with rfl | rfl | rfl
      · simp
      · simp [e0, (i3 j).1]
      · simp [e1, (i3 j).2]
    have hz : c = 0 := by
      by_contra hne
      apply hj
      refine ⟨c⁻¹ • v, ?_⟩
      rw [map_smul, hc, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hz, zero_smul] at hc
    exact hA (hc.trans (map_zero A).symm)
  intro v v' hvv
  have h := hker (v - v') (by
    have : Diagram.vertProjL (coordShift (2 - j) (A v)) =
      Diagram.vertProjL (coordShift (2 - j) (A v')) := hvv
    rw [map_sub, map_sub, map_sub, this, sub_self])
  exact sub_eq_zero.1 h

/-- Near a point where a map `G` is strictly differentiable, a continuous linear map `T` which is
injective on the range of the derivative of `G` contracts the distances between the values of `G`
at most by a factor. -/
theorem exists_mul_norm_sub_le_of_hasStrictFDerivAt {V W Z : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {G : V → W} {A : V →L[ℝ] W} {x₀ : V}
    (hG : HasStrictFDerivAt G A x₀) (T : W →L[ℝ] Z) (hT : Function.Injective fun v => T (A v)) :
    ∃ U ∈ 𝓝 x₀, ∃ κ > 0, ∀ x ∈ U, ∀ y ∈ U, κ * ‖G x - G y‖ ≤ ‖T (G x) - T (G y)‖ := by
  -- the injective linear map `T ∘ A` of the finite-dimensional space `V` is bounded below
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith ((T.comp A : V →L[ℝ] Z) : V →ₗ[ℝ] Z)
    (LinearMap.ker_eq_bot.2 hT)
  have hB : ∀ v : V, ‖v‖ ≤ K * ‖T (A v)‖ := fun v => by
    have h := hK.le_mul_dist v 0
    simpa using h
  have hK0' : (0 : ℝ) < K := hK0
  have h1 := hG.isLittleO.def (c := 1) one_pos
  have h2 := (T.hasStrictFDerivAt.comp x₀ hG).isLittleO.def (c := (2 * (K : ℝ))⁻¹) (by positivity)
  have h12 := h1.and h2
  rw [nhds_prod_eq] at h12
  obtain ⟨U, hU, hP⟩ := (Filter.eventually_prod_self_iff (r := fun x y =>
    ‖G x - G y - A (x - y)‖ ≤ 1 * ‖x - y‖ ∧
      ‖(T ∘ G) x - (T ∘ G) y - (T.comp A) (x - y)‖ ≤ (2 * (K : ℝ))⁻¹ * ‖x - y‖)).1 h12
  have hA0 : 0 < ‖A‖ + 1 := by positivity
  refine ⟨U, hU, ((‖A‖ + 1) * (2 * K))⁻¹, by positivity, fun x hx y hy => ?_⟩
  obtain ⟨hg, ht⟩ := hP x hx y hy
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, one_mul] at hg ht
  -- the distance of the points is controlled by the distance of the values of `T ∘ G`
  have e1 : ‖x - y‖ ≤ 2 * K * ‖T (G x) - T (G y)‖ := by
    have h3 : ‖T (A (x - y))‖ ≤ ‖T (G x) - T (G y)‖ + (2 * (K : ℝ))⁻¹ * ‖x - y‖ := by
      have h4 : T (A (x - y)) = (T (G x) - T (G y)) - (T (G x) - T (G y) - T (A (x - y))) := by
        abel
      rw [h4]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl ht)
    have h5 := hB (x - y)
    have h6 : (K : ℝ) * ((2 * (K : ℝ))⁻¹ * ‖x - y‖) = ‖x - y‖ / 2 := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left h3 hK0'.le]
  -- and the distance of the values of `G` by the distance of the points
  have e2 : ‖G x - G y‖ ≤ (‖A‖ + 1) * ‖x - y‖ := by
    have h4 : G x - G y = A (x - y) + (G x - G y - A (x - y)) := by abel
    rw [h4]
    refine (norm_add_le _ _).trans ?_
    have := A.le_opNorm (x - y)
    linarith
  have e3 : ‖G x - G y‖ ≤ (‖A‖ + 1) * (2 * K) * ‖T (G x) - T (G y)‖ := by
    refine e2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left e1 hA0.le
  rw [inv_mul_le_iff₀ (by positivity)]
  exact e3

/-- If a continuous linear map `T` contracts the distances from the point `γ t` of a curve `γ` at
most by the factor `κ`, then it contracts the velocity of the curve at `t` at most by `κ`. -/
theorem mul_norm_deriv_le_of_forall_mul_norm_sub_le {W Z : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {γ : ℝ → W} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (T : W →L[ℝ] Z) {κ : ℝ}
    (h : ∀ s, κ * ‖γ s - γ t‖ ≤ ‖T (γ s) - T (γ t)‖) : κ * ‖deriv γ t‖ ≤ ‖T (deriv γ t)‖ := by
  have h1 : Tendsto (slope γ t) (𝓝[≠] t) (𝓝 (deriv γ t)) :=
    hasDerivAt_iff_tendsto_slope.1 hγ.hasDerivAt
  have h2 : Tendsto (slope (fun s => T (γ s)) t) (𝓝[≠] t) (𝓝 (T (deriv γ t))) :=
    hasDerivAt_iff_tendsto_slope.1 (T.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt)
  refine le_of_tendsto_of_tendsto' (h1.norm.const_mul κ) h2.norm fun s => ?_
  rw [slope_def_module, slope_def_module, norm_smul, norm_smul]
  calc κ * (‖(s - t)⁻¹‖ * ‖γ s - γ t‖) = ‖(s - t)⁻¹‖ * (κ * ‖γ s - γ t‖) := by ring
    _ ≤ ‖(s - t)⁻¹‖ * ‖T (γ s) - T (γ t)‖ := mul_le_mul_of_nonneg_left (h s) (norm_nonneg _)

/-- **Links in a small piece of a surface have diagrams without crossings.**  Let the map `G` of
a plane into `ℝ³` be smooth at the point `x₀`, with injective differential there.  Then `x₀` has a
neighbourhood `U` such that every link of `ℝ³` which lies in the image of `U` has a plane diagram
without crossings. -/
theorem exists_forall_isDiagramOf_crossings_eq_empty {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = 2)
    {G : V → EuclideanSpace ℝ (Fin 3)} {x₀ : V}
    (hG : ContDiffAt ℝ ∞ G x₀) (hinj : Function.Injective (fderiv ℝ G x₀)) :
    ∃ U ∈ 𝓝 x₀, ∀ (n : ℕ)
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      (∀ i t, L i t ∈ G '' U) →
        ∃ D₀ : Diagram.PlaneDiagram n, D₀.IsDiagramOf L ∧ D₀.crossings = ∅ := by
  obtain ⟨k, hk⟩ := exists_injective_vertProjL_comp_coordShift hV
    (fderiv ℝ G x₀ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
  set T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Diagram.vertProjL.comp
      (coordShift k : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) with hT
  obtain ⟨U, hU, κ, hκ, hUκ⟩ :=
    exists_mul_norm_sub_le_of_hasStrictFDerivAt (hG.hasStrictFDerivAt (by simp)) T hk
  refine ⟨U, hU, fun n L hL => ?_⟩
  have key : ∀ i j s t, κ * ‖L i s - L j t‖ ≤ ‖T (L i s) - T (L j t)‖ := by
    intro i j s t
    obtain ⟨x, hx, hxe⟩ := hL i s
    obtain ⟨y, hy, hye⟩ := hL j t
    rw [← hxe, ← hye]
    exact hUκ x hx y hy
  have himm : ∀ i t, Diagram.vertProj (deriv (L.mapEquiv (coordShift k) i) t) ≠ 0 := by
    intro i t h0
    have hdiff : DifferentiableAt ℝ (L i) t := (L.contDiff i).differentiable (by simp) t
    have hd : deriv (L.mapEquiv (coordShift k) i) t = coordShift k (deriv (L i) t) :=
      ((coordShift k :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp_hasDerivAt t
          hdiff.hasDerivAt).deriv
    rw [hd] at h0
    have h1 := mul_norm_deriv_le_of_forall_mul_norm_sub_le hdiff T fun s => key i i s t
    have h0' : T (deriv (L i) t) = 0 := h0
    rw [h0', norm_zero] at h1
    have h2 : ‖deriv (L i) t‖ ≤ 0 := by
      by_contra hpos
      nlinarith [not_le.1 hpos]
    exact L.deriv_ne_zero i t (norm_le_zero_iff.1 h2)
  have hinj' : ∀ i j s t, Diagram.vertProj (L.mapEquiv (coordShift k) i s) =
      Diagram.vertProj (L.mapEquiv (coordShift k) j t) → Diagram.SameParam i j s t := by
    intro i j s t h
    have h' : T (L i s) = T (L j t) := h
    have h1 := key i j s t
    rw [h', sub_self, norm_zero] at h1
    have h2 : ‖L i s - L j t‖ ≤ 0 := by
      by_contra hpos
      nlinarith [not_le.1 hpos]
    exact L.injective (sub_eq_zero.1 (norm_le_zero_iff.1 h2))
  obtain ⟨L'', hiso, hproj⟩ :=
    Diagram.PlaneDiagram.isDiagramOf_ofLinkInjective (L.mapEquiv (coordShift k)) himm hinj'
  exact ⟨Diagram.PlaneDiagram.ofLinkInjective (L.mapEquiv (coordShift k)) himm hinj',
    ⟨L'', ((Link.isotopic_mapEquiv_of_det_pos L (coordShift k) (det_coordShift_pos k)).symm).trans
      hiso, hproj⟩,
    Diagram.PlaneDiagram.crossings_ofLinkInjective _ himm hinj'⟩

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A link in a Hausdorff manifold whose image is connected has one component: the components
are disjoint nonempty closed sets. -/
theorem eq_one_of_isConnected_carrier [T2Space M] (L : Link I M n) (h : IsConnected L.carrier) :
    n = 1 := by
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := h.nonempty
    obtain ⟨i, -⟩ := mem_iUnion.1 hx
    exact i.elim0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hcl : ∀ i, IsClosed (range (L i)) := fun i => by
    rw [L.range_eq_image_Icc i]
    exact (isCompact_Icc.image (L.contMDiff i).continuous).isClosed
  have key : ∀ i : Fin (m + 1), i = 0 := by
    intro i
    by_contra hi
    have hB : IsClosed (⋃ j : {j : Fin (m + 1) // j ≠ 0}, range (L j)) :=
      isClosed_iUnion_of_finite fun j => hcl j
    obtain ⟨x, -, ⟨a, rfl⟩, hxB⟩ := isPreconnected_closed_iff.1 h.isPreconnected _ _ (hcl 0) hB
      (by
        rintro x hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        by_cases hj0 : j = 0
        · exact Or.inl (hj0 ▸ hj)
        · exact Or.inr (mem_iUnion.2 ⟨⟨j, hj0⟩, hj⟩))
      ⟨L 0 0, mem_iUnion.2 ⟨0, mem_range_self 0⟩, mem_range_self 0⟩
      ⟨L i 0, mem_iUnion.2 ⟨i, mem_range_self 0⟩, mem_iUnion.2 ⟨⟨i, hi⟩, mem_range_self 0⟩⟩
    obtain ⟨⟨j, hj⟩, b, hb⟩ := mem_iUnion.1 hxB
    exact hj (L.injective hb).1
  have hm := congrArg Fin.val (key (Fin.last m))
  simp at hm
  omega

end Link

end Knot
