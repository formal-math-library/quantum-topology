/-
Tests of surfaces in four-space.
-/
import Canon.Knot.SurfaceInFourSpace
import Canon.Knot.Basic.Sanity
import Canon.Knot.Cobordism.Sanity
import Canon.Lemmas.Knot.Cobordism.EdgeFrame
import Canon.Lemmas.Knot.Cobordism.Opposite
import Canon.Lemmas.Knot.Cobordism.PlanePieces
import Canon.Lemmas.Knot.Cobordism.TouchingTorus
import Canon.Lemmas.Knot.PlaneDisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests of surfaces in `ℝ⁴`

* Embeddedness: immersed parametrizations onto open pieces restrict to injective ones, and near
  each point the surface is homeomorphic to an open piece of the half plane.
* The boundary: in every parametrization the edge is tangent to the levels, the inward vector
  does not point out of the slab, and the edge runs along `L₀` and against `L₁`.
* Link cobordisms give surfaces in `ℝ⁴`, with the same points and the same orientation.
* Examples: the product of a link with the interval; a product tilted at both ends, which no
  link cobordism has as its surface; a disc; a closed torus; the empty surface.
* Non-examples: the product with the other orientation; the product as a surface to the reverse
  of the link or to the empty link; a torus that touches the level `0` at inner points; a point;
  a whole plane; a torus above the slab; a strip wound round the cylinder over the unknot as a
  parametrization.
-/

namespace Knot

namespace SurfaceInFourSpace

open scoped Manifold ContDiff Topology

variable {n n₀ n₁ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-! ### Parametrizations -/

section Charts

variable {T : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
  {U : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {q : ℝ × ℝ}

/-- A parametrization sends its part in the half plane into the surface. -/
theorem chart_mem (h : IsHalfPlaneChart T c U φ) (hq : q ∈ U) (h0 : 0 ≤ q.2) : φ q ∈ T := by
  obtain ⟨W, -, hW⟩ := h.2.2.2.1 U subset_rfl h.1
  have : φ q ∈ T ∩ W := hW ▸ ⟨q, ⟨hq, h0⟩, rfl⟩
  exact this.1

/-- A parametrization is differentiable. -/
theorem chart_differentiableAt (h : IsHalfPlaneChart T c U φ) (hq : q ∈ U) :
    DifferentiableAt ℝ φ q :=
  (h.2.1.contDiffAt (h.1.mem_nhds hq)).differentiableAt (by simp)

/-- Property. A parametrization is injective on its part in the half plane. -/
theorem chart_injOn (h : IsHalfPlaneChart T c U φ) : Set.InjOn φ (U ∩ {q | 0 ≤ q.2}) := h.2.2.1

/-- Property. Properness: a parametrized point is at the height `0` or `1` exactly when it comes
from the edge of the half plane. -/
theorem chart_height_iff (h : IsHalfPlaneChart T c U φ) (hq : q ∈ U) (h0 : 0 ≤ q.2) :
    (φ q).2 = 0 ∨ (φ q).2 = 1 ↔ q.2 = 0 := (h.2.2.2.2 q hq h0).2

/-- Property. Along the edge of a parametrization the height is locally constant, so the first
partial derivative at the edge is horizontal. -/
theorem chart_edge_horizontal (h : IsHalfPlaneChart T c U φ) (hq : q ∈ U) (h0 : q.2 = 0) :
    (fderiv ℝ φ q (1, 0)).2 = 0 :=
  EdgeFrame.horizontal h.1 hq h0 (chart_differentiableAt h hq)
    fun r hr hr0 => (chart_height_iff h hr hr0.ge).2 hr0

/-- At an edge point the inward derivative has the sign of the height differences on the
surface. -/
theorem chart_inward_nonneg (h : IsHalfPlaneChart T c U φ) (hq : q ∈ U) (h0 : q.2 = 0)
    (σ : ℝ) (hσ : ∀ p ∈ T, 0 ≤ σ * (p.2 - (φ q).2)) :
    0 ≤ σ * (fderiv ℝ φ q (0, 1)).2 :=
  EdgeFrame.inward_nonneg h.1 hq h0 (chart_differentiableAt h hq) σ
    fun _ hr hr0 => hσ _ (chart_mem h hr hr0.le)

/-- Property. At an edge point of height `0` of a surface in the slab, whose pair of forms
restricted to horizontal vectors and in height is that of a collar over `v`, the edge points
along `v`. -/
theorem edge_along_of_bottom (h : IsHalfPlaneChart T c U φ) (hq : q ∈ U) (h0 : q.2 = 0)
    (hT : ∀ p ∈ T, 0 ≤ p.2) (hp : (φ q).2 = 0) {v : EuclideanSpace ℝ (Fin 3)}
    (h2 : ∀ w, (c (φ q)).2 w = w.2) (h1 : ∀ x, (c (φ q)).1 (x, 0) = inner ℝ v x) :
    0 < inner ℝ (fderiv ℝ φ q (1, 0)).1 v := by
  simpa using EdgeFrame.mul_inner_pos h.1 hq h0 (chart_differentiableAt h hq)
    (fun r hr hr0 => (chart_height_iff h hr hr0.ge).2 hr0)
    (σ := 1) (fun r hr hr0 => by simpa [hp] using hT _ (chart_mem h hr hr0.le)) (Or.inl rfl)
    (h.2.2.2.2 q hq h0.ge).1 h2 h1

/-- Property. At an edge point of height `1` of a surface in the slab, whose pair of forms
restricted to horizontal vectors and in height is that of a collar over `v`, the edge points
against `v`. -/
theorem edge_against_of_top (h : IsHalfPlaneChart T c U φ) (hq : q ∈ U) (h0 : q.2 = 0)
    (hT : ∀ p ∈ T, p.2 ≤ 1) (hp : (φ q).2 = 1) {v : EuclideanSpace ℝ (Fin 3)}
    (h2 : ∀ w, (c (φ q)).2 w = w.2) (h1 : ∀ x, (c (φ q)).1 (x, 0) = inner ℝ v x) :
    inner ℝ (fderiv ℝ φ q (1, 0)).1 v < 0 := by
  have := EdgeFrame.mul_inner_pos h.1 hq h0 (chart_differentiableAt h hq)
    (fun r hr hr0 => (chart_height_iff h hr hr0.ge).2 hr0)
    (σ := -1) (fun r hr hr0 => by have := hT _ (chart_mem h hr hr0.le); rw [hp]; linarith)
    (Or.inr rfl) (h.2.2.2.2 q hq h0.ge).1 h2 h1
  linarith

/-- Property. Injectivity costs nothing near a point: an immersed parametrization whose open
pieces go onto open pieces of `T` restricts to a parametrization around each of its points.  So
the pieces of a surface in `ℝ⁴` are embedded. -/
theorem exists_chart_of_immersed (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hopen : ∀ U' ⊆ U, IsOpen U' → ∃ W : Set (EuclideanSpace ℝ (Fin 3) × ℝ), IsOpen W ∧
      φ '' (U' ∩ {q | 0 ≤ q.2}) = T ∩ W)
    (hpos : ∀ q ∈ U, 0 ≤ q.2 →
      0 < wedge (c (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) ∧
        ((φ q).2 = 0 ∨ (φ q).2 = 1 ↔ q.2 = 0))
    (hq : q ∈ U) (h0 : 0 ≤ q.2) :
    ∃ V ⊆ U, q ∈ V ∧ IsHalfPlaneChart T c V φ := by
  set f' := fderiv ℝ φ q with hf'
  have hw : 0 < wedge (c (φ q)) (f' (1, 0)) (f' (0, 1)) := (hpos q hq h0).1
  have hinj : Function.Injective f' := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have e : f' v = v.1 • f' (1, 0) + v.2 • f' (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
    rw [hv] at e
    have e1 := congrArg (c (φ q)).1 e
    have e2 := congrArg (c (φ q)).2 e
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1 e2
    simp only [wedge] at hw
    set a := (c (φ q)).1
    set b := (c (φ q)).2
    have h1 : v.1 * (a (f' (1, 0)) * b (f' (0, 1)) - a (f' (0, 1)) * b (f' (1, 0))) = 0 := by
      linear_combination a (f' (0, 1)) * e2 - b (f' (0, 1)) * e1
    have h2 : v.2 * (a (f' (1, 0)) * b (f' (0, 1)) - a (f' (0, 1)) * b (f' (1, 0))) = 0 := by
      linear_combination b (f' (1, 0)) * e1 - a (f' (1, 0)) * e2
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_right hw.ne')
      ((mul_eq_zero.1 h2).resolve_right hw.ne')
  have hs : HasStrictFDerivAt φ f' q := (hφ.contDiffAt (hU.mem_nhds hq)).hasStrictFDerivAt (by simp)
  obtain ⟨K, hK, hanti⟩ := f'.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨s, hsn, hsa⟩ := hs.approximates_deriv_on_nhds (c := K⁻¹ / 2) (Or.inr (by positivity))
  obtain ⟨V₀, hV₀s, hV₀, hqV⟩ := mem_nhds_iff.1 hsn
  refine ⟨U ∩ V₀, Set.inter_subset_left, ⟨hq, hqV⟩, hU.inter hV₀,
    hφ.mono Set.inter_subset_left, ?_, fun U' hU' hU'o => hopen U' (hU'.trans Set.inter_subset_left) hU'o,
    fun r hr hr0 => hpos r hr.1 hr0⟩
  intro x hx y hy hxy
  have h := hsa x (hV₀s hx.1.2) y (hV₀s hy.1.2)
  rw [hxy, sub_self, zero_sub, norm_neg, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_ofNat] at h
  have h' : ‖x - y‖ ≤ K * ‖f' (x - y)‖ := ZeroHomClass.bound_of_antilipschitz f'.toLinearMap hanti (x - y)
  have hK' : (0 : ℝ) < K := hK
  have h3 : (K : ℝ) * ((K : ℝ)⁻¹ / 2 * ‖x - y‖) = ‖x - y‖ / 2 := by field_simp
  have h4 := mul_le_mul_of_nonneg_left h hK'.le
  rw [h3] at h4
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (x - y)]))

end Charts

/-! ### The boundary -/

/-- Property. `∂₀S = L₀` and `∂₁S = L₁` as sets. -/
theorem slices (S : SurfaceInFourSpace L₀ L₁) :
    {x | (x, (0 : ℝ)) ∈ S.surface} = L₀.carrier ∧ {x | (x, (1 : ℝ)) ∈ S.surface} = L₁.carrier :=
  ⟨Set.ext S.bottom, Set.ext S.top⟩

/-- Property. The surface is compact and lies between the heights `0` and `1`. -/
theorem isCompact_surface (S : SurfaceInFourSpace L₀ L₁) :
    IsCompact S.surface ∧ S.surface ⊆ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} :=
  ⟨S.isCompact, S.subset_slab⟩

/-- Property. The surface is a topologically embedded surface with boundary: near each of its
points it is the homeomorphic image of an open piece of the closed half plane. -/
theorem exists_isEmbedding_chart (S : SurfaceInFourSpace L₀ L₁) (p : EuclideanSpace ℝ (Fin 3) × ℝ) (hp : p ∈ S.surface) :
    ∃ (U : Set (ℝ × ℝ)) (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ)
      (W : Set (EuclideanSpace ℝ (Fin 3) × ℝ)), IsOpen U ∧ IsOpen W ∧ p ∈ W ∧
      φ '' (U ∩ {q | 0 ≤ q.2}) = S.surface ∩ W ∧
      Topology.IsEmbedding fun q : ↥(U ∩ {q : ℝ × ℝ | 0 ≤ q.2}) => φ q := by
  obtain ⟨U, φ, h, q, hq, h0, rfl⟩ := S.exists_chart p hp
  obtain ⟨W, hW, hWe⟩ := h.2.2.2.1 U subset_rfl h.1
  refine ⟨U, φ, W, h.1, hW, (hWe.subset ⟨q, ⟨hq, h0⟩, rfl⟩).2, hWe,
    Topology.IsEmbedding.mk ⟨?_⟩ fun a b hab => Subtype.ext (h.2.2.1 a.2 b.2 hab)⟩
  refine le_antisymm ((h.2.1.continuousOn.mono Set.inter_subset_left).domRestrict.le_induced) ?_
  intro V hV
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
  obtain ⟨W', hW', hWe'⟩ := h.2.2.2.1 (U ∩ O) Set.inter_subset_left (h.1.inter hO)
  refine isOpen_induced_iff.2 ⟨W', hW', Set.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨b, hb, hba⟩ := hWe'.symm.subset ⟨chart_mem h a.2.1 a.2.2, ha⟩
    show (a : ℝ × ℝ) ∈ O
    rw [← h.2.2.1 ⟨hb.1.1, hb.2⟩ a.2 hba]
    exact hb.1.2
  · exact (hWe'.subset ⟨a, ⟨⟨a.2.1, ha⟩, a.2.2⟩, rfl⟩).2

/-- Property. Properness: a point of a parametrized piece is at the height `0` or `1` exactly
when it comes from the edge of the half plane, and there the edge is tangent to the level. -/
theorem boundary_iff (S : SurfaceInFourSpace L₀ L₁) {U φ}
    (h : IsHalfPlaneChart S.surface S.coframe U φ) {q} (hq : q ∈ U) (h0 : 0 ≤ q.2) :
    ((φ q).2 = 0 ∨ (φ q).2 = 1 ↔ q.2 = 0) ∧ (q.2 = 0 → (fderiv ℝ φ q (1, 0)).2 = 0) :=
  ⟨(h.2.2.2.2 q hq h0).2, fun hz => chart_edge_horizontal h hq hz⟩

/-- Property. Every point of `L₀` at the height `0` is the image of an edge point at which the
boundary orientation runs along `L₀`. -/
theorem exists_edge_bottom (S : SurfaceInFourSpace L₀ L₁) (i : Fin n₀) (s : ℝ) :
    ∃ U φ q, IsHalfPlaneChart S.surface S.coframe U φ ∧ q ∈ U ∧ q.2 = 0 ∧
      φ q = (L₀ i s, 0) ∧ 0 < inner ℝ (fderiv ℝ φ q (1, 0)).1 (deriv (L₀ i) s) := by
  obtain ⟨U, φ, h, q, hq, h0, hφ⟩ :=
    S.exists_chart _ ((S.bottom _).2 (Set.mem_iUnion.2 ⟨i, s, rfl⟩))
  have hz : q.2 = 0 := (h.2.2.2.2 q hq h0).2.1 (Or.inl (by rw [hφ]))
  exact ⟨U, φ, q, h, hq, hz, hφ, S.bottom_oriented U φ h q hq hz i s hφ⟩

/-- Property. Every point of `L₁` at the height `1` is the image of an edge point at which the
boundary orientation runs against `L₁`. -/
theorem exists_edge_top (S : SurfaceInFourSpace L₀ L₁) (i : Fin n₁) (s : ℝ) :
    ∃ U φ q, IsHalfPlaneChart S.surface S.coframe U φ ∧ q ∈ U ∧ q.2 = 0 ∧
      φ q = (L₁ i s, 1) ∧ inner ℝ (fderiv ℝ φ q (1, 0)).1 (deriv (L₁ i) s) < 0 := by
  obtain ⟨U, φ, h, q, hq, h0, hφ⟩ :=
    S.exists_chart _ ((S.top _).2 (Set.mem_iUnion.2 ⟨i, s, rfl⟩))
  have hz : q.2 = 0 := (h.2.2.2.2 q hq h0).2.1 (Or.inr (by rw [hφ]))
  exact ⟨U, φ, q, h, hq, hz, hφ, S.top_oriented U φ h q hq hz i s hφ⟩

/-! ### Pieces of cylinders as half-plane parametrizations -/

section Pieces

variable (Ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ))
  (hΨ : ContDiff ℝ ∞ Ψ) (hΨt : ∀ p, (Ψ p).2 = p.2)
  (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
  {T : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {c : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
  {J : Set ℝ} (hJ : IsOpen J)
  (hT : ∀ x t, t ∈ J → (Ψ (x, t) ∈ T ↔ x ∈ L.carrier ∧ 0 ≤ t ∧ t ≤ 1))
  (hc : ∀ i s t, t ∈ J → 0 < wedge (c (Ψ (L i s, t)))
    (fderiv ℝ Ψ (L i s, t) (deriv (L i) s, 0)) (fderiv ℝ Ψ (L i s, t) (0, 1)))

include hΨ hΨt hJ hT hc

/-- Near the heights in `J` below `1` the pieces of the image of a cylinder are half-plane
parametrizations by (parameter, height). -/
theorem isHalfPlaneChart_up (hJ1 : ∀ t ∈ J, t < 1) (i : Fin n) (s : ℝ) :
    IsHalfPlaneChart T c (Set.Ioo (s - Real.pi) (s + Real.pi) ×ˢ J)
      (fun q => Ψ (L i q.1, q.2)) := by
  refine ⟨isOpen_Ioo.prod hJ, (hΨ.comp (L.contDiff_cylinderMap i)).contDiffOn, ?_,
    fun U' hU' hU'o => ?_, fun q hq h0 => ⟨?_, ?_⟩⟩
  · exact fun q hq r hr h =>
      L.injOn_cylinderMap i J s le_rfl hq.1 hr.1 (Ψ.injective h)
  · obtain ⟨W, hW, hWe⟩ := L.exists_isOpen_image_cylinderMap i s le_rfl hU'o
      (hU'.trans (Set.prod_mono subset_rfl (Set.subset_univ J)))
    refine ⟨Ψ '' (W ∩ Prod.snd ⁻¹' J), Ψ.isOpenMap _ (hW.inter (hJ.preimage continuous_snd)),
      Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨q, ⟨hq, h0⟩, rfl⟩
      have h := hWe.subset ⟨q, hq, rfl⟩
      exact ⟨(hT _ _ (hU' hq).2).2 ⟨h.1, h0, (hJ1 _ (hU' hq).2).le⟩,
        _, ⟨h.2, (hU' hq).2⟩, rfl⟩
    · rintro _ ⟨hmem, p, ⟨hpW, hpJ⟩, rfl⟩
      have h := (hT p.1 p.2 hpJ).1 hmem
      obtain ⟨q, hq, hqp⟩ := hWe.symm.subset ⟨h.1, hpW⟩
      refine ⟨q, ⟨hq, ?_⟩, congrArg Ψ hqp⟩
      rw [← hqp] at h
      exact h.2.1
  · have hd := (L.hasFDerivAt_cylinderMap i q)
    have hdΨ := ((hΨ.differentiable (by simp)) (L i q.1, q.2)).hasFDerivAt.comp q hd
    rw [show fderiv ℝ (fun q : ℝ × ℝ => Ψ (L i q.1, q.2)) q = _ from hdΨ.fderiv]
    simpa using hc i q.1 q.2 hq.2
  · have := hJ1 _ hq.2
    rw [hΨt]
    constructor
    · rintro (h | h)
      · exact h
      · linarith
    · exact Or.inl

/-- Near the heights in `J` above `0` the pieces of the image of a cylinder are half-plane
parametrizations by (reversed parameter, depth below the height `1`). -/
theorem isHalfPlaneChart_down (hJ0 : ∀ t ∈ J, 0 < t) (i : Fin n) (s : ℝ) :
    IsHalfPlaneChart T c
      ((fun q : ℝ × ℝ => (-q.1, 1 - q.2)) ⁻¹' (Set.Ioo (s - Real.pi) (s + Real.pi) ×ˢ J))
      (fun q => Ψ (L i (-q.1), 1 - q.2)) := by
  have hcσ : Continuous fun q : ℝ × ℝ => (-q.1, 1 - q.2) := by fun_prop
  have hsσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (-q.1, 1 - q.2) := by fun_prop
  let σ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q => (-q.1, 1 - q.2)
      invFun := fun q => (-q.1, 1 - q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := hcσ
      continuous_invFun := hcσ }
  refine ⟨(isOpen_Ioo.prod hJ).preimage hcσ,
    ((hΨ.comp (L.contDiff_cylinderMap i)).comp hsσ).contDiffOn, ?_,
    fun U' hU' hU'o => ?_, fun q hq h0 => ⟨?_, ?_⟩⟩
  · exact fun q hq r hr h => σ.injective
      (L.injOn_cylinderMap i J s le_rfl hq.1 hr.1 (Ψ.injective h))
  · obtain ⟨W, hW, hWe⟩ := L.exists_isOpen_image_cylinderMap i s le_rfl (σ.isOpenMap _ hU'o)
      (by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨(hU' hq).1, Set.mem_univ _⟩)
    refine ⟨Ψ '' (W ∩ Prod.snd ⁻¹' J), Ψ.isOpenMap _ (hW.inter (hJ.preimage continuous_snd)),
      Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨q, ⟨hq, h0⟩, rfl⟩
      have h := hWe.subset ⟨σ q, ⟨q, hq, rfl⟩, rfl⟩
      have h0' : 0 ≤ q.2 := h0
      exact ⟨(hT _ _ (hU' hq).2).2 ⟨h.1, (hJ0 _ (hU' hq).2).le, by linarith⟩,
        _, ⟨h.2, (hU' hq).2⟩, rfl⟩
    · rintro _ ⟨hmem, p, ⟨hpW, hpJ⟩, rfl⟩
      have h := (hT p.1 p.2 hpJ).1 hmem
      obtain ⟨_, ⟨q, hq, rfl⟩, hqp⟩ := hWe.symm.subset ⟨h.1, hpW⟩
      refine ⟨q, ⟨hq, ?_⟩, congrArg Ψ hqp⟩
      rw [← hqp] at h
      show (0 : ℝ) ≤ q.2
      have : 1 - q.2 ≤ 1 := h.2.2
      linarith
  · have hσd : HasFDerivAt (fun q : ℝ × ℝ => (-q.1, 1 - q.2))
        (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))) q := by
      refine ((hasFDerivAt_fst.neg).prodMk (hasFDerivAt_snd.const_sub 1)).congr_fderiv ?_
      ext <;> simp
    have hd := ((hΨ.differentiable (by simp)) (L i (-q.1), 1 - q.2)).hasFDerivAt.comp q
      ((L.hasFDerivAt_cylinderMap i (-q.1, 1 - q.2)).comp q hσd)
    rw [show fderiv ℝ (fun q : ℝ × ℝ => Ψ (L i (-q.1), 1 - q.2)) q = _ from hd.fderiv]
    have := hc i (-q.1) (1 - q.2) hq.2
    simp only [wedge] at this ⊢
    simpa using this
  · have := hJ0 _ hq.2
    simp only at this
    rw [hΨt]
    constructor
    · rintro (h | h)
      · simp only at h; linarith
      · simp only at h; linarith
    · intro h
      exact Or.inr (by simp [h])

end Pieces

/-! ### Link cobordisms as surfaces in `ℝ⁴` -/

/-- Property. A link cobordism from `L₀` to `L₁` gives a surface in `ℝ⁴` from `L₀` to `L₁`: the
part between the heights `0` and `1`, with the same pair of forms. -/
theorem exists_of_linkCobordism (S : LinkCobordism L₀ L₁) :
    ∃ S' : SurfaceInFourSpace L₀ L₁, S'.surface = S.surface ∧ S'.coframe = S.coframe := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨δ, hδ, ht⟩ := S.top'
  have hsl : S.surface ⊆ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := fun p hp => hp.2
  refine ⟨⟨S.surface, S.coframe, S.isCompact', hsl, ?_,
    fun x => ⟨fun h => ((hb 0 hε).1 x).1 h.1, fun h => ⟨((hb 0 hε).1 x).2 h, le_rfl, zero_le_one⟩⟩,
    fun x => ⟨fun h => ((ht 1 (by linarith)).1 x).1 h.1,
      fun h => ⟨((ht 1 (by linarith)).1 x).2 h, zero_le_one, le_rfl⟩⟩, ?_, ?_⟩, rfl, rfl⟩
  · rintro ⟨x, t⟩ ⟨hx, ht0, ht1⟩
    have hid : ContDiff ℝ ∞ (Homeomorph.refl (EuclideanSpace ℝ (Fin 3) × ℝ)) := contDiff_id
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((hb 0 hε).1 x).1 hx)
      refine ⟨_, _, isHalfPlaneChart_up (Homeomorph.refl _) hid (fun _ => rfl) L₀
        (J := Set.Iio (min ε 1)) isOpen_Iio (fun y t hy => ?_) (fun j u t hy => ?_)
        (fun t hy => hy.trans_le (min_le_right _ _)) i s, (s, 0),
        ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, lt_min hε one_pos⟩, le_rfl, rfl⟩
      · exact ⟨fun h => ⟨((hb t (hy.trans_le (min_le_left _ _))).1 y).1 h.1, h.2⟩,
          fun h => ⟨((hb t (hy.trans_le (min_le_left _ _))).1 y).2 h.1, h.2⟩⟩
      · rw [show (⇑(Homeomorph.refl (EuclideanSpace ℝ (Fin 3) × ℝ))) = id from rfl, fderiv_id]
        show 0 < wedge (S.coframe (L₀ j u, t)) (deriv (L₀ j) u, 0) (0, 1)
        rw [(hb t (hy.trans_le (min_le_left _ _))).2]
        exact wedge_collarCoframe_pos (L₀.deriv_ne_zero j u)
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 (((ht 1 (by linarith)).1 x).1 hx)
        have hlt : ∀ u, u ∈ Set.Ioi (max (1 - δ) 0) → 1 - δ < u :=
          fun u hu => lt_of_le_of_lt (le_max_left _ _) hu
        refine ⟨_, _, isHalfPlaneChart_down (Homeomorph.refl _) hid (fun _ => rfl) L₁
          (J := Set.Ioi (max (1 - δ) 0)) isOpen_Ioi (fun y t hy => ?_) (fun j u t hy => ?_)
          (fun t hy => lt_of_le_of_lt (le_max_right _ _) hy) i s, (-s, 0), ?_, le_rfl, ?_⟩
        · exact ⟨fun h => ⟨((ht t (hlt t hy)).1 y).1 h.1, h.2⟩,
            fun h => ⟨((ht t (hlt t hy)).1 y).2 h.1, h.2⟩⟩
        · rw [show (⇑(Homeomorph.refl (EuclideanSpace ℝ (Fin 3) × ℝ))) = id from rfl, fderiv_id]
          show 0 < wedge (S.coframe (L₁ j u, t)) (deriv (L₁ j) u, 0) (0, 1)
          rw [(ht t (hlt t hy)).2]
          exact wedge_collarCoframe_pos (L₁.deriv_ne_zero j u)
        · simp only [Set.mem_preimage, neg_neg, sub_zero, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioi]
          exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
            max_lt (by linarith) one_pos⟩
        · simp
      · obtain ⟨V, φ, h, q₀, hq₀, hφ⟩ := S.exists_chart' (x, t) hx
        set k : ℝ × ℝ := (0, q₀.2 - 1) with hk
        have hV' : IsOpen (V ∩ φ ⁻¹' (Prod.snd ⁻¹' Set.Ioo (0 : ℝ) 1)) :=
          h.contDiffOn.continuousOn.isOpen_inter_preimage h.isOpen
            (isOpen_Ioo.preimage continuous_snd)
        refine ⟨(fun q => q + k) ⁻¹' (V ∩ φ ⁻¹' (Prod.snd ⁻¹' Set.Ioo (0 : ℝ) 1)) ∩
          {q | 0 < q.2}, fun q => φ (q + k), ⟨?_, ?_, ?_, ?_, ?_⟩, (q₀.1, 1), ⟨?_, ?_⟩,
          zero_le_one, ?_⟩
        · exact (hV'.preimage (continuous_add_right k)).inter
            (isOpen_lt continuous_const continuous_snd)
        · exact h.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn
            fun q hq => hq.1.1
        · exact fun q hq r hr he => add_right_cancel (h.injOn hq.1.1.1 hr.1.1.1 he)
        · intro U' hU' hU'o
          obtain ⟨W, hW, hWe⟩ := h.exists_isOpen_image (V' := (fun q => q + k) '' U')
            (by rintro _ ⟨q, hq, rfl⟩; exact (hU' hq).1.1) (isOpenMap_add_right k _ hU'o)
          refine ⟨W ∩ Prod.snd ⁻¹' Set.Ioo (0 : ℝ) 1,
            hW.inter (isOpen_Ioo.preimage continuous_snd), Set.Subset.antisymm ?_ ?_⟩
          · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
            have hm := hWe.subset ⟨_, ⟨q, hq, rfl⟩, rfl⟩
            have h2 := (hU' hq).1.2
            exact ⟨⟨hm.1, h2.1.le, h2.2.le⟩, hm.2, h2⟩
          · rintro p ⟨hp, hpW, -⟩
            obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hWe.symm.subset ⟨hp.1, hpW⟩
            have hpos : (0 : ℝ) < q.2 := (hU' hq).2
            exact ⟨q, ⟨hq, hpos.le⟩, rfl⟩
        · intro q hq h0
          refine ⟨?_, ?_⟩
          · rw [show fderiv ℝ (fun q => φ (q + k)) q = fderiv ℝ φ (q + k) from
              fderiv_comp_add_right k]
            exact h.wedge_pos hq.1.1
          · have h2 := hq.1.2
            have hpos : (0 : ℝ) < q.2 := hq.2
            constructor
            · rintro (e | e) <;> linarith [h2.1, h2.2]
            · intro e; linarith
        · have hs : ((q₀.1, (1 : ℝ)) : ℝ × ℝ) + k = q₀ := by simp [hk]
          simp only [Set.mem_preimage, hs, Set.mem_inter_iff, Set.mem_Ioo]
          exact ⟨hq₀, by rw [hφ]; exact ⟨ht0', ht1'⟩⟩
        · exact (one_pos : (0 : ℝ) < 1)
        · simp [hk, hφ]
  · intro U φ h q hq h0 i s hφ
    refine edge_along_of_bottom h hq h0 (fun p hp => (hsl hp).1) (by rw [hφ]) (fun w => ?_)
      fun y => ?_
    · simp [hφ, (hb 0 hε).2, collarCoframe]
    · simp [hφ, (hb 0 hε).2, collarCoframe]
  · intro U φ h q hq h0 i s hφ
    refine edge_against_of_top h hq h0 (fun p hp => (hsl hp).2) (by rw [hφ]) (fun w => ?_)
      fun y => ?_
    · simp [hφ, (ht 1 (by linarith)).2, collarCoframe]
    · simp [hφ, (ht 1 (by linarith)).2, collarCoframe]

/-! ### Examples -/

/-- Example (the source's). The identity cobordism: the product of a link with the interval,
oriented by (velocity, upward vector), is a surface in `ℝ⁴` from the link to itself. -/
theorem exists_cylinder
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ S : SurfaceInFourSpace L L, S.surface = L.carrier ×ˢ Set.Icc (0 : ℝ) 1 ∧
      S.coframe = (fun p => collarCoframe (L.velocityAt p.1)) ∧
      ∀ i s t, 0 < wedge (S.coframe (L i s, t)) (deriv (L i) s, 0) (0, 1) := by
  obtain ⟨S, hs, hc⟩ := exists_of_linkCobordism (LinkCobordism.cylinder L)
  refine ⟨S, by rw [hs]; ext p; rfl, hc, fun i s t => ?_⟩
  rw [hc]
  show 0 < wedge (collarCoframe (L.velocityAt (L i s))) (deriv (L i) s, 0) (0, 1)
  rw [L.velocityAt_apply]
  exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)

/-- Example (the source's). The round unknot times the interval. -/
theorem exists_cylinder_unknot :
    ∃ S : SurfaceInFourSpace unknot unknot, S.surface = unknot.carrier ×ˢ Set.Icc (0 : ℝ) 1 ∧
      S.coframe = (fun p => collarCoframe (unknot.velocityAt p.1)) ∧
      ∀ i s t, 0 < wedge (S.coframe (unknot i s, t)) (deriv (unknot i) s, 0) (0, 1) :=
  exists_cylinder unknot

/-- Example. A disc with boundary at one end only. -/
theorem exists_birth :
    ∃ S : SurfaceInFourSpace (unlink 0) unknot,
      (∀ x t, t < 1 / 2 → (x, t) ∉ S.surface) ∧ (0, (1 / 2 : ℝ)) ∈ S.surface := by
  obtain ⟨C, h1, h2, -⟩ := Knot.exists_birth
  obtain ⟨S, hs, -⟩ := exists_of_linkCobordism C
  exact ⟨S, fun x t ht => hs ▸ h1 x t ht, hs ▸ (h2 0).2 rfl⟩

/-- Example. A closed torus in the open slab, from the empty link to itself. -/
theorem exists_torus :
    ∃ S : SurfaceInFourSpace (unlink 0) (unlink 0),
      S.surface = {p | p.1 0 ^ 2 + p.1 1 ^ 2 = 1 ∧ p.1 2 ^ 2 + (p.2 - 1 / 2) ^ 2 = 1 / 16} := by
  obtain ⟨C, hC⟩ := Knot.exists_torus
  obtain ⟨S, hs, -⟩ := exists_of_linkCobordism C
  exact ⟨S, hs.trans hC⟩

/-- Example. The empty surface. -/
theorem exists_empty : ∃ S : SurfaceInFourSpace (unlink 0) (unlink 0), S.surface = ∅ := by
  obtain ⟨C, hC⟩ := Knot.exists_empty
  obtain ⟨S, hs, -⟩ := exists_of_linkCobordism C
  exact ⟨S, hs.trans (by ext p; simp [LinkCobordism.surface, hC])⟩

/-- Example. No product collar is asked: the product of a link with the interval, moved by
`sin (π t) • e` at the height `t`, is a surface in `ℝ⁴` from the link to itself, for every vector
`e`.  It meets both levels at an angle. -/
theorem exists_tilted (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e : EuclideanSpace ℝ (Fin 3)) :
    ∃ S : SurfaceInFourSpace L L,
      ∀ x t, (x + Real.sin (Real.pi * t) • e, t) ∈ S.surface ↔
        x ∈ L.carrier ∧ 0 ≤ t ∧ t ≤ 1 := by
  set β : ℝ → ℝ := fun t => Real.sin (Real.pi * t) with hβ
  have hβs : ContDiff ℝ ∞ β := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hβc : Continuous β := hβs.continuous
  let Ψ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    { toFun := fun p => (p.1 + β p.2 • e, p.2)
      invFun := fun p => (p.1 - β p.2 • e, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hΨ : ContDiff ℝ ∞ Ψ :=
    (contDiff_fst.add ((hβs.comp contDiff_snd).smul contDiff_const)).prodMk contDiff_snd
  have hΨd : ∀ p u, fderiv ℝ Ψ p u = (u.1 + (deriv β p.2 * u.2) • e, u.2) := by
    intro p u
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => β q.2 • e) _ p :=
      (((hβs.differentiable (by simp)).differentiableAt.hasDerivAt).hasFDerivAt.comp p
        hasFDerivAt_snd).smul_const e
    rw [show fderiv ℝ Ψ p = _ from ((hasFDerivAt_fst.add h1).prodMk hasFDerivAt_snd).fderiv]
    simp [mul_comm]
  let c : EuclideanSpace ℝ (Fin 3) × ℝ →
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
    fun p => ((innerSL ℝ (L.velocityAt (Ψ.symm p).1)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) -
      (deriv β p.2 * inner ℝ (L.velocityAt (Ψ.symm p).1) e) •
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ,
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
  have hc : ∀ i s t, 0 < wedge (c (Ψ (L i s, t)))
      (fderiv ℝ Ψ (L i s, t) (deriv (L i) s, 0)) (fderiv ℝ Ψ (L i s, t) (0, 1)) := by
    intro i s t
    have hz : (Ψ (L i s, t)).2 = t := rfl
    simp only [c, Homeomorph.symm_apply_apply, L.velocityAt_apply, hΨd, wedge, hz]
    simp [inner_add_right, inner_smul_right, L.deriv_ne_zero i s]
  set K : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := L.carrier ×ˢ Set.Icc (0 : ℝ) 1 with hK
  have hKc : IsCompact K := by
    have := (LinkCobordism.cylinder L).isCompact'
    convert this using 1
    ext p
    rfl
  have hT : ∀ x t, Ψ (x, t) ∈ Ψ '' K ↔ x ∈ L.carrier ∧ 0 ≤ t ∧ t ≤ 1 := fun x t => by
    rw [Ψ.injective.mem_set_image]; rfl
  have hend : ∀ x t, t = 0 ∨ t = 1 → Ψ (x, t) = (x, t) := by
    rintro x t (rfl | rfl) <;> simp [Ψ, hβ]
  have hsl : Ψ '' K ⊆ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
    rintro _ ⟨p, hp, rfl⟩; exact hp.2
  refine ⟨⟨Ψ '' K, c, hKc.image Ψ.continuous, hsl, ?_, ?_, ?_, ?_, ?_⟩, hT⟩
  · rintro _ ⟨⟨x, t⟩, hp, rfl⟩
    obtain ⟨hx, ht0, ht1⟩ := hp
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
    rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · refine ⟨_, _, isHalfPlaneChart_down Ψ hΨ (fun _ => rfl) L (J := Set.Ioi 0) isOpen_Ioi
        (fun y u _ => hT y u) (fun j u r _ => hc j u r) (fun _ h => h) i s, (-s, 0), ?_, le_rfl,
        ?_⟩
      · simp only [Set.mem_preimage, neg_neg, sub_zero, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioi]
        exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, one_pos⟩
      · simp
    · exact ⟨_, _, isHalfPlaneChart_up Ψ hΨ (fun _ => rfl) L (J := Set.Iio 1) isOpen_Iio
        (fun y u _ => hT y u) (fun j u r _ => hc j u r) (fun _ h => h) i s, (s, t),
        ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ht1'⟩, ht0, rfl⟩
  · intro x
    conv_lhs => rw [← hend x 0 (Or.inl rfl), hT]
    simp
  · intro x
    conv_lhs => rw [← hend x 1 (Or.inr rfl), hT]
    simp
  · intro U φ h q hq h0 i s hφ
    have hp : Ψ.symm (L i s, 0) = (L i s, 0) := by
      conv_lhs => rw [← hend (L i s) 0 (Or.inl rfl)]
      exact Ψ.symm_apply_apply _
    refine edge_along_of_bottom h hq h0 (fun p hp => (hsl hp).1) (by rw [hφ]) (fun w => ?_)
      fun y => ?_
    · simp [c]
    · simp [c, hφ, hp, L.velocityAt_apply]
  · intro U φ h q hq h0 i s hφ
    have hp : Ψ.symm (L i s, 1) = (L i s, 1) := by
      conv_lhs => rw [← hend (L i s) 1 (Or.inr rfl)]
      exact Ψ.symm_apply_apply _
    refine edge_against_of_top h hq h0 (fun p hp => (hsl hp).2) (by rw [hφ]) (fun w => ?_)
      fun y => ?_
    · simp [c]
    · simp [c, hφ, hp, L.velocityAt_apply]

/-- Example. The tilted product over the unknot is not the surface of a link cobordism: link
cobordisms are the surfaces that are products near both ends. -/
theorem exists_not_linkCobordism :
    ∃ S : SurfaceInFourSpace unknot unknot,
      ¬ ∃ C : LinkCobordism unknot unknot, C.surface = S.surface := by
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨S, hS⟩ := exists_tilted unknot v
  refine ⟨S, fun ⟨C, hC⟩ => ?_⟩
  obtain ⟨ε, hε, hb⟩ := C.bottom'
  set t : ℝ := min (ε / 2) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set a : ℝ := Real.sin (Real.pi * t) with ha
  have ha0 : a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])).ne'
  have hstep : ∀ x, x + a • v ∈ unknot.carrier ↔ x ∈ unknot.carrier := fun x => by
    rw [← (hb t htε).1 (x + a • v)]
    have h := hS x t
    rw [← hC] at h
    exact ⟨fun h' => (h.1 ⟨h', ht0.le, by linarith⟩).1,
      fun h' => (h.2 ⟨h', ht0.le, by linarith⟩).1⟩
  obtain ⟨x, hx, hx'⟩ := unknot.exists_add_notMem_carrier (e := a • v)
    (smul_ne_zero ha0 hv)
  exact hx' ((hstep x).2 hx)

/-! ### Non-examples -/

/-- Non-example. The product of a link with the interval, with the orientation (upward vector,
velocity), is not a surface in `ℝ⁴` from the link to itself. -/
theorem not_exists_cylinder_opposite
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    ¬ ∃ S : SurfaceInFourSpace L L,
      S.coframe = fun p => ((collarCoframe (L.velocityAt p.1)).2,
        (collarCoframe (L.velocityAt p.1)).1) := by
  rintro ⟨S, hS⟩
  obtain ⟨U, φ, q, h, hq, h0, hφ, hpos⟩ := S.exists_edge_bottom 0 0
  have hb := chart_inward_nonneg h hq h0 1 fun p hp => by
    simpa [hφ] using (S.subset_slab hp).1
  have ha := chart_edge_horizontal h hq h0
  have hw := (h.2.2.2.2 q hq h0.ge).1
  simp [hS, hφ, wedge, collarCoframe, L.velocityAt_apply, ha] at hw
  rw [real_inner_comm] at hpos
  nlinarith [mul_nonneg (by simpa using hb : 0 ≤ (fderiv ℝ φ q (0, 1)).2) hpos.le]

/-- Non-example. The product of a link with the interval, oriented by (velocity, upward vector),
is not a surface in `ℝ⁴` from the link to its reverse: at the height `1` its boundary
orientation is opposite to the link itself. -/
theorem not_exists_cylinder_to_reverse
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    ¬ ∃ S : SurfaceInFourSpace L L.reverse,
      S.coframe = fun p => collarCoframe (L.velocityAt p.1) := by
  rintro ⟨S, hS⟩
  obtain ⟨U, φ, q, h, hq, h0, hφ, hneg⟩ := S.exists_edge_top 0 0
  have hq2 : φ q = (L 0 0, 1) := by
    simpa [Link.reverse, Link.reorient, Link.flip_true] using hφ
  have := edge_against_of_top h hq h0 (fun p hp => (S.subset_slab hp).2) (v := deriv (L 0) 0)
    (by rw [hq2]) (fun w => by simp [hS, collarCoframe])
    (fun y => by simp [hS, hq2, collarCoframe, L.velocityAt_apply])
  have hd : deriv (L.reverse 0) 0 = -deriv (L 0) 0 := by
    simp [Link.reverse, Link.reorient, Link.flip_true, deriv_comp_neg]
  rw [hd, inner_neg_right] at hneg
  linarith

/-- Non-example. A surface in `ℝ⁴` to the empty link has no point at the height `1`, so the
product of a link with the interval is no surface from the link to the empty link. -/
theorem not_exists_cylinder_to_empty
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) :
    ¬ ∃ S : SurfaceInFourSpace L (unlink 0), S.surface = L.carrier ×ˢ Set.Icc (0 : ℝ) 1 := by
  rintro ⟨S, hS⟩
  have h : (L 0 0, (1 : ℝ)) ∈ S.surface :=
    hS ▸ ⟨Set.mem_iUnion.2 ⟨0, 0, rfl⟩, zero_le_one, le_rfl⟩
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 ((S.top _).1 h)
  exact i.elim0

/-- Non-example. A closed torus that touches the level `0` from above along the round unknot is
no surface in `ℝ⁴` from the unknot to the empty link: its points at that level are inner points
of it, so the embedding is not proper. -/
theorem not_exists_touching_torus :
    ¬ ∃ S : SurfaceInFourSpace unknot (unlink 0), S.surface = touchingTorus := by
  rintro ⟨S, hS⟩
  obtain ⟨U, φ, q, h, hq, h0, hφ, -⟩ := S.exists_edge_bottom 0 0
  have hx : unknot 0 0 0 ^ 2 + unknot 0 0 1 ^ 2 = 1 ∧ unknot 0 0 2 = 0 :=
    mem_carrier_unknot_iff.1 (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
  exact touchingTorus_edge_ne h.1 h.2.1 (hS ▸ h.2.2.2.1) hq h0 (h.2.2.2.2 q hq h0.ge).1
    hx.1 hx.2 hφ

/-- Non-example. A point is no surface in `ℝ⁴`: every parametrized piece has two dimensions. -/
theorem not_exists_point :
    ¬ ∃ S : SurfaceInFourSpace (unlink 0) (unlink 0),
      S.surface = {((0 : EuclideanSpace ℝ (Fin 3)), (1 / 2 : ℝ))} := by
  rintro ⟨S, hS⟩
  obtain ⟨U, φ, h, q, hq, h0, -⟩ := S.exists_chart (0, 1 / 2) (hS ▸ rfl)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.1 q hq
  have hr : (q.1, q.2 + ε / 2) ∈ U := hball (by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp [abs_of_pos hε, hε])
  have hr0 : 0 ≤ (q.1, q.2 + ε / 2).2 := by
    show 0 ≤ q.2 + ε / 2
    linarith
  have he : φ q = φ (q.1, q.2 + ε / 2) := by
    have h1 := chart_mem h hq h0
    have h2 := chart_mem h hr hr0
    rw [hS, Set.mem_singleton_iff] at h1 h2
    rw [h1, h2]
  have hqr := congrArg Prod.snd (chart_injOn h ⟨hq, h0⟩ ⟨hr, hr0⟩ he)
  simp at hqr
  linarith

/-- Non-example. A whole plane in the open slab is no surface in `ℝ⁴`: it is not compact. -/
theorem not_exists_plane :
    ¬ ∃ S : SurfaceInFourSpace (unlink 0) (unlink 0),
      S.surface = PlanePiece.plane (1 / 2) := by
  rintro ⟨S, hS⟩
  obtain ⟨R, hR⟩ := ((hS ▸ S.isCompact).image continuous_fst.norm).bddAbove
  have hm : PlanePiece.param (1 / 2) 0 (|R| + 1, 0) ∈ PlanePiece.plane (1 / 2) :=
    ⟨by simp [PlanePiece.param], rfl⟩
  have h1 := hR ⟨_, hm, rfl⟩
  have h2 := PiLp.norm_apply_le (PlanePiece.param (1 / 2) 0 (|R| + 1, 0)).1 (0 : Fin 3)
  have h3 : (PlanePiece.param (1 / 2) 0 (|R| + 1, 0)).1 0 = |R| + 1 := by simp [PlanePiece.param]
  rw [h3, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
  linarith [le_abs_self R]

/-- Non-example. The torus lifted by `2`, above the slab, is no surface in `ℝ⁴` from the empty
link to itself. -/
theorem not_exists_raised_torus :
    ¬ ∃ S : SurfaceInFourSpace (unlink 0) (unlink 0),
      S.surface = {p | p.1 0 ^ 2 + p.1 1 ^ 2 = 1 ∧ p.1 2 ^ 2 + (p.2 - 5 / 2) ^ 2 = 1 / 16} := by
  rintro ⟨S, hS⟩
  have hm : ((!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), (11 / 4 : ℝ)) ∈ S.surface := by
    rw [hS]
    constructor <;> simp <;> norm_num
  have h : (11 / 4 : ℝ) ≤ 1 := (S.subset_slab hm).2
  norm_num at h

/-- Non-example. The strip wound round the cylinder over the round unknot covers it infinitely
often, so it is no parametrization of a piece of it. -/
theorem not_isHalfPlaneChart_wound_strip :
    ¬ IsHalfPlaneChart {p | p.1 ∈ unknot.carrier}
      (fun p => collarCoframe (unknot.velocityAt p.1)) (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
      (fun q => (unknot 0 q.1, q.2)) := by
  intro h
  have hm : ∀ a : ℝ, (a, (1 / 2 : ℝ)) ∈
      Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 ∩ {q | 0 ≤ q.2} := fun a =>
    ⟨⟨Set.mem_univ _, by norm_num, by norm_num⟩, by norm_num⟩
  have he := chart_injOn h (hm 0) (hm (0 + 2 * Real.pi))
    (Prod.ext ((unknot.periodic 0) 0).symm rfl)
  simp [Real.pi_ne_zero] at he

/-- Non-example. A surface in `ℝ⁴` from a link with at least one component is not empty. -/
theorem surface_nonempty (S : SurfaceInFourSpace L₀ L₁) (i : Fin n₀) : S.surface.Nonempty :=
  ⟨_, (S.bottom _).2 (Set.mem_iUnion.2 ⟨i, 0, rfl⟩)⟩

end SurfaceInFourSpace

end Knot
