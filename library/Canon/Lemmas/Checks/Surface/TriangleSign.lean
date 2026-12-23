import Canon.Lemmas.Checks.Surface.MapSign
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The sign of an ideal triangle in an oriented surface

A continuous map of the ideal triangle into an oriented surface, injective on the open triangle,
preserves the orientation or reverses it.  Two triangles on the two sides of an arc that run along
it in the same direction have opposite signs.

* `Checks.TriangleSign.triSign`: the sign.
* `Checks.TriangleSign.triSign_mirror`: the reflection of the triangle changes it.
* `Checks.TriangleSign.triSign_eq_neg`: triangles along a common side.
-/

open Filter Set Topology Surface Checks.MapSign
open scoped Manifold ComplexConjugate

noncomputable section

namespace Checks.TriangleSign

/-! ### Coordinates along a side -/

/-- The barycentric coordinates with the value `re v` at the vertex `k + 1` and the value `im v` at
the vertex `k + 2`. -/
def coords (k : Fin 3) (v : ℂ) : Fin 3 → ℝ :=
  fun i => if i = k + 2 then v.im else if i = k + 1 then v.re else 1 - v.re - v.im

/-- The coordinate at the vertex `k + 2`. -/
theorem coords_add_two (k : Fin 3) (v : ℂ) : coords k v (k + 2) = v.im := if_pos rfl

/-- The coordinate at the vertex `k + 1`. -/
theorem coords_add_one (k : Fin 3) (v : ℂ) : coords k v (k + 1) = v.re := by
  fin_cases k <;> simp [coords]

/-- The coordinate at the vertex `k`. -/
theorem coords_self (k : Fin 3) (v : ℂ) : coords k v k = 1 - v.re - v.im := by
  fin_cases k <;> simp [coords]

/-- The plane triangle with the side between `0` and `1`, without the other two sides. -/
def halfOpen : Set ℂ := {v | 0 < v.re ∧ 0 ≤ v.im ∧ v.re + v.im < 1}

/-- The open plane triangle. -/
def inner : Set ℂ := {v | 0 < v.re ∧ 0 < v.im ∧ v.re + v.im < 1}

/-- The open triangle lies in the half-open one. -/
theorem inner_subset : inner ⊆ halfOpen := fun _ h => ⟨h.1, h.2.1.le, h.2.2⟩

/-- The open plane triangle is open. -/
theorem isOpen_inner : IsOpen inner :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

/-- The open plane triangle is connected. -/
theorem isPreconnected_inner : IsPreconnected inner :=
  ((convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt 0).inter
    (convex_halfSpace_lt (Complex.reLm + Complex.imLm).isLinear 1))).isPreconnected

/-- Points of the half-open plane triangle give points of the ideal triangle. -/
theorem coords_mem (k : Fin 3) {v : ℂ} (h : v ∈ halfOpen) : coords k v ∈ idealTriangle := by
  obtain ⟨h0, h1, h2⟩ := h
  refine mem_idealTriangle_iff.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
  · unfold coords
    split_ifs <;> linarith
  · fin_cases k <;> (simp [coords]; try ring)
  · unfold coords
    split_ifs <;> linarith

/-- The point of the ideal triangle with these coordinates. -/
def pt (k : Fin 3) (v : ℂ) : idealTriangle :=
  open Classical in if h : coords k v ∈ idealTriangle then ⟨_, h⟩ else
    ⟨sideAt 0 (1 / 2), sideAt_mem 0 (by norm_num) (by norm_num)⟩

/-- The coordinates of the point. -/
theorem coe_pt (k : Fin 3) {v : ℂ} (h : v ∈ halfOpen) : (pt k v : Fin 3 → ℝ) = coords k v := by
  rw [pt, dif_pos (coords_mem k h)]

/-- The point depends continuously on the parameter. -/
theorem continuousOn_pt (k : Fin 3) : ContinuousOn (pt k) halfOpen := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := coords k) ?_ fun v hv => coe_pt k hv
  refine (continuous_pi fun i => ?_).continuousOn
  unfold coords
  split_ifs
  · exact Complex.continuous_im
  · exact Complex.continuous_re
  · fun_prop

/-- Different parameters give different points. -/
theorem injOn_pt (k : Fin 3) : InjOn (pt k) halfOpen := fun v hv w hw h => by
  have h' := congrArg (Subtype.val : idealTriangle → Fin 3 → ℝ) h
  rw [coe_pt k hv, coe_pt k hw] at h'
  have h1 := congrFun h' (k + 1)
  have h2 := congrFun h' (k + 2)
  rw [coords_add_one, coords_add_one] at h1
  rw [coords_add_two, coords_add_two] at h2
  exact Complex.ext h1 h2

/-- Parameters in the open triangle give points of the open triangle. -/
theorem pt_pos (k : Fin 3) {v : ℂ} (hv : v ∈ inner) (i : Fin 3) : 0 < (pt k v : Fin 3 → ℝ) i := by
  obtain ⟨h0, h1, h2⟩ := hv
  rw [coe_pt k ⟨h0, h1.le, h2⟩, coords]
  split_ifs <;> linarith

/-! ### The sign -/

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] {o : Manifold.Orientation I M} {χ ψ : idealTriangle → M}

/-- The sign of a map of the ideal triangle into an oriented surface. -/
def triSign (o : Manifold.Orientation I M) (χ : idealTriangle → M) : ℝ :=
  mapSign o (fun v => χ (pt 0 v)) ⟨1 / 4, 1 / 4⟩

/-- A continuous map, read in the plane triangle, is continuous. -/
theorem continuousOn_comp_pt (hc : Continuous χ) (k : Fin 3) :
    ContinuousOn (fun v => χ (pt k v)) inner :=
  hc.comp_continuousOn ((continuousOn_pt k).mono inner_subset)

omit [TopologicalSpace M] in
/-- A map that is injective on the open triangle, read in the plane triangle, is injective. -/
theorem injOn_comp_pt (hi : InjOn χ {x | ∀ i, 0 < (x : Fin 3 → ℝ) i}) (k : Fin 3) :
    InjOn (fun v => χ (pt k v)) inner := fun _ hv _ hw h =>
  injOn_pt k (inner_subset hv) (inner_subset hw) (hi (pt_pos k hv) (pt_pos k hw) h)

/-- A real linear change of the plane of positive determinant. -/
theorem localSign_turn (z : ℂ) :
    Complex.localSign (fun v => 1 + (Complex.reCLM.smulRight (-1 + Complex.I : ℂ) +
      Complex.imCLM.smulRight (-1 : ℂ) : ℂ →L[ℝ] ℂ) v) z = 1 := by
  refine Complex.localSign_eq_one_of_hasFDerivAt
    ((ContinuousLinearMap.hasFDerivAt _).const_add 1) (.of_forall fun w => by fun_prop) ?_
  rw [Complex.det_continuousLinearMap]
  simp

/-- A real linear change of the plane of negative determinant. -/
theorem localSign_fold (z : ℂ) :
    Complex.localSign (fun v => 1 + (Complex.reCLM.smulRight (-1 : ℂ) +
      Complex.imCLM.smulRight (-1 + Complex.I : ℂ) : ℂ →L[ℝ] ℂ) v) z = -1 := by
  refine Complex.localSign_eq_neg_one_of_hasFDerivAt
    ((ContinuousLinearMap.hasFDerivAt _).const_add 1) ?_
  rw [Complex.det_continuousLinearMap]
  simp

/-- Reading the triangle from the next side does not change the sign. -/
theorem mapSign_pt_add_one (hc : Continuous χ) (hi : InjOn χ {x | ∀ i, 0 < (x : Fin 3 → ℝ) i})
    (k : Fin 3) {v : ℂ} (hv : v ∈ inner) :
    mapSign o (fun v => χ (pt (k + 1) v)) v =
      mapSign o (fun v => χ (pt k v)) ⟨1 - v.re - v.im, v.re⟩ := by
  let L : ℂ →L[ℝ] ℂ :=
    Complex.reCLM.smulRight (-1 + Complex.I : ℂ) + Complex.imCLM.smulRight (-1 : ℂ)
  have hL : ∀ v : ℂ, 1 + L v = ⟨1 - v.re - v.im, v.re⟩ := fun v =>
    Complex.ext (by simp [L]; ring) (by simp [L])
  have hin : ∀ v ∈ inner, 1 + L v ∈ inner := fun v ⟨h0, h1, h2⟩ => by
    rw [hL]
    exact ⟨by simp only; linarith, h0, by simp only; linarith⟩
  have e : (fun v => χ (pt (k + 1) v)) =ᶠ[𝓝 v] (fun v => χ (pt k v)) ∘ fun v => 1 + L v := by
    filter_upwards [isOpen_inner.mem_nhds hv] with w hw
    refine congrArg χ (Subtype.ext ?_)
    rw [coe_pt _ (inner_subset hw), coe_pt _ (inner_subset (hin w hw)), hL]
    refine fin3_ext_cyclic k ?_ ?_ ?_
    · have : coords (k + 1) w k = w.im := by
        have := coords_add_two (k + 1) w
        rwa [show k + 1 + 2 = k by fin_cases k <;> rfl] at this
      rw [this, coords_self]
      simp only
      ring
    · rw [coords_self, coords_add_one]
    · have := coords_add_one (k + 1) w
      rw [show k + 1 + 1 = k + 2 by fin_cases k <;> rfl] at this
      rw [this, coords_add_two]
  rw [mapSign_congr e, mapSign_comp isOpen_inner (continuousOn_comp_pt hc k) (injOn_comp_pt hi k)
    isOpen_univ (κ := fun v => 1 + L v) (by fun_prop) (fun v _ w _ h => ?_) (mem_univ v) (hin v hv),
    localSign_turn, mul_one, hL]
  simp only [hL, Complex.mk.injEq] at h
  exact Complex.ext h.2 (by linarith [h.1, h.2])

/-- The sign can be read from every side and at every point. -/
theorem mapSign_pt (hc : Continuous χ) (hi : InjOn χ {x | ∀ i, 0 < (x : Fin 3 → ℝ) i})
    (k : Fin 3) {v : ℂ} (hv : v ∈ inner) : mapSign o (fun v => χ (pt k v)) v = triSign o χ := by
  have hq : (⟨1 / 4, 1 / 4⟩ : ℂ) ∈ inner := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have key : ∀ k : Fin 3, (∀ v ∈ inner, mapSign o (fun v => χ (pt k v)) v = triSign o χ) →
      ∀ v ∈ inner, mapSign o (fun v => χ (pt (k + 1) v)) v = triSign o χ := fun k h v hv => by
    rw [mapSign_pt_add_one hc hi k hv]
    exact h _ ⟨by simp only; linarith [hv.2.2], hv.1, by simp only; linarith [hv.2.1]⟩
  have h0 : ∀ v ∈ inner, mapSign o (fun v => χ (pt 0 v)) v = triSign o χ := fun v hv =>
    mapSign_eq isOpen_inner isPreconnected_inner (continuousOn_comp_pt hc 0)
      (injOn_comp_pt hi 0) hv hq
  have h1 := key 0 h0
  have h2 := key (0 + 1) h1
  fin_cases k
  · exact h0 v hv
  · exact h1 v hv
  · exact h2 v hv

/-- **The reflection changes the sign.** -/
theorem triSign_mirror (hc : Continuous χ) (hi : InjOn χ {x | ∀ i, 0 < (x : Fin 3 → ℝ) i}) :
    triSign o (χ ∘ IdealTriangulation.mirror) = -triSign o χ := by
  let L : ℂ →L[ℝ] ℂ :=
    Complex.reCLM.smulRight (-1 : ℂ) + Complex.imCLM.smulRight (-1 + Complex.I : ℂ)
  have hL : ∀ v : ℂ, 1 + L v = ⟨1 - v.re - v.im, v.im⟩ := fun v =>
    Complex.ext (by simp [L]; ring) (by simp [L])
  have hin : ∀ v ∈ inner, 1 + L v ∈ inner := fun v ⟨h0, h1, h2⟩ => by
    rw [hL]
    exact ⟨by simp only; linarith, h1, by simp only; linarith⟩
  have hq : (⟨1 / 4, 1 / 4⟩ : ℂ) ∈ inner := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have e : (fun v => (χ ∘ IdealTriangulation.mirror) (pt 0 v)) =ᶠ[𝓝 ⟨1 / 4, 1 / 4⟩]
      (fun v => χ (pt 0 v)) ∘ fun v => 1 + L v := by
    filter_upwards [isOpen_inner.mem_nhds hq] with w hw
    refine congrArg χ (Subtype.ext (funext fun i => ?_))
    rw [IdealTriangulation.mirror_apply, coe_pt _ (inner_subset hw),
      coe_pt _ (inner_subset (hin w hw)), hL]
    fin_cases i
    · simp [coords]
      ring
    · simp [coords]
    · change coords 0 w (Equiv.swap 0 1 2) = coords 0 _ 2
      rw [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
      rfl
  rw [triSign, mapSign_congr e, mapSign_comp isOpen_inner (continuousOn_comp_pt hc 0)
    (injOn_comp_pt hi 0) isOpen_univ (κ := fun v => 1 + L v) (by fun_prop) (fun v _ w _ h => ?_)
    (mem_univ _) (hin _ hq), localSign_fold, mul_neg_one, mapSign_pt hc hi 0 (hin _ hq)]
  simp only [hL, Complex.mk.injEq] at h
  exact Complex.ext (by linarith [h.1, h.2]) h.2

/-! ### Two triangles along a side -/

/-- A disc about the middle of the side. -/
def disc : Set ℂ := Metric.ball (1 / 2) (1 / 4)

/-- The coordinates of the points of the disc. -/
theorem abs_lt_of_mem_disc {v : ℂ} (hv : v ∈ disc) : |v.re - 1 / 2| < 1 / 4 ∧ |v.im| < 1 / 4 := by
  have h : ‖v - 1 / 2‖ < 1 / 4 := by rwa [disc, mem_ball_iff_norm] at hv
  have h1 := (Complex.abs_re_le_norm _).trans_lt h
  have h2 := (Complex.abs_im_le_norm _).trans_lt h
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- The upper half of the disc lies in the triangle. -/
theorem mem_halfOpen_of_disc {v : ℂ} (hv : v ∈ disc) (h0 : 0 ≤ v.im) : v ∈ halfOpen := by
  obtain ⟨h1, h2⟩ := abs_lt_of_mem_disc hv
  rw [abs_lt] at h1 h2
  exact ⟨by linarith, h0, by linarith⟩

/-- The disc is symmetric. -/
theorem conj_mem_disc {v : ℂ} (hv : v ∈ disc) : conj v ∈ disc := by
  have h : conj v - 1 / 2 = conj (v - 1 / 2) := Complex.ext (by simp) (by simp)
  rw [disc, mem_ball_iff_norm] at hv ⊢
  rwa [h, RCLike.norm_conj]

/-- **Two triangles along a common side.**  If two triangles run along a side in the same direction
and the two parts near the middle of the side together are injective, their signs are opposite. -/
theorem triSign_eq_neg (hχ : Continuous χ) (hψ : Continuous ψ)
    (hχi : InjOn χ {x | ∀ i, 0 < (x : Fin 3 → ℝ) i})
    (hψi : InjOn ψ {x | ∀ i, 0 < (x : Fin 3 → ℝ) i}) {k l : Fin 3}
    (hside : ∀ v ∈ disc, v.im = 0 → χ (pt k v) = ψ (pt l v))
    (h1 : InjOn (fun v => χ (pt k v)) (disc ∩ {v | 0 ≤ v.im}))
    (h2 : InjOn (fun v => ψ (pt l v)) (disc ∩ {v | 0 ≤ v.im}))
    (h3 : ∀ v ∈ disc, 0 ≤ v.im → ∀ w ∈ disc, 0 < w.im → χ (pt k v) ≠ ψ (pt l w)) :
    triSign o χ = -triSign o ψ := by
  classical
  let G : ℂ → M := fun v => if 0 ≤ v.im then χ (pt k v) else ψ (pt l (conj v))
  have hG : ContinuousOn G disc := by
    have hcl : closure {v : ℂ | 0 ≤ v.im} ⊆ {v | 0 ≤ v.im} :=
      (isClosed_le continuous_const Complex.continuous_im).closure_eq.subset
    have hcl' : closure {v : ℂ | ¬ 0 ≤ v.im} ⊆ {v | v.im ≤ 0} :=
      closure_minimal (fun v hv => (not_le.1 hv).le)
        (isClosed_le Complex.continuous_im continuous_const)
    refine ContinuousOn.if (fun v hv => ?_) ?_ ?_
    · have h0 : v.im = 0 := le_antisymm
        (hcl' (frontier_subset_closure (by rw [← frontier_compl] at hv; exact hv.2)))
        (hcl (frontier_subset_closure hv.2))
      rw [hside v hv.1 h0, Complex.conj_eq_iff_im.2 h0]
    · refine hχ.comp_continuousOn ((continuousOn_pt k).mono fun v hv => ?_)
      exact mem_halfOpen_of_disc hv.1 (hcl hv.2)
    · refine hψ.comp_continuousOn ((continuousOn_pt l).comp Complex.continuous_conj.continuousOn
        fun v hv => mem_halfOpen_of_disc (conj_mem_disc hv.1) ?_)
      have := hcl' hv.2
      rw [Complex.conj_im]
      exact neg_nonneg.2 this
  have hGi : InjOn G disc := by
    intro v hv w hw h
    by_cases a : 0 ≤ v.im <;> by_cases b : 0 ≤ w.im
    · simp only [G, if_pos a, if_pos b] at h
      exact h1 ⟨hv, a⟩ ⟨hw, b⟩ h
    · simp only [G, if_pos a, if_neg b] at h
      exact absurd h (h3 v hv a _ (conj_mem_disc hw) (by rw [Complex.conj_im]; linarith))
    · simp only [G, if_neg a, if_pos b] at h
      exact absurd h.symm (h3 w hw b _ (conj_mem_disc hv) (by rw [Complex.conj_im]; linarith))
    · simp only [G, if_neg a, if_neg b] at h
      refine (starRingEnd ℂ).injective (h2 ⟨conj_mem_disc hv, ?_⟩ ⟨conj_mem_disc hw, ?_⟩ h) <;>
        rw [mem_ofPred_eq, Complex.conj_im] <;> linarith
  have hup : (⟨1 / 2, 1 / 8⟩ : ℂ) ∈ disc := by
    rw [disc, mem_ball_iff_norm, show (⟨1 / 2, 1 / 8⟩ : ℂ) - 1 / 2 = (1 / 8 : ℝ) * Complex.I from
      Complex.ext (by norm_num) (by norm_num)]
    norm_num
  have hdown := conj_mem_disc hup
  have hupi : (⟨1 / 2, 1 / 8⟩ : ℂ) ∈ inner := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have e := mapSign_eq (o := o) Metric.isOpen_ball (convex_ball _ _).isPreconnected hG hGi hup hdown
  have e1 : G =ᶠ[𝓝 ⟨1 / 2, 1 / 8⟩] fun v => χ (pt k v) := by
    filter_upwards [isOpen_inner.mem_nhds hupi] with v hv
    exact if_pos hv.2.1.le
  have e2 : G =ᶠ[𝓝 (conj ⟨1 / 2, 1 / 8⟩)] (fun v => ψ (pt l v)) ∘ fun v => conj v := by
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      (show (conj (⟨1 / 2, 1 / 8⟩ : ℂ)).im < 0 by rw [Complex.conj_im]; norm_num)] with v hv
    exact if_neg (not_le.2 hv)
  have hconj : Complex.localSign (fun v => conj v) (conj ⟨1 / 2, 1 / 8⟩) = -1 := by
    refine Complex.localSign_eq_neg_one_of_hasFDerivAt (L := (Complex.conjCLE : ℂ →L[ℝ] ℂ))
      Complex.conjCLE.hasFDerivAt ?_
    rw [Complex.det_continuousLinearMap]
    simp
  rw [mapSign_congr e1, mapSign_congr e2, mapSign_pt hχ hχi k hupi,
    mapSign_comp isOpen_inner (continuousOn_comp_pt hψ l) (injOn_comp_pt hψi l) isOpen_univ
      Complex.continuous_conj.continuousOn (starRingEnd ℂ).injective.injOn (mem_univ _)
      (by rw [Complex.conj_conj]; exact hupi), hconj, Complex.conj_conj,
    mapSign_pt hψ hψi l hupi, mul_neg_one] at e
  exact e

end Checks.TriangleSign

end
