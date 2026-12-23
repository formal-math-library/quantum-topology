import Canon.Algebra.Vertex.Conformal.Segal
import Canon.Lemmas.RiemannSurface.HalfDiscMap
import Canon.Lemmas.RiemannSurface.SphereDiscArcs
import Canon.Lemmas.RiemannSurface.SphereRoundAnnuli
import Canon.Lemmas.RiemannSurface.SphereRoundAnnuliPair
import Canon.Models.RiemannSphereOnePoint
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Set Topology Filter TensorProduct PiTensorProduct Real

noncomputable section

namespace VertexConformalSegalSanity

variable {K Λ : Type} [Field K]

/-- The amplitude `x ↦ (∏ x) • ⨂ 1` between constant tensor products of `K`. -/
def trivialAmp (ι κ : Type) [Fintype ι] [Fintype κ] : (⨂[K] _ : ι, K) →ₗ[K] ⨂[K] _ : κ, K :=
  LinearMap.toSpanSingleton K _ (⨂ₜ[K] _ : κ, 1) ∘ₗ (constantBaseRingEquiv ι K).toLinearMap

/-- `trivialAmp` on pure tensors. -/
@[simp] lemma trivialAmp_tprod {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → K) :
    trivialAmp ι κ (⨂ₜ[K] i, x i) = (∏ i, x i) • ⨂ₜ[K] _ : κ, (1 : K) := by
  simp [trivialAmp]

/-- `Sum.elim` of two constant families. -/
@[simp] lemma sum_elim_one {ι κ : Type} (z : ι ⊕ κ) :
    Sum.elim (fun _ : ι => (1 : K)) (fun _ : κ => (1 : K)) z = 1 := by
  cases z <;> rfl

section Coords

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}
  (c : BoundaryCoordinates X n)

lemma inv_mem_target (i : Fin n) (ζ : Circle) : (ζ : ℂ)⁻¹ ∈ (c.coord i).target :=
  c.closedBall_subset i (by simp [Circle.norm_coe])

lemma boundaryParam_injective (i : Fin n) : Function.Injective (c.boundaryParam i) := fun ζ ζ' h =>
  Circle.ext (inv_injective ((c.coord i).symm.injOn (inv_mem_target c i ζ)
    (inv_mem_target c i ζ') h))

lemma boundaryParam_mem_surface (i : Fin n) (ζ : Circle) : c.boundaryParam i ζ ∈ c.surface := by
  rintro k ⟨w, hw, hwx⟩
  by_cases hk : k = i
  · subst hk
    have := (c.coord k).symm.injOn (c.closedBall_subset k (Metric.ball_subset_closedBall hw))
      (inv_mem_target c k ζ) hwx
    rw [this] at hw
    simp [Circle.norm_coe] at hw
  · exact Set.disjoint_left.1 (c.pairwise_disjoint hk) ⟨w, Metric.ball_subset_closedBall hw, hwx⟩
      ⟨(ζ : ℂ)⁻¹, by simp [Circle.norm_coe], rfl⟩

lemma isClosed_disc [T2Space X] (i : Fin n) :
    IsClosed ((c.coord i).symm '' Metric.closedBall 0 1) :=
  ((isCompact_closedBall 0 1).image_of_continuousOn
    ((c.coord i).continuousOn_symm.mono (c.closedBall_subset i))).isClosed

lemma boundaryParam_mem_closure_compl (i : Fin n) (ζ : Circle) :
    c.boundaryParam i ζ ∈ closure c.surfaceᶜ := by
  have hc : Tendsto (fun r : ℝ => (c.coord i).symm ((r : ℂ) * (ζ : ℂ)⁻¹)) (𝓝[<] 1)
      (𝓝 (c.boundaryParam i ζ)) := by
    have h1 : Tendsto (fun r : ℝ => (r : ℂ) * (ζ : ℂ)⁻¹) (𝓝[<] 1) (𝓝 ((ζ : ℂ)⁻¹)) := by
      have : Continuous (fun r : ℝ => (r : ℂ) * (ζ : ℂ)⁻¹) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    exact ((c.coord i).continuousAt_symm (inv_mem_target c i ζ)).tendsto.comp h1
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  intro hs
  refine hs i ⟨(r : ℂ) * (ζ : ℂ)⁻¹, ?_, rfl⟩
  simp [Circle.norm_coe, abs_of_pos hr.1, hr.2]

lemma exists_boundaryParam_of_mem_closure [T2Space X] {x : X} (hx : x ∈ c.surface)
    (hx' : x ∈ closure c.surfaceᶜ) : ∃ i ζ, x = c.boundaryParam i ζ := by
  have hsub : c.surfaceᶜ ⊆ ⋃ i, (c.coord i).symm '' Metric.closedBall 0 1 := by
    intro y hy
    simp only [BoundaryCoordinates.surface, mem_compl_iff, not_forall, mem_ofPred_eq,
      not_not] at hy
    obtain ⟨i, hi⟩ := hy
    exact mem_iUnion.2 ⟨i, image_mono Metric.ball_subset_closedBall hi⟩
  have hcl := closure_minimal hsub (isClosed_iUnion_of_finite fun i => isClosed_disc c i) hx'
  obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hcl
  have hw1 : ‖w‖ = 1 := by
    refine le_antisymm (by simpa using hw) (not_lt.1 fun hlt => hx i ⟨w, by simpa using hlt, rfl⟩)
  refine ⟨i, ⟨w⁻¹, by simp [Submonoid.unitSphere, hw1]⟩, ?_⟩
  simp [BoundaryCoordinates.boundaryParam]

lemma continuous_boundaryParam (i : Fin n) : Continuous (c.boundaryParam i) :=
  (c.coord i).continuousOn_symm.comp_continuous
    (continuous_subtype_val.inv₀ fun ζ => Circle.coe_ne_zero ζ) (inv_mem_target c i)

lemma boundaryParam_mem_disc (i : Fin n) (ζ : Circle) :
    c.boundaryParam i ζ ∈ (c.coord i).symm '' Metric.closedBall 0 1 :=
  ⟨(ζ : ℂ)⁻¹, by simp [Circle.norm_coe], rfl⟩

/-- The arc `t ↦ ζ e^{iκt}` on hole `h`, read through the boundary parametrisation. -/
def curve (h : Fin n) (ζ : Circle) (κ : ℝ) (t : ℝ) : X :=
  c.boundaryParam h (ζ * Circle.exp (κ * t))

lemma continuous_curve (h : Fin n) (ζ : Circle) (κ : ℝ) : Continuous (curve c h ζ κ) :=
  (continuous_boundaryParam c h).comp (continuous_const.mul
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id)))

lemma curve_injective {h : Fin n} {ζ : Circle} {κ t t' : ℝ} (hκ : κ ≠ 0)
    (hlt : |κ * (t - t')| < 2 * π) (he : curve c h ζ κ t = curve c h ζ κ t') : t = t' := by
  have h1 := mul_left_cancel (boundaryParam_injective c h he)
  have h2 : Circle.exp (κ * t - κ * t') = 1 := by rw [Circle.exp_sub, h1, div_self']
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h2
  have hk0 : k = 0 := by
    rw [mul_sub, hk, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have h3 : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos, abs_nonneg (k : ℝ)]
    have h4 : |k| < 1 := by exact_mod_cast h3
    rw [abs_lt] at h4
    omega
  rw [hk0] at hk
  simp only [Int.cast_zero, zero_mul] at hk
  have : κ * (t - t') = 0 := by rw [mul_sub]; exact hk
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hκ
  · linarith

end Coords

section Transfer

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] [T2Space Y] {n m : ℕ} (cX : BoundaryCoordinates X n)
  (cY : BoundaryCoordinates Y m)

/-- Near a point of hole `h'`, the boundary points an open embedding carries in lie on `h'`. -/
lemma eventually_on_hole {j : X → Y} (hj : Continuous j) (hin : j '' cX.surface ⊆ cY.surface)
    (hout : j '' cX.surfaceᶜ ⊆ cY.surfaceᶜ) {h : Fin n} {ζ : Circle} {κ t₀ : ℝ} {h' : Fin m}
    {ξ₀ : Circle} (hp : j (curve cX h ζ κ t₀) = cY.boundaryParam h' ξ₀) {L : Filter ℝ}
    (hL : L ≤ 𝓝 t₀) : ∀ᶠ τ in L, ∃ ξ, j (curve cX h ζ κ τ) = cY.boundaryParam h' ξ := by
  have ht : Tendsto (fun τ => j (curve cX h ζ κ τ)) L (𝓝 (cY.boundaryParam h' ξ₀)) :=
    hp ▸ ((hj.comp (continuous_curve cX h ζ κ)).tendsto t₀).mono_left hL
  have hev : ∀ᶠ τ in L, ∀ k, k ≠ h' →
      j (curve cX h ζ κ τ) ∈ ((cY.coord k).symm '' Metric.closedBall 0 1)ᶜ := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k = h'
    · exact Eventually.of_forall fun _ h => absurd hk h
    · refine (ht.eventually ((isClosed_disc cY k).isOpen_compl.mem_nhds ?_)).mono
        fun _ h _ => h
      exact fun hm => Set.disjoint_left.1 (cY.pairwise_disjoint hk) hm
        (boundaryParam_mem_disc cY h' ξ₀)
  filter_upwards [hev] with τ hτ
  set x := curve cX h ζ κ τ
  have hx : x ∈ cX.surface := boundaryParam_mem_surface cX _ _
  have hcl : j x ∈ closure cY.surfaceᶜ :=
    closure_mono hout (image_closure_subset_closure_image hj
      ⟨x, boundaryParam_mem_closure_compl cX _ _, rfl⟩)
  obtain ⟨k, ξ, hk⟩ := exists_boundaryParam_of_mem_closure cY (hin ⟨x, hx, rfl⟩) hcl
  by_cases hkh : k = h'
  · exact ⟨ξ, hkh ▸ hk⟩
  · exact absurd (hk ▸ boundaryParam_mem_disc cY k ξ) (hτ k hkh)

omit [T2Space Y] in
/-- Two arcs agreeing on `[0, 1]` under an injection, up to changes of parameter `u` and `v`, the
first carried onto the hole of the second near `t₀`, agree off `[0, 1]` near `t₀` after a
reparametrisation staying off `[0, 1]`. -/
lemma exists_reparam {j : X → Y} (hj : Continuous j) (hji : Function.Injective j)
    {h : Fin n} {ζ : Circle} {κ : ℝ} (hκ : |κ| < 2 * π) {h' : Fin m} {ζ' : Circle} {κ' : ℝ}
    (hκ₀ : κ ≠ 0) (hκ' : κ' ≠ 0) {u v : ℝ → ℝ} (hu : MapsTo u (Icc 0 1) (Icc 0 1))
    (hv : SurjOn v (Icc 0 1) (Icc 0 1))
    (hab : ∀ t ∈ Icc (0 : ℝ) 1, j (curve cX h ζ κ (u t)) = curve cY h' ζ' κ' (v t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hut₀ : u t₀ = t₀) (hvt₀ : v t₀ = t₀) {L : Filter ℝ}
    (hL : L ≤ 𝓝 t₀)
    (hLo : ∀ᶠ τ in L, τ ∉ Icc (0 : ℝ) 1)
    (hon : ∀ᶠ τ in L, ∃ ξ, j (curve cX h ζ κ τ) = cY.boundaryParam h' ξ) :
    ∃ φ : ℝ → ℝ, Tendsto φ L (𝓝[(Icc (0 : ℝ) 1)ᶜ] t₀) ∧
      ∀ᶠ τ in L, j (curve cX h ζ κ τ) = curve cY h' ζ' κ' (φ τ) := by
  classical
  let ξ : ℝ → Circle := fun τ =>
    if H : ∃ ξ, j (curve cX h ζ κ τ) = cY.boundaryParam h' ξ then H.choose else 1
  have hξ : ∀ᶠ τ in L, j (curve cX h ζ κ τ) = cY.boundaryParam h' (ξ τ) :=
    hon.mono fun τ H => by simp only [ξ, dif_pos H]; exact H.choose_spec
  set ξ₀ := ζ' * Circle.exp (κ' * t₀) with hξ₀
  have hp : j (curve cX h ζ κ t₀) = cY.boundaryParam h' ξ₀ := by
    have h1 := hab t₀ ht₀
    rwa [hut₀, hvt₀] at h1
  have hcoord : ∀ ξ : Circle, cY.coord h' (cY.boundaryParam h' ξ) = (ξ : ℂ)⁻¹ := fun ξ =>
    (cY.coord h').right_inv (inv_mem_target cY h' ξ)
  have htj : Tendsto (fun τ => j (curve cX h ζ κ τ)) L (𝓝 (cY.boundaryParam h' ξ₀)) :=
    hp ▸ ((hj.comp (continuous_curve cX h ζ κ)).tendsto t₀).mono_left hL
  have hsrc : cY.boundaryParam h' ξ₀ ∈ (cY.coord h').source :=
    (cY.coord h').map_target (inv_mem_target cY h' ξ₀)
  have hT1 : Tendsto (fun τ => cY.coord h' (j (curve cX h ζ κ τ))) L (𝓝 ((ξ₀ : ℂ)⁻¹)) := by
    have := ((cY.coord h').continuousAt hsrc).tendsto.comp htj
    rwa [hcoord] at this
  have hT2 : Tendsto (fun τ => ((ξ τ : Circle) : ℂ)) L (𝓝 (ξ₀ : ℂ)) := by
    have := hT1.inv₀ (inv_ne_zero (Circle.coe_ne_zero _))
    simp only [inv_inv] at this
    refine this.congr' (hξ.mono fun τ hτ => ?_)
    simp [hτ, hcoord]
  let θ : ℝ → ℝ := fun τ => Complex.arg ((ξ τ / ξ₀ : Circle) : ℂ)
  have hθ : Tendsto θ L (𝓝 0) := by
    have h1 : Tendsto (fun τ => ((ξ τ / ξ₀ : Circle) : ℂ)) L (𝓝 1) := by
      simpa [Circle.coe_div, div_self (Circle.coe_ne_zero ξ₀)] using hT2.div_const (ξ₀ : ℂ)
    have h2 := (Complex.continuousAt_arg (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp h1
    rwa [Complex.arg_one] at h2
  let φ : ℝ → ℝ := fun τ => t₀ + θ τ / κ'
  have hφ : Tendsto φ L (𝓝 t₀) := by simpa using tendsto_const_nhds.add (hθ.div_const κ')
  have hbφ : ∀ τ, curve cY h' ζ' κ' (φ τ) = cY.boundaryParam h' (ξ τ) := by
    intro τ
    simp only [curve, φ, θ]
    congr 1
    rw [mul_add, mul_div_cancel₀ _ hκ', Circle.exp_add, ← mul_assoc, ← hξ₀, Circle.exp_arg,
      mul_div_cancel]
  have hmain : ∀ᶠ τ in L, j (curve cX h ζ κ τ) = curve cY h' ζ' κ' (φ τ) :=
    hξ.mono fun τ hτ => hτ.trans (hbφ τ).symm
  have hsmall : ∀ᶠ τ in L, |κ| * (|τ - t₀| + 1) < 2 * π := by
    have h1 : Tendsto (fun τ => |κ| * (|τ - t₀| + 1)) L (𝓝 |κ|) := by
      have h2 : Continuous fun τ => |κ| * (|τ - t₀| + 1) := by fun_prop
      simpa using (h2.tendsto t₀).mono_left hL
    exact h1.eventually (gt_mem_nhds hκ)
  refine ⟨φ, tendsto_nhdsWithin_iff.2 ⟨hφ, ?_⟩, hmain⟩
  filter_upwards [hmain, hsmall, hLo] with τ h1 h2 h3
  intro hφI
  apply h3
  obtain ⟨s, hs, hvs⟩ := hv hφI
  have hus := hu hs
  have h4 : |κ * (τ - u s)| < 2 * π := by
    refine lt_of_le_of_lt ?_ h2
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
    calc |τ - u s| = |(τ - t₀) + (t₀ - u s)| := by congr 1; ring
      _ ≤ |τ - t₀| + |t₀ - u s| := abs_add_le _ _
      _ ≤ |τ - t₀| + 1 := by
        have h5 : |t₀ - u s| ≤ 1 :=
          abs_le.2 ⟨by linarith [ht₀.1, hus.2], by linarith [ht₀.2, hus.1]⟩
        linarith
  rw [← hvs, ← hab s hs] at h1
  rw [curve_injective cX hκ₀ h4 (hji h1)]
  exact hus

end Transfer

section Sectors

variable {α β γ δ : OpenClosedBoundary Λ}

lemma arcParam_eq_curve {a b c d : ℕ} (S : CappedOpenClosedSurface a b c d) (o : Fin c ⊕ Fin d)
    (t : ℝ) : S.arcParam o t = curve S.coords (S.openHole o) (S.openStart o)
      (Sum.elim (1 : Fin c → ℝ) (-1) o * S.openLength o) t := by
  simp only [CappedOpenClosedSurface.arcParam, circleArc, curve, mul_assoc]

lemma abs_sign {c d : ℕ} (o : Fin c ⊕ Fin d) : |Sum.elim (1 : Fin c → ℝ) (-1) o| = 1 := by
  cases o <;> simp

lemma slope_ne_zero {a b c d : ℕ} (S : CappedOpenClosedSurface a b c d) (o : Fin c ⊕ Fin d) :
    Sum.elim (1 : Fin c → ℝ) (-1) o * S.openLength o ≠ 0 := by
  rw [← abs_ne_zero, abs_mul, abs_sign, one_mul]
  exact (abs_pos.2 (S.openLength_mem o).1.ne').ne'

lemma abs_slope_lt {a b c d : ℕ} (S : CappedOpenClosedSurface a b c d) (o : Fin c ⊕ Fin d) :
    |Sum.elim (1 : Fin c → ℝ) (-1) o * S.openLength o| < 2 * π := by
  rw [abs_mul, abs_sign, one_mul, abs_of_pos (S.openLength_mem o).1]
  exact (S.openLength_mem o).2

lemma arcParam_zero_ne_one {a b c d : ℕ} (S : CappedOpenClosedSurface a b c d)
    (o : Fin c ⊕ Fin d) : S.arcParam o 0 ≠ S.arcParam o 1 := by
  intro he
  rw [arcParam_eq_curve, arcParam_eq_curve] at he
  have := curve_injective S.coords (slope_ne_zero S o) (by
    rw [abs_mul, abs_mul, abs_sign, one_mul, abs_of_pos (S.openLength_mem o).1]
    norm_num
    exact (S.openLength_mem o).2) he
  norm_num at this

lemma nhds_compl_Icc_zero_le : 𝓝[(Icc (0 : ℝ) 1)ᶜ] 0 ≤ 𝓝[<] 0 :=
  nhdsWithin_le_of_mem (mem_nhdsWithin.2 ⟨Iio 1, isOpen_Iio, by norm_num,
    fun x ⟨h1, h2⟩ => by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at h2
      simp only [mem_Iio] at h1 ⊢
      rcases h2 with h | h <;> linarith⟩)

lemma nhds_compl_Icc_one_le : 𝓝[(Icc (0 : ℝ) 1)ᶜ] 1 ≤ 𝓝[>] 1 :=
  nhdsWithin_le_of_mem (mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, by norm_num,
    fun x ⟨h1, h2⟩ => by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at h2
      simp only [mem_Ioi] at h1 ⊢
      rcases h2 with h | h <;> linarith⟩)

/-- A change of parameter increases. -/
lemma strictMonoOn_time (S : SewableSurface α β) (o : Fin α.numOpen ⊕ Fin β.numOpen) :
    StrictMonoOn (S.time o) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (S.contDiffOn_time o).continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact S.derivWithin_time_pos o t (Ioo_subset_Icc_self ht)

/-- A change of parameter maps `[0, 1]` to itself. -/
lemma mapsTo_time (S : SewableSurface α β) (o : Fin α.numOpen ⊕ Fin β.numOpen) :
    MapsTo (S.time o) (Icc 0 1) (Icc 0 1) := by
  intro t ht
  have h := (strictMonoOn_time S o).monotoneOn
  have h0 := h ⟨le_rfl, zero_le_one⟩ ht ht.1
  have h1 := h ht ⟨zero_le_one, le_rfl⟩ ht.2
  rw [S.time_zero] at h0
  rw [S.time_one] at h1
  exact ⟨h0, h1⟩

/-- A change of parameter maps `[0, 1]` onto itself. -/
lemma surjOn_time (S : SewableSurface α β) (o : Fin α.numOpen ⊕ Fin β.numOpen) :
    SurjOn (S.time o) (Icc 0 1) (Icc 0 1) := by
  have h := intermediate_value_Icc zero_le_one (S.contDiffOn_time o).continuousOn
  rwa [S.time_zero, S.time_one] at h

section Embedded

variable (S : SewableSurface α β) (R : SewableSurface γ δ)
  {j : S.surface.carrier → R.surface.carrier}
  (hj : IsOpenEmbedding j) (hin : j '' S.surface.coords.surface ⊆ R.surface.coords.surface)
  (hout : j '' S.surface.coords.surfaceᶜ ⊆ R.surface.coords.surfaceᶜ)
  (hlab : ∀ x (hx : x ∈ S.surface.freeBoundary) (hy : j x ∈ R.surface.freeBoundary),
    R.label ⟨_, hy⟩ = S.label ⟨x, hx⟩)
include hj hin hout hlab

/-- The brane at one end of an open boundary is read off on the free boundary beside it: an
embedding matching two open boundaries on `[0, 1]` matches the branes at that end. -/
lemma label_eq_of_arc {o : Fin α.numOpen ⊕ Fin β.numOpen} {o' : Fin γ.numOpen ⊕ Fin δ.numOpen}
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      R.surface.arcParam o' (R.time o' t) = j (S.surface.arcParam o (S.time o t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hS₀ : S.time o t₀ = t₀) (hR₀ : R.time o' t₀ = t₀)
    {L : Filter ℝ} [L.NeBot] (hL : L ≤ 𝓝 t₀)
    (hLo : ∀ᶠ τ in L, τ ∉ Icc (0 : ℝ) 1) (hLc : 𝓝[(Icc (0 : ℝ) 1)ᶜ] t₀ ≤ L) {a b : Λ}
    (hS : ∀ᶠ t in L, ∃ h : S.surface.arcParam o t ∈ S.surface.freeBoundary,
      S.label ⟨_, h⟩ = a)
    (hR : ∀ᶠ t in L, ∃ h : R.surface.arcParam o' t ∈ R.surface.freeBoundary,
      R.label ⟨_, h⟩ = b) : b = a := by
  simp only [arcParam_eq_curve] at h hS hR
  have h₀ := h t₀ ht₀
  rw [hS₀, hR₀] at h₀
  obtain ⟨φ, hφ, hmain⟩ := exists_reparam S.surface.coords R.surface.coords hj.continuous
    hj.injective (abs_slope_lt _ o) (slope_ne_zero _ o) (slope_ne_zero _ o') (mapsTo_time S o)
    (surjOn_time R o') (fun t ht => (h t ht).symm) ht₀ hS₀ hR₀ hL hLo
    (eventually_on_hole S.surface.coords R.surface.coords hj.continuous hin hout h₀.symm hL)
  obtain ⟨τ, ⟨hxS, hlS⟩, ⟨hxR, hlR⟩, hτ⟩ :=
    (hS.and ((hφ.mono_right hLc).eventually hR |>.and hmain)).exists
  rw [← hlS, ← hlR, ← hlab _ hxS (hτ ▸ hxR)]
  exact congrArg R.label (Subtype.ext hτ.symm)

/-- An embedding matching two open boundaries on `[0, 1]` matches their branes. -/
lemma src_tgt_eq_of_arc {o : Fin α.numOpen ⊕ Fin β.numOpen} {o' : Fin γ.numOpen ⊕ Fin δ.numOpen}
    (h : ∀ t ∈ Icc (0 : ℝ) 1,
      R.surface.arcParam o' (R.time o' t) = j (S.surface.arcParam o (S.time o t))) :
    Sum.elim γ.src δ.src o' = Sum.elim α.src β.src o ∧
      Sum.elim γ.tgt δ.tgt o' = Sum.elim α.tgt β.tgt o := by
  constructor
  · exact label_eq_of_arc S R hj hin hout hlab h (L := 𝓝[<] (0 : ℝ)) (by norm_num)
      (S.time_zero o) (R.time_zero o')
      nhdsWithin_le_nhds (eventually_nhdsWithin_of_forall fun τ hτ hI => absurd hI.1 (not_le.2 hτ))
      nhds_compl_Icc_zero_le (S.label_start o) (R.label_start o')
  · exact label_eq_of_arc S R hj hin hout hlab h (L := 𝓝[>] (1 : ℝ)) (by norm_num)
      (S.time_one o) (R.time_one o')
      nhdsWithin_le_nhds (eventually_nhdsWithin_of_forall fun τ hτ hI => absurd hI.2 (not_le.2 hτ))
      nhds_compl_Icc_one_le (S.label_end o) (R.label_end o')

/-- An embedding matching incoming boundaries `i` and `k` preserves their sector. -/
lemma sector_in_eq {i : α.Index} {k : γ.Index}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, R.inParam k t = j (S.inParam i t)) : γ.sector k = α.sector i := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  rcases k with c' | o' <;> rcases i with c | o
  · rfl
  · refine absurd (hj.injective ?_) (arcParam_zero_ne_one S.surface (.inl o))
    simp only [SewableSurface.inParam, SewableSurface.time_zero, SewableSurface.time_one] at h0 h1
    rw [← h0, ← h1]
    simp
  · refine absurd ?_ (arcParam_zero_ne_one R.surface (.inl o'))
    simp only [SewableSurface.inParam, SewableSurface.time_zero, SewableSurface.time_one] at h0 h1
    rw [h0, h1]
    simp
  · obtain ⟨e1, e2⟩ := src_tgt_eq_of_arc S R hj hin hout hlab (o := .inl o) (o' := .inl o')
      fun t ht => by simpa [SewableSurface.inParam] using h t ht
    simp only [Sum.elim_inl] at e1 e2
    simp [OpenClosedBoundary.sector, e1, e2]

/-- An embedding matching outgoing boundaries `i` and `k` preserves their sector. -/
lemma sector_out_eq {i : β.Index} {k : δ.Index}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, R.outParam k t = j (S.outParam i t)) :
    δ.sector k = β.sector i := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  rcases k with c' | o' <;> rcases i with c | o
  · rfl
  · refine absurd (hj.injective ?_) (arcParam_zero_ne_one S.surface (.inr o))
    simp only [SewableSurface.outParam, SewableSurface.time_zero, SewableSurface.time_one] at h0 h1
    rw [← h0, ← h1]
    simp
  · refine absurd ?_ (arcParam_zero_ne_one R.surface (.inr o'))
    simp only [SewableSurface.outParam, SewableSurface.time_zero, SewableSurface.time_one] at h0 h1
    rw [h0, h1]
    simp
  · obtain ⟨e1, e2⟩ := src_tgt_eq_of_arc S R hj hin hout hlab (o := .inr o) (o' := .inr o')
      fun t ht => by simpa [SewableSurface.outParam] using h t ht
    simp only [Sum.elim_inr] at e1 e2
    simp [OpenClosedBoundary.sector, e1, e2]

end Embedded

/-- A disjoint union numbers the incoming boundaries compatibly with their sectors. -/
lemma sector_eIn {α' β' : OpenClosedBoundary Λ} {S : SewableSurface α β}
    {S' : SewableSurface α' β'} {R : SewableSurface γ δ} {eIn : α.Index ⊕ α'.Index ≃ γ.Index}
    {eOut : β.Index ⊕ β'.Index ≃ δ.Index} (hU : S.IsDisjointUnion S' R eIn eOut) :
    (∀ i, γ.sector (eIn i) = Sum.elim α.sector α'.sector i) ∧
      ∀ k, δ.sector (eOut k) = Sum.elim β.sector β'.sector k := by
  obtain ⟨j₁, j₂, hj₁, hj₂, -, -, hc, hU, hIn, hOut, hl₁, hl₂⟩ := hU
  have hin₁ : j₁ '' S.surface.coords.surface ⊆ R.surface.coords.surface :=
    hU ▸ subset_union_left
  have hin₂ : j₂ '' S'.surface.coords.surface ⊆ R.surface.coords.surface :=
    hU ▸ subset_union_right
  have hout₁ : j₁ '' S.surface.coords.surfaceᶜ ⊆ R.surface.coords.surfaceᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hR
    rw [← hU] at hR
    rcases hR with ⟨y, hy, hyx⟩ | ⟨y, -, hyx⟩
    · exact hx (hj₁.injective hyx ▸ hy)
    · exact Set.disjoint_left.1 hc.disjoint ⟨x, rfl⟩ ⟨y, hyx⟩
  have hout₂ : j₂ '' S'.surface.coords.surfaceᶜ ⊆ R.surface.coords.surfaceᶜ := by
    rintro _ ⟨x, hx, rfl⟩ hR
    rw [← hU] at hR
    rcases hR with ⟨y, -, hyx⟩ | ⟨y, hy, hyx⟩
    · exact Set.disjoint_left.1 hc.disjoint ⟨y, hyx⟩ ⟨x, rfl⟩
    · exact hx (hj₂.injective hyx ▸ hy)
  constructor
  · rintro (i | i)
    · exact sector_in_eq S R hj₁ hin₁ hout₁ hl₁ fun t ht => hIn (.inl i) t ht
    · exact sector_in_eq S' R hj₂ hin₂ hout₂ hl₂ fun t ht => hIn (.inr i) t ht
  · rintro (k | k)
    · exact sector_out_eq S R hj₁ hin₁ hout₁ hl₁ fun t ht => hOut (.inl k) t ht
    · exact sector_out_eq S' R hj₂ hin₂ hout₂ hl₂ fun t ht => hOut (.inr k) t ht

end Sectors

section Theory

variable (K Λ) [DecidableEq Λ]

/-- The states: one line `K` per sector, the closed sector `none` and `Hom(a, b) = K`. -/
abbrev States : Type := Option (Λ × Λ) → K

/-- The projection onto sector `k`. -/
def proj (k : Option (Λ × Λ)) : Module.End K (States K Λ) :=
  LinearMap.single K (fun _ => K) k ∘ₗ LinearMap.proj k

/-- The amplitude with incoming sectors `s` and outgoing sectors `s'`:
`⨂ xᵢ ↦ (∏ xᵢ(sᵢ)) • ⨂ e_{s'ⱼ}`. -/
def amp {ι κ : Type} [Fintype ι] [Fintype κ] (s : ι → Option (Λ × Λ))
    (s' : κ → Option (Λ × Λ)) : (⨂[K] _ : ι, States K Λ) →ₗ[K] ⨂[K] _ : κ, States K Λ :=
  PiTensorProduct.map (fun j => LinearMap.single K (fun _ => K) (s' j)) ∘ₗ
    trivialAmp ι κ ∘ₗ PiTensorProduct.map (fun i => LinearMap.proj (s i))

variable {K Λ} in
@[simp] lemma amp_tprod {ι κ : Type} [Fintype ι] [Fintype κ] (s : ι → Option (Λ × Λ))
    (s' : κ → Option (Λ × Λ)) (x : ι → States K Λ) :
    amp K Λ s s' (⨂ₜ[K] i, x i) = (∏ i, x i (s i)) • ⨂ₜ[K] j, Pi.single (s' j) (1 : K) := by
  simp [amp]

variable [Fintype Λ]

end Theory

/-- Over a one-element index a tensor is determined by the vector it stands for. -/
lemma tprod_subsingletonEquiv {ι M : Type} [AddCommGroup M] [Module K M] [Subsingleton ι] (i : ι)
    (t : ⨂[K] _ : ι, M) : (⨂ₜ[K] _ : ι, PiTensorProduct.subsingletonEquiv i t) = t := by
  rw [← PiTensorProduct.subsingletonEquiv_symm_apply' i, LinearEquiv.symm_apply_apply]

/-- A continuous injection on a compact set has a continuous inverse on its image. -/
lemma continuousOn_invFunOn_of_isCompact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {f : X → Y} {s : Set X} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hi : InjOn f s) : ContinuousOn (Function.invFunOn f s) (f '' s) := by
  have := isCompact_iff_compactSpace.1 hs
  let e : s ≃ f '' s := Equiv.Set.imageOfInjOn f s hi
  have he : Continuous e := hf.domRestrict.subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict]
  have hinv : (f '' s).domRestrict (Function.invFunOn f s) =
      Subtype.val ∘ (he.homeoOfEquivCompactToT2).symm := by
    funext y
    have h1 : f (e.symm y : X) = y := congrArg Subtype.val (e.apply_symm_apply y)
    exact hi (Function.invFunOn_mem y.2) (Subtype.mem _) ((Function.invFunOn_eq y.2).trans h1.symm)
  rw [hinv]
  exact continuous_subtype_val.comp (Homeomorph.continuous _)

/-- The surface `Σ = coords.surface` of a compact Riemann surface is compact. -/
lemma isCompact_surface {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X]
    {n : ℕ} (c : BoundaryCoordinates X n) : IsCompact c.surface := by
  have h : c.surface = ⋂ i, ((c.coord i).symm '' Metric.ball 0 1)ᶜ := by
    ext x
    simp [BoundaryCoordinates.surface]
  rw [h]
  refine (isClosed_iInter fun i => IsOpen.isClosed_compl ?_).isCompact
  exact (c.coord i).isOpen_image_symm_of_subset_target Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans (c.closedBall_subset i))

/-- The closed annulus `{|e^L| ≤ |z| ≤ 1}`. -/
def stdAnnulus (L : ℂ) : Set ℂ := {z | ‖Complex.exp L‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

/-- A point of `stdAnnulus L` is not `0`. -/
lemma ne_zero_of_mem_stdAnnulus {L z : ℂ} (hz : z ∈ stdAnnulus L) : z ≠ 0 :=
  norm_pos_iff.1 ((norm_pos_iff.2 (Complex.exp_ne_zero L)).trans_le hz.1)

/-- The radial stretch with twist `z ↦ z e^{s (L' - L)}`, `s = log |z| / Re L`. It carries
`stdAnnulus L` onto `stdAnnulus L'`, fixes `|z| = 1` and sends `e^L ζ` to `e^{L'} ζ`. -/
def annulusStretch (L L' z : ℂ) : ℂ :=
  z * Complex.exp ((Real.log ‖z‖ / L.re : ℝ) * (L' - L))

/-- `|h(z)| = e^{s Re L'}`. -/
lemma norm_annulusStretch {L : ℂ} (L' : ℂ) (hL : L.re ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    ‖annulusStretch L L' z‖ = Real.exp (Real.log ‖z‖ / L.re * L'.re) := by
  rw [annulusStretch, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.sub_re]
  have hz' : ‖z‖ = Real.exp (Real.log ‖z‖) := (Real.exp_log (norm_pos_iff.2 hz)).symm
  calc ‖z‖ * Real.exp (Real.log ‖z‖ / L.re * (L'.re - L.re))
      = Real.exp (Real.log ‖z‖) * Real.exp (Real.log ‖z‖ / L.re * (L'.re - L.re)) := by
        rw [← hz']
    _ = _ := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring

/-- The stretch for `(L', L)` inverts the stretch for `(L, L')`. -/
lemma annulusStretch_annulusStretch {L L' : ℂ} (hL : L.re ≠ 0) (hL' : L'.re ≠ 0) {z : ℂ}
    (hz : z ≠ 0) : annulusStretch L' L (annulusStretch L L' z) = z := by
  have hs : Real.log ‖annulusStretch L L' z‖ / L'.re = Real.log ‖z‖ / L.re := by
    rw [norm_annulusStretch L' hL hz, Real.log_exp, mul_div_assoc, div_self hL', mul_one]
  have h0 : (↑(Real.log ‖z‖ / L.re) : ℂ) * (L' - L) + ↑(Real.log ‖z‖ / L.re) * (L - L') = 0 := by
    ring
  rw [annulusStretch, hs, annulusStretch, mul_assoc, ← Complex.exp_add, h0, Complex.exp_zero,
    mul_one]

/-- The stretch maps `stdAnnulus L` into `stdAnnulus L'`. -/
lemma mapsTo_annulusStretch {L L' : ℂ} (hL : L.re < 0) (hL' : L'.re < 0) :
    MapsTo (annulusStretch L L') (stdAnnulus L) (stdAnnulus L') := by
  intro z hz
  have hz0 := ne_zero_of_mem_stdAnnulus hz
  have hlo : L.re ≤ Real.log ‖z‖ := by
    have := Real.log_le_log (Real.exp_pos L.re) (Complex.norm_exp L ▸ hz.1)
    rwa [Real.log_exp] at this
  have hhi : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hz.2
  have hs0 : 0 ≤ Real.log ‖z‖ / L.re := div_nonneg_of_nonpos hhi hL.le
  have hs1 : Real.log ‖z‖ / L.re ≤ 1 := by
    rw [div_le_one_of_neg hL]
    exact hlo
  refine ⟨?_, ?_⟩ <;> rw [norm_annulusStretch L' hL.ne hz0]
  · rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 (by nlinarith)
  · exact Real.exp_le_one_iff.2 (by nlinarith)

/-- The stretch is continuous off `0`. -/
lemma continuousOn_annulusStretch (L L' : ℂ) : ContinuousOn (annulusStretch L L') {z | z ≠ 0} := by
  refine continuousOn_id.mul (Complex.continuous_exp.comp_continuousOn ?_)
  refine ContinuousOn.mul ?_ continuousOn_const
  exact Complex.continuous_ofReal.comp_continuousOn
    ((continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz).div_const _)

/-- The stretch fixes the outer circle `|z| = 1`. -/
lemma annulusStretch_of_norm_eq_one (L L' : ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    annulusStretch L L' z = z := by
  simp [annulusStretch, hz]

/-- The stretch carries the inner circle `e^L ζ` to `e^{L'} ζ`. -/
lemma annulusStretch_exp_mul {L : ℂ} (L' : ℂ) (hL : L.re ≠ 0) {w : ℂ} (hw : ‖w‖ = 1) :
    annulusStretch L L' (Complex.exp L * w) = Complex.exp L' * w := by
  have h : L + (L' - L) = L' := by ring
  rw [annulusStretch, norm_mul, hw, mul_one, Complex.norm_exp, Real.log_exp, div_self hL,
    Complex.ofReal_one, one_mul, mul_comm (Complex.exp L) w, mul_assoc, ← Complex.exp_add, h,
    mul_comm]

/-- Two standard annuli of moduli `e^L`, `e^{L'}` (`Re L, Re L' < 0`) are homeomorphic through a map
keeping both boundary parametrisations (and, vacuously, the labels: an annulus `S¹ → S¹` has no free
boundary). The map is the radial stretch with twist, read through the two coordinates. -/
theorem IsStandardAnnulus.exists_isoVia
    {A A' : CappedDBraneSurface (.circle : OpenClosedBoundary Λ) .circle} (hA : OpenClosedRiemannSurface.IsIdentityShape A.surface)
    {L L' : ℂ} (hL : L.re < 0) (hL' : L'.re < 0) (h : A.IsStandardAnnulus (Complex.exp L))
    (h' : A'.IsStandardAnnulus (Complex.exp L')) :
    ∃ Φ, A.surface.IsoVia A'.surface univ Φ ∧ A.PreservesLabels A' Φ := by
  obtain ⟨f, hfi, hfc, -, hfs, hfb⟩ := h
  obtain ⟨f', hfi', hfc', -, hfs', hfb'⟩ := h'
  change f '' _ = stdAnnulus L at hfs
  change f' '' _ = stdAnnulus L' at hfs'
  have : Nonempty A.surface.carrier :=
    ⟨A.surface.coords.boundaryParam (A.surface.closed (.inl 0)) 1⟩
  have : Nonempty A'.surface.carrier :=
    ⟨A'.surface.coords.boundaryParam (A'.surface.closed (.inl 0)) 1⟩
  set S := A.surface.coords.surface
  set S' := A'.surface.coords.surface
  set g := Function.invFunOn f S
  set g' := Function.invFunOn f' S'
  have hfm : MapsTo f S (stdAnnulus L) := hfs ▸ mapsTo_image f S
  have hfm' : MapsTo f' S' (stdAnnulus L') := hfs' ▸ mapsTo_image f' S'
  have hgm : MapsTo g (stdAnnulus L) S := hfs ▸ (surjOn_image f S).mapsTo_invFunOn
  have hgm' : MapsTo g' (stdAnnulus L') S' := hfs' ▸ (surjOn_image f' S').mapsTo_invFunOn
  have hgr : ∀ z ∈ stdAnnulus L, f (g z) = z := fun z hz =>
    (surjOn_image f S).rightInvOn_invFunOn (hfs ▸ hz)
  have hgr' : ∀ z ∈ stdAnnulus L', f' (g' z) = z := fun z hz =>
    (surjOn_image f' S').rightInvOn_invFunOn (hfs' ▸ hz)
  have hgl : ∀ x ∈ S, g (f x) = x := fun x hx => hfi.leftInvOn_invFunOn hx
  have hgl' : ∀ x ∈ S', g' (f' x) = x := fun x hx => hfi'.leftInvOn_invFunOn hx
  have hgc : ContinuousOn g (stdAnnulus L) :=
    hfs ▸ continuousOn_invFunOn_of_isCompact (isCompact_surface _) hfc hfi
  have hgc' : ContinuousOn g' (stdAnnulus L') :=
    hfs' ▸ continuousOn_invFunOn_of_isCompact (isCompact_surface _) hfc' hfi'
  have hhc : ∀ M M' : ℂ, ContinuousOn (annulusStretch M M') (stdAnnulus M) := fun M M' =>
    (continuousOn_annulusStretch M M').mono fun z hz => ne_zero_of_mem_stdAnnulus hz
  set Φ := g' ∘ annulusStretch L L' ∘ f
  set Ψ := g ∘ annulusStretch L' L ∘ f'
  have hΦm : MapsTo Φ S S' := hgm'.comp ((mapsTo_annulusStretch hL hL').comp hfm)
  have hΨm : MapsTo Ψ S' S := hgm.comp ((mapsTo_annulusStretch hL' hL).comp hfm')
  have hinv : InvOn Ψ Φ S S' := by
    constructor
    · intro x hx
      simp only [Ψ, Φ, Function.comp_apply]
      rw [hgr' _ (mapsTo_annulusStretch hL hL' (hfm hx)),
        annulusStretch_annulusStretch hL.ne hL'.ne (ne_zero_of_mem_stdAnnulus (hfm hx)), hgl x hx]
    · intro y hy
      simp only [Ψ, Φ, Function.comp_apply]
      rw [hgr _ (mapsTo_annulusStretch hL' hL (hfm' hy)),
        annulusStretch_annulusStretch hL'.ne hL.ne (ne_zero_of_mem_stdAnnulus (hfm' hy)),
        hgl' y hy]
  have hbij : BijOn Φ S S' := hinv.bijOn hΦm hΨm
  have hint : interior S' ⊆ Φ '' univ := fun y hy => by
    obtain ⟨x, -, rfl⟩ := hbij.surjOn (interior_subset hy)
    exact mem_image_of_mem Φ (mem_univ x)
  refine ⟨Φ, ⟨Ψ, hbij, hinv, hgc'.comp ((hhc L L').comp hfc hfm)
    ((mapsTo_annulusStretch hL hL').comp hfm), hgc.comp ((hhc L' L).comp hfc' hfm')
    ((mapsTo_annulusStretch hL' hL).comp hfm'), ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [sdiff_univ]
    exact mdifferentiableOn_empty
  · rw [sdiff_eq_empty.2 hint]
    exact mdifferentiableOn_empty
  · rintro (c | c) ζ
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      simp only [Φ, Function.comp_apply]
      rw [(hfb ζ).1, annulusStretch_exp_mul L' hL.ne (Circle.norm_coe _), ← (hfb' ζ).1,
        hgl' _ (boundaryParam_mem_surface _ _ _)]
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      simp only [Φ, Function.comp_apply]
      rw [(hfb ζ).2, annulusStretch_of_norm_eq_one L L' (Circle.norm_coe _), ← (hfb' ζ).2,
        hgl' _ (boundaryParam_mem_surface _ _ _)]
  · rintro (o | o) <;> exact o.elim0
  · intro x hx
    exfalso
    obtain ⟨i, -, ⟨hi, -⟩, -⟩ := hx
    have h2 : A.surface.holes = 2 := by
      rcases hA.2 with ⟨-, h2⟩ | ⟨h, -⟩
      · exact h2
      · simp at h
    have e : (Fin 1 ⊕ Fin 1) ≃ Fin A.surface.holes := finSumFinEquiv.trans (finCongr (by omega))
    exact hi ((Finite.injective_iff_surjective_of_equiv e).1 A.surface.closed.injective i)

open Classical in
/-- Radial quantization on `ℂ`, vacuum `1`, one field acting at `z` by `g z`. -/
def constRQ (g : ℂ → Module.End ℂ ℂ) : CFT.RadialQuantization Unit ℂ where
  vacuum := 1
  norm_vacuum := by simp
  op _ z := g z
  corr l := inner ℂ (1 : ℂ) (((l.mergeSort fun p q =>
    decide (CFT.radialTime q.2 ≤ CFT.radialTime p.2)).map fun p => g p.2).prod 1)
  corr_eq _ _ _ := rfl

/-- `|φ⟩` is the limit `lim_{z → 0} φ(z)|0⟩`, not the value at `0`: a field equal to `1` off `0` and
to `0` at `0` gives the vacuum. -/
theorem state_constRQ : (constRQ fun z => if z = 0 then 0 else 1).state () = 1 := by
  rw [CFT.RadialQuantization.state]
  refine Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [constRQ, show z ≠ 0 from hz]

/-- The identity operator corresponds to the vacuum: `|1⟩ = |0⟩`. -/
theorem state_of_op_eq_one {Φ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : CFT.RadialQuantization Φ H) (i : Φ) (h : ∀ z, R.op i z = 1) : R.state i = R.vacuum := by
  rw [CFT.RadialQuantization.state]
  refine Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards with z
  simp [h]

/-- Tracing the Cardy condition at the units gives Cardy's count
`dim H_ab = η(B_a, B_b)`, the overlap of the boundary states `B_a = f(a) 1_a`. -/
theorem cardy_trace_units {L M : Type} [AddCommGroup M] [Module ℂ M] {H : L → L → Type}
    [∀ a b, AddCommGroup (H a b)] [∀ a b, Module ℂ (H a b)] [∀ a b, FiniteDimensional ℂ (H a b)]
    (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ)
    (f : ∀ a, H a a →ₗ[ℂ] M) (hC : OpenClosedTFT.SatisfiesCardyConstraint B (fun _ _ => 1) η f)
    (u : ∀ a, H a a) (hl : ∀ a b (x : H a b), B a a b (u a) x = x)
    (hr : ∀ a b (x : H a b), B a b b x (u b) = x) (a b : L) :
    (Module.finrank ℂ (H a b) : ℂ) = η (f a (u a)) (f b (u b)) := by
  have h := hC a b (u a) (u b)
  have hid : (1 : Module.End ℂ (H a b)) ∘ₗ (B a b b).flip (u b) ∘ₗ B a a b (u a) =
      LinearMap.id := by
    ext x
    simp [hl, hr]
  rw [hid, LinearMap.trace_id] at h
  exact h

section Inhabitants

/-- Every sector projection of the Chan–Paton theory has a one-dimensional range. -/
theorem finrank_range_proj [DecidableEq Λ] (k : Option (Λ × Λ)) :
    Module.finrank K (LinearMap.range (proj K Λ k)) = 1 := by
  have hs : Function.Injective (LinearMap.single K (fun _ : Option (Λ × Λ) => K) k) :=
    fun x y h => by simpa using congrFun h k
  have h1 : LinearMap.range (proj K Λ k) =
      LinearMap.range (LinearMap.single K (fun _ : Option (Λ × Λ) => K) k) := by
    refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_range.2 ⟨Pi.single k x, by simp [proj]⟩
  rw [h1, LinearMap.finrank_range_of_inj hs, Module.finrank_self]

end Inhabitants

section RoundAnnuli

open SphereRoundAnnulus Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  riemannSurface_sum

/-- Parametrisations that can be sewn: at every time the outgoing circle of `r ≤ |z| ≤ M` is at
the point at which the incoming circle of `M ≤ |z| ≤ R` is. -/
theorem outParam_roundAnnulus_eq_inParam {r M R : ℝ} (hr : 0 < r) (hrM : r < M) (hM : 0 < M)
    (hMR : M < R) (t : ℝ) :
    @Eq (OnePoint ℂ) ((SewableSurface.ofCapped (surface Λ r M hr hrM)).outParam (.inl 0) t)
      ((SewableSurface.ofCapped (surface Λ M R hM hMR)).inParam (.inl 0) t) :=
  boundaryParam_one_eq_zero (hrM := hrM) (hMR := hMR) _

/-- The round annuli are cylinders: genus zero, one incoming and one outgoing circle. -/
theorem isIdentityShape_roundAnnulus {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    OpenClosedRiemannSurface.IsIdentityShape (surface Λ r R hr hrR).surface :=
  ⟨hasGenus_sphere, Or.inl ⟨rfl, rfl⟩⟩

/-- The annulus `r ≤ |z| ≤ R` is, by `z ↦ z / R`, the standard annulus of modulus `r / R`, with
the standard parametrisations. -/
theorem isStandardAnnulus_roundAnnulus {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    (surface Λ r R hr hrR).IsStandardAnnulus ((r / R : ℝ) : ℂ) := by
  have hR : 0 < R := hr.trans hrR
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hf : ∀ z : ℂ, chartZero (z : OnePoint ℂ) / (R : ℂ) = z / R := fun z => by
    rw [chartZero_coe]
  have hsub : (holes r R hr hrR).surface ⊆ chartZero.source := by
    rw [surface_eq, chartZero_source]
    exact image_subset_range _ _
  refine ⟨fun x : OnePoint ℂ => chartZero x / (R : ℂ), ?_, ?_, ?_, ?_, fun ζ => ⟨?_, ?_⟩⟩
  · intro x hx y hy h
    exact chartZero.injOn (hsub hx) (hsub hy) ((div_left_inj' hR').1 h)
  · exact (chartZero.continuousOn.mono hsub).div_const _
  · have hd : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
        (fun z : ℂ => z / (R : ℂ)) := (differentiable_id.div_const _).mdifferentiable
    exact hd.comp_mdifferentiableOn
      ((mdifferentiableOn_atlas (I := modelWithCornersSelf ℂ ℂ) chartZero_mem_atlas).mono
        (interior_subset.trans hsub))
  · have hn : ‖((r / R : ℝ) : ℂ)‖ = r / R := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    show (fun x : OnePoint ℂ => chartZero x / (R : ℂ)) '' (holes r R hr hrR).surface = _
    rw [surface_eq, image_image, hn]
    simp only [hf]
    ext w
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      simp only [mem_ofPred_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact ⟨(div_le_div_iff_of_pos_right hR).2 h1, (div_le_one hR).2 h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨w * R, ?_, mul_div_cancel_right₀ w hR'⟩
      simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact ⟨(div_le_iff₀ hR).1 h1, mul_le_of_le_one_left hR.le h2⟩
  · show chartZero ((holes r R hr hrR).boundaryParam 0 ζ) / (R : ℂ) = _
    rw [boundaryParam_zero, hf, Circle.coe_inv]
    push_cast
    ring
  · show chartZero ((holes r R hr hrR).boundaryParam 1 ζ) / (R : ℂ) = _
    rw [boundaryParam_one, hf, mul_div_cancel_left₀ _ hR']

/-- The sector of an open boundary runs from its source brane to its target brane. -/
theorem sector_openBoundary_example :
    (⟨0, 1, fun _ => false, fun _ => true⟩ : OpenClosedBoundary Bool).sector (.inr (0 : Fin 1)) =
      some (false, true) :=
  rfl

/-- Example of disjoint union: two round annuli on two spheres, their circles numbered in this
order, and also in the other order. -/
theorem isDisjointUnion_pair :
    (SewableSurface.ofCapped (surface Λ 1 2 one_pos one_lt_two)).IsDisjointUnion
      (.ofCapped (surface Λ 1 2 one_pos one_lt_two)) (.ofCapped (pair Λ)) pairIndex pairIndex := by
  refine ⟨Sum.inl, Sum.inr, IsOpenEmbedding.inl, IsOpenEmbedding.inr,
    ContMDiff.inl.mdifferentiable one_ne_zero, ContMDiff.inr.mdifferentiable one_ne_zero,
    isCompl_range_inl_range_inr, inl_union_inr_surface, ?_, ?_, ?_, ?_⟩
  · rintro ((c | o) | (c | o)) t -
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      exact BoundaryCoordinates.sum_boundaryParam_castAdd _ _ _ _
    · exact o.elim0
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      exact sum_boundaryParam_natAdd _ _ _ _
    · exact o.elim0
  · rintro ((c | o) | (c | o)) t -
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      exact BoundaryCoordinates.sum_boundaryParam_castAdd _ _ _ _
    · exact o.elim0
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      exact sum_boundaryParam_natAdd _ _ _ _
    · exact o.elim0
  · exact fun x hx => (Set.eq_empty_iff_forall_notMem.1 freeBoundary_eq_empty x hx).elim
  · exact fun x hx => (Set.eq_empty_iff_forall_notMem.1 freeBoundary_eq_empty x hx).elim

/-- A surface that is not a disjoint union: in the pair of annuli no component runs from the
incoming circle of one annulus to the outgoing circle of the other, as a sphere is connected. -/
theorem not_isDisjointUnion_pair_crossed :
    ¬ (SewableSurface.ofCapped (surface Λ 1 2 one_pos one_lt_two)).IsDisjointUnion
      (.ofCapped (surface Λ 1 2 one_pos one_lt_two)) (.ofCapped (pair Λ)) pairIndex
      (pairIndex.trans (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _))) := by
  rintro ⟨j₁, j₂, hj₁, -, -, -, -, -, hin, hout, -, -⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hi := hin (.inl (.inl 0)) 0 h0
  have ho := hout (.inl (.inl 0)) 0 h0
  obtain ⟨x, hx⟩ : ∃ x, (SewableSurface.ofCapped (pair Λ)).inParam (pairIndex (.inl (.inl 0))) 0 =
      Sum.inl x :=
    ⟨_, BoundaryCoordinates.sum_boundaryParam_castAdd _ _ _ _⟩
  obtain ⟨y, hy⟩ : ∃ y, (SewableSurface.ofCapped (pair Λ)).outParam
      (pairIndex.trans (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.refl _)) (.inl (.inl 0))) 0 =
      Sum.inr y :=
    ⟨_, sum_boundaryParam_natAdd _ _ _ _⟩
  have : PreconnectedSpace
      (SewableSurface.ofCapped (surface Λ 1 2 one_pos one_lt_two)).surface.carrier :=
    show PreconnectedSpace (OnePoint ℂ) by infer_instance
  have hsub : range j₁ ⊆ range Sum.inl :=
    (isPreconnected_range hj₁.continuous).subset_isClopen isClopen_range_inl
      ⟨Sum.inl x, ⟨_, hi.symm.trans hx⟩, x, rfl⟩
  obtain ⟨z, hz⟩ := hsub ⟨_, ho.symm.trans hy⟩
  exact Sum.inl_ne_inr hz

end RoundAnnuli

section Strips

open SphereDisc HalfDisc
open scoped ContDiff Manifold ComplexConjugate

/-- The angle of the outgoing end of the strip at time `t`, below the axis. -/
def stripAngle (t : ℝ) : ℝ := 2 * arctan (tan (π / 6 + π / 6 * t) ^ 2)

lemma half_angle_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    π / 6 + π / 6 * t ∈ Ioo 0 (π / 2) := by
  have hpi := pi_pos
  constructor <;> nlinarith [ht.1, ht.2]

lemma cos_half_angle_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < cos (π / 6 + π / 6 * t) :=
  cos_pos_of_mem_Ioo ⟨by linarith [(half_angle_mem ht).1, pi_pos], (half_angle_mem ht).2⟩

lemma tan_half_angle_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < tan (π / 6 + π / 6 * t) :=
  tan_pos_of_pos_of_lt_pi_div_two (half_angle_mem ht).1 (half_angle_mem ht).2

lemma stripAngle_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : stripAngle t ∈ Ioo 0 π := by
  have h1 := arctan_pos.2 (pow_pos (tan_half_angle_pos ht) 2)
  have h2 := arctan_lt_pi_div_two (tan (π / 6 + π / 6 * t) ^ 2)
  constructor <;> simp only [stripAngle] <;> linarith

/-- The angle increases. -/
lemma exists_hasDerivAt_stripAngle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ v > 0, HasDerivAt stripAngle v t := by
  have h1 : HasDerivAt (fun t : ℝ => π / 6 + π / 6 * t) (π / 6) t := by
    simpa using ((hasDerivAt_id t).const_mul (π / 6)).const_add (π / 6)
  have h2 := ((hasDerivAt_tan (cos_half_angle_pos ht).ne').comp t h1).pow 2
  have h3 := h2.arctan.const_mul 2
  refine ⟨_, ?_, h3⟩
  have := cos_half_angle_pos ht
  have := tan_half_angle_pos ht
  have := pi_pos
  simp only [Function.comp_apply, Pi.pow_apply]
  positivity

lemma contDiffOn_stripAngle : ContDiffOn ℝ ∞ stripAngle (Icc 0 1) := by
  intro t ht
  refine ContDiffAt.contDiffWithinAt (contDiffAt_const.mul (contDiff_arctan.contDiffAt.comp t
    (ContDiffAt.pow ?_ 2)))
  exact ContDiffAt.comp (g := tan) (f := fun t : ℝ => π / 6 + π / 6 * t) t
    (contDiffAt_tan.2 (cos_half_angle_pos ht).ne') (by fun_prop)

lemma strictMonoOn_stripAngle : StrictMonoOn stripAngle (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) contDiffOn_stripAngle.continuousOn
    fun t ht => ?_
  obtain ⟨v, hv, h⟩ := exists_hasDerivAt_stripAngle (interior_subset ht)
  rwa [h.deriv]

lemma stripAngle_lt : stripAngle 0 < stripAngle 1 :=
  strictMonoOn_stripAngle ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos

lemma circleArc_in (l t : ℝ) : circleArc 1 1 l t = Circle.exp (l * t) := by
  rw [circleArc, one_mul, one_mul]

lemma circleArc_out (a l t : ℝ) :
    circleArc (Circle.exp (-a)) (-1) l t = Circle.exp (-(a + l * t)) := by
  rw [circleArc, ← Circle.exp_add]
  congr 1
  ring

/-- The object with one open boundary, when there is one brane. -/
abbrev interval : OpenClosedBoundary Unit := ⟨0, 1, fun _ => (), fun _ => ()⟩

/-- The object without boundaries. -/
abbrev nothing : OpenClosedBoundary Unit := ⟨0, 0, fun _ => (), fun _ => ()⟩

/-- The disc with one outgoing open boundary, the arc of length `l` from the angle `-a`. -/
def cap (a l : ℝ) (hl : l ∈ Ioo 0 (2 * π)) : SewableSurface nothing interval :=
  .ofCapped (oneBrane (disc (c := 0) (d := 1) (fun _ => Circle.exp (-a)) (fun _ => l) (fun _ => hl)
    (fun o o' h => absurd ((Equiv.emptySum (Fin 0) (Fin 1)).injective (Subsingleton.elim _ _)) h)
    ⟨Circle.exp (-(a + (l + 2 * π) / 2)), by
      rintro (o | o) t ht
      · exact o.elim0
      · obtain ⟨h1, h2⟩ := hl
        have h3 := mul_nonneg h1.le ht.1
        have h4 := mul_le_of_le_one_right h1.le ht.2
        exact (circleArc_out a l t).trans_ne
          (exp_ne (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩))⟩))

lemma cap_outParam (a l : ℝ) (hl : l ∈ Ioo 0 (2 * π)) (o : Fin 1) (t : ℝ) :
    (cap a l hl).outParam (.inr o) t = ((Circle.exp (-(a + l * t)) : ℂ) : OnePoint ℂ) :=
  (boundaryParam_hole _ _).trans
    (congrArg (fun ζ : Circle => ((ζ : ℂ) : OnePoint ℂ)) (circleArc_out a l t))

/-- The angles of the outgoing boundary of the strip. -/
lemma stripAngle_segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    stripAngle 0 + (stripAngle 1 - stripAngle 0) * t ∈ Icc (stripAngle 0) (stripAngle 1) := by
  have h1 := stripAngle_lt
  constructor <;> nlinarith [ht.1, ht.2]

/-- The two boundaries of the strip are disjoint. -/
lemma strip_disjoint {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) :
    circleArc 1 1 π t ≠ circleArc (Circle.exp (-stripAngle 0)) (-1)
      (stripAngle 1 - stripAngle 0) t' := by
  obtain ⟨h1, h2⟩ := stripAngle_segment ht'
  have h3 := (stripAngle_mem (t := 0) ⟨le_rfl, zero_le_one⟩).1
  have h4 := (stripAngle_mem (t := 1) ⟨zero_le_one, le_rfl⟩).2
  have h5 := mul_nonneg pi_pos.le ht.1
  have h6 := mul_le_of_le_one_right pi_pos.le ht.2
  rw [circleArc_in, circleArc_out]
  exact exp_ne (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- The strip: the disc with the upper half of the circle as incoming boundary and an arc of the
lower half as outgoing boundary, on which it has the angle `-stripAngle t` at time `t`. -/
def strip : SewableSurface interval interval where
  toCappedDBraneSurface := oneBrane (disc (c := 1) (d := 1)
    (Sum.elim (fun _ => 1) fun _ => Circle.exp (-stripAngle 0))
    (Sum.elim (fun _ => π) fun _ => stripAngle 1 - stripAngle 0)
    (by
      have h1 := stripAngle_lt
      have h2 := (stripAngle_mem (t := 0) ⟨le_rfl, zero_le_one⟩).1
      have h3 := (stripAngle_mem (t := 1) ⟨zero_le_one, le_rfl⟩).2
      rintro (o | o)
      · exact ⟨pi_pos, by simp; linarith [pi_pos]⟩
      · exact ⟨by simpa using h1, by simp; linarith [pi_pos]⟩)
    (by
      rintro (o | o) (o' | o') h t ht t' ht'
      · exact absurd (congrArg _ (Subsingleton.elim o o')) h
      · exact strip_disjoint ht ht'
      · exact (strip_disjoint ht' ht).symm
      · exact absurd (congrArg _ (Subsingleton.elim o o')) h)
    ⟨Circle.exp (-(stripAngle 0 / 2)), by
      have h3 := (stripAngle_mem (t := 0) ⟨le_rfl, zero_le_one⟩).1
      have h4 := (stripAngle_mem (t := 0) ⟨le_rfl, zero_le_one⟩).2
      have h4' := (stripAngle_mem (t := 1) ⟨zero_le_one, le_rfl⟩).2
      rintro (o | o) t ht
      · have h5 := mul_nonneg pi_pos.le ht.1
        have h6 := mul_le_of_le_one_right pi_pos.le ht.2
        exact (circleArc_in π t).trans_ne
          (exp_ne (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩))
      · obtain ⟨h1, h2⟩ := stripAngle_segment ht
        exact (circleArc_out _ (stripAngle 1 - stripAngle 0) t).trans_ne
          (exp_ne (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩))⟩)
  time := Sum.elim (fun _ => id) fun _ t =>
    (stripAngle t - stripAngle 0) / (stripAngle 1 - stripAngle 0)
  time_zero := by
    rintro (o | o)
    · rfl
    · simp
  time_one := by
    rintro (o | o)
    · rfl
    · exact div_self (sub_pos.2 stripAngle_lt).ne'
  contDiffOn_time := by
    rintro (o | o)
    · exact contDiffOn_id
    · exact (contDiffOn_stripAngle.sub contDiffOn_const).div_const _
  derivWithin_time_pos := by
    rintro (o | o) t ht
    · simp only [Sum.elim_inl]
      rw [derivWithin_id t _ (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact one_pos
    · obtain ⟨v, hv, h⟩ := exists_hasDerivAt_stripAngle ht
      simp only [Sum.elim_inr]
      rw [((h.sub_const _).div_const _).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact div_pos hv (sub_pos.2 stripAngle_lt)

lemma strip_inParam (o : Fin 1) (t : ℝ) :
    strip.inParam (.inr o) t = ((Circle.exp (π * t) : ℂ) : OnePoint ℂ) :=
  (boundaryParam_hole _ _).trans
    (congrArg (fun ζ : Circle => ((ζ : ℂ) : OnePoint ℂ)) (circleArc_in π t))

lemma strip_outParam (o : Fin 1) (t : ℝ) :
    strip.outParam (.inr o) t = ((Circle.exp (-stripAngle t) : ℂ) : OnePoint ℂ) := by
  refine (boundaryParam_hole _ _).trans
    (congrArg (fun ζ : Circle => ((ζ : ℂ) : OnePoint ℂ)) ((circleArc_out _ _ _).trans ?_))
  have h : stripAngle 1 - stripAngle 0 ≠ 0 := (sub_pos.2 stripAngle_lt).ne'
  change Circle.exp (-(stripAngle 0 + (stripAngle 1 - stripAngle 0) *
    ((stripAngle t - stripAngle 0) / (stripAngle 1 - stripAngle 0)))) = _
  rw [mul_div_cancel₀ _ h, add_sub_cancel]

/-- The lower half of the circle goes to the diameter. -/
lemma im_toHalf_exp_neg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (toHalf (Circle.exp (-(0 + π * t)))).im = 0 := by
  refine (toHalf_spec (Circle.norm_coe _).le).2.2.2 (Circle.norm_coe _) ?_
  rw [zero_add, Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.conj_im, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im]
  exact neg_nonpos.2 (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le ht.1)
    (mul_le_of_le_one_right pi_pos.le ht.2))

/-- There the two maps agree. -/
lemma toHalf_exp_neg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    toHalf (Circle.exp (-(0 + π * t))) = toLower (Circle.exp (π * t)) := by
  have h1 : conj (Circle.exp (π * t) : ℂ) = Circle.exp (-(0 + π * t)) := by
    rw [zero_add, Circle.exp_neg, Circle.coe_inv_eq_conj]
  rw [toLower, h1, Complex.conj_eq_iff_im.2 (im_toHalf_exp_neg ht)]

/-- The outgoing boundary of the strip becomes an arc run through at constant speed. -/
lemma toLower_exp_stripAngle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    toLower (Circle.exp (-stripAngle t)) = Circle.exp (-(π / 3 + π / 3 * t)) := by
  have hθ := half_angle_mem ht
  have h1 := ofHalf_exp (cos_half_angle_pos ht).ne'
  have h2 : conj (Circle.exp (-stripAngle t) : ℂ) =
      ofHalf (Complex.exp ((2 * (π / 6 + π / 6 * t) : ℝ) * Complex.I)) := by
    rw [h1, Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.conj_conj, Circle.coe_exp, stripAngle]
  have h3 : toHalf (ofHalf (Complex.exp ((2 * (π / 6 + π / 6 * t) : ℝ) * Complex.I))) =
      Complex.exp ((2 * (π / 6 + π / 6 * t) : ℝ) * Complex.I) := by
    refine toHalf_ofHalf (Complex.norm_exp_ofReal_mul_I _).le ?_
    rw [Complex.exp_ofReal_mul_I_im]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [toLower, h2, h3, ← Circle.coe_exp, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  congr 3
  ring

lemma pi_mem : π ∈ Ioo 0 (2 * π) := ⟨pi_pos, by linarith [pi_pos]⟩

lemma pi_div_three_mem : π / 3 ∈ Ioo 0 (2 * π) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- The disc with one outgoing end, run through at growing speed. -/
def fastCap : SewableSurface nothing interval where
  toCappedDBraneSurface := (cap 0 π pi_mem).toCappedDBraneSurface
  time _ t := (t + t ^ 2) / 2
  time_zero _ := by norm_num
  time_one _ := by norm_num
  contDiffOn_time _ := by fun_prop
  derivWithin_time_pos _ t ht := by
    have h : HasDerivAt (fun t : ℝ => (t + t ^ 2) / 2) ((1 + 2 * t) / 2) t := by
      simpa using ((hasDerivAt_id t).add (hasDerivAt_pow 2 t)).div_const 2
    rw [h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    linarith [ht.1]

/-- An open boundary need not be run through at constant speed. -/
theorem exists_outParam_ne_arcParam :
    ∃ (S : SewableSurface (⟨0, 0, fun _ => (), fun _ => ()⟩ : OpenClosedBoundary Unit)
      ⟨0, 1, fun _ => (), fun _ => ()⟩) (t : ℝ),
      S.outParam (.inr (0 : Fin 1)) t ≠ S.surface.arcParam (.inr (0 : Fin 1)) t := by
  refine ⟨fastCap, 1 / 2, fun h => ?_⟩
  have h1 : ((Circle.exp (-(0 + π * ((1 / 2 + (1 / 2) ^ 2) / 2))) : ℂ) : OnePoint ℂ) =
      (Circle.exp (-(0 + π * (1 / 2))) : ℂ) :=
    (cap_outParam 0 π pi_mem 0 _).symm.trans (h.trans (cap_outParam 0 π pi_mem 0 _))
  refine exp_ne ?_ ?_ (Circle.ext (OnePoint.coe_injective h1))
  · intro h2
    linarith [pi_pos]
  · exact abs_lt.2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

end Strips

end VertexConformalSegalSanity
