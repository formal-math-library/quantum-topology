/-
Shrinking the standard handlebody of genus one about a circle.
-/
import Canon.Export.TQFT.StandardStateSpace
import Canon.Lemmas.Export.TQFT.StandardTorusMap
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Shrinking the standard handlebody of genus one

The open handlebody of genus one can be shrunk in itself, by maps that preserve orientation, towards
a circle of radius `5/4` about its hole, so close to it that its image lies in a small tube near the
core of the solid torus that `Export.StandardTorus.toSphere` takes onto the first solid torus of the
3-sphere.

## Main results

* `Export.StandardTorus.shrinkHandlebody`: the family of maps, with
  `Export.StandardTorus.contMDiff_shrinkHandlebody`, `injective_shrinkHandlebody` and
  `preserves_shrinkHandlebody`.
* `Export.StandardTorus.normSq₂_toSphere_shrinkHandlebody`: at the time `1` the image is in the
  tube.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Nearby bijective linear maps differ by an automorphism of positive determinant. -/
private theorem eventually_exists_equiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {G : ℝ → E →L[ℝ] E'} {s : ℝ} (hG : ContinuousAt G s) (hs : Function.Bijective (G s)) :
    ∀ᶠ t in 𝓝 s, Function.Bijective (G t) → ∃ C : E' ≃ₗ[ℝ] E',
      (∀ v, G t v = C (G s v)) ∧ 0 < LinearMap.det (C : E' →ₗ[ℝ] E') := by
  let L : E ≃ₗ[ℝ] E' := LinearEquiv.ofBijective (G s).toLinearMap hs
  let K : E' →L[ℝ] E := LinearMap.toContinuousLinearMap (L.symm : E' →ₗ[ℝ] E)
  have hL : ∀ v, L.symm (G s v) = v := fun v => L.symm_apply_apply v
  have hk : Continuous fun A : E →L[ℝ] E' => (A.comp K).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_id.clm_comp continuous_const)
  have hc : Filter.Tendsto (fun t => ((G t).comp K).det) (𝓝 s) (𝓝 ((G s).comp K).det) :=
    (hk.tendsto (G s)).comp hG
  have h1 : ((G s).comp K).det = 1 := by
    have e : (G s).comp K = ContinuousLinearMap.id ℝ E' :=
      ContinuousLinearMap.ext fun v => L.apply_symm_apply v
    rw [e]
    exact LinearMap.det_id
  rw [h1] at hc
  filter_upwards [hc.eventually (lt_mem_nhds one_pos)] with t ht hb
  refine ⟨L.symm.trans (LinearEquiv.ofBijective (G t).toLinearMap hb), fun v => ?_, ?_⟩
  · exact congrArg (fun w => G t w) (hL v).symm
  · have e : ((L.symm.trans (LinearEquiv.ofBijective (G t).toLinearMap hb) : E' ≃ₗ[ℝ] E') :
        E' →ₗ[ℝ] E') = ((G t).comp K).toLinearMap := LinearMap.ext fun _ => rfl
    rw [e]
    exact ht

/-- For a jointly `C¹` family of maps whose differentials at a fixed point are bijective, preserving
orientation there is locally constant in the parameter. -/
private theorem preservesAt_eventually_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f t₀) x₀) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → E →L[ℝ] E', G = inTangentCoordinates I I' (fun _ : ℝ => x₀)
      (fun t => f t x₀) (fun t => mfderiv I I' (f t) x₀) t₀ := ⟨_, rfl⟩
  have hD : ContinuousAt G t₀ := by
    rw [hG]
    exact (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const
      le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : G t₀ = mfderiv I I' (f t₀) x₀ := by
    rw [hG]
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have hb₀ : Function.Bijective (G t₀) := by
    rw [hD₀]
    exact hbij t₀
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [eventually_exists_equiv hD hb₀, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v : E, G t v = B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : G t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) := by
      rw [hG]
      exact congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  have hbt : Function.Bijective (G t) := by
    have e : ⇑(G t) = fun v : E => B' (mfderiv I I' (f t) x₀ v) := funext hDx
    rw [e]
    exact B'.bijective.comp (hbij t)
  obtain ⟨C, hC, hdet⟩ := ht3 hbt
  rw [hD₀] at hC
  have hCo : _root_.Orientation.map _ C (o'.toFun (f t₀ x₀)) = o'.toFun (f t₀ x₀) :=
    (_root_.Orientation.map_eq_iff_det_pos _ C (by simp)).2 hdet
  have hCs : _root_.Orientation.map _ C.symm (o'.toFun (f t₀ x₀)) = o'.toFun (f t₀ x₀) := by
    rw [← _root_.Orientation.map_symm]
    exact (Equiv.symm_apply_eq (_root_.Orientation.map _ C)).2 hCo.symm
  have hBs : _root_.Orientation.map _ B'.symm (o'.toFun (f t₀ x₀)) = o'.toFun (f t x₀) := by
    rw [← _root_.Orientation.map_symm, Equiv.symm_apply_eq]
    exact hB'o.symm
  have hC' : ∀ v : E, C.symm (G t v) = mfderiv I I' (f t₀) x₀ v := fun v => by
    rw [hC v]
    exact C.symm_apply_apply _
  have hDx' : ∀ v : E, B'.symm (G t v) = mfderiv I I' (f t) x₀ v := fun v => by
    rw [hDx v]
    exact B'.symm_apply_apply _
  constructor
  · intro h
    have hK : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀)) (G t) :=
      CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'.symm
        (by rw [_root_.Orientation.map_refl]; rfl) hBs h (fun v => (hDx' v).symm)
    exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) C
      (by rw [_root_.Orientation.map_refl]; rfl) hCo hK (fun v => hC v)
  · intro h
    have hK : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀)) (G t) :=
      CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) C.symm
        (by rw [_root_.Orientation.map_refl]; rfl) hCs h (fun v => (hC' v).symm)
    exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
      (by rw [_root_.Orientation.map_refl]; rfl) hB'o hK (fun v => hDx v)

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem preservesAt_of_family [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {o : Orientation I M} {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have key : ∀ s, ∀ᶠ t in 𝓝 s, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f s) x₀) :=
    fun s => preservesAt_eventually_iff (hf s) hbij
  have hc : IsClopen {t | o.PreservesAt o' (f t) x₀} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_),
      isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
    · filter_upwards [key s] with t ht using fun h => hs (ht.1 h)
    · filter_upwards [key s] with t ht using ht.2 hs
  exact Set.eq_univ_iff_forall.1 (hc.eq_univ ⟨t₀, h₀⟩) t

end Manifold

namespace Export.StandardTorus

open WRT.Clifford (normSq₁ normSq₂)

/-- The distance of a point of space from the axis of the hole. -/
def radius (p : EuclideanSpace ℝ (Fin 3)) : ℝ := √((p 0 - 3) ^ 2 + p 1 ^ 2)

/-- Scaling about the circle of radius `5/4` at height `251/500`, by the factor `c`. -/
def shrink (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 + (5 / 4 * (1 - c) / radius p + c) * (p 0 - 3), (5 / 4 * (1 - c) / radius p + c) * p 1,
    251 / 500 + c * (p 2 - 251 / 500)]

/-- The distance of the image from the axis. -/
theorem radius_shrink {c : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < radius p)
    (hc : 0 ≤ 5 / 4 * (1 - c) + c * radius p) :
    radius (shrink c p) = 5 / 4 * (1 - c) + c * radius p := by
  have h2 : radius p ^ 2 = (p 0 - 3) ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hf : (5 / 4 * (1 - c) / radius p + c) * radius p = 5 / 4 * (1 - c) + c * radius p := by
    field_simp
  rw [← hf] at hc ⊢
  rw [radius, Real.sqrt_eq_iff_mul_self_eq (by positivity) hc]
  simp [shrink]
  linear_combination -(5 / 4 * (1 - c) / radius p + c) ^ 2 * h2

/-- Scaling by the inverse factor is inverse. -/
theorem shrink_inv_shrink {c : ℝ} (hc : c ≠ 0) {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < radius p)
    (hcp : 0 < 5 / 4 * (1 - c) + c * radius p) : shrink c⁻¹ (shrink c p) = p := by
  have hr := radius_shrink hp hcp.le
  have hf : (5 / 4 * (1 - c⁻¹) / radius (shrink c p) + c⁻¹) *
      (5 / 4 * (1 - c) / radius p + c) = 1 := by
    have e : 5 / 4 * (1 - c) / radius p + c = radius (shrink c p) / radius p := by
      rw [hr]
      field_simp
    have h0 : 0 < radius (shrink c p) := hr ▸ hcp
    have h1 : 5 / 4 * (1 - c⁻¹) + c⁻¹ * radius (shrink c p) = radius p := by
      rw [hr]
      field_simp
      ring
    have h2 : (5 / 4 * (1 - c⁻¹) / radius (shrink c p) + c⁻¹) *
        (radius (shrink c p) / radius p) =
          (5 / 4 * (1 - c⁻¹) + c⁻¹ * radius (shrink c p)) / radius p := by
      field_simp
    rw [e, h2, h1, div_self hp.ne']
  ext i
  fin_cases i
  · show 3 + (5 / 4 * (1 - c⁻¹) / radius (shrink c p) + c⁻¹) *
      (3 + (5 / 4 * (1 - c) / radius p + c) * (p 0 - 3) - 3) = p 0
    linear_combination (p 0 - 3) * hf
  · show (5 / 4 * (1 - c⁻¹) / radius (shrink c p) + c⁻¹) *
      ((5 / 4 * (1 - c) / radius p + c) * p 1) = p 1
    linear_combination p 1 * hf
  · show 251 / 500 + c⁻¹ * (251 / 500 + c * (p 2 - 251 / 500) - 251 / 500) = p 2
    field_simp
    ring

/-- Scaling by one is the identity. -/
theorem shrink_one (p : EuclideanSpace ℝ (Fin 3)) : shrink 1 p = p := by
  ext i
  fin_cases i <;> simp [shrink]

/-- Off the axis scaling is smooth. -/
theorem contDiffAt_shrink {q : ℝ × EuclideanSpace ℝ (Fin 3)} (hq : 0 < radius q.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => shrink q.1 q.2) q := by
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i) q :=
    fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.1) q := contDiffAt_fst
  have hr : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => radius q.2) q :=
    ((((hc 0).sub contDiffAt_const).pow 2).add ((hc 1).pow 2)).sqrt (Real.sqrt_pos.1 hq).ne'
  have hf := ((contDiffAt_const (c := (5 / 4 : ℝ)).mul (contDiffAt_const (c := (1 : ℝ)).sub h1)).div
    hr hq.ne').add h1
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiffAt_const.add (hf.mul ((hc 0).sub contDiffAt_const))
  · exact hf.mul (hc 1)
  · exact contDiffAt_const.add (h1.mul ((hc 2).sub contDiffAt_const))

/-- Points of the handlebody are off the axis. -/
theorem one_lt_radius {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardHandlebodies [1]) :
    1 < radius p := by
  rw [radius, Real.lt_sqrt zero_le_one, one_pow]
  exact ((mem_handlebody_iff p).1 hp).2.2

/-- Scaling by a factor at most one carries the handlebody into itself. -/
theorem shrink_mem {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardHandlebodies [1]) : shrink c p ∈ standardHandlebodies [1] := by
  have hr := one_lt_radius hp
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := (mem_handlebody_iff p).1 hp
  have hr' := radius_shrink (c := c) (p := p) (by linarith) (by nlinarith)
  have h4 : 1 < radius (shrink c p) := by rw [hr']; nlinarith
  refine (mem_handlebody_iff _).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show 0 < 251 / 500 + c * (p 2 - 251 / 500)
    nlinarith
  · show 251 / 500 + c * (p 2 - 251 / 500) < 1
    nlinarith
  · set r := radius p
    have h2 : r ^ 2 = (p 0 - 3) ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
    obtain ⟨x, hx⟩ : ∃ x, x = (p 0 - 3) / r := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = p 1 / r := ⟨_, rfl⟩
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      rw [hx, hy, div_pow, div_pow, ← add_div, ← h2, div_self (by positivity)]
    have e0 : shrink c p 0 = (1 - c) * (3 + 5 / 4 * x) + c * p 0 := by
      show 3 + (5 / 4 * (1 - c) / r + c) * (p 0 - 3) = _
      rw [hx]
      ring
    have e1 : shrink c p 1 = (1 - c) * (5 / 4 * y) + c * p 1 := by
      show (5 / 4 * (1 - c) / r + c) * p 1 = _
      rw [hy]
      ring
    rw [e0, e1]
    have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
    have ha : (3 + 5 / 4 * x) ^ 2 + (5 / 4 * y) ^ 2 < 25 := by nlinarith
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 hc1), mul_nonneg (mul_nonneg hc.le (sub_nonneg.2 hc1))
      (add_nonneg (sq_nonneg (3 + 5 / 4 * x - p 0)) (sq_nonneg (5 / 4 * y - p 1))),
      mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 ha.le), mul_pos hc (sub_pos.2 h3)]
  · rwa [radius, Real.lt_sqrt zero_le_one, one_pow] at h4

/-- The factor of the family at the time `u`. -/
def factor (u : ℝ) : ℝ := (1 + 624 * u ^ 2)⁻¹

/-- The factors are positive and at most one. -/
theorem factor_mem (u : ℝ) : 0 < factor u ∧ factor u ≤ 1 :=
  ⟨by unfold factor; positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])⟩

/-- The handlebody shrunk in itself. -/
def shrinkHandlebody (u : ℝ) (p : standardHandlebodies [1]) : standardHandlebodies [1] :=
  ⟨shrink (factor u) p, shrink_mem (factor_mem u).1 (factor_mem u).2 p.2⟩

/-- At the time `0` nothing has moved. -/
theorem shrinkHandlebody_zero : shrinkHandlebody 0 = id := by
  funext p
  refine Subtype.ext ?_
  show shrink (factor 0) p = p
  rw [factor, zero_pow two_ne_zero, mul_zero, add_zero, inv_one, shrink_one]

/-- The family is smooth. -/
theorem contMDiff_shrinkHandlebody : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun q : ℝ × standardHandlebodies [1] => shrinkHandlebody q.1 q.2 := by
  rw [Manifold.contMDiff_opens_iff]
  intro q
  have hf : ContDiff ℝ ∞ factor := by
    unfold factor
    exact (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).inv fun u => by positivity
  have h := contDiffAt_shrink (q := (factor q.1, (q.2 : EuclideanSpace ℝ (Fin 3))))
    (zero_lt_one.trans (one_lt_radius q.2.2))
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : ℝ × standardHandlebodies [1] => (factor q.1, (q.2 : EuclideanSpace ℝ (Fin 3)))) q :=
    ContMDiffAt.prodMk_space (hf.contMDiff.comp contMDiff_fst).contMDiffAt
      (contMDiff_subtype_val.comp contMDiff_snd).contMDiffAt
  exact ContMDiffAt.comp q
    (g := fun r : ℝ × EuclideanSpace ℝ (Fin 3) => shrink r.1 r.2) h.contMDiffAt h2

/-- Each map of the family is smooth. -/
theorem contMDiff_shrinkHandlebody_apply (u : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (shrinkHandlebody u) := by
  have h := contMDiff_shrinkHandlebody.comp (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 3)
    (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : standardHandlebodies [1] => (u, p))
  exact h

/-- Each map of the family has a left inverse off the axis. -/
theorem shrink_shrinkHandlebody (u : ℝ) (p : standardHandlebodies [1]) :
    shrink (factor u)⁻¹ (shrinkHandlebody u p) = p := by
  have h := one_lt_radius p.2
  obtain ⟨h0, h1⟩ := factor_mem u
  exact shrink_inv_shrink h0.ne' (by linarith) (by nlinarith)

/-- Each map of the family is injective. -/
theorem injective_shrinkHandlebody (u : ℝ) : Function.Injective (shrinkHandlebody u) :=
  fun p p' h => Subtype.ext (by
    rw [← shrink_shrinkHandlebody u p, h, shrink_shrinkHandlebody u])

/-- Each map of the family preserves orientation. -/
theorem preserves_shrinkHandlebody (u : ℝ) :
    (standardHandlebodiesOrientation [1]).Preserves (standardHandlebodiesOrientation [1])
      (shrinkHandlebody u) := by
  intro p
  have hd : ∀ t, MDifferentiableAt (𝓡 3) (𝓡 3) (shrinkHandlebody t) p := fun t =>
    (contMDiff_shrinkHandlebody_apply t).mdifferentiable (by simp) p
  refine Manifold.preservesAt_of_family (f := shrinkHandlebody) (t₀ := 0)
    (fun t => (contMDiff_shrinkHandlebody.of_le (by simp)).contMDiffAt) (fun t => ?_) ?_ u
  · have h := one_lt_radius (shrinkHandlebody t p).2
    have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (shrink (factor t)⁻¹) (shrinkHandlebody t p) :=
      (((contDiffAt_shrink (q := ((factor t)⁻¹, (shrinkHandlebody t p : EuclideanSpace ℝ (Fin 3))))
        (zero_lt_one.trans h)).comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
          (by simp)).mdifferentiableAt
    have hv : MDifferentiableAt (𝓡 3) (𝓡 3)
        (Subtype.val : standardHandlebodies [1] → EuclideanSpace ℝ (Fin 3))
        (shrinkHandlebody t p) :=
      contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _
    have e : (shrink (factor t)⁻¹ ∘ Subtype.val) ∘ shrinkHandlebody t = Subtype.val :=
      funext fun p => shrink_shrinkHandlebody t p
    have e' := mfderiv_comp p (hs.comp _ hv) (hd t)
    rw [e, Manifold.mfderiv_opens_subtype_val] at e'
    have hb : ∀ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), Function.Injective A →
        Function.Bijective A := fun A h =>
      ⟨h, LinearMap.injective_iff_surjective.1 (show Function.Injective A.toLinearMap from h)⟩
    refine hb _ (Function.LeftInverse.injective (g := mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (shrink (factor t)⁻¹ ∘ Subtype.val) (shrinkHandlebody t p)) fun v => ?_)
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
      e').symm
  · rw [shrinkHandlebody_zero]
    exact Manifold.Orientation.preservesAt_id _ _

/-- At the time `1` the shrunk handlebody is near the core of the solid torus over the first one of
the 3-sphere, and off the core. -/
theorem normSq₂_toSphere_shrinkHandlebody {e : ℝ} (he : e ^ 2 = 1) (p : standardHandlebodies [1]) :
    0 < normSq₂ (toSphere e (shrinkHandlebody 1 p) : EuclideanSpace ℝ (Fin 4)) ∧
      260 * normSq₂ (toSphere e (shrinkHandlebody 1 p) : EuclideanSpace ℝ (Fin 4)) ≤
        normSq₁ (toSphere e (shrinkHandlebody 1 p) : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨c, hc, e1, e2⟩ := normSq_toSphere he (shrinkHandlebody 1 p)
  have hf : factor 1 = 1 / 625 := by norm_num [factor]
  obtain ⟨⟨hz0, hz1⟩, h3, -⟩ := (mem_handlebody_iff _).1 p.2
  have h := one_lt_radius p.2
  have h8 : radius p < 8 := by
    rw [radius, Real.sqrt_lt' (by norm_num)]
    nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 1)]
  have e3 : ((shrinkHandlebody 1 p : EuclideanSpace ℝ (Fin 3)) 0 - 3) ^ 2 +
      (shrinkHandlebody 1 p : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 =
        (5 / 4 + 1 / 625 * (radius p - 5 / 4)) ^ 2 := by
    have hsq : radius (shrinkHandlebody 1 p) ^ 2 = _ := Real.sq_sqrt (by positivity)
    rw [← hsq, ← hf]
    refine congrArg (· ^ 2) ((radius_shrink (by linarith) ?_).trans ?_)
    · rw [hf]
      linarith
    · ring
  have e4 : (shrinkHandlebody 1 p : EuclideanSpace ℝ (Fin 3)) 2 =
      251 / 500 + 1 / 625 * ((p : EuclideanSpace ℝ (Fin 3)) 2 - 251 / 500) := by
    rw [← hf]
    rfl
  rw [e1, e2, e3, e4]
  obtain ⟨y, hy⟩ : ∃ y, y = 4 * (251 / 500 +
    1 / 625 * ((p : EuclideanSpace ℝ (Fin 3)) 2 - 251 / 500) - 1 / 2) := ⟨_, rfl⟩
  rw [← hy]
  have h5 : 0 < y := by linarith
  have h6 : y < 1 / 80 := by linarith
  refine ⟨by positivity, ?_⟩
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have hQ1 : 39 / 25 < (5 / 4 + 1 / 625 * (radius p - 5 / 4)) ^ 2 := by nlinarith
  have hQ2 : (5 / 4 + 1 / 625 * (radius p - 5 / 4)) ^ 2 < 159 / 100 := by nlinarith
  generalize (5 / 4 + 1 / 625 * (radius p - 5 / 4)) ^ 2 = Q at hQ1 hQ2
  have h7 : (2 * Q - 25 / 8) ^ 2 < 1 / 300 := by nlinarith
  nlinarith

end Export.StandardTorus

end
