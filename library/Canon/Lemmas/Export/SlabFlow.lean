/-
Linear fields of given indices on four slabs of `ℝ³`.
-/
import Canon.Lemmas.HeegaardFloer.FourSlabs

/-!
# Linear fields on four slabs

For a family `idx` of four natural numbers, the field that is linear about the centre of each slab
with `idx i` negative directions in the `i`-th one, a function increasing along it, and
trajectories on the axes.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

noncomputable section

namespace Export.SlabFlow

open HeegaardFloer.FourSlabs hiding fieldFun field height contMDiff_field field_eq_zero_iff contMDiff_height height_increases exists_chart isMIntegralCurve_point

variable (idx : Fin 4 → ℕ)

/-- The field, on `ℝ³`. -/
def fieldFun (x : V) : V :=
  diag (idx (slabIndex x)) (x - centre (slabIndex x))

/-- The field on the slabs. -/
def field (q : slabs) : TangentSpace (𝓡 3) q :=
  fieldFun idx q.1

/-- A function increasing along the field. -/
def height (q : slabs) : ℝ :=
  ![-1, -1, 1, 1] (slabIndex q.1) +
    inner ℝ (q.1 - centre (slabIndex q.1)) (fieldFun idx q.1)

/-- The field is smooth. -/
theorem contMDiff_field :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, field idx q⟩ : TangentBundle (𝓡 3) slabs)) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun q : slabs => diag (idx (slabIndex p.1)) (q.1 - centre (slabIndex p.1))) p :=
    (((diag _).contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp
      contMDiff_subtype_val) p
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtype_val.tendsto p).eventually (eventually_slabIndex_eq p),
    (chartAt V p).open_source.mem_nhds (mem_chart_source V p)] with q hq hqs
  have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hqs
  have hb : q ∈ (trivializationAt V (TangentSpace (𝓡 3)) p).baseSet := hqs
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb, h1]
  have hval : mfderiv (𝓡 3) (𝓡 3) (Subtype.val : slabs → V) q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := (hasMFDerivAt_val q).mfderiv
  show (show V from mfderiv (𝓡 3) (𝓡 3) (Subtype.val : slabs → V) q (field idx q)) = _
  rw [hval]
  show fieldFun idx q.1 = _
  rw [fieldFun, hq]

/-- The field vanishes exactly at the four centres. -/
theorem field_eq_zero_iff (q : slabs) : field idx q = 0 ↔ q = centrePoint (slabIndex q.1) := by
  show diag _ (q.1 - centre _) = 0 ↔ _
  constructor
  · intro h
    refine Subtype.ext ?_
    show q.1 = centre _ + 0
    rw [add_zero, ← sub_eq_zero]
    ext j
    have hj := congrArg (fun v : V => v j) h
    simp only [diag_apply] at hj
    split_ifs at hj <;> simp at hj ⊢ <;> linarith
  · intro h
    generalize hi : slabIndex q.1 = i at h
    subst h
    simp [centrePoint, point]

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (height idx) := by
  intro p
  have hc : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q : slabs => ![-1, -1, 1, 1] (slabIndex p.1) +
      inner ℝ (q.1 - centre (slabIndex p.1))
        (diag (idx (slabIndex p.1)) (q.1 - centre (slabIndex p.1)))) p :=
    ((contDiff_const.add (ContDiff.inner ℝ (contDiff_id.sub contDiff_const)
      ((diag _).contDiff.comp (contDiff_id.sub contDiff_const)))).contMDiff.comp
        contMDiff_subtype_val) p
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtype_val.tendsto p).eventually (eventually_slabIndex_eq p)]
    with q hq
  rw [height, fieldFun, hq]

/-- The height increases along the field away from its zeros. -/
theorem height_increases (q : slabs) (hq : field idx q ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (height idx) q (field idx q)) := by
  set L := diag (idx (slabIndex q.1)) with hL
  set c := centre (slabIndex q.1) with hc
  let G : V → ℝ := fun x => ![-1, -1, 1, 1] (slabIndex q.1) + inner ℝ (x - c) (L (x - c))
  have hG : HasFDerivAt G ((fderivInnerCLM ℝ (q.1 - c, L (q.1 - c))).comp
      ((ContinuousLinearMap.id ℝ V).prod L)) q.1 := by
    have h1 : HasFDerivAt (fun x : V => x - c) (ContinuousLinearMap.id ℝ V) q.1 :=
      (hasFDerivAt_id q.1).sub_const c
    exact ((h1.inner ℝ (L.hasFDerivAt.comp q.1 h1)).const_add _)
  have he : height idx =ᶠ[𝓝 q] G ∘ Subtype.val := by
    filter_upwards [(continuous_subtype_val.tendsto q).eventually (eventually_slabIndex_eq q)]
      with x hx
    simp only [height, fieldFun, hx, Function.comp_apply, G, hL, hc]
  rw [(((hG.hasMFDerivAt).comp q (hasMFDerivAt_val q)).congr_of_eventuallyEq he).mfderiv]
  show 0 < inner ℝ (q.1 - c) (L (fieldFun idx q.1)) + inner ℝ (fieldFun idx q.1) (L (q.1 - c))
  have hLL : L (fieldFun idx q.1) = q.1 - c := by
    show L (L (q.1 - c)) = q.1 - c
    ext j
    rw [hL, diag_apply, diag_apply]
    split_ifs <;> ring
  rw [hLL]
  have hn : fieldFun idx q.1 ≠ 0 := hq
  have hn' : q.1 - c ≠ 0 := fun h => hn (show L (q.1 - c) = 0 by rw [h, map_zero])
  have h1 : 0 < inner ℝ (q.1 - c) (q.1 - c) := real_inner_self_pos.2 hn'
  have h2 : 0 ≤ inner ℝ (fieldFun idx q.1) (fieldFun idx q.1) := real_inner_self_nonneg
  exact add_pos_of_pos_of_nonneg h1 h2

/-- The chart centred at a centre, on its slab. -/
theorem exists_chart (i : Fin 4) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ slabs, centrePoint i ∈ e.source ∧
      e (centrePoint i) = 0 ∧ (∀ q ∈ e.source, e q = q.1 - centre i ∧ slabIndex q.1 = i) ∧
      ∀ q ∈ e.source,
        (show V from mfderiv (𝓡 3) (𝓡 3) e q (field idx q)) = diag (idx i) (e q) := by
  have hne : Nonempty slabs := ⟨centrePoint i⟩
  set s : Set slabs := {q | slabIndex q.1 = i} with hs
  set e := ((slabs.openPartialHomeomorphSubtypeCoe hne).trans
    (Homeomorph.addRight (-centre i)).toOpenPartialHomeomorph).restr s with he
  have hso : IsOpen s := isLocallyConstant_slabIndex {i}
  have hsrc : e.source = s := by
    simp [he, hso.interior_eq]
  have hfun : ∀ q : slabs, e q = q.1 + -centre i := fun _ => rfl
  refine ⟨e, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, ?_,
    fun q hq => ⟨(hfun q).trans (sub_eq_add_neg _ _).symm, hsrc.subset hq⟩, ?_⟩
  · exact ((contDiff_id.add contDiff_const).contMDiff.comp
      contMDiff_subtype_val).contMDiffOn.congr fun q _ => hfun q
  · intro x hx
    have hz : ∀ y ∈ e.target, ((e.symm y : slabs) : V) = y + centre i := fun y hy => by
      have h := e.right_inv hy
      rw [hfun] at h
      rw [← eq_sub_iff_add_eq] at h
      rw [h, sub_neg_eq_add]
    rw [contMDiffWithinAt_iff_target]
    refine ⟨e.continuousAt_symm hx |>.continuousWithinAt, ?_⟩
    exact (((contDiff_id.add contDiff_const).contMDiff (x := x)).contMDiffWithinAt).congr hz
      (hz x hx)
  · rw [hsrc]
    exact slabIndex_point i 0 rfl
  · rw [hfun]
    simp [centrePoint, point]
  · intro q hq
    rw [hsrc] at hq
    have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun q : slabs => q.1 + -centre i) q
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
      have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun x : V => x + -centre i) q.1
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :=
        ((hasFDerivAt_id q.1).add_const (-centre i)).hasMFDerivAt
      exact h2.comp q (hasMFDerivAt_val q)
    rw [show (e : slabs → V) = fun q => q.1 + -centre i from funext hfun, h1.mfderiv]
    show fieldFun idx q.1 = _
    rw [fieldFun, show slabIndex q.1 = i from hq]
    show _ = diag (idx i) (q.1 + -centre i)
    rw [← sub_eq_add_neg]

/-- A path on the axis through a centre is a trajectory where the field scales it. -/
theorem isMIntegralCurve_point (i : Fin 4) (ρ : ℝ)
    (hρ : (if (1 : ℕ) < idx i then (-1 : ℝ) else 1) = ρ) :
    IsMIntegralCurve (fun t => point i (Real.exp (ρ * t) • EuclideanSpace.single 1 1)
      (smul_axis_zero _)) (field idx) := by
  intro t
  set γ := fun t => point i (Real.exp (ρ * t) • EuclideanSpace.single 1 1) (smul_axis_zero _)
    with hγ
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := by
    intro s
    rw [contMDiffAt_iff_target]
    refine ⟨(Continuous.subtype_mk (by fun_prop) _).continuousAt, ?_⟩
    exact (ContDiff.contMDiff (𝕜 := ℝ) (f := fun t : ℝ =>
      centre i + Real.exp (ρ * t) • (EuclideanSpace.single 1 1 : V))
      (contDiff_const.add (((contDiff_const.mul contDiff_id).exp).smul contDiff_const))) s
  have hd := ((hc t).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := (hasMFDerivAt_val (γ t)).comp t hd
  have hs : HasDerivAt (fun t : ℝ => centre i + Real.exp (ρ * t) • EuclideanSpace.single 1 1)
      ((ρ * Real.exp (ρ * t)) • EuclideanSpace.single 1 (1 : ℝ)) t := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (ρ * t)) (ρ * Real.exp (ρ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul ρ).exp
    exact (h1.smul_const (EuclideanSpace.single 1 (1 : ℝ) : V)).const_add (centre i)
  have heq := hcomp.mfderiv.symm.trans hs.hasFDerivAt.hasMFDerivAt.mfderiv
  refine hd.congr_mfderiv ?_
  refine (ContinuousLinearMap.id_comp _).symm.trans (heq.trans ?_)
  have hv : field idx (γ t) = (ρ * Real.exp (ρ * t)) • (EuclideanSpace.single 1 (1 : ℝ) : V) := by
    show fieldFun idx (γ t).1 = _
    rw [fieldFun, hγ, slabIndex_point]
    show diag _ (centre i + Real.exp (ρ * t) • EuclideanSpace.single 1 1 - centre i) = _
    rw [add_sub_cancel_left]
    ext j
    rw [diag_apply, ← hρ]
    fin_cases j <;> split_ifs <;> simp
  exact congrArg (fun v : V => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) hv.symm

end Export.SlabFlow

end
