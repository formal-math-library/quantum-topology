/-
Critical points of the time on a part of a cobordism.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.Part
import Canon.Other.Proofs.Knot.Cobordism.CriticalPoint
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window

/-!
# Critical points of a part

A part of a cobordism is the cobordism during an interval, with the time stretched by an affine
map.  Inside the interval the critical points of the time correspond, the non-degenerate ones
among them too; in a column none is at the ends.

## Main results

* `FloerLinks.EventValues.isCriticalPoint_part_iff`,
  `FloerLinks.EventValues.isNondegenerateCriticalPoint_part_iff`: the correspondence;
* `FloerLinks.EventValues.isWindow_of_isColumn`: a column is a window;
* `FloerLinks.EventValues.exists_isCriticalPoint_part`: **the critical points over a column.**
-/

noncomputable section

open Canon Set Filter Topology
open scoped ContDiff

namespace FloerLinks.EventValues

variable {K₀ K₁ L₀ L₁ : Canon.Link} {P : Canon.LinkCobordism K₀ K₁}
  {T : Canon.LinkCobordism L₀ L₁}

/-- The derivative of a stretching of the time. -/
private def stretch (k : ℝ) : SpaceTime →L[ℝ] SpaceTime :=
  (ContinuousLinearMap.fst ℝ _ ℝ).prod (k • ContinuousLinearMap.snd ℝ _ ℝ)

/-- An affine change of the time has the stretching as its derivative. -/
private theorem hasFDerivAt_retime (α k : ℝ) (q : SpaceTime) :
    HasFDerivAt (fun y : SpaceTime => (y.1, α + k * y.2)) (stretch k) q := by
  refine HasFDerivAt.prodMk hasFDerivAt_fst ?_
  simpa [smul_eq_mul] using (hasFDerivAt_snd.const_mul k).const_add α

/-- A map of one surface into another near a point maps the tangent vectors by its derivative. -/
private theorem apply_mem_tangentSpan {S S' : Set SpaceTime} {f : SpaceTime → SpaceTime}
    {L : SpaceTime →L[ℝ] SpaceTime} {q : SpaceTime} (hf : HasFDerivAt f L q)
    (h : ∀ᶠ y in 𝓝[S] q, f y ∈ S') {v : SpaceTime} (hv : v ∈ tangentSpan S q) :
    L v ∈ tangentSpan S' (f q) := by
  refine (Submodule.span_le (p := (tangentSpan S' (f q)).comap L.toLinearMap)).2
    (fun w hw => ?_) hv
  refine Submodule.subset_span (tangentConeAt_mono (image_subset_iff.2 fun y hy => hy.2)
    ((hf.hasFDerivWithinAt (s := S ∩ {y | f y ∈ S'})).mapsTo_tangent_cone
      (tangentConeAt_mono_nhds ?_ hw)))
  exact nhdsWithin_le_iff.2 (inter_mem self_mem_nhdsWithin h)

/-- An affine change of the time takes critical points to critical points. -/
private theorem isCriticalPoint_retime {α k : ℝ} (hk : k ≠ 0) {x : EuclideanSpace ℝ (Fin 3)}
    {s s' : ℝ} (hs : α + k * s = s') (hs' : -(α / k) + k⁻¹ * s' = s)
    (hmem : ∀ᶠ y in 𝓝[P.carrier] (x, s), ((y.1, α + k * y.2) : SpaceTime) ∈ T.carrier)
    (hrev : ∀ᶠ y in 𝓝[T.carrier] (x, s'), ((y.1, -(α / k) + k⁻¹ * y.2) : SpaceTime) ∈ P.carrier)
    (hq : P.IsCriticalPoint (x, s)) : T.IsCriticalPoint (x, s') := by
  refine ⟨?_, fun v hv => ?_⟩
  · simpa [hs] using hmem.self_of_nhdsWithin hq.1
  · have h := apply_mem_tangentSpan (hasFDerivAt_retime _ _ _) hrev hv
    simp only [hs'] at h
    simpa [stretch, hk] using hq.2 _ h

/-- An affine change of the time takes non-degenerate critical points to such. -/
private theorem isNondegenerateCriticalPoint_retime {α k : ℝ} (hk : k ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} {s s' : ℝ} (hs : α + k * s = s')
    (hs' : -(α / k) + k⁻¹ * s' = s) (ht : s' ∈ Ioo (0 : ℝ) 1)
    (hmem : ∀ᶠ y in 𝓝[P.carrier] (x, s), ((y.1, α + k * y.2) : SpaceTime) ∈ T.carrier)
    (hrev : ∀ᶠ y in 𝓝[T.carrier] (x, s'), ((y.1, -(α / k) + k⁻¹ * y.2) : SpaceTime) ∈ P.carrier)
    (hq : P.IsNondegenerateCriticalPoint (x, s)) :
    T.IsNondegenerateCriticalPoint (x, s') := by
  obtain ⟨hcrit, -, f, hf, hf0, hfi, hfP, hfnd⟩ := hq
  refine ⟨isCriticalPoint_retime hk hs hs' hmem hrev hcrit, ht,
    fun y => ((f y).1, α + k * (f y).2), hf.fst.prodMk (contDiffAt_const.add
      (contDiffAt_const.mul hf.snd)), by simp [hf0, hs], ?_, ?_, ?_⟩
  · show Function.Injective (fderiv ℝ ((fun y : SpaceTime => (y.1, α + k * y.2)) ∘ f) 0)
    rw [((hasFDerivAt_retime α k (f 0)).comp 0 (hf.differentiableAt (by simp)).hasFDerivAt).fderiv,
      ContinuousLinearMap.coe_comp]
    exact Function.Injective.comp (fun u v e => by
      simp [stretch, Prod.ext_iff, hk] at e
      exact Prod.ext e.1 e.2) hfi
  · have h : Tendsto f (𝓝 0) (𝓝[P.carrier] (x, s)) :=
      tendsto_nhdsWithin_iff.2 ⟨hf0 ▸ hf.continuousAt, hfP⟩
    exact h.eventually hmem
  · have h₁ : fderiv ℝ (fun y => α + k * (f y).2) = k • fderiv ℝ fun y => (f y).2 := by
      rw [← fderiv_const_smul_field k]
      exact funext fun y => fderiv_const_add α
    show Function.Injective (fderiv ℝ (fderiv ℝ fun y => α + k * (f y).2) 0)
    rw [h₁, fderiv_const_smul_field (f := fderiv ℝ fun y => (f y).2) k]
    exact fun u v e => hfnd (smul_right_injective _ hk e)

variable {a b : ℝ}

/-- Near a time inside the interval the two changes of time take one surface into the other. -/
private theorem eventually_mem_part (hP : P.IsPart T a b) (hab : a < b)
    {x : EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∀ᶠ y in 𝓝[P.carrier] (x, s), ((y.1, a + (b - a) * y.2) : SpaceTime) ∈ T.carrier) ∧
      ∀ᶠ y in 𝓝[T.carrier] (x, a + (b - a) * s),
        ((y.1, -(a / (b - a)) + (b - a)⁻¹ * y.2) : SpaceTime) ∈ P.carrier := by
  have hk : 0 < b - a := sub_pos.2 hab
  constructor
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (Icc_mem_nhds hs.1 hs.2))] with y hy hyt
    have := (hP.mem_iff hab.ne hyt).1 hy
    rwa [mul_comm] at this
  · have hin : a + (b - a) * s ∈ Ioo a b :=
      ⟨by nlinarith [mul_pos hk hs.1], by nlinarith [mul_pos hk (sub_pos.2 hs.2)]⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (Icc_mem_nhds hin.1 hin.2))] with y hy hyt
    have e : -(a / (b - a)) + (b - a)⁻¹ * y.2 = (y.2 - a) / (b - a) := by field_simp; ring
    have he : a + (y.2 - a) / (b - a) * (b - a) = y.2 := by field_simp; ring
    rw [e, hP.mem_iff hab.ne ⟨div_nonneg (sub_nonneg.2 hyt.1) hk.le,
      (div_le_one hk).2 (sub_le_sub_right hyt.2 _)⟩, he]
    exact hy

variable (hP : P.IsPart T a b) (hab : a < b) {x : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
  (hs : s ∈ Ioo (0 : ℝ) 1)
include hP hab hs

/-- Inside the interval the critical points of a part are those of the cobordism. -/
theorem isCriticalPoint_part_iff :
    P.IsCriticalPoint (x, s) ↔ T.IsCriticalPoint (x, a + s * (b - a)) := by
  have hk : b - a ≠ 0 := (sub_pos.2 hab).ne'
  obtain ⟨h₁, h₂⟩ := eventually_mem_part hP hab (x := x) hs
  rw [mul_comm s]
  refine ⟨isCriticalPoint_retime hk rfl (by field_simp; ring) h₁ h₂, fun h => ?_⟩
  refine isCriticalPoint_retime (inv_ne_zero hk) (by field_simp; ring) ?_ h₂ ?_ h
  · field_simp
  · filter_upwards [h₁] with y hy
    convert hy using 2
    field_simp

/-- Inside the interval the non-degenerate critical points of a part are those of the cobordism. -/
theorem isNondegenerateCriticalPoint_part_iff (hsub : Icc a b ⊆ Icc (0 : ℝ) 1) :
    P.IsNondegenerateCriticalPoint (x, s) ↔
      T.IsNondegenerateCriticalPoint (x, a + s * (b - a)) := by
  have hk : b - a ≠ 0 := (sub_pos.2 hab).ne'
  obtain ⟨h₁, h₂⟩ := eventually_mem_part hP hab (x := x) hs
  rw [mul_comm s]
  have ht : a + (b - a) * s ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h0, -⟩ := hsub (left_mem_Icc.2 hab.le)
    obtain ⟨-, h1⟩ := hsub (right_mem_Icc.2 hab.le)
    exact ⟨by nlinarith [mul_pos (sub_pos.2 hab) hs.1],
      by nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hs.2)]⟩
  refine ⟨isNondegenerateCriticalPoint_retime hk rfl (by field_simp; ring) ht h₁ h₂, fun h => ?_⟩
  refine isNondegenerateCriticalPoint_retime (inv_ne_zero hk) (by field_simp; ring) ?_ hs h₂ ?_ h
  · field_simp
  · filter_upwards [h₁] with y hy
    convert hy using 2
    field_simp

omit hP hab hs
variable {c : ℝ × ℝ} {r : ℝ}

/-- A column is a window. -/
theorem isWindow_of_isColumn (h : T.IsColumn c r a b) : T.IsWindow c r a b where
  radius_pos := h.radius_pos
  lt := h.lt
  subset := h.subset
  regular_start p hp ht _ := (h.generic_start.1 p ⟨hp, ht, trivial⟩).1
  regular_end p hp ht _ := (h.generic_end.1 p ⟨hp, ht, trivial⟩).1
  rim_transverse := h.rim_transverse
  rim_injective := h.rim_injective

/-- The critical points during the interval of a column come from critical points of the part,
strictly inside. -/
theorem exists_isCriticalPoint_part (hP : P.IsPart T a b) (h : T.IsColumn c r a b)
    {p : SpaceTime} (hp : T.IsCriticalPoint p) (hpt : p.2 ∈ Icc a b) :
    ∃ s ∈ Ioo (0 : ℝ) 1, p.2 = a + s * (b - a) ∧ P.IsCriticalPoint (p.1, s) := by
  have hk : 0 < b - a := sub_pos.2 h.lt
  have hne₀ : p.2 ≠ a := fun e => (h.generic_start.1 p ⟨hp.1, e, trivial⟩).1 hp
  have hne₁ : p.2 ≠ b := fun e => (h.generic_end.1 p ⟨hp.1, e, trivial⟩).1 hp
  have hs : (p.2 - a) / (b - a) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 (hpt.1.lt_of_ne' hne₀)) hk,
      (div_lt_one hk).2 (sub_lt_sub_right (hpt.2.lt_of_ne hne₁) _)⟩
  have he : p.2 = a + (p.2 - a) / (b - a) * (b - a) := by field_simp; ring
  refine ⟨_, hs, he, (isCriticalPoint_part_iff hP h.lt hs).2 ?_⟩
  rw [← he]
  exact hp

end FloerLinks.EventValues

end
