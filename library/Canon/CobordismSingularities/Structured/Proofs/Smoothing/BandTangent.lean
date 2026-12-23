import Canon.CobordismSingularities.Proofs.Excision.Product.NormalUnique
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Banded
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Lift

/-!
# Tangent spaces and normals of banded families

The symmetries of a banded family carry its tangent spaces into each other, so they carry the
projections onto the normals into each other.

## Main results

* `StrataCoords.IsBandedStrata.exists_normalProjField`: the normals, as controlled fields.
* `StrataCoords.IsBandedStrata.tangent_slide`, `StrataCoords.IsBandedStrata.tangent_flip`
-/

open Set Filter HigherBord Canon.Bordism CobordismSingularities.Product
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

namespace StrataCoords

variable (B : StrataCoords E k)

/-- The form of the coordinates is a scalar product. -/
theorem isScalarProduct : IsScalarProduct B.form :=
  ⟨B.form_pos, B.form_symm⟩

/-- A projection applied twice. -/
theorem proj_proj {j i : Fin (k + 1)} (h : j ≤ i) (v : E) :
    B.proj i (B.proj j v) = B.proj i v :=
  DFunLike.congr_fun (B.proj_comp h).1 v

/-- The reflection fixes the coordinates without its radial direction. -/
theorem flip_proj_of_not_le {i : Fin k} {j : Fin (k + 1)} (h : ¬j ≤ i.castSucc) (v : E) :
    B.flip i (B.proj j v) = B.proj j v := by
  rw [B.flip_apply, B.radial_proj, if_neg h, mul_zero, zero_smul, sub_zero]

/-- The square of a radial coordinate is symmetric under the reflections. -/
theorem radial_flip_sq (i i' : Fin k) (v : E) :
    B.radial i (B.flip i' v) ^ 2 = B.radial i v ^ 2 := by
  rw [B.flip_apply, map_sub, map_smul, B.radial_dir, smul_eq_mul]
  split_ifs with h
  · subst h
    ring
  · ring

/-- The moved point in the coordinates of a stratum. -/
theorem proj_slide (j : Fin (k + 1)) (i : Fin k) (a : ℝ) (e : E) :
    B.proj j (B.slide i a e) =
      if j ≤ i.castSucc then B.slide i a (B.proj j e) else B.proj j e := by
  rw [slide, map_add, map_smul, B.proj_dir]
  split_ifs with h
  · rw [slide, B.radial_proj, if_pos h]
  · rw [smul_zero, add_zero]

namespace IsBandedStrata

variable {B} [FiniteDimensional ℝ E] [TopologicalSpace P] {d : Fin (k + 1) → ℕ}
  {S : Fin (k + 1) → Set (E × P)} {D : Set (E × P)} {w : E × P → ℝ}
  (h : B.IsBandedStrata d S D w)
include h

/-- The tangent vectors of a stratum lie in its coordinates. -/
theorem proj_tangent {j : Fin (k + 1)} {q : E × P} {v : E} (hv : v ∈ tangent (S j) q) :
    B.proj j v = v := by
  have hle : Submodule.span ℝ (tangentConeAt ℝ ({0} : Set E) 0) ≤ ⊥ :=
    Submodule.span_le.2 (tangentConeAt_subset_zero fun hacc ↦ by
      obtain ⟨z, ⟨-, hz⟩, hne⟩ := accPt_iff_nhds.1 hacc univ univ_mem
      exact hne hz)
  by_cases hq : q.1 ∈ closure {e | (e, q.2) ∈ S j}
  · have hclosed : IsClosed {e : E | B.proj j e = e} :=
      isClosed_eq (B.proj j).continuous continuous_id
    have hq' : B.proj j q.1 = q.1 :=
      hclosed.closure_subset (closure_mono (fun e he ↦ h.support j (e, q.2) he) hq)
    have hv' := map_mem_span_tangentConeAt (1 - B.proj j) (M := {e | (e, q.2) ∈ S j}) (M' := {0})
      (fun e he ↦ sub_eq_zero.2 (h.support j (e, q.2) he).symm) hv
    rw [show (1 - B.proj j) q.1 = 0 from sub_eq_zero.2 hq'.symm] at hv'
    exact (sub_eq_zero.1 ((Submodule.mem_bot ℝ).1 (hle hv'))).symm
  · have hbot : tangent (S j) q = ⊥ := by
      refine Submodule.span_eq_bot.2 fun w hw ↦ by_contra fun _ ↦ hq ?_
      exact mem_closure_of_nonempty_tangentConeAt ⟨w, hw⟩
    rw [hbot, Submodule.mem_bot] at hv
    rw [hv, map_zero]

/-- Every reflection keeps every stratum. -/
theorem flip_mem_all (i : Fin k) (j : Fin (k + 1)) {q : E × P} (hq : q ∈ S j) :
    (B.flip i q.1, q.2) ∈ S j := by
  by_cases hji : j ≤ i.castSucc
  · exact h.flip_mem i j hji q hq
  · rwa [← h.support j q hq, B.flip_proj_of_not_le hji, h.support j q hq]

/-- The reflections carry tangent vectors into tangent vectors. -/
theorem tangent_flip (i : Fin k) (j : Fin (k + 1)) {q : E × P} {v : E}
    (hv : v ∈ tangent (S j) q) : B.flip i v ∈ tangent (S j) (B.flip i q.1, q.2) :=
  map_mem_span_tangentConeAt (B.flip i) (M := {e | (e, q.2) ∈ S j})
    (M' := {e | (e, q.2) ∈ S j}) (fun _ he ↦ h.flip_mem_all i j he) hv

/-- The reflections carry the projections onto the normals into each other. -/
theorem normalProj_flip {i : Fin k} {j : Fin (k + 1)} {q : E × P}
    {A A' : E →L[ℝ] E} (hA : IsNormalProj B.form (tangent (S j) q) A)
    (hA' : IsNormalProj B.form (tangent (S j) (B.flip i q.1, q.2)) A') (v : E) :
    A' (B.flip i v) = B.flip i (A v) := by
  refine hA.commute hA' B.isScalarProduct (B.form_flip i) (fun t ↦ h.tangent_flip i j)
    (fun u hu ↦ ⟨B.flip i u, ?_, B.flip_flip i u⟩) v
  simpa [B.flip_flip] using h.tangent_flip i j (q := (B.flip i q.1, q.2)) hu

/-- In a band the radial direction is tangent. -/
theorem dir_mem_tangent {i : Fin k} {j : Fin (k + 1)} (hji : j ≤ i.castSucc) {q : E × P}
    (hq : q ∈ S j) (hr : |B.radial i q.1| < w q) : B.dir i ∈ tangent (S j) q := by
  have hd : HasFDerivAt (fun a : ℝ ↦ B.slide i a q.1)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (B.dir i)) (B.radial i q.1) :=
    (((hasFDerivAt_id _).sub_const (B.radial i q.1)).smul_const (B.dir i)).const_add q.1
  set N : Set ℝ := {a | |a| < w q}
  have hN : N ∈ 𝓝 (B.radial i q.1) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hr
  have h1 : (1 : ℝ) ∈ tangentConeAt ℝ N (B.radial i q.1) := by
    rw [← univ_inter N, tangentConeAt_inter_nhds hN, tangentConeAt_univ]
    trivial
  have h2 := hd.hasFDerivWithinAt.mapsTo_tangent_cone h1
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    show B.slide i (B.radial i q.1) q.1 = q.1 by simp [slide]] at h2
  refine Submodule.subset_span (tangentConeAt_mono ?_ h2)
  rintro _ ⟨a, ha, rfl⟩
  exact h.slide_mem i j hji q hq hr a ha

/-- In a band the tangent space is constant along the radial lines. -/
theorem tangent_slide (hw : B.IsWidthOn D w) {i : Fin k} {j : Fin (k + 1)}
    (hji : j ≤ i.castSucc) {q : E × P} (hq : q ∈ S j) (hr : |B.radial i q.1| < w q) {a : ℝ}
    (ha : |a| < w q) :
    tangent (S j) (B.slide i a q.1, q.2) = tangent (S j) q := by
  let L : E →L[ℝ] E := 1 - (B.radial i).smulRight (B.dir i)
  have hL : ∀ v, L v = v - B.radial i v • B.dir i := fun v ↦ rfl
  have key : ∀ x : E × P, x ∈ S j → |B.radial i x.1| < w x → ∀ b, |b| < w x →
      ∀ v ∈ tangent (S j) x, L v ∈ tangent (S j) (B.slide i b x.1, x.2) := by
    intro x hx hxr b hb v hv
    have hs : ∀ e, L e + b • B.dir i = B.slide i b e := fun e ↦ by
      rw [hL, slide, sub_smul]
      abel
    have hwc : ContinuousAt (fun e ↦ w (e, x.2)) x.1 :=
      (hw.smooth.continuousOn.continuousAt (hw.isOpen.mem_nhds (h.dom j x hx))).comp_of_eq
        (continuous_id.prodMk continuous_const).continuousAt rfl
    have hev : ∀ᶠ e in 𝓝 x.1, |B.radial i e| < w (e, x.2) ∧ |b| < w (e, x.2) :=
      (((B.radial i).continuous.abs.continuousAt).eventually_lt hwc hxr).and
        (continuousAt_const.eventually_lt hwc hb)
    have := map_mem_span_tangentConeAt_of_eventually L (b • B.dir i)
      (M' := {e | (e, x.2) ∈ S j})
      (hev.mono fun e he heS ↦ (by
        show (L e + b • B.dir i, x.2) ∈ S j
        rw [hs]
        exact h.slide_mem i j hji (e, x.2) heS he.1 b he.2)) hv
    rwa [hs] at this
  set q' : E × P := (B.slide i a q.1, q.2)
  have hq' : q' ∈ S j := h.slide_mem i j hji q hq hr a ha
  have hwq : w q' = w q := (hw.slide i a q (h.dom j q hq)).2
  have hr' : |B.radial i q'.1| < w q' := by rwa [hwq, B.radial_slide, if_pos rfl]
  have hback : B.slide i (B.radial i q.1) q'.1 = q.1 := by
    show B.slide i _ (B.slide i a q.1) = _
    simp only [slide, map_add, map_smul, B.radial_dir, if_true, smul_eq_mul]
    module
  have hd := h.dir_mem_tangent hji hq hr
  have hd' := h.dir_mem_tangent hji hq' hr'
  refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦ ?_
  · have h1 := key q' hq' hr' (B.radial i q.1) (hwq ▸ hr) v hv
    rw [hback] at h1
    simpa [hL] using (tangent (S j) q).add_mem h1 ((tangent (S j) q).smul_mem (B.radial i v) hd)
  · have h1 := key q hq hr a ha v hv
    simpa [hL] using (tangent (S j) q').add_mem h1
      ((tangent (S j) q').smul_mem (B.radial i v) hd')

end IsBandedStrata

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V] {Γ : Set (V → V)} {d : Fin (k + 1) → ℕ}
  {S : Fin (k + 1) → Set (E × V)} {D : Set (E × V)} {w : E × V → ℝ}

/-- The projections onto the normals of the strata are controlled fields of projections. -/
theorem IsBandedStrata.exists_normalProjField {B : StrataCoords E k}
    (h : B.IsBandedStrata d S D w) (hG : IsSmoothAlong d S D w Γ) :
    ∃ (N : Fin (k + 1) → E × V → E →L[ℝ] E) (W : Fin (k + 1) → Set (E × V)),
      ∀ j, IsProjectionField Γ (S j) (N j) (W j) ∧
        ∀ q ∈ S j, IsNormalProj B.form (tangent (S j) q) (N j q) := by
  choose g W hg hgc hN using fun j ↦ exists_normalField (Γ := Γ)
    (fun ψ hψ ↦ ⟨(hG ψ hψ).1, (hG ψ hψ).2.2 j⟩) B.form_pos (h.submanifold j)
  refine ⟨_, W, fun j ↦ ⟨hN j, fun q hq ↦ ⟨fun v ↦ ?_, fun t ht w ↦ ?_⟩⟩⟩
  · set A := fibreDeriv (g j) (q.1 - g j q, q.2)
    rw [tangent, ← (hN j).ker_eq q hq]
    show A (v - A v) = 0
    rw [map_sub, show A (A v) = A v from DFunLike.congr_fun ((hN j).idem q hq).eq v, sub_self]
  · let a : E × V → E := fun x ↦ t - fibreDeriv (g j) (x.1 - g j x, x.2) t
    have hat : a q = t := by
      have h0 : fibreDeriv (g j) (q.1 - g j q, q.2) t = 0 := by
        rw [tangent, ← (hN j).ker_eq q hq] at ht
        exact ht
      show t - _ = t
      rw [h0, sub_zero]
    have hev : ∀ᶠ e in 𝓝 q.1, B.form (a (e, q.2)) (g j (e, q.2)) = 0 := by
      filter_upwards [((hg j).isOpen.preimage (Continuous.prodMk_left q.2)).mem_nhds
        ((hg j).subset hq)] with e he
      have hy := (hg j).foot_mem (e, q.2) he
      refine (hg j).isNormalAt (e, q.2) he _ ?_
      rw [← (hN j).ker_eq _ hy]
      show fibreDeriv (g j) (e - g j (e, q.2) - g j (e - g j (e, q.2), q.2), q.2) _ = 0
      rw [(hg j).eq_zero _ hy, sub_zero, map_sub, sub_eq_zero]
      have hidem := DFunLike.congr_fun ((hN j).idem _ hy).eq t
      simp only [(hg j).eq_zero _ hy, sub_zero] at hidem
      exact hidem.symm
    have ha : DifferentiableAt ℝ (fun e ↦ a (e, q.2)) q.1 :=
      (differentiableAt_const t).sub
        (((hN j).controlled.smooth.hasFDerivAt ((hN j).subset hq)).differentiableAt.clm_apply
          (differentiableAt_const t))
    have hd := (B.form.hasFDerivAt.comp q.1 ha.hasFDerivAt).clm_apply
      ((hg j).isSmoothAlongFibres.hasFDerivAt ((hg j).subset hq))
    have hzero := (hd.congr_of_eventuallyEq (hev.mono fun e he ↦ he.symm)).unique
      (hasFDerivAt_const (0 : ℝ) q.1)
    have := DFunLike.congr_fun hzero w
    simpa [hat, (hg j).eq_zero q hq] using this

end StrataCoords

end CobordismSingularities.StrataSmoothing
