/-
Primitives on the model domain which vanish on a face.
-/
import Canon.Lemmas.FieldTheoryResults.BV.ModelExact
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Primitives which vanish on a face of the model domain

In the coordinates in which the walls are linear a face is the zero set of a functional on a cone,
and near it the cone retracts linearly to the face, and the face to a point.  If a closed form
vanishes on the vectors along the face then so does, after a correction supported near the face,
a primitive of it.

## Main definitions

* `FieldTheoryResults.BV.IsFaceData`: the functional, the direction across the face and its centre.
* `FieldTheoryResults.BV.rayUnit`: the linear coordinates of a normalised model point.

## Main results

* `FieldTheoryResults.BV.exists_facePrimitive`: the correction in positive degree.
* `FieldTheoryResults.BV.apply_eq_const_on_face`: a primitive of degree zero is constant on the face.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Topology ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

variable {n : ℕ}

/-- The linear coordinates of a model point, its direction normalised. -/
def rayUnit (c : ModelPoint n) : ModelPoint n :=
  rayCone (unitDirection c)

/-- The projection to the kernel of `ℓ` along `k`. -/
def faceProj (ℓ : ModelPoint n →L[ℝ] ℝ) (k : ModelPoint n) :
    ModelPoint n →L[ℝ] ModelPoint n :=
  ContinuousLinearMap.id ℝ (ModelPoint n) - ℓ.smulRight k

/-- A functional cutting a face out of the cone of the linear coordinates, a direction across the
face and a centre of it, such that near the face, at sizes near one, projection and join with the
centre stay off the axis. -/
structure IsFaceData (B : Set (Coord n)) (ℓ : ModelPoint n →L[ℝ] ℝ) (k p : ModelPoint n) :
    Prop where
  apply_dir : ℓ k = 1
  proj_mem : ∀ d ∈ rayConeSet B, faceProj ℓ k d ∈ rayConeSet B
  centre_mem : p ∈ rayConeSet B
  apply_centre : ℓ p = 0
  join_ne : ∀ x ∈ rayConeSet B, ℓ x = 0 → x.2 ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
    (p + s • (x - p)).2 ≠ 0
  collar : ∀ d ∈ rayConeSet B, 3 / 4 < d.1.2 + ‖d.2‖ → ℓ d < 1 / 3 →
    d.2 ≠ 0 ∧ (faceProj ℓ k d).2 ≠ 0

/-- The homotopy from the projection to the face to its centre. -/
def faceShrink (ℓ : ModelPoint n →L[ℝ] ℝ) (k p : ModelPoint n) (y : ModelPoint n × ℝ) :
    ModelPoint n :=
  p + modelTime y.2 • (faceProj ℓ k y.1 - p)

/-- The cone off the axis. -/
def rayConeOff (B : Set (Coord n)) : Set (ModelPoint n) :=
  rayConeSet B ∩ {d | d.2 ≠ 0}

/-- The part of the cone near the face, at sizes near one. -/
def faceCollar (B : Set (Coord n)) (ℓ : ModelPoint n →L[ℝ] ℝ) : Set (ModelPoint n) :=
  rayConeSet B ∩
    ({d | 3 / 4 < d.1.2 + ‖d.2‖ ∧ d.1.2 + ‖d.2‖ < 5 / 4} ∩ {d | ℓ d < 1 / 3})

/-- The part of the cone at sizes near one. -/
def rayBand (B : Set (Coord n)) : Set (ModelPoint n) :=
  rayConeSet B ∩ {d | 3 / 4 < d.1.2 + ‖d.2‖ ∧ d.1.2 + ‖d.2‖ < 5 / 4}

variable {B : Set (Coord n)} {ℓ : ModelPoint n →L[ℝ] ℝ} {k p : ModelPoint n} {ε : ℝ}

/-- The size is continuous. -/
theorem isOpen_sizeBand :
    IsOpen {d : ModelPoint n | 3 / 4 < d.1.2 + ‖d.2‖ ∧ d.1.2 + ‖d.2‖ < 5 / 4} :=
  (isOpen_lt continuous_const (continuous_fst.snd.add continuous_snd.norm)).inter
    (isOpen_lt (continuous_fst.snd.add continuous_snd.norm) continuous_const)

/-- The band is cornered. -/
theorem isCornered_rayBand (hB : Convex ℝ B) (hi : (interior B).Nonempty) :
    IsCornered (rayBand B) :=
  (isCornered_of_convex (convex_rayConeSet hB) (interior_rayConeSet_nonempty hi)).inter_isOpen
    isOpen_sizeBand

/-- The collar is cornered. -/
theorem isCornered_faceCollar (hB : Convex ℝ B) (hi : (interior B).Nonempty) :
    IsCornered (faceCollar B ℓ) :=
  (isCornered_of_convex (convex_rayConeSet hB) (interior_rayConeSet_nonempty hi)).inter_isOpen
    (isOpen_sizeBand.inter (isOpen_lt ℓ.continuous continuous_const))

/-- Derivatives within the band are unique. -/
theorem uniqueDiffOn_rayBand (hB : Convex ℝ B) (hi : (interior B).Nonempty) :
    UniqueDiffOn ℝ (rayBand B) :=
  (uniqueDiffOn_convex (convex_rayConeSet hB) (interior_rayConeSet_nonempty hi)).inter
    isOpen_sizeBand

/-- An open piece of the cone is in the closure of its interior. -/
theorem subset_closure_interior_rayConeSet_inter (hB : Convex ℝ B) (hi : (interior B).Nonempty)
    {O : Set (ModelPoint n)} (hO : IsOpen O) :
    rayConeSet B ∩ O ⊆ closure (interior (rayConeSet B ∩ O)) := by
  intro d hd
  rw [interior_inter, hO.interior_eq, inter_comm]
  exact hO.inter_closure ⟨hd.2, ((convex_rayConeSet hB).closure_interior_eq_closure_of_nonempty_interior
    (interior_rayConeSet_nonempty hi)).symm ▸ subset_closure hd.1⟩

/-- The homotopy is smooth. -/
theorem contDiff_faceShrink : ContDiff ℝ ∞ (faceShrink ℓ k p) :=
  contDiff_const.add ((contDiff_modelTime.comp contDiff_snd).smul
    (((faceProj ℓ k).contDiff.comp contDiff_fst).sub contDiff_const))

/-- The projection has values in the kernel. -/
theorem IsFaceData.apply_faceProj (h : IsFaceData B ℓ k p) (d : ModelPoint n) :
    ℓ (faceProj ℓ k d) = 0 := by
  simp [faceProj, h.apply_dir]

/-- The homotopy has values in the kernel. -/
theorem IsFaceData.apply_faceShrink (h : IsFaceData B ℓ k p) (y : ModelPoint n × ℝ) :
    ℓ (faceShrink ℓ k p y) = 0 := by
  simp [faceShrink, h.apply_faceProj, h.apply_centre]

/-- The homotopy keeps the cone off the axis. -/
theorem IsFaceData.faceShrink_mem (h : IsFaceData B ℓ k p) (hB : Convex ℝ B) {d : ModelPoint n}
    (hd : d ∈ faceCollar B ℓ) (t : ℝ) : faceShrink ℓ k p (d, t) ∈ rayConeOff B :=
  ⟨(convex_rayConeSet hB).add_smul_sub_mem h.centre_mem (h.proj_mem d hd.1)
      (modelTime_mem_Icc t),
    h.join_ne _ (h.proj_mem d hd.1) (h.apply_faceProj d) (h.collar d hd.1 hd.2.1.1 hd.2.2).2 _
      (modelTime_mem_Icc t)⟩

variable {q : ℕ} {α : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ}
  {Γ : ModelPoint n → ModelPoint n [⋀^Fin (q + 1)]→L[ℝ] ℝ}

/-- The pull-back by the homotopy is smooth on the cylinder over the collar. -/
theorem IsFaceData.contDiffOn_pullForm (h : IsFaceData B ℓ k p) (hB : Convex ℝ B)
    (hα : ContDiffOn ℝ ∞ α (rayConeOff B)) :
    ContDiffOn ℝ ∞ (pullForm (faceShrink ℓ k p) α) (faceCollar B ℓ ×ˢ univ) := fun y hy =>
  contDiffWithinAt_pullForm contDiff_faceShrink.contDiffAt
    (hα _ (h.faceShrink_mem hB hy.1 y.2)) fun z hz => h.faceShrink_mem hB hz.1 z.2

/-- The homotopy pushed a little towards an interior point. -/
def facePush (ℓ : ModelPoint n →L[ℝ] ℝ) (k p i₀ : ModelPoint n)
    (y : (ModelPoint n × ℝ) × ℝ) : ModelPoint n :=
  faceShrink ℓ k p y.1 + (y.2 ^ 2 / (1 + y.2 ^ 2)) • (i₀ - faceShrink ℓ k p y.1)

/-- **The pull-back of a primitive by the homotopy to the face is closed** if the form vanishes on
the vectors along the face. -/
theorem IsFaceData.extDeriv_pullForm (h : IsFaceData B ℓ k p) (hB : Convex ℝ B)
    (hi : (interior B).Nonempty) (hα : ContDiffOn ℝ ∞ α (rayConeOff B))
    (hΓ : ContDiffOn ℝ ∞ Γ (rayConeOff B))
    (hd : ∀ d ∈ interior (rayConeOff B), extDeriv α d = Γ d)
    (hΓ0 : ∀ x ∈ rayConeOff B, ℓ x = 0 → ∀ v : Fin (q + 1) → ModelPoint n,
      (∀ i, ℓ (v i) = 0) → Γ x v = 0)
    {d : ModelPoint n} (hdm : d ∈ interior (faceCollar B ℓ)) (t : ℝ) :
    extDeriv (pullForm (faceShrink ℓ k p) α) (d, t) = 0 := by
  obtain ⟨i₀, hi₀⟩ := interior_rayConeSet_nonempty hi
  have hF : ContDiff ℝ ∞ (faceShrink ℓ k p) := contDiff_faceShrink
  set Φ := facePush ℓ k p i₀
  have hΦ : ContDiff ℝ ∞ Φ := by
    have hs : ContDiff ℝ ∞ fun y : (ModelPoint n × ℝ) × ℝ => y.2 ^ 2 / (1 + y.2 ^ 2) :=
      (contDiff_snd.pow 2).div (contDiff_const.add (contDiff_snd.pow 2)) fun y => by positivity
    exact (hF.comp contDiff_fst).add (hs.smul (contDiff_const.sub (hF.comp contDiff_fst)))
  set W : Set ((ModelPoint n × ℝ) × ℝ) :=
    {y | y.1.1 ∈ interior (faceCollar B ℓ) ∧ (Φ y).2 ≠ 0}
  have hW : IsOpen W :=
    (isOpen_interior.preimage continuous_fst.fst).inter
      (isOpen_ne_fun (continuous_snd.comp hΦ.continuous) continuous_const)
  have hμ : ∀ l : ℝ, l ^ 2 / (1 + l ^ 2) ∈ Icc (0 : ℝ) 1 := fun l =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hmap : MapsTo Φ W (rayConeOff B) := fun y hy =>
    ⟨(convex_rayConeSet hB).add_smul_sub_mem
      (h.faceShrink_mem hB (interior_subset hy.1) y.1.2).1 (interior_subset hi₀) (hμ y.2), hy.2⟩
  have hint : ∀ y ∈ W, y.2 ≠ 0 → Φ y ∈ interior (rayConeOff B) := fun y hy hl => by
    rw [rayConeOff, interior_inter,
      (isOpen_ne_fun continuous_snd (continuous_const (y := (0 : Coord n)))).interior_eq]
    refine ⟨(convex_rayConeSet hB).add_smul_sub_mem_interior
      (h.faceShrink_mem hB (interior_subset hy.1) y.1.2).1 hi₀ ⟨?_, (hμ y.2).2⟩, hy.2⟩
    positivity
  have hσ : ContDiffOn ℝ ∞ (pullForm Φ α) W := fun y hy =>
    contDiffWithinAt_pullForm hΦ.contDiffAt (hα _ (hmap hy)) hmap
  have hτ : ContinuousOn (pullForm Φ Γ) W := fun y hy =>
    (contDiffWithinAt_pullForm hΦ.contDiffAt (hΓ _ (hmap hy)) hmap).continuousWithinAt
  have hΦ0 : ∀ y : ModelPoint n × ℝ, Φ (y, 0) = faceShrink ℓ k p y := fun y => by
    simp [Φ, facePush]
  have hy₀ : (((d, t), 0) : (ModelPoint n × ℝ) × ℝ) ∈ W := ⟨hdm, by
    rw [hΦ0]; exact (h.faceShrink_mem hB (interior_subset hdm) t).2⟩
  -- the two sides agree where the push is not zero
  have hpush : extDeriv (pullForm Φ α) ((d, t), 0) = pullForm Φ Γ ((d, t), 0) := by
    have h1 : Tendsto (fun l : ℝ => (((d, t), l) : (ModelPoint n × ℝ) × ℝ)) (𝓝[≠] 0)
        (𝓝 ((d, t), 0)) :=
      ((by fun_prop : Continuous fun l : ℝ => (((d, t), l) : (ModelPoint n × ℝ) × ℝ)).tendsto
        0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique_of_eventuallyEq
      ((((continuousOn_extDeriv hW hσ) _ hy₀).continuousAt (hW.mem_nhds hy₀)).tendsto.comp h1)
      (((hτ _ hy₀).continuousAt (hW.mem_nhds hy₀)).tendsto.comp h1) ?_
    filter_upwards [h1.eventually (hW.mem_nhds hy₀), self_mem_nhdsWithin] with l hl hl0
    have hm := hint ((d, t), l) hl hl0
    show extDeriv (pullForm Φ α) _ = pullForm Φ Γ _
    rw [BVBFV.extDeriv_pullForm hΦ.contDiffAt
      ((hα.differentiableOn (by simp)).differentiableAt (mem_interior_iff_mem_nhds.1 hm))]
    exact pullForm_congr_form Φ (hd _ hm)
  set ι : ModelPoint n × ℝ → (ModelPoint n × ℝ) × ℝ := fun y => (y, 0)
  have hι : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  have hcomp : ∀ {r : ℕ} (H : ModelPoint n → ModelPoint n [⋀^Fin r]→L[ℝ] ℝ) (y),
      pullForm ι (pullForm Φ H) y = pullForm (faceShrink ℓ k p) H y := fun H y =>
    (pullForm_comp H (hΦ.differentiable (by simp) _) (hι.differentiable (by simp) _)).trans
      (pullForm_congr H (Eventually.of_forall hΦ0))
  rw [← show pullForm ι (pullForm Φ α) = pullForm (faceShrink ℓ k p) α from funext (hcomp α),
    BVBFV.extDeriv_pullForm hι.contDiffAt
      ((hσ.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hy₀)),
    pullForm_congr_form ι hpush, hcomp]
  ext v
  refine hΓ0 _ (h.faceShrink_mem hB (interior_subset hdm) t) (h.apply_faceShrink _) _ fun i => ?_
  have he : HasFDerivAt (fun y => ℓ (faceShrink ℓ k p y))
      (ℓ.comp (fderiv ℝ (faceShrink ℓ k p) (d, t))) (d, t) :=
    ℓ.hasFDerivAt.comp (d, t) (hF.differentiable (by simp) _).hasFDerivAt
  rw [show (fun y => ℓ (faceShrink ℓ k p y)) = fun _ => (0 : ℝ) from funext h.apply_faceShrink]
    at he
  have h0 := he.unique (hasFDerivAt_const (0 : ℝ) (d, t))
  exact DFunLike.congr_fun h0 (v i)

/-- **In degree zero the primitive is constant on the face.** -/
theorem IsFaceData.apply_eq_const_on_face (h : IsFaceData B ℓ k p) (hB : Convex ℝ B)
    (hi : (interior B).Nonempty)
    {α : ModelPoint n → ModelPoint n [⋀^Fin 0]→L[ℝ] ℝ}
    {Γ : ModelPoint n → ModelPoint n [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContDiffOn ℝ ∞ α (rayConeOff B)) (hΓ : ContDiffOn ℝ ∞ Γ (rayConeOff B))
    (hd : ∀ d ∈ interior (rayConeOff B), extDeriv α d = Γ d)
    (hΓ0 : ∀ x ∈ rayConeOff B, ℓ x = 0 → ∀ v : Fin 1 → ModelPoint n,
      (∀ i, ℓ (v i) = 0) → Γ x v = 0)
    {x : ModelPoint n} (hx : x ∈ rayBand B) (hx0 : ℓ x = 0) : α x = α p := by
  set D := faceCollar B ℓ
  set σ := pullForm (faceShrink ℓ k p) α with hσdef
  have hσ := h.contDiffOn_pullForm hB hα
  set g : ModelPoint n × ℝ → ℝ := fun y => α (faceShrink ℓ k p y) ![]
  have hgv : ∀ y, g y = σ y ![] := fun y => congrArg (α _) (Subsingleton.elim _ _)
  have hgc : ContinuousOn g (D ×ˢ univ) :=
    ((ContinuousAlternatingMap.apply ℝ (ModelPoint n × ℝ) ℝ ![]).continuous.comp_continuousOn
      hσ.continuousOn).congr fun y _ => hgv y
  have hint : ∀ d ∈ interior D, g (d, 1) = g (d, 0) := fun d hdm => by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun t => g (d, t)) 0 t := fun t => by
      have hσd : DifferentiableAt ℝ σ (d, t) := (hσ.differentiableOn (by simp)).differentiableAt
        (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hdm) univ_mem)
      have h1 : HasDerivAt (fun s : ℝ => ((d, s) : ModelPoint n × ℝ)) (0, 1) t :=
        (hasDerivAt_const t d).prodMk (hasDerivAt_id t)
      have h2 := ((ContinuousAlternatingMap.apply ℝ (ModelPoint n × ℝ) ℝ ![]).hasFDerivAt.comp
        (d, t) hσd.hasFDerivAt).comp_hasDerivAt t h1
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => hgv (d, s))).congr_deriv ?_
      have h0 := DFunLike.congr_fun (h.extDeriv_pullForm hB hi hα hΓ hd hΓ0 hdm t)
        (fun _ => ((0, 1) : ModelPoint n × ℝ))
      simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h0
      simpa [σ, Subsingleton.elim (Fin.removeNth 0 fun _ : Fin 1 =>
        ((0, 1) : ModelPoint n × ℝ)) ![]] using h0
    exact is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
      (fun t => (hderiv t).deriv) 1 0
  have hxD : x ∈ D := ⟨hx.1, hx.2, show ℓ x < 1 / 3 by rw [hx0]; norm_num⟩
  have hcl : D ⊆ closure (interior D) := subset_closure_interior_rayConeSet_inter hB hi
    (isOpen_sizeBand.inter (isOpen_lt ℓ.continuous continuous_const))
  have heq := EqOn.of_subset_closure (f := fun d => g (d, 1)) (g := fun d => g (d, 0)) hint
    (hgc.comp (by fun_prop) fun d hd => ⟨hd, mem_univ _⟩)
    (hgc.comp (by fun_prop) fun d hd => ⟨hd, mem_univ _⟩) interior_subset hcl hxD
  ext v
  rw [Subsingleton.elim v ![]]
  simpa [g, faceShrink, faceProj, modelTime, hx0] using heq

/-- A cut-off, one up to `1 / 6` and zero from `1 / 4`. -/
def faceCutOff (w : ℝ) : ℝ :=
  Real.smoothTransition (3 - 12 * w)

/-- **The correction of a primitive near the face in positive degree**: a closed form on the band
which agrees on the face with the given primitive on the vectors along the face. -/
theorem IsFaceData.exists_facePrimitive (h : IsFaceData B ℓ k p) (hB : Convex ℝ B)
    (hi : (interior B).Nonempty) {q : ℕ}
    {α : ModelPoint n → ModelPoint n [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {Γ : ModelPoint n → ModelPoint n [⋀^Fin (q + 2)]→L[ℝ] ℝ}
    (hα : ContDiffOn ℝ ∞ α (rayConeOff B)) (hΓ : ContDiffOn ℝ ∞ Γ (rayConeOff B))
    (hd : ∀ d ∈ interior (rayConeOff B), extDeriv α d = Γ d)
    (hΓ0 : ∀ x ∈ rayConeOff B, ℓ x = 0 → ∀ v : Fin (q + 2) → ModelPoint n,
      (∀ i, ℓ (v i) = 0) → Γ x v = 0) :
    ∃ D : ModelPoint n → ModelPoint n [⋀^Fin (q + 1)]→L[ℝ] ℝ, ContDiffOn ℝ ∞ D (rayBand B) ∧
      (∀ d ∈ interior (rayBand B), extDeriv D d = 0) ∧
      ∀ x ∈ rayBand B, ℓ x = 0 → ∀ v : Fin (q + 1) → ModelPoint n,
        (∀ i, ℓ (v i) = 0) → D x v = α x v := by
  set π := faceProj ℓ k
  obtain ⟨ζ, hζ, hζd, -⟩ := exists_timePrimitive (isCornered_faceCollar hB hi)
    (h.contDiffOn_pullForm hB hα) fun d hd' t => h.extDeriv_pullForm hB hi hα hΓ hd hΓ0 hd' t
  have hF : ContDiff ℝ ∞ (faceShrink ℓ k p) := contDiff_faceShrink
  have hζπ : ∀ d ∈ interior (faceCollar B ℓ), extDeriv ζ d = pullForm π α d := fun d hd' => by
    rw [hζd d hd', timeSlice_pullForm α (hF.differentiable (by simp) _),
      timeSlice_pullForm α (hF.differentiable (by simp) _),
      pullForm_congr α (f := fun y => faceShrink ℓ k p (y, 0)) (f' := fun _ => p)
        (Eventually.of_forall fun y => by simp [faceShrink, modelTime]),
      pullForm_congr α (f := fun y => faceShrink ℓ k p (y, 1)) (f' := π)
        (Eventually.of_forall fun y => by simp [faceShrink, modelTime, π]),
      show pullForm (fun _ : ModelPoint n => p) α d = 0 by
        ext v
        refine (α p).toMultilinearMap.map_coord_zero 0 ?_
        simp, sub_zero]
  set f : ModelPoint n → ℝ := fun d => faceCutOff (ℓ d)
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul ℓ.contDiff))
  set θ : ModelPoint n → ModelPoint n [⋀^Fin q]→L[ℝ] ℝ := fun d => f d • ζ d
  have hθ : ContDiffOn ℝ ∞ θ (rayBand B) := fun d hd' => by
    by_cases hw : ℓ d < 1 / 3
    · refine (hf.contDiffAt.contDiffWithinAt.smul (hζ d ⟨hd'.1, hd'.2, hw⟩)).mono_of_mem_nhdsWithin
        ?_
      exact mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt ℓ.continuous continuous_const).mem_nhds hw)))
        fun y hy => ⟨hy.1.1, hy.1.2, hy.2⟩
    · refine ((contDiffAt_const (c := (0 : ModelPoint n [⋀^Fin q]→L[ℝ] ℝ))).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt (continuous_const (y := (1 / 4 : ℝ))) ℓ.continuous).mem_nhds
        (show 1 / 4 < ℓ d by push Not at hw; linarith)] with y hy
      have hy' : (1 / 4 : ℝ) < ℓ y := hy
      simp only [θ, f, faceCutOff,
        Real.smoothTransition.zero_of_nonpos (show 3 - 12 * ℓ y ≤ 0 by linarith), zero_smul]
  have hu := uniqueDiffOn_rayBand hB hi
  have hDs : ContDiffOn ℝ ∞ (extDerivWithin θ (rayBand B)) (rayBand B) :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ModelPoint n) ℝ).contDiff.comp_contDiffOn
      (hθ.fderivWithin hu (by simp))
  have hDin : ∀ d ∈ interior (rayBand B), extDerivWithin θ (rayBand B) d = extDeriv θ d :=
    fun d hd' => by
      rw [extDerivWithin, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hd'), ← extDeriv]
  refine ⟨extDerivWithin θ (rayBand B), hDs, fun d hd' => ?_, fun x hx hx0 v hv => ?_⟩
  · rw [Filter.EventuallyEq.extDeriv_eq
      (eventuallyEq_of_mem (isOpen_interior.mem_nhds hd') hDin)]
    exact extDeriv_extDeriv_apply
      ((hθ d (interior_subset hd')).contDiffAt (mem_interior_iff_mem_nhds.1 hd'))
      PuncturedSpaceForms.two_le_top
  · -- near the face the correction is the derivative of the homotopy primitive
    set O : Set (ModelPoint n) :=
      {d | 3 / 4 < d.1.2 + ‖d.2‖ ∧ d.1.2 + ‖d.2‖ < 5 / 4} ∩ {d | ℓ d < 1 / 6}
    have hO : IsOpen O := isOpen_sizeBand.inter (isOpen_lt ℓ.continuous continuous_const)
    set W : Set (ModelPoint n) := rayConeSet B ∩ O
    have hWD : W ⊆ faceCollar B ℓ := fun d hd' =>
      ⟨hd'.1, hd'.2.1, (show ℓ d < 1 / 6 from hd'.2.2).trans (by norm_num)⟩
    have hWb : W ⊆ rayBand B := fun d hd' => ⟨hd'.1, hd'.2.1⟩
    have hπmap : MapsTo π (faceCollar B ℓ) (rayConeOff B) := fun d hd' =>
      ⟨h.proj_mem d hd'.1, (h.collar d hd'.1 hd'.2.1.1 hd'.2.2).2⟩
    have heq : EqOn (extDerivWithin θ (rayBand B)) (pullForm π α) (interior W) := fun d hd' => by
      rw [hDin d (interior_mono hWb hd'), ← hζπ d (interior_mono hWD hd')]
      refine Filter.EventuallyEq.extDeriv_eq ?_
      filter_upwards [isOpen_interior.mem_nhds hd'] with y hy
      have hy' : ℓ y < 1 / 6 := (interior_subset hy).2.2
      simp only [θ, f, faceCutOff,
        Real.smoothTransition.one_of_one_le (show 1 ≤ 3 - 12 * ℓ y by linarith), one_smul]
    have hxW : x ∈ W := ⟨hx.1, hx.2, show ℓ x < 1 / 6 by rw [hx0]; norm_num⟩
    have hπc : ContinuousOn (pullForm π α) W := fun d hd' =>
      (contDiffWithinAt_pullForm π.contDiff.contDiffAt (hα _ (hπmap (hWD hd')))
        fun y hy => hπmap (hWD hy)).continuousWithinAt
    rw [heq.of_subset_closure (hDs.continuousOn.mono hWb) hπc interior_subset
      (subset_closure_interior_rayConeSet_inter hB hi hO) hxW]
    show α (π x) (fderiv ℝ π x ∘ v) = α x v
    rw [show π x = x by simp [π, faceProj, hx0], π.fderiv]
    exact congrArg (α x) (funext fun i => by simp [π, faceProj, hv i])

end FieldTheoryResults.BV
