/-
Smooth curves in regions of the plane are made of arcs.
-/
import Canon.Lemmas.AnnularIsotopy.CurveVertices
import Canon.Lemmas.AnnularIsotopy.LocalGraph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Order.ProjIcc

/-!
# Smooth curves in the plane are made of arcs

Near a point where its derivative does not vanish, the zeros of a smooth function on the plane form
an arc; on a half plane whose edge the arc crosses they form an arc that begins at the edge.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_isArc_of_equation`: a point of the curve inside the region.
* `ComparisonTheorems.AnnularIsotopy.exists_isEndArc_of_equation`: a point on the edge.
-/

open Set Metric Topology
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

/-- Near a point where its derivative does not vanish, the zeros of a smooth function on the plane
are parametrised by a linear functional that separates the tangent line. -/
theorem exists_localCurve {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℂ} (hp : g p = 0) {L : ℂ →L[ℝ] ℝ}
    (hL : ∀ v, fderiv ℝ g p v = 0 → L v = 0 → v = 0) :
    ∃ (γ : ℝ → ℂ) (U : Set ℂ) (δ : ℝ), 0 < δ ∧ IsOpen U ∧ p ∈ U ∧ ContinuousOn γ (Ioo (-δ) δ) ∧
      γ 0 = p ∧ (∀ s ∈ Ioo (-δ) δ, g (γ s) = 0 ∧ L (γ s) = L p + s) ∧
      ∀ z ∈ U, g z = 0 → γ (L z - L p) = z := by
  let f : ℂ → ℝ × ℝ := fun z => (g z, L z)
  let D : ℂ →L[ℝ] ℝ × ℝ := (fderiv ℝ g p).prod L
  have hDi : Function.Injective (D : ℂ →ₗ[ℝ] ℝ × ℝ) :=
    (injective_iff_map_eq_zero _).2 fun v hv => hL v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  let D' : ℂ ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofInjectiveOfFinrankEq (D : ℂ →ₗ[ℝ] ℝ × ℝ) hDi
    (by simp)).toContinuousLinearEquiv
  have hf : ContDiff ℝ ∞ f := hg.prodMk L.contDiff
  have hfD : HasFDerivAt f (D' : ℂ →L[ℝ] ℝ × ℝ) p := by
    have h1 : HasFDerivAt f D p :=
      ((hg.differentiable (by simp)) p).hasFDerivAt.prodMk L.hasFDerivAt
    convert h1 using 1
    ext v <;> rfl
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hfD (by simp)
  have he : ∀ z, e z = f z := fun z => rfl
  have hfp : f p = (0, L p) := Prod.ext hp rfl
  have htgt : e.target ∈ 𝓝 ((0 : ℝ), L p) :=
    hfp ▸ e.open_target.mem_nhds (hf.contDiffAt.image_mem_toOpenPartialHomeomorph_target hfD _)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 htgt
  have hmem : ∀ s ∈ Ioo (-δ) δ, ((0 : ℝ), L p + s) ∈ e.target := fun s hs => hball (by
    rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left]
    exact max_lt hδ (abs_lt.2 hs))
  refine ⟨fun s => e.symm (0, L p + s), e.source, δ, hδ, e.open_source,
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hfD _, ?_, ?_, ?_, ?_⟩
  · exact e.continuousOn_symm.comp (by fun_prop) hmem
  · beta_reduce
    rw [add_zero, ← hfp, ← he]
    exact e.left_inv (hf.contDiffAt.mem_toOpenPartialHomeomorph_source hfD _)
  · intro s hs
    have h1 := e.right_inv (hmem s hs)
    exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  · intro z hz hgz
    have h1 : e z = (0, L p + (L z - L p)) := Prod.ext hgz (by simp [he, f])
    beta_reduce
    rw [← h1]
    exact e.left_inv hz

/-- A parametrised part of a curve in a space as an arc of the curve. -/
theorem exists_lift_isArc {X : Type*} [TopologicalSpace X] {T : Set X} {γ : ℝ → X} {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hT : MapsTo γ (Icc a b) T) :
    ∃ γ' : ℝ → T, (∀ s ∈ Icc a b, (γ' s : X) = γ s) ∧ ContinuousOn γ' (Icc a b) ∧
      InjOn γ' (Icc a b) := by
  refine ⟨fun s => ⟨γ (projIcc a b hab s), hT (projIcc a b hab s).2⟩, fun s hs => ?_, ?_, ?_⟩
  · simp only [projIcc_of_mem hab hs]
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hc.congr fun s hs => ?_)
    simp only [Function.comp_apply, projIcc_of_mem hab hs]
  · intro s hs t ht e
    have h1 := congrArg Subtype.val e
    simp only [projIcc_of_mem hab hs, projIcc_of_mem hab ht] at h1
    exact hi hs ht h1

/-- The local picture of a curve near a point: the curve is parametrised by a functional. -/
theorem exists_localCurve_of_eventually {A T : Set ℂ} {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℂ}
    (hp : p ∈ T) (hT : ∀ᶠ q in 𝓝 p, q ∈ T ↔ q ∈ A ∧ g q = 0) {L : ℂ →L[ℝ] ℝ}
    (hL : ∀ v, fderiv ℝ g p v = 0 → L v = 0 → v = 0) {N : Set ℂ} (hN : N ∈ 𝓝 p) :
    ∃ (γ : ℝ → ℂ) (W : Set ℂ) (δ : ℝ), 0 < δ ∧ IsOpen W ∧ W ⊆ N ∧ ContinuousOn γ (Icc (-δ) δ) ∧
      γ 0 = p ∧ (∀ s ∈ Icc (-δ) δ, γ s ∈ W ∧ L (γ s) = L p + s ∧ (γ s ∈ T ↔ γ s ∈ A)) ∧
      ∀ z ∈ W, z ∈ T → z ∈ A ∧ γ (L z - L p) = z := by
  obtain ⟨γ, U, δ, hδ, hU, hpU, hγ, hγ0, hγg, hUγ⟩ :=
    exists_localCurve hg (hT.self_of_nhds.1 hp).2 hL
  obtain ⟨W, hWs, hW, hpW⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hN hT)
    (hU.mem_nhds hpU))
  have hγc : ContinuousAt γ 0 := hγ.continuousAt (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
  have h1 : γ ⁻¹' W ∈ 𝓝 (0 : ℝ) := hγc (by rw [hγ0]; exact hW.mem_nhds hpW)
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hrW
  have hm : 0 < min r (δ / 2) := lt_min hr (half_pos hδ)
  have hsub : Icc (-min r (δ / 2)) (min r (δ / 2)) ⊆ Ioo (-δ) δ := fun s hs =>
    ⟨by linarith [hs.1, min_le_right r (δ / 2)], by linarith [hs.2, min_le_right r (δ / 2)]⟩
  refine ⟨γ, W, min r (δ / 2), hm, hW, fun z hz => (hWs hz).1.1, hγ.mono hsub, hγ0,
    fun s hs => ?_, fun z hz hzT => ?_⟩
  · have hsW : γ s ∈ W := hrW ⟨by linarith [hs.1, min_le_left r (δ / 2)],
      hs.2.trans (min_le_left _ _)⟩
    exact ⟨hsW, (hγg s (hsub hs)).2, (hWs hsW).1.2.trans (and_iff_left (hγg s (hsub hs)).1)⟩
  · have h2 := (hWs hz).1.2.1 hzT
    exact ⟨h2.1, hUγ z (hWs hz).2 h2.2⟩

/-- A point of a smooth curve inside the region lies on an arc of the curve. -/
theorem exists_isArc_of_equation {A T : Set ℂ} {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℂ}
    (hg' : fderiv ℝ g p ≠ 0) (hp : p ∈ T) (hT : ∀ᶠ q in 𝓝 p, q ∈ T ↔ q ∈ A ∧ g q = 0)
    (hA : A ∈ 𝓝 p) : ∃ (γ : ℝ → T) (a b s : ℝ), IsArc γ a b ∧ s ∈ Ioo a b ∧ γ s = ⟨p, hp⟩ := by
  obtain ⟨τ, hτ, -, hτs⟩ := exists_forall_eq_smul hg'
  obtain ⟨L, hL⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hτ
  obtain ⟨γ, W, δ, hδ, hW, hWA, hγ, hγ0, hγW, hWγ⟩ := exists_localCurve_of_eventually hg hp hT
    (L := L) (fun v hv hLv => by
      obtain ⟨c, rfl⟩ := hτs v hv
      rw [map_smul, smul_eq_mul] at hLv
      rw [(mul_eq_zero.1 hLv).resolve_right hL, zero_smul]) hA
  have hi : InjOn γ (Icc (-δ) δ) := fun s hs t ht e => by
    have h1 := (hγW s hs).2.1
    have h2 := (hγW t ht).2.1
    rw [e] at h1
    linarith
  obtain ⟨γ', hγ', hc, hi'⟩ := exists_lift_isArc (by linarith) hγ hi
    fun s hs => (hγW s hs).2.2.2 (hWA (hγW s hs).1)
  refine ⟨γ', -δ, δ, 0, ⟨hc, hi', ?_⟩, ⟨by linarith, hδ⟩,
    Subtype.ext ((hγ' 0 ⟨by linarith, hδ.le⟩).trans hγ0)⟩
  have e : γ' '' Ioo (-δ) δ = Subtype.val ⁻¹' (W ∩ {z | L z - L p ∈ Ioo (-δ) δ}) := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := Ioo_subset_Icc_self hs
      rw [mem_preimage, hγ' s hs']
      refine ⟨(hγW s hs').1, ?_⟩
      rw [mem_ofPred_eq, (hγW s hs').2.1, add_sub_cancel_left]
      exact hs
    · rintro ⟨hz, hz'⟩
      exact ⟨L z - L p, hz', Subtype.ext ((hγ' _ (Ioo_subset_Icc_self hz')).trans
        (hWγ z hz z.2).2)⟩
  rw [e]
  exact (hW.inter (isOpen_Ioo.preimage (by fun_prop))).preimage continuous_subtype_val

/-- A point at which a smooth curve ends at the edge of a half plane is the beginning of an arc of
the curve. -/
theorem exists_isEndArc_of_equation {A T : Set ℂ} {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℂ}
    (hp : p ∈ T) (hT : ∀ᶠ q in 𝓝 p, q ∈ T ↔ q ∈ A ∧ g q = 0) {L : ℂ →L[ℝ] ℝ}
    (hL : ∀ v, fderiv ℝ g p v = 0 → L v = 0 → v = 0) (hA : ∀ᶠ q in 𝓝 p, q ∈ A ↔ L p ≤ L q) :
    ∃ (γ : ℝ → T) (a b : ℝ), a < b ∧ IsEndArc γ a b ∧ γ a = ⟨p, hp⟩ := by
  obtain ⟨γ, W, δ, hδ, hW, hWA, hγ, hγ0, hγW, hWγ⟩ :=
    exists_localCurve_of_eventually hg hp hT hL hA
  have hi : InjOn γ (Icc (-δ) δ) := fun s hs t ht e => by
    have h1 := (hγW s hs).2.1
    have h2 := (hγW t ht).2.1
    rw [e] at h1
    linarith
  have hsub : Icc 0 δ ⊆ Icc (-δ) δ := Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨γ', hγ', hc, hi'⟩ := exists_lift_isArc hδ.le (hγ.mono hsub) (hi.mono hsub)
    (T := T) fun s hs => (hγW s (hsub hs)).2.2.2 ((hWA (hγW s (hsub hs)).1).2 (by
      rw [(hγW s (hsub hs)).2.1]
      linarith [hs.1]))
  refine ⟨γ', 0, δ, hδ, ⟨hc, hi', ?_⟩, Subtype.ext ((hγ' 0 ⟨le_rfl, hδ.le⟩).trans hγ0)⟩
  have e : γ' '' Ico 0 δ = Subtype.val ⁻¹' (W ∩ {z | L z - L p ∈ Iio δ}) := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := Ico_subset_Icc_self hs
      rw [mem_preimage, hγ' s hs']
      refine ⟨(hγW s (hsub hs')).1, ?_⟩
      rw [mem_ofPred_eq, (hγW s (hsub hs')).2.1, add_sub_cancel_left]
      exact hs.2
    · rintro ⟨hz, hz'⟩
      have h1 := hWγ z hz z.2
      have h2 : L z - L p ∈ Ico 0 δ := ⟨by linarith [(hWA hz).1 h1.1], hz'⟩
      exact ⟨L z - L p, h2, Subtype.ext ((hγ' _ (Ico_subset_Icc_self h2)).trans h1.2)⟩
  rw [e]
  exact (hW.inter (isOpen_Iio.preimage (by fun_prop))).preimage continuous_subtype_val

end ComparisonTheorems.AnnularIsotopy
