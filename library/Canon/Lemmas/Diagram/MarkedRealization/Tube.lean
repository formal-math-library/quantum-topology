/-
A smooth tubular map around an immersed closed curve of a fibred three-manifold.
-/
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.BandPerturbation
import Canon.Lemmas.Skein.Projections

/-!
# Tubular maps around closed curves

Let `p : M → F` be a fibred map from an oriented three-manifold and `c` an immersed closed curve
of period `T` in the interior of `M`.  This file provides a smooth map `Φ` of three variables,
defined on all of `ℝ × ℝ × ℝ` and of period `T` in the first variable, which along the axis is the
curve, `Φ (s, 0, 0) = c s`, and whose differential at the points of the axis is bijective
(`Skein.Fibred.exists_contMDiff_thickening`): coordinates of `M` around the curve.

It is the thickening `Skein.Fibred.exists_thickening` of a band germ along the curve
(`Skein.CoreFraming.exists_contMDiff_injective_mfderiv_axis`), made smooth everywhere by
composing the two transverse variables with a smooth retraction onto a small interval, and run
with period `T`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **Coordinates around a closed curve.**  An immersed closed curve `c` of period `T` in the
interior of a fibred oriented three-manifold is the axis of a smooth map `Φ : ℝ × ℝ × ℝ → M` of
period `T` in the first variable whose differential is bijective at the points of the axis. -/
theorem exists_contMDiff_thickening [T2Space F] {o : Manifold.Orientation I M} {p : M → F}
    (hE : Module.finrank ℝ E = 3) (hfib : IsFibred o p) {c : ℝ → M} {T : ℝ} (hT : 0 < T)
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hper : ∀ s, c (s + T) = c s)
    (himm : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ) I c s)) (hint : ∀ s, I.IsInteriorPoint (c s)) :
    ∃ Φ : ℝ × ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ ∧
      (∀ s t r, Φ (s + T, t, r) = Φ (s, t, r)) ∧ (∀ s, Φ (s, 0, 0) = c s) ∧
      ∀ s, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ (s, 0, 0)) := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  -- the curve run with period `1`
  set c' : ℝ → M := fun s => c (T * s) with hc'
  have hc'sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ c' :=
    hc.comp (contDiff_const.mul contDiff_id).contMDiff
  have hc'per : ∀ s, c' (s + 1) = c' s := fun s => by
    simp only [hc']
    rw [mul_add, mul_one, hper]
  have hc'imm : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ) I c' s) := by
    intro s
    have hm : HasFDerivAt (fun s : ℝ => T * s) (T • ContinuousLinearMap.id ℝ ℝ) s :=
      (hasFDerivAt_id s).const_mul T
    have hcomp := mfderiv_comp s ((hc.mdifferentiableAt (by simp) :
      MDifferentiableAt 𝓘(ℝ, ℝ) I c (T * s))) hm.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hm.fderiv] at hcomp
    have hcomp' : mfderiv 𝓘(ℝ, ℝ) I c' s =
        (mfderiv 𝓘(ℝ, ℝ) I c (T * s)).comp (T • ContinuousLinearMap.id ℝ ℝ) := hcomp
    rw [hcomp']
    have hinner : Injective (T • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) := fun a b hab => by
      have : T * a = T * b := by simpa using hab
      exact mul_left_cancel₀ hT.ne' this
    exact (himm (T * s)).comp hinner
  have hc'int : ∀ s, I.IsInteriorPoint (c' s) := fun s => hint _
  obtain ⟨g, hg, hgper, hgc, hginj⟩ :=
    CoreFraming.exists_contMDiff_injective_mfderiv_axis hE hc'sm hc'per hc'imm hc'int
  have hgint : ∀ s, I.IsInteriorPoint (g (s, 0)) := fun s => by
    rw [hgc]
    exact hc'int s
  obtain ⟨Φ₀, δ, hδ, hΦsm, hΦper, hΦzero, hΦdet⟩ := exists_thickening hfib hg hgper hginj hgint
  obtain ⟨θ, hθsm, hθlt, hθid⟩ := Skein.exists_contDiff_retract_ball (P := ℝ) hδ
  have hθlt' : ∀ t, |θ t| < δ := fun t => by
    have := hθlt t
    rwa [Real.norm_eq_abs] at this
  have hθ0 : θ 0 = 0 := hθid 0 (by simpa using (by positivity : (0 : ℝ) ≤ δ / 3))
  set κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1 / T, θ x.2.1, θ x.2.2) with hκ
  have hκsm : ContDiff ℝ ∞ κ :=
    (contDiff_fst.div_const T).prodMk
      ((hθsm.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (hθsm.comp (contDiff_snd.comp contDiff_snd)))
  refine ⟨fun x => Φ₀ (κ x), fun x => ?_, fun s t r => ?_, fun s => ?_, fun s => ?_⟩
  · exact (hΦsm (κ x) (hθlt' _) (hθlt' _)).comp x hκsm.contMDiff.contMDiffAt
  · simp only [hκ]
    rw [add_div, div_self hT.ne', hΦper]
  · simp only [hκ, hθ0]
    rw [hΦzero _ 0 (by simpa using hδ), hgc]
    simp only [hc']
    rw [mul_div_cancel₀ _ hT.ne']
  · -- the differential at a point of the axis
    set s' : ℝ := s / T with hs'
    obtain ⟨e, ψ, hch, hsrc⟩ := hfib (c' s') (hc'int s')
    have hr : g (s', 0) ∈ range ψ := by
      rw [hgc]
      exact hch.mem_range _ (hc'int s') hsrc
    have hΦ₀s : Φ₀ (s', 0, 0) = g (s', 0) := hΦzero s' 0 (by simpa using hδ)
    have hr' : Φ₀ (s', 0, 0) ∈ range ψ := by rw [hΦ₀s]; exact hr
    have hΦ₀at : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ₀ (s', 0, 0) :=
      hΦsm (s', 0, 0) (by simpa using hδ) (by simpa using hδ)
    set X : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y => fibreInv ψ (Φ₀ y) with hX
    have hXsm : ContDiffAt ℝ ∞ X (s', 0, 0) :=
      contMDiffAt_iff_contDiffAt.1 ((hch.contMDiffAt_fibreInv hr').comp _ hΦ₀at)
    have hXinj : Injective (fderiv ℝ X (s', 0, 0)) :=
      injective_fderiv_of_tripleDet_ne_zero (hΦdet s' e ψ hch hr).ne'
    -- the linear change of the first variable
    set κL : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
      (T⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      with hκL
    have hκLapp : ∀ x : ℝ × ℝ × ℝ, κL x = (T⁻¹ * x.1, x.2) := fun x => by simp [hκL]
    have hκLinj : Injective κL := by
      intro x y hxy
      rw [hκLapp, hκLapp] at hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hT.ne') h1) h2
    have hκLs : κL (s, 0, 0) = (s', 0, 0) := by
      rw [hκLapp, hs', div_eq_inv_mul]
    -- near the point the map is the fibre chart composed with `X ∘ κL`
    have hnear : (fun x => Φ₀ (κ x)) =ᶠ[𝓝 ((s, 0, 0) : ℝ × ℝ × ℝ)] fun x => ψ (X (κL x)) := by
      have h1 : {x : ℝ × ℝ × ℝ | |x.2.1| < δ / 3 ∧ |x.2.2| < δ / 3} ∈
          𝓝 ((s, 0, 0) : ℝ × ℝ × ℝ) := by
        refine IsOpen.mem_nhds ?_ ?_
        · exact (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd))
            continuous_const).inter (isOpen_lt (continuous_abs.comp
              (continuous_snd.comp continuous_snd)) continuous_const)
        · constructor <;> simpa using (by positivity : (0 : ℝ) < δ / 3)
      have h2 : ∀ᶠ x in 𝓝 ((s, 0, 0) : ℝ × ℝ × ℝ), Φ₀ (κL x) ∈ range ψ := by
        have hcont : ContinuousAt (fun x => Φ₀ (κL x)) ((s, 0, 0) : ℝ × ℝ × ℝ) := by
          refine ContinuousAt.comp (g := Φ₀) ?_ κL.continuous.continuousAt
          rw [hκLs]
          exact hΦ₀at.continuousAt
        refine hcont.preimage_mem_nhds (hch.isOpen_range.mem_nhds ?_)
        rw [hκLs]
        exact hr'
      filter_upwards [h1, h2] with x hx1 hx2
      have hκx : κ x = κL x := by
        rw [hκLapp]
        simp only [hκ]
        rw [hθid x.2.1 (by rw [Real.norm_eq_abs]; exact hx1.1.le),
          hθid x.2.2 (by rw [Real.norm_eq_abs]; exact hx1.2.le), div_eq_inv_mul]
      rw [hκx]
      exact (hch.apply_fibreInv hx2).symm
    have hXκ : HasFDerivAt (fun x => X (κL x)) ((fderiv ℝ X (s', 0, 0)).comp κL)
        ((s, 0, 0) : ℝ × ℝ × ℝ) := by
      have h1 : HasFDerivAt X (fderiv ℝ X (s', 0, 0)) (κL (s, 0, 0)) := by
        rw [hκLs]
        exact (hXsm.differentiableAt (by simp)).hasFDerivAt
      exact h1.comp _ κL.hasFDerivAt
    have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (X (κL (s, 0, 0))) :=
      hch.contMDiff.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp ((s, 0, 0) : ℝ × ℝ × ℝ) hψd
      hXκ.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hXκ.fderiv] at hcomp
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (fun x => Φ₀ (κ x)) (s, 0, 0)) := by
      rw [hnear.mfderiv_eq]
      have hcomp' : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (fun x => ψ (X (κL x))) (s, 0, 0) =
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ (X (κL (s, 0, 0)))).comp
            ((fderiv ℝ X (s', 0, 0)).comp κL) := hcomp
      rw [hcomp']
      exact (injective_mfderiv_of_preservesAt (hch.preserves _)).comp (hXinj.comp hκLinj)
    have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E := by
      rw [hE]
      simp
    set D : ℝ × ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (fun x => Φ₀ (κ x)) (s, 0, 0)
      with hD
    have hDinj : Injective D := hinj
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : ℝ × ℝ × ℝ →ₗ[ℝ] E)) hdim).1 hDinj⟩

end Skein.Fibred
