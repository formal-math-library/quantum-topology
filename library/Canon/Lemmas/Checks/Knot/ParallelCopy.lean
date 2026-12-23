/-
The Euler number of a spanning surface by parallel copies of the link inside the surface.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.GordonLitherland.SignatureGlue
import Canon.Lemmas.Knot.SurfaceTangentCone

/-!
# Parallel copies of a link inside a spanning surface

The Euler number of a spanning surface `F` of an oriented link `L` is minus the linking number of
`L` with a parallel copy of `L` that lies inside `F`.  The copy is joined to the link by strips in
the surface, and along these strips it can be moved to the link pushed along any field that points
into the surface.

## Main results

* `Checks.ParallelCopy.isBoundaryEulerNumber_iff`
-/

open Filter Knot Set
open scoped ContDiff Manifold Topology

namespace Checks.ParallelCopy

/-- A smooth family of curves is its first member plus a multiple of a smooth family. -/
theorem exists_eq_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → ℝ → E} (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2) {T : ℝ}
    (hT : ∀ s, Function.Periodic (f s) T) :
    ∃ w : ℝ → ℝ → E, ContDiff ℝ ∞ (fun p : ℝ × ℝ => w p.1 p.2) ∧
      (∀ s, Function.Periodic (w s) T) ∧ (∀ s t, f s t = f 0 t + s • w s t) ∧
      ∀ t, w 0 t = deriv (fun s => f s t) 0 := by
  let d (s t : ℝ) : E := deriv (fun x => f x t) s
  have hp (s t : ℝ) : HasDerivAt (fun x => f x t) (d s t) s := by
    have h : ContDiff ℝ ∞ fun x => f x t := hf.comp (contDiff_id.prodMk contDiff_const)
    exact (h.differentiable (by simp) s).hasDerivAt
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => d p.1 p.2 := by
    have h (p : ℝ × ℝ) : d p.1 p.2 = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) p (1, 0) := by
      have h1 : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact (hp p.1 p.2).unique (HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => f p.1 p.2) p.1
        (hf.differentiable (by simp) p).hasFDerivAt h1)
    simp only [h]
    exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
  refine ⟨fun s t => ∫ r in (0 : ℝ)..1, d (r * s) t,
    contDiff_intervalIntegral_of_contDiff (ψ := fun (p : ℝ × ℝ) r => d (r * p.1) p.2)
      (hd.comp ((contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd)),
    fun s t => ?_, fun s t => ?_, fun t => by simp [d]⟩
  · simp only [d, fun x => hT x t]
  · have hc : Continuous fun r : ℝ => d (r * s) t :=
      hd.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun r : ℝ => f (r * s) t) (f' := fun r => s • d (r * s) t)
      (fun r _ => HasDerivAt.scomp (h := fun r => r * s) r (hp (r * s) t)
        (by simpa using (hasDerivAt_id r).mul_const s))
      ((hc.const_smul s).intervalIntegrable _ _)
    rw [intervalIntegral.integral_smul, one_mul, zero_mul] at h
    rw [h, add_sub_cancel]

variable {n : ℕ}

/-- The closed curves `c j 1` are *parallel copies* of the components of the link `L` inside the
surface `F`: the curves `c j s` with `0 ≤ s ≤ 1` form a strip in `F` that begins along the component
`L j`, which it leaves at once, and meets the link nowhere else. -/
structure IsParallelCopy (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (c : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Prop where
  /-- The strips are smooth. -/
  contDiff (j : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => c j p.1 p.2
  /-- The curves are closed. -/
  periodic (j : Fin n) (s : ℝ) : Function.Periodic (c j s) (2 * Real.pi)
  /-- A strip begins along a component of the link. -/
  zero (j : Fin n) (t : ℝ) : c j 0 t = L j t
  /-- A strip lies in the surface and meets the link nowhere else. -/
  mem (j : Fin n) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (t : ℝ) : c j s t ∈ F \ L.carrier
  /-- A strip leaves the link at once. -/
  deriv_ne (j : Fin n) (t a : ℝ) : deriv (fun s => c j s t) 0 ≠ a • deriv (L j) t

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {c : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A parallel copy links the components of the link as the link pushed a little along the strips
does. -/
theorem IsParallelCopy.eventually_linkingIntegral_eq (hc : IsParallelCopy L F c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, linkingIntegral (L i)
      (fun t => L j t + ε • deriv (fun s => c j s t) 0) = linkingIntegral (L i) (c j 1) := by
  choose w hw hwT hwc hw0 using fun j => exists_eq_add_smul (hc.contDiff j) (hc.periodic j)
  -- near the link the strips leave it
  have hopen : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j t, LinearIndependent ℝ ![deriv (L j) t, w j s t] := by
    refine eventually_all.2 fun j => ?_
    have hcont : Continuous fun p : ℝ × ℝ => ![deriv (L j) p.2, w j p.1 p.2] := by
      refine continuous_pi fun k => ?_
      fin_cases k
      · exact ((L.contDiff j).continuous_deriv (by simp)).comp continuous_snd
      · exact (hw j).continuous
    have h := IsCompact.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun s t => LinearIndependent ℝ ![deriv (L j) t, w j s t])
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)) fun t _ => by
        refine hcont.continuousAt.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
        exact (LinearIndependent.pair_iff' (L.deriv_ne_zero j t)).2
          fun a h => hc.deriv_ne j t a (by rw [← hw0, h])
    filter_upwards [h] with s hs t
    have hp : Function.Periodic (fun t => ![deriv (L j) t, w j s t]) (2 * Real.pi) := fun t => by
      have h1 : deriv (L j) (t + 2 * Real.pi) = deriv (L j) t := by
        rw [← deriv_comp_add_const, funext (L.periodic j)]
      simp only [h1, hwT j s t]
    obtain ⟨t', ht', h⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
    rw [show ![deriv (L j) t, w j s t] = _ from h]
    exact hs t' (Ico_subset_Icc_self ht')
  obtain ⟨δ, hδ, hδw⟩ := Metric.eventually_nhds_iff.1 hopen
  obtain ⟨ε₁, hε₁, hband⟩ := NormalBand.exists_pos_band_family (c := fun _ k => L k)
    (v := fun u k => w k (u * (δ / 2))) Real.two_pi_pos
    (fun k => ((L.contDiff k).comp contDiff_snd).of_le ENat.LEInfty.out)
    (fun k => ((hw k).comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)).of_le
      ENat.LEInfty.out)
    (fun _ => L.periodic) (fun u k => hwT k (u * (δ / 2))) (fun _ _ _ _ _ _ h => L.injective h)
    fun u hu k t => hδw (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hu.1])]
      nlinarith [hu.2]) k t
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ (lt_min (half_pos hδ) one_pos))] with ε hε i j
  obtain ⟨hε0, hε⟩ := hε
  obtain ⟨hε1, hε2, hε3⟩ : ε < ε₁ ∧ ε < δ / 2 ∧ ε < 1 := by simpa using hε
  -- the push-off along the strip is moved to a curve of the strip
  have h₁ := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => L i s)
    (g₂ := fun u t => L j t + ε • w j (Real.smoothTransition u * ε) t)
    (((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
    ((((L.contDiff j).comp contDiff_snd).add (((hw j).comp
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk
        contDiff_snd)).const_smul ε)).of_le ENat.LEInfty.out)
    (fun _ => L.periodic i) (fun u t => by simp only [L.periodic j t, hwT j _ t])
    (fun u s t h => by
      have hu : Real.smoothTransition u * ε / (δ / 2) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (mul_nonneg (hσ u).1 hε0.le) (half_pos hδ).le,
          (div_le_one (half_pos hδ)).2 (by nlinarith [(hσ u).2, (hσ u).1])⟩
      have := ((hband _ hu).1 i j s t 0 ε (by simpa using hε₁.le)
        (by rw [abs_of_pos hε0]; exact hε1.le)
        (by rw [zero_smul, add_zero, div_mul_cancel₀ _ (half_pos hδ).ne']; exact h)).2.1
      exact hε0.ne this) 0 1
  -- the curve runs along the strip to the copy
  have h₂ := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => L i s)
    (g₂ := fun u t => c j (ε + Real.smoothTransition u * (1 - ε)) t)
    (((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
    (((hc.contDiff j).comp ((contDiff_const.add ((Real.smoothTransition.contDiff.comp
      contDiff_fst).mul contDiff_const)).prodMk contDiff_snd)).of_le ENat.LEInfty.out)
    (fun _ => L.periodic i) (fun u => hc.periodic j _)
    (fun u s t h => (hc.mem j (ε + Real.smoothTransition u * (1 - ε))
      ⟨by nlinarith [(hσ u).1], by nlinarith [(hσ u).2]⟩ t).2
        (h ▸ mem_iUnion.2 ⟨i, s, rfl⟩)) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, one_mul, add_zero,
    add_sub_cancel] at h₁ h₂
  simp only [← hw0]
  rw [h₁, ← h₂]
  congr 1
  funext t
  rw [hwc j ε t, hc.zero]

/-- **The Euler number by a parallel copy inside the surface.**  The Euler number of a spanning
surface `F` of the oriented link `L` is minus the linking number of `L` with any parallel copy of
`L` in the interior of `F`. -/
theorem isBoundaryEulerNumber_iff (hF : L.IsSpanningSurface F) (hc : IsParallelCopy L F c)
    {e : ℤ} :
    L.IsBoundaryEulerNumber F e ↔ e = -∑ i, ∑ j, curveLinkingNumber (L i) (c j 1) := by
  have h : L.IsBoundaryEulerNumber F (-∑ i, ∑ j, curveLinkingNumber (L i) (c j 1)) := by
    refine ⟨hF, fun j t => deriv (fun s => c j s t) 0, fun j => ?_,
      fun j t => ⟨?_, hc.deriv_ne j t⟩, ?_⟩
    · obtain ⟨w, hw, hwT, -, hw0⟩ := exists_eq_add_smul (hc.contDiff j) (hc.periodic j)
      simp only [← hw0]
      exact ⟨hw.comp (contDiff_const.prodMk contDiff_id), hwT 0⟩
    · have hd : HasDerivAt (fun s => c j s t) (deriv (fun s => c j s t) 0) 0 := by
        have h : ContDiff ℝ ∞ fun s => c j s t :=
          (hc.contDiff j).comp (contDiff_id.prodMk contDiff_const)
        exact (h.differentiable (by simp) 0).hasDerivAt
      have hm := mem_posTangentConeAt_of_hasDerivWithinAt (s := F) (γ := fun s => c j (min s 1) t)
        (fun s hs => ?_) (hd.congr_of_eventuallyEq ?_).hasDerivWithinAt
      · simpa [hc.zero] using hm
      · rcases hs.eq_or_lt with rfl | hs
        · have hp : L j t ∈ L.carrier := mem_iUnion.2 ⟨j, t, rfl⟩
          rw [min_eq_left zero_le_one, hc.zero]
          exact (hF.2.2.2 _ hp).mem hp
        · exact (hc.mem j _ ⟨lt_min hs one_pos, min_le_right _ _⟩ t).1
      · filter_upwards [Iio_mem_nhds one_pos] with s hs
        rw [min_eq_left (le_of_lt hs)]
    · filter_upwards [hc.eventually_linkingIntegral_eq] with ε h
      simp only [curveLinkingNumber, h]
  obtain ⟨e', -, hu⟩ := GordonLitherland.exists_isBoundaryEulerNumber hF
  exact ⟨fun he => (hu e he).trans (hu _ h).symm, fun he => he ▸ h⟩

end Checks.ParallelCopy
