/-
A chart along a disc with a constant crossing added.
-/
import Canon.Lemmas.FloerAnalysis.Stab.GlueDisk
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularSections
import Canon.Lemmas.FloerAnalysis.Stab.SplitChart
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Charts along a glued disc

A chart family along a disc in `Sym^d(S)` and a coordinate at a new crossing `c` in which the two
new curves are the axes give a chart family along the glued disc: the added entry is turned by
`exp (i π (1 - s) / 2)`, so that on both edges the new curves are the real line.  In it the
coefficients of a split path are those of the old path and, in the added entry, `i` and
`- i π / 2`.

## Main results

* `FloerAnalysis.Stab.IsCrossingCoord`: the coordinate at the crossing.
* `FloerAnalysis.Stab.isDiscChart_glueChart`: the chart family.
* `FloerAnalysis.Stab.glueChart_coefficients`: the coefficients in it.
-/

open Set Metric SymmetricProductSpace Filter HeegaardFloer

open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Stab

/-- The factor `exp (i π (1 - s) / 2)`: `1` at `s = 1` and `i` at `s = 0`. -/
def turn (s : ℝ) : ℂ := Complex.exp ((Real.pi / 2 * (1 - s) : ℝ) * Complex.I)

@[simp]
theorem turn_one : turn 1 = 1 := by simp [turn]

@[simp]
theorem turn_zero : turn 0 = Complex.I := by
  have h : ((Real.pi / 2 * (1 - 0) : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [turn, h, Complex.exp_pi_div_two_mul_I]

theorem norm_turn (s : ℝ) : ‖turn s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem turn_ne_zero (s : ℝ) : turn s ≠ 0 := Complex.exp_ne_zero _

theorem hasDerivAt_turn (s : ℝ) :
    HasDerivAt turn (turn s * ((-(Real.pi / 2) : ℝ) * Complex.I)) s := by
  have h : HasDerivAt (fun s : ℝ => ((Real.pi / 2 * (1 - s) : ℝ) : ℂ) * Complex.I)
      (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) s := by
    refine (HasDerivAt.ofReal_comp ?_).mul_const _
    simpa using ((hasDerivAt_id s).const_sub 1).const_mul (Real.pi / 2)
  exact h.cexp

theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul
    contDiff_const).cexp

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  {d : ℕ}

/-- A holomorphic coordinate at a crossing `c`, inside `W`, in which `A` is the real axis and `B`
the imaginary one. -/
structure IsCrossingCoord (φ : OpenPartialHomeomorph S' ℂ) (W A B : Set S') (c : S') : Prop where
  mem_source : c ∈ φ.source
  apply_self : φ c = 0
  source_subset : φ.source ⊆ W
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω φ φ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω φ.symm φ.target
  mem_left_iff : ∀ p ∈ φ.source, p ∈ A ↔ (φ p).im = 0
  mem_right_iff : ∀ p ∈ φ.source, p ∈ B ↔ (φ p).re = 0

namespace IsCrossingCoord

variable {φ : OpenPartialHomeomorph S' ℂ} {W A B : Set S'} {c : S'}
  (hφ : IsCrossingCoord φ W A B c)

include hφ

theorem zero_mem_target : (0 : ℂ) ∈ φ.target :=
  hφ.apply_self ▸ φ.map_source hφ.mem_source

theorem symm_zero : φ.symm 0 = c :=
  hφ.apply_self ▸ φ.left_inv hφ.mem_source

theorem symm_mem {z : ℂ} (hz : z ∈ φ.target) : φ.symm z ∈ W :=
  hφ.source_subset (φ.map_target hz)

theorem contMDiffOn_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source := fun z hz =>
  (show ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω φ φ.source z from
    ⟨(hφ.contMDiffOn z hz).1, (hφ.contMDiffOn z hz).2.restrict_scalars ℝ⟩).of_le le_top

theorem contMDiffOn_symm_real : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target := fun z hz =>
  (show ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω φ.symm φ.target z from
    ⟨(hφ.contMDiffOn_symm z hz).1, (hφ.contMDiffOn_symm z hz).2.restrict_scalars ℝ⟩).of_le le_top

/-- The derivative of the inverse coordinate is the multiplication by a number that is not
zero. -/
theorem exists_hasMFDerivAt_symm {z : ℂ} (hz : z ∈ φ.target) :
    ∃ α : ℂ, α ≠ 0 ∧ HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z
      (α • ContinuousLinearMap.id ℝ ℂ) := by
  have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ.symm z :=
    (hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z :=
    (hφ.contMDiffOn_symm_real.contMDiffAt (φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z) :=
    (OpenPartialHomeomorph.MDifferentiable.symm
      ⟨hφ.contMDiffOn_real.mdifferentiableOn (by simp),
        hφ.contMDiffOn_symm_real.mdifferentiableOn (by simp)⟩).mfderiv_bijective hz
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z with hDdef
  have hI : ∀ x : ℂ, D (Complex.I * x) = Complex.I * D x := fun x =>
    ModuliTransport.mfderiv_real_smul_I hmd x
  have hD : D = D 1 • ContinuousLinearMap.id ℝ ℂ := by
    ext x
    show D x = D 1 * x
    conv_lhs => rw [← Complex.re_add_im x]
    rw [show ((x.re : ℂ) + (x.im : ℂ) * Complex.I) = x.re • (1 : ℂ) + x.im • (Complex.I * 1) by
      simp, map_add, map_smul, map_smul, hI]
    conv_rhs => rw [← Complex.re_add_im x]
    simp only [Complex.real_smul]
    ring
  refine ⟨D 1, fun h0 => ?_, hD ▸ hr.hasMFDerivAt⟩
  exact (one_ne_zero : (1 : ℂ) ≠ 0)
    (hbij.1 (a₁ := (1 : ℂ)) (a₂ := (0 : ℂ)) (show D 1 = D 0 by rw [h0, map_zero]))

end IsCrossingCoord

/-- The chart family along a glued disc. -/
def glueChart (e : OpenPartialHomeomorph S S') (φ : OpenPartialHomeomorph S' ℂ)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
    (a : (ℝ × ℝ) × (Fin (d + 1) → ℂ)) : SymmetricProductSpace S' (d + 1) :=
  gluePoint e (Φ (a.1, Fin.tail a.2), φ.symm (turn a.1.1 * a.2 0))

/-- The domain of the chart family along a glued disc. -/
def glueSource (φ : OpenPartialHomeomorph S' ℂ) (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) :
    Set ((ℝ × ℝ) × (Fin (d + 1) → ℂ)) :=
  {a | (a.1, Fin.tail a.2) ∈ V ∧ turn a.1.1 * a.2 0 ∈ φ.target}

variable {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'}
  {φ : OpenPartialHomeomorph S' ℂ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}

omit [ChartedSpace ℂ S'] in
/-- The domain is open. -/
theorem isOpen_glueSource (hV : IsOpen V) : IsOpen (glueSource φ V) := by
  have h1 : Continuous fun a : (ℝ × ℝ) × (Fin (d + 1) → ℂ) => (a.1, tailCLM d a.2) :=
    continuous_fst.prodMk ((tailCLM d).continuous.comp continuous_snd)
  have h2 : Continuous fun a : (ℝ × ℝ) × (Fin (d + 1) → ℂ) => turn a.1.1 * a.2 0 :=
    (contDiff_turn.continuous.comp (continuous_fst.comp continuous_fst)).mul
      ((continuous_apply 0).comp continuous_snd)
  exact (hV.preimage h1).inter (φ.open_target.preimage h2)

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S']

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] [RiemannSurface S'] [Nonempty S'] in
/-- The pairs that are glued lie in the product piece. -/
theorem glue_mem_piece (hφ : IsCrossingCoord φ W A B c)
    (hmaps : MapsTo Φ V (mapPoints d e).source) {a : (ℝ × ℝ) × (Fin (d + 1) → ℂ)}
    (ha : a ∈ glueSource φ V) :
    ((Φ (a.1, Fin.tail a.2), φ.symm (turn a.1.1 * a.2 0)) : SymmetricProductSpace S d × S') ∈
      piece d e W :=
  ⟨hmaps ha.1, hφ.symm_mem ha.2⟩

variable (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  (hφ : IsCrossingCoord φ W A B c) (hmaps : MapsTo Φ V (mapPoints d e).source) (hV : IsOpen V)
  (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)

include he hes hφ hmaps hΦ in
/-- The chart family is smooth. -/
theorem contMDiffOn_glueChart :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin (d + 1) → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (glueChart e φ Φ)
      (glueSource φ V) := by
  intro a ha
  have h1 : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × (Fin (d + 1) → ℂ) => (a.1, tailCLM d a.2) :=
    contDiff_fst.prodMk ((tailCLM d).contDiff.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun a : (ℝ × ℝ) × (Fin (d + 1) → ℂ) => turn a.1.1 * a.2 0 :=
    (contDiff_turn.comp (contDiff_fst.comp contDiff_fst)).mul
      ((contDiff_apply ℝ ℂ 0).comp contDiff_snd)
  exact (contMDiffAt_gluePoint he hes (glue_mem_piece hφ hmaps ha)).comp_contMDiffWithinAt a
    (((hΦ _ ha.1).comp a h1.contMDiff.contMDiffAt.contMDiffWithinAt fun _ hb => hb.1).prodMk
      ((hφ.contMDiffOn_symm_real _ ha.2).comp a h2.contMDiff.contMDiffAt.contMDiffWithinAt
        fun _ hb => hb.2))

include he hes hφ hmaps hV hΦ in
/-- The derivative of the chart family. -/
theorem exists_flatDeriv_glueChart {q : ℝ × ℝ} {v : Fin (d + 1) → ℂ}
    (ha : (q, v) ∈ glueSource φ V) :
    ∃ α : ℂ, α ≠ 0 ∧ ∀ (w : ℝ × ℝ) (u : Fin (d + 1) → ℂ),
      GLUB.flatDeriv (glueChart e φ Φ) (q, v) (w, u) =
        (show Fin (d + 1) → ℂ from mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e)
          (Φ (q, Fin.tail v), φ.symm (turn q.1 * v 0))
          ((GLUB.flatDeriv Φ (q, Fin.tail v) (w, Fin.tail u),
            α * (turn q.1 * (u 0 + w.1 • ((-(Real.pi / 2) : ℝ) * Complex.I) * v 0))) :
              (Fin d → ℂ) × ℂ)) := by
  obtain ⟨α, hα, hsymm⟩ := hφ.exists_hasMFDerivAt_symm ha.2
  refine ⟨α, hα, fun w u => ?_⟩
  set L := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (d + 1) → ℂ)).prod
    ((tailCLM d).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin (d + 1) → ℂ)))
  have hmd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (L (q, v)) :=
    (hΦ.contMDiffAt (hV.mem_nhds (show L (q, v) ∈ V from ha.1))).mdifferentiableAt (by simp)
  have hΦd := hmd.hasMFDerivAt
  have h1 := HasMFDerivAt.comp (q, v) hΦd L.hasFDerivAt.hasMFDerivAt
  set dm : (ℝ × ℝ) × (Fin (d + 1) → ℂ) →L[ℝ] ℂ :=
    turn q.1 • ((ContinuousLinearMap.proj 0).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin (d + 1) → ℂ))) +
      v 0 • ((ContinuousLinearMap.toSpanSingleton ℝ
          (turn q.1 * ((-(Real.pi / 2) : ℝ) * Complex.I))).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (d + 1) → ℂ))))
  have hm : HasFDerivAt (fun a : (ℝ × ℝ) × (Fin (d + 1) → ℂ) => turn a.1.1 * a.2 0) dm (q, v) := by
    have ht := (hasDerivAt_turn q.1).hasFDerivAt.comp (q, v)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin (d + 1) → ℂ))).hasFDerivAt
    have hp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => ℂ) 0).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin (d + 1) → ℂ))).hasFDerivAt (x := (q, v))
    exact ht.mul hp
  have h2 := HasMFDerivAt.comp (q, v) hsymm hm.hasMFDerivAt
  have hg : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
      (gluePoint (d := d) e) (Φ (q, Fin.tail v), φ.symm (turn q.1 * v 0)) _ :=
    ((contMDiffAt_gluePoint he hes (glue_mem_piece hφ hmaps ha)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h := (HasMFDerivAt.comp (q, v) hg (h1.prodMk h2)).mfderiv
  refine (ContinuousLinearMap.ext_iff.1 h (w, u)).trans ?_
  refine congrArg (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
    (gluePoint (d := d) e) (Φ (q, Fin.tail v), φ.symm (turn q.1 * v 0))) (Prod.ext rfl ?_)
  show α * dm (w, u) = _
  congr 1
  simp [dm]
  ring

include he hes hφ hmaps hV hΦ in
/-- The fibre derivative of the chart family is invertible where that of the old one is, and the
coefficients of a split path are the old ones and those of the constant crossing. -/
theorem glueChart_coefficients (hd : Disjoint e.target W)
    {q : ℝ × ℝ} {v : Fin (d + 1) → ℂ} (ha : (q, v) ∈ glueSource φ V)
    (hinv : (GLUB.fibreDeriv Φ (q, Fin.tail v)).IsInvertible) :
    (GLUB.fibreDeriv (glueChart e φ Φ) (q, v)).IsInvertible ∧
    ∀ (K : ℝ → S' → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
      (J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
        TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x)
      (J : ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      IsSplit e W K J' → q.1 ∈ Icc (0 : ℝ) 1 →
      K q.1 (φ.symm (turn q.1 * v 0)) (Φ (q, Fin.tail v)) = J q.1 (Φ (q, Fin.tail v)) →
      (∀ w, GLUB.chartA (glueChart e φ Φ) J' (q, v) w =
        Fin.cons (Complex.I * w 0) (GLUB.chartA Φ J (q, Fin.tail v) (Fin.tail w))) ∧
      GLUB.chartB (glueChart e φ Φ) J' (q, v) =
        Fin.cons (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I * v 0)
          (GLUB.chartB Φ J (q, Fin.tail v)) := by
  obtain ⟨α, hα, hflat⟩ := exists_flatDeriv_glueChart he hes hφ hmaps hV hΦ ha
  set x : SymmetricProductSpace S d × S' := (Φ (q, Fin.tail v), φ.symm (turn q.1 * v 0))
  have hx : x ∈ piece d e W := glue_mem_piece hφ hmaps ha
  set D : ((Fin d → ℂ) × ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
    mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) x
  set F := GLUB.fibreDeriv Φ (q, Fin.tail v)
  set F' := GLUB.fibreDeriv (glueChart e φ Φ) (q, v)
  have hfib : ∀ u, F' u = D (F (Fin.tail u), α * (turn q.1 * u 0)) := fun u =>
    (hflat 0 u).trans (congrArg D (Prod.ext rfl (by simp)))
  have hD : Function.Bijective D := bijective_mfderiv_gluePoint he hes hd hx
  have hbij : Function.Bijective F' := by
    refine ⟨fun u u' h => ?_, fun z => ?_⟩
    · rw [hfib, hfib] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hD.1 h)
      have ht := hinv.bijective.1 h1
      have h0 := mul_left_cancel₀ (turn_ne_zero q.1) (mul_left_cancel₀ hα h2)
      rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail u', ht, h0]
    · obtain ⟨⟨z₁, z₂⟩, rfl⟩ := hD.2 z
      obtain ⟨u, hu⟩ := hinv.bijective.2 z₁
      refine ⟨Fin.cons (z₂ / (α * turn q.1)) u, ?_⟩
      rw [hfib, Fin.tail_cons, Fin.cons_zero, hu]
      congr 2
      field_simp [hα, turn_ne_zero q.1]
  have hinv' : F'.IsInvertible :=
    ⟨(LinearEquiv.ofBijective F'.toLinearMap hbij).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  refine ⟨hinv', fun K J' J hsplit hs hK => ?_⟩
  have hJ : ∀ (z : Fin d → ℂ) (τ : ℂ),
      GLUB.flatPath J' q.1 (glueChart e φ Φ (q, v)) (D (z, τ)) =
        D (GLUB.flatPath J q.1 (Φ (q, Fin.tail v)) z, Complex.I * τ) := fun z τ =>
    (hsplit q.1 hs x hx z τ).trans (congrArg D (Prod.ext (congrArg (fun L => L z) hK) rfl))
  constructor
  · intro w
    refine hinv'.bijective.1 ?_
    show F' (F'.inverse (GLUB.flatPath J' q.1 (glueChart e φ Φ (q, v)) (F' w))) = F' _
    rw [hinv'.self_apply_inverse, hfib w, hJ, hfib, Fin.tail_cons, Fin.cons_zero]
    refine congrArg D (Prod.ext ?_ (by ring))
    exact (hinv.self_apply_inverse _).symm
  · refine hinv'.bijective.1 ?_
    show F' (F'.inverse (GLUB.flatDeriv (glueChart e φ Φ) (q, v) ((1, 0), 0) +
      GLUB.flatPath J' q.1 (glueChart e φ Φ (q, v))
        (GLUB.flatDeriv (glueChart e φ Φ) (q, v) ((0, 1), 0)))) = F' _
    rw [hinv'.self_apply_inverse, hflat, hflat]
    show D _ + GLUB.flatPath J' q.1 (glueChart e φ Φ (q, v)) (D _) = _
    rw [hJ, ← map_add, hfib, Fin.tail_cons, Fin.cons_zero]
    refine congrArg D (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ (hinv.self_apply_inverse _).symm
      rfl
    · simp

variable {x y : SymmetricProductSpace S d} {a b : Fin d → Set S}
  {Tα Tβ : Set (SymmetricProductSpace S' (d + 1))}

include he hes hφ hmaps in
/-- **The chart family along a glued disc.** -/
theorem isDiscChart_glueChart (hW : IsOpen W) (hd : Disjoint e.target W)
    (h : TR.IsDiscChart (torus a) (torus b) x y Φ Ψ V W₀ ρ R)
    (hρ : ball (0 : ℂ) ρ ⊆ φ.target)
    (hTα : Tα = torus (Fin.cons A fun i => e '' a i))
    (hTβ : Tβ = torus (Fin.cons B fun i => e '' b i))
    (hA : A ⊆ W) (hB : B ⊆ W) (ha : ∀ i, a i ⊆ e.source) (hb : ∀ i, b i ⊆ e.source) :
    ∃ Ψ' W', TR.IsDiscChart Tα Tβ (gluePoint e (x, c)) (gluePoint e (y, c)) (glueChart e φ Φ)
      Ψ' (glueSource φ V) W' ρ R := by
  set σ := splitChart (d := d) e hW hd
  set T : Set ((ℝ × ℝ) × SymmetricProductSpace S' (d + 1)) :=
    {z | z.2 ∈ σ.target ∧ (z.1, (σ.symm z.2).1) ∈ W₀ ∧ (σ.symm z.2).2 ∈ φ.source}
  set Ψ' : (ℝ × ℝ) × SymmetricProductSpace S' (d + 1) → Fin (d + 1) → ℂ := fun z =>
    Fin.cons ((turn z.1.1)⁻¹ * φ (σ.symm z.2).2) (Ψ (z.1, (σ.symm z.2).1))
  have hpiece : ∀ z ∈ glueSource φ V,
      ((Φ (z.1, Fin.tail z.2), φ.symm (turn z.1.1 * z.2 0)) : SymmetricProductSpace S d × S') ∈
        σ.source := fun z hz => by
    rw [splitChart_source]
    exact glue_mem_piece hφ hmaps hz
  have hball : ∀ (s : ℝ), ∀ v ∈ ball (0 : Fin (d + 1) → ℂ) ρ,
      Fin.tail v ∈ ball (0 : Fin d → ℂ) ρ ∧ turn s * v 0 ∈ φ.target := fun s v hv => by
    rw [mem_ball_zero_iff] at hv
    refine ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff ((norm_nonneg _).trans_lt hv)).2 fun k =>
      (norm_le_pi_norm v k.succ).trans_lt hv), hρ (mem_ball_zero_iff.2 ?_)⟩
    rw [norm_mul, norm_turn, one_mul]
    exact (norm_le_pi_norm v 0).trans_lt hv
  have hsub : strip ×ˢ ball (0 : Fin (d + 1) → ℂ) ρ ⊆ glueSource φ V := fun z hz =>
    ⟨h.subset_source ⟨hz.1, (hball z.1.1 _ hz.2).1⟩, (hball z.1.1 _ hz.2).2⟩
  refine ⟨Ψ', T, {
    radius_pos := h.radius_pos
    time_nonneg := h.time_nonneg
    isOpen_source := isOpen_glueSource h.isOpen_source
    isOpen_target := ?_
    subset_source := hsub
    contMDiffOn := contMDiffOn_glueChart he hes hφ hmaps h.contMDiffOn
    isInvertible := fun z hz => (glueChart_coefficients he hes hφ hmaps h.isOpen_source
      h.contMDiffOn hd hz (h.isInvertible _ hz.1)).1
    contMDiffOn_inverse := ?_
    left_inv := fun z hz => ?_
    right_inv := fun z hz => ?_
    static_pos := fun z t hz ht ht' => ?_
    static_neg := fun z t hz ht ht' => ?_
    zero_pos := fun p hp ht => ?_
    zero_neg := fun p hp ht => ?_
    edge_zero := fun t v hv => ?_
    edge_one := fun t v hv => ?_ }⟩
  · have hc : ContinuousOn (fun z : (ℝ × ℝ) × SymmetricProductSpace S' (d + 1) =>
        (((z.1, (σ.symm z.2).1) : (ℝ × ℝ) × SymmetricProductSpace S d), (σ.symm z.2).2))
        (Prod.snd ⁻¹' σ.target) :=
      have hσ := σ.continuousOn_symm.comp continuous_snd.continuousOn fun _ hz => hz
      (continuous_fst.continuousOn.prodMk hσ.fst).prodMk hσ.snd
    exact hc.isOpen_inter_preimage (σ.open_target.preimage continuous_snd)
      (h.isOpen_target.prod φ.open_source)
  · have hσ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ))
        ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ (fun z => σ.symm z.2) T :=
      (contMDiffOn_splitChart_symm e hW hd he hes).comp contMDiff_snd.contMDiffOn fun _ hz => hz.1
    have hturn : ContDiff ℝ ∞ fun s => (turn s)⁻¹ := contDiff_turn.inv turn_ne_zero
    refine contMDiffOn_pi_space.2 fun k => ?_
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [Ψ', Fin.cons_zero]
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun z => φ (σ.symm z.2).2) T :=
        hφ.contMDiffOn_real.comp (contMDiff_snd.comp_contMDiffOn hσ) fun z hz => hz.2.2
      have h2 : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun z => (turn z.1.1)⁻¹) T :=
        ((hturn.comp contDiff_fst).contMDiff.comp contMDiff_fst).contMDiffOn
      exact (contDiff_mul : ContDiff ℝ ∞ fun w : ℂ × ℂ => w.1 * w.2).contMDiff.comp_contMDiffOn
        (h2.prodMk_space h1)
    · simp only [Ψ', Fin.cons_succ]
      exact contMDiffOn_pi_space.1
        (h.contMDiffOn_inverse.comp (contMDiff_fst.contMDiffOn.prodMk (contMDiff_fst.comp_contMDiffOn hσ))
          fun z hz => hz.2.1) i
  · have hs : σ.symm (glueChart e φ Φ z) = (Φ (z.1, Fin.tail z.2), φ.symm (turn z.1.1 * z.2 0)) :=
      σ.left_inv (hpiece z hz)
    obtain ⟨h1, h2⟩ := h.left_inv _ hz.1
    refine ⟨⟨σ.map_source (hpiece z hz), ?_, ?_⟩, ?_⟩
    · show (z.1, (σ.symm (glueChart e φ Φ z)).1) ∈ W₀
      rw [hs]
      exact h1
    · show (σ.symm (glueChart e φ Φ z)).2 ∈ φ.source
      rw [hs]
      exact φ.map_target hz.2
    · show Fin.cons _ _ = z.2
      rw [hs]
      simp only
      rw [φ.right_inv hz.2, inv_mul_cancel_left₀ (turn_ne_zero _),
        show Ψ (z.1, Φ (z.1, Fin.tail z.2)) = Fin.tail z.2 from h2, Fin.cons_self_tail]
  · obtain ⟨h1, h2, h3⟩ := hz
    obtain ⟨h4, h5⟩ := h.right_inv _ h2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [Ψ'] using h4
    · simpa [Ψ', mul_inv_cancel_left₀ (turn_ne_zero _)] using φ.map_source h3
    · show gluePoint e _ = z.2
      simp only [Ψ', Fin.tail_cons, Fin.cons_zero, mul_inv_cancel_left₀ (turn_ne_zero _),
        φ.left_inv h3, h5]
      exact σ.right_inv h1
  · obtain ⟨h1, h2⟩ := h.static_pos _ t hz.1 ht ht'
    exact ⟨⟨h1, hz.2⟩, congrArg (fun w => gluePoint e (w, φ.symm (turn z.1.1 * z.2 0))) h2⟩
  · obtain ⟨h1, h2⟩ := h.static_neg _ t hz.1 ht ht'
    exact ⟨⟨h1, hz.2⟩, congrArg (fun w => gluePoint e (w, φ.symm (turn z.1.1 * z.2 0))) h2⟩
  · show gluePoint e (Φ (p, Fin.tail (0 : Fin (d + 1) → ℂ)), φ.symm (turn p.1 * 0)) = _
    rw [mul_zero, hφ.symm_zero]
    exact congrArg (fun w => gluePoint e (w, c)) (h.zero_pos p hp.1 ht)
  · show gluePoint e (Φ (p, Fin.tail (0 : Fin (d + 1) → ℂ)), φ.symm (turn p.1 * 0)) = _
    rw [mul_zero, hφ.symm_zero]
    exact congrArg (fun w => gluePoint e (w, c)) (h.zero_neg p hp.1 ht)
  · obtain ⟨hv₁, hv₂⟩ := hball 0 v hv
    have hz := hsub (Set.mk_mem_prod
      (show ((0 : ℝ), t) ∈ strip from ⟨left_mem_Icc.2 zero_le_one, trivial⟩) hv)
    rw [hTβ, torus_cons, glueChart,
      (injOn_gluePoint hd).mem_image_iff
        (fun w hw => mem_piece_of_mem_torus hb hw.1 (hB hw.2)) (glue_mem_piece hφ hmaps hz)]
    rw [Set.mem_prod, h.edge_zero t _ hv₁, hφ.mem_right_iff _ (φ.map_target hv₂),
      φ.right_inv hv₂, turn_zero, Complex.I_mul_re, neg_eq_zero]
    exact ⟨fun h' k => Fin.cases h'.2 h'.1 k, fun h' => ⟨fun k => h' k.succ, h' 0⟩⟩
  · obtain ⟨hv₁, hv₂⟩ := hball 1 v hv
    have hz := hsub (Set.mk_mem_prod
      (show ((1 : ℝ), t) ∈ strip from ⟨right_mem_Icc.2 zero_le_one, trivial⟩) hv)
    rw [hTα, torus_cons, glueChart,
      (injOn_gluePoint hd).mem_image_iff
        (fun w hw => mem_piece_of_mem_torus ha hw.1 (hA hw.2)) (glue_mem_piece hφ hmaps hz)]
    rw [Set.mem_prod, h.edge_one t _ hv₁, hφ.mem_left_iff _ (φ.map_target hv₂),
      φ.right_inv hv₂, turn_one, one_mul]
    exact ⟨fun h' k => Fin.cases h'.2 h'.1 k, fun h' => ⟨fun k => h' k.succ, h' 0⟩⟩

end FloerAnalysis.Stab
