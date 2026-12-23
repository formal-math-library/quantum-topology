/-
The model of a delta move with the lines carried onto the strands, and the turns of the framing.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Delta.Model
import Canon.Tangle.Reparam
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Strands
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The straightened model

Followed by the inverse of the diffeomorphism of the box, the model of a realised word is a
regluing of the window which carries each line, reparametrised, onto its strand.  The horizontal
part of the image of the framing `(0, -1, 0)` of a line turns through an angle which starts at
zero and ends at a multiple of the full turn.

## Main results

* `FiniteTypeFoundations.exists_straightModel`.
-/

open Set Metric Topology
open Canon.SlabTangle (slot slotBox IsRealised)
open Canon.BraidWord (Layer strand)
open TangleB (IsIncrDiffeo)
open Clasper (GraphClasper)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- A homeomorphism of the target carries a regluing to a regluing. -/
theorem IsTopologicalRegluing.comp_homeomorph {ι M M' M'' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] [TopologicalSpace M''] {κ : ι → ℝ × ℂ → M} {φ : M → M'}
    {ν : ι → ℝ × ℂ → M'} (h : IsTopologicalRegluing κ φ ν) (e : M' ≃ₜ M'') :
    IsTopologicalRegluing κ (fun x => e (φ x)) (fun i q => e (ν i q)) := by
  obtain ⟨h1, ⟨h2, h2'⟩, h3, h4, h5⟩ := h
  refine ⟨e.isOpenEmbedding.comp h1, ⟨fun i => ⟨e.continuous.comp_continuousOn (h2 i).1,
    e.isOpenMap.comp (h2 i).2⟩, fun i i' q hq q' hq' => ?_⟩, fun i s => ?_, ?_,
    fun i t θ r hr => congrArg e (h5 i t θ r hr)⟩
  · rw [← h2' i i' q hq q' hq']
    exact e.injective.eq_iff
  · rintro ⟨x, hx, hxe⟩
    exact h3 i s ⟨x, hx, e.injective hxe⟩
  · refine eq_univ_of_forall fun y => ?_
    rcases h4.ge (mem_univ (e.symm y)) with ⟨x, hx, hxe⟩ | hy
    · exact Or.inl ⟨x, hx, (congrArg e hxe).trans (e.apply_symm_apply y)⟩
    · obtain ⟨i, q, hq, hqe⟩ := mem_iUnion.1 hy
      exact Or.inr (mem_iUnion.2 ⟨i, q, hq, (congrArg e hqe).trans (e.apply_symm_apply y)⟩)

/-- **An angle of a moving plane vector.**  A smooth nowhere zero vector which starts as
`(0, -1)` is a positive multiple of `(sin θ, -cos θ)` for a smooth angle starting at zero. -/
theorem exists_angle {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hne : ∀ z, a z ^ 2 + b z ^ 2 ≠ 0) {c : ℝ} (hstart : ∀ z < c, a z = 0 ∧ b z < 0) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z ≤ c, θ z = 0) ∧
      (∀ z₀ z₁, z₀ ≤ z₁ → (∀ z > z₀, a z = 0) → θ z₁ = θ z₀) ∧
      ∀ z, a z = √(a z ^ 2 + b z ^ 2) * Real.sin (θ z) ∧
        b z = -(√(a z ^ 2 + b z ^ 2) * Real.cos (θ z)) := by
  have hpos : ∀ z, 0 < a z ^ 2 + b z ^ 2 := fun z =>
    lt_of_le_of_ne (by positivity) (hne z).symm
  let r : ℝ → ℝ := fun z => √(a z ^ 2 + b z ^ 2)
  have hr0 : ∀ z, r z ≠ 0 := fun z => (Real.sqrt_pos.2 (hpos z)).ne'
  have hr : ContDiff ℝ ∞ r := ((ha.pow 2).add (hb.pow 2)).sqrt hne
  let u : ℝ → ℝ := fun z => a z / r z
  let v : ℝ → ℝ := fun z => -b z / r z
  have hu : ContDiff ℝ ∞ u := ha.div hr hr0
  have hv : ContDiff ℝ ∞ v := hb.neg.div hr hr0
  have huv : ∀ z, u z * u z + v z * v z = 1 := fun z => by
    have hs : r z * r z = a z ^ 2 + b z ^ 2 := Real.mul_self_sqrt (hpos z).le
    have hz := hr0 z
    simp only [u, v]
    field_simp
    linarith
  let turnv : ℝ → ℝ := fun z => deriv u z * v z - deriv v z * u z
  have hturnv : ContDiff ℝ ∞ turnv :=
    ((contDiff_infty_iff_deriv.1 hu).2.mul hv).sub ((contDiff_infty_iff_deriv.1 hv).2.mul hu)
  let θ : ℝ → ℝ := fun z => ∫ s in (c - 1)..z, turnv s
  have hθd : ∀ z, HasDerivAt θ (turnv z) z := fun z =>
    (hturnv.continuous.integral_hasStrictDerivAt (c - 1) z).hasDerivAt
  have hθ : ContDiff ℝ ∞ θ := contDiff_infty_iff_deriv.2
    ⟨fun z => (hθd z).differentiableAt, by
      rw [show deriv θ = turnv from funext fun z => (hθd z).deriv]
      exact hturnv⟩
  have hud : ∀ z, HasDerivAt u (deriv u z) z := fun z =>
    (hu.differentiable (by simp) z).hasDerivAt
  have hvd : ∀ z, HasDerivAt v (deriv v z) z := fun z =>
    (hv.differentiable (by simp) z).hasDerivAt
  have hperp : ∀ z, u z * deriv u z + v z * deriv v z = 0 := fun z => by
    have h := ((hud z).mul (hud z)).add ((hvd z).mul (hvd z))
    have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ))
        (deriv u z * u z + u z * deriv u z + (deriv v z * v z + v z * deriv v z)) z :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (huv y).symm)
    have := h1.unique (hasDerivAt_const z 1)
    linarith
  -- the angle vanishes before `c`
  have hturnv0 : ∀ z ≤ c, turnv z = 0 := by
    have h0 : EqOn turnv (fun _ => (0 : ℝ)) (Iio c) := fun z hz => by
      have he : u =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hz] with y hy
        simp [u, (hstart y hy).1]
      simp [turnv, he.deriv_eq, he.eq_of_nhds]
    intro z hz
    exact (h0.closure hturnv.continuous continuous_const) (by rwa [closure_Iio, mem_Iic])
  have hθ0 : ∀ z ≤ c, θ z = 0 := fun z hz =>
    (intervalIntegral.integral_congr fun s hs => hturnv0 s (by
      rcases mem_uIcc.1 hs with h | h <;> linarith [h.1, h.2])).trans intervalIntegral.integral_zero
  -- the two combinations are constant
  let C : ℝ → ℝ := fun z => v z * Real.cos (θ z) + u z * Real.sin (θ z)
  let D : ℝ → ℝ := fun z => u z * Real.cos (θ z) - v z * Real.sin (θ z)
  have hC : ∀ z, HasDerivAt C 0 z := fun z => by
    refine (((hvd z).mul (hθd z).cos).add ((hud z).mul (hθd z).sin)).congr_deriv ?_
    linear_combination (Real.cos (θ z) * v z + Real.sin (θ z) * u z) * (hperp z) +
      (-(Real.cos (θ z)) * deriv v z - Real.sin (θ z) * deriv u z) * (huv z)
  have hD : ∀ z, HasDerivAt D 0 z := fun z => by
    refine (((hud z).mul (hθd z).cos).sub ((hvd z).mul (hθd z).sin)).congr_deriv ?_
    linear_combination (Real.cos (θ z) * u z - Real.sin (θ z) * v z) * (hperp z) +
      (-(Real.cos (θ z)) * deriv u z + Real.sin (θ z) * deriv v z) * (huv z)
  have hCD : ∀ z, u z = Real.sin (θ z) ∧ v z = Real.cos (θ z) := by
    intro z
    have hstart' := hstart (c - 1) (by linarith)
    have hv1 : v (c - 1) = 1 := by
      simp [v, r, hstart'.1, Real.sqrt_sq_eq_abs, abs_of_neg hstart'.2, hstart'.2.ne]
    have e0 : θ (c - 1) = 0 := hθ0 _ (by linarith)
    have e1 : C z = 1 := (is_const_of_deriv_eq_zero (fun y => (hC y).differentiableAt)
      (fun y => (hC y).deriv) z (c - 1)).trans (by simp [C, e0, hv1])
    have e2 : D z = 0 := (is_const_of_deriv_eq_zero (fun y => (hD y).differentiableAt)
      (fun y => (hD y).deriv) z (c - 1)).trans (by simp [D, e0, u, hstart'.1])
    simp only [C, D] at e1 e2
    have h3 := Real.sin_sq_add_cos_sq (θ z)
    constructor
    · linear_combination Real.sin (θ z) * e1 + Real.cos (θ z) * e2 - u z * h3
    · linear_combination Real.cos (θ z) * e1 - Real.sin (θ z) * e2 - v z * h3
  refine ⟨θ, hθ, hθ0, fun z₀ z₁ hz hfin => ?_, fun z => ?_⟩
  · have h0 : EqOn turnv (fun _ => (0 : ℝ)) (Ioi z₀) := fun y hy => by
      have he : u =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hy] with y hy
        simp [u, hfin y hy]
      simp [turnv, he.deriv_eq, he.eq_of_nhds]
    have hcl : ∀ y ≥ z₀, turnv y = 0 := fun y hy =>
      (h0.closure hturnv.continuous continuous_const) (by rwa [closure_Ioi, mem_Ici])
    have hint := intervalIntegral.integral_add_adjacent_intervals
      (hturnv.continuous.intervalIntegrable (μ := MeasureTheory.volume) (c - 1) z₀)
      (hturnv.continuous.intervalIntegrable z₀ z₁)
    have hz' : (∫ s in z₀..z₁, turnv s) = 0 :=
      (intervalIntegral.integral_congr fun s hs => hcl s (by
        rw [uIcc_of_le hz] at hs; exact hs.1)).trans intervalIntegral.integral_zero
    rw [hz', add_zero] at hint
    exact hint.symm
  · obtain ⟨h1, h2⟩ := hCD z
    have hz := hr0 z
    simp only [u, v] at h1 h2
    rw [div_eq_iff hz] at h1 h2
    exact ⟨by linarith, by linarith⟩

/-- **The straightened model.**  A regluing of the window, the identity outside, carries every
line onto its strand of the realised word; `θ` is the angle of the framing `(0, -1, 0)` of the
line seen on the strand. -/
theorem exists_straightModel {N : ℕ} {w : Canon.BraidWord (N + 2)} (h : IsRealised N w) :
    ∃ (G : GraphClasper ((Manifold.Orientation.euclidean 3).restrictOpens (punctured (N + 2)))
        (∅ : Set (punctured (N + 2)))) (U : Set (punctured (N + 2)))
      (κ : Fin G.numEdges × Bool → ℝ × ℂ → punctured (N + 2)),
      (IsConnected G.carrier ∧ G.numNodes = N ∧ (0 < N → G.IsAllowable) ∧ (N = 1 → G.IsYGraph)) ∧
        G.IsSurgeryTube U κ ∧
      ∃ R ∈ Ioc (0 : ℝ) (1 / 2), (∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
        ∀ p : Fin (N + 2), R ≤ ‖lineCoord p (κ i q : Space)‖) ∧
      ∃ (f : Space → Space) (ν : Fin G.numEdges × Bool → ℝ × ℂ → Space),
        IsTopologicalRegluing (fun i q => (κ i q : Space)) f ν ∧
        (IsOpen (GraphClasper.tubeCores fun i q => (κ i q : Space))ᶜ ∧
          ContDiffOn ℝ ∞ f (GraphClasper.tubeCores fun i q => (κ i q : Space))ᶜ ∧
          ∀ x ∉ GraphClasper.tubeCores fun i q => (κ i q : Space),
            Function.Bijective (fderiv ℝ f x)) ∧
        (∀ x ∉ window (N + 2), f x = x) ∧
        (∀ i, MapsTo (ν i) (univ ×ˢ ball 0 1) (window (N + 2))) ∧
        (∀ p, Layer.bottom (Layer.ofWord w) p = p) ∧
        ∃ (σ θ : Fin (N + 2) → ℝ → ℝ) (τ : Fin (N + 2) → ℤ), ∀ p,
          IsIncrDiffeo (σ p) ∧ (∀ z ∉ Ioo (-1 : ℝ) 2, σ p z = z) ∧ ContDiff ℝ ∞ (θ p) ∧
          (∀ z ≤ -1, θ p z = 0) ∧ (∀ z ≥ 2, θ p z = τ p * (2 * Real.pi)) ∧
          ∀ z, f !₂[(p : ℝ) + 1, 0, z] = strand w p (σ p z) ∧
            ∃ A B : ℝ, 0 < A ∧ fderiv ℝ f !₂[(p : ℝ) + 1, 0, z] !₂[0, -1, 0] =
              A • !₂[Real.sin (θ p z), -Real.cos (θ p z), 0] +
                B • deriv (strand w p) (σ p z) := by
  obtain ⟨G, U, κ, hG, hU, ⟨R, hR, hfar⟩, f₀, ν₀, Φ, hreg, hsm, hdet, ⟨C, hC, hCw, hfC⟩, hν₀,
    hΦ, hslot⟩ := exists_windowModel h
  set O := (GraphClasper.tubeCores fun i q => (κ i q : Space))ᶜ with hOdef
  have hO : IsOpen O := ((isOpenSolidTori_comp_of_isFramedTubes hU.isFramedTubes
    (punctured (N + 2)).2.isOpenEmbedding_subtypeVal).isCompact_tubeCores).isClosed.isOpen_compl
  -- the map is fixed outside the window
  have hfixΦ : ∀ x ∉ window (N + 2), Φ x = x := fun x hx => by
    have hx' : x ∈ closure (slotBox (N + 2))ᶜ := by
      rw [closure_compl]
      exact fun hm => hx (interior_slotBox_subset hm)
    exact EqOn.closure (fun y hy => hΦ y hy) Φ.continuous continuous_id hx'
  have hΦs : ∀ x ∉ window (N + 2), Φ.symm x = x := fun x hx => by
    conv_lhs => rw [← hfixΦ x hx]
    exact Φ.symm_apply_apply x
  let f : Space → Space := fun x => Φ.symm (f₀ x)
  let ν : Fin G.numEdges × Bool → ℝ × ℂ → Space := fun i q => Φ.symm (ν₀ i q)
  have hfix : ∀ x ∉ window (N + 2), f x = x := fun x hx => by
    simp only [f]
    rw [hfC x fun hm => hx (hCw hm)]
    exact hΦs x hx
  have hν : ∀ i, MapsTo (ν i) (univ ×ˢ ball 0 1) (window (N + 2)) := fun i q hq => by
    by_contra hw
    have e := hfixΦ _ hw
    rw [Φ.apply_symm_apply] at e
    exact hw (e ▸ hν₀ i hq)
  have hΦc : ContDiff ℝ ∞ (Φ.symm : Space → Space) := Φ.symm.contMDiff.contDiff
  have hf₀ : ContDiffOn ℝ ∞ f₀ O := contMDiffOn_iff_contDiffOn.1 hsm
  have hf : ContDiffOn ℝ ∞ f O := hΦc.comp_contDiffOn hf₀
  have hfd : ∀ x ∈ O, Function.Bijective (fderiv ℝ f x) := fun x hx => by
    have h1 : DifferentiableAt ℝ f₀ x :=
      ((hf₀.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
    rw [show f = (Φ.symm : Space → Space) ∘ f₀ from rfl,
      fderiv_comp x (hΦc.differentiable (by simp) _) h1, ContinuousLinearMap.coe_comp]
    refine Function.Bijective.comp ?_
      (LinearMap.equivOfDetNeZero (fderiv ℝ f₀ x).toLinearMap (hdet x hx).ne').bijective
    rw [← mfderiv_eq_fderiv]
    exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (f₀ x)).bijective
  have hinj : InjOn f O := fun x hx y hy e =>
    injOn_iff_injective.2 hreg.1.injective hx hy (Φ.symm.injective e)
  -- the lines
  let ℓ : Fin (N + 2) → ℝ → Space := fun p z => !₂[(p : ℝ) + 1, 0, z]
  have hℓO : ∀ p z, ℓ p z ∈ O := fun p z hm => by
    obtain ⟨i, t, e⟩ : ∃ i t, (κ i (t, 0) : Space) = ℓ p z := by
      simpa [GraphClasper.tubeCores, -Prod.exists] using hm
    have h0 := hfar i (t, 0) ⟨trivial, mem_ball_self one_pos⟩ p
    have hz : lineCoord p (ℓ p z) = 0 := by
      apply Complex.ext <;> simp [lineCoord, ℓ]
    rw [e, hz, norm_zero] at h0
    linarith [hR.1]
  have hℓc : ∀ p, ContDiff ℝ ∞ (ℓ p) := fun p => by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp [ℓ] <;> fun_prop
  have hgc : ∀ p, ContDiff ℝ ∞ fun z => f (ℓ p z) := fun p =>
    hf.comp_contDiff (hℓc p) (hℓO p)
  have hℓslot : ∀ p : Fin (N + 2), ∀ z ∈ Icc (-1 : ℝ) 2, ℓ p z ∈ slot p := fun p z hz =>
    ⟨z, hz, Canon.BraidWord.strand_nil p z⟩
  have himg : ∀ p, ∀ z ∈ Icc (-1 : ℝ) 2,
      f (ℓ p z) = strand w p (f (ℓ p z) 2) ∧ f (ℓ p z) 2 ∈ Icc (-1 : ℝ) 2 := fun p z hz => by
    obtain ⟨s, hs, e⟩ : f₀ (ℓ p z) ∈ Φ '' (strand w p '' Icc (-1) 2) :=
      hslot p ▸ mem_image_of_mem _ (hℓslot p z hz)
    obtain ⟨s, hs, rfl⟩ := hs
    have e' : f (ℓ p z) = strand w p s := by
      simp only [f]
      rw [← e, Φ.symm_apply_apply]
    have e2 : f (ℓ p z) 2 = s := by rw [e']; simp [strand]
    rw [e2]
    exact ⟨e', hs⟩
  have hwin : ∀ p : Fin (N + 2), ∀ z ∉ Ioo (-1 : ℝ) 2, f (ℓ p z) = ℓ p z := fun p z hz =>
    hfix _ fun hm => hz (by simpa [ℓ] using hm.2.2)
  have hx : ∀ p z, strand w p z = !₂[Layer.x (Layer.ofWord w) p (w.length * (1 - z)),
      Layer.y (Layer.ofWord w) p (w.length * (1 - z)), z] := fun p z => by
    simp [strand, Layer.x_ofWord, Layer.y_ofWord]
  have hlow : ∀ p, ∀ z ≤ -1, strand w p z = !₂[(Layer.bottom (Layer.ofWord w) p : ℝ) + 1, 0, z] :=
    fun p z hz => by
      have hu : ((Layer.ofWord w).length : ℝ) ≤ w.length * (1 - z) := by
        rw [Layer.ofWord, List.length_map]
        nlinarith [(w.length).cast_nonneg (α := ℝ)]
      rw [hx, Layer.x_below _ _ hu, Layer.y_below _ _ hu]
  have hbot : ∀ p, Layer.bottom (Layer.ofWord w) p = p := fun p => by
    obtain ⟨e, -⟩ := himg p (-1) ⟨le_rfl, by norm_num⟩
    rw [hwin p (-1) (by simp), show ℓ p (-1) 2 = -1 by simp [ℓ], hlow p (-1) le_rfl] at e
    have e0 := congrArg (fun x : Space => x 0) e
    simp [ℓ] at e0
    exact Fin.ext (by exact_mod_cast e0.symm)
  let σ : Fin (N + 2) → ℝ → ℝ := fun p z => f (ℓ p z) 2
  have hσout : ∀ p, ∀ z ∉ Ioo (-1 : ℝ) 2, σ p z = z := fun p z hz => by
    simp [σ, hwin p z hz, ℓ]
  have hline : ∀ p z, f (ℓ p z) = strand w p (σ p z) := fun p z => by
    rcases lt_or_ge z (-1) with hz | hz
    · rw [hσout p z (fun hm => by linarith [hm.1]), hwin p z (fun hm => by linarith [hm.1]),
        hlow p z hz.le, hbot p]
    rcases le_or_gt z 2 with hz' | hz'
    · exact (himg p z ⟨hz, hz'⟩).1
    · rw [hσout p z (fun hm => by linarith [hm.2]), hwin p z (fun hm => by linarith [hm.2])]
      have hu : (w.length : ℝ) * (1 - z) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      rw [hx, Layer.x_above _ _ hu, Layer.y_above _ _ hu]
  have hσc : ∀ p, ContDiff ℝ ∞ (σ p) := fun p => contDiff_euclidean.1 (hgc p) 2
  have hstr : ∀ p, ContDiff ℝ ∞ (strand w p) := fun p => by
    refine contDiff_euclidean.2 fun i => ?_
    have hu : ContDiff ℝ ∞ fun z : ℝ => (w.length : ℝ) * (1 - z) :=
      contDiff_const.mul (contDiff_const.sub contDiff_id)
    fin_cases i
    · simp [hx]
      exact (Layer.contDiff_x (Layer.ofWord w) p).comp hu
    · simp [hx]
      exact (Layer.contDiff_y (Layer.ofWord w) p).comp hu
    · simp [hx]
      exact contDiff_id
  let vel : Fin (N + 2) → ℝ → Space := fun p z => deriv (strand w p) (σ p z)
  have hvel2 : ∀ p s, (deriv (strand w p) s) 2 = 1 := fun p s => by
    have h1 : HasDerivAt (fun y => strand w p y 2) ((deriv (strand w p) s) 2) s :=
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (strand w p s) (2 : Fin 3)).comp_hasDerivAt s
        ((hstr p).differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt (fun y => strand w p y 2) 1 s := by
      simp [strand]
      exact hasDerivAt_id' s
    exact h1.unique h2
  have hdℓ : ∀ p z, HasDerivAt (ℓ p) !₂[(0 : ℝ), 0, 1] z := fun p z => by
    refine (((hasDerivAt_id z).smul_const !₂[(0 : ℝ), 0, 1]).const_add
      !₂[(p : ℝ) + 1, 0, 0]).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
        |>.congr_deriv (one_smul _ _)
    ext i
    fin_cases i <;> simp [ℓ]
  have hDg : ∀ p z, fderiv ℝ f (ℓ p z) !₂[(0 : ℝ), 0, 1] = deriv (σ p) z • vel p z := fun p z => by
    have h1 : HasDerivAt (fun y => f (ℓ p y)) (fderiv ℝ f (ℓ p z) !₂[(0 : ℝ), 0, 1]) z :=
      ((hf.contDiffAt (hO.mem_nhds (hℓO p z))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt z (hdℓ p z)
    have h2 : HasDerivAt (fun y => f (ℓ p y)) (deriv (σ p) z • vel p z) z := by
      simp only [hline]
      exact ((hstr p).differentiable (by simp) _).hasDerivAt.scomp z
        ((hσc p).differentiable (by simp) z).hasDerivAt
    exact h1.unique h2
  have hσne : ∀ p z, deriv (σ p) z ≠ 0 := fun p z h0 => by
    have := hDg p z
    rw [h0, zero_smul, ← map_zero (fderiv ℝ f (ℓ p z))] at this
    have := congrArg (fun x : Space => x 2) ((hfd _ (hℓO p z)).1 this)
    simp at this
  have hσd : ∀ p z, 0 < deriv (σ p) z := fun p z => by
    have h3 : deriv (σ p) (-3) = 1 := by
      have he : σ p =ᶠ[𝓝 (-3)] id := by
        filter_upwards [Iio_mem_nhds (show (-3 : ℝ) < -1 by norm_num)] with y hy
        exact hσout p y fun hm => by linarith [hm.1, mem_Iio.1 hy]
      simp [he.deriv_eq]
    by_contra hneg
    have hc : Continuous (deriv (σ p)) := (contDiff_infty_iff_deriv.1 (hσc p)).2.continuous
    obtain ⟨y, -, hy⟩ := intermediate_value_uIcc (hc.continuousOn (s := uIcc z (-3)))
      (show (0 : ℝ) ∈ uIcc (deriv (σ p) z) (deriv (σ p) (-3)) by
        rw [h3]
        exact mem_uIcc.2 (Or.inl ⟨not_lt.1 hneg, zero_le_one⟩))
    exact hσne p y hy
  have hσsurj : ∀ p, Function.Surjective (σ p) := fun p y => by
    by_cases hy : y ∈ Ioo (-1 : ℝ) 2
    · obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 2 by norm_num)
        (hσc p).continuous.continuousOn (show y ∈ Icc (σ p (-1)) (σ p 2) by
          rw [hσout p _ (by simp), hσout p _ (by simp)]
          exact Ioo_subset_Icc_self hy)
      exact ⟨z, hz⟩
    · exact ⟨y, hσout p y hy⟩
  -- the framing
  let e : Space := !₂[0, -1, 0]
  let hv : Fin (N + 2) → ℝ → Space := fun p z =>
    fderiv ℝ f (ℓ p z) e - (fderiv ℝ f (ℓ p z) e 2) • vel p z
  have hvc : ∀ p, ContDiff ℝ ∞ (hv p) := fun p => by
    have h1 : ContDiff ℝ ∞ fun z => fderiv ℝ f (ℓ p z) e :=
      (((hf.fderiv_of_isOpen hO le_rfl).comp_contDiff (hℓc p) (hℓO p))).clm_apply contDiff_const
    exact h1.sub ((contDiff_euclidean.1 h1 2).smul
      ((contDiff_infty_iff_deriv.1 (hstr p)).2.comp (hσc p)))
  have hv2 : ∀ p z, hv p z 2 = 0 := fun p z => by simp [hv, vel, hvel2]
  have hvne : ∀ p z, hv p z 0 ^ 2 + hv p z 1 ^ 2 ≠ 0 := fun p z h0 => by
    have h00 : hv p z 0 = 0 := by nlinarith [sq_nonneg (hv p z 0), sq_nonneg (hv p z 1)]
    have h01 : hv p z 1 = 0 := by nlinarith [sq_nonneg (hv p z 0), sq_nonneg (hv p z 1)]
    have hz : hv p z = 0 := by
      ext i
      fin_cases i
      exacts [h00, h01, hv2 p z]
    have key : fderiv ℝ f (ℓ p z)
        (e - (fderiv ℝ f (ℓ p z) e 2 / deriv (σ p) z) • !₂[(0 : ℝ), 0, 1]) = 0 := by
      rw [map_sub, map_smul, hDg, smul_smul, div_mul_cancel₀ _ (hσne p z)]
      exact hz
    have := congrArg (fun x : Space => x 1)
      ((hfd _ (hℓO p z)).1 (key.trans (map_zero (fderiv ℝ f (ℓ p z))).symm))
    simp [e] at this
  have hout : ∀ p z, z ∉ Icc (-1 : ℝ) 2 → hv p z = e := fun p z hz => by
    have he : f =ᶠ[𝓝 (ℓ p z)] id := by
      have hop : IsOpen {x : Space | x 2 ∉ Icc (-1 : ℝ) 2} :=
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 2)).isOpen_compl
      filter_upwards [hop.mem_nhds (show ℓ p z ∈ {x : Space | x 2 ∉ Icc (-1 : ℝ) 2} by
        simpa [ℓ] using hz)] with x hx
      exact hfix x fun hm => hx (Ioo_subset_Icc_self hm.2.2)
    simp [hv, he.fderiv_eq, e]
  have hang : ∀ p, ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z ≤ -1, θ z = 0) ∧
      (∀ z₀ z₁, z₀ ≤ z₁ → (∀ z > z₀, hv p z 0 = 0) → θ z₁ = θ z₀) ∧
      ∀ z, hv p z 0 = √(hv p z 0 ^ 2 + hv p z 1 ^ 2) * Real.sin (θ z) ∧
        hv p z 1 = -(√(hv p z 0 ^ 2 + hv p z 1 ^ 2) * Real.cos (θ z)) := fun p =>
    exists_angle (contDiff_euclidean.1 (hvc p) 0) (contDiff_euclidean.1 (hvc p) 1) (hvne p)
      fun z hz => by simp [hout p z fun hm => by linarith [hm.1], e]
  choose θ hθc hθ0 hθend hθeq using hang
  have hturn : ∀ p, ∃ k : ℤ, ∀ z ≥ (2 : ℝ), θ p z = k * (2 * Real.pi) := fun p => by
    have hz0 : ∀ z > (2 : ℝ), hv p z 0 = 0 := fun z hz => by
      simp [hout p z fun hm => by linarith [hm.2], e]
    have hcos : Real.cos (θ p 3) = 1 := by
      have := (hθeq p 3).2
      rw [hout p 3 fun hm => by norm_num at hm] at this
      simpa [e] using this.symm
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hcos
    refine ⟨k, fun z hz => ?_⟩
    rw [hθend p 2 z hz hz0, ← hθend p 2 3 (by norm_num) hz0, ← hk]
  choose τ hτ using hturn
  refine ⟨G, U, κ, hG, hU, R, hR, hfar, f, ν, hreg.comp_homeomorph Φ.symm.toHomeomorph,
    ⟨hO, hf, hfd⟩, hfix, hν, hbot, σ, θ, τ, fun p => ⟨⟨hσc p, hσd p, hσsurj p⟩, hσout p,
      hθc p, hθ0 p, hτ p, fun z => ⟨hline p z, √(hv p z 0 ^ 2 + hv p z 1 ^ 2),
        fderiv ℝ f (ℓ p z) e 2, Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity)
          (hvne p z).symm), ?_⟩⟩⟩
  show fderiv ℝ f (ℓ p z) e = _ + _ • vel p z
  rw [← sub_eq_iff_eq_add]
  ext i
  fin_cases i
  · simpa [hv] using (hθeq p z).1
  · simpa [hv] using (hθeq p z).2
  · simpa [hv] using hv2 p z

end FiniteTypeFoundations

end
