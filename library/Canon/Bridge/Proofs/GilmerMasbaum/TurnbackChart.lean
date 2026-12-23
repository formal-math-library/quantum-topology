/-
The chart of space across the seam of a gluing at a turnback.
-/
import Canon.Bordism.Glue
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice

/-!
# A chart across a seam

In a gluing a chart of the half space `y ≤ 2` of the second piece, which is the in-collar over a
strip of the seam in a window of its rim, continues through a part of the window by the out-collar
of the first piece.  Stretched along the second axis and squeezed along the third it is a positive
embedding of all of space, and it meets a compact set of the first piece only in an isolated part
of it which lies in a flat rectangle of the collar, when the continuation is thin enough about
that rectangle.

## Main results

* `BordismB.exists_turnbackChart`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace BordismB

open Canon.Skein.LineKink (Space)

variable {M N P : ClosedOrientedManifold 2} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The bicollar of a gluing is a local diffeomorphism at every height. -/
private theorem isLocalDiffeomorphAt_bicollar_all (h : IsGluing W₁ W₂ X j₁ j₂)
    (p : ℝ × N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (bicollar W₁ W₂ j₁ j₂) p := by
  obtain ⟨c, hc₁, hc₂⟩ := (isGluing_glue W₁ W₂).exists_comparison h
  have hc := (isGluing_glue W₁ W₂).isLocalDiffeomorph_comparison h hc₁ hc₂
  rw [show bicollar W₁ W₂ j₁ j₂ = c ∘ bicollar W₁ W₂ (glueInl W₁ W₂) (glueInr W₁ W₂) from
    funext fun p => (IsGluing.comparison_bicollar (X := glue W₁ W₂) (j₁ := glueInl W₁ W₂)
      (j₂ := glueInr W₁ W₂) hc₁ hc₂ p).symm]
  exact (isLocalDiffeomorphAt_bicollar_glue W₁ W₂ p).comp (𝓡∂ (2 + 1)) X.carrier (g := c) (hc _)

/-- The coordinates of space as a height from the seam and a point of the strip. -/
private def windowCoords :
    Space ≃ₘ⟮𝓡 3, 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × EuclideanSpace ℝ (Fin 2)) where
  toFun p := (2 - p 1, !₂[p 0, p 2])
  invFun q := !₂[q.2 0, 2 - q.1, q.2 1]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv q := by
    refine Prod.ext (by simp) ?_
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := ((contDiff_const.sub (EuclideanSpace.proj (1 : Fin 3) :
      Space →L[ℝ] ℝ).contDiff).contMDiff).prodMk
    (contDiff_piLp' 2 fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff
      · exact (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff).contMDiff
  contMDiff_invFun := by
    have e : (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (!₂[q.2 0, 2 - q.1, q.2 1] : Space)) =
        fun q => (2 - q.1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          !₂[q.2 0, 0, q.2 1] := by
      funext q
      ext i
      fin_cases i <;> simp
    have hv : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => (!₂[v 0, 0, v 1] : Space) :=
      contDiff_piLp' 2 fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
        · exact contDiff_const
        · exact (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    show ContMDiff _ _ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 2) => (!₂[q.2 0, 2 - q.1, q.2 1] : Space)
    rw [e]
    exact ((contMDiff_const.sub contMDiff_fst).smul contMDiff_const).add
      (hv.contMDiff.comp contMDiff_snd)

/-- A squeeze of the line onto an interval about zero, fixed near zero. -/
private theorem exists_squeeze_near_zero {η : ℝ} (hη : 0 < η) :
    ∃ h₀ : ℝ → ℝ, ContDiff ℝ ∞ h₀ ∧ (∀ t, 0 < deriv h₀ t) ∧
      (∀ t, |t| ≤ η / 2 → h₀ t = t) ∧ ∀ t, |h₀ t| < η := by
  obtain ⟨f, hf, hfd, hfl, hfu⟩ := Canon.exists_bounded_squeeze (show η / 2 < η by linarith)
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  refine ⟨fun x => -f (-f x), (hf.comp hf.neg).neg, fun x => ?_, fun t ht => ?_, fun x => ?_⟩
  · have hd : HasDerivAt (fun x => -f (-f x)) (deriv f (-f x) * deriv f x) x :=
      ((hf.differentiable (by simp) (-f x)).hasDerivAt.comp x
        (hf.differentiable (by simp) x).hasDerivAt.neg).neg.congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_pos (hfd _) (hfd _)
  · obtain ⟨h1, h2⟩ := abs_le.1 ht
    simp [hfl t h2, hfl (-t) (by linarith)]
  · rw [abs_lt]
    refine ⟨neg_lt_neg (hfu _), show -f (-f x) < _ from ?_⟩
    rcases le_or_gt (-f x) (η / 2) with hc | hc
    · rw [hfl _ hc]; linarith [hfu x]
    · have := hfm hc
      rw [hfl (η / 2) le_rfl] at this
      linarith

/-- A stretch of the second axis, fixed up to `1`, which reaches past `2 + δ` over `[a, b]`, stays
below `2` outside a margin about it, and below `2 + δ + η` everywhere. -/
private theorem exists_stretch {a b δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ Q : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry Q) ∧ (∀ x y, 0 < deriv (Q x) y) ∧
      (∀ x y, y ≤ 1 → Q x y = y) ∧ (∀ x y, Q x y < 2 + δ + η) ∧
      (∀ x ∈ Icc a b, ∀ s, 1 ≤ s → s ≤ 2 + δ → ∃ y, Q x y = s) ∧
      ∀ x, x ∉ Ioo (a - η) (b + η) → ∀ y, Q x y < 2 := by
  obtain ⟨f, hf, hfd, hfl, hfu⟩ := Canon.exists_bounded_squeeze (show (0 : ℝ) < 1 by norm_num)
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  have hbdd : BddAbove (range f) := ⟨1, by rintro _ ⟨t, rfl⟩; exact (hfu t).le⟩
  set S := ⨆ t, f t
  have hfS : ∀ t, f t < S := fun t =>
    (hfm (lt_add_one t)).trans_le (le_ciSup hbdd (t + 1))
  have hf0 : f 0 = 0 := hfl 0 le_rfl
  have hS : 0 < S := hf0 ▸ hfS 0
  let ρ : ℝ → ℝ := fun x => Real.smoothTransition ((x - (a - η)) / η) *
    Real.smoothTransition ((b + η - x) / η)
  have hρ : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hρ1 : ∀ x, ρ x ≤ 1 := fun x =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  let K : ℝ → ℝ := fun x => (1 + (δ + η / 2) * ρ x) / S
  have hK : ∀ x, 0 < K x := fun x => div_pos (by nlinarith [hρ0 x]) hS
  have hKS : ∀ x, K x * S = 1 + (δ + η / 2) * ρ x := fun x => div_mul_cancel₀ _ hS.ne'
  have hlt : ∀ x t, 1 + K x * f t < 2 + (δ + η / 2) * ρ x := fun x t => by
    nlinarith [mul_lt_mul_of_pos_left (hfS t) (hK x), hKS x]
  refine ⟨fun x y => 1 + K x * f ((y - 1) / K x), ?_, fun x y => ?_, fun x y hy => ?_,
    fun x y => ?_, fun x hx s hs hs' => ?_, fun x hx y => ?_⟩
  · have hKc : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 :=
      ((contDiff_const.add (contDiff_const.mul hρ)).div_const _).comp contDiff_fst
    exact contDiff_const.add (hKc.mul (hf.comp
      ((contDiff_snd.sub contDiff_const).div hKc fun p => (hK p.1).ne')))
  · have hd : HasDerivAt (fun y => 1 + K x * f ((y - 1) / K x))
        (K x * (deriv f ((y - 1) / K x) * (1 / K x))) y :=
      (((hf.differentiable (by simp) _).hasDerivAt.comp y
        (((hasDerivAt_id y).sub_const 1).div_const (K x))).const_mul _).const_add _
    rw [hd.deriv]
    have := hK x
    have := hfd ((y - 1) / K x)
    positivity
  · show 1 + K x * f ((y - 1) / K x) = y
    rw [hfl _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (hK x).le),
      mul_div_cancel₀ _ (hK x).ne']
    ring
  · have := hlt x ((y - 1) / K x)
    nlinarith [hρ1 x, hρ0 x]
  · have hρx : ρ x = 1 := by
      simp only [ρ]
      rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith [hx.1]),
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith [hx.2]), mul_one]
    have hKx := hKS x
    rw [hρx, mul_one] at hKx
    obtain ⟨t₁, ht₁⟩ := exists_lt_of_lt_ciSup (show (s - 1) / K x < S by
      rw [div_lt_iff₀ (hK x), mul_comm, hKx]; linarith)
    have h0 : f 0 ≤ (s - 1) / K x := by
      rw [hf0]; exact div_nonneg (by linarith) (hK x).le
    have h01 : (0 : ℝ) ≤ t₁ := hfm.le_iff_le.1 (h0.trans ht₁.le)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc h01 hf.continuous.continuousOn ⟨h0, ht₁.le⟩
    refine ⟨1 + K x * t, ?_⟩
    show 1 + K x * f ((1 + K x * t - 1) / K x) = s
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hK x).ne', ht, mul_div_cancel₀ _ (hK x).ne']
    ring
  · have hρx : ρ x = 0 := by
      rcases not_and_or.1 hx with hx | hx
      · simp only [ρ]
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (show x - (a - η) ≤ 0 by linarith [not_lt.1 hx]) hη.le), zero_mul]
      · simp only [ρ]
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (show b + η - x ≤ 0 by linarith [not_lt.1 hx]) hη.le), mul_zero]
    have := hlt x ((y - 1) / K x)
    rw [hρx] at this
    linarith

/-- The reparametrisation of space by a stretch and a squeeze is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_reparam {Q : ℝ → ℝ → ℝ} (hQ : ContDiff ℝ ∞ (uncurry Q))
    (hQd : ∀ x y, 0 < deriv (Q x) y) {h₀ : ℝ → ℝ} (hh : ContDiff ℝ ∞ h₀)
    (hhd : ∀ t, 0 < deriv h₀ t) (p : Space) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (fun q : Space => (!₂[q 0, Q (q 0) (q 1), h₀ (q 2)] : Space)) p := by
  let G : Space → Space := fun q => !₂[q 0, Q (q 0) (q 1), h₀ (q 2)]
  let π : Fin 3 → Space →L[ℝ] ℝ := fun k => EuclideanSpace.proj k
  have hG : ContDiff ℝ ∞ G := contDiff_piLp' 2 fun i => by
    fin_cases i
    · exact (π 0).contDiff
    · exact hQ.comp ((π 0).contDiff.prodMk (π 1).contDiff)
    · exact hh.comp (π 2).contDiff
  have hpair : HasFDerivAt (fun q : Space => ((q 0, q 1) : ℝ × ℝ)) ((π 0).prod (π 1)) p :=
    (π 0).hasFDerivAt.prodMk (π 1).hasFDerivAt
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hG.contMDiff.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  have hcomp : ∀ k v, fderiv ℝ G p v k = fderiv ℝ (fun q => G q k) p v := fun k v =>
    (DFunLike.congr_fun ((π k).hasFDerivAt.comp p
      (hG.differentiable (by simp) p).hasFDerivAt).fderiv v).symm
  have hinj : Injective (fderiv ℝ G p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hc : ∀ k, fderiv ℝ (fun q => G q k) p v = 0 := fun k => by rw [← hcomp, hv]; rfl
    have h0 : v 0 = 0 := by
      have := hc 0
      rwa [show (fun q => G q 0) = π 0 from rfl, (π 0).fderiv] at this
    have h2 : v 2 = 0 := by
      have := hc 2
      rw [show (fun q => G q 2) = h₀ ∘ π 2 from rfl,
        ((hh.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp p (π 2).hasFDerivAt).fderiv]
        at this
      have h : v 2 * deriv h₀ (p 2) = 0 := this
      exact (mul_eq_zero.1 h).resolve_right (hhd _).ne'
    have h1 : v 1 = 0 := by
      have := hc 1
      rw [show (fun q => G q 1) = uncurry Q ∘ fun q : Space => ((q 0, q 1) : ℝ × ℝ) from rfl,
        ((hQ.differentiable (by simp) _).hasFDerivAt.comp p hpair).fderiv] at this
      have hd : deriv (Q (p 0)) (p 1) = fderiv ℝ (uncurry Q) (p 0, p 1) (0, 1) :=
        ((hQ.differentiable (by simp) (p 0, p 1)).hasFDerivAt.comp_hasDerivAt (p 1)
          ((hasDerivAt_const (p 1) (p 0)).prodMk (hasDerivAt_id (p 1)))).deriv
      have h : fderiv ℝ (uncurry Q) (p 0, p 1) (v 0, v 1) = 0 := this
      rw [h0, show ((0 : ℝ), v 1) = v 1 • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, ← hd,
        smul_eq_mul] at h
      exact (mul_eq_zero.1 h).resolve_right (hQd _ _).ne'
    ext k
    fin_cases k <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ G p).toLinearMap)).1 hinj⟩

/-- **The chart across the seam at a turnback.**  A chart `ψ` of the half space `y ≤ 2` of the
second piece, the in-collar over the strip `χ` in the window `u < x < v` near its rim, continues
into the out-collar of the first piece to a positive embedding of all of space, stretched by `Q`
and squeezed by `h₀`, which meets a compact set `L` of the first piece exactly in the isolated
part of `L` in the flat rectangle `[0, δ] × [a, b]`. -/
theorem exists_turnbackChart (h : IsGluing W₁ W₂ X j₁ j₂)
    {χ : EuclideanSpace ℝ (Fin 2) → N.carrier}
    (hχ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ χ) (hχi : Injective χ)
    {u a b v ε : ℝ} (hua : u < a) (hab : a ≤ b) (hbv : b < v) (hε : 0 < ε)
    {ψ : Space → W₂.carrier}
    (hψ : ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ ψ {q | q 1 ≤ 2})
    (hψi : InjOn ψ {q | q 1 ≤ 2})
    (hψint : ∀ q, q 1 < 2 → (𝓡∂ 3).IsInteriorPoint (ψ q))
    (hψo : ∀ q : Space, q 1 < 2 → ∀ e : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 1)) = 3,
      Canon.IsPositiveFrame (W₂.toOther.orientation.orient (ψ q)) fun i =>
        Canon.differential (N := W₂.toOther.carrier) (𝓡 3) (Canon.collarModel 2) ψ q
          (EuclideanSpace.single (Fin.cast e i) (1 : ℝ)))
    (hψw : ∀ q, u < q 0 → q 0 < v → 2 - ε < q 1 → q 1 ≤ 2 →
      ψ q = W₂.inCollar (Manifold.halfLineMk (2 - q 1), χ !₂[q 0, q 2]))
    {C L : Set W₁.carrier} {δ : ℝ} (hδ : 0 < δ) (hL : IsCompact L)
    (hC : C = L ∩ (fun p : ℝ × ℝ => W₁.outCollar (Manifold.halfLineMk p.1, χ !₂[p.2, 0])) ''
      (Icc 0 δ ×ˢ Icc a b))
    (hU : ∃ U, IsOpen U ∧ L ∩ U = C) :
    ∃ (φ : Space → X.toOther.carrier) (Q : ℝ → ℝ → ℝ) (h₀ : ℝ → ℝ),
      Canon.Skein.IsPositiveEmbedding X.toOther.orientation φ ∧
      (h₀ 0 = 0 ∧ deriv h₀ 0 = 1) ∧
      (∀ x y, y ≤ 1 → Q x y = y) ∧ (∀ x, StrictMono (Q x) ∧ Continuous (Q x)) ∧
      (∀ q : Space, Q (q 0) (q 1) ≤ 2 →
        φ q = j₂ (ψ !₂[q 0, Q (q 0) (q 1), h₀ (q 2)])) ∧
      (∀ q : Space, 2 ≤ Q (q 0) (q 1) → u < q 0 ∧ q 0 < v ∧
        φ q = j₁ (W₁.outCollar (Manifold.halfLineMk (Q (q 0) (q 1) - 2), χ !₂[q 0, h₀ (q 2)]))) ∧
      (∀ x ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) (2 + δ), 1 ≤ s → ∃ y, Q x y = s) ∧
      (∀ x, x ∉ Ioo u v → ∀ y, Q x y < 2) ∧
      j₁ '' L ∩ range φ = j₁ '' C := by
  obtain ⟨U, hU, hLU⟩ := hU
  -- a box about the rectangle free of the rest of `L`
  let G₁ : ℝ × ℝ × ℝ → W₁.carrier := fun p =>
    W₁.outCollar (Manifold.halfLineMk p.1, χ !₂[p.2.1, p.2.2])
  have hG₁ : Continuous G₁ := W₁.isOpenEmbedding_outCollar.continuous.comp
    ((Manifold.continuous_halfLineMk.comp continuous_fst).prodMk (hχ.contMDiff.continuous.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop))))
  have hrest : IsClosed (L \ U) := (hL.diff hU).isClosed
  obtain ⟨η₁, hη₁, hfree⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := δ)).prod
      ((isCompact_Icc (a := a) (b := b)).prod (isCompact_singleton (x := (0 : ℝ)))))
    |>.exists_thickening_subset_open (hrest.isOpen_compl.preimage hG₁) (by
      rintro ⟨s, x, z⟩ ⟨hs, hx, rfl⟩ hp
      have hm : G₁ (s, x, 0) ∈ C := hC.ge ⟨hp.1, (s, x), ⟨hs, hx⟩, rfl⟩
      exact hp.2 (hLU.ge hm).2)
  set η := min η₁ (min (a - u) (v - b)) / 2 with hη
  have hηpos : 0 < η := half_pos (lt_min hη₁ (lt_min (by linarith) (by linarith)))
  have hη' : η < η₁ ∧ η < a - u ∧ η < v - b := by
    have h1 := min_le_left η₁ (min (a - u) (v - b))
    have h2 := (min_le_right η₁ (min (a - u) (v - b))).trans (min_le_left _ _)
    have h3 := (min_le_right η₁ (min (a - u) (v - b))).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨h₀, hh, hhd, hhid, hhb⟩ := exists_squeeze_near_zero hηpos
  obtain ⟨Q, hQ, hQd, hQ1, hQtop, hQsurj, hQout⟩ :=
    exists_stretch (a := a) (b := b) hδ hηpos
  have hQm : ∀ x, StrictMono (Q x) := fun x => strictMono_of_deriv_pos (hQd x)
  have hwin : ∀ x y, 2 ≤ Q x y → x ∈ Ioo (a - η) (b + η) := fun x y hy =>
    by_contra fun hx => (hQout x hx y).not_ge hy
  have hbox : ∀ x y z, 2 ≤ Q x y → G₁ (Q x y - 2, x, h₀ z) ∉ L \ U := fun x y z hy => by
    obtain ⟨hx1, hx2⟩ := hwin x y hy
    refine hfree (mem_thickening_iff.2 ⟨(min (Q x y - 2) δ, max a (min b x), 0),
      ⟨⟨le_min (by linarith) hδ.le, min_le_right _ _⟩, ⟨le_max_left _ _, max_le
        (by linarith) (min_le_left _ _)⟩, rfl⟩, ?_⟩)
    have hz := hhb z
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_zero]
    refine ⟨?_, ?_, hz.trans hη'.1⟩ <;> rw [abs_lt]
    · rcases le_total (Q x y - 2) δ with hc | hc
      · rw [min_eq_left hc]; constructor <;> linarith
      · rw [min_eq_right hc]; constructor <;> linarith [hQtop x y, hη'.1]
    · rcases le_total b x with hc | hc
      · rw [min_eq_left hc, max_eq_right hab]; constructor <;> linarith [hη'.1]
      · rw [min_eq_right hc]
        rcases le_total a x with hd | hd
        · rw [max_eq_right hd]; constructor <;> linarith
        · rw [max_eq_left hd]; constructor <;> linarith [hη'.1]
  -- the glued chart and its reparametrisation
  let Ψ : Space → X.carrier := fun p => if p 1 ≤ 2 then j₂ (ψ p)
    else j₁ (W₁.outCollar (Manifold.halfLineMk (p 1 - 2), χ !₂[p 0, p 2]))
  let G : Space → Space := fun q => !₂[q 0, Q (q 0) (q 1), h₀ (q 2)]
  let φ : Space → X.toOther.carrier := fun q => X.toOtherPoint (Ψ (G q))
  have hlo : ∀ q : Space, Q (q 0) (q 1) ≤ 2 → φ q = j₂ (ψ (G q)) := fun q hq =>
    congrArg X.toOtherPoint (if_pos (show G q 1 ≤ 2 by simpa [G] using hq))
  have hhi : ∀ q : Space, 2 ≤ Q (q 0) (q 1) →
      φ q = j₁ (W₁.outCollar (Manifold.halfLineMk (Q (q 0) (q 1) - 2),
        χ !₂[q 0, h₀ (q 2)])) := fun q hq => by
    rcases hq.eq_or_lt with he | hlt
    · obtain ⟨hx1, hx2⟩ := hwin _ _ hq
      rw [hlo q he.ge, hψw (G q) (by simp [G]; linarith) (by simp [G]; linarith)
        (by simp [G, ← he]; linarith) (by simp [G, ← he]), ← he]
      simp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← he, sub_self]
      exact ((h.eq_iff _ _).2 ⟨_, rfl, rfl⟩).symm
    · refine congrArg X.toOtherPoint ((if_neg (show ¬ G q 1 ≤ 2 by simpa [G] using hlt)).trans ?_)
      simp [G]
  have hside : ∀ p : Space, p 1 < 2 → ψ p ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun p hp hm => by
    refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hψint p hp) ?_
    show ψ p ∈ (𝓡∂ (2 + 1)).boundary W₂.carrier
    rw [W₂.boundary_eq]
    exact Or.inl hm
  -- the differential of the glued chart
  let ψ' : Space → W₂.toOther.carrier := fun p => W₂.toOtherPoint (ψ p)
  let j₂' : W₂.toOther.carrier → X.toOther.carrier := fun w =>
    X.toOtherPoint (j₂ (W₂.toOtherPoint.symm w))
  have hlow : ∀ p : Space, p 1 < 2 → (X.toOtherPoint ∘ Ψ =ᶠ[𝓝 p] j₂' ∘ ψ') ∧
      IsLocalDiffeomorphAt (𝓡 3) (Canon.collarModel 2) ∞ (j₂' ∘ ψ') p ∧
      Canon.PreservesOrientationAt (Canon.standardOrientation 3) X.toOther.orientation
        (j₂' ∘ ψ') p := fun p hp => by
    have hev : ∀ᶠ r : Space in 𝓝 p, r 1 < 2 :=
      (PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.eventually_lt continuousAt_const hp
    have hframe := hψo p hp (by simp)
    have hor : Canon.PreservesOrientationAt (Canon.standardOrientation 3) W₂.toOther.orientation
        ψ' p := Canon.preservesOrientationAt_of_isPositiveFrame_single hframe
    have hψ' : IsLocalDiffeomorphAt (𝓡 3) (Canon.collarModel 2) ∞ ψ' p := by
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint ?_ (Canon.PreservesOrientation.bijective
          (E := EuclideanSpace ℝ (Fin 3))
          (F := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) hor)
      filter_upwards [hev.eventually_nhds] with r hr
      exact (W₂.toOtherDiffeomorph.contMDiff.contMDiffAt).comp r
        (hψ.contMDiffAt (mem_of_superset hr fun r' (hr' : r' 1 < 2) => le_of_lt hr'))
    have hj : IsLocalDiffeomorphAt (Canon.collarModel 2) (Canon.collarModel 2) ∞ j₂' (ψ' p) := by
      refine (W₂.toOtherDiffeomorph.symm.isLocalDiffeomorph _).comp _ _
        (((h.isLocalDiffeomorphAt_right (ψ p) (hside p hp))).comp _ _
          (X.toOtherDiffeomorph.isLocalDiffeomorph _))
    refine ⟨?_, hψ'.comp _ _ hj, ?_⟩
    · filter_upwards [hev] with r hr
      show X.toOtherPoint (Ψ r) = X.toOtherPoint (j₂ (W₂.toOtherPoint.symm (W₂.toOtherPoint (ψ r))))
      rw [W₂.toOtherPoint.symm_apply_apply]
      exact congrArg _ (if_pos hr.le)
    · exact (IsGluing.preservesOrientationAt_toOtherPoint
        ((h.isLocalDiffeomorphAt_right _ (hside p hp)).mdifferentiableAt (by simp))
        (h.preservesAt_right _ (hside p hp))).comp (f := ψ') (x := p) hor
        (hj.mdifferentiableAt (by simp)) (hψ'.mdifferentiableAt (by simp))
  have hΨ : ∀ q : Space, IsLocalDiffeomorphAt (𝓡 3) (Canon.collarModel 2) ∞
      (X.toOtherPoint ∘ Ψ) (G q) := fun q => by
    rcases lt_or_ge (G q 1) 2 with hp | hp
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hlow _ hp).2.1 (hlow _ hp).1.symm
    · have hw := hwin (q 0) (q 1) (by simpa [G] using hp)
      have hO : {r : Space | u < r 0 ∧ r 0 < v ∧ 2 - ε < r 1} ∈ 𝓝 (G q) :=
        (((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          ((isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
            (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (1 : Fin 3))))).mem_nhds
          ⟨by simp [G]; linarith [hw.1], by simp [G]; linarith [hw.2], by
            show 2 - ε < G q 1; linarith⟩)
      have hB : IsLocalDiffeomorphAt (𝓡 3) (Canon.collarModel 2) ∞
          (X.toOtherPoint ∘ bicollar W₁ W₂ j₁ j₂ ∘ Prod.map id χ ∘ windowCoords) (G q) :=
        (((windowCoords.isLocalDiffeomorph _).comp _ _
          ((((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap (hχ _)))).comp _ _
            (isLocalDiffeomorphAt_bicollar_all h _)).comp _ _
              (X.toOtherDiffeomorph.isLocalDiffeomorph _)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hB ?_
      filter_upwards [hO] with r ⟨hr0, hr1, hr2⟩
      refine congrArg X.toOtherPoint ?_
      show bicollar W₁ W₂ j₁ j₂ (2 - r 1, χ !₂[r 0, r 2]) = Ψ r
      by_cases hr : r 1 ≤ 2
      · rw [h.bicollar_of_nonneg (by linarith), show Ψ r = j₂ (ψ r) from if_pos hr,
          hψw r hr0 hr1 hr2 hr]
      · rw [IsGluing.bicollar_of_nonpos (by linarith [not_le.1 hr]), neg_sub]
        exact (if_neg hr).symm
  have hφ : IsLocalDiffeomorph (𝓡 3) (Canon.collarModel 2) ∞ φ := fun q =>
    (isLocalDiffeomorphAt_reparam hQ hQd hh hhd q).comp (Canon.collarModel 2) X.toOther.carrier
      (g := X.toOtherPoint ∘ Ψ) (hΨ q)
  have horient : Canon.IsOrientationPreserving (Canon.standardOrientation 3)
      X.toOther.orientation φ := fun q => by
    refine Canon.PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hφ y).contMDiffAt.of_le (by simp))
      (fun y _ => ((hφ y).mfderivToContinuousLinearEquiv (by simp)).bijective) (mem_univ 0) ?_
      (mem_univ q)
    have h01 : (0 : Space) 1 < 2 := by simp
    obtain ⟨he, -, ho⟩ := hlow 0 h01
    have hG : G =ᶠ[𝓝 (0 : Space)] id := by
      filter_upwards [(PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.eventually_lt
          continuousAt_const (show (0 : Space) 1 < 1 by simp),
        ((PiLp.continuous_apply 2 _ (2 : Fin 3)).abs.continuousAt.eventually_lt continuousAt_const
          (show |(0 : Space) 2| < η / 2 by simp [hηpos]))] with r hr1 hr2
      ext k
      fin_cases k <;> simp [G, hQ1 _ _ hr1.le, hhid _ hr2.le]
    have hev : φ =ᶠ[𝓝 (0 : Space)] j₂' ∘ ψ' := by
      filter_upwards [hG, he] with r hr hr'
      exact (congrArg (X.toOtherPoint ∘ Ψ) hr).trans hr'
    exact Canon.PreservesOrientationAt.congr ho hev
  have hinj : Injective φ := fun p q hpq => by
    have hG : G p = G q → p = q := fun e => by
      have e0 : p 0 = q 0 := by simpa [G] using congrArg (fun z : Space => z 0) e
      have e1 : Q (p 0) (p 1) = Q (q 0) (q 1) := by
        simpa [G] using congrArg (fun z : Space => z 1) e
      have e2 : h₀ (p 2) = h₀ (q 2) := by simpa [G] using congrArg (fun z : Space => z 2) e
      rw [e0] at e1
      ext k
      fin_cases k
      exacts [e0, (hQm _).injective e1, (strictMono_of_deriv_pos hhd).injective e2]
    have hcross : ∀ {p q : Space}, Q (p 0) (p 1) < 2 → 2 ≤ Q (q 0) (q 1) → φ p ≠ φ q :=
      fun {p q} hp hq e => by
      rw [hlo p hp.le, hhi q hq] at e
      obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 e.symm
      exact hside (G p) (by simpa [G] using hp)
        (hy ▸ ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
    rcases lt_or_ge (Q (p 0) (p 1)) 2 with hp | hp <;>
      rcases lt_or_ge (Q (q 0) (q 1)) 2 with hq | hq
    · rw [hlo p hp.le, hlo q hq.le] at hpq
      exact hG (hψi (by simpa [G] using hp.le) (by simpa [G] using hq.le)
        (h.injective_right hpq))
    · exact absurd hpq (hcross hp hq)
    · exact absurd hpq.symm (hcross hq hp)
    · rw [hhi p hp, hhi q hq] at hpq
      obtain ⟨e1, e2⟩ := Prod.mk.inj (W₁.injective_outCollar (h.injective_left hpq))
      have e1' := congrArg Manifold.halfLineCoord e1
      rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith),
        Manifold.halfLineCoord_mk_of_nonneg (by linarith)] at e1'
      have e3 := hχi e2
      have ea : p 0 = q 0 := by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) e3
      have eb : h₀ (p 2) = h₀ (q 2) := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) e3
      refine hG ?_
      ext k
      fin_cases k <;> simp [G, ea, eb]
      have : Q (p 0) (p 1) = Q (q 0) (q 1) := by linarith
      rwa [ea] at this
  have h00 : h₀ 0 = 0 := hhid 0 (by rw [abs_zero]; exact (half_pos hηpos).le)
  refine ⟨φ, Q, h₀, Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving hφ.contMDiff
      hinj horient, ⟨h00, ?_⟩, hQ1,
    fun x => ⟨hQm x, hQ.continuous.comp (continuous_const.prodMk continuous_id)⟩, hlo,
    fun q hq => ⟨by linarith [(hwin _ _ hq).1], by linarith [(hwin _ _ hq).2], hhi q hq⟩,
    fun x hx s hs hs1 => hQsurj x hx s hs1 hs.2,
    fun x hx y => hQout x (fun hm => hx ⟨by linarith [hm.1], by linarith [hm.2]⟩) y, ?_⟩
  · have e : h₀ =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [Ioo_mem_nhds (show -(η / 2) < 0 by linarith) (half_pos hηpos)] with t ht
      exact hhid t (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
    rw [e.deriv_eq, deriv_id]
  · ext x
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, q, hq⟩
      refine mem_image_of_mem j₁ ?_
      rcases lt_or_ge (Q (q 0) (q 1)) 2 with hc | hc
      · rw [hlo q hc.le] at hq
        obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 hq.symm
        exact absurd (hy ▸ ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
          (hside (G q) (by simpa [G] using hc))
      · rw [hhi q hc] at hq
        have hGw : G₁ (Q (q 0) (q 1) - 2, q 0, h₀ (q 2)) = w := h.injective_left hq
        have hwU : w ∈ U := by_contra fun hn =>
          hbox (q 0) (q 1) (q 2) hc (by rw [hGw]; exact ⟨hw, hn⟩)
        exact hLU.le ⟨hw, hwU⟩
    · rintro ⟨w, hw, rfl⟩
      rw [hC] at hw
      obtain ⟨hwL, ⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := hw
      refine ⟨mem_image_of_mem j₁ hwL, ?_⟩
      obtain ⟨y, hy⟩ := hQsurj t ht (s + 2) (by linarith [hs.1]) (by linarith [hs.2])
      refine ⟨!₂[t, y, 0], ?_⟩
      rw [hhi _ (by simp [hy]; exact hs.1)]
      simp [hy, h00]

end BordismB
