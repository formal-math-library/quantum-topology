/-
Bands bent to a given vector.
-/
import Canon.Bridge.Proofs.CGP.DrawingEmbedding
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Bridge.Proofs.CGP.State.Realises
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.DGGPR.Proofs.ClosedInvariant.TradePicture
import Canon.Other.Proofs.Knot.Framed.Framing
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Bands bent to a given vector

Where a constant vector completes the directions and normals of a drawing in space to positive
frames and no coupon is, the side vectors of a normal form can be bent to it.  A framing of a
closed curve can likewise be turned a right angle and bent to such a vector by a homotopy of
framings.

## Main results

* `DGGPR.Spanning.exists_realisation_bent`: drawings.
* `DGGPR.Spanning.exists_framing_bent`: closed curves.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Function
open RibbonSkein.OtherBridge (chartOfDrawing frame3 isPositiveFrame_frame3_euclidean_iff)
open Canon (IsPositiveFrame IsFraming AreFramingsHomotopic)
open Canon.Skein (RibbonPicture)
open CGP (det3_combination_middle)

noncomputable section

universe v u

namespace DGGPR.Spanning

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Bands of a drawing bent to a vector** where a weight is one. -/
theorem exists_realisation_bent
    (P : InManifold.Drawing C (Manifold.Orientation.euclidean 3)) (R : P.diagram.Realisation)
    {c : E3 → ℝ} (hc : ContDiff ℝ ∞ c) (hc01 : ∀ x, c x ∈ Icc (0 : ℝ) 1) (w : E3)
    (hpos : ∀ z ∈ P.graph.strands, 0 < c z.1 →
      IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun z.1)
        (frame3 (x := z.1) z.2.1 w z.2.2.1))
    (hcoupon : ∀ k ∈ P.graph.coupons, ∀ q, c (k.1 q) = 0) :
    ∃ R' : P.diagram.Realisation, ∀ q ∈ (RibbonPicture.ofGraph (R'.embedded
        P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1).ribbons,
      c q.framed.proj = 1 → (q.framed.2 : E3) = w := by
  set Φ := chartOfDrawing P
  set Q := P.diagram.support
  have hQ : IsCompact Q := (isCompact_iUnion fun ρ => isCompact_Icc.image
    (P.diagram.strand_contDiff ρ).continuous).union (isCompact_iUnion fun k =>
      (isCompact_Icc.prod isCompact_Icc).image (P.diagram.plaque_contDiff k).continuous)
  obtain ⟨L, hL, hQL, hLN⟩ := exists_compact_between hQ P.isOpen_nhd P.support_subset_nhd
  obtain ⟨lam, hl0, hl1, hl⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℝ × ℝ × ℝ) (n := ⊤)
    isOpen_interior.isClosed_compl hQ.isClosed (disjoint_left.2 fun p hp hpQ => hp (hQL hpQ))
  have hls : ContDiff ℝ ∞ lam := contMDiff_iff_contDiff.1 lam.contMDiff
  have hchart : ContDiffOn ℝ ∞ P.chart P.nhd := contMDiffOn_iff_contDiffOn.1 P.contMDiffOn_chart
  set v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => Φ.pull (P.chart p) w with hvdef
  have hv : ContDiffOn ℝ ∞ v P.nhd := by
    have hi : ContDiffOn ℝ ∞ Φ.inv Φ.image := contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_inv
    have h := ((hi.fderiv_of_isOpen (m := ∞) Φ.isOpen_image (by simp)).clm_apply
      (contDiffOn_const (c := w))).comp hchart fun p hp => mem_image_of_mem _ hp
    refine h.congr fun p _ => ?_
    simp only [v, RibbonSkein.OtherBridge.SpaceChart.pull, mfderiv_eq_fderiv, comp_apply]
  set a : ℝ × ℝ × ℝ → ℝ := fun p => lam p * c (P.chart p) with hadef
  have hzero : ∀ p, p ∉ L → lam p = 0 := fun p hp => hl0 fun h => hp (interior_subset h)
  have ha : ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ fun p => a p • v p := by
    constructor <;> refine contDiff_iff_contDiffAt.2 fun p => ?_
    all_goals by_cases hp : p ∈ L
    · exact hls.contDiffAt.mul (hc.contDiffAt.comp p
        (hchart.contDiffAt (P.isOpen_nhd.mem_nhds (hLN hp))))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hp] with q hq
      simp [a, hzero q hq]
    · exact (hls.contDiffAt.mul (hc.contDiffAt.comp p
        (hchart.contDiffAt (P.isOpen_nhd.mem_nhds (hLN hp))))).smul
          (hv.contDiffAt (P.isOpen_nhd.mem_nhds (hLN hp)))
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hp] with q hq
      simp [a, hzero q hq]
  let side' : Fin P.diagram.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun ρ s =>
    (1 - a (P.diagram.strand ρ s)) • R.side ρ s +
      a (P.diagram.strand ρ s) • v (P.diagram.strand ρ s)
  have hin : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, P.diagram.strand ρ s ∈ Q := fun ρ s hs =>
    P.diagram.strand_mem_support_or ρ (Or.inr hs)
  have haQ : ∀ p ∈ Q, a p = c (P.chart p) := fun p hp => by
    simp only [a, hl1 hp, Pi.one_apply, one_mul]
  let R' : P.diagram.Realisation :=
    { g := R.g
      side := side'
      isSquareShear := R.isSquareShear
      side_contDiff := fun ρ => ((contDiff_const.sub
        (ha.1.comp (P.diagram.strand_contDiff ρ))).smul (R.side_contDiff ρ)).add
          (ha.2.comp (P.diagram.strand_contDiff ρ))
      side_periodic := fun ρ hρ s => by
        simp only [side', R.side_periodic ρ hρ s, (P.diagram.annular_periodic ρ hρ).1 s]
      side_pos := fun ρ s hs => by
        simp only [side', det3_combination_middle, haQ _ (hin ρ s hs)]
        set p := P.diagram.strand ρ s with hp
        rcases (hc01 (P.chart p)).1.eq_or_lt with h0 | h0
        · rw [← h0]
          simpa using R.side_pos ρ s hs
        have hN : p ∈ P.nhd := P.support_subset_nhd (hin ρ s hs)
        have hm : (⟨P.chart p, Φ.push p ((1 * outward (P.diagram.graph.dir ρ)) •
            deriv (P.diagram.strand ρ) s), Φ.push p ((1 : ℝ) • P.diagram.framing ρ s +
              (0 : ℝ) • deriv (P.diagram.strand ρ) s), P.diagram.colouring.ribbon ρ⟩ :
            Σ x : E3, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ P.graph.strands :=
          ⟨_, ⟨ρ, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
        have hd := (Φ.isPositiveFrame_iff (x := P.chart p) (mem_image_of_mem _ hN) _ w _).1
          (hpos _ hm h0)
        rw [show Φ.pull (P.chart p) _ = (1 * outward (P.diagram.graph.dir ρ)) •
            deriv (P.diagram.strand ρ) s from Φ.pull_push hN _,
          show Φ.pull (P.chart p) (Φ.push p ((1 : ℝ) • P.diagram.framing ρ s +
              (0 : ℝ) • deriv (P.diagram.strand ρ) s)) =
            (1 : ℝ) • P.diagram.framing ρ s + (0 : ℝ) • deriv (P.diagram.strand ρ) s from
              Φ.pull_push hN _, one_mul, one_smul, zero_smul, add_zero] at hd
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [(hc01 (P.chart p)).2])
          (R.side_pos ρ s hs).le) (mul_pos h0 hd)
      side_leg := fun ℓ => by
        obtain ⟨b, hb, h⟩ := R.side_leg ℓ
        refine ⟨b, hb, ?_⟩
        rw [← h]
        set p := P.diagram.strand (P.diagram.graph.legEnd ℓ).1
          (level (P.diagram.graph.legEnd ℓ).2) with hp
        have hleg : p = P.diagram.plaque ℓ.coupon (P.diagram.legBase ℓ) :=
          P.diagram.strand_legEnd ℓ
        have h0 : c (P.chart p) = 0 := by
          rw [hleg]
          exact hcoupon (fun q : unitSquare => P.chart (P.diagram.plaque ℓ.coupon q),
            Arrow.mk (P.diagram.colouring.coupon ℓ.coupon))
            ⟨_, ⟨ℓ.coupon, rfl⟩, rfl, .refl _⟩ ⟨_, P.diagram.legBase_mem_unitSquare ℓ⟩
        have hpQ : p ∈ Q := hleg ▸ Or.inr (mem_iUnion.2 ⟨ℓ.coupon,
          mem_image_of_mem _ (P.diagram.legBase_mem_unitSquare ℓ)⟩)
        show (1 - a p) • _ + a p • _ = _
        rw [haQ p hpQ, h0]
        simp }
  refine ⟨R', ?_⟩
  rintro _ ⟨e, t, ht, r, -, rfl⟩ h1
  have hb := R'.band_embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty e t
  set ρ := R'.strandRibbon P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty e
  set s := dirParam (P.diagram.graph.dir ρ) t
  have hpar := R'.isParam_embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty ht
  have hsQ : P.diagram.strand ρ s ∈ Q := P.diagram.strand_mem_support_or ρ hpar
  have h1' : c (P.chart (P.diagram.strand ρ s)) = 1 := (congrArg c
    (R'.curve_embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
      P.diagram.not_isFree_empty e t)).symm.trans h1
  refine (congrArg (fun b : TangentBundle (𝓡 3) E3 => (b.2 : E3)) hb).trans ?_
  show Φ.push (P.diagram.strand ρ s) (side' ρ s) = w
  simp only [side', haQ _ hsQ, h1', sub_self, zero_smul, zero_add, one_smul, v]
  have h2 := Φ.push_pull (x := P.chart (P.diagram.strand ρ s))
    (mem_image_of_mem _ (P.support_subset_nhd hsQ)) w
  rwa [show Φ.inv (P.chart (P.diagram.strand ρ s)) = P.diagram.strand ρ s from
    Φ.inv_chart (P.support_subset_nhd hsQ)] at h2

/-- **A framing turned a right angle and bent to a vector** where a weight is one; the turned
framing, the velocity and the given framing stay a positive frame. -/
theorem exists_framing_bent {γ ν : ℝ → E3} (hγ : ContDiff ℝ ∞ γ) (hper : Periodic γ 1)
    (hne : ∀ t, deriv γ t ≠ 0) (hν : IsFraming γ ν) {c : E3 → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc01 : ∀ x, c x ∈ Icc (0 : ℝ) 1) (w : E3)
    (hpos : ∀ t, 0 < c (γ t) → IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun (γ t))
      (frame3 (x := γ t) (deriv γ t) w (ν t))) :
    ∃ ν' : ℝ → E3, IsFraming γ ν' ∧ AreFramingsHomotopic γ ν ν' ∧
      (∀ t, c (γ t) = 1 → ν' t = w) ∧
      ∀ t, IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun (γ t))
        (frame3 (x := γ t) (deriv γ t) (ν' t) (ν t)) := by
  let x : E3 → E3 → E3 := fun a b => !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2,
    a 0 * b 1 - a 1 * b 0]
  let d : E3 → E3 → E3 → ℝ := fun a b e => a 0 * (b 1 * e 2 - b 2 * e 1) -
    a 1 * (b 0 * e 2 - b 2 * e 0) + a 2 * (b 0 * e 1 - b 1 * e 0)
  let ν' : ℝ → E3 := fun t => (1 - c (γ t)) • x (ν t) (deriv γ t) + c (γ t) • w
  have hdγ : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hsm : ContDiff ℝ ∞ ν' := by
    have hx : ContDiff ℝ ∞ fun t => x (ν t) (deriv γ t) := by
      have h1 := contDiff_euclidean.1 hν.smooth
      have h2 := contDiff_euclidean.1 hdγ
      refine contDiff_euclidean.2 fun k => ?_
      fin_cases k
      · simpa [x] using ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
      · simpa [x] using ((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))
      · simpa [x] using ((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))
    exact ((contDiff_const.sub (hc.comp hγ)).smul hx).add ((hc.comp hγ).smul contDiff_const)
  have hdper : Periodic (deriv γ) 1 := fun t => by
    rw [← deriv_comp_add_const, show (fun u => γ (u + 1)) = γ from funext hper]
  -- the cross product is a positive turn
  have hcross : ∀ t, 0 < d (deriv γ t) (x (ν t) (deriv γ t)) (ν t) := fun t => by
    set a := deriv γ t with ha
    set e := ν t with he
    have h : d a (x e a) e = (e 1 * a 2 - e 2 * a 1) ^ 2 + (e 2 * a 0 - e 0 * a 2) ^ 2 +
        (e 0 * a 1 - e 1 * a 0) ^ 2 := by
      simp [d, x]
      ring
    rw [h]
    rcases (add_nonneg (add_nonneg (sq_nonneg (e 1 * a 2 - e 2 * a 1))
      (sq_nonneg (e 2 * a 0 - e 0 * a 2))) (sq_nonneg (e 0 * a 1 - e 1 * a 0))).eq_or_lt with
      h0 | h0
    swap
    · exact h0
    exfalso
    have z1 : e 1 * a 2 = e 2 * a 1 := by nlinarith [h0]
    have z2 : e 2 * a 0 = e 0 * a 2 := by nlinarith [h0]
    have z3 : e 0 * a 1 = e 1 * a 0 := by nlinarith [h0]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact hne t (by ext i; simpa using h i)
    have key : ∀ k, e k = e i / a i * a k := fun k => by
      field_simp
      fin_cases i <;> fin_cases k <;> simp at * <;> linarith
    exact hν.ne_smul_deriv t (e i / a i) (by ext k; simpa using key k)
  have hd : ∀ t, 0 < d (deriv γ t) (ν' t) (ν t) := fun t => by
    have h : d (deriv γ t) (ν' t) (ν t) =
        (1 - c (γ t)) * d (deriv γ t) (x (ν t) (deriv γ t)) (ν t) +
          c (γ t) * d (deriv γ t) w (ν t) := by
      simp [d, ν']
      ring
    rw [h]
    rcases (hc01 (γ t)).1.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hcross t
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [(hc01 (γ t)).2]) (hcross t).le)
        (mul_pos h0 ((isPositiveFrame_frame3_euclidean_iff _ _ _ _).1 (hpos t h0)))
  have hframing : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → IsFraming γ fun t => a • ν t + b • ν' t :=
    fun a b hab => by
    refine ⟨(hν.smooth.const_smul a).add (hsm.const_smul b), fun t => ?_, fun t k e => ?_⟩
    · simp only [ν', hν.periodic t, hper t, hdper t]
    have ha : a * d (deriv γ t) (ν' t) (ν t) = 0 := by
      have := congrArg (fun u => d (deriv γ t) (ν' t) u) e
      simp only [d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
    have hb : b * d (deriv γ t) (ν' t) (ν t) = 0 := by
      have := congrArg (fun u => d (deriv γ t) u (ν t)) e
      simp only [d, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
    rcases hab with h | h
    exacts [h ((mul_eq_zero.1 ha).resolve_right (hd t).ne'),
      h ((mul_eq_zero.1 hb).resolve_right (hd t).ne')]
  refine ⟨ν', ?_, ⟨fun u t => Real.cos (Real.pi / 2 * u) • ν t +
    Real.sin (Real.pi / 2 * u) • ν' t, ?_, fun u => hframing _ _ ?_, by simp, by simp⟩,
    fun t h => by simp [ν', h], fun t => (isPositiveFrame_frame3_euclidean_iff _ _ _ _).2 (hd t)⟩
  · simpa using hframing 0 1 (Or.inr one_ne_zero)
  · exact ((Real.contDiff_cos.comp (contDiff_fst.const_smul (Real.pi / 2))).smul
      (hν.smooth.comp contDiff_snd)).add
      ((Real.contDiff_sin.comp (contDiff_fst.const_smul (Real.pi / 2))).smul
        (hsm.comp contDiff_snd))
  · by_contra h
    push Not at h
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * u), h.1, h.2]

end DGGPR.Spanning

end
