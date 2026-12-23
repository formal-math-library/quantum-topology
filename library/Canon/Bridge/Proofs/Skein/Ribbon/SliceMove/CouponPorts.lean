import Canon.Bridge.Proofs.Skein.Ribbon.SpaceMove
import Canon.Bridge.Proofs.Skein.Ribbon.Arcs
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples

/-!
# Ribbons at flat coupons

Where a graph shows a flat coupon in an embedded space, the square of the coupon has there the
derivative of the rectangle, and a ribbon that reaches the coupon points vertically.

## Main results

* `RibbonSkein.OtherBridge.differential_coupon_of_flat`.
* `RibbonSkein.OtherBridge.exists_direction_eq_at_coupon`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation differential)
open Canon.Skein (RibbonPoint SpacePicture IsPositiveEmbedding flatCoupon)
open Canon.Skein.RibbonExamples (contDiff_flatCoupon differential_flatCoupon)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Where the ribbons are arcs their directions do not vanish. -/
theorem HasArcs.direction_ne_zero {Q : SpacePicture κ Coupon} (h : HasArcs Q univ)
    {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hd : d ∈ Q.ribbons) : (d.direction.2 :
        (EuclideanSpace ℝ (Fin 3))) ≠ 0 := by
  obtain ⟨γ, J, _, -, h0, hne, -, -, hJ, -, -, -, -, -, hdir⟩ :=
    h d.framed.proj ⟨d, hd, rfl⟩ (mem_univ _)
  obtain ⟨r, hr, he⟩ := hdir d hd 0 hJ h0.symm
  exact fun e => smul_ne_zero hr hne (he.symm.trans e)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : (EuclideanSpace ℝ (Fin 3)) → M} {T : ClosedEmbeddedRibbonGraph
      κ Coupon I M}
  {k : Fin T.1.numCoupons} {c : (EuclideanSpace ℝ (Fin 3))} {r h : ℝ}

/-- A coupon shown as a flat square has there the derivative of the rectangle. -/
theorem differential_coupon_of_flat (hφ : IsPositiveEmbedding o φ)
    (he : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon k p = φ (flatCoupon c r h p)) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (v : ℝ × ℝ) :
    differential 𝓘(ℝ, ℝ × ℝ) I (T.1.coupon k) p v =
      mfderiv (𝓡 3) I φ (flatCoupon c r h p) ((r * v.1) • ((EuclideanSpace.single (0 : Fin 3) (1 :
          ℝ) : (EuclideanSpace ℝ (Fin 3)))) + (h * v.2) • ((EuclideanSpace.single (1 : Fin 3) (1 :
              ℝ) : (EuclideanSpace ℝ (Fin 3))))) := by
  have hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ × ℝ) 1) p := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt, Icc_prod_eq]
    exact ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) p
      (by rwa [Icc_prod_eq] at hp)
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (flatCoupon c r h) p :=
    ((contDiff_flatCoupon c r h).differentiable (by simp) p).mdifferentiableAt
  have hφ' : MDifferentiableAt (𝓡 3) I φ (flatCoupon c r h p) :=
    hφ.2.1.mdifferentiableAt (by simp)
  rw [← differential_flatCoupon c r h p v, differential, differential,
    ← mfderivWithin_eq_mfderiv hs ((T.1.smooth_coupon k p).mdifferentiableAt (by simp)),
    mfderivWithin_congr (f := φ ∘ flatCoupon c r h) he (he p hp),
    mfderivWithin_eq_mfderiv hs (hφ'.comp p hf), mfderiv_comp p hφ' hf]
  rfl

/-- A ribbon that reaches a flat coupon points vertically. -/
theorem exists_direction_eq_at_coupon (hφ : IsPositiveEmbedding o φ)
    (he : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon k p = φ (flatCoupon c r h p)) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) {d : RibbonPoint κ (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hd : d ∈ (spacePicture φ T).ribbons) (hdp : d.framed.proj = flatCoupon c r h p) :
    ∃ a : ℝ, (d.direction.2 : (EuclideanSpace ℝ (Fin 3)))
        = a • ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) := by
  obtain ⟨e, t, ht, s, -, hcurve, -, -, hdir⟩ := exists_param_of_mem_ribbons hd
  rw [direction_proj_of_mem_ribbons hφ.1.injective hd, hdp] at hdir
  have hmem : T.1.curve e t ∈ T.1.coupon k '' Icc (0 : ℝ × ℝ) 1 :=
    ⟨p, hp, by rw [hcurve, hdp, he p hp]⟩
  rcases e with i | i
  · exact absurd hmem (T.1.loop_notMem_coupon i t k)
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
    rcases ht.1.eq_or_lt with h0 | h0
    · exact ⟨0, by simp [← h0]⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · exact ⟨1, by simp [h1]⟩
    exact absurd hmem (T.1.edge_notMem_coupon i t ⟨h0, h1⟩ k)
  rcases hx : T.1.endpoint (i, b) with ⟨k', p'⟩ | j
  swap
  · exact Fin.elim0 (Fin.cast T.2 j)
  obtain ⟨-, -, hproj, a, _, -, -, hvel, -⟩ := T.1.attached i b k' p' hx
  obtain ⟨rfl, rfl⟩ : k' = k ∧ (T.1.label k').portPoint p' = p :=
    Prod.mk.inj (T.1.injOn_coupon (x₁ := (k', (T.1.label k').portPoint p')) (x₂ := (k, p))
      ((T.1.label k').portPoint_mem p') hp
      (show T.1.coupon k' _ = T.1.coupon k p from
        hproj.symm.trans ((hcurve.trans (congrArg φ hdp)).trans (he p hp).symm)))
  refine ⟨s * a * h, (hφ.bijective_mfderiv (flatCoupon c r h ((T.1.label k').portPoint p'))).1
    (hdir.trans ?_)⟩
  rw [show T.1.velocity (.inr i) ((b : ℕ) : ℝ) = _ from hvel,
    differential_coupon_of_flat hφ he hp]
  exact ((smul_smul s a _).trans ((mfderiv (𝓡 3) I φ _).map_smul (s * a) _).symm).trans
    (congrArg _ (show (s * a) • ((r * ((0 : ℝ), (1 : ℝ)).1) • ((EuclideanSpace.single (0 : Fin 3)
        (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) + (h * ((0 : ℝ), (1 : ℝ)).2) •
            ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3))))) =
      (s * a * h) • ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : (EuclideanSpace ℝ (Fin 3)))) by
          simp [mul_smul]))

end RibbonSkein.OtherBridge
