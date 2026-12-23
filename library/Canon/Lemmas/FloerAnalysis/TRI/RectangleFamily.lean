/-
Families of nearly symmetric structures over the rectangles of every height.
-/
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCorners

/-!
# Families over rectangles

A family over rectangles gives a nearly symmetric structure for every height `h > 0` and every
point of the disc other than the vertices `-i`, `-1`, `heightPoint h`, `i`, smoothly in both, and
is near each vertex the path of that vertex in its coordinate, on discs whose radius may be taken
the same for heights in a compact interval.  On such an interval it is tamed with one constant.

The other degeneration, `h → 0`, is the plumbing of two triangle families in the flipped
coordinates of `TRI/RectangleFlip`: `flippedFamily`.

## Main definitions

* `FloerAnalysis.IsRectangleFamily`: families over rectangles.
* `FloerAnalysis.flippedFamily`: the model for small heights.

## Main results

* `FloerAnalysis.IsRectangleFamily.exists_isTamedField`: taming on compact intervals.
-/

open Complex Set Metric Function HeegaardFloer SymmetricProductSpace
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The family over the rectangle of height `h` plumbed, in the flipped coordinates, from the
triangle family `F₃` of the middle two inputs and the family `F₄` of the third triangle. -/
def flippedFamily {α : Type*} (h : ℝ) (F₃ F₄ : ℂ → α) (z : ℂ) : α :=
  plumb (dualModulus (h / 2)) F₃ (fun ζ => F₄ (-I * ζ))
    (stripShift (dualModulus (h / 2)) (I * z))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- A family of nearly symmetric structures over the rectangles of all positive heights with the
paths `P k` at the vertices, the coordinate at the third moved by `δ`. -/
structure IsRectangleFamily (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (δ : ℝ → ℝ) (J : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop where
  /-- It is smooth in the height and the point. -/
  smooth : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
    (fun a : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (rectangleDomain ×ˢ univ)
  /-- Its values are nearly symmetric. -/
  nearlySymmetric : ∀ p ∈ rectangleDomain,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J p
  /-- The translations of the coordinate at the third vertex depend smoothly on the height. -/
  shift_smooth : ContDiffOn ℝ ∞ δ (Ioi 0)
  /-- Near each vertex it is the path of the vertex, uniformly on compact intervals of heights. -/
  corners : ∀ a b : ℝ, 0 < a → ∃ ε > 0, ∀ h ∈ Icc a b, ∀ (k : Fin 4) (z : ℂ),
    (h, z) ∈ rectangleDomain → ‖z - rectangleCorner h k‖ < ε →
      J (h, z) = P k (rectangleAbscissa δ h k z)

variable [CompactSpace S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    fun x : SymmetricProductSpace S d => TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {V : Set (SymmetricProductSpace S d)}
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {δ : ℝ → ℝ} {J : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **On a compact interval of positive heights a family over rectangles is tamed with one
constant.** -/
theorem IsRectangleFamily.exists_isTamedField (hJ : IsRectangleFamily V g P δ J)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (I * v) (I * w) = g.inner p v w)
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P k)) (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Icc a b, ∀ z, (h, z) ∈ rectangleDomain →
      IsTamedField g G V C (J (h, z)) := by
  obtain ⟨ε₀, hε₀, -, habs⟩ :=
    exists_radius_rectangleAbscissa (b := b) ha
      (hJ.shift_smooth.mono fun h hh => lt_of_lt_of_le ha hh.1)
  obtain ⟨ε₁, hε₁, hcor⟩ := hJ.corners a b ha
  set ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  set K : Set (ℝ × ℂ) := (Icc a b ×ˢ closedBall 0 1) ∩
    {p | ∀ k, ε ≤ ‖p.2 - rectangleCorner p.1 k‖} with hKdef
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod (isCompact_closedBall 0 1)).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const
      (continuous_snd.sub ((contDiff_rectangleCorner k).continuous.comp continuous_fst)).norm
  have hKsub : K ⊆ rectangleDomain := by
    rintro p ⟨⟨hp, hz⟩, hd⟩
    refine ⟨ha.trans_le hp.1, hz, fun hv => ?_⟩
    rw [rectangleCorners_eq] at hv
    obtain ⟨k, hk⟩ := hv
    have := hd k
    rw [hk, sub_self, norm_zero] at this
    exact this.not_gt hε
  obtain ⟨C, hC0, hC⟩ := exists_isTamedField_of_isCompact g G hV hdiag hg hK (J := J)
    (hJ.smooth.continuousOn.mono (prod_mono hKsub subset_rfl))
    (fun p hp => (hJ.nearlySymmetric p (hKsub hp)).2.1 0 (left_mem_Icc.2 zero_le_one))
    fun p hp => (hJ.nearlySymmetric p (hKsub hp)).2.2 0 (left_mem_Icc.2 zero_le_one)
  choose Cp hCp0 hCp using fun k => exists_isTamedField_of_path g G hV hdiag hg (hP k)
  refine ⟨C + ∑ k, Cp k, add_pos_of_pos_of_nonneg hC0 (Finset.sum_nonneg fun k _ => (hCp0 k).le),
    fun h hh z hp => ?_⟩
  by_cases hd : ∀ k, ε ≤ ‖z - rectangleCorner h k‖
  · exact (hC (h, z) ⟨⟨hh, hp.2.1⟩, hd⟩).mono
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (hCp0 k).le))
  · obtain ⟨k, hk⟩ := not_forall.1 hd
    rw [not_le] at hk
    have hk0 : ‖z - rectangleCorner h k‖ < 2 * ε₀ :=
      hk.trans_le ((min_le_left _ _).trans (by linarith))
    rw [hcor h hh k z hp (hk.trans_le (min_le_right _ _))]
    exact (hCp k _ ((habs k).2 (h, z) hp hh hk0)).mono (le_add_of_nonneg_of_le hC0.le
      (Finset.single_le_sum (fun j _ => (hCp0 j).le) (Finset.mem_univ k)))

end FloerAnalysis
