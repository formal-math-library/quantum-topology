/-
Closed surfaces in the ball cross the centre circle of `S¹ × S` an even number of times.
-/
import Canon.Lemmas.FurtherNotions.CrossedCircles
import Canon.Sutured.Models.ClosureLoops

/-!
# Closed surfaces in the ball and the centre circle

The ball lies in `S¹ × S` as the product of a disc and an arc, and the circle over the centre of the
disc runs through it.  A closed surface in the ball that is transverse to this circle crosses it
where its projection to the disc takes the regular value `0`, hence an even number of times.

## Main results

* `FurtherNotions.CurveCrossing.even_ncard_crossings_centre`: crossings with the centre circle.
-/

open scoped Manifold ContDiff
open Set Module Topology Function Manifold Sutured.Test

noncomputable section

namespace FurtherNotions.CurveCrossing

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {e : ℂ → S}

/-- A closed surface in the ball that is transverse to the circle over the centre of the disc
crosses it an even number of times. -/
theorem even_ncard_crossings_centre (he : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ e) (hinj : Injective e)
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [T2Space F] (f : C^∞⟮𝓡 2, F; 𝓡∂ 3, ClosedBall 3⟯)
    (hf : range f ⊆ drumSmoothSet) {n : ℕ} {L : Knot.Link (𝓡∂ 3) (CircleTimes S) n}
    (hL : L.carrier = range (productLoop (e 0)))
    (h : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡∂ 3) (ballInclusion e ∘ f) (L k)) :
    Even ((ballInclusion e ∘ f) ⁻¹' range (productLoop (e 0))).ncard := by
  let q : CircleTimes S → S := fun y => (circleTimesCoord y).2
  have hq : ContMDiff (𝓡∂ 3) (𝓡∂ 2) ∞ q := contMDiff_snd.comp contMDiff_circleTimesCoord
  let ι : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let g : F → ℂ := fun x => (drumCoord (f x).val).1
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g := fun x =>
    (contDiff_fst.contMDiff.contMDiffAt.comp (f x) (contMDiffAt_drumCoord (hf ⟨x, rfl⟩))).comp x
      f.contMDiff.contMDiffAt
  have hbf : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (ballInclusion e ∘ f) := fun x =>
    (contMDiffAt_ballInclusion he (hf ⟨x, rfl⟩)).comp x f.contMDiff.contMDiffAt
  have hqg : q ∘ ballInclusion e ∘ f = e ∘ g := funext fun x => by
    simp [q, g, ballInclusion, drumInclusion]
  have hmem (x : F) : (ballInclusion e ∘ f) x ∈ range (productLoop (e 0)) ↔ g x = 0 := by
    rw [range_productLoop]
    exact (Eq.congr_left (congrFun hqg x)).trans hinj.eq_iff
  have hpre : (ballInclusion e ∘ f) ⁻¹' range (productLoop (e 0)) = (ι ∘ g) ⁻¹' {0} := by
    ext x
    exact (hmem x).trans ι.map_eq_zero_iff.symm
  rw [hpre]
  refine even_ncard_preimage_regular (ι.contDiff.contMDiff.comp hg) fun x hx => ?_
  have hx0 : g x = 0 := ι.map_eq_zero_iff.1 hx
  obtain ⟨k, t, ht⟩ := mem_iUnion.1 (hL.superset ((hmem x).2 hx0))
  let y : CircleTimes S := (ballInclusion e ∘ f) x
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 3) (𝓡∂ 2) q y
  let B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (L k) t
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 2) (𝓡∂ 3) (ballInclusion e ∘ f) x
  let E : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) e (g x)
  let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g x
  have hA : Surjective A := by
    have h1 : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ fun s : S => circleTimesMk ((circleTimesCoord y).1, s) :=
      contMDiff_circleTimesMk.comp (contMDiff_const.prodMk contMDiff_id)
    have hy : circleTimesMk ((circleTimesCoord y).1, (circleTimesCoord y).2) = y :=
      circleTimesMk_coord y
    have h2 := mfderiv_comp (circleTimesCoord y).2 (hq.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))
    rw [show (q ∘ fun s : S => circleTimesMk ((circleTimesCoord y).1, s)) = id from
      funext fun s => by simp [q], mfderiv_id, hy] at h2
    exact fun v => ⟨_, (DFunLike.congr_fun h2 v).symm⟩
  have hAB (r : ℝ) : A (B r) = 0 := by
    have h2 := mfderiv_comp t (hq.mdifferentiableAt (by simp))
      ((L.contMDiff k).mdifferentiableAt (by simp))
    rw [show q ∘ L k = fun _ => e 0 from funext fun s => by
      have h3 := hL.subset (mem_iUnion.2 ⟨k, s, rfl⟩)
      rwa [range_productLoop] at h3, mfderiv_const, ht] at h2
    exact (DFunLike.congr_fun h2 r).symm
  have hADE : A ∘L D = E ∘L G := by
    have h1 := mfderiv_comp x (hq.mdifferentiableAt (by simp)) (hbf.mdifferentiableAt (by simp))
    rw [hqg, mfderiv_comp x (he.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))] at h1
    exact h1.symm
  have hEG : Surjective (E ∘L G) := fun u => by
    obtain ⟨V, hV⟩ := hA u
    obtain ⟨⟨v, r⟩, hvr⟩ := h k x t ht.symm V
    refine ⟨v, ?_⟩
    rw [← hADE, ← hV, ← show D v + B r = V from hvr, map_add, hAB, add_zero]
    rfl
  have hG : Injective G := Injective.of_comp (f := E)
    ((LinearMap.injective_iff_surjective (f := (E ∘L G).toLinearMap)).2 hEG)
  have hfd : fderiv ℝ ((ι ∘ g) ∘ (extChartAt (𝓡 2) x).symm) (extChartAt (𝓡 2) x x) =
      (ι : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L G := by
    have h1 : HasFDerivWithinAt (g ∘ (extChartAt (𝓡 2) x).symm) G (range (𝓡 2))
        (extChartAt (𝓡 2) x x) := (hg.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h1
    exact (ι.hasFDerivAt.comp _ h1).fderiv
  rw [hfd]
  have hi : Injective ((ι : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L G) := ι.injective.comp hG
  exact ⟨hi, (LinearMap.injective_iff_surjective
    (f := ((ι : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L G).toLinearMap)).1 hi⟩

end FurtherNotions.CurveCrossing

end
