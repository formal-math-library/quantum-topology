/-
The points of a holomorphic disc of tuples with a repeated point or with a given point.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointLocal
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Mathlib.Analysis.Complex.Hadamard

/-!
# Bad points of a disc

A tuple has different points and does not contain the point `z` if the tuple with the point `z`
added has different points.  Adding a point is holomorphic.  So for a holomorphic disc with boundary
on the tori of two families of curves, which do not contain `z`, this is true at all but finitely
many points.

## Main result

* `FloerAnalysis.GenericCurves.exists_finite_forall_nodup`
-/

open Complex FloerAnalysis HeegaardFloer Metric Set SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff Manifold

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {g : ℕ}

/-- A tuple on disjoint curves with a point off the curves has different points. -/
theorem nodup_appendPoint_of_mem_torus {a : Fin g → Circle → S}
    (ha : Pairwise (Function.onFun Disjoint (range ∘ a))) {z : S} (hz : ∀ i, z ∉ range (a i))
    {s : SymmetricProductSpace S g} (hs : s ∈ torus (range ∘ a)) :
    (points (appendPoint (s, z))).Nodup := by
  obtain ⟨p, hp, rfl⟩ := hs
  rw [points_appendPoint, Multiset.nodup_cons, nodup_points_mk, mem_points_mk]
  refine ⟨?_, fun i j hij => ?_⟩
  · rintro ⟨i, rfl⟩
    exact hz i (hp i)
  · by_contra h
    exact disjoint_left.1 (ha h) (hp i) (hij ▸ hp j)

/-- At all but **finitely many points** of a holomorphic disc the tuple has different points, and
does not contain a given point off the curves. -/
theorem exists_finite_forall_nodup [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {a b : Fin g → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u) {z : S}
    (hz : ∀ i, z ∉ range (a i) ∪ range (b i)) :
    ∃ Z : Set (ℝ × ℝ), Z.Finite ∧ Z ⊆ openStrip ∧ ∀ ζ ∈ verticalStrip 0 1, (ζ.re, ζ.im) ∉ Z →
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ z ∉ points (stripForm u (ζ.re, ζ.im)) := by
  let v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (g + 1)) :=
    ⟨fun ζ => appendPoint (u ζ, z),
      continuous_appendPoint.comp (u.continuous.prodMk continuous_const)⟩
  have hv : diskExtension v = fun ζ => appendPoint (diskExtension u ζ, z) := by
    funext ζ
    unfold diskExtension
    split_ifs <;> rfl
  have hd {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) := hhol.1.contMDiffAt (isOpen_ball.mem_nhds hζ)
  have h1 := finite_diagonalPreimage_of_nodup_sphere (u := v) isOpen_univ (subset_univ _)
    (fun ζ hζ => ?_) (fun ζ hζ => ?_) fun ζ hζ _ => ?_
  · refine ⟨{p ∈ openStrip | ¬ (points (diskExtension v (stripMap (p.1 + p.2 * I)))).Nodup}, ?_,
      sep_subset _ _, fun ζ hζ h => ?_⟩
    · refine .of_injOn (f := fun p : ℝ × ℝ => stripMap (p.1 + p.2 * I)) (fun p hp => ?_)
        (fun p hp q hq hpq => ?_) h1
      · exact ⟨StripDisc.stripMap_mem_ball (by simpa using hp.1.1), hp.2⟩
      have h2 := congrArg stripInv hpq
      simp only at h2
      rw [stripInv_stripMap (by simpa using Ioo_subset_Icc_self hp.1.1),
        stripInv_stripMap (by simpa using Ioo_subset_Icc_self hq.1.1)] at h2
      exact Prod.ext (by simpa using congrArg re h2) (by simpa using congrArg im h2)
    · have h2 := not_not.1 fun h2 => h ⟨⟨hζ, trivial⟩, h2⟩
      rw [hv, points_appendPoint, Multiset.nodup_cons] at h2
      exact h2.symm
  · have hζ' : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
    rw [hv]
    simp only
    rw [StripDisc.diskExtension_apply hζ']
    rcases le_total 0 ζ.re with h | h
    · exact nodup_appendPoint_of_mem_torus ha.disjoint (fun i hi => hz i (.inl hi))
        (hu.2.2.1 ⟨ζ, hζ'⟩ hζ h)
    · exact nodup_appendPoint_of_mem_torus hb.disjoint (fun i hi => hz i (.inr hi))
        (hu.2.2.2 ⟨ζ, hζ'⟩ hζ h)
  · rw [hv]
    exact ((contMDiffAt_appendPoint_real _).comp ζ
      ((hd hζ).prodMk contMDiffAt_const)).contMDiffWithinAt
  · have h2 := (contMDiffAt_appendPoint_real (diskExtension u ζ, z)).mdifferentiableAt (by simp)
    have h3 := h2.hasMFDerivAt.comp ζ (((hd hζ).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
      (hasMFDerivAt_const z ζ))
    have h4 (w : ℂ) : planeDeriv (diskExtension v) ζ w =
        mfderiv (𝓘(ℝ, Fin g → ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (g + 1) → ℂ) appendPoint
          (diskExtension u ζ, z) ((planeDeriv (diskExtension u) ζ w, 0) : (Fin g → ℂ) × ℂ) := by
      rw [planeDeriv, hv]
      exact congrArg (· w) h3.mfderiv
    have h5 := mfderiv_appendPoint_real_smul_I (diskExtension u ζ, z)
      (planeDeriv (diskExtension u) ζ 1) 0
    rw [mul_zero, ← h4] at h5
    rw [h4, ← h5]
    exact congrArg _ (Prod.ext (hhol.2 ζ hζ) rfl)

end FloerAnalysis.GenericCurves
