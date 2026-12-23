/-
Discs of a diagram with unbounded gradient give chains of smaller multiplicity at the basepoint.
-/
import Canon.FloerAnalysis.DiskRegularity.Proofs
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.BubbledFamily

/-!
# Bubbled chains

On a diagram with one basepoint, let holomorphic discs between two generators have multiplicity
at most `m` at the basepoint and bounded Dirichlet integral, and let their gradients be
unbounded.  Then a chain of non-constant discs joins the generators whose multiplicities at the
basepoint sum to at most `m - 1`: the energy that is lost takes away at least one.

## Main result

* `FloerAnalysis.AnalyticData.exists_bubbled_chain_basepoints`: the chain for any number of
  basepoints.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

namespace FloerAnalysis

namespace AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- **Bubbled chains for any number of basepoints.**  Discs between `x` and `y` of multiplicity at
most `m i` at the basepoint `i`, with bounded Dirichlet integral and gradient tending to infinity,
give a chain of non-constant discs from `x` to `y` of non-negative multiplicities with sums at
most `m i`, one of them smaller. -/
theorem exists_bubbled_chain_basepoints (hJ : A.IsPath J) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    {m : Fin D.k → ℤ}
    (hm : ∀ n i, ∃ a ≤ m i,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) (φ n) a)
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    {P : ℕ → ℝ × ℝ} (hP : ∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
      atTop atTop) :
    ∃ (l : ℕ) (p : Fin (l + 1) → D.Generator)
      (v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (ψ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i.castSucc).1 (p i.succ).1)
      (n : Fin D.k → Fin l → ℤ), p 0 = x ∧ p (Fin.last l) = y ∧
      (∀ i, v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
        (∃ z z', v i z ≠ v i z') ∧ ∀ i₀, 0 ≤ n i₀ i ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) (ψ i) (n i₀ i)) ∧
      (∀ i₀, ∑ i, n i₀ i ≤ m i₀) ∧ ∑ i₀, ∑ i, n i₀ i + 1 ≤ ∑ i₀, m i₀ := by
  obtain ⟨F, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C₁, hC₁, htame⟩ := exists_forall_sum_sq_le_taming_of_path A.metric hV hdiag hg hJ
  obtain ⟨l, p, v, idx, ψ, k, hp0, hp1, hv, hsum⟩ := A.exists_bubbled_family_basepoints T
    (A.isStructureFamily_const hJ Unit) (fun _ z hz => hJ.2.1 z.1 hz.1) hC₁
    (fun _ z hz p hp a b h => (htame z.1 (Ioo_subset_Icc_self hz.1) p hp a b h).2)
    (fun _ τ => ⟨(), funext fun z => by simp⟩)
    (fun r => ⟨id, (), strictMono_id, fun q z hz z' hz' => A.tendsto_chartCoeff hJ q hz hz'⟩)
    (fun n => ⟨(hu n).2.1, (hu n).2.2.1⟩) (r := fun _ => ())
    (fun n => isStripSolution_stripForm (A.sq_apply_of_isPath hJ) (hu n).2.1 (hu n).2.2.2
      (holomorphicDisk_isSmooth_and_decays_proved D A J hJ x y (φ n) (u n) (hu n)).1)
    hm hB hP hbig
  refine ⟨l, p, v, ψ, k, hp0, hp1, fun i => ?_, hsum⟩
  obtain ⟨⟨hw, hcls⟩, hsol, hne, hk⟩ := hv i
  exact ⟨⟨hJ.1, hw, hcls, isHolomorphicDisk_of_strip (A.sq_apply_of_isPath hJ)
    (fun _ _ => rfl) (hsol.contMDiffOn.mono fun z hz =>
      ⟨mem_univ z, prod_mono Ioo_subset_Icc_self subset_rfl hz⟩)
    fun z hz => hsol.equation z ⟨mem_univ _, hz⟩⟩, hne, hk⟩

end AnalyticData

end FloerAnalysis
