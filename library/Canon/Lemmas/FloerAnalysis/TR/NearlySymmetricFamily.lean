/-
Finite-dimensional families of nearly symmetric paths.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-dimensional families of nearly symmetric paths

Finitely many smooth paths `Y_i` of endomorphisms that vanish on `V` give, near any nearly
symmetric path `J`, a family of nearly symmetric paths with parameters in a Euclidean space,
smooth in the parameters, through `J` with derivative `Σ a_i [Y_i, J]` at `0`.

## Main results

* `FloerAnalysis.NearlySymmetricData.IsDirection A Y`: smooth and zero on `V`.
* `FloerAnalysis.NearlySymmetricData.exists_family`: the family, defined for all parameters.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- The space of paths of the data. -/
abbrev PathsOf : Type :=
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) // A.IsPath J}

/-- A direction of perturbation: a smooth path of endomorphisms that vanishes on `V`. -/
structure IsDirection
    (Y : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop where
  contDiffOn : ∀ x₀, ContDiffOn ℝ ∞ (coefficients Y x₀)
    (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)
  eq_zero : ∀ s, ∀ x ∈ A.nearDiagonal, Y s x = 0

/-- **The family in given directions.**  It is defined for all parameters, passes through `J` at
`0`, is continuous there, and near `0` it is smooth with derivative the commutators of the
directions with `J`, and equal to `J` where the directions vanish. -/
theorem exists_family (J : A.PathsOf) {m : ℕ}
    {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hY : ∀ i, A.IsDirection (Y i)) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m))) (F : EuclideanSpace ℝ (Fin m) → A.PathsOf),
      IsOpen U ∧ 0 ∈ U ∧ F 0 = J ∧ ContinuousAt F 0 ∧
      (∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
        (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) =>
          coefficients (F b.1).1 x₀ b.2)
        (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) ∧
      (∀ c ∈ U, ∀ (s : ℝ) (x : SymmetricProductSpace D.Surface D.d),
        (∀ i, Y i s x = 0) → (F c).1 s x = J.1 s x) ∧
      ∀ (x₀ : SymmetricProductSpace D.Surface D.d) (p : ℝ × (Fin D.d → ℂ)),
        p ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target →
        ∀ a : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun r : ℝ => coefficients (F (r • a)).1 x₀ p)
            (∑ i, a i • ((coefficients (Y i) x₀ p).comp (coefficients J.1 x₀ p) -
              (coefficients J.1 x₀ p).comp (coefficients (Y i) x₀ p))) 0 := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    ⟨(SymmetricProductSpace.mk_surjective (S := D.Surface) (d := D.d)).range_eq ▸
      isCompact_range (ContinuousMap.continuous _)⟩
  obtain ⟨U₀, Jt, hU₀, h0, hJ0, hcont, hac, hfix, hsm, hder⟩ :=
    exists_conjugateFamily J.2.1 fun i => (hY i).contDiffOn
  set e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  have hmem : ∀ a ∈ U₀, Jt a ∈ PathSpace.smoothPaths (Fin D.d → ℂ)
      (structureValues A.nearDiagonal) := fun a ha => mem_smoothPaths_iff.2
    ⟨hac a ha, fun s hs x hx v =>
      (congrArg (· v) (hfix a s x fun i => (hY i).eq_zero s x hx)).trans (J.2.2.1 s hs x hx v)⟩
  have hev : ∀ᶠ a in 𝓝 (0 : Fin m → ℝ), a ∈ U₀ ∧ A.IsPath (Jt a) := by
    have ht : Tendsto Jt (𝓝 0) (𝓝[PathSpace.smoothPaths (Fin D.d → ℂ)
        (structureValues A.nearDiagonal)] J.1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_of_mem (hU₀.mem_nhds h0) hmem⟩
      rw [← hJ0]
      exact (hcont.continuousAt (hU₀.mem_nhds h0)).tendsto
    exact (eventually_of_mem (hU₀.mem_nhds h0) fun _ h => h).and (ht.eventually
      (eventually_isNearlySymmetricPathFor A.isOpen_nearDiagonal A.diagonal_subset J.2))
  obtain ⟨U₁, hU₁, hU₁o, h₁⟩ := mem_nhds_iff.1 hev
  set U : Set (EuclideanSpace ℝ (Fin m)) := e ⁻¹' U₁
  let F : EuclideanSpace ℝ (Fin m) → A.PathsOf := fun c =>
    if h : c ∈ U then ⟨Jt (e c), (hU₁ h).2⟩ else J
  have hUo : IsOpen U := hU₁o.preimage e.continuous
  have h0U : (0 : EuclideanSpace ℝ (Fin m)) ∈ U := by simpa [U] using h₁
  have hF : ∀ c ∈ U, (F c).1 = Jt (e c) := fun c hc => by simp [F, hc]
  refine ⟨U, F, hUo, h0U, Subtype.ext ?_, ?_, fun x₀ => ?_, fun c hc s x h => ?_,
    fun x₀ p hp a => ?_⟩
  · rw [hF 0 h0U, map_zero, hJ0]
  · refine tendsto_subtype_rng.2 ?_
    have h2 : Tendsto (fun c => Jt (e c)) (𝓝 0) (𝓝 (Jt (e 0))) :=
      ((hcont.continuousAt (hU₀.mem_nhds (by simpa using h0))).comp
          e.continuous.continuousAt).tendsto
    rw [hF 0 h0U]
    exact h2.congr' (eventually_of_mem (hUo.mem_nhds h0U) fun c hc => (hF c hc).symm)
  · refine ((hsm x₀).comp ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun b hb => ⟨(hU₁ hb.1).1, hb.2⟩).congr fun b hb => ?_
    rw [hF b.1 hb.1]
    rfl
  · rw [hF c hc]
    exact hfix _ s x h
  · have h := hder x₀ p hp (e a)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by simp [e, EuclideanSpace.equiv])
    have hlim : Tendsto (fun r : ℝ => r • a) (𝓝 0) (𝓝 0) := by
      simpa [Pi.smul_def'] using (continuous_id.smul (continuous_const (y := a))).tendsto (0 : ℝ)
    filter_upwards [hlim.eventually (hUo.mem_nhds h0U)] with r hr
    rw [hF _ hr, map_smul]

end FloerAnalysis.NearlySymmetricData
