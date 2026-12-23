/-
Oriented smooth structures on quotients of hyperbolic space.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.Periodisation
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PositiveOriented
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.QuotientManifold

/-!
# Oriented smooth structures on quotients of hyperbolic space

A space with a complete hyperbolic structure whose group consists of Möbius transformations is a
smooth manifold with an orientation for which the projection from hyperbolic space preserves
orientation: the charts are local inverses of the projection in the coordinates `(x, y, log t)`.

## Main results

* `Hyperbolic.CompleteStructure.exists_isPositive`.
-/

noncomputable section

open Filter Topology
open scoped Manifold ContDiff MatrixGroups

namespace Hyperbolic

open CoordinateModels UpperHalfSpace

/-- In the coordinates `(x, y, log t)` an isometry is smooth. -/
theorem contDiff_logChart_conj (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ContDiff ℝ ∞ fun x => logChartHomeomorph.symm (γ (logChart x)) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  let d : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun y => ((y 0 : ℂ) + y 1 * Complex.I, Real.exp (y 2))
  let u : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    WithLp.toLp 2 ![q.1.re, q.1.im, Real.log q.2]
  have he : (fun y => logChartHomeomorph.symm (γ (logChart y))) =
      u ∘ coordinateMap γ ∘ d := by
    funext y
    show _ = u (coordinateMap γ (coords (logChart y)))
    rw [coordinateMap_coords]
    rfl
  rw [he]
  have hd : ContDiff ℝ ∞ d := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y i :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact ((Complex.ofRealCLM.contDiff.comp (hc 0)).add
      ((Complex.ofRealCLM.contDiff.comp (hc 1)).mul contDiff_const)).prodMk
        (Real.contDiff_exp.comp (hc 2))
  have hs : (0 : ℝ) < (coordinateMap γ (d x)).2 := by
    show (0 : ℝ) < (coordinateMap γ (coords (logChart x))).2
    rw [coordinateMap_coords]
    exact (γ _).t_pos
  have hu : ContDiffAt ℝ ∞ u (coordinateMap γ (d x)) := by
    refine (contDiffAt_piLp 2).2 fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    · exact contDiffAt_snd.log hs.ne'
  exact hu.comp x ((FiniteTypeFoundations.contDiffAt_coordinateMap γ (Real.exp_pos _)).comp x
    hd.contDiffAt)

namespace CompleteStructure

/-- **The oriented smooth manifold of an oriented hyperbolic structure.** -/
theorem exists_isPositive {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)
    (hS : S.IsOriented) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) (_ : IsManifold (𝓡 3) ∞ X)
      (o : Manifold.Orientation (𝓡 3) X), S.IsPositive o := by
  let f : EuclideanSpace ℝ (Fin 3) → X := fun x => S.proj (logChart x)
  have hf : IsLocalHomeomorph f :=
    S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.comp
      logChartHomeomorph.isLocalHomeomorph
  have hsurj : Function.Surjective f :=
    S.proj_isQuotientCoveringMap.surjective.comp logChartHomeomorph.surjective
  have hg := Function.rightInverse_surjInv hsurj
  have hdeck : ∀ x y, f x = f y → ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x ∧ φ x = y ∧ (∀ᶠ z in 𝓝 x, f (φ z) = f z) ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) φ x := by
    intro x y h
    obtain ⟨γ, hγ, e⟩ := S.proj_eq_iff_exists_mem.1 h
    obtain ⟨A, rfl⟩ := hS hγ
    refine ⟨fun z => logChartHomeomorph.symm (moebius A (logChart z)),
      (contDiff_logChart_conj _).contDiffAt.contMDiffAt, ?_,
      Eventually.of_forall fun z => ?_, preservesAt_moebius_logChart A x⟩
    · show logChartHomeomorph.symm (moebius A (logChart x)) = y
      rw [e]
      exact logChartHomeomorph.symm_apply_apply y
    · show S.proj (logChartHomeomorph (logChartHomeomorph.symm _)) = _
      rw [Homeomorph.apply_symm_apply]
      exact S.proj_apply_of_mem hγ _
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X := hf.chartedSpaceOfRightInverse hg
  have hdeck' : ∀ x y, f x = f y → ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, f (φ z) = f z := fun x y h => by
    obtain ⟨φ, h₁, h₂, h₃, -⟩ := hdeck x y h
    exact ⟨φ, h₁, h₂, h₃⟩
  have hm : IsManifold (𝓡 3) ∞ X := hf.isManifold_of_chartedSpaceOfRightInverse hg rfl hdeck'
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f :=
    hf.isLocalDiffeomorph_of_chartedSpaceOfRightInverse hg rfl hdeck'
  obtain ⟨o, ho, -⟩ := (Manifold.Orientation.euclidean 3).existsUnique_preserves_of_isLocalDiffeomorph
    (by exact_mod_cast le_top) hl hsurj fun x y h => by
      obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := hdeck x y h
      exact ⟨φ, h₂, h₃, h₁.mdifferentiableAt (by simp), h₄⟩
  exact ⟨cs, hm, o, ho⟩

end CompleteStructure

end Hyperbolic

end
