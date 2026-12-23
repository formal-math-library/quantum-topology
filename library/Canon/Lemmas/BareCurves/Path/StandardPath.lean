/-
The path from an almost complex structure of the resolved conifold to the complex structure.
-/
import Canon.Lemmas.BareCurves.Path.CayleyField
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Lagrangian
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldEmbedding

/-!
# The path to the standard complex structure

Cayley's path leads from an almost complex structure for which curves in the resolved conifold are
counted to the complex structure.  All structures of the path are compatible with the symplectic
form, and they bound the energy with the same constants.

## Main results

* `BareCurves.exists_isLagrangianPath_standard`
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {J : EndoField E X}
  [FiniteDimensional ℝ E] {i : thickening Homfly.Annulus.region → X}
  {γ w : ℝ → EuclideanSpace ℝ (Fin 4)} {β : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {e : X → Coord}
  {σ : SymplecticForm 𝓘(ℝ, E) X} (he : IsResolvedConifold β e σ)
  (hi : IsKnotLagrangian β γ w (e ∘ i))

include he hi

/-- The Lagrangian of a knot is a Lagrangian embedding. -/
theorem isLagrangianEmbedding_of_isKnotLagrangian : σ.IsLagrangianEmbedding (𝓡 3) i := by
  obtain ⟨h1, -, h2⟩ := FurtherProofs.OoguriVafa.isSmoothEmbedding_of_isKnotLagrangian he hi
  refine ⟨⟨h1.isEmbedding, h1.contMDiff, h1.isImmersion.injective_mfderiv (by simp)⟩, ?_,
    fun y v w => ?_⟩
  · rw [finrank_eq_six he.isSmoothEmbedding he.range_eq, finrank_euclideanSpace_fin]
  · have h := congrArg (fun f => f y ![v, w]) h2
    refine Eq.trans (congrArg (σ.toFun (i y)) (funext fun j => ?_)) h
    fin_cases j <;> rfl

/-- **The path from an almost complex structure of the resolved conifold to the complex
structure.** -/
theorem exists_isLagrangianPath_standard (hJ : IsConifoldStructure e σ J) :
    ∃ J' : ℝ → EndoField E X, J' 0 = J ∧ IsStandard e (J' 1) ∧
      IsLagrangianPath i (fun _ => e) (fun _ => σ) J' := by
  have hs := he.isSmoothEmbedding
  obtain ⟨A, hA, hAt, hAσ, hAe⟩ := exists_complexStructure hs he.range_eq he.isKahlerForm
    he.form_apply
  have hA' : IsConifoldStructure e σ A := ⟨hA, ⟨β, he⟩, hAt, hAσ, exists_isCompact_of hs
    he.range_eq (A := complexLinear) isCompact_empty (fun x _ => hAe x) (r := 0)
    fun y _ _ s _ v => complexLinear_flow s y v⟩
  have hθ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hJJ (x) (v : TangentSpace 𝓘(ℝ, E) x) : J x (J x v) = -v := congrArg (· v) (hJ.comp_self x)
  have hAA (x) (v : TangentSpace 𝓘(ℝ, E) x) : A x (A x v) = -v := congrArg (· v) (hA.comp_self x)
  have hspec (t : ℝ) (x : X) := cayleyPath_spec (E := E) (f := σ.toFun x) (hJJ x) (hJ.form_apply x)
    (hJ.isTamed x) (hAA x) (hAσ x) (hAt x) (hθ t)
  let J' : ℝ → EndoField E X := fun t x => cayleyPath (E := E) (J x) (A x) (Real.smoothTransition t)
  have hJ' (t : ℝ) : IsSmoothFamily J' t :=
    isSmoothFamily_cayleyPath (A := fun _ => J) (B := fun _ => A) isOpen_univ isClosed_univ
      Subset.rfl (isSmoothFamily_const hJ.toIsAlmostComplexStructure)
      (hA.contMDiff.comp contMDiff_snd).contMDiffOn
      (fun _ x _ => ⟨hAA x, σ.toFun x, hJ.form_apply x, hJ.isTamed x, hAσ x, hAt x⟩)
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst) (fun t _ => hθ t)
      (fun _ _ h => (h trivial).elim) t
  have hJJ' (t : ℝ) : IsAlmostComplexStructure (J' t) := by
    obtain ⟨O, hO, h, -⟩ := hJ' t
    exact h t (mem_of_mem_nhds hO)
  have ht (t : ℝ) : σ.IsTamed (J' t) := ⟨hJJ' t, fun x => (hspec t x).2.2.2.2.1⟩
  have hnn {I : EndoField E X} (hI : σ.IsTamed I) (x) (v : TangentSpace 𝓘(ℝ, E) x) :
      0 ≤ σ.toFun x ![v, I x v] := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact ((σ.toFun x).map_coord_zero 0 rfl).ge
    · exact (hI x v hv).le
  obtain ⟨c, hc, C, R, -, hR⟩ := exists_forall_hasPrimitiveNear_conifold he hi
  refine ⟨J', ?_, ?_, ⟨⟨hs.contMDiff.comp contMDiff_snd, fun _ => hs.isEmbedding.injective,
    isProperMap_id.prodMap (isProperMap_of_isSmoothEmbedding hs he.range_eq), hJJ',
    ht, ?_, c, hc, C, R, fun _ _ => hR⟩, hJ', ?_,
    fun _ => isLagrangianEmbedding_of_isKnotLagrangian he hi⟩⟩
  · funext x
    simp only [J', Real.smoothTransition.zero]
    exact cayleyPath_zero (E := E) _ _
  · intro x v
    have h : J' 1 x = A x := by
      simp only [J', Real.smoothTransition.one]
      exact cayleyPath_one (E := E) (f := σ.toFun x) (hJJ x) (hJ.form_apply x) (hJ.isTamed x)
        (hAA x) (hAσ x) (hAt x)
    rw [h]
    exact hAe x v
  · obtain ⟨a, ha, h₁⟩ := StatementNotions.exists_uniform_tame he.isAsymptoticToConeForm he hJ
    obtain ⟨b, hb, h₂⟩ := StatementNotions.exists_uniform_tame he.isAsymptoticToConeForm he hA'
    refine ⟨max 1 (2 * (8 / a + 8 / b)), fun t _ x => ⟨fun v v' => ?_, fun v => ?_⟩⟩
    · obtain ⟨-, -, h3, h4, -⟩ := hspec t x
      refine (abs_apply_two_le_of_invariant (E := E) (f := σ.toFun x) h3 h4 (hnn (ht t) x) v
        v').trans ?_
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    · let D : E →L[ℝ] Coord := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x
      exact (sq_norm_le_cayleyPath (E := E) (D := D) (hJJ x) (hJ.form_apply x) (hJ.isTamed x)
        (hAA x) (hAσ x) (hAt x) (by positivity)
        (sq_norm_le_of_mul_norm_le (E := E) (D := D) ha (hJJ x) (h₁ x)) (by positivity)
        (sq_norm_le_of_mul_norm_le (E := E) (D := D) hb (hAA x) (h₂ x)) (hθ t) v).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hnn (ht t) x v))
  · intro t K _ ε hε
    refine .of_forall fun s x _ v v' => ?_
    rw [sub_self, abs_zero]
    have h1 := hnn (ht t) x v
    have h2 := hnn (ht t) x v'
    positivity

end BareCurves

end
