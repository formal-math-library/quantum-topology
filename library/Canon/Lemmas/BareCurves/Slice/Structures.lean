/-
Lemmas only: finitely many complex structures near the given one.
-/
import Canon.Lemmas.BareCurves.MapFamily.Summand
import Canon.Lemmas.BareCurves.Slice.Exact
import Canon.Lemmas.BareCurves.Slice.ExactForms
import Canon.Lemmas.BareCurves.Slice.HolomorphicMaps

/-!
# Finitely many complex structures

A compact surface has a family of complex structures with finitely many parameters such that each
change of the structure is the sum of one in the family and of one by a vector field that vanishes
at finitely many points.

## Main result

* `BareCurves.Double.exists_structures`: the family.
-/

open Filter Manifold Set SkeinCount Topology
open StatementNotions.OpenModuli (toComplex)
open scoped ContDiff

noncomputable section

namespace BareCurves.Double

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- The derivative of the structures that are given by antilinear maps, at the given one. -/
private theorem hasFDerivAt_tilted_clm {k : ℕ}
    (μ : Fin k → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun m : Fin k → ℝ => tilted (∑ l, m l • μ l))
      (∑ l, (ContinuousLinearMap.proj l : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (μ l)) 0 := by
  set L := ∑ l, (ContinuousLinearMap.proj l : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (μ l)
  have h1 (m : Fin k → ℝ) : ∑ l, m l • μ l = L m := by simp [L]
  have h2 : HasFDerivAt (fun m => √(1 + ‖L m (EuclideanSpace.single 1 1)‖ ^ 2))
      (0 : (Fin k → ℝ) →L[ℝ] ℝ) 0 := by
    have h3 := ((L.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single 1 1)
      (0 : Fin k → ℝ))).norm_sq.const_add 1).sqrt (by positivity)
    refine h3.congr_fderiv ?_
    simp
  simp only [h1]
  refine ((h2.smul_const turn).add L.hasFDerivAt).congr_fderiv ?_
  simp

omit [CompactSpace S] in
/-- The given structure on the double. -/
private theorem isAlmostComplexStructure_upperStructure :
    IsAlmostComplexStructure (upperStructure fun _ : S => turn) := by
  obtain ⟨O, hO, h, -⟩ := isSmoothFamily_upperStructure (V := ℝ) (S := S) (j := fun _ _ => turn)
    (contMDiff_turn.comp contMDiff_snd) (fun _ _ b => turn_turn b) (.of_forall fun _ _ => rfl) 0
  exact h 0 (mem_of_mem_nhds hO)

/-- **Finitely many structures and points** make the linearised equation of the identity exact. The
structures are the given one off an open set `O` that meets each component. -/
theorem exists_structures {U O : Set S} (hU : Dense U) (hO : IsOpen O)
    (hOi : O ⊆ (𝓡∂ 2).interior S) (hO' : ∀ p, (connectedComponent p ∩ O).Nonempty) :
    ∃ (Q : Set S) (k : ℕ)
      (j : (Fin k → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      Q.Finite ∧ Q ⊆ (𝓡∂ 2).interior S ∧ Q ⊆ U ∧ (∀ p, j 0 p = turn) ∧
      (ContMDiff (𝓘(ℝ, Fin k → ℝ).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
        fun x : (Fin k → ℝ) × TangentBundle (𝓡∂ 2) S =>
          (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S)) ∧
      (∀ m p b, j m p (j m p b) = -b) ∧
      (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), ∀ m, j m p = turn) ∧ (∀ p ∉ O, ∀ m, j m p = turn) ∧
      IsExactAt (fun _ => {e : ℂ | e.im = 0}) (fun q _ => upperStructure (j q.2))
        (fun q : (Fin k → ℝ) × (Fin k → ℝ) => j q.1) Q 0 upper := by
  let J : EndoField ℂ (Double S) := upperStructure fun _ => turn
  have hJ : IsAlmostComplexStructure J := isAlmostComplexStructure_upperStructure
  have hd (p : S) (v) : curveDeriv (E := ℂ) upper p v = toComplex v :=
    congrArg (· v) (hasMFDerivAt_upper p).mfderiv
  have hh (p : S) (v) : curveDeriv (E := ℂ) upper p (turn v) =
      structureAt J (upper p) (curveDeriv upper p v) :=
    (isMapSolution_upper (Diffeomorph.refl (𝓡∂ 2) S ∞) (j := fun _ => turn) (i := fun _ => turn)
      fun p b => by simp only [Diffeomorph.coe_refl, mfderiv_id]; rfl).isHolomorphic p v
  obtain ⟨n, a, b, hs⟩ := exists_isTangentSummand (E := ℂ) (u := (upper : S → Double S))
    (I := fun p => structureAt J (upper p)) (L := seam S) (T := fun _ => {e : ℂ | e.im = 0})
    (fun w hw => (hJ.contMDiff.comp isHalf_upper.contMDiff).clm_bundle_apply hw)
    (fun p => structureAt_structureAt hJ (upper p)) isFlatSet_seam isHalf_upper.contMDiff
    (fun p hp => mem_image_of_mem _ hp)
    fun p _ e => existsUnique_real (j := fun _ => turn) (s := p) rfl e
  obtain ⟨Q, k, f, hQ, hQi, hQU, hf, hE⟩ :=
    hs.exists_forms hJ isHalf_upper.contMDiff hh hU hO hO'
  let μ (l : Fin k) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    turn.comp ((toComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (f l p))
  have hJI (p : S) (e : ℂ) : structureAt J (upper p) e = Complex.I • e :=
    upperStructure_eq_smul (fun _ _ => rfl) e
  have hμ (l : Fin k) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      toComplex (μ l p v) = Complex.I • f l p v :=
    (toComplex_turn _).trans (congrArg _ (toComplex.apply_symm_apply _))
  have hμ' (l : Fin k) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
      μ l p (turn v) = -turn (μ l p v) := toComplex.injective (by
    rw [hμ, map_neg, toComplex_turn, hμ, (hf l).2.1, hJI, smul_neg])
  let j (m : Fin k → ℝ) (p : S) := tilted (∑ l, m l • μ l p)
  have h0 : j 0 = fun _ => turn := funext fun p =>
    (congrArg tilted (Finset.sum_eq_zero fun l _ => zero_smul ℝ _)).trans tilted_zero
  have h1 {p : S} (hp : p ∉ ⋃ l, tsupport (f l)) (m : Fin k → ℝ) : j m p = turn := by
    have h2 (l : Fin k) : μ l p = 0 := by
      have h3 : f l p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (mem_iUnion_of_mem l h)
      simp [μ, h3]
    refine (congrArg tilted (ContinuousLinearMap.ext fun v => ?_)).trans tilted_zero
    simp [h2]
  have h2 : ⋃ l, tsupport (f l) ⊆ O := iUnion_subset fun l => (hf l).2.2
  refine ⟨Q, k, j, hQ, hQi, hQU, congrFun h0, ?_, ?_, ?_, fun p hp => h1 (hp ∘ @h2 p), ?_⟩
  · refine contMDiff_tilted (fun l b => ?_) hμ'
    refine contMDiffAt_upper_iff.2 ((contMDiffAt_I_smul ((hf l).1 b)).congr_of_eventuallyEq
      (.of_forall fun b => ?_))
    exact congrArg (fun e : ℂ => (⟨upper b.1, e⟩ : TangentBundle 𝓘(ℝ, ℂ) (Double S)))
      (hμ l b.1 b.2)
  · refine fun m p b => tilted_tilted (fun v => ?_) b
    simp only [sum_apply, smul_apply, hμ', map_sum, map_smul, smul_neg, Finset.sum_neg_distrib]
  · have h3 : (⋃ l, tsupport (f l))ᶜ ∈ 𝓝ˢ ((𝓡∂ 2).boundary S) :=
      (isClosed_iUnion_of_finite fun l => isClosed_tsupport (f l)).isOpen_compl.mem_nhdsSet.2
        fun p hp h => (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hOi (h2 h), hp⟩
    exact mem_of_superset h3 fun p => h1
  · intro g hg hg'
    change ∀ p v, g p (j 0 p v) = -structureAt (upperStructure (j 0)) (upper p) (g p v) at hg'
    rw [h0] at hg'
    refine (existsUnique_congr fun x => ?_).1 (hE g hg hg')
    have h1 (p : S) (v : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (fun q : (Fin k → ℝ) × (Fin k → ℝ) =>
        structureAt (upperStructure (j q.2)) (upper p) (curveDeriv (E := ℂ) upper p (j q.1 p v))) 0
          (0, x.1) = ∑ l, x.1 l • f l p v := by
      obtain ⟨L, hL, hL'⟩ : ∃ L : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2), HasFDerivAt (fun m => j m p) L 0 ∧
            ∀ c v, L c v = ∑ l, c l • μ l p v :=
        ⟨_, hasFDerivAt_tilted_clm fun l => μ l p, fun c v => by simp⟩
      have h2 : HasFDerivAt (fun q : (Fin k → ℝ) × (Fin k → ℝ) => j q.1 p)
          (L.comp (.fst ℝ _ _)) 0 :=
        HasFDerivAt.comp (g := fun m => j m p) 0 hL hasFDerivAt_fst
      have h3 : HasFDerivAt (fun q : (Fin k → ℝ) × (Fin k → ℝ) => j q.2 p)
          (L.comp (.snd ℝ _ _)) 0 :=
        HasFDerivAt.comp (g := fun m => j m p) 0 hL hasFDerivAt_snd
      have h4 := (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt.comp
        (0 : (Fin k → ℝ) × (Fin k → ℝ)) (h3.clm_apply (h2.clm_apply (hasFDerivAt_const v 0)))
      have h5 (q : (Fin k → ℝ) × (Fin k → ℝ)) : structureAt (upperStructure (j q.2)) (upper p)
          (curveDeriv (E := ℂ) upper p (j q.1 p v)) = toComplex (j q.2 p (j q.1 p v)) := by
        refine (congrArg _ (hd p _)).trans ((upperStructure_upper (j q.2) p _).trans ?_)
        rw [toComplex.symm_apply_apply]
      have h6 : j 0 p = turn := congrFun h0 p
      rw [(h4.congr_of_eventuallyEq (.of_forall h5)).fderiv]
      refine Eq.trans (b := toComplex (L x.1 (turn v))) (by simp [h6]) ?_
      rw [hL', map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, hμ, (hf l).2.1, hJI, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
        neg_neg]
    have h2 (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
        mapVariation (fun q _ => upperStructure (j q.2))
          (fun q : (Fin k → ℝ) × (Fin k → ℝ) => j q.1) 0 upper (0, x.1) x.2 p v =
            linearisedEquation J upper x.2 p v + ∑ l, x.1 l • f l p v := by
      refine Eq.trans ?_ (congrArg _ (h1 p v))
      change variation (upperStructure (j 0)) upper x.2 p v (j 0 p v) + _ = _
      rw [h0]
      rfl
    simp only [h2]
    rfl

end BareCurves.Double
