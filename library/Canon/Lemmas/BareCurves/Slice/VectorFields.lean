/-
Vector fields of a surface with boundary, and the changes of the complex structure along them.
-/
import Canon.Lemmas.BareCurves.Linear.MixedFields
import Canon.Lemmas.BareCurves.Slice.Basic
import Canon.Lemmas.BareCurves.Slice.DoubleStructure
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension

/-!
# Vector fields of a surface with boundary

## Main results

* `BareCurves.contMDiff_fieldEquation`: the change of the complex structure along a smooth field is
  smooth.
* `BareCurves.exists_vectorField`: fields with given values at finitely many points.
* `BareCurves.IsSlice.contMDiff_fderiv`: the derivatives of the structures of a slice are smooth.
-/

open Function Manifold Metric Set SkeinCount Topology
open StatementNotions.OpenModuli (toComplex)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T]

/-- The change of the complex structure along a smooth field is smooth. -/
theorem contMDiff_fieldEquation {η : T → EuclideanSpace ℝ (Fin 2)}
    (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) T)) :
    ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ fun b : TangentBundle (𝓡∂ 2) T =>
      (⟨b.1, fieldEquation η b.1 b.2⟩ : TangentBundle (𝓡∂ 2) T) := by
  let J : EndoField ℂ (Double T) := Double.upperStructure fun _ : T => turn
  obtain ⟨O, hO, hJ, -⟩ := Double.isSmoothFamily_upperStructure (V := ℝ)
    (j := fun _ (_ : T) => turn) (contMDiff_turn.comp contMDiff_snd) (fun _ _ => turn_turn)
      (.of_forall fun _ _ => rfl) 0
  replace hJ : IsAlmostComplexStructure J := hJ 0 (mem_of_mem_nhds hO)
  have hd (p : T) : curveDeriv (E := ℂ) (Double.upper : T → Double T) p = toComplex :=
    (Double.hasMFDerivAt_upper p).mfderiv
  have hu (p : T) (v) : curveDeriv (E := ℂ) (Double.upper : T → Double T) p (turn v) =
      structureAt J (Double.upper p) (curveDeriv Double.upper p v) := by
    rw [hd]
    refine Eq.trans ?_ (Double.upperStructure_upper (fun _ : T => turn) p (toComplex v)).symm
    rw [toComplex.symm_apply_apply]
    rfl
  have h1 : IsSmoothAlong (E := ℂ) (Double.upper : T → Double T) fun q =>
      curveDeriv Double.upper q (η q) := fun q => by
    simp only [hd]
    exact Double.contMDiffAt_upper_iff.1 (hη q)
  have h2 (b : TangentBundle (𝓡∂ 2) T) : toComplex (fieldEquation η b.1 b.2) =
      linearisedEquation J Double.upper (fun q => curveDeriv Double.upper q (η q)) b.1 b.2 :=
    (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ => L (fieldEquation η b.1 b.2))
      (hd b.1)).symm.trans
        (linearisedEquation_curveDeriv hJ Double.isHalf_upper.contMDiff hu hη b.1 b.2).symm
  exact fun b => Double.contMDiffAt_upper_iff.2
    ((contMDiff_linearisedEquation hJ h1 hu b).congr_of_eventuallyEq (.of_forall fun b =>
      congrArg (fun e : ℂ => (⟨Double.upper b.1, e⟩ : TangentBundle 𝓘(ℝ, ℂ) (Double T))) (h2 b)))

/-- The change of the complex structure along a field is complex antilinear. -/
theorem fieldEquation_turn (η : T → EuclideanSpace ℝ (Fin 2)) (p : T)
    (b : EuclideanSpace ℝ (Fin 2)) :
    fieldEquation η p (turn b) = -turn (fieldEquation η p b) := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun q => tangentCoordChange (𝓡∂ 2) q p q (η q)) p
  change D (turn b) + turn (D (turn (turn b))) = -turn (D b + turn (D (turn b)))
  rw [turn_turn, map_neg, map_neg, map_add, turn_turn]
  abel

/-- The zero field does not change the complex structure. -/
theorem fieldEquation_zero (p : T) : fieldEquation (0 : T → EuclideanSpace ℝ (Fin 2)) p = 0 := by
  have h1 : (fun q : T => tangentCoordChange (𝓡∂ 2) q p q
      ((0 : T → EuclideanSpace ℝ (Fin 2)) q)) = fun _ => 0 := funext fun q => map_zero _
  rw [fieldEquation, h1, mfderiv_const]
  exact (zero_add _).trans (ContinuousLinearMap.ext fun b => map_zero turn)

/-- **Vector fields with given values** at finitely many inner points, which are zero at the
boundary. -/
theorem exists_vectorField {A : Set T} (hA : A.Finite) (hAi : A ⊆ (𝓡∂ 2).interior T)
    (a : T → EuclideanSpace ℝ (Fin 2)) : ∃ η : T → EuclideanSpace ℝ (Fin 2),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) T)) ∧
        (∀ q ∈ (𝓡∂ 2).boundary T, η q = 0) ∧ ∀ q ∈ A, η q = a q := by
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    exact ⟨0, Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 2)), fun _ _ => rfl, by simp⟩
  | @insert p A hp hA ih =>
    obtain ⟨η, hη, hηb, hηA⟩ := ih ((subset_insert p A).trans hAi)
    obtain ⟨X, hX, hXp⟩ : ∃ X : T → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
        (fun q => (⟨q, X q⟩ : TangentBundle (𝓡∂ 2) T)) ∧ X p = a p - η p :=
      exists_contMDiff_vectorField_eq (𝓡∂ 2) (M := T) (x := p) (a p - η p)
    have hU : (𝓡∂ 2).interior T ∩ Aᶜ ∈ 𝓝 p := Filter.inter_mem
      (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds (hAi (mem_insert p A)))
        (hA.isClosed.isOpen_compl.mem_nhds hp)
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) p).mem_iff.1 hU
    have h0 (q : T) (hq : q ∉ (𝓡∂ 2).interior T ∩ Aᶜ) : η q + f q • X q = η q := by
      rw [image_eq_zero_of_notMem_tsupport fun h => hq (hf h), zero_smul, add_zero]
    refine ⟨fun q => η q + f q • X q, ContMDiff.add_section hη (f.contMDiff.smul_section hX),
      fun q hq => (h0 q fun h => ?_).trans (hηb q hq), ?_⟩
    · exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left h.1 hq
    · rintro q (rfl | hq)
      · simp [hXp]
      · exact (h0 q fun h => h.2 hq).trans (hηA q hq)

/-- Sums of smooth families of tangent vectors are smooth. -/
theorem contMDiff_vectors_add {G N H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → T} {η η' : N → EuclideanSpace ℝ (Fin 2)}
    (h : ContMDiff K (𝓡∂ 2).tangent ∞ fun q => (⟨f q, η q⟩ : TangentBundle (𝓡∂ 2) T))
    (h' : ContMDiff K (𝓡∂ 2).tangent ∞ fun q => (⟨f q, η' q⟩ : TangentBundle (𝓡∂ 2) T)) :
    ContMDiff K (𝓡∂ 2).tangent ∞ fun q => (⟨f q, η q + η' q⟩ : TangentBundle (𝓡∂ 2) T) :=
  fun q => Bundle.contMDiffAt_totalSpace.2 ⟨(Bundle.contMDiffAt_totalSpace.1 (h q)).1,
    ((Bundle.contMDiffAt_totalSpace.1 (h q)).2.add
      (Bundle.contMDiffAt_totalSpace.1 (h' q)).2).congr_of_eventuallyEq
        (.of_forall fun r => map_add (tangentCoordChange (𝓡∂ 2) (f r) (f q) (f r)) _ _)⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Set T} {r : ℝ}
  {j : V → T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (h : IsSlice Q r j) {m : V}
  (hm : m ∈ ball 0 r)
include h hm

/-- The structures of a slice are differentiable. -/
theorem IsSlice.differentiableAt (p : T) : DifferentiableAt ℝ (fun m => j m p) m := by
  refine ((contMDiffAt_clm fun b => ?_).mdifferentiableAt (by simp)).differentiableAt
  have h1 : ContMDiffAt 𝓘(ℝ, V) (𝓡∂ 2).tangent ∞
      (fun m => (⟨p, j m p b⟩ : TangentBundle (𝓡∂ 2) T)) m :=
    (h.contMDiffOn.contMDiffAt (x := (m, (⟨p, b⟩ : TangentBundle (𝓡∂ 2) T)))
      (prod_mem_nhds (isOpen_ball.mem_nhds hm) Filter.univ_mem)).comp m
        (f := fun m => (m, (⟨p, b⟩ : TangentBundle (𝓡∂ 2) T)))
        (contMDiffAt_id.prodMk contMDiffAt_const)
  exact (Bundle.contMDiffAt_totalSpace.1 h1).2.congr_of_eventuallyEq (.of_forall fun m =>
    (tangentCoordChange_self (I := 𝓡∂ 2) (mem_extChartAt_source p)).symm)

/-- The derivatives of the structures of a slice, applied to tangent vectors. -/
theorem IsSlice.hasFDerivAt (p : T) (b : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun m => j m p b) ((fderiv ℝ (fun m => j m p) m).flip b) m := by
  simpa using (h.differentiableAt hm p).hasFDerivAt.clm_apply (hasFDerivAt_const b m)

/-- The derivatives of the structures of a slice are smooth. -/
theorem IsSlice.contMDiff_fderiv (m' : V) :
    ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ fun b : TangentBundle (𝓡∂ 2) T =>
      (⟨b.1, fderiv ℝ (fun m => j m b.1) m m' b.2⟩ : TangentBundle (𝓡∂ 2) T) := by
  intro b₀
  have h1 := h.contMDiffOn.contMDiffAt (x := (m, b₀))
    (prod_mem_nhds (isOpen_ball.mem_nhds hm) Filter.univ_mem)
  let G (b : TangentBundle (𝓡∂ 2) T) (m : V) : EuclideanSpace ℝ (Fin 2) :=
    tangentCoordChange (𝓡∂ 2) b.1 b₀.1 b.1 (j m b.1 b.2)
  have h2 : ContMDiffAt ((𝓡∂ 2).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (uncurry G) (b₀, m) :=
    (Bundle.contMDiffAt_totalSpace.1 h1).2.comp (b₀, m)
      (f := fun x : TangentBundle (𝓡∂ 2) T × V => (x.2, x.1))
      (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have h3 : ContMDiffAt (𝓡∂ 2).tangent 𝓘(ℝ, V →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∞
      (fun b => fderiv ℝ (G b) m) b₀ := by
    simpa only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] using!
      ContMDiffAt.mfderiv (m := ∞) G (fun _ => m) h2 contMDiffAt_const (by simp)
  refine Bundle.contMDiffAt_totalSpace.2 ⟨Bundle.contMDiff_proj _ _, ?_⟩
  refine (h3.clm_apply (contMDiffAt_const (c := m'))).congr_of_eventuallyEq (.of_forall fun b => ?_)
  have h4 := (tangentCoordChange (𝓡∂ 2) b.1 b₀.1 b.1).hasFDerivAt.comp m (h.hasFDerivAt hm b.1 b.2)
  exact congrArg (fun L : V →L[ℝ] EuclideanSpace ℝ (Fin 2) => L m') h4.fderiv.symm

end BareCurves
