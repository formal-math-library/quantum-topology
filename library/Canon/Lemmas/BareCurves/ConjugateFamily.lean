/-
Families of almost complex structures around a path, given by conjugation.
-/
import Canon.Lemmas.BareCurves.NearbyTimes
import Canon.Lemmas.StatementNotions.OpenModuli.EndomorphismFields

/-!
# Conjugate families

Let the almost complex structures of a path be nearly constant in coordinates that move along with
them.  Then conjugation by endomorphisms near the identity deforms them to constant structures.

## Main results

* `BareCurves.exists_conjFamily`: a family of structures around the path, with parameters in a
  vector space, that contains the constant structures.
-/

open Bundle Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (j a ξ : R)

/-- The part of the identity that is antilinear for the structures `a` and `j`. -/
private def antilinearPart : R :=
  (1 / 2 : ℝ) • (1 + j * a)

/-- The structure `j`, conjugated by the linear part of the identity and a perturbation. -/
private def conjStructure : R :=
  Ring.inverse (1 - antilinearPart j a + ξ) * (j * (1 - antilinearPart j a + ξ))

variable {j a ξ}

/-- The identity has no antilinear part for equal structures. -/
private theorem antilinearPart_self (hj : j * j = -1) : antilinearPart j j = 0 := by
  rw [antilinearPart, hj, add_neg_cancel, smul_zero]

/-- Small perturbations of the identity are invertible. -/
private theorem isUnit_of_norm_lt [HasSummableGeomSeries R] (h : ‖antilinearPart j a‖ < 1 / 2)
    (h' : ‖ξ‖ < 1 / 2) : IsUnit (1 - antilinearPart j a + ξ) := by
  rw [sub_add]
  exact isUnit_one_sub_of_norm_lt_one ((norm_sub_le _ _).trans_lt (by linarith))

/-- Conjugates of a structure are structures. -/
private theorem conjStructure_mul_self (hj : j * j = -1)
    (h : IsUnit (1 - antilinearPart j a + ξ)) : conjStructure j a ξ * conjStructure j a ξ = -1 := by
  rw [conjStructure, mul_assoc, mul_assoc, ← mul_assoc _ (Ring.inverse _),
    Ring.mul_inverse_cancel _ h, one_mul, ← mul_assoc j, hj, neg_one_mul, mul_neg,
    Ring.inverse_mul_cancel _ h]

/-- The linear part of the identity carries `a` to `j`. -/
private theorem conjStructure_zero (hj : j * j = -1) (ha : a * a = -1)
    (h : IsUnit (1 - antilinearPart j a)) : conjStructure j a 0 = a := by
  have h1 : j * (1 - antilinearPart j a) = (1 - antilinearPart j a) * a := by
    simp only [antilinearPart, mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm,
      smul_mul_assoc]
    rw [← mul_assoc, hj, mul_assoc, ha]
    simp only [neg_one_mul, mul_neg_one]
    module
  rw [conjStructure, add_zero, h1, ← mul_assoc, Ring.inverse_mul_cancel _ h, one_mul]

/-- The identity keeps `j`. -/
private theorem conjStructure_antilinearPart : conjStructure j a (antilinearPart j a) = j := by
  rw [conjStructure, sub_add_cancel, Ring.inverse_one, one_mul, mul_one]

/-- Conjugation is smooth. -/
private theorem contDiffAt_conjStructure [HasSummableGeomSeries R]
    (h : IsUnit (1 - antilinearPart j a + ξ)) :
    ContDiffAt ℝ ∞ (fun p : R × R => conjStructure j p.1 p.2) (a, ξ) := by
  obtain ⟨u, hu⟩ := h
  have h1 : ContDiff ℝ ∞ fun p : R × R => 1 - antilinearPart j p.1 + p.2 := by
    unfold antilinearPart
    fun_prop
  refine ContDiffAt.mul ?_ (contDiffAt_const.mul h1.contDiffAt)
  exact ContDiffAt.comp (a, ξ) (by rw [← hu]; exact contDiffAt_ringInverse ℝ u) h1.contDiffAt

end Algebra

section Conjugates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {J : ℝ → EndoField E X} {f : ℝ → X → F}
  {q₀ : ℝ × X}

omit [FiniteDimensional ℝ E] in
/-- Differentials in coordinates of the source. -/
private theorem inTangentCoordinates_mfderiv {q : ℝ × X}
    (hq : q.2 ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀.2).baseSet) :
    (show E →L[ℝ] F from inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, F) Prod.snd
      (fun q : ℝ × X => f q.1 q.2) (fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2) q₀ q) =
      (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2).comp
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀.2).continuousLinearEquivAt ℝ q.2
          hq).symm.toContinuousLinearMap := by
  have h2 : f q.1 q.2 ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) (f q₀.1 q₀.2)).baseSet := by
    simp [chartAt_self_eq]
  refine (ContinuousLinearMap.inCoordinates_eq hq h2).trans (ContinuousLinearMap.ext fun v => ?_)
  have h3 := TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) (f q₀.1 q₀.2) (f q.1 q.2)
  rw [← Trivialization.coe_continuousLinearEquivAt_eq' _ h2] at h3
  exact congrArg (fun L : F →L[ℝ] F => L _) h3

variable (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun q : ℝ × X => f q.1 q.2) q₀)
include hf

omit [FiniteDimensional ℝ E] in
/-- Differentials in coordinates are smooth. -/
private theorem contMDiffAt_inTangentCoordinates_mfderiv :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] F) ∞
      (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, F) Prod.snd (fun q : ℝ × X => f q.1 q.2)
        (fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2) q₀) q₀ :=
  ContMDiffAt.mfderiv (x₀ := q₀) (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) (n := ∞) (m := ∞)
    (fun q : ℝ × X => f q.1) Prod.snd
    (hf.comp_of_eq (f := fun p : (ℝ × X) × X => (p.1.1, p.2))
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd) rfl) contMDiffAt_snd le_rfl

variable (hi : (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q₀.1) q₀.2).IsInvertible)
include hi

omit [FiniteDimensional ℝ E] hf in
/-- Invertible differentials are invertible in coordinates. -/
private theorem isInvertible_inTangentCoordinates_mfderiv :
    (show E →L[ℝ] F from inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, F) Prod.snd
      (fun q : ℝ × X => f q.1 q.2) (fun q => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2) q₀
        q₀).IsInvertible := by
  rw [inTangentCoordinates_mfderiv (FiberBundle.mem_baseSet_trivializationAt' _)]
  exact ContinuousLinearMap.IsInvertible.comp hi ContinuousLinearMap.isInvertible_equiv

/-- Differentials near an invertible one are invertible. -/
private theorem eventually_isInvertible_mfderiv :
    ∀ᶠ q in 𝓝 q₀, (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2).IsInvertible := by
  obtain ⟨L, hL⟩ := isInvertible_inTangentCoordinates_mfderiv hi
  filter_upwards [(contMDiffAt_inTangentCoordinates_mfderiv hf).continuousAt.preimage_mem_nhds
    (hL ▸ L.nhds), continuousAt_snd.preimage_mem_nhds
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀.2).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' _))] with q ⟨L', hL'⟩ hq
  exact ContinuousLinearMap.isInvertible_comp_equiv.1
    ⟨L', hL'.trans (inTangentCoordinates_mfderiv hq)⟩

/-- The structures carried to a vector space by differentials are smooth. -/
private theorem contMDiffAt_mfderiv_conj
    (hJ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J q.1 q.2)) q₀) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun q : ℝ × X =>
      (show F →L[ℝ] F from (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2).comp ((J q.1 q.2).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2).inverse))) q₀ := by
  have hD := contMDiffAt_inTangentCoordinates_mfderiv hf
  refine (hD.clm_comp (((contMDiffAt_hom_bundle _).1 hJ).2.clm_comp
    ((isInvertible_inTangentCoordinates_mfderiv hi).contDiffAt_map_inverse.contMDiffAt.comp q₀ hD))
      ).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀.2).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' _))] with q hq
  have hq' : q.2 ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀.2).baseSet := hq
  have h3 {V : Type} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] (A : V →L[ℝ] F)
      (K : V →L[ℝ] V) (C : V ≃L[ℝ] E) : A.comp (K.comp A.inverse) =
        (A.comp C.symm.toContinuousLinearMap).comp ((C.toContinuousLinearMap.comp
          (K.comp C.symm.toContinuousLinearMap)).comp
            (A.comp C.symm.toContinuousLinearMap).inverse) := by
    rw [ContinuousLinearMap.inverse_comp_equiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  refine (h3 _ (J q.1 q.2)
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) q₀.2).continuousLinearEquivAt ℝ q.2 hq')).trans ?_
  exact (congrArg₂ (fun (D : E →L[ℝ] F) (K : E →L[ℝ] E) => D.comp (K.comp D.inverse))
    (inTangentCoordinates_mfderiv hq')
    (ContinuousLinearMap.inCoordinates_eq (σ := RingHom.id ℝ) (ϕ := J q.1 q.2) hq' hq')).symm

end Conjugates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {J : ℝ → EndoField E X}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A family of structures around a path: where the structures of the path are carried by the
differentials of a function to nearly the constant structure `j`, there are members carried to
`j`. -/
theorem exists_conjFamily (hJ : ∀ t, IsSmoothFamily J t) {f : ℝ → X → F}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞ (fun q : ℝ × X => f q.1 q.2))
    {j : F →L[ℝ] F} (hj : j * j = -1) {S Z : Set (ℝ × X)}
    (hS : ∀ q ∈ S, (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2).IsInvertible ∧
      ∀ v, (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2 (J q.1 q.2 v)) =
        j (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2 v))
    (hZ : IsCompact Z) (hZS : Z ⊆ S) :
    ∃ (e : ℝ × X → F →L[ℝ] F) (B : ℝ × (F →L[ℝ] F) → EndoField E X) (C : Set (ℝ × X)),
      IsCompact C ∧ ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F →L[ℝ] F) ∞ e ∧ (∀ q ∈ S, e q = 0) ∧
      (∀ t v, ‖v‖ < 1 / 2 → IsSmoothFamily B (t, v)) ∧ (∀ t, B (t, 0) = J t) ∧
      (∀ t v x, (t, x) ∉ C → B (t, v) x = J t x) ∧
      ∀ᶠ q in 𝓝ˢ Z, (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2).IsInvertible ∧
        ∀ v, (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2 (B (q.1, e q) q.2 v)) =
          j (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2 v) := by
  let θ (q : ℝ × X) : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (f q.1) q.2
  let a (q : ℝ × X) : F →L[ℝ] F := (θ q).comp ((J q.1 q.2).comp (θ q).inverse)
  let b (q : ℝ × X) : F →L[ℝ] F := antilinearPart j (a q)
  let O : Set (ℝ × X) := {q | (θ q).IsInvertible ∧ ‖b q‖ < 1 / 2}
  have hJs (q : ℝ × X) : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J q.1 q.2)) q := by
    obtain ⟨N, hN, -, h⟩ := hJ q.1
    exact h.contMDiffAt (prod_mem_nhds hN univ_mem)
  have hJJ (q : ℝ × X) (v : TangentSpace 𝓘(ℝ, E) q.2) : J q.1 q.2 (J q.1 q.2 v) = -v :=
    congrArg (fun A : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2 => A v)
      ((hJ q.1).isAlmostComplexStructure.comp_self q.2)
  have has {q : ℝ × X} (hq : (θ q).IsInvertible) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F →L[ℝ] F) ∞ a q :=
    contMDiffAt_mfderiv_conj (hf q) hq (hJs q)
  have hbs {q : ℝ × X} (hq : (θ q).IsInvertible) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F →L[ℝ] F) ∞ b q := by
    have h1 : ContDiff ℝ ∞ (antilinearPart j) := by
      unfold antilinearPart
      fun_prop
    exact h1.contMDiff.contMDiffAt.comp q (has hq)
  have haa {q : ℝ × X} (hq : (θ q).IsInvertible) : a q * a q = -1 :=
    ContinuousLinearMap.ext fun v => by
      simp only [a, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        hq.inverse_apply_self, hJJ, map_neg, hq.self_apply_inverse]
      rfl
  have hO : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    have h1 := eventually_isInvertible_mfderiv (hf q) hq.1
    exact h1.and ((hbs hq.1).continuousAt.norm.eventually_lt continuousAt_const hq.2)
  have hb : ∀ q ∈ S, b q = 0 := fun q hq => by
    have h1 : a q = j := ContinuousLinearMap.ext fun v => ((hS q hq).2 _).trans
      (congrArg j ((hS q hq).1.self_apply_inverse v))
    simp only [b, h1, antilinearPart_self hj]
  have hSO : S ⊆ O := fun q hq => ⟨(hS q hq).1, by rw [hb q hq, norm_zero]; norm_num⟩
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨L, hL, hZL, hLO⟩ := exists_compact_between hZ hO (hZS.trans hSO)
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (n := ⊤) hZ.isClosed hZL
  classical
  let B (p : ℝ × (F →L[ℝ] F)) (x : X) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    if (p.1, x) ∈ O then (θ (p.1, x)).inverse.comp
      ((conjStructure j (a (p.1, x)) (χ (p.1, x) • p.2)).comp (θ (p.1, x))) else J p.1 x
  have hB0 (t : ℝ) (v : F →L[ℝ] F) (x : X) (h : χ (t, x) • v = 0) : B (t, v) x = J t x := by
    by_cases hx : (t, x) ∈ O
    · have h2 : IsUnit (1 - b (t, x)) := by
        have := isUnit_of_norm_lt (ξ := 0) hx.2 (by simp)
        rwa [add_zero] at this
      simp only [B, if_pos hx, h, conjStructure_zero hj (haa hx.1) h2]
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [a, ContinuousLinearMap.comp_apply, hx.1.inverse_apply_self]
    · exact if_neg hx
  have hχv (q : ℝ × X) {v : F →L[ℝ] F} (hv : ‖v‖ < 1 / 2) : ‖χ q • v‖ < 1 / 2 := by
    refine lt_of_le_of_lt ?_ hv
    rw [norm_smul, Real.norm_of_nonneg (hχ q).1]
    exact mul_le_of_le_one_left (norm_nonneg v) (hχ q).2
  have hBB (t : ℝ) (v : F →L[ℝ] F) (hv : ‖v‖ < 1 / 2) (x : X) :
      (B (t, v) x).comp (B (t, v) x) = -.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    by_cases hx : (t, x) ∈ O
    · have h1 := conjStructure_mul_self hj (isUnit_of_norm_lt hx.2 (hχv (t, x) hv))
      simp only [B, if_pos hx]
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [ContinuousLinearMap.comp_apply, hx.1.self_apply_inverse]
      have h2 := congrArg (fun A : F →L[ℝ] F => (θ (t, x)).inverse (A (θ (t, x) w))) h1
      simp only [mul_apply_eq_comp] at h2
      refine h2.trans ((map_neg _ _).trans (congrArg Neg.neg (hx.1.inverse_apply_self w)))
    · simp only [B, if_neg hx]
      exact (hJ t).isAlmostComplexStructure.comp_self x
  have hBs (t : ℝ) (v : F →L[ℝ] F) (hv : ‖v‖ < 1 / 2) (x : X) :
      ContMDiffAt (𝓘(ℝ, ℝ × (F →L[ℝ] F)).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : (ℝ × (F →L[ℝ] F)) × X => TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (B q.1 q.2)) ((t, v), x) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × (F →L[ℝ] F)).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun q : (ℝ × (F →L[ℝ] F)) × X => (q.1.1, q.2)) :=
      (contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    by_cases hx : (t, x) ∈ L
    · have h2 : ContMDiffAt (𝓘(ℝ, ℝ × (F →L[ℝ] F)).prod 𝓘(ℝ, E)) 𝓘(ℝ, F →L[ℝ] F) ∞
          (fun q : (ℝ × (F →L[ℝ] F)) × X =>
            conjStructure j (a (q.1.1, q.2)) (χ (q.1.1, q.2) • q.1.2)) ((t, v), x) := by
        have h3 := contDiffAt_conjStructure (isUnit_of_norm_lt (hLO hx).2 (hχv (t, x) hv))
        exact ContMDiffAt.comp ((t, v), x) h3.contMDiffAt
          ((ContMDiffAt.comp ((t, v), x) (has (hLO hx).1) h1.contMDiffAt).prodMk_space
            ((χ.contMDiff.comp h1).contMDiffAt.smul
              (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffAt))
      refine (StatementNotions.OpenModuli.contMDiffAt_conj_mfderiv (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F))
        (f := fun q : (ℝ × (F →L[ℝ] F)) × X => f q.1.1) (g := Prod.snd) (q₀ := ((t, v), x))
        (σ := fun q => (show F →L[ℝ] F from
          conjStructure j (a (q.1.1, q.2)) (χ (q.1.1, q.2) • q.1.2)))
        (hf.comp (((contDiff_fst.contMDiff.comp contMDiff_fst).comp contMDiff_fst).prodMk
          contMDiff_snd)).contMDiffAt contMDiffAt_snd (hLO hx).1 ?_).congr_of_eventuallyEq ?_
      · refine (contMDiffAt_hom_bundle _).2 ⟨(hf.comp h1).contMDiffAt, ?_⟩
        simp only [inCoordinates_tangent_bundle_core_model_space]
        exact h2
      · filter_upwards [h1.continuous.continuousAt.preimage_mem_nhds
          (hO.mem_nhds (hLO hx))] with q hq
        exact congrArg (TotalSpace.mk' (E →L[ℝ] E) q.2) (if_pos hq)
    · refine ((hJs (t, x)).comp ((t, v), x) h1.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [h1.continuous.continuousAt.preimage_mem_nhds
        (hL.isClosed.isOpen_compl.mem_nhds hx)] with q hq
      exact congrArg (TotalSpace.mk' (E →L[ℝ] E) q.2)
        (hB0 q.1.1 q.1.2 q.2 (by rw [hχ0 _ hq, zero_smul]))
  refine ⟨fun q => χ q • b q, B, L, hL, fun q => ?_, fun q hq => ?_, fun t v hv => ?_,
    fun t => funext fun x => hB0 t 0 x (smul_zero _), fun t v x hx => hB0 t v x ?_, ?_⟩
  · by_cases hq : q ∈ L
    · exact (χ.contMDiff q).smul (hbs (hLO hq).1)
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hq] with p hp
      rw [hχ0 _ hp, zero_smul]
  · beta_reduce
    rw [hb q hq, smul_zero]
  · refine ⟨univ ×ˢ ball 0 (1 / 2),
      prod_mem_nhds univ_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv)),
      fun p hp => ⟨hBB p.1 p.2 (by simpa using hp.2), fun x => ?_⟩, fun p hp => ?_⟩
    · exact (hBs p.1 p.2 (by simpa using hp.2) x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    · exact (hBs p.1.1 p.1.2 (by simpa using hp.1.2) p.2).contMDiffWithinAt
  · rw [hχ0 _ hx, zero_smul]
  · filter_upwards [hχ1, hO.mem_nhdsSet.2 (hZS.trans hSO)] with q hq hqO
    refine ⟨hqO.1, fun v => ?_⟩
    have h1 : B (q.1, χ q • b q) q.2 = (θ q).inverse.comp (j.comp (θ q)) := by
      simp only [B, if_pos hqO, hq, one_smul]
      rw [conjStructure_antilinearPart]
    refine (congrArg (fun A : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2 =>
      θ q (A v)) h1).trans ?_
    exact hqO.1.self_apply_inverse _

end BareCurves
