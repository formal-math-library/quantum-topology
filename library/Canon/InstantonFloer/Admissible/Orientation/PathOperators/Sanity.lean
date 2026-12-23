/-
Tests for the operators that orient the trajectories of the instanton equations.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.InstantonFloer.Admissible.Orientation.PathOperators
import Canon.InstantonFloer.Webs.Bifold.Sanity
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Lifts
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Field
import Canon.Lemmas.InstantonFloer.Admissible.SingularFields
import Canon.Lemmas.InstantonFloer.Admissible.SlowSections
import Canon.Lemmas.InstantonFloer.Admissible.UnitVectorFields
import Canon.Lemmas.InstantonFloer.ComplexStructure
import Canon.Lemmas.InstantonFloer.Webs.SpaceHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.CutOffs
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators

/-!
# Tests for the operators of connections

A unit field is a smooth vector field of length one on the manifold.  Its complex structure squares
to `-1`, commutes with the symbol of the Hessian and has the values of left multiplication by the
field.  The deformed Hessian runs from the Hessian to an operator that commutes with it.  The
operator of a connection is the linearised operator late and complex linear early, where the term
`I` turns the sections.  On a closed manifold it is Fredholm, and every way to switch between the
two operators gives the same orientations.

By a link the field is a vector field that is tangent to it.  Every link in a framed closed manifold
has such fields, and a web with a vertex has none.  In flat coordinates the operators are `∂̄ + ∂̄*`
with the complex structure added, by the link too.  The fields and operators are also compared with
those of the excision theory.
-/

noncomputable section

namespace InstantonFloer.Admissible

open scoped Manifold ContDiff Topology
open Set Filter Module InstantonWeb InstantonWeb.FlatModel

namespace OrientationSanity

open InstantonWeb.SpaceHessian
open GaugeAnalysis (extendedHessian_linear pairForms)
open FurtherProofs.InstantonKnot.Official (differentiableAt_time isLinearMap_restrictPair
  pairI_mem_pairForms restrictPair_congr restrictPair_eq_self restrictPair_pairI)

/-! ### Complex linear parts -/

section Vectors

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {R J E D : V → V} (hR : IsLinearMap ℝ R)
  (hJ : IsLinearMap ℝ J) (hRJ : ∀ u, R (J u) = J (R u)) (hJJ : ∀ u, J (J (R u)) = -R u)
  {S : Submodule ℝ V} (hS : ∀ u ∈ S, R u = u ∧ J u ∈ S)
  (hE : ∀ u ∈ S, ∀ v ∈ S, ∀ c : ℝ, R (E (u + c • v)) = R (E u) + c • R (E v))
  (hD : ∀ u, D u = (1 - 1 / 2 : ℝ) • E u - (1 / 2 : ℝ) • J (E (J u)) + (1 : ℝ) • J u)
  {u : V} (hu : u ∈ S)

include hR hJ hRJ hJJ hS hE hD hu

theorem commute_aux : R (D (J u)) = J (R (D u)) := by
  have h0 : R (E 0) = 0 := by simpa using hE 0 (zero_mem _) 0 (zero_mem _) 1
  have h1 : R (E (-u)) = -R (E u) := by simpa [h0] using hE 0 (zero_mem _) u hu (-1)
  have h2 : J (J u) = -u := by rw [← (hS u hu).1, hJJ]
  simp only [hD, h2, hR.map_add, hR.map_sub, hR.map_smul, hR.map_neg, hRJ, h1, hJ.map_add,
    hJ.map_sub, hJ.map_smul, hJ.map_neg, hJJ, (hS u hu).1]
  module

theorem turn_aux {v d w r : V} {c s : ℝ} (hd : R d = R (c • v - s • J v - s • u - c • J u))
    (hw : w = c • u - s • J u) (hr : r = R (v + (1 / 2 : ℝ) • (E u - J (E (J u))))) :
    R (d + D w) = c • r - s • J r := by
  have h0 : R (E 0) = 0 := by simpa using hE 0 (zero_mem _) 0 (zero_mem _) 1
  have h1 (c : ℝ) : R (E (c • u)) = c • R (E u) := by
    simpa [h0] using hE 0 (zero_mem _) u hu c
  have h2 : J (J u) = -u := by rw [← (hS u hu).1, hJJ]
  have h3 : J (c • u - s • J u) = s • u + c • J u := by
    rw [hJ.map_sub, hJ.map_smul, hJ.map_smul, h2]
    module
  have h4 : R (E (c • u - s • J u)) = c • R (E u) - s • R (E (J u)) := by
    rw [sub_eq_add_neg, ← neg_smul, hE _ (S.smul_mem c hu) _ (hS u hu).2, h1]
    module
  have h5 : R (E (s • u + c • J u)) = s • R (E u) + c • R (E (J u)) := by
    rw [hE _ (S.smul_mem s hu) _ (hS u hu).2, h1]
  simp only [hD, hw, hr, h3, hR.map_add, hR.map_sub, hR.map_smul, hRJ, h4, h5, hd, hJ.map_add,
    hJ.map_sub, hJ.map_smul, hJJ, (hS u hu).1]
  module

end Vectors

/-- The derivative of a path of turned vectors. -/
theorem hasDerivAt_turn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ → F}
    {a' b' : F} {t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => Real.cos s • a s - Real.sin s • b s)
      (Real.cos t • a' - Real.sin t • b' - Real.sin t • a t - Real.cos t • b t) t := by
  convert ((Real.hasDerivAt_cos t).fun_smul ha).fun_sub
    ((Real.hasDerivAt_sin t).fun_smul hb) using 1
  module

/-! ### The complex structure -/

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {g : BifoldMetric A}

/-- The complex structure is linear. -/
theorem isLinearMap_pairI (ξ : UnitField g) : IsLinearMap ℝ ξ.pairI where
  map_add u v := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp [UnitField.pairI, starTwo, Fin.sum_univ_three] <;> module
  map_smul c u := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    simp [UnitField.pairI, starTwo, Fin.sum_univ_three] <;> module

/-- Its square is `-1` on the charts. -/
theorem pairI_pairI (ξ : UnitField g) (u : FramePair A) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) :
    (ξ.pairI (ξ.pairI u)).1 i x = -u.1 i x ∧
      ∀ μ, (ξ.pairI (ξ.pairI u)).2 i x μ = -u.2 i x μ := by
  have hG := g.posDef_gram i x hx
  have hs : ∀ a b, g.gram i x a b = g.gram i x b a := fun a b => by
    simpa using hG.1.apply b a
  have htt : (Real.sqrt (g.gram i x).det)⁻¹ * (Real.sqrt (g.gram i x).det)⁻¹ *
      (g.gram i x 0 0 * g.gram i x 1 1 * g.gram i x 2 2 -
        g.gram i x 0 0 * g.gram i x 1 2 * g.gram i x 1 2 -
        g.gram i x 0 1 * g.gram i x 0 1 * g.gram i x 2 2 +
        g.gram i x 0 1 * g.gram i x 1 2 * g.gram i x 0 2 +
        g.gram i x 0 2 * g.gram i x 0 1 * g.gram i x 1 2 -
        g.gram i x 0 2 * g.gram i x 1 1 * g.gram i x 0 2) = 1 := by
    have hd : (g.gram i x).det = g.gram i x 0 0 * g.gram i x 1 1 * g.gram i x 2 2 -
        g.gram i x 0 0 * g.gram i x 1 2 * g.gram i x 1 2 -
        g.gram i x 0 1 * g.gram i x 0 1 * g.gram i x 2 2 +
        g.gram i x 0 1 * g.gram i x 1 2 * g.gram i x 0 2 +
        g.gram i x 0 2 * g.gram i x 0 1 * g.gram i x 1 2 -
        g.gram i x 0 2 * g.gram i x 1 1 * g.gram i x 0 2 := by
      rw [Matrix.det_fin_three, hs 1 0, hs 2 0, hs 2 1]
    rw [← hd]
    have h0 : Real.sqrt (g.gram i x).det ≠ 0 := (Real.sqrt_pos.2 hG.det_pos).ne'
    nth_rewrite 3 [← Real.mul_self_sqrt hG.det_pos.le]
    field_simp
  have hu := ξ.unit i x hx
  have comp : ∀ c : End3 →ₗ[ℝ] ℝ, c ((ξ.pairI (ξ.pairI u)).1 i x) = -c (u.1 i x) ∧
      ∀ μ, c ((ξ.pairI (ξ.pairI u)).2 i x μ) = -c (u.2 i x μ) := by
    intro c
    have k := SingularInstanton.complexStructure_sq_aux (g.gram i x 0 0) (g.gram i x 0 1)
      (g.gram i x 0 2) (g.gram i x 1 1) (g.gram i x 1 2) (g.gram i x 2 2)
      (Real.sqrt (g.gram i x).det)⁻¹ (ξ.toFun i x 0) (ξ.toFun i x 1) (ξ.toFun i x 2)
      (c (u.1 i x)) (c (u.2 i x 0)) (c (u.2 i x 1)) (c (u.2 i x 2)) htt
      (by
        simp only [Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1] at hu
        linear_combination hu)
    simp only at k
    refine ⟨?_, fun μ => ?_⟩
    · simp only [UnitField.pairI, UnitField.flat, starTwo, Fin.sum_univ_three, map_neg, map_add,
        map_sub, map_smul, smul_eq_mul, hs 1 0, hs 2 0, hs 2 1, Fin.isValue, zero_add,
        Fin.reduceAdd]
      linear_combination (-1 : ℝ) * k.1
    · fin_cases μ
      · simp only [UnitField.pairI, UnitField.flat, starTwo, Fin.sum_univ_three, map_neg, map_add,
          map_sub, map_smul, smul_eq_mul, hs 1 0, hs 2 0, hs 2 1, Fin.isValue, zero_add,
          Fin.reduceAdd, Fin.zero_eta]
        linear_combination k.2.1
      · simp only [UnitField.pairI, UnitField.flat, starTwo, Fin.sum_univ_three, map_neg, map_add,
          map_sub, map_smul, smul_eq_mul, hs 1 0, hs 2 0, hs 2 1, Fin.isValue, zero_add,
          Fin.reduceAdd, Fin.mk_one]
        linear_combination k.2.2.1
      · simp only [UnitField.pairI, UnitField.flat, starTwo, Fin.sum_univ_three, map_neg, map_add,
          map_sub, map_smul, smul_eq_mul, hs 1 0, hs 2 0, hs 2 1, Fin.isValue, zero_add,
          Fin.reduceAdd, Fin.reduceFinMk]
        linear_combination k.2.2.2
  refine ⟨?_, fun μ => ?_⟩
  · refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_
    exact (comp (((EuclideanSpace.proj (𝕜 := ℝ) k).comp
      (ContinuousLinearMap.apply ℝ _ v)).toLinearMap)).1
  · refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_
    exact (comp (((EuclideanSpace.proj (𝕜 := ℝ) k).comp
      (ContinuousLinearMap.apply ℝ _ v)).toLinearMap)).2 μ

theorem hasDerivAt_pairI (ξ : UnitField g) {u : FramePairPath A} {t : ℝ}
    (h : ∀ i x, DifferentiableAt ℝ (fun s => (u s).1 i x) t)
    (h' : ∀ i x μ, DifferentiableAt ℝ (fun s => (u s).2 i x μ) t) (i : A.Index) (x : Coord 3) :
    HasDerivAt (fun s => (ξ.pairI (u s)).1 i x) ((ξ.pairI (timeDeriv u t)).1 i x) t ∧
      ∀ μ, HasDerivAt (fun s => (ξ.pairI (u s)).2 i x μ) ((ξ.pairI (timeDeriv u t)).2 i x μ) t :=
  ⟨(HasDerivAt.fun_sum fun μ _ => (h' i x μ).hasDerivAt.const_smul (ξ.toFun i x μ)).fun_neg,
    fun μ => ((h i x).hasDerivAt.const_smul (ξ.flat i x μ)).fun_add
      ((HasDerivAt.fun_sum fun d _ =>
        (((h' i x (d + 2)).hasDerivAt.const_smul (ξ.flat i x (d + 1))).fun_sub
          ((h' i x (d + 1)).hasDerivAt.const_smul (ξ.flat i x (d + 2)))).const_smul
            (g.gram i x μ d)).const_smul (Real.sqrt (g.gram i x).det)⁻¹)⟩

/-- It commutes with the derivative in time. -/
theorem timeDeriv_pairI (ξ : UnitField g) {u : FramePairPath A} {t : ℝ}
    (h : ∀ i x, DifferentiableAt ℝ (fun s => (u s).1 i x) t)
    (h' : ∀ i x μ, DifferentiableAt ℝ (fun s => (u s).2 i x μ) t) :
    timeDeriv (fun s => ξ.pairI (u s)) t = ξ.pairI (timeDeriv u t) :=
  Prod.ext (funext fun i => funext fun x => (hasDerivAt_pairI ξ h h' i x).1.deriv)
    (funext fun i => funext fun x => funext fun μ => ((hasDerivAt_pairI ξ h h' i x).2 μ).deriv)

variable {w : Set M} (ξ : UnitField g) (π : Perturbation A univ w) {P : BifoldBundle A}
  (L : SpinLift P (univ \ (S ∪ w)))

/-- At the parameter `0` the deformed operator is the Hessian. -/
theorem deformedHessian_zero (B : FrameOneForm A) (u : FramePair A) :
    deformedHessian ξ π L 0 B u = extendedHessian g π L B u := by
  rw [deformedHessian]
  module

/-- At the parameter `0` the operator along a path of connections is the linearised operator of
the path. -/
theorem pathOperator_zero (B : ℝ → FrameOneForm A) (u : FramePairPath A) :
    pathOperator ξ π L B (fun _ => 0) u =
      fun t => restrictPair (linearizedOperator g π L B u t) := by
  funext t
  simp [pathOperator, linearizedOperator, timeDeriv, deformedHessian_zero]

/-- After the time `0` the operator of a critical connection is the linearised operator of the
constant path. -/
theorem endOperator_apply_of_nonneg (α : FrameOneForm A) (u : FramePairPath A) {t : ℝ}
    (ht : 0 ≤ t) :
    endOperator ξ π L α u t = restrictPair (linearizedOperator g π L (fun _ => α) u t) := by
  simp [endOperator, pathOperator, linearizedOperator, timeDeriv, deformedHessian_zero,
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)]

/-- Before the time `-1` it is the operator of the parameter `1`. -/
theorem endOperator_apply_of_le (α : FrameOneForm A) (u : FramePairPath A) {t : ℝ}
    (ht : t ≤ -1) :
    endOperator ξ π L α u t = restrictPair (timeDeriv u t + deformedHessian ξ π L 1 α (u t)) := by
  simp [endOperator, pathOperator, Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith)]

/-- The sections of `u`, turned by the complex structure at unit speed. -/
def turned (ξ : UnitField g) (u : FramePairPath A) : FramePairPath A :=
  fun t => Real.cos t • u t - Real.sin t • ξ.pairI (u t)

/-- The derivative in time plus the complex linear part of the Hessian. -/
def complexOperator (B : ℝ → FrameOneForm A) (u : FramePairPath A) : FramePairPath A :=
  fun t => restrictPair (timeDeriv u t + (1 / 2 : ℝ) • (extendedHessian g π L (B t) (u t) -
    ξ.pairI (extendedHessian g π L (B t) (ξ.pairI (u t)))))

theorem differentiableAt_fst {u : FramePairPath A} (hu : u ∈ weightedSections P) (t : ℝ)
    (i : A.Index) (x : Coord 3) : DifferentiableAt ℝ (fun s => (u s).1 i x) t := by
  by_cases hx : x ∈ A.domain i
  · exact differentiableAt_time (A.isOpen_domain i) (hu.2.1 i).1 hx t
  · simp [(hu.1 _).1.2.1 i x hx]

theorem differentiableAt_snd {u : FramePairPath A} (hu : u ∈ weightedSections P) (t : ℝ)
    (i : A.Index) (x : Coord 3) (μ : Fin 3) : DifferentiableAt ℝ (fun s => (u s).2 i x μ) t := by
  by_cases hx : x ∈ A.domain i
  · exact differentiableAt_time (A.isOpen_domain i) ((hu.2.1 i).2 μ) hx t
  · simp [(hu.1 _).2.2.1 i x hx]

section Sections

/-- Twice the complex structure is minus one on the sections of a bundle. -/
theorem pairI_pairI_restrictPair (u : FramePair A) :
    ξ.pairI (ξ.pairI (restrictPair u)) = -restrictPair u := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;> by_cases hx : x ∈ A.domain i
  · exact (pairI_pairI ξ _ hx).1
  · simp [UnitField.pairI, restrictPair, starTwo, hx, smul_zero_end]
  · exact (pairI_pairI ξ _ hx).2 μ
  · simp [UnitField.pairI, restrictPair, starTwo, hx, smul_zero_end]

variable [IsManifold I ∞ M] [T2Space M] (hA : A.IsOriented)

/-- The extended Hessian is linear on the sections of a bundle. -/
theorem extendedHessian_add_smul {B : FrameOneForm A} (hB : P.IsConnection B) {u v : FramePair A}
    (hu : u ∈ pairForms P) (hv : v ∈ pairForms P) (c : ℝ) :
    restrictPair (extendedHessian g π L B (u + c • v)) =
      restrictPair (extendedHessian g π L B u) + c • restrictPair (extendedHessian g π L B v) := by
  rw [← isLinearMap_restrictPair.map_smul, ← isLinearMap_restrictPair.map_add]
  exact restrictPair_congr fun i x hx => extendedHessian_linear g π L hB hu hv c hx

include hA

/-- At the parameter `1` the deformed operator commutes with the complex structure. -/
theorem deformedHessian_one_pairI {B : FrameOneForm A} (hB : P.IsConnection B) {u : FramePair A}
    (hu : u ∈ pairForms P) : restrictPair (deformedHessian ξ π L 1 B (ξ.pairI u)) =
      ξ.pairI (restrictPair (deformedHessian ξ π L 1 B u)) :=
  commute_aux isLinearMap_restrictPair (isLinearMap_pairI ξ) (restrictPair_pairI ξ)
    (pairI_pairI_restrictPair ξ)
    (fun _ hv => ⟨restrictPair_eq_self hv, pairI_mem_pairForms hA ξ hv⟩)
    (fun _ hv _ hv' => extendedHessian_add_smul π L hB hv hv') (fun _ => rfl) hu

/-- Before the time `-1` the operator of a connection is complex linear. -/
theorem endOperator_pairI {α : FrameOneForm A} (hα : P.IsConnection α) {u : FramePairPath A}
    (hu : u ∈ weightedSections P) {t : ℝ} (ht : t ≤ -1) :
    endOperator ξ π L α (fun s => ξ.pairI (u s)) t = ξ.pairI (endOperator ξ π L α u t) := by
  rw [endOperator_apply_of_le _ _ _ _ _ ht, endOperator_apply_of_le _ _ _ _ _ ht,
    isLinearMap_restrictPair.map_add, isLinearMap_restrictPair.map_add,
    timeDeriv_pairI ξ (differentiableAt_fst hu t) (differentiableAt_snd hu t),
    deformedHessian_one_pairI ξ π L hA hα (hu.1 t), restrictPair_pairI,
    (isLinearMap_pairI ξ).map_add]

/-- The term `I` of the complex version turns the sections: on turned sections the operator is the
derivative in time plus the complex linear part of the Hessian. -/
theorem pathOperator_turned {B : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
    {u : FramePairPath A} (hu : u ∈ weightedSections P) :
    pathOperator ξ π L B (fun _ => 1) (turned ξ u) = turned ξ (complexOperator ξ π L B u) := by
  funext t
  have h := hasDerivAt_pairI ξ (differentiableAt_fst hu t) (differentiableAt_snd hu t)
  refine turn_aux isLinearMap_restrictPair (isLinearMap_pairI ξ) (restrictPair_pairI ξ)
    (pairI_pairI_restrictPair ξ)
    (fun _ hv => ⟨restrictPair_eq_self hv, pairI_mem_pairForms hA ξ hv⟩)
    (fun _ hv _ hv' => extendedHessian_add_smul π L (hB t) hv hv')
    (fun _ => rfl) (hu.1 t) (congrArg _ (Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_))) rfl rfl
  · exact (hasDerivAt_turn (differentiableAt_fst hu t i x).hasDerivAt (h i x).1).deriv
  · exact (hasDerivAt_turn (differentiableAt_snd hu t i x μ).hasDerivAt ((h i x).2 μ)).deriv

end Sections

end General

/-! ### Manifolds -/

section Manifolds

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} [IsManifold I ∞ M]

/-- The components of a unit field are those of a smooth vector field on the manifold. -/
theorem exists_vectorField (ξ : UnitField g) : ∃ X : (p : M) → TangentSpace I p,
    ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I M)) ∧
      ∀ i, ∀ x ∈ A.domain i,
        mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (ξ.toFun i x) = X (A.chart i x) :=
  ξ.exists_vectorField

/-- Every smooth vector field of length one on the manifold is a unit field. -/
theorem exists_unitField {X : (p : M) → TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I M)))
    (hu : ∀ i, ∀ x ∈ A.domain i, ∀ v : Coord 3,
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x v = X (A.chart i x) →
        ∑ μ, ∑ ν, g.gram i x μ ν * v μ * v ν = 1) :
    ∃ ξ : UnitField g, ∀ i, ∀ x ∈ A.domain i,
      mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (ξ.toFun i x) = X (A.chart i x) :=
  InstantonFloer.Admissible.exists_unitField hX hu

end Manifolds

section Closed

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M] {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A}
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g) {w : Set M}
  (π : Perturbation A univ w) {P : BifoldBundle A} (L : SpinLift P (univ \ (∅ ∪ w)))
  {α : FrameOneForm A} (hα : P.IsConnection α)

include ho hA hα

/-- On a closed manifold the operator of every connection is Fredholm: it has a framing. -/
theorem exists_isFraming : ∃ b, IsFraming P (endOperator ξ π L α) b :=
  FurtherProofs.InstantonKnot.Official.exists_isFraming_endOperator ho hA ξ hα

/-- Every way to switch from the complex version to the linearised operator gives the same
orientations: transport along the means of two cut-offs carries framings to framings, by exactly one
sign. -/
theorem exists_isTransportSign {s s' : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hs' : ContDiff ℝ ∞ s') {R : ℝ}
    (h1 : ∀ t ≤ -R, s t = 1 ∧ s' t = 1) (h0 : ∀ t ≥ R, s t = 0 ∧ s' t = 0) :
    (∃ b, IsFraming P (pathOperator ξ π L (fun _ => α) s) b) ∧
      ∀ b b', IsFraming P (pathOperator ξ π L (fun _ => α) s) b →
        IsFraming P (pathOperator ξ π L (fun _ => α) s') b' → ∃ σ : ℤ, IsUnit σ ∧ ∀ σ' : ℤ,
          IsTransportSign P
            (fun _ x => pathOperator ξ π L (fun _ => α) fun t => (1 - x) * s t + x * s' t)
            (fun _ => b) (fun _ => b') σ' ↔ σ' = σ := by
  refine ⟨FurtherProofs.InstantonKnot.Official.exists_isFraming_of_cutOff ho hA ξ π L hα hs
    (fun t ht => (h1 t ht).1) fun t ht => (h0 t ht).1, fun b b' hb hb' => ?_⟩
  refine FurtherProofs.InstantonKnot.Official.exists_isTransportSign_of_cutOffs ho hA ξ π L hα
    (R := R) (c := fun x t => (1 - x) * s t + x * s' t) ?_ (fun x => ?_)
    (fun x t ht => by rw [(h1 t ht).1, (h1 t ht).2]; ring)
    (fun x t ht => by rw [(h0 t ht).1, (h0 t ht).2]; ring) (by simpa using hb) (by simpa using hb')
  · have := hs.continuous
    have := hs'.continuous
    fun_prop
  · fun_prop

end Closed

/-! ### Space -/

theorem one_smul_end (a : End3) : (1 : ℝ) • a = a := one_smul ℝ a

/-- The field `∂/∂x₀` of space. -/
def constField : UnitField flatMetric where
  toFun _ _ := EuclideanSpace.single 0 1
  contDiffOn_toFun _ := contDiffOn_const
  unit _ x _ := by
    show ∑ μ, ∑ ν, (1 : Matrix (Fin 3) (Fin 3) ℝ) μ ν * _ * _ = 1
    simp [Matrix.one_apply]
  fderiv_lift i j U ψ hl r hr := by
    rw [(smoothAtlas_lift hl hr).1.fderiv_eq, fderiv_id]
    rfl

/-- The field that turns with `x₂` in the plane of `∂/∂x₀` and `∂/∂x₁`. -/
def turningField : UnitField flatMetric where
  toFun _ x := pt (Real.cos (x 2)) (Real.sin (x 2)) 0
  contDiffOn_toFun _ := by
    refine (contDiff_euclidean.2 fun k => ?_).contDiffOn
    fin_cases k
    · exact Real.contDiff_cos.comp (contDiff_piLp_apply (p := 2))
    · exact Real.contDiff_sin.comp (contDiff_piLp_apply (p := 2))
    · exact contDiff_const
  unit _ x _ := by
    show ∑ μ, ∑ ν, (1 : Matrix (Fin 3) (Fin 3) ℝ) μ ν * _ * _ = 1
    simp [Fin.sum_univ_three, Matrix.one_apply]
    linear_combination Real.sin_sq_add_cos_sq (x 2)
  fderiv_lift i j U ψ hl r hr := by
    obtain ⟨h, h'⟩ := smoothAtlas_lift hl hr
    rw [h.fderiv_eq, fderiv_id, h']
    rfl

/-- A field of length two is no unit field. -/
theorem not_exists_double : ¬ ∃ ξ : UnitField flatMetric,
    ξ.toFun = fun _ _ => EuclideanSpace.single 0 2 := by
  rintro ⟨ξ, h⟩
  have := ξ.unit () 0 (mem_univ _)
  rw [h] at this
  simp [gram_flat, Matrix.one_apply] at this
  norm_num at this

/-- A field that jumps is no unit field. -/
theorem not_exists_rough : ¬ ∃ ξ : UnitField flatMetric,
    ξ.toFun = fun _ x => EuclideanSpace.single 0 (if 0 ≤ x 0 then 1 else -1) := by
  rintro ⟨ξ, h⟩
  have hc : Continuous (ξ.toFun ()) := (contDiffOn_univ.1 (ξ.contDiffOn_toFun ())).continuous
  have hv : Continuous fun s : ℝ => ξ.toFun () (pt s 0 0) 0 := by
    refine (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp (hc.comp ?_)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num) hv.continuousOn
    (show (0 : ℝ) ∈ Icc (ξ.toFun () (pt (-1) 0 0) 0) (ξ.toFun () (pt 0 0 0) 0) by
      norm_num [h])
  rw [h] at ht
  simp at ht
  by_cases h0 : 0 ≤ t <;> simp [h0] at ht

/-- For `ξ = ∂/∂x₀` the complex structure sends `(γ, b)` to
`(-b₀, γ dx₀ - b₂ dx₁ + b₁ dx₂)`. -/
theorem pairI_constField (u : FramePair (smoothAtlas 3)) (x : Coord 3) :
    (constField.pairI u).1 () x = -u.2 () x 0 ∧ (constField.pairI u).2 () x 0 = u.1 () x ∧
      (constField.pairI u).2 () x 1 = -u.2 () x 2 ∧ (constField.pairI u).2 () x 2 = u.2 () x 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [UnitField.pairI, UnitField.flat, constField, starTwo, gram_flat, Fin.sum_univ_three,
      zero_smul_end]

theorem mul_neg_end (a b : End3) : a * -b = -(a * b) := mul_neg a b

theorem neg_mul_end (a b : End3) : -a * b = -(a * b) := neg_mul a b

theorem pairI_pairI_flat (ξ : UnitField flatMetric) (u : FramePair (smoothAtlas 3)) :
    ξ.pairI (ξ.pairI u) = -u :=
  Prod.ext (funext fun _ => funext fun x => (pairI_pairI ξ u (mem_univ x)).1)
    (funext fun _ => funext fun x => funext fun μ => (pairI_pairI ξ u (mem_univ x)).2 μ)

theorem pderiv_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 3)
    (f : Coord 3 → F) (x : Coord 3) : pderiv μ (fun y => -f y) x = -pderiv μ f x := by
  simp [pderiv, fderiv_fun_neg]

theorem pderiv_neg' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Fin 3)
    (f : Coord 3 → F) (x : Coord 3) : pderiv μ (-f) x = -pderiv μ f x :=
  pderiv_neg μ f x

/-- Without perturbation the extended Hessian is odd. -/
theorem extendedHessian_neg (B : FrameOneForm (smoothAtlas 3)) (u : FramePair (smoothAtlas 3)) :
    extendedHessian flatMetric noTerms spaceLift B (-u) =
      -extendedHessian flatMetric noTerms spaceLift B u := by
  have hr : ∀ i μ, raised flatMetric (-u.2) i μ = fun y => -raised flatMetric u.2 i μ y := by
    intro i μ
    funext y
    simp [raised, Finset.sum_neg_distrib]
  refine Prod.ext ?_ ?_
  · funext i x
    show -covAdjoint flatMetric B (-u.2) i x = - -covAdjoint flatMetric B u.2 i x
    simp only [covAdjoint, hr, pderiv_neg, mul_neg_end, neg_mul_end, Fin.sum_univ_three]
    module
  · funext i x μ
    simp only [extendedHessian, gradientDeriv_noTerms, Prod.snd_neg, Prod.fst_neg, Pi.sub_apply,
      Pi.neg_apply, starTwo, covCurl, covDeriv, pderiv_neg, pderiv_neg', mul_neg_end,
      neg_mul_end, Fin.sum_univ_three, add_zero]
    module

theorem pderiv_smul {f : Coord 3 → ℝ} {b : Coord 3 → End3} {x : Coord 3}
    (hf : DifferentiableAt ℝ f x) (hb : DifferentiableAt ℝ b x) (μ : Fin 3) :
    pderiv μ (fun y => f y • b y) x = pderiv μ f x • b x + f x • pderiv μ b x := by
  rw [pderiv, fderiv_fun_smul hf hb]
  simp [pderiv, add_comm]

theorem mul_smul_end (c : ℝ) (a b : End3) : a * c • b = c • (a * b) :=
  ContinuousLinearMap.ext fun v => a.map_smul c (b v)

theorem smul_mul_end (c : ℝ) (a b : End3) : c • a * b = c • (a * b) := rfl

/-- A pair times a function. -/
def timesFun (f : Coord 3 → ℝ) (u : FramePair (smoothAtlas 3)) : FramePair (smoothAtlas 3) :=
  (fun i x => f x • u.1 i x, fun i x μ => f x • u.2 i x μ)

/-- The commutator of the Hessian with a function: its symbol at the differential. -/
theorem extendedHessian_timesFun (B : FrameOneForm (smoothAtlas 3)) {f : Coord 3 → ℝ}
    (hf : Differentiable ℝ f) {u : FramePair (smoothAtlas 3)} (h : Differentiable ℝ (u.1 ()))
    (h' : ∀ μ, Differentiable ℝ fun x => u.2 () x μ) :
    extendedHessian flatMetric noTerms spaceLift B (timesFun f u) -
        timesFun f (extendedHessian flatMetric noTerms spaceLift B u) =
      (fun _ x => ∑ μ, pderiv μ f x • u.2 () x μ, fun _ x μ =>
        pderiv (μ + 1) f x • u.2 () x (μ + 2) - pderiv (μ + 2) f x • u.2 () x (μ + 1) -
          pderiv μ f x • u.1 () x) := by
  have hr : ∀ (v : FramePair (smoothAtlas 3)) μ,
      raised flatMetric v.2 () μ = fun y => v.2 () y μ := by
    intro v μ
    funext y
    fin_cases μ <;> simp [raised, gram_flat, Matrix.one_apply, zero_smul_end]
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;> obtain ⟨⟩ := i
  · have hm : ∀ μ, pderiv μ (fun y => (timesFun f u).2 () y μ) x =
        pderiv μ f x • u.2 () x μ + f x • pderiv μ (fun y => u.2 () y μ) x := fun μ =>
      pderiv_smul (hf x) (h' μ x) μ
    show -covAdjoint flatMetric B (timesFun f u).2 () x -
      f x • -covAdjoint flatMetric B u.2 () x = _
    simp only [covAdjoint, hr, hm, gram_flat, Matrix.det_one, Real.sqrt_one, inv_one,
      Fin.sum_univ_three]
    simp only [timesFun, mul_smul_end, smul_mul_end]
    module
  · have hm : ∀ μ ν, pderiv μ (fun y => (timesFun f u).2 () y ν) x =
        pderiv μ f x • u.2 () x ν + f x • pderiv μ (fun y => u.2 () y ν) x := fun μ ν =>
      pderiv_smul (hf x) (h' ν x) μ
    have hm1 : ∀ μ, pderiv μ ((timesFun f u).1 ()) x =
        pderiv μ f x • u.1 () x + f x • pderiv μ (u.1 ()) x := fun μ => pderiv_smul (hf x) (h x) μ
    show (starTwo flatMetric (covCurl B (timesFun f u).2) () x μ +
        noTerms.gradientDeriv flatMetric spaceLift B (timesFun f u).2 () x μ -
          covDeriv B (timesFun f u).1 () x μ) -
      f x • (starTwo flatMetric (covCurl B u.2) () x μ +
        noTerms.gradientDeriv flatMetric spaceLift B u.2 () x μ - covDeriv B u.1 () x μ) = _
    simp only [gradientDeriv_noTerms, form_zero_apply, starTwo, covCurl, covDeriv, hm, hm1,
      gram_flat, Matrix.det_one, Real.sqrt_one, inv_one, Fin.sum_univ_three]
    simp only [timesFun, mul_smul_end, smul_mul_end]
    fin_cases μ <;> simp [Matrix.one_apply, zero_smul_end] <;> module

/-- The complex structure commutes with the symbol of the Hessian. -/
theorem pairI_symbol (ξ : UnitField flatMetric) (B : FrameOneForm (smoothAtlas 3))
    {f : Coord 3 → ℝ} (hf : Differentiable ℝ f) {u : FramePair (smoothAtlas 3)}
    (h : Differentiable ℝ (u.1 ()))
    (h' : ∀ μ, Differentiable ℝ fun x => u.2 () x μ) :
    extendedHessian flatMetric noTerms spaceLift B (timesFun f (ξ.pairI u)) -
        timesFun f (extendedHessian flatMetric noTerms spaceLift B (ξ.pairI u)) =
      ξ.pairI (extendedHessian flatMetric noTerms spaceLift B (timesFun f u) -
        timesFun f (extendedHessian flatMetric noTerms spaceLift B u)) := by
  have hξ : ∀ μ, Differentiable ℝ fun x => ξ.toFun () x μ := fun μ =>
    (contDiff_euclidean.1 (contDiffOn_univ.1 (ξ.contDiffOn_toFun ())) μ).differentiable (by simp)
  have hflat : ξ.flat () = fun x μ => ξ.toFun () x μ := by
    funext x μ
    fin_cases μ <;> simp [UnitField.flat, gram_flat, Matrix.one_apply]
  have h1 : Differentiable ℝ ((ξ.pairI u).1 ()) := by
    show Differentiable ℝ fun x => -∑ μ, ξ.toFun () x μ • u.2 () x μ
    fun_prop
  have h2 : ∀ μ, Differentiable ℝ fun x => (ξ.pairI u).2 () x μ := by
    intro μ
    have e : (fun x => (ξ.pairI u).2 () x μ) = fun x => ξ.toFun () x μ • u.1 () x +
        (ξ.toFun () x (μ + 1) • u.2 () x (μ + 2) - ξ.toFun () x (μ + 2) • u.2 () x (μ + 1)) := by
      funext x
      fin_cases μ <;> simp [UnitField.pairI, hflat, starTwo, gram_flat, Fin.sum_univ_three,
        zero_smul_end]
    rw [e]
    fun_prop
  rw [extendedHessian_timesFun B hf h1 h2, extendedHessian_timesFun B hf h h']
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;> obtain ⟨⟩ := i
  · simp [UnitField.pairI, hflat, starTwo, gram_flat, Fin.sum_univ_three, zero_smul_end]
    module
  · fin_cases μ <;> simp [UnitField.pairI, hflat, starTwo, gram_flat, Fin.sum_univ_three,
      zero_smul_end] <;> module

/-- For the turning field the deformed operator at the product connection carries the constant
section `J` at the origin to `(-J / 2, J dx₀)` for the parameter `1`. -/
theorem deformedHessian_turningField :
    (deformedHessian turningField noTerms spaceLift 1 productForm constPair).1 () 0 =
        -(1 / 2 : ℝ) • generator ∧
      (deformedHessian turningField noTerms spaceLift 1 productForm constPair).2 () 0 0 =
        generator := by
  have hI : turningField.pairI constPair = (0, fun _ x μ =>
      (pt (Real.cos (x 2)) (Real.sin (x 2)) 0) μ • generator) := by
    refine Prod.ext ?_ ?_
    · funext i x; simp [UnitField.pairI, constPair, smul_zero_end]
    · funext i x μ
      obtain ⟨⟩ := i
      fin_cases μ <;> simp [UnitField.pairI, UnitField.flat, constPair, starTwo, turningField,
        gram_flat, Fin.sum_univ_three, smul_zero_end,
        zero_smul_end]
  have hd : ∀ (μ k : Fin 3), pderiv μ (fun y : Coord 3 =>
      (pt (Real.cos (y 2)) (Real.sin (y 2)) 0) k • generator) 0 =
      (if μ = 2 ∧ k = 1 then (1 : ℝ) else 0) • generator := by
    intro μ k
    have hp : HasFDerivAt (fun y : Coord 3 => y 2) (EuclideanSpace.proj (𝕜 := ℝ) 2) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
    fin_cases k
    · have h := ((Real.hasDerivAt_cos ((0 : Coord 3) 2)).comp_hasFDerivAt 0 hp).smul_const generator
      rw [pderiv]
      simp only [Fin.zero_eta, pt_zero]
      erw [h.fderiv]
      simp [zero_smul_end]
    · have h := ((Real.hasDerivAt_sin ((0 : Coord 3) 2)).comp_hasFDerivAt 0 hp).smul_const generator
      rw [pderiv]
      simp only [Fin.mk_one, pt_one]
      erw [h.fderiv]
      fin_cases μ <;> simp [zero_smul_end]
    · simp [pt, pderiv_const, zero_smul_end]
  have hraised : ∀ μ, raised flatMetric (fun _ x ν =>
      (pt (Real.cos (x 2)) (Real.sin (x 2)) 0) ν • generator) () μ =
      fun y => (pt (Real.cos (y 2)) (Real.sin (y 2)) 0) μ • generator := by
    intro μ
    funext y
    fin_cases μ <;> simp [raised, gram_flat, Matrix.one_apply, zero_smul_end]
  have hk : ∀ μ : Fin 3, raised flatMetric constPair.2 () μ = fun _ => (0 : End3) := fun μ => by
    funext x
    simp [raised, constPair, form_zero_apply, smul_zero_end]
  have hD : extendedHessian flatMetric noTerms spaceLift productForm constPair = 0 := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;> obtain ⟨⟩ := i
    · simp [extendedHessian, neg_apply_section, covAdjoint, hk, pderiv_const, productForm,
        gram_flat]
      rfl
    · simp [extendedHessian, gradientDeriv_noTerms, sub_apply_form, starTwo, covCurl, covDeriv,
        constPair, form_zero_apply, pderiv_const, productForm]
  have hI0 : turningField.pairI 0 = 0 := by
    refine Prod.ext ?_ ?_
    · funext i x; simp [UnitField.pairI, smul_zero_end]
    · funext i x μ; simp [UnitField.pairI, starTwo, smul_zero_end]
  -- the Hessian of the turned pair, at the origin
  have hDI : (extendedHessian flatMetric noTerms spaceLift productForm
        (turningField.pairI constPair)).1 () 0 = 0 ∧
      ∀ μ, (extendedHessian flatMetric noTerms spaceLift productForm
        (turningField.pairI constPair)).2 () 0 μ = if μ = 0 then -generator else 0 := by
    rw [hI]
    refine ⟨?_, fun μ => ?_⟩
    · simp [extendedHessian, neg_apply_section, covAdjoint, hraised, hd, productForm, gram_flat,
        Fin.sum_univ_three, zero_smul_end]
    · fin_cases μ <;>
        simp [extendedHessian, gradientDeriv_noTerms, sub_apply_form, starTwo,
          covCurl, covDeriv, hd, productForm, gram_flat, Fin.sum_univ_three, pderiv_const,
          section_zero_apply, section_zero_eq, zero_smul_end]
  obtain ⟨h1, h2⟩ := hDI
  have hI1 : (turningField.pairI (extendedHessian flatMetric noTerms spaceLift productForm
        (turningField.pairI constPair))).1 () 0 = generator ∧
      (turningField.pairI (extendedHessian flatMetric noTerms spaceLift productForm
        (turningField.pairI constPair))).2 () 0 0 = 0 := by
    generalize extendedHessian flatMetric noTerms spaceLift productForm
      (turningField.pairI constPair) = z at h1 h2
    constructor <;>
      simp [UnitField.pairI, UnitField.flat, turningField, starTwo, gram_flat, h1, h2,
        Fin.sum_univ_three, zero_smul_end, smul_zero_end]
  constructor
  · show (1 - (1 : ℝ) / 2) • (extendedHessian flatMetric noTerms spaceLift productForm constPair).1
        () 0 - ((1 : ℝ) / 2) • (turningField.pairI (extendedHessian flatMetric noTerms spaceLift
          productForm (turningField.pairI constPair))).1 () 0 +
        (1 : ℝ) • (turningField.pairI constPair).1 () 0 = _
    rw [hD, hI1.1, hI]
    simp only [Prod.fst_zero, section_zero_apply]
    module
  · show (1 - (1 : ℝ) / 2) • (extendedHessian flatMetric noTerms spaceLift productForm constPair).2
        () 0 0 - ((1 : ℝ) / 2) • (turningField.pairI (extendedHessian flatMetric noTerms spaceLift
          productForm (turningField.pairI constPair))).2 () 0 0 +
        (1 : ℝ) • (turningField.pairI constPair).2 () 0 0 = _
    rw [hD, hI1.2, hI]
    simp [form_zero_apply, smul_zero_end]

/-- As the parameter runs from `0` to `1` the switched time runs from `t - T` to `t + T`. -/
theorem switchTime_ends (T t : ℝ) : switchTime T 0 t = t - T ∧ switchTime T 1 t = t + T :=
  ⟨by simp [switchTime], by simp [switchTime]; ring⟩

/-- A path moved by the time `c` has at `t` the value of the path at `t - c`. -/
theorem shift_apply (c t : ℝ) :
    shift c (fun s => ((fun _ _ => s • generator), (0 : FrameOneForm (smoothAtlas 3)))) t =
      ((fun _ _ => (t - c) • generator), 0) :=
  rfl

/-- The infinitesimal rotation with the axis `(a, b, c)`. -/
def cross (a b c : ℝ) : End3 := ofMatrix !![0, -c, b; c, 0, -a; -b, a, 0]

/-- A path is carried by the frames with `τ u τ*`: the quarter turn about the axis `0` carries
the rotations about the axis `1` to those about the axis `2`. -/
theorem conjugate_rotation :
    ((conjugate (A := smoothAtlas 3) (fun _ _ => FlatModel.rotation (Real.pi / 2))
      fun _ => ((fun _ _ => generator'), 0)) 0).1 () 0 = cross 0 0 1 := by
  show FlatModel.rotation (Real.pi / 2) * generator' * star (FlatModel.rotation (Real.pi / 2)) =
    cross 0 0 1
  rw [star_rotation]
  simp only [FlatModel.rotation, generator', cross, ofMatrix, ← map_mul]
  congr 1
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- With the parameter `1` the operator sends the path `t J` to `(J, t J dx₀)` for the field
`∂/∂x₀`. -/
theorem pathOperator_linear (t : ℝ) :
    (pathOperator constField noTerms spaceLift (fun _ => productForm) (fun _ => 1)
        (fun s => (fun _ _ => s • generator, 0)) t).1 () 0 = generator ∧
      (pathOperator constField noTerms spaceLift (fun _ => productForm) (fun _ => 1)
        (fun s => (fun _ _ => s • generator, 0)) t).2 () 0 0 = t • generator := by
  have hd : deriv (fun s : ℝ => s • generator) t = generator :=
    ((hasDerivAt_id t).smul_const generator).deriv.trans (one_smul ℝ _)
  have hI : constField.pairI (fun _ _ => t • generator, 0) =
      (0, fun _ _ μ => if μ = 0 then t • generator else 0) := by
    refine Prod.ext ?_ ?_
    · funext i x; simp [UnitField.pairI, smul_zero_end]
    · funext i x μ
      obtain ⟨⟩ := i
      fin_cases μ <;> simp [UnitField.pairI, UnitField.flat, starTwo, constField,
        gram_flat, smul_zero_end, zero_smul_end]
  have hr : ∀ μ, raised flatMetric (fun _ _ ν => if ν = 0 then t • generator else 0) () μ =
      fun _ => if μ = 0 then t • generator else 0 := fun μ => by
    funext y
    fin_cases μ <;> simp [raised, gram_flat, Matrix.one_apply, zero_smul_end, smul_zero_end]
  have hz : ∀ μ, raised flatMetric (0 : FrameOneForm (smoothAtlas 3)) () μ = fun _ => (0 : End3) :=
    fun μ => by
      funext y
      simp [raised, form_zero_apply, smul_zero_end]
  have hm : ∀ x, x ∈ (smoothAtlas 3).domain () := fun _ => mem_univ _
  constructor <;>
    simp [pathOperator, restrictPair, timeDeriv, deformedHessian, hI, hd, hm] <;>
    simp [UnitField.pairI, UnitField.flat, constField, extendedHessian, gradientDeriv_noTerms,
      starTwo, hr, hz, covAdjoint, covCurl, covDeriv, gram_flat, Fin.sum_univ_three,
      Matrix.one_apply, form_zero_apply, sub_apply_form, neg_apply_section,
      productForm, pderiv_const, pderiv_zero, smul_zero_end]

/-- At the time `1` the operator of the product connection kills the constant section `J`. -/
theorem endOperator_apply_one :
    (endOperator constField noTerms spaceLift productForm (fun _ => constPair) 1).2 () 0 0 = 0 := by
  rw [endOperator_apply_of_nonneg _ _ _ _ _ zero_le_one]
  have hm : (0 : Coord 3) ∈ (smoothAtlas 3).domain () := mem_univ _
  simp [restrictPair, linearizedOperator, extendedHessian, gradientDeriv_noTerms, starTwo, covCurl,
    covDeriv, constPair, pderiv_const, productForm]

/-- At the time `-1` it sends `J` to `J dx₀` for the field `∂/∂x₀`. -/
theorem endOperator_apply_neg_one :
    (endOperator constField noTerms spaceLift productForm (fun _ => constPair) (-1)).2 () 0 0 =
      generator := by
  rw [endOperator_apply_of_le _ _ _ _ _ le_rfl]
  have hI : constField.pairI constPair = (0, fun _ _ μ => if μ = 0 then generator else 0) := by
    refine Prod.ext ?_ ?_
    · funext i x; simp [UnitField.pairI, constPair, smul_zero_end]
    · funext i x μ
      obtain ⟨⟩ := i
      fin_cases μ <;> simp [UnitField.pairI, UnitField.flat, constPair, starTwo, constField,
        gram_flat, smul_zero_end, zero_smul_end]
  have hr : ∀ μ, raised flatMetric (fun _ _ ν => if ν = 0 then generator else 0) () μ =
      fun _ => if μ = 0 then generator else 0 := fun μ => by
    funext y
    fin_cases μ <;> simp [raised, gram_flat, Matrix.one_apply, zero_smul_end, smul_zero_end]
  have hm : (0 : Coord 3) ∈ (smoothAtlas 3).domain () := mem_univ _
  simp [restrictPair, timeDeriv, deformedHessian, hI, hm]
  simp [UnitField.pairI, UnitField.flat, constField, constPair, extendedHessian,
    gradientDeriv_noTerms, starTwo, hr, covAdjoint, covCurl, covDeriv, gram_flat,
    Fin.sum_univ_three, Matrix.one_apply, form_zero_apply, sub_apply_form, productForm,
    pderiv_const, zero_smul_end, smul_zero_end]

/-- At the connection `J dx₀` and the time `0` the operator of the parameter `1` sends the constant
section `J'` to the pair with first component `-[J, J'] + J'` of the 1-form. -/
theorem pathOperator_constForm :
    (pathOperator constField noTerms spaceLift (fun _ => constForm 1) (fun _ => 1)
        (fun _ => ((fun _ _ => generator'), 0)) 0).2 () 0 0 =
      -(generator * generator' - generator' * generator) + generator' := by
  have hI : constField.pairI ((fun _ _ => generator'), (0 : FrameOneForm (smoothAtlas 3))) =
      (0, fun _ _ μ => if μ = 0 then generator' else 0) := by
    refine Prod.ext ?_ ?_
    · funext i x; simp [UnitField.pairI, smul_zero_end]
    · funext i x μ
      obtain ⟨⟩ := i
      fin_cases μ <;> simp [UnitField.pairI, UnitField.flat, starTwo, constField,
        gram_flat, smul_zero_end, zero_smul_end]
  have hr : ∀ μ, raised flatMetric (fun _ _ ν => if ν = 0 then generator' else 0) () μ =
      fun _ => if μ = 0 then generator' else 0 := fun μ => by
    funext y
    fin_cases μ <;> simp [raised, gram_flat, Matrix.one_apply, zero_smul_end, smul_zero_end]
  have hz : ∀ μ, raised flatMetric (0 : FrameOneForm (smoothAtlas 3)) () μ = fun _ => (0 : End3) :=
    fun μ => by
      funext y
      simp [raised, form_zero_apply, smul_zero_end]
  have hm : (0 : Coord 3) ∈ (smoothAtlas 3).domain () := mem_univ _
  simp [pathOperator, restrictPair, timeDeriv, deformedHessian, hI, hm]
  simp [UnitField.pairI, UnitField.flat, constField, extendedHessian, gradientDeriv_noTerms,
    starTwo, hr, covAdjoint, covCurl, covDeriv, gram_flat, constForm, Fin.sum_univ_three,
    Matrix.one_apply, form_zero_apply, sub_apply_form, pderiv_const, pderiv_zero]
  module

/-! ### Smooth sections on which the operators act -/

/-- The section that is `J` for early times and fades out before the time `0`. -/
def fadingPath : FramePairPath (smoothAtlas 3) :=
  fun t => (fun _ _ => Real.smoothTransition (-t) • generator, 0)

/-- It is admitted: it need not decay towards `-∞`, where it is constant. -/
theorem fadingPath_mem : fadingPath ∈ weightedSections trivialBundle := by
  have hF : ContDiff ℝ ∞ fun p : ℝ × Coord 3 => Real.smoothTransition (-p.1) • generator :=
    (Real.smoothTransition.contDiff.comp contDiff_fst.neg).smul contDiff_const
  have hout : ∀ p : ℝ × Coord 3, p.1 ∉ Icc (-2 : ℝ) 1 → ∃ c : End3, ‖c‖ ≤ ‖generator‖ ∧
      (fun q : ℝ × Coord 3 => Real.smoothTransition (-q.1) • generator) =ᶠ[𝓝 p] fun _ => c := by
    intro p hp
    rcases lt_or_ge p.1 (-1) with h | h
    · refine ⟨generator, le_rfl, ?_⟩
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with q (hq : q.1 < -1)
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul_end]
    · have h' : (0 : ℝ) < p.1 := by
        by_contra h'
        exact hp ⟨by linarith, by linarith⟩
      refine ⟨0, by simp, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h'] with q (hq : 0 < q.1)
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul_end]
  have hbound : ∀ (C : Set (Coord 3)), IsCompact C → ∀ k : ℕ, ∃ b : ℝ, 0 ≤ b ∧ ∀ t, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ k (fun q : ℝ × Coord 3 => Real.smoothTransition (-q.1) • generator)
        (t, x)‖ ≤ b := by
    intro C hC k
    obtain ⟨b, hb⟩ :=
      ((isCompact_Icc (a := (-2 : ℝ)) (b := 1)).prod hC).exists_bound_of_continuousOn
        (hF.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).continuousOn
    refine ⟨max b ‖generator‖, (norm_nonneg _).trans (le_max_right _ _), fun t x hx => ?_⟩
    by_cases ht : t ∈ Icc (-2 : ℝ) 1
    · exact (hb (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
    · obtain ⟨c, hc, he⟩ := hout (t, x) ht
      rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
      rcases k.eq_zero_or_pos with rfl | hk
      · simpa using le_max_of_le_right hc
      · rw [iteratedFDeriv_const_of_ne hk.ne' c]
        simp
  have hzero : ∀ (k : ℕ) (p : ℝ × Coord 3),
      ‖iteratedFDeriv ℝ k (fun _ : ℝ × Coord 3 => (0 : End3)) p‖ = 0 := by
    intro k p
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · rw [iteratedFDeriv_const_of_ne hk.ne' (0 : End3)]
      simp
  refine ⟨fun t => ⟨⟨fun _ => contDiffOn_const, fun _ x hx => absurd (mem_univ x) hx,
      fun _ _ => ?_, fun i j U ψ _ r _ _ => ?_⟩, fun _ _ => contDiffOn_const,
      fun _ _ _ => rfl, fun _ _ _ => ?_, fun i j U ψ _ r _ _ μ => ?_⟩,
    fun i => ⟨hF.contDiffOn, fun μ => contDiffOn_const⟩, ⟨1, one_pos, fun i C hC _ k => ?_⟩,
    fun η hη i C hC _ k => ?_⟩
  · show star (Real.smoothTransition (-t) • generator) = -(Real.smoothTransition (-t) • generator)
    rw [star_smul, star_trivial, star_generator]
    module
  · simp [trivialBundle, fadingPath]
  · show star (0 : End3) = -0
    rw [star_zero_end, neg_zero]
  · simp [fadingPath, smul_zero_end]
  · obtain ⟨b, hb0, hb⟩ := hbound C hC k
    refine ⟨b * Real.exp 1, fun t (ht : 0 ≤ t) x hx => ⟨?_, fun μ => ?_⟩⟩
    · rcases le_or_gt t 1 with h1 | h1
      · calc ‖iteratedFDeriv ℝ k (fun q : ℝ × Coord 3 => Real.smoothTransition (-q.1) • generator)
              (t, x)‖ ≤ b * 1 := by rw [mul_one]; exact hb t x hx
          _ ≤ b * Real.exp (1 + -1 * |t|) := mul_le_mul_of_nonneg_left
              (Real.one_le_exp (by rw [abs_of_nonneg ht]; linarith)) hb0
          _ = b * Real.exp 1 * Real.exp (-1 * |t|) := by rw [Real.exp_add, mul_assoc]
      · have he : (fun q : ℝ × Coord 3 => Real.smoothTransition (-q.1) • generator) =ᶠ[𝓝 (t, x)]
            fun _ => (0 : End3) := by
          filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
            (show (0 : ℝ) < (t, x).1 by show 0 < t; linarith)] with q (hq : 0 < q.1)
          rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul_end]
        show ‖iteratedFDeriv ℝ k (fun q : ℝ × Coord 3 => Real.smoothTransition (-q.1) • generator)
          (t, x)‖ ≤ _
        rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, hzero]
        positivity
    · refine (hzero k (t, x)).le.trans ?_
      positivity
  · obtain ⟨b, hb0, hb⟩ := hbound C hC k
    refine ⟨b, fun t _ x hx => ⟨(hb t x hx).trans
      (le_mul_of_one_le_right hb0 (Real.one_le_exp (by positivity))),
      fun μ => (hzero k (t, x)).le.trans (by positivity)⟩⟩

/-- The section `exp (-t) J` for early times, faded out before the time `0`. -/
def growingPath : FramePairPath (smoothAtlas 3) :=
  fun t => (fun _ _ => (Real.smoothTransition (-t) * Real.exp (-t)) • generator, 0)

/-- It is not admitted: it grows exponentially towards `-∞`. -/
theorem growingPath_notMem : growingPath ∉ weightedSections trivialBundle := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨c, hc⟩ := h (1 / 2) (by norm_num) () {0} isCompact_singleton (subset_univ _) 0
  have hlim : Tendsto (fun s : ℝ => ‖generator‖ * Real.exp (1 / 2 * s)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))).const_mul_atTop
      (norm_pos_iff.2 generator_ne_zero)
  obtain ⟨s, hs, hs1⟩ := ((hlim.eventually_gt_atTop c).and (eventually_ge_atTop (1 : ℝ))).exists
  have e := (hc (-s) (show -s ≤ 0 by linarith) 0 rfl).1
  rw [norm_iteratedFDeriv_zero, abs_neg, abs_of_nonneg (zero_le_one.trans hs1),
    show (growingPath (-s)).1 () 0 = Real.exp s • generator by
      show (Real.smoothTransition (- -s) * Real.exp (- -s)) • generator = _
      rw [neg_neg, Real.smoothTransition.one_of_one_le hs1, one_mul],
    norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at e
  have h2 : Real.exp s = Real.exp (1 / 2 * s) * Real.exp (1 / 2 * s) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h2] at e
  nlinarith [mul_lt_mul_of_pos_right hs (Real.exp_pos (1 / 2 * s))]

/-- A constant section is not admitted: it does not decay towards `+∞`. -/
theorem constPath_notMem : (fun _ => constPair) ∉ weightedSections trivialBundle := by
  rintro ⟨-, -, ⟨δ, hδ, h⟩, -⟩
  obtain ⟨c, hc⟩ := h () {0} isCompact_singleton (subset_univ _) 0
  have hlim : Tendsto (fun t : ℝ => c * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul c
  have hle : ∀ t ≥ (0 : ℝ), ‖generator‖ ≤ c * Real.exp (-δ * t) := fun t ht => by
    have e := (hc t ht 0 rfl).1
    rwa [norm_iteratedFDeriv_zero, abs_of_nonneg ht] at e
  exact generator_ne_zero (norm_le_zero_iff.1 (ge_of_tendsto hlim (eventually_atTop.2 ⟨0, hle⟩)))

end OrientationSanity

end InstantonFloer.Admissible

namespace Supplements.OrbifoldOperators

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.BifoldSanity
open InstantonFloer.Admissible InstantonFloer.Admissible.OrientationSanity InstantonWeb.SpaceHessian

/-! ### Fields on bifolds with a link -/

section Fields

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A}

/-- The local groups of the bifold carry a unit field into itself. -/
theorem toFun_signAct (ξ : UnitField g) {i : A.Index} {s : Fin 3 → ℤˣ}
    (hs : s ∈ signGroup (A.axes i)) {x : Coord 3} (hx : x ∈ A.domain i) :
    ξ.toFun i (signAct s x) = signAct s (ξ.toFun i x) :=
  (signAct_toFun ξ hs hx).symm

/-- **A unit field is tangent to the edges along them**: where the half turn about an axis fixes the
point of a chart, the field has the direction of that axis. -/
theorem toFun_edge (ξ : UnitField g) {i : A.Index} {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup (A.axes i))
    {x : Coord 3} (hx : x ∈ A.domain i) (h : signAct s x = x) {k : Fin 3} (hk : s k = -1) :
    ξ.toFun i x k = 0 :=
  toFun_eq_zero ξ hs hx h hk

/-- At a point of an edge no unit field has a direction across the edge. -/
theorem not_exists_across {i : A.Index} (hi : A.axes i = {1, 2}) (h0 : (0 : Coord 3) ∈ A.domain i) :
    ¬ ∃ ξ : UnitField g, ξ.toFun i 0 = !₂[0, 1, 0] := by
  rintro ⟨ξ, h⟩
  have h1 := toFun_edge ξ (hi ▸ mem_signGroup_edge.2 (.inr rfl)) h0 (coord_ext fun _ => by simp)
    (k := 1) rfl
  rw [h] at h1
  exact one_ne_zero h1

/-- In one chart a field that the local group carries into itself obeys the law of changes of
charts. -/
theorem fderiv_lift_of_signAct {i : A.Index} {V : Coord 3 → Coord 3}
    (hV : ∀ s ∈ signGroup (A.axes i), ∀ x, V (signAct s x) = signAct s (V x)) {U : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (hl : A.IsLift i i U ψ) {r : Coord 3} (hr : r ∈ U) :
    fderiv ℝ ψ r (V r) = V (ψ r) := by
  have hid : A.IsLift i i (A.domain i) id :=
    ⟨A.isOpen_domain i, subset_rfl, mapsTo_id _, contDiffOn_id, fun _ _ => rfl⟩
  obtain ⟨s, hs, e⟩ := hid.exists_eventuallyEq_signAct hl (hl.2.1 hr) hr
  have e' : ψ =ᶠ[𝓝 r] signAct s := e
  rw [e'.fderiv_eq, e'.eq_of_nhds, hV s hs, GaugeAnalysis.WebAtlas.fderiv_signAct]
  rfl

/-- No web with a vertex has a unit field: at the vertex it would be tangent to all three edges. -/
theorem isEmpty_unitField_vertex (g : BifoldMetric (cornerAtlas 2 (by norm_num))) :
    IsEmpty (UnitField g) := ⟨fun ξ => by
  have h0 : ξ.toFun () 0 = 0 := coord_ext fun k =>
    toFun_edge ξ (i := ()) (s := fun j => if j = k + 1 then 1 else -1)
      ⟨fun _ h => absurd (Finset.mem_univ _) h, by fin_cases k <;> decide⟩ (mem_univ _)
      (coord_ext fun _ => by simp) (if_neg (by simp))
  simpa [h0] using ξ.unit () 0 (mem_univ _)⟩

/-- Unit fields are the fields of the excision theory, with the same complex structure. -/
theorem exists_equiv_orbifoldField (g : BifoldMetric A) :
    ∃ e : UnitField g ≃ FarTopology.Excision.OrbifoldField g,
      ∀ ξ, (e ξ).toFun = ξ.toFun ∧ ∀ u, (e ξ).pairI u = ξ.pairI u :=
  ⟨unitFieldEquiv, fun ξ => ⟨rfl, pairI_unitFieldEquiv ξ⟩⟩

section Operators

variable {ξ : UnitField g} {ζ : FarTopology.Excision.OrbifoldField g} (h : ξ.toFun = ζ.toFun)
  {w : Set M} (π : Perturbation A univ w) {P : BifoldBundle A} (L : SpinLift P (univ \ (S ∪ w)))
  (u : FramePairPath A) (t : ℝ)

include h

/-- **The operators differ from those of the excision theory** by the complex structure, which is
added where they are complex. -/
theorem pathOperator_excision (B : ℝ → FrameOneForm A) (s : ℝ → ℝ) :
    pathOperator ξ π L B s u t =
      FarTopology.Excision.pathOperator ζ π L B s u t + s t • ξ.pairI (restrictPair (u t)) := by
  obtain rfl : unitFieldEquiv ξ = ζ := by cases ζ; cases h; rfl
  exact pathOperator_eq_add ξ π L B s u t

/-- So do the operators of a critical connection. -/
theorem endOperator_excision (α : FrameOneForm A) :
    endOperator ξ π L α u t = FarTopology.Excision.endOperator ζ π L α u t +
      Real.smoothTransition (-t) • ξ.pairI (restrictPair (u t)) :=
  pathOperator_excision h π L u t _ _

end Operators

end Fields

/-- **Every link in a framed closed manifold has such fields**: there is a bifold with the link as
singular set and a metric, and every metric on it has a unit field. -/
theorem exists_unitField_link {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord 3) Y]
    [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    {K : Set Y} (hK : InstantonFloer.IsSmoothLink K) {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (Coord 3) ∞ e univ) :
    ∃ A : BifoldAtlas 3 (𝓡 3) Y K, A.IsOriented ∧ Nonempty (BifoldMetric A) ∧
      ∀ g : BifoldMetric A, Nonempty (UnitField g) := by
  obtain ⟨A, -, ho, -, hg, h⟩ := GaugeAnalysis.TwistedLinkAtlas.exists_bifold_field o hK he
  exact ⟨A, ho, hg, fun g => (h g).map unitFieldEquiv.symm⟩

/-! ### The singular line -/

/-- The field along the singular line. -/
def axisField : UnitField lineMetric where
  toFun _ _ := pt 1 0 0
  contDiffOn_toFun _ := contDiffOn_const
  unit _ x _ := by
    show ∑ μ, ∑ ν, (1 : Matrix (Fin 3) (Fin 3) ℝ) μ ν * _ * _ = 1
    simp [Fin.sum_univ_three, Matrix.one_apply]
  fderiv_lift _ _ _ _ hl _ hr := fderiv_lift_of_signAct (V := fun _ => pt 1 0 0) (fun s hs _ =>
    coord_ext fun k => by
      rcases mem_signGroup_edge.1 hs with rfl | rfl <;> fin_cases k <;> simp [turn]) hl hr

theorem contDiff_coord (k : Fin 3) : ContDiff ℝ ∞ fun x : Coord 3 => x k :=
  contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)

/-- A unit field of space with the singular line is that of a vector field of space which has no
zeros and is tangent to the line along it. -/
theorem exists_tangent_vectorField {g : BifoldMetric lineAtlas} (ξ : UnitField g) :
    ∃ X : Coord 3 → Coord 3, Continuous X ∧
      (∀ x, fderiv ℝ (lineAtlas.chart ()) x (ξ.toFun () x) = X (lineAtlas.chart () x)) ∧
        (∀ p, X p ≠ 0) ∧ ∀ p ∈ axis, X p 1 = 0 ∧ X p 2 = 0 := by
  have hturn : turn ∈ signGroup (lineAtlas.axes ()) := mem_signGroup_edge.2 (.inr rfl)
  have ht : ∀ x, ξ.toFun () (signAct turn x) = signAct turn (ξ.toFun () x) := fun x =>
    toFun_signAct ξ hturn (mem_univ x)
  have hsurj : Function.Surjective square := fun p =>
    let ⟨_, x, _, hx⟩ := lineAtlas.exists_chart p
    ⟨x, hx⟩
  have hq : IsOpenQuotientMap square := ⟨hsurj, contDiff_square.continuous, isOpenMap_square⟩
  have hξ : Continuous (ξ.toFun ()) := (contDiffOn_univ.1 (ξ.contDiffOn_toFun ())).continuous
  have hc : Continuous fun x => fderiv ℝ square x (ξ.toFun () x) :=
    (contDiff_square.continuous_fderiv (by simp)).clm_apply hξ
  have hwell : ∀ x y, square x = square y →
      fderiv ℝ square x (ξ.toFun () x) = fderiv ℝ square y (ξ.toFun () y) := fun x y h => by
    rcases (square_eq_iff x y).1 h with rfl | rfl
    · rfl
    · rw [ht, fderiv_square, fderiv_square, signAct_turn, signAct_turn]
      exact coord_ext fun k => by fin_cases k <;> simp
  let X : Coord 3 → Coord 3 := fun p =>
    fderiv ℝ square (hsurj p).choose (ξ.toFun () (hsurj p).choose)
  have hX : ∀ x, fderiv ℝ square x (ξ.toFun () x) = X (square x) := fun x =>
    hwell _ _ (hsurj (square x)).choose_spec.symm
  have haxis : ∀ x, square x ∈ axis → ξ.toFun () x 1 = 0 ∧ ξ.toFun () x 2 = 0 ∧
      X (square x) = pt (ξ.toFun () x 0) 0 0 := fun x hx => by
    have h1 := (square_mem_axis x).1 hx
    have e : signAct turn x = x := by
      rw [signAct_turn]
      exact coord_ext fun k => by fin_cases k <;> simp [h1]
    refine ⟨toFun_edge ξ hturn (mem_univ x) e rfl, toFun_edge ξ hturn (mem_univ x) e rfl, ?_⟩
    rw [← hX, fderiv_square, h1.1, h1.2]
    exact coord_ext fun k => by fin_cases k <;> simp
  refine ⟨X, hq.isQuotientMap.continuous_iff.2 (by simpa [Function.comp_def, ← hX] using hc), hX,
    fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨x, rfl⟩ := hsurj p
  · have h0 : ξ.toFun () x = 0 := by
      by_cases hx : square x ∈ axis
      · obtain ⟨h1, h2, h3⟩ := haxis x hx
        have h4 := congrArg (fun y : Coord 3 => y 0) (h3.symm.trans hp)
        refine coord_ext fun k => ?_
        fin_cases k
        exacts [h4, h1, h2]
      · have h1 := (lineAtlas.bijective_mfderiv () x (mem_univ _)
          ((isFree_edge_iff x).2 fun h => hx ((square_mem_axis x).2 h))).1
        rw [mfderiv_eq_fderiv] at h1
        exact h1 ((hX x).trans (hp.trans (map_zero _).symm))
    simpa [h0] using ξ.unit () x (mem_univ _)
  · rw [(haxis x hp).2.2]
    exact ⟨rfl, rfl⟩

/-- **Every vector field without zeros that is tangent to the singular line along it** is that of a
unit field, up to a homotopy through such fields and positive factors. -/
theorem exists_unitField_of_tangent (g : BifoldMetric lineAtlas) {X : Coord 3 → Coord 3}
    (hX : ContDiff ℝ ∞ X) (h0 : ∀ p, X p ≠ 0) (ht : ∀ p ∈ axis, X p 1 = 0 ∧ X p 2 = 0) :
    ∃ (ξ : UnitField g) (Y : ℝ → Coord 3 → Coord 3),
      ContDiff ℝ ∞ (fun q : ℝ × Coord 3 => Y q.1 q.2) ∧ Y 0 = X ∧
        (∀ s ∈ Icc (0 : ℝ) 1, (∀ p, Y s p ≠ 0) ∧ ∀ p ∈ axis, Y s p 1 = 0 ∧ Y s p 2 = 0) ∧
          ∀ x, ∃ c > (0 : ℝ), fderiv ℝ (lineAtlas.chart ()) x (ξ.toFun () x) =
            c • Y 1 (lineAtlas.chart () x) := by
  -- the component along the line, extended by its values on the line
  let f : Coord 3 → ℝ := fun p => X (pt (p 0) 0 0) 0
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_coord 0).comp (hX.comp (contDiff_euclidean.2 fun k => by
      fin_cases k
      exacts [contDiff_coord 0, contDiff_const, contDiff_const]))
  have hfX : ∀ p ∈ axis, X p = pt (f p) 0 0 := fun p hp => by
    have e : pt (p 0) 0 0 = p := coord_ext fun k => by
      fin_cases k
      exacts [rfl, hp.1.symm, hp.2.symm]
    refine coord_ext fun k => ?_
    fin_cases k
    exacts [by simp [f, e], (ht p hp).1, (ht p hp).2]
  have hf0 : ∀ p, f p ≠ 0 := fun p h => h0 (pt (p 0) 0 0) (by
    rw [hfX _ ⟨rfl, rfl⟩]
    exact coord_ext fun k => by fin_cases k <;> simp [f] at h ⊢; exact h)
  let O : Set (Coord 3) := {p | 0 < X p 0 * f p}
  have hO : IsOpen O := isOpen_lt continuous_const
    (((contDiff_coord 0).comp hX).continuous.mul hf.continuous)
  have hax : IsClosed axis := (isClosed_eq (contDiff_coord 1).continuous continuous_const).inter
    (isClosed_eq (contDiff_coord 2).continuous continuous_const)
  obtain ⟨χ, h1, hout, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    𝓘(ℝ, Coord 3) hax (t := O) (fun p hp => hO.interior_eq.symm ▸ (by
      show 0 < X p 0 * f p
      rw [hfX p hp]
      exact mul_self_pos.2 (hf0 p)))
  have hχd : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  let Y : ℝ → Coord 3 → Coord 3 := fun s p => (1 - s * χ p) • X p + (s * χ p) • pt (f p) 0 0
  have hp : ContDiff ℝ ∞ fun p : Coord 3 => pt (f p) 0 0 := contDiff_euclidean.2 fun k => by
    fin_cases k
    exacts [hf, contDiff_const, contDiff_const]
  have hY : ContDiff ℝ ∞ fun q : ℝ × Coord 3 => Y q.1 q.2 := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × Coord 3 => q.1 * χ q.2 :=
      contDiff_fst.mul (hχd.comp contDiff_snd)
    exact ((contDiff_const.sub h2).smul (hX.comp contDiff_snd)).add
      (h2.smul (hp.comp contDiff_snd))
  have hY0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, Y s p ≠ 0 := fun s hs p h => by
    by_cases hO' : p ∈ O
    · have e : (1 - s * χ p) * X p 0 + s * χ p * f p = 0 := by
        simpa [Y] using congrArg (fun y : Coord 3 => y 0) h
      have h2 : 0 ≤ s * χ p := mul_nonneg hs.1 (hχ p).1
      have h3 : s * χ p ≤ 1 := mul_le_one₀ hs.2 (hχ p).1 (hχ p).2
      have h4 : (1 - s * χ p) * (X p 0 * f p) + s * χ p * (f p * f p) = 0 := by
        linear_combination f p * e
      have h5 : 0 < X p 0 * f p := hO'
      have h6 := mul_self_pos.2 (hf0 p)
      rcases h2.eq_or_lt with h7 | h7
      · rw [← h7] at h4
        linarith
      · have := mul_pos h7 h6
        have := mul_nonneg (sub_nonneg.2 h3) h5.le
        linarith
    · exact h0 p (by simpa [Y, hout p hO'] using h)
  have hYt : ∀ s, ∀ p ∈ axis, Y s p 1 = 0 ∧ Y s p 2 = 0 := fun s p hp => by
    simp [Y, ht p hp]
  -- the field in the chart
  let V : Coord 3 → Coord 3 := fun x => pt (Y 1 (square x) 0)
    ((x 1 * Y 1 (square x) 1 + x 2 * Y 1 (square x) 2) / (2 * (x 1 ^ 2 + x 2 ^ 2)))
    ((x 1 * Y 1 (square x) 2 - x 2 * Y 1 (square x) 1) / (2 * (x 1 ^ 2 + x 2 ^ 2)))
  have hY1 : ContDiff ℝ ∞ fun x => Y 1 (square x) :=
    hY.comp (contDiff_const.prodMk contDiff_square)
  have hne : ∀ x, square x ∉ axis → x 1 ^ 2 + x 2 ^ 2 ≠ 0 := fun x hx h =>
    hx ((square_mem_axis x).2 ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)],
      by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]⟩)
  have hVd : ∀ x, fderiv ℝ square x (V x) = Y 1 (square x) := fun x => by
    rw [fderiv_square]
    by_cases hx : square x ∈ axis
    · have h2 := hYt 1 _ hx
      have h3 := (square_mem_axis x).1 hx
      refine coord_ext fun k => ?_
      fin_cases k
      exacts [rfl, by simp [h3, h2], by simp [h3, h2]]
    · have h2 := hne x hx
      refine coord_ext fun k => ?_
      fin_cases k
      · rfl
      · simp [V]
        field_simp
        ring
      · simp [V]
        field_simp
        ring
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : square x ∈ axis
    · have h2 : ∀ᶠ y in 𝓝 x, V y = pt (f (square y)) 0 0 := by
        have h3 : ∀ᶠ p in 𝓝 (square x), χ p = 1 := h1.filter_mono (nhds_le_nhdsSet hx)
        filter_upwards [contDiff_square.continuous.continuousAt.eventually h3] with y hy
        have h4 : Y 1 (square y) = pt (f (square y)) 0 0 := by
          simp only [Y, hy]
          exact coord_ext fun k => by simp
        simp [V, h4]
      exact (hp.comp contDiff_square).contDiffAt.congr_of_eventuallyEq h2
    · have h2 : 2 * (x 1 ^ 2 + x 2 ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (hne x hx)
      have h3 : ∀ k, ContDiff ℝ ∞ fun x => Y 1 (square x) k := fun k => (contDiff_coord k).comp hY1
      have h4 : ContDiff ℝ ∞ fun x : Coord 3 => 2 * (x 1 ^ 2 + x 2 ^ 2) :=
        contDiff_const.mul (((contDiff_coord 1).pow 2).add ((contDiff_coord 2).pow 2))
      refine contDiffAt_euclidean.2 fun k => ?_
      fin_cases k
      · exact (h3 0).contDiffAt
      · exact (((contDiff_coord 1).mul (h3 1)).add
          ((contDiff_coord 2).mul (h3 2))).contDiffAt.div h4.contDiffAt h2
      · exact (((contDiff_coord 1).mul (h3 2)).sub
          ((contDiff_coord 2).mul (h3 1))).contDiffAt.div h4.contDiffAt h2
  have hV0 : ∀ x, V x ≠ 0 := fun x h => hY0 1 ⟨zero_le_one, le_rfl⟩ (square x) (by
    rw [← hVd, h, map_zero])
  have hVt : ∀ x, V (signAct turn x) = signAct turn (V x) := fun x => by
    have e : square (signAct turn x) = square x := ((square_eq_iff x _).2 (Or.inr rfl)).symm
    simp only [V, e]
    rw [signAct_turn, signAct_turn]
    refine coord_ext fun k => ?_
    fin_cases k
    · rfl
    · simp
      ring
    · simp
      ring
  refine ⟨unitFieldEquiv.symm (GaugeAnalysis.TwistedLinkAtlas.normalisedField g (fun _ => V)
    (fun _ => hV.contDiffOn) (fun _ x _ => hV0 x)
      fun _ _ _ _ hl _ hr => fderiv_lift_of_signAct (fun s hs x => by
        rcases mem_signGroup_edge.1 hs with rfl | rfl
        · simp
        · exact hVt x) hl hr), Y, hY,
    funext fun p => by simp [Y], fun s hs => ⟨hY0 s hs, hYt s⟩, fun x =>
    ⟨_, inv_pos.2 (Real.sqrt_pos.2 (GaugeAnalysis.TwistedLinkAtlas.sum_gram_pos g (i := ())
      (mem_univ x) (hV0 x))), ?_⟩⟩
  exact (map_smul _ _ _).trans (congrArg _ (hVd x))

/-! ### The operators in flat coordinates -/

section Flat

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S w : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {P : BifoldBundle A} {i : A.Index} (hg : ∀ x, g.gram i x = 1)
  {ξ : UnitField g} (hξ : ∀ x, ξ.toFun i x = pt 1 0 0) (L : SpinLift P (univ \ (S ∪ w)))

/-- Endomorphisms `a + i b` with complex coefficients. -/
abbrev ComplexEnd : Type := End3 × End3

/-- Multiplication by `i`. -/
def timesI (f : ComplexEnd) : ComplexEnd := (-f.2, f.1)

/-- The covariant derivative along a coordinate. -/
def along (B : Fin 3 → End3) (μ : Fin 3) (f : Coord 3 → ComplexEnd) (x : Coord 3) : ComplexEnd :=
  (pderiv μ (fun y => (f y).1) x + (B μ * (f x).1 - (f x).1 * B μ),
    pderiv μ (fun y => (f y).2) x + (B μ * (f x).2 - (f x).2 * B μ))

/-- The derivative in time. -/
def alongTime (f : ℝ → Coord 3 → ComplexEnd) (t : ℝ) (x : Coord 3) : ComplexEnd :=
  (deriv (fun r => (f r x).1) t, deriv (fun r => (f r x).2) t)

/-- The first coefficient of the form `f dz̄ + h dw̄` of a pair `(γ, b)`: it is `γ + i b₀`. -/
def first (i : A.Index) (u : FramePair A) (x : Coord 3) : ComplexEnd := (u.1 i x, u.2 i x 0)

/-- The second coefficient: it is `b₁ + i b₂`. -/
def second (i : A.Index) (u : FramePair A) (x : Coord 3) : ComplexEnd := (u.2 i x 1, u.2 i x 2)

/-- `-∂̄*` on the forms `f dz̄ + h dw̄` in the coordinates `z = t + i x₀` and `w = x₁ + i x₂`. -/
def negDolbeaultAdjoint (B : Fin 3 → End3) (f h : ℝ → Coord 3 → ComplexEnd) (t : ℝ) (x : Coord 3) :
    ComplexEnd :=
  alongTime f t x - timesI (along B 0 (f t) x) + (along B 1 (h t) x - timesI (along B 2 (h t) x))

/-- The coefficient of `2 ∂̄` at `dz̄ ∧ dw̄`. -/
def dolbeault (B : Fin 3 → End3) (f h : ℝ → Coord 3 → ComplexEnd) (t : ℝ) (x : Coord 3) :
    ComplexEnd :=
  alongTime h t x + timesI (along B 0 (h t) x) - (along B 1 (f t) x + timesI (along B 2 (f t) x))

include hg in
theorem extendedHessian_flat (B : FrameOneForm A) (u : FramePair A) (x : Coord 3) :
    (extendedHessian g [] L B u).1 i x =
      ∑ μ, (pderiv μ (fun y => u.2 i y μ) x + (B i x μ * u.2 i x μ - u.2 i x μ * B i x μ)) ∧
    ∀ μ, (extendedHessian g [] L B u).2 i x μ =
      covCurl B u.2 i x (μ + 1) (μ + 2) - covDeriv B u.1 i x μ := by
  have hr : ∀ μ, raised g u.2 i μ = fun y => u.2 i y μ := fun μ => by
    funext y
    fin_cases μ <;> simp [raised, hg, Matrix.one_apply, zero_smul_end]
  have hz : Perturbation.gradientDeriv ([] : Perturbation A univ w) g L B u.2 = 0 := by
    funext i x μ
    simp [Perturbation.gradientDeriv, gradient_nil_eq]
  constructor
  · show -covAdjoint g B u.2 i x = _
    simp [covAdjoint, hr, hg]
  · intro μ
    show starTwo g (covCurl B u.2) i x μ +
      Perturbation.gradientDeriv ([] : Perturbation A univ w) g L B u.2 i x μ -
        covDeriv B u.1 i x μ = _
    rw [hz]
    fin_cases μ <;> simp [starTwo, hg, Matrix.one_apply, zero_smul_end]

include hg hξ

theorem pairI_flat (u : FramePair A) (x : Coord 3) :
    (ξ.pairI u).1 i x = -u.2 i x 0 ∧ (ξ.pairI u).2 i x 0 = u.1 i x ∧
      (ξ.pairI u).2 i x 1 = -u.2 i x 2 ∧ (ξ.pairI u).2 i x 2 = u.2 i x 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [UnitField.pairI, UnitField.flat, hξ, starTwo, hg, Fin.sum_univ_three,
      zero_smul_end]

/-- In flat coordinates with the field `∂/∂x₀` the Hessian commutes with the complex structure. -/
theorem pairI_extendedHessian_pairI (B : FrameOneForm A) (u : FramePair A) (x : Coord 3) :
    (ξ.pairI (extendedHessian g [] L B (ξ.pairI u))).1 i x = -(extendedHessian g [] L B u).1 i x ∧
      ∀ μ, (ξ.pairI (extendedHessian g [] L B (ξ.pairI u))).2 i x μ =
        -(extendedHessian g [] L B u).2 i x μ := by
  have h0 : (ξ.pairI u).1 i = fun y => -u.2 i y 0 := funext fun y => (pairI_flat hg hξ u y).1
  have h1 : (fun y => (ξ.pairI u).2 i y 0) = u.1 i :=
    funext fun y => (pairI_flat hg hξ u y).2.1
  have h2 : (fun y => (ξ.pairI u).2 i y 1) = fun y => -u.2 i y 2 :=
    funext fun y => (pairI_flat hg hξ u y).2.2.1
  have h3 : (fun y => (ξ.pairI u).2 i y 2) = fun y => u.2 i y 1 :=
    funext fun y => (pairI_flat hg hξ u y).2.2.2
  obtain ⟨a0, a1, a2, a3⟩ := pairI_flat hg hξ (extendedHessian g [] L B (ξ.pairI u)) x
  obtain ⟨b0, b1, b2, b3⟩ := pairI_flat hg hξ u x
  obtain ⟨c0, c⟩ := extendedHessian_flat hg L B (ξ.pairI u) x
  obtain ⟨d0, d⟩ := extendedHessian_flat hg L B u x
  refine ⟨?_, fun μ => ?_⟩
  · rw [a0, c, d0]
    simp [covCurl, covDeriv, h0, h2, h3, b0, b2, b3, Fin.sum_univ_three, pderiv_neg,
      mul_neg_end, neg_mul_end]
    module
  · fin_cases μ
    · simp [a1, c0, d, covCurl, covDeriv, h1, h2, h3, b1, b2, b3, Fin.sum_univ_three,
        pderiv_neg, mul_neg_end, neg_mul_end]
      module
    · simp [a2, c, d, covCurl, covDeriv, h0, h1, h2, b0, b1, b2, pderiv_neg, mul_neg_end,
        neg_mul_end]
      module
    · simp [a3, c, d, covCurl, covDeriv, h0, h1, h3, b0, b1, b3, pderiv_neg, mul_neg_end,
        neg_mul_end]
      module

/-- **The operator is the source's `∂̄ + ∂̄*`** plus `s i` in flat coordinates with the field
`∂/∂x₀`, along every path of connections. -/
theorem pathOperator_flat (B : ℝ → FrameOneForm A) (s : ℝ → ℝ) (u : FramePairPath A) (t : ℝ)
    {x : Coord 3} (hx : x ∈ A.domain i) :
    first i (pathOperator ξ [] L B s u t) x =
        negDolbeaultAdjoint (B t i x) (fun r => first i (u r)) (fun r => second i (u r)) t x +
          s t • timesI (first i (u t) x) ∧
      second i (pathOperator ξ [] L B s u t) x =
        dolbeault (B t i x) (fun r => first i (u r)) (fun r => second i (u r)) t x +
          s t • timesI (second i (u t) x) := by
  obtain ⟨b0, b1, b2, b3⟩ := pairI_flat hg hξ (u t) x
  obtain ⟨d0, d⟩ := extendedHessian_flat hg L (B t) (u t) x
  obtain ⟨e0, e⟩ := pairI_extendedHessian_pairI hg hξ L (B t) (u t) x
  have m0 : (pathOperator ξ [] L B s u t).1 i x = deriv (fun r => (u r).1 i x) t +
      ((extendedHessian g [] L (B t) (u t)).1 i x + s t • (ξ.pairI (u t)).1 i x) := by
    have : (pathOperator ξ [] L B s u t).1 i x = deriv (fun r => (u r).1 i x) t +
        ((1 - s t / 2) • (extendedHessian g [] L (B t) (u t)).1 i x -
          (s t / 2) • (ξ.pairI (extendedHessian g [] L (B t) (ξ.pairI (u t)))).1 i x +
            s t • (ξ.pairI (u t)).1 i x) := by
      simp [pathOperator, restrictPair, hx, timeDeriv, deformedHessian]
    rw [this, e0]
    module
  have m : ∀ μ, (pathOperator ξ [] L B s u t).2 i x μ = deriv (fun r => (u r).2 i x μ) t +
      ((extendedHessian g [] L (B t) (u t)).2 i x μ + s t • (ξ.pairI (u t)).2 i x μ) := fun μ => by
    have : (pathOperator ξ [] L B s u t).2 i x μ = deriv (fun r => (u r).2 i x μ) t +
        ((1 - s t / 2) • (extendedHessian g [] L (B t) (u t)).2 i x μ -
          (s t / 2) • (ξ.pairI (extendedHessian g [] L (B t) (ξ.pairI (u t)))).2 i x μ +
            s t • (ξ.pairI (u t)).2 i x μ) := by
      simp [pathOperator, restrictPair, hx, timeDeriv, deformedHessian]
    rw [this, e]
    module
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · simp [m0, d0, b0, first, second, negDolbeaultAdjoint, alongTime, timesI, along,
      Fin.sum_univ_three]
    module
  · simp [m, d, b1, first, second, negDolbeaultAdjoint, alongTime, timesI, along, covCurl, covDeriv]
    module
  · simp [m, d, b2, first, second, dolbeault, alongTime, timesI, along, covCurl, covDeriv]
    module
  · simp [m, d, b3, first, second, dolbeault, alongTime, timesI, along, covCurl, covDeriv]
    module

end Flat

/-- **The operator by the singular line**: for every bundle in which the constant frames are flat it
kills the constant section `J` at the time `1` and sends it to `J dx₀` at the time `-1`. -/
theorem endOperator_line {w : Set (Coord 3)} {P : BifoldBundle lineAtlas}
    (L : SpinLift P (univ \ (axis ∪ w))) :
    endOperator axisField [] L (fun _ _ _ => 0) (fun _ => ((fun _ _ => generator), 0)) 1 = 0 ∧
      endOperator axisField [] L (fun _ _ _ => 0) (fun _ => ((fun _ _ => generator), 0)) (-1) =
        (0, fun _ _ μ => if μ = 0 then generator else 0) := by
  have key : ∀ (s : ℝ → ℝ) (t : ℝ), pathOperator axisField [] L (fun _ _ _ _ => 0) s
      (fun _ => ((fun _ _ => generator), fun _ _ _ => 0)) t =
        (fun _ _ => 0, fun _ _ μ => if μ = 0 then s t • generator else 0) := fun s t => by
    have h := fun x : Coord 3 => pathOperator_flat (i := ()) (g := lineMetric)
      (fun _ => rfl) (ξ := axisField) (fun _ => rfl) L (fun _ _ _ _ => 0) s
        (fun _ => ((fun _ _ => generator), fun _ _ _ => 0)) t (x := x) (mem_univ _)
    simp only [first, second, negDolbeaultAdjoint, dolbeault, alongTime, timesI, along,
      Prod.ext_iff, pderiv_const, deriv_const, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, zero_mul, mul_zero, sub_zero, add_zero, neg_zero,
      zero_add] at h
    generalize pathOperator axisField [] L (fun _ _ _ _ => 0) s
      (fun _ => ((fun _ _ => generator), fun _ _ _ => 0)) t = v at h ⊢
    refine Prod.ext (funext fun _ => funext fun x => (h x).1.1.trans (smul_zero_end _))
      (funext fun i => funext fun x => funext fun μ => ?_)
    obtain ⟨⟩ := i
    obtain ⟨⟨-, h0⟩, h1, h2⟩ := h x
    rw [smul_zero_end] at h1 h2
    fin_cases μ
    exacts [h0, h1, h2]
  refine ⟨(key _ _).trans ?_, (key _ _).trans ?_⟩
  · rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    refine Prod.ext rfl (funext fun _ => funext fun x => funext fun μ => ?_)
    simp [zero_smul_end]
  · rw [Real.smoothTransition.one_of_one_le (by norm_num), one_smul_end]
    rfl

/-! ### The two ends -/

/-- The linearised operator of a constant path of connections looks the same at every time, and so
does its complex version. -/
theorem pathOperator_shift {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S w : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A}
    (ξ : UnitField g) (π : Perturbation A univ w) {P : BifoldBundle A}
    (L : SpinLift P (univ \ (S ∪ w))) (α : FrameOneForm A) (r c : ℝ) (u : FramePairPath A) :
    pathOperator ξ π L (fun _ => α) (fun _ => r) (shift c u) =
      shift c (pathOperator ξ π L (fun _ => α) (fun _ => r) u) := by
  have h : ∀ t, timeDeriv (shift c u) t = timeDeriv u (t - c) := fun t =>
    Prod.ext (funext fun i => funext fun x => deriv_comp_sub_const (fun s => (u s).1 i x) c t)
      (funext fun i => funext fun x => funext fun μ =>
        deriv_comp_sub_const (fun s => (u s).2 i x μ) c t)
  funext t
  simp only [pathOperator, h, shift]

/-- **The operator of a critical connection interpolates between the two**, so it does not look the
same at every time. -/
theorem endOperator_shift_ne :
    endOperator constField noTerms spaceLift productForm (shift 2 fun _ => constPair) ≠
      shift 2 (endOperator constField noTerms spaceLift productForm fun _ => constPair) := by
  intro h
  have e : ∀ v : FramePairPath (smoothAtlas 3), shift 2 v 1 = v (-1) := fun v =>
    congrArg v (by norm_num)
  have h1 := congrFun h 1
  rw [e, show shift 2 (fun _ => constPair) = fun _ => constPair from rfl] at h1
  have h2 := endOperator_apply_neg_one
  rw [← h1, endOperator_apply_one] at h2
  exact generator_ne_zero h2.symm

/-- What the computed values in space are about: the field `∂/∂x₀` in the identity chart with the
flat metric, the generators `J` and `J'` of the rotations about the axes `0` and `1`, the product
connection, the constant section `J` and no perturbation. -/
theorem space_objects : constField.toFun = (fun _ _ => !₂[1, 0, 0]) ∧
    (∀ x, (smoothAtlas 3).chart () x = x ∧ flatMetric.gram () x = 1) ∧
      (∀ v, generator v = !₂[0, -v 2, v 1] ∧ generator' v = !₂[v 2, 0, -v 0]) ∧
        productForm = (fun _ _ _ => 0) ∧ constPair = ((fun _ _ => generator), fun _ _ _ => 0) ∧
          noTerms = [] := by
  refine ⟨funext fun _ => funext fun _ => coord_ext fun k => by fin_cases k <;> simp [constField],
    fun x => ⟨rfl, rfl⟩, fun v => ⟨?_, ?_⟩, rfl, rfl, rfl⟩ <;> refine coord_ext fun k => ?_ <;>
  fin_cases k <;> simp [generator, generator', ofMatrix, Matrix.vecHead, Matrix.vecTail]

end Supplements.OrbifoldOperators

end
