/-
The form of a collapsing subgraph and the faces of configuration spaces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.CollapseForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Graphs

/-!
# The faces of a collapsing subgraph

On composite fields the form of a face is the product of the form of the collapsing subgraph with
the fields.

This file contains lemmas and auxiliary definitions only.
-/

open Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

/-- A linear function of the integral of forms is the integral of its values. -/
theorem integral_linearMap_comp {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {q : ℕ}
    {θ : X → E [⋀^Fin q]→L[ℝ] ℝ} (hθ : Integrable θ μ) (Λ : (E [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    ∫ x, Λ (θ x) ∂μ = Λ (∫ x, θ x ∂μ) := by
  obtain ⟨c, hc⟩ := exists_coefficients (finBasis ℝ E) Λ
  have hv : ∀ v : Fin q → E, Integrable (fun x => θ x v) μ ∧
      ∫ x, θ x v ∂μ = (∫ x, θ x ∂μ) v := fun v =>
    ⟨(ContinuousAlternatingMap.apply ℝ E ℝ v).integrable_comp hθ,
      (ContinuousAlternatingMap.apply ℝ E ℝ v).integral_comp_comm hθ⟩
  simp only [hc]
  rw [integral_finsetSum _ fun i _ => (hv _).1.const_mul _]
  exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).trans (congrArg _ (hv _).2)

variable {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P} {G : GaugeData n P.M P.N}
  {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)} {inA : Bool} {S : List (G.variables ι).Point}
  {k : ℕ} (Γ : CollapsingGraph V inA k (blockWord S))

/-- The coefficients and propagators of a collapsing subgraph at a configuration. -/
theorem fieldlessFactors_eq (hincl : G.incl = P.incl) (hS : IsOnPart G inA S)
    (x : Fin (k + 1) → P.M) (z : Fin (boundaryCount G S) → P.N) :
    fieldlessFactors (V := V.toInteraction) (τ := Γ.monomial) (fun _ => ⟨n, W.propagator⟩)
        Γ.partner x z =
      (List.finRange (k + 1)).map (fun v =>
        (⟨_, (W.faceGraph Γ).factorValue P.incl x z (Sum.inl v)⟩ :
          HomForm (ConfigurationVector n (k + 1) (boundaryCount G S)))) ++
        (List.finRange (W.faceGraph Γ).edgeCount).map fun e =>
          (⟨_, (W.faceGraph Γ).factorValue P.incl x z (Sum.inr (Sum.inr e))⟩ : HomForm _) := by
  let f : FacePoint k (boundaryCount G S) × FacePoint k (boundaryCount G S) →
      HomForm (ConfigurationVector n (k + 1) (boundaryCount G S)) := fun e =>
    ⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
      from W.propagator (configurationPoint P.incl x z e.1, configurationPoint P.incl x z e.2))
        |>.compContinuousLinearMap ((configurationPointDeriv P.incl z e.1).prod
          (configurationPointDeriv P.incl z e.2))⟩
  refine congrArg₂ (· ++ ·) rfl ?_
  trans Γ.edges.map fun e => f (e.1.vertex, e.2.vertex)
  · rw [FeynmanGraph.edges, halfEdges_eq]
    refine Eq.trans (List.filterMap_congr fun h _ => ?_) (List.map_filterMap ..).symm
    have hf := field_toInsertion hS h
    generalize (toInsertion h).field = a at hf
    rw [← hf]
    rcases Γ.partner h with - | h' <;> rcases a with i | i
    · rfl
    · rfl
    · refine congrArg some ?_
      have hv : ∀ g : FeynmanGraph.HalfEdge V Γ.monomial fun b => (inA, blockWord S b),
          (toInsertion g).vertex = g.vertex := by rintro (g | g) <;> rfl
      have hp := fun g => (HalfEdge.point_eq x z (toInsertion g)).trans
        (congrArg₂ (configurationPoint · x z) hincl (hv g))
      have hd := fun g => (HalfEdge.pointDeriv_eq z (toInsertion g)).trans
        (congrArg₂ (configurationPointDeriv · z) hincl (hv g))
      exact sigma_comp_congr (congrArg (fun p => (⟨n, W.propagator p⟩ : HomForm
        (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))))
          (congrArg₂ Prod.mk (hp h) (hp h'))) (congrArg₂ ContinuousLinearMap.prod (hd h) (hd h'))
    · rfl
  · have h := congrArg (List.map f)
      (List.map_get_finRange (Γ.edges.map fun e => (e.1.vertex, e.2.vertex)))
    rw [List.map_map, List.map_map] at h
    exact h.symm

/-- The factors without the fields converge to those of the collapsing subgraph. -/
theorem tendsto_fieldlessIntegrand (hincl : G.incl = P.incl) (hS : IsOnPart G inA S) (y : P.N)
    {u : ConfigurationVector n k (boundaryCount G S)} (hu : u ∈ relativeDomain (boundaryCount G S))
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t => fieldlessIntegrand (V := V.toInteraction) (τ := Γ.monomial)
        (fun _ => ⟨n, W.propagator⟩) Γ.partner y v t u) (𝓝[>] 0)
      (𝓝 (fibreContraction q relativeFrame (W.collapseFactors Γ y u) v)) := by
  refine (ResidualSpace.tendsto_collapseFactors Γ y hu v).congr' ?_
  have hb : ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ),
      extChartAt (𝓡 n) y y + t • u.2 b ∈ (extChartAt (𝓡 n) y).target := fun b =>
    (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 _
      (by simp)).eventually ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 hb)] with t ht
  refine Eq.trans ?_ (congrArg (fun l : List (HomForm _) => wedgeValue (l.map fun f =>
    f.comp (collapseDeriv G y t (0, u))) (Fin.append (fun i => (v i, 0)) fun i =>
      (0, relativeFrame i))) (fieldlessFactors_eq Γ hincl hS (collapsePoints G y t (0, u)).1
        (collapsePoints G y t (0, u)).2)).symm
  obtain ⟨incl, aPart, Res, deg, chi, chiDual, eta⟩ := G
  obtain rfl : incl = P.incl := hincl
  have hfac := fun j =>
    ((W.faceGraph Γ).factorValue_comp_collapseDeriv (G := W.gaugeData) rfl y t u ht j).symm
  simp only [hfac, FaceGraph.indexList, List.map_append, List.map_map, List.append_assoc]
  refine Eq.trans (congrArg (fun l => wedgeValue (_ ++ (l ++ _)) _) ?_)
    (wedgeValue_append_ones _ _ (boundaryCount _ S) _)
  refine List.eq_replicate_iff.2 ⟨by simp, fun a ha => ?_⟩
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  rfl

/-- **The face is, up to a sign, the form of the collapsing subgraph times the fields.** -/
theorem variedFaceForm_eq (hincl : G.incl = P.incl) (hS : IsOnPart G inA S)
    (oN : Manifold.Orientation (𝓡 n) P.N) {y : P.N}
    (hy : y ∈ (bif inA then G.aPart else G.aPartᶜ)) {d d' : ℕ}
    (hd : ((fieldData G S).map Prod.fst).sum + d = d') :
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin d']→L[ℝ] ℝ from
      variedFaceForm (V := V.toInteraction) (τ := Γ.monomial) (fun _ => ⟨n, W.propagator⟩)
        Γ.partner oN inA d' y) =
      ((-1 : ℝ) ^ ((∑ w, V.coeffDegree (Γ.monomial w)) * ((fieldData G S).map Prod.fst).sum +
          d * ((fieldData G S).map Prod.fst).sum)) •
        wedgeForm d' (⟨d, relativeSign oN y (k + boundaryCount G S) •
            ∫ u in relativeDomain (boundaryCount G S),
              fibreContraction d relativeFrame (W.collapseFactors Γ y u)⟩ ::
          (List.finRange (boundaryCount G S)).map fun b =>
            boundaryForm (G := G) ((boundaryPositions G S).get b) y) := by
  set B := (List.finRange (boundaryCount G S)).map fun b =>
    boundaryForm (G := G) ((boundaryPositions G S).get b) y
  set Q := ((fieldData G S).map Prod.fst).sum with hQ
  have hBQ : degreeSum B = Q := degreeSum_boundaryForms y
  have hPj := isCollapsedGraph_partner hS Γ
  have hm : MeasurableSet (relativeDomain (n := n) (k' := k) (boundaryCount G S)) :=
    isOpen_relativeDomain.measurableSet
  have hη := fun _ : BVBFV.HalfEdge V.toInteraction G Γ.monomial S => W.smooth_propagator
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (variedFaceForm_apply (V := V.toInteraction) (τ := Γ.monomial) hincl hη hS hPj.1 oN hy
    v).trans ?_
  have hdd : degreeSum B + d = d' := by omega
  let Λ := baseProduct (wedgeForm (degreeSum B) B) (ContinuousLinearMap.id ℝ _)
    (v ∘ Fin.cast hdd)
  set θ := fun u => fibreContraction d relativeFrame (W.collapseFactors Γ y u)
  have hθ : IntegrableOn θ (relativeDomain (boundaryCount G S)) := by
    obtain ⟨U, -, hU, J, -, hJ⟩ := ResidualSpace.exists_collapseIntegral (W := W) Γ y d
    exact (hJ y (mem_extChartAt_source _) hU).1
  have hlim : ∀ u ∈ relativeDomain (n := n) (k' := k) (boundaryCount G S),
      (limUnder (𝓝[>] (0 : ℝ)) fun t => faceIntegrandWith (V := V.toInteraction) (τ := Γ.monomial)
        (fun _ => ⟨n, W.propagator⟩) Γ.partner y v t u) =
        (-1) ^ ((∑ w, V.coeffDegree (Γ.monomial w)) * Q) * Λ (θ u) := by
    intro u hu
    have h := (((exists_tendsto_fieldless (V := V.toInteraction) (τ := Γ.monomial) hincl hη hS hPj.1
      y hu).2 v).2 d hdd (θ u) fun z => tendsto_fieldlessIntegrand Γ hincl hS y hu z).limUnder_eq
    rw [← hBQ]
    exact h
  have hΛ : ∀ φ, wedgeValue (⟨d, φ⟩ :: B) v = (-1) ^ (d * Q) * Λ φ := fun φ => by
    rw [← List.append_nil B, ← List.singleton_append, wedgeValue_move_block, List.append_nil,
      ← hBQ, show degreeSum [(⟨d, φ⟩ : HomForm _)] = d from Nat.add_zero _,
      wedgeValue_congr_cast _ hdd, ← wedgeForm_apply,
      wedgeForm_append B [⟨_, φ⟩] rfl (Nat.add_zero _), wedgeForm_singleton]
    rfl
  rw [setIntegral_congr_fun hm hlim, integral_const_mul, integral_linearMap_comp hθ,
    ContinuousAlternatingMap.smul_apply, wedgeForm_apply, smul_eq_mul, hΛ, map_smul, smul_eq_mul,
    pow_add]
  have h2 : ((-1 : ℝ) ^ (d * Q)) * (-1) ^ (d * Q) = 1 := by
    rw [← mul_pow]
    simp
  linear_combination -((-1 : ℝ) ^ ((∑ w, V.coeffDegree (Γ.monomial w)) * Q) *
    relativeSign oN y (k + boundaryCount G S) *
      Λ (∫ u in relativeDomain (boundaryCount G S), θ u)) * h2

end FieldTheoryResults.BVBFV
