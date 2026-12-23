import Canon.CobordismLow.Structured.Proofs.Continuous.Transport
import Canon.CobordismSingularities.Proofs.Excision.CommonFaces
import Canon.CobordismSingularities.Proofs.Excision.OperatorSmoothing
import Canon.CobordismSingularities.Proofs.Excision.Product.NormalDefect

/-!
# The inputs of the smoothing of a tuple over the extended simplex

A tuple in `ℝ^N` over the extended simplex, in the coordinates of `ℝ^N × ℝ^n` and the chart, is
compact over the compact subsets of its open box of times and parameters.  It has a normal defect
whose equation has regular jets and its zeros in the tuple and which, when the tuple is smooth on
some faces, is smooth relative to their union by common combinations: these are the inputs of
smoothing by an operator in the parameter.

## Main definitions

* `CobordismSingularities.Excision.chartBox`

## Main results

* `CobordismSingularities.Excision.isCompact_chartTotal_inter`
* `CobordismSingularities.Excision.exists_memberDefect`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n d m l N : ℕ} {k : Fin d → ℕ} {G : ParamFamily n d m k (ExtSimplex l)}

/-- The open box of a grid over the extended simplex, in times and the chart. -/
def chartBox (K : ParamGrid k (ExtSimplex l)) : Set ((Fin d → ℝ) × (Fin l → ℝ)) :=
  {x | (x.1, (ExtSimplex.chart l).symm x.2) ∈ K.box}

/-- The box is open. -/
theorem isOpen_chartBox (K : ParamGrid k (ExtSimplex l)) : IsOpen (chartBox K) :=
  ((isOpen_setOfPred_mem_box (N := 0) K).preimage
    (show Continuous fun x : (Fin d → ℝ) × (Fin l → ℝ) ↦ (((0 : Fin 0 → ℝ), x.1), x.2) by fun_prop))

/-- A tuple in `ℝ^N` is compact over the compact subsets of its box. -/
theorem isCompact_chartTotal_inter (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    {K : Set ((Fin d → ℝ) × (Fin l → ℝ))} (hKB : K ⊆ chartBox G.grid) (hK : IsCompact K) :
    IsCompact (((fun x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) ↦
        paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total) ∩
      (fun x ↦ (x.1.2, x.2)) ⁻¹' K) := by
  obtain ⟨-, -, hcl, -⟩ := chartTotal_facts hN
  obtain ⟨C, hC⟩ := exists_forall_height_le G hN
  have hbig : IsCompact ((fun z : (Fin N → ℝ) × ((Fin d → ℝ) × (Fin l → ℝ)) ↦
      ((z.1, z.2.1), z.2.2)) '' (Metric.closedBall 0 C ×ˢ K)) :=
    ((ProperSpace.isCompact_closedBall _ _).prod hK).image (by fun_prop)
  refine hbig.of_isClosed_subset (isClosed_of_closure_subset fun x hx ↦ ?_) fun x hx ↦
    ⟨(x.1.1, x.1.2, x.2), ⟨mem_closedBall_zero_iff.2 (hC (x.1, _) hx.1), hx.2⟩, rfl⟩
  have hxK : (x.1.2, x.2) ∈ K := closure_minimal (fun _ h ↦ h.2)
    (hK.isClosed.preimage (continuous_fst.snd.prodMk continuous_snd)) hx
  exact ⟨hcl x (closure_mono inter_subset_left hx) (hKB hxK), hxK⟩

/-- **The defect of a tuple.** For a positive form a tuple in `ℝ^N`, smooth on some faces there,
has a normal defect whose equation has regular jets and its zeros in the tuple and which is smooth
relative to the union of the faces by common combinations. -/
theorem exists_memberDefect (hN : ∀ β, IsParamFamilyIn n N G.grid (G.part β))
    {F : Finset (Fin (l + 1))}
    (hsm : ∀ j ∈ F, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 j = 0) → IsSmoothFamilyOn n
        {x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) | paramIncl N (x.1, γ x.2) ∈ G.total} univ)
    {β : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ}
    (hβ : ∀ v, v ≠ 0 → 0 < β v v)
    {O : Set ((Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ))}
    {Q : ((Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)) →
      (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ)}
    (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O) (hidem : ∀ A ∈ O, IsIdempotentElem (Q A))
    (hfixP : ∀ P, IsIdempotentElem P → P ∈ O ∧ Q P = P) :
    let S : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) :=
      (fun x ↦ paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total
    ∃ g W, Product.IsNormalDefect β S g W ∧
      (∀ q ∈ W, fibreJet g q ∈ regularJets n O Q ∧ (eqMap Q (fibreJet g q) = 0 → q ∈ S)) ∧
      IsCommonRelSmooth (ι := Unit) (fun _ ↦ g) (fun _ ↦ W) (faceUnion F) := by
  intro S
  have hS : IsFibrewiseSubmanifold n S := (chartTotal_facts hN).1
  obtain ⟨g, W, hg, hψ⟩ := Product.exists_normalDefect hβ hS
  obtain ⟨W₁, hW₁, hSW₁, hW₁W, hreg⟩ := exists_regularNhd hO hQ hidem hfixP hS hg.isOpen
    hg.subset hg.isSmoothAlongFibres fun q hq ↦ ⟨hg.eq_zero q hq, hg.fibreDeriv_spec hq⟩
  refine ⟨g, W₁, ⟨hW₁, hSW₁, hg.isSmoothAlongFibres.mono hW₁W, hg.eq_zero,
    fun q hq ↦ hg.foot_mem q (hW₁W hq), fun q hq ↦ hg.isNormalAt q (hW₁W hq)⟩, hreg,
    isCommonRelSmooth_faceUnion F fun _ j hj γ hγ hγj ↦ ?_⟩
  refine (hψ _ (contDiff_pi.2 fun i ↦ (contDiff_apply ℝ ℝ i.succ).comp hγ) ?_).mono
    fun x hx ↦ hW₁W hx
  convert hsm j hj γ hγ hγj using 1
  ext x
  show paramIncl N (x.1, (ExtSimplex.chart l).symm (ExtSimplex.chart l (γ x.2))) ∈ G.total ↔
    paramIncl N (x.1, γ x.2) ∈ G.total
  rw [Homeomorph.symm_apply_apply]

end CobordismSingularities.Excision
