import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.Centred
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddlePart
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.Saddles

/-!
# The step of saddles has one new point in each member

A family with a concave fold form of sign one and a critical point of the last time has exactly one
in each member, the centre of a chart, which moves continuously with the parameter, and the
critical data there are never those of a minimum.

## Main results

* `CobordismLow.Sites.exists_centre_saddleFormPart`: unique continuous centres.
* `CobordismLow.Sites.not_isMinimum_of_saddleFormPart`: no minimum in such a part.
* `CobordismLow.Sites.isCentredStep_saddleStepSub`: the step of saddles is centred.
-/

open CategoryTheory Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites

open Opens (fieldBord value)

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a}

/-- A concave fold form with a critical point has exactly one in each member, continuously. -/
theorem exists_centre_saddleFormPart (h : saddleFormPart σ univ) (e : Bordism.Ambient 2)
    (s : Canon.TopologicalSimplex a.len) (he : IsCentre σ e s) :
    ∃ c : Canon.TopologicalSimplex a.len → Bordism.Ambient 2, Continuous c ∧
      ∀ q : Point 2 a.len, IsCentre σ q.1 q.2 ↔ q.1 = c q.2 := by
  obtain ⟨C, -⟩ := FoldChart.exists_isPositive h
    (hasCriticalEverywhere_of_exists h ⟨(e, s), he⟩)
  refine ⟨fun s ↦ (C.centrePoint s).1, continuous_fst.comp C.continuous_centrePoint, fun q ↦
    ⟨fun hq ↦ congrArg Prod.fst (C.eq_centrePoint (p := q) hq), fun hq ↦ ?_⟩⟩
  have hqc : C.centrePoint q.2 = q := Prod.ext hq.symm (C.centrePoint_snd q.2)
  have hmem := C.centrePoint_mem q.2
  rw [hqc] at hmem
  exact hmem

/-- At a critical point of a concave fold form of sign one the Hessian has negative determinant,
so the point is no minimum. -/
theorem not_isMinimum_of_saddleFormPart (h : saddleFormPart σ univ) (p : σ.family.total)
    (c : ℝ × ℝ → Bordism.Ambient 2)
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) :
    ¬ (criticalData c (value σ p).2).IsMinimum := by
  obtain ⟨N, dom, φ, μ, hφ, hμ, hconc, ht⟩ := h
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [hφ.image_eq]
    exact ⟨trivial, p.2⟩
  obtain rfl : ⟨_, (hφ.mem_inter hq).2⟩ = p := Subtype.ext hqp
  have hM : ∀ j, (value σ ⟨_, (hφ.mem_inter hq).2⟩).1 j =
      inclLinear 2 N (fibreDeriv φ q (coordinateFrame σ φ q j)) := fun j ↦
    (hφ.fibreDeriv_frame hq j).symm
  have hMli : LinearIndependent ℝ (coordinateFrame σ φ q) := by
    refine LinearIndependent.of_comp ((inclLinear 2 N).comp (fibreDeriv φ q)).toLinearMap ?_
    convert ((σ.str : TangentField labelType σ.family.total).isAdmissible
      ⟨_, (hφ.mem_inter hq).2⟩).1 using 1
    exact funext fun j ↦ (hM j).symm
  refine (hφ.fold_criticalData one_ne_zero hμ ht hq rfl hM
    (frameDet_ne_zero hMli) hc hcrit).2 isKernelDetermined_isMinimum.not fun J hJ hmin ↦ ?_
  have hdet : 0 < J.det := hmin.2
  rw [hJ.hessian.det_eq] at hdet
  have hpos : 0 < frameDet (coordinateFrame σ φ q) ^ 2 :=
    pow_two_pos_of_ne_zero (frameDet_ne_zero hMli)
  nlinarith [hconc q.2 (q.1 0)]

/-- **The step of saddles** has one new point in each member. -/
theorem isCentredStep_saddleStepSub :
    IsCentredStep (isPointProperty_isCriticalIn isOpenCondition_isMinimum) saddleStepSub :=
  isCentredStep_singleSub isOpenCondition_isMinimum isPartProperty_saddleStep
    (fun _ hJ ↦ ⟨Or.inl hJ, fun hJ' ↦
      absurd (Or.inl hJ') (IsMinimum.not_saddle_or_birth hJ)⟩)
    (fun σ W hW h ↦ saddleFormPart_univ σ W hW h)
    (fun _ h e s he ↦ exists_centre_saddleFormPart h e s he)
    fun _ h p c hc hcrit _ ↦ not_isMinimum_of_saddleFormPart h p c hc hcrit

end CobordismLow.Sites
