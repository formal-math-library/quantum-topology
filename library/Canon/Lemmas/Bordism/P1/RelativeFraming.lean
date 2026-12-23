/-
The relative first Pontryagin class for the p₁-structure of a framing.
-/
import Canon.Lemmas.Bordism.P1.AdaptedData
import Canon.Lemmas.Bordism.P1.Framing
import Canon.Lemmas.Bordism.P1.RelativeClassUnique
import Canon.Lemmas.ComparisonTheorems.FramingNumber.RelativeClass
import Canon.Lemmas.Topology.VectorBundleOfRankModel
import Canon.FurtherNotions.FramingNumber

/-!
# The relative first Pontryagin class for the p₁-structure of a framing

A framing `τ` of a closed oriented three-manifold `M` trivialises the tangent bundle of `M`, so also
its complexification.  The complexification of the real bundle to which the tangent bundle of a
bounding four-manifold `W` descends by `τ` is the complex bundle to which the complexified tangent
bundle descends by the p₁-structure of `τ`.  So both have the same relative first Pontryagin class.

## Main results

* `BordismB.exists_complexified_collapsed`: the complexification of the collapsed bundle.
* `BordismB.isRelativeP1Class_ofFraming`, `BordismB.isRelativeP1Number_ofFraming`: the relative
  class and the relative number of a framing are those of its p₁-structure.
-/

open AlgebraicTopology Bundle KTheory Manifold Module
open ComparisonTheorems.FramingNumber
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BordismB

attribute [local instance] ringHomIsometric_algebraMap finiteDimensional_complexified

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {W : Bounding (𝓡 3) M o}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The coordinates of a vector in the frame `(ν, τ)` are its values under the trivialisation by the
outward normal and the p₁-structure of `τ`. -/
theorem collarValue_sum_boundaryFrame (hτ : IsFraming o τ) (p : M) (c : Fin 4 → ℝ) :
    collarValue W (P1Lift.ofFraming hτ) (halfLineMk 0, p) (∑ i, c i • boundaryFrame W τ p i) =
      fun i => (c i : ℂ) := by
  let D : BoundingModel →L[ℝ] TangentSpace boundingCorners (W.collar (halfLineMk 0, p)) :=
    mfderiv boundingCorners boundingCorners W.collar (halfLineMk 0, p)
  let u : BoundingModel := ∑ i, c i • collarFrame τ (halfLineMk 0, p) i
  have h : ∑ i, c i • boundaryFrame W τ p i = D u :=
    ((map_sum D _ _).trans (Finset.sum_congr rfl fun i _ => map_smul D _ _)).symm
  rw [h]
  refine (TangentData.IsAdapted.collarValue_mfderiv _ u).trans ?_
  have h₀ (i : Fin 4) : collarP1 (fun _ => P1Lift.ofFraming hτ) (halfLineMk 0, p)
      (collarFrame τ (halfLineMk 0, p) i) = Pi.single i 1 := by
    rw [collarP1_apply]
    refine Fin.cases (funext (Fin.cases ?_ fun k => ?_))
      (fun j => funext (Fin.cases ?_ fun k => ?_)) i
    · simp [collarFrame]
    · have h := congrFun (map_zero ((P1Lift.ofFraming hτ).toFun p)) k
      exact h.trans (Pi.single_eq_of_ne (M := fun _ => ℂ) (Fin.succ_ne_zero k) 1).symm
    · simp [collarFrame]
    · change ((((τ p).symm (τ p (EuclideanSpace.single j 1))) k : ℝ) : ℂ) = _
      rw [LinearEquiv.symm_apply_apply]
      rcases eq_or_ne k j with rfl | h
      · simp
      · simp [h]
  refine (map_sum (collarP1 _ _) _ _).trans (funext fun i => ?_)
  rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => ?_) fun hi =>
    (hi (Finset.mem_univ i)).elim, map_smul, h₀]
  · simp
  · rw [map_smul, h₀]
    simp [hj.symm]

/-- A vector tangent to the manifold at a boundary point has real coordinates in the trivialisation,
and they are the coordinates of its image at the base point. -/
theorem exists_mk_fiberEquiv_eq (hτ : IsFraming o τ) (X : CollapsedTangentBundle W τ)
    {β : Basis (Fin 4) ℝ (X.E (collapsePoint _))}
    (hβ : ∀ (p : M) (i : Fin 4),
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (X.fiberEquiv _ (boundaryFrame W τ p i)) =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapsePoint _) (β i)) (p : M)
    (w : TangentSpace boundingCorners (W.collar (halfLineMk 0, p))) :
    ∃ c : Fin 4 → ℝ,
      collarValue W (P1Lift.ofFraming hτ) (halfLineMk 0, p) w = (fun i => (c i : ℂ)) ∧
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (X.fiberEquiv _ w) =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapsePoint _) (∑ i, c i • β i) := by
  have hp : collapse W (W.collar (halfLineMk 0, p)) = collapsePoint _ :=
    collapseIncl_of_mem (collar_zero_mem_boundary W p)
  obtain ⟨c, rfl⟩ := (collarFrameEquiv W τ _).surjective w
  rw [collarFrameEquiv_zero]
  refine ⟨c, collarValue_sum_boundaryFrame hτ p c, ?_⟩
  rw [← X.mk_fiberAt hp, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, TotalSpace.mk_inj.1 ((X.mk_fiberAt hp _).trans (hβ p i))]

/-- **The complexification of the collapsed tangent bundle of a framing** is a collapsed bundle for
the p₁-structure of the framing. -/
theorem exists_complexified_collapsed (hτ : IsFraming o τ) (X : CollapsedTangentBundle W τ) :
    ∃ (Y : CollapsedComplexTangentBundle W (P1Lift.ofFraming hτ))
      (h : ∀ b, Complexified (X.E b) ≃ₗ[ℂ] Y.E b),
      Continuous fun p : TotalSpace (Complexified (EuclideanSpace ℝ (Fin 4)))
          (fun b => Complexified (X.E b)) =>
        TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) p.proj (h p.proj p.2) := by
  have hF : finrank ℂ (Complexified (EuclideanSpace ℝ (Fin 4))) = 4 :=
    (finrank_complexified _).trans finrank_euclideanSpace_fin
  obtain ⟨ξ, h, hh⟩ := exists_vectorBundleOfRank_iso (𝕜 := ℂ)
    (V := fun b => Complexified (X.E b)) hF
  have hX (b : CollapsedSpace W) : ContinuousSMul ℝ (X.E b) :=
    continuousSMul_fibre (EuclideanSpace ℝ (Fin 4)) X.E b
  have hW (x : W.carrier) : ContinuousSMul ℝ (TangentSpace boundingCorners x) :=
    continuousSMul_fibre BoundingModel (TangentSpace boundingCorners) x
  obtain ⟨β, -, hβ⟩ := X.exists_basis_collapsePoint hτ
  obtain ⟨L, hL⟩ := exists_complexifiedEquiv ((trivializationAt (EuclideanSpace ℝ (Fin 4)) X.E
    (collapsePoint _)).continuousLinearEquivAt ℝ (collapsePoint _)
      (mem_baseSet_trivializationAt _ _ _)) β
  let Ψ := BundleMap.complexified X.bundleMap
  have hΨ (x : W.carrier) (v : TangentSpace boundingCorners x) :
      Ψ.fiberEquiv x (realVector v) = realVector (X.fiberEquiv x v) :=
    BundleMap.complexified_realVector X.bundleMap x v
  have hcollar (p : M) (w : TangentSpace boundingCorners (W.collar (halfLineMk 0, p))) :
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) _ (h _ (realVector (X.fiberEquiv _ w))) =
        TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) _
          (h _ (L (collarValue W (P1Lift.ofFraming hτ) (halfLineMk 0, p) w))) := by
    obtain ⟨c, h₁, h₂⟩ := exists_mk_fiberEquiv_eq hτ X hβ p w
    have h₃ : L (collarValue W (P1Lift.ofFraming hτ) (halfLineMk 0, p) w) =
        realVector (∑ i, c i • β i) := by rw [h₁, hL, realVector_sum]
    rw [h₃]
    exact congrArg (fun q : TotalSpace (EuclideanSpace ℝ (Fin 4)) X.E =>
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) q.proj (h q.proj (realVector q.2))) h₂
  have hcont : Continuous fun v : TangentBundle boundingCorners W.carrier =>
      TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) (collapse W v.proj)
        (h _ (realVector (X.fiberEquiv v.proj v.2))) :=
    hh.comp (continuous_realVector X.continuous_fiberEquiv)
  exact ⟨{ toVectorBundleOfRank := ξ
           fiberEquiv := fun x => (Ψ.fiberEquiv x).trans (h _)
           continuous_fiberEquiv := hcont.congr fun v =>
             congrArg (fun w => TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) _ (h _ w))
               (hΨ v.proj v.2).symm
           framePoint := L.trans (h _)
           fiberEquiv_collar := fun p w =>
             (congrArg (fun w => TotalSpace.mk' (EuclideanSpace ℂ (Fin 4)) _ (h _ w))
               (hΨ _ w)).trans (hcollar p w) }, h, hh⟩

/-- **The relative first Pontryagin class of a framing is that of its p₁-structure.** -/
theorem isRelativeP1Class_ofFraming (hτ : IsFraming o τ)
    {c : relativeCohomology ℤ W.carrier ℤ (boundingCorners.boundary W.carrier) 4}
    (hc : IsRelativePontryaginClass W τ c) : IsRelativeP1Class W (P1Lift.ofFraming hτ) c := by
  obtain ⟨X, e, he, rfl⟩ := hc
  obtain ⟨Y, h, hh⟩ := exists_complexified_collapsed hτ X
  refine ⟨Y, e, ?_, rfl⟩
  have : Nonempty (CollapsedSpace W) := ⟨collapsePoint _⟩
  obtain ⟨c, hc⟩ : ∃ c : singularCohomologyB ℤ (CollapsedSpace W) ℤ 4,
      IsChernClass (EuclideanSpace ℂ (Fin 4)) Y.E 2 c :=
    (existsUnique_isChernClass (F := EuclideanSpace ℂ (Fin 4)) (V := Y.E) .of_compactSpace 2).exists
  let Φ : BundleMap ℂ (Complexified (EuclideanSpace ℝ (Fin 4))) (fun b => Complexified (X.E b))
      (EuclideanSpace ℂ (Fin 4)) Y.E := ⟨id, h, hh⟩
  have h₁ := IsChernClass.eq_map Φ ((finrank_complexified _).trans
    (finrank_euclideanSpace_fin.trans finrank_euclideanSpace_fin.symm)) he hc
  have h₂ : singularCohomologyB.map ℤ ℤ 4 (BundleMap.base Φ) c = c :=
    LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ 4) c
  have h₃ := h₁.trans h₂
  exact h₃ ▸ hc

/-- **The relative first Pontryagin number of a framing is that of its p₁-structure.** -/
theorem isRelativeP1Number_ofFraming (hτ : IsFraming o τ) {n : ℤ}
    (hn : IsRelativePontryaginNumber W τ n) : IsRelativeP1Number W (P1Lift.ofFraming hτ) n := by
  obtain ⟨c, z, hz, hc, h⟩ := hn
  exact ⟨c, z, hz, isRelativeP1Class_ofFraming hτ hc, h⟩

end BordismB
