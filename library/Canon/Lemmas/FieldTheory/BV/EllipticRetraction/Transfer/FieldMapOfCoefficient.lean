/-
Maps of fields from operators on coefficient families in coordinates.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.LocalParametrix
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Transfer.CoordinateMap

/-!
# Maps of fields in coordinates

The map of an operator on coefficient families, between the projections to the fields, is proper,
has a transpose of the same form, and is smoothing when the operator is.

## Main definitions

* `BVTheory.CubeChart.fieldMap`: the map of fields.

## Main results

* `BVTheory.CubeChart.isProperFieldMap_fieldMap`: it is proper.
* `BVTheory.CubeChart.exists_isTransposePair_fieldMap`: it has a transpose.
* `BVTheory.CubeChart.isSmoothingMap_fieldMap`: smoothing operators give smoothing maps.
-/

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Set Filter EllipticTorus

noncomputable section

universe u

namespace BVTheory

namespace CubeChart

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (e : CubeChart n M) (E : FieldBundle n M)

/-- The map of fields of the operator `G` between the weights `a` and `b`. -/
def fieldMap (a b : (Fin n → ℝ) → ℝ)
    (G : ((Fin n → ℤ) → EuclideanSpace ℂ (Fin E.size)) →
      (Fin n → ℤ) → EuclideanSpace ℂ (Fin E.size)) : FieldOp E :=
  fun u => E.projectField (e.coordinateMap a b G (E.projectField u))

variable {E} {a b : (Fin n → ℝ) → ℝ}
  {G : ((Fin n → ℤ) → EuclideanSpace ℂ (Fin E.size)) →
    (Fin n → ℤ) → EuclideanSpace ℂ (Fin E.size)} {d : ℤ}

/-- Off the carrier of the outer weight the map vanishes. -/
theorem fieldMap_eq_zero (u : M → Fin E.size → ℝ) {x : M} (hx : x ∉ e.carrier a) :
    e.fieldMap E a b G u x = 0 := by
  rw [fieldMap, FieldBundle.projectField, e.coordinateMap_eq_zero _ hx, Matrix.mulVec_zero]

/-- An argument that vanishes on the carrier of the inner weight is sent to zero. -/
theorem fieldMap_eq_zero_of_eqOn (hG : IsOfOrder d G) {u : M → Fin E.size → ℝ}
    (h : ∀ y ∈ e.carrier b, u y = 0) : e.fieldMap E a b G u = 0 := by
  funext x
  rw [fieldMap, e.coordinateMap_eq_zero_of_eqOn hG fun y hy => by
    simp [FieldBundle.projectField, h y hy]]
  simp [FieldBundle.projectField]

/-- **The map is proper.** -/
theorem isProperFieldMap_fieldMap [T2Space M] (hG : IsOfOrder d G) (ha : IsTest a)
    (hat : tsupport a ⊆ e.target) (hb : IsTest b) : IsProperFieldMap (e.fieldMap E a b G) where
  map_add u v hu hv := by
    have h : E.projectField (u + v) = E.projectField u + E.projectField v :=
      funext fun x => Matrix.mulVec_add _ _ _
    rw [fieldMap, h, e.coordinateMap_add hG hb (contMDiff_projectField hu)
      (contMDiff_projectField hv)]
    exact funext fun x => Matrix.mulVec_add _ _ _
  map_smul c u hu := by
    have h : ∀ f : M → Fin E.size → ℝ, E.projectField (c • f) = c • E.projectField f :=
      fun f => funext fun x => Matrix.mulVec_smul (E.proj x) c (f x)
    show E.projectField _ = c • E.projectField _
    rw [h u, e.coordinateMap_smul hG hb c (contMDiff_projectField hu), h]
  contMDiff_family m Φ hΦ := by
    have hP : ∀ {Ψ : EuclideanSpace ℝ (Fin m) × M → Fin E.size → ℝ},
        ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞ Ψ →
          ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
            fun q => E.proj q.2 *ᵥ Ψ q := fun hΨ => contMDiff_pi_space.2 fun c => by
      simp only [Matrix.mulVec, dotProduct]
      exact contMDiff_finsetSum fun c' _ =>
        ((E.contMDiff_proj c c').comp contMDiff_snd).mul (contMDiff_pi_space.1 hΨ c')
    exact hP (e.contMDiff_coordinateMap_family hG ha hat hb
      (Φ := fun t => E.projectField (Φ t)) (hP hΦ))
  apply_projectField u _ := by rw [fieldMap, fieldMap, projectField_idem]
  projectField_apply u _ := projectField_idem _
  exists_input _ _ := ⟨e.carrier b, e.isCompact_carrier hb, fun u _ h x _ => by
    rw [e.fieldMap_eq_zero_of_eqOn hG fun y hy => (h y hy).eq_of_nhds]
    rfl⟩
  exists_output _ _ := ⟨e.carrier a, e.isCompact_carrier ha, fun u _ _ _ hx =>
    e.fieldMap_eq_zero u hx⟩

section Measure

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The map has a transpose**, between the weights moved by the density, from the adjoint. -/
theorem exists_isTransposePair_fieldMap (hμ : IsSmoothPositiveDensity n μ) (hG : IsOfOrder d G)
    (ha : IsTest a) (hat : tsupport a ⊆ e.target) (hb : IsTest b)
    (hbt : tsupport b ⊆ e.target) :
    ∃ H', IsTransposePair μ (e.fieldMap E a b G) H' := by
  obtain ⟨w, hw, hpos, hint⟩ := e.exists_density hμ
  obtain ⟨ha', -⟩ := e.isTest_mul_weight ha hat hw
  obtain ⟨hb', hb's⟩ := e.isTest_div_weight hb hbt hw hpos
  refine ⟨e.fieldMap E (fun z => b z / w z) (fun z => a z * w z) (coeffAdjoint G),
    e.isProperFieldMap_fieldMap hG ha hat hb,
    e.isProperFieldMap_fieldMap hG.isOfOrder_coeffAdjoint hb' (hb's.trans hbt) ha',
    fun u v hu _ hv _ => ?_⟩
  have hsymm : ∀ (f g : M → Fin E.size → ℝ) x,
      ∑ c, E.projectField f x c * g x c = ∑ c, f x c * E.projectField g x c := fun f g x => by
    simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [show E.proj x c' c = E.proj x c c' from
      congrFun (congrFun (E.proj_transpose x) c) c']
    ring
  simp only [fieldMap, hsymm]
  rw [e.integral_coordinateMap_transpose hw hpos hint hG ha hat hb hbt
    (contMDiff_projectField hu) (contMDiff_projectField hv)]
  exact integral_congr_ae (.of_forall fun x => hsymm _ _ x)

/-- **The map of a smoothing operator is smoothing.** -/
theorem isSmoothingMap_fieldMap (hμ : IsSmoothPositiveDensity n μ) (hG : IsSmoothing G)
    (ha : IsTest a) (hat : tsupport a ⊆ e.target) (hb : IsTest b)
    (hbt : tsupport b ⊆ e.target) : IsSmoothingMap μ (e.fieldMap E a b G) := by
  obtain ⟨w, hw, hpos, hint⟩ := e.exists_density hμ
  have := hμ.isLocallyFiniteMeasure
  set K := e.coordinateKernel (N := E.size) a b w G
  have hK : ∀ c c', ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun p : M × M => K p.1 p.2 c c' :=
    e.contMDiff_coordinateKernel hw hpos hG ha hat hb hbt
  refine ⟨fun x y => E.proj x * K x y * E.proj y, fun c c' => ?_,
    ⟨e.carrier a ∪ e.carrier b, (e.isCompact_carrier ha).union (e.isCompact_carrier hb),
      fun x y h => ?_⟩, fun x y => ?_, fun u hu x c => ?_⟩
  · simp only [matrix_mul_mul_apply]
    exact contMDiff_finsetSum fun i _ => (contMDiff_finsetSum fun j _ =>
      ((E.contMDiff_proj c j).comp contMDiff_fst).mul (hK j i)).mul
        ((E.contMDiff_proj i c').comp contMDiff_snd)
  · dsimp only
    rw [show K x y = 0 from e.coordinateKernel_eq_zero
      (h.imp (fun h hx => h (Or.inl hx)) fun h hy => h (Or.inr hy))]
    simp
  · simp only [← mul_assoc, E.proj_mul_proj]
    simp only [mul_assoc, E.proj_mul_proj]
  · have hPu := contMDiff_projectField (E := E) hu
    have hint' : ∀ j, Integrable
        (fun y => E.proj x c j * ∑ i, K x y j i * E.projectField u y i) μ := fun j => by
      refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro
        (e.isCompact_carrier hb) fun y hy => ?_)).const_mul _
      · exact continuous_finsetSum _ fun i _ => (((hK j i).comp
          (contMDiff_const.prodMk contMDiff_id)).continuous).mul
            ((continuous_apply i).comp hPu.continuous)
      · simp [show K x y = 0 from e.coordinateKernel_eq_zero (Or.inr hy)]
    rw [show e.fieldMap E a b G u x c =
      ∑ j, E.proj x c j * e.coordinateMap a b G (E.projectField u) x j from rfl]
    simp only [e.coordinateMap_eq_integral hw hpos hint hG ha hat hb hbt hPu,
      ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => hint' j]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [matrix_mul_mul_apply, FieldBundle.projectField, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul, K]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

end Measure

end CubeChart

end BVTheory
