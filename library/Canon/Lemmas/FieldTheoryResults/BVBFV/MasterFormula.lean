/-
The operator of the modified quantum master equation, from its two parts.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.PointOperator
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TimeFamily.Master
import Canon.FieldTheoryResults.BVBFV.QuantumTheory

/-!
# The two parts of the operator of the master equation

The functionals of residual and boundary fields are a tensor product, on which `ħ² Δ` acts on the
one factor and `Ω` on the other, in every dimension.

## Main results

* `FurtherTheorems.BVBFVGluing.boundaryOperator_eq_extendToResidual`: `Ω` acts on the boundary fields.
* `FieldTheoryResults.BVBFV.ResidualSpace.master_eq`: `ħ² Δ + Ω` is `ħ² 1 ⊗ Δ + Ω ⊗ 1`.
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

section

variable {W : GradedSpace.{0}} {R : Type*} [CommRing R]

/-- A collapse to constants is a sum of collapses at the single points. -/
theorem constantCollapse_eq_sum {Y : Type*} [Fintype Y] (C : List W.Point → Y → R)
    (φ : Y → W.Point → W.Point) (f : List W.Point → R) (l : List W.Point) :
    constantCollapse C φ f l =
      ∑ y, collapseField (fun S => [(C S y, [])]) (fun m => f (m.map (φ y))) l := by
  simp only [constantCollapse, collapseField, splitSum_finset_sum]
  exact splitSum_congr fun S T _ => by simp [listKernelValue]

/-- A formal functional on variables to which a linear map is applied is one. -/
theorem mem_formalFunctionals_map [Algebra ℝ R] {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) {φ : W.Point → W.Point} (h : ∀ i, ∃ A : W.space i → W.space i,
      (∀ v v', A (v + v') = A v + A v') ∧ (∀ (c : ℝ) v, A (c • v) = c • A v) ∧
        ∀ v, φ ⟨i, v⟩ = ⟨i, A v⟩) : (fun m => f (m.map φ)) ∈ formalFunctionals W R := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x x' => ?_⟩
  · obtain ⟨A, h₁, -, h₃⟩ := h i
    simp only [List.map_append, List.map_cons, h₃, h₁]
    exact hf.1 _ _ _ _ _
  · obtain ⟨A, -, h₂, h₃⟩ := h i
    simp only [List.map_append, List.map_cons, h₃, h₂]
    exact hf.2.1 _ _ _ _ _
  · have e (x : W.Point) : W.degree (φ x).1 = W.degree x.1 := by
      obtain ⟨A, -, -, hA⟩ := h x.1
      rw [show φ x = ⟨x.1, A x.2⟩ from hA x.2]
    simp only [List.map_append, List.map_cons]
    rw [hf.2.2, e, e]

end

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A formal functional on fields taken off a point is one. -/
theorem mem_formalFunctionals_map_offPoint (hn : n = 0)
    {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) (y : N) :
    (fun m => f (m.map (offPoint G y))) ∈ formalFunctionals (G.variables ι) StateRing := by
  classical
  have hc (s : Set N) (q : ℕ) (α : sideForms n N s q) :
      (fun z => if z = y then 0 else α.1 z) ∈ sideForms n N s q :=
    ⟨isSmoothForm_of_dim_zero hn _, fun z hz => by
      show (if z = y then 0 else α.1 z) = 0
      rw [α.2.2 z hz, ite_self]⟩
  refine mem_formalFunctionals_map hf fun i => ?_
  obtain r | c := i
  · exact ⟨id, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · refine ⟨fun α => ⟨_, hc _ _ α⟩, fun α β => Subtype.ext (funext fun z => ?_),
      fun a α => Subtype.ext (funext fun z => ?_),
        fun α => congrArg (Sigma.mk (Sum.inr c)) (dif_pos (hc _ _ α))⟩
    · show (if z = y then 0 else α.1 z + β.1 z) =
        (if z = y then 0 else α.1 z) + if z = y then 0 else β.1 z
      split_ifs <;> simp
    · show (if z = y then 0 else a • α.1 z) = a • if z = y then 0 else α.1 z
      split_ifs <;> simp

variable [T2Space N] [CompactSpace N] [Fintype ι] (V : Interaction n M ι)
  (oN : Manifold.Orientation (𝓡 n) N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **`Ω` on formal functionals is the extension of the boundary operator**, in every dimension. -/
theorem boundaryOperator_eq_extendToResidual (hA : IsClopen G.aPart)
    {f : List (G.variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing) :
    boundaryOperator V G oN f =
      extendToResidual G G.eta (boundaryOperator V (G.boundaryData G.eta) oN) f := by
  funext l
  by_cases hn : n = 0
  swap
  · exact boundaryOperator_eq_extend G hA V oN hn hf l
  have := finite_of_dim_zero (N := N) hn
  have := Fintype.ofFinite N
  show _ = (boundarySortingSign G.eta l : StateRing) *
    boundaryOperator V (G.boundaryData G.eta) oN (f ∘ withResidualTail G.eta l)
      (l.filterMap (boundaryPart? G G.eta))
  refine PowerSeries.ext fun j => ?_
  have hf' : f ∘ withResidualTail G.eta l ∈
      formalFunctionals ((G.boundaryData G.eta).variables ι) StateRing :=
    mem_formalFunctionals_inclusion_append G hf _
  rw [agreeUpTo_boundaryOperator_of_dim_zero V oN hn (killsZeros_of_mem_formalFunctionals hf) j l j
      le_rfl, AgreeUpTo.mul_left (agreeUpTo_boundaryOperator_of_dim_zero (G := G.boundaryData G.eta)
        V oN hn (killsZeros_of_mem_formalFunctionals hf') j _) _ j le_rfl]
  rw [pointOperator_apply, pointOperator_apply, mul_add]
  have h₁ : collapseField (wordKernel V G oN j) f l = (boundarySortingSign G.eta l : StateRing) *
      collapseField (wordKernel V (G.boundaryData G.eta) oN j) (f ∘ withResidualTail G.eta l)
        (l.filterMap (boundaryPart? G G.eta)) := by
    rw [← collapseField_liftKernel_eq _ hf]
    refine splitSum_congr fun S T _ => ?_
    by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
    · rw [wordKernel, operatorKernel_eq_nil_of_mem V G oN j hS, liftKernel_eq_nil_of_mem _ hS]
      rfl
    obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
    rw [listKernelValue_wordKernel_inclusion, listKernelValue_liftKernel]
  have h₂ : constantCollapse (pointConstant V G oN j) (offPoint G) f l =
      (boundarySortingSign G.eta l : StateRing) *
        constantCollapse (pointConstant V (G.boundaryData G.eta) oN j) (offPoint _)
          (f ∘ withResidualTail G.eta l) (l.filterMap (boundaryPart? G G.eta)) := by
    rw [constantCollapse_eq_sum, constantCollapse_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : (fun m => (f ∘ withResidualTail G.eta l) (m.map (offPoint (G.boundaryData G.eta) y))) =
        (fun m => f (m.map (offPoint G y))) ∘ withResidualTail G.eta l := by
      funext m
      refine congrArg f ?_
      rw [withResidualTail, withResidualTail, List.map_append, List.map_map, List.map_map]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => ?_)
        (((List.map_congr_left fun x hx => ?_).trans (List.map_id _)).symm)
      · obtain ⟨⟨_, _, r⟩ | c, v⟩ := x
        · exact (r : Empty).elim
        · rfl
      · obtain ⟨r | c, v⟩ := x
        · rfl
        · simp [boundaryPart?] at hx
    rw [e, ← collapseField_liftKernel_eq _ (mem_formalFunctionals_map_offPoint hn hf y)]
    refine splitSum_congr fun S T _ => ?_
    beta_reduce
    by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
    · rw [pointConstant_eq_zero_of_residual hS, liftKernel_eq_nil_of_mem _ hS]
      simp [listKernelValue]
    obtain ⟨S', rfl⟩ := exists_map_boundaryInclusion G S fun x hx hb => hS ⟨x, hx, hb⟩
    rw [listKernelValue_liftKernel, pointConstant_inclusion]
    rfl
  exact congrArg _ (congrArg₂ (· + ·) h₁ h₂)

end FurtherTheorems.BVBFVGluing

namespace FieldTheoryResults.BVBFV

/-- **The operator of the modified quantum master equation is `ħ² 1 ⊗ Δ + Ω ⊗ 1`**: the Laplacian
acts on the residual fields and `Ω` on the boundary fields alone. -/
theorem ResidualSpace.master_eq {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι]
    [DecidableEq ι] (V : Interaction n P.M ι) (W : ResidualSpace P)
    {F : List (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → StateRing}
    (hF : F ∈ formalFunctionals (compositeSpace n P.N ι W.Res P.aPart W.deg) StateRing) :
    W.master V F = constantCoefficient 1 2 • residualLaplacian W.gaugeData F +
      extendToResidual W.gaugeData W.propagator (W.omega V) F :=
  congrArg (_ + ·) (FurtherTheorems.BVBFVGluing.boundaryOperator_eq_extendToResidual
    (G := W.gaugeData) V P.boundaryOrientation P.isClopen_aPart hF)

end FieldTheoryResults.BVBFV

end
