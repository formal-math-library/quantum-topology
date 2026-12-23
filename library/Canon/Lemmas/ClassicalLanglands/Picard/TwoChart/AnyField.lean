import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineMap
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# Two charts of a curve over any field

A smooth projective connected curve over a field is covered by the regular loci of a non-constant
rational function `t` and of its inverse.  Both are affine, and their functions are finite over the
polynomials in the coordinate.

## Main results

* `ClassicalLanglands.AnyField.exists_twoChartCover_mem_range_iff`: the cover of a function.
* `AlgebraicGeometry.DetCohomology.nonempty_twoChartCover`: every curve has such a cover.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace ClassicalLanglands.AnyField

section Integral

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]

/-- The regular locus of a rational function is open. -/
theorem exists_opens_mem_range_iff (z : X.functionField) : ∃ U : X.Opens, ∀ x,
    x ∈ U ↔ z ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  refine ⟨⟨{x | z ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range},
    isOpen_iff_forall_mem_open.2 fun x ⟨a, ha⟩ => ?_⟩, fun _ => .rfl⟩
  obtain ⟨V, hV, s, rfl⟩ := X.presheaf.exists_germ_eq a
  refine ⟨V, fun y hy => ⟨X.presheaf.germ V y hy s, ?_⟩, V.2, hV⟩
  rw [← ha]
  exact (X.presheaf.germ_stalkSpecializes_apply hy (genericPoint_specializes y) s).trans
    (X.presheaf.germ_stalkSpecializes_apply hV (genericPoint_specializes x) s).symm

/-- A function is invertible at the points of its domain where its inverse is regular. -/
theorem mem_basicOpen_iff_inv_mem_range {U : X.Opens} [Nonempty U] {s : Γ(X, U)}
    {z : X.functionField} (hs : X.germToFunctionField U s = z) (hz : z ≠ 0) (x : X) :
    x ∈ X.basicOpen s ↔
      x ∈ U ∧ z⁻¹ ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  have h (hx : x ∈ U) : algebraMap _ X.functionField (X.presheaf.germ U x hx s) = z :=
    (X.presheaf.germ_stalkSpecializes_apply hx (genericPoint_specializes x) s).trans hs
  refine ⟨fun hx' => ?_, fun ⟨hx, b, hb⟩ => ?_⟩
  · have hx := X.basicOpen_le s hx'
    obtain ⟨u, hu⟩ := (Scheme.mem_basicOpen X s x hx).1 hx'
    exact ⟨hx, ↑u⁻¹, by rw [map_units_inv, hu, h hx]⟩
  · refine (Scheme.mem_basicOpen X s x hx).2 (.of_mul_eq_one b
      (IsFractionRing.injective (X.presheaf.stalk x) X.functionField ?_))
    rw [map_mul, hb, map_one, h hx, mul_inv_cancel₀ hz]

end Integral

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The regular loci of a non-constant rational function on a complete curve and of its inverse are
a cover by two affine charts with inverse coordinates. -/
theorem exists_twoChartCover_mem_range_iff [SmoothOfRelativeDimension 1 f] [IsProper f]
    [AlgebraicGeometry.IsIntegral X] {t : X.functionField}
    (ht : letI := AlgebraicSet.functionFieldAlgebra f; Transcendental k t) :
    ∃ C : TwoChartCover f,
      (∀ x, x ∈ C.U₀ ↔ t ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) ∧
      ∀ x, x ∈ C.U₁ ↔ t⁻¹ ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  let _ := AlgebraicSet.functionFieldAlgebra f
  have ht' : Transcendental k t⁻¹ := fun h => ht (inv_inv t ▸ h.inv)
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨U₀, hU₀⟩ := exists_opens_mem_range_iff t
  obtain ⟨U₁, hU₁⟩ := exists_opens_mem_range_iff t⁻¹
  have hgen : genericPoint X ∈ U₀ ∧ genericPoint X ∈ U₁ :=
    ⟨(hU₀ _).2 (mem_range_algebraMap_stalk_genericPoint rfl t),
      (hU₁ _).2 (mem_range_algebraMap_stalk_genericPoint rfl t⁻¹)⟩
  have : Nonempty U₀ := ⟨⟨_, hgen.1⟩⟩
  have : Nonempty U₁ := ⟨⟨_, hgen.2⟩⟩
  have : Nonempty ↑(U₀ ⊓ U₁) := ⟨⟨_, hgen⟩⟩
  have : Nonempty ↑(U₁ ⊓ U₀) := ⟨⟨_, hgen.symm⟩⟩
  obtain ⟨s₀, hs₀⟩ := exists_germToFunctionField_eq t fun x hx => (hU₀ x).1 hx
  obtain ⟨s₁, hs₁⟩ := exists_germToFunctionField_eq t⁻¹ fun x hx => (hU₁ x).1 hx
  have hcov : U₀ ⊔ U₁ = ⊤ := top_unique fun x _ => by
    have := isPrincipalIdealRing_stalk f x
    exact Opens.mem_sup.2 ((ValuationRing.isInteger_or_isInteger (X.presheaf.stalk x) t).imp
      (hU₀ x).2 (hU₁ x).2)
  have hb₀ : X.basicOpen s₀ = U₀ ⊓ U₁ := Opens.ext (Set.ext fun x =>
    (mem_basicOpen_iff_inv_mem_range hs₀ ht0 x).trans (and_congr_right' (hU₁ x).symm))
  have hb₁ : X.basicOpen s₁ = U₀ ⊓ U₁ := Opens.ext (Set.ext fun x =>
    (mem_basicOpen_iff_inv_mem_range hs₁ (inv_ne_zero ht0) x).trans
      (and_comm.trans (and_congr_left' ((inv_inv t).symm ▸ (hU₀ x).symm))))
  have hmul {U V : X.Opens} [Nonempty U] [Nonempty V] [Nonempty ↑(U ⊓ V)] (a : Γ(X, U))
      (b : Γ(X, V)) (h : X.germToFunctionField U a * X.germToFunctionField V b = 1) :
      X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a *
        X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b = 1 := by
    refine X.germToFunctionField_injective (U ⊓ V) ?_
    rw [map_mul, map_one, ← h]
    exact congrArg₂ (· * ·) (X.presheaf.germ_res_apply _ _ _ a) (X.presheaf.germ_res_apply _ _ _ b)
  have hmul₀ := hmul s₀ s₁ (by rw [hs₀, hs₁, mul_inv_cancel₀ ht0])
  have htr₀ := transcendental_of_germToFunctionField f s₀ (hs₀ ▸ ht)
  have htr₁ := transcendental_of_germToFunctionField f s₁ (hs₁ ▸ ht')
  have h₀ := isAffineOpen_and_finite_aeval f htr₀ hcov (hb₁.trans_le inf_le_left) hmul₀
  have h₁ := isAffineOpen_and_finite_aeval f htr₁ ((sup_comm _ _).trans hcov)
    (hb₀.trans_le inf_le_right) (hmul s₁ s₀ (by rw [hs₀, hs₁, inv_mul_cancel₀ ht0]))
  exact ⟨⟨U₀, U₁, h₀.1, h₁.1, hcov, ‹_›, s₀, s₁, hb₀, hb₁, hmul₀, h₀.2, h₁.2, htr₀, htr₁⟩, hU₀,
    hU₁⟩

/-- A smooth curve has a non-constant rational function. -/
theorem exists_transcendental_functionField [SmoothOfRelativeDimension 1 f]
    [AlgebraicGeometry.IsIntegral X] :
    letI := AlgebraicSet.functionFieldAlgebra f
    ∃ t : X.functionField, Transcendental k t := by
  let _ := AlgebraicSet.functionFieldAlgebra f
  obtain ⟨V, -, hx, hsm⟩ := exists_standardSmooth_chart f (genericPoint X)
  let _ := (constants f V).toAlgebra
  have : Nonempty V := ⟨⟨_, hx⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : Γ(X, V), Transcendental k s := by
    by_contra! h
    have : Algebra.IsAlgebraic k Γ(X, V) := ⟨fun s => not_not.1 (h s)⟩
    have h₁ := ComplementaryLemmas.SmoothSchemeDimension.ringKrullDim_eq k 1 (A := Γ(X, V))
    rw [ringKrullDim_eq_zero_of_isField (isField_of_isIntegral_of_isField' (Field.toIsField k))]
      at h₁
    exact zero_ne_one h₁
  let g : Γ(X, V) →ₐ[k] X.functionField :=
    { (X.germToFunctionField V).hom with commutes' := germToFunctionField_constants f V }
  exact ⟨g s, fun h => hs ((isAlgebraic_algHom_iff g (X.germToFunctionField_injective V)).1 h)⟩

/-- **A smooth projective curve over any field is covered by two affine charts** with inverse
coordinates. -/
theorem _root_.AlgebraicGeometry.DetCohomology.nonempty_twoChartCover [IsSmoothProjectiveCurve f] :
    Nonempty (TwoChartCover f) := by
  have := CurveBridge.isIntegral f
  obtain ⟨t, ht⟩ := exists_transcendental_functionField f
  obtain ⟨C, -⟩ := exists_twoChartCover_mem_range_iff f ht
  exact ⟨C⟩

end ClassicalLanglands.AnyField
