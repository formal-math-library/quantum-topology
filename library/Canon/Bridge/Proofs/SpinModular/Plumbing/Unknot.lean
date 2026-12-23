import Canon.Bridge.Proofs.SpinModular.Plumbing.ZeroFramed
import Canon.Knot.Standard
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.VertexDrawing
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.SplitUnknot

/-!
# The value of a coloured unknot

The empty graph has the value one, and the unknot with framing number zero has the dimension of its
colour as value.

## Main results

* `Canon.RibbonValue.value_emptyGraph`
* `Canon.RibbonValue.zeroFramedValue_of_isotopicB_unknot`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Metric
open scoped Manifold ContDiff

namespace Canon.RibbonValue

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

/-- **The empty graph has the value one.** -/
theorem value_emptyGraph [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)] :
    value k (emptyGraph C) = 1 := by
  have h : Skein.RibbonPicture.ofGraph (emptyGraph C).1 = (∅, ∅) := by
    refine Prod.ext (eq_empty_of_forall_notMem ?_) (eq_empty_of_forall_notMem ?_)
    · rintro _ ⟨e | e, -⟩ <;> exact e.elim0
    · rintro _ ⟨e, -⟩
      exact e.elim0
  refine (value_eq_of_isDrawing (.refl _) (h ▸ Skein.ProbeLayout.isDrawing_empty)).trans ?_
  exact (congrArg (endScalar k (X := 𝟙_ C)) (SlicedTangle.eval_id _ _ [])).trans
    (endScalar_id (X := 𝟙_ C))

variable [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

/-- **The unknot.** -/
theorem zeroFramedValue_of_isotopicB_unknot {K : Knot.Link (𝓡 3) E3 1}
    (h : K.IsotopicB Knot.unknot) (c : Fin 1 → C) [∀ i, HasScalarEnd_o k (c i)] :
    zeroFramedValue K k c = qdim k (c 0) := by
  rw [zeroFramedValue_eq_of_isotopicB h]
  set F := zeroFramed Knot.unknot
  let d : ℂ →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, z.im, 0]
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun r z => by ext i; fin_cases i <;> simp }
  have hinj : Injective d := fun z w e => by
    have h0 := congrArg (fun x : E3 => x 0) e
    have h1 := congrArg (fun x : E3 => x 1) e
    exact Complex.ext h0 h1
  have him : SurgeryExamples.emptyLink.toLink.image = ∅ :=
    iUnion_eq_empty.2 fun i => i.elim0
  have h1 := HandleCalculus.value_withLoops_split (k := k) (emptyGraph C)
    SurgeryExamples.emptyLink.toLink (by rw [image_emptyGraph]; exact empty_subset _) F rfl
    (framingNumber_zeroFramed _) (d := d) d.contDiff
    (fun z _ => by rw [d.fderiv]; exact hinj) hinj.injOn (fun i => ?_)
    (fun z _ => by rw [him]; exact notMem_empty _) (c 0) (disjoint_emptyGraph _)
  · rw [value_emptyGraph, mul_one] at h1
    refine Eq.trans (congrArg (colouredValue k F) (funext fun i => ?_)) h1
    exact congrArg c (Subsingleton.elim (α := Fin 1) i 0)
  · have hexp : ∀ θ : ℝ, Complex.exp (θ * Complex.I) = ⟨Real.cos θ, Real.sin θ⟩ := fun θ =>
      Complex.ext (Complex.exp_ofReal_mul_I_re θ) (Complex.exp_ofReal_mul_I_im θ)
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩, ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm, ← hexp, Complex.norm_exp_ofReal_mul_I]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z.arg / (2 * Real.pi), ?_⟩
      have h2 := Complex.norm_mul_exp_arg_mul_I z
      rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul, hexp] at h2
      show Knot.unknotCurve (2 * Real.pi * (z.arg / (2 * Real.pi))) = _
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact congrArg d h2

end Canon.RibbonValue

end
