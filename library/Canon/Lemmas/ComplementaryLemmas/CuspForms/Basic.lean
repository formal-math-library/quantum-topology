/-
Smooth differential forms near a cusp of a modular curve.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Differential forms near a cusp

The quotient of the upper half-plane by the translation `z ↦ z + 1` is the punctured unit disc, with
the coordinate `q = exp (2 π i z)`.  Near a cusp every modular curve looks like this.  The forms on
an open set `W` of the quotient are the invariant forms on its preimage in the upper half-plane.

## Main definitions

* `ComplementaryLemmas.CuspForms.puncturedDisc`: the quotient.
* `ComplementaryLemmas.CuspForms.cover`: the preimage of an open set in the upper half-plane.
* `ComplementaryLemmas.CuspForms.invariantForms`: the invariant forms.
* `ComplementaryLemmas.CuspForms.deRham`: the presheaf of de Rham complexes on the quotient.
-/

noncomputable section

open CategoryTheory Complex Set TopologicalSpace Opposite
open scoped ContDiff

namespace ComplementaryLemmas.CuspForms

/-- The quotient of the upper half-plane by the translation `z ↦ z + 1`, as the punctured unit disc
with the coordinate `q = exp (2 π i z)`. -/
abbrev puncturedDisc : TopCat.{0} := TopCat.of {q : ℂ // q ≠ 0 ∧ ‖q‖ < 1}

/-- The preimage in the upper half-plane of a set in the quotient. -/
def cover (W : Opens puncturedDisc) : Set ℂ :=
  {z | ∃ q ∈ W, (q : ℂ) = exp (2 * Real.pi * I * z)}

theorem isOpen_cover (W : Opens puncturedDisc) : IsOpen (cover W) := by
  have h1 : IsOpen {q : ℂ | q ≠ 0 ∧ ‖q‖ < 1} :=
    isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have h2 : IsOpen ((fun q : {q : ℂ // q ≠ 0 ∧ ‖q‖ < 1} => (q : ℂ)) '' (W : Set puncturedDisc)) :=
    h1.isOpenMap_subtype_val _ W.isOpen
  have h3 : Continuous fun z : ℂ => exp (2 * Real.pi * I * z) := by fun_prop
  exact h2.preimage h3

theorem cover_mono {V W : Opens puncturedDisc} (h : V ≤ W) : cover V ⊆ cover W :=
  fun _ ⟨q, hq, he⟩ => ⟨q, h hq, he⟩

theorem add_one_mem_cover {W : Opens puncturedDisc} {z : ℂ} : z + 1 ∈ cover W ↔ z ∈ cover W := by
  have h : exp (2 * Real.pi * I * (z + 1)) = exp (2 * Real.pi * I * z) := by
    rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  simp only [cover, mem_ofPred_eq, h]

/-- The smooth `i`-forms on an open set `W` of the quotient: those on its preimage in the upper
half-plane that the translation `z ↦ z + 1` keeps.  Outside the preimage they have the value `0`. -/
def invariantForms (W : Opens puncturedDisc) (i : ℕ) :
    Submodule ℂ (ℂ → ℂ [⋀^Fin i]→L[ℝ] ℂ) where
  carrier := {α | (∀ z, α (z + 1) = α z) ∧ ContDiffOn ℝ ∞ α (cover W) ∧ ∀ z ∉ cover W, α z = 0}
  zero_mem' := ⟨fun _ => rfl, contDiffOn_const, fun _ _ => rfl⟩
  add_mem' {α β} hα hβ := ⟨fun z => by simp only [Pi.add_apply, hα.1, hβ.1], hα.2.1.add hβ.2.1,
    fun z hz => by simp only [Pi.add_apply, hα.2.2 z hz, hβ.2.2 z hz, add_zero]⟩
  smul_mem' c α hα := ⟨fun z => by simp only [Pi.smul_apply, hα.1], hα.2.1.const_smul c,
    fun z hz => by
      rw [Pi.smul_apply, hα.2.2 z hz]
      exact smul_zero (A := ℂ [⋀^Fin i]→L[ℝ] ℂ) c⟩

variable {U V W : Opens puncturedDisc} {i : ℕ}

theorem differentiableAt (α : invariantForms W i) {z : ℂ} (hz : z ∈ cover W) :
    DifferentiableAt ℝ α.1 z :=
  (α.2.2.1.contDiffAt ((isOpen_cover W).mem_nhds hz)).differentiableAt (by simp)

theorem extDeriv_add_one (α : invariantForms W i) (z : ℂ) :
    extDeriv α.1 (z + 1) = extDeriv α.1 z := by
  rw [extDeriv, extDeriv, ← fderiv_comp_add_right]
  exact congrArg (fun f => ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ f z))
    (funext α.2.1)

theorem contDiffOn_extDeriv (α : invariantForms W i) : ContDiffOn ℝ ∞ (extDeriv α.1) (cover W) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ ℂ ℂ).contDiff.comp_contDiffOn
    (α.2.2.1.fderiv_of_isOpen (isOpen_cover W) (by simp))

/-- The values of a form on `cover W`, and `0` elsewhere. -/
theorem indicator_mem {α : ℂ → ℂ [⋀^Fin i]→L[ℝ] ℂ} (h1 : ∀ z, α (z + 1) = α z)
    (h2 : ContDiffOn ℝ ∞ α (cover W)) : (cover W).indicator α ∈ invariantForms W i := by
  refine ⟨fun z => ?_, h2.congr fun z hz => indicator_of_mem hz α, fun z hz =>
    indicator_of_notMem hz α⟩
  by_cases hz : z ∈ cover W
  · rw [indicator_of_mem hz, indicator_of_mem (add_one_mem_cover.2 hz), h1]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt add_one_mem_cover.1 hz)]

/-- The exterior derivative. -/
def d (W : Opens puncturedDisc) (i : ℕ) : invariantForms W i →ₗ[ℂ] invariantForms W (i + 1) where
  toFun α := ⟨(cover W).indicator (extDeriv α.1),
    indicator_mem (extDeriv_add_one α) (contDiffOn_extDeriv α)⟩
  map_add' α β := Subtype.ext (funext fun z => by
    by_cases hz : z ∈ cover W
    · simp only [Submodule.coe_add, Pi.add_apply, indicator_of_mem hz]
      exact extDeriv_add (differentiableAt α hz) (differentiableAt β hz)
    · simp only [Submodule.coe_add, Pi.add_apply, indicator_of_notMem hz, add_zero])
  map_smul' c α := Subtype.ext (funext fun z => by
    by_cases hz : z ∈ cover W
    · simp only [SetLike.val_smul, Pi.smul_apply, indicator_of_mem hz, RingHom.id_apply]
      rw [extDeriv, fderiv_const_smul (differentiableAt α hz),
        ContinuousAlternatingMap.alternatizeUncurryFin_smul, extDeriv]
    · simp only [SetLike.val_smul, Pi.smul_apply, indicator_of_notMem hz, RingHom.id_apply]
      exact (smul_zero (A := ℂ [⋀^Fin (i + 1)]→L[ℝ] ℂ) c).symm)

theorem d_apply (α : invariantForms W i) {z : ℂ} (hz : z ∈ cover W) :
    (d W i α).1 z = extDeriv α.1 z :=
  indicator_of_mem hz _

theorem d_d (α : invariantForms W i) : d W (i + 1) (d W i α) = 0 := by
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z ∈ cover W
  · have h : (d W i α).1 =ᶠ[nhds z] extDeriv α.1 := by
      filter_upwards [(isOpen_cover W).mem_nhds hz] with w hw using d_apply α hw
    rw [d_apply _ hz, h.extDeriv_eq]
    exact extDeriv_extDeriv_apply (α.2.2.1.contDiffAt ((isOpen_cover W).mem_nhds hz)) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  · exact (d W (i + 1) (d W i α)).2.2.2 z hz

/-- The restriction of forms to a smaller open set. -/
def restrict (h : V ≤ W) (i : ℕ) : invariantForms W i →ₗ[ℂ] invariantForms V i where
  toFun α := ⟨(cover V).indicator α.1, indicator_mem α.2.1 (α.2.2.1.mono (cover_mono h))⟩
  map_add' α β := Subtype.ext (indicator_add' _ α.1 β.1)
  map_smul' c α := Subtype.ext (indicator_const_smul _ c α.1)

theorem restrict_apply (h : V ≤ W) (α : invariantForms W i) {z : ℂ} (hz : z ∈ cover V) :
    (restrict h i α).1 z = α.1 z :=
  indicator_of_mem hz _

theorem ext_cover {α β : invariantForms W i} (h : ∀ z ∈ cover W, α.1 z = β.1 z) : α = β :=
  Subtype.ext (funext fun z => by
    by_cases hz : z ∈ cover W
    · exact h z hz
    · rw [α.2.2.2 z hz, β.2.2.2 z hz])

theorem d_restrict (h : V ≤ W) (α : invariantForms W i) :
    d V i (restrict h i α) = restrict h (i + 1) (d W i α) := by
  refine ext_cover fun z hz => ?_
  have he : (restrict h i α).1 =ᶠ[nhds z] α.1 := by
    filter_upwards [(isOpen_cover V).mem_nhds hz] with w hw using restrict_apply h α hw
  rw [d_apply _ hz, he.extDeriv_eq, restrict_apply h _ hz, d_apply _ (cover_mono h hz)]

theorem restrict_restrict (h : V ≤ W) (h' : U ≤ V) (α : invariantForms W i) :
    restrict h' i (restrict h i α) = restrict (h'.trans h) i α :=
  ext_cover fun z hz => by
    rw [restrict_apply h' _ hz, restrict_apply h _ (cover_mono h' hz), restrict_apply _ _ hz]

/-- The de Rham complex of an open set. -/
def complex (W : Opens puncturedDisc) : CochainComplex (ModuleCat.{0} ℂ) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of ℂ (invariantForms W i))
    (fun i => ModuleCat.ofHom (d W i)) fun i => by
      ext α : 2
      exact d_d α

/-- The presheaf of de Rham complexes on the quotient. -/
def deRham : puncturedDisc.Presheaf (CochainComplex (ModuleCat.{0} ℂ) ℕ) where
  obj W := complex W.unop
  map f := CochainComplex.ofHom (fun i => ModuleCat.ofHom (restrict f.unop.le i)) fun i => by
    ext α : 2
    simp only [complex, CochainComplex.of_d]
    exact d_restrict f.unop.le α
  map_id W := by
    ext i α : 3
    exact ext_cover fun z hz => restrict_apply le_rfl α hz
  map_comp {A B C} f g := by
    ext i α : 3
    exact (restrict_restrict f.unop.le g.unop.le α).symm

theorem deRham_d (W : Opens puncturedDisc) (i : ℕ) :
    (deRham.obj (op W)).d i (i + 1) = ModuleCat.ofHom (d W i) :=
  CochainComplex.of_d (fun i => ModuleCat.of ℂ (invariantForms W i))
    (fun i => ModuleCat.ofHom (d W i)) i

/-- The exterior derivative of forms of degree `i - 1`, which is `0` for `i = 0`. -/
def dFrom (W : Opens puncturedDisc) : (i : ℕ) → invariantForms W (i - 1) →ₗ[ℂ] invariantForms W i
  | 0 => 0
  | i + 1 => d W i

theorem deRham_dFrom (W : Opens puncturedDisc) (i : ℕ) :
    (deRham.obj (op W)).d (i - 1) i = ModuleCat.ofHom (dFrom W i) := by
  match i with
  | 0 => exact HomologicalComplex.shape _ _ _ (by simp)
  | i + 1 => exact deRham_d W i

end ComplementaryLemmas.CuspForms
