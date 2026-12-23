/-
The two composites of connecting classes in a three by three diagram anticommute.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.Refinements

/-!
# Connecting classes in a three by three diagram

In a commutative diagram in an abelian category with short exact rows and columns, the two
composites in `Ext^2` from the lower right corner to the upper left corner differ by a sign.

## Main results

* `CategoryTheory.ShortComplex.ShortExact.extClass_comp_extClass_eq_neg`: the anticommutation.
-/

noncomputable section

universe w v u

open CategoryTheory Abelian Limits

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- In a diagram with short exact rows `r₁`, `r₂`, `r₃` and short exact columns, the class of the
third column followed by that of the first row is minus the class of the third row followed by
that of the first column. -/
theorem extClass_comp_extClass_eq_neg {r₁ r₂ r₃ : ShortComplex C} (φ : r₁ ⟶ r₂) (ψ : r₂ ⟶ r₃)
    (h₁ : r₁.ShortExact) (h₂ : r₂.ShortExact) (h₃ : r₃.ShortExact)
    (w₁ : φ.τ₁ ≫ ψ.τ₁ = 0) (w₂ : φ.τ₂ ≫ ψ.τ₂ = 0) (w₃ : φ.τ₃ ≫ ψ.τ₃ = 0)
    (c₁ : (ShortComplex.mk φ.τ₁ ψ.τ₁ w₁).ShortExact)
    (c₃ : (ShortComplex.mk φ.τ₃ ψ.τ₃ w₃).ShortExact) :
    c₃.extClass.comp h₁.extClass (rfl : 1 + 1 = 2) =
      -h₃.extClass.comp c₁.extClass (rfl : 1 + 1 = 2) := by
  -- the kernel of the composite of the middle term onto the lower right corner
  let g := r₂.g ≫ ψ.τ₃
  have := h₂.epi_g
  have : Epi ψ.τ₃ := c₃.epi_g
  have hQ : (ShortComplex.mk (kernel.ι g) g (kernel.condition g)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g)
      mono_f := inferInstance
      epi_g := inferInstanceAs (Epi (r₂.g ≫ ψ.τ₃)) }
  -- its maps to the upper right and to the lower left corner
  have : Mono φ.τ₃ := c₃.mono_f
  have := h₃.mono_f
  have := h₁.mono_f
  have := h₂.mono_f
  have hj : kernel.ι g ≫ r₂.g ≫ ψ.τ₃ = 0 := kernel.condition g
  let u : kernel g ⟶ r₁.X₃ := c₃.exact.lift (kernel.ι g ≫ r₂.g)
    (by rw [Category.assoc]; exact hj)
  let v : kernel g ⟶ r₃.X₁ := h₃.exact.lift (kernel.ι g ≫ ψ.τ₂)
    (by rw [Category.assoc, ψ.comm₂₃]; exact hj)
  have hu : u ≫ φ.τ₃ = kernel.ι g ≫ r₂.g := ShortComplex.Exact.lift_f _ _ _
  have hv : v ≫ r₃.f = kernel.ι g ≫ ψ.τ₂ := ShortComplex.Exact.lift_f _ _ _
  have hQu := ShortComplex.ShortExact.extClass_naturality hQ c₃
    { τ₁ := u, τ₂ := r₂.g, τ₃ := 𝟙 _, comm₁₂ := hu, comm₂₃ := (Category.comp_id _).symm }
  have hQv := ShortComplex.ShortExact.extClass_naturality hQ h₃
    { τ₁ := v, τ₂ := ψ.τ₂, τ₃ := 𝟙 _, comm₁₂ := hv,
      comm₂₃ := ψ.comm₂₃.trans (Category.comp_id _).symm }
  dsimp at hQu hQv
  rw [Ext.mk₀_id_comp] at hQu hQv
  -- the sum of the upper middle and the middle left term maps onto the kernel
  let π : r₁.X₂ ⊞ r₂.X₁ ⟶ kernel g := kernel.lift g (biprod.desc φ.τ₂ r₂.f) (by
    apply biprod.hom_ext'
    · simp [g, φ.comm₂₃_assoc, w₃]
    · simp [g, r₂.zero_assoc])
  let ι : r₁.X₁ ⟶ r₁.X₂ ⊞ r₂.X₁ := biprod.lift r₁.f (-φ.τ₁)
  have hπ : π ≫ kernel.ι g = biprod.desc φ.τ₂ r₂.f := kernel.lift_ι _ _ _
  have hιπ : ι ≫ π = 0 := by
    rw [← cancel_mono (kernel.ι g), Category.assoc, hπ, zero_comp, biprod.lift_desc,
      Preadditive.neg_comp, φ.comm₁₂, add_neg_cancel]
  have hP : (ShortComplex.mk ι π hιπ).ShortExact := by
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · rw [ShortComplex.exact_iff_exact_up_to_refinements]
      intro A x (hx : x ≫ π = 0)
      have hx' : (x ≫ biprod.fst) ≫ φ.τ₂ + (x ≫ biprod.snd) ≫ r₂.f = 0 := by
        have h := congrArg (· ≫ kernel.ι g) hx
        simp only [Category.assoc, hπ, zero_comp] at h
        rw [← h, biprod.desc_eq, Preadditive.comp_add, Category.assoc, Category.assoc]
      have h0 : (x ≫ biprod.fst) ≫ r₁.g = 0 := by
        rw [← cancel_mono φ.τ₃, zero_comp, Category.assoc, ← φ.comm₂₃, ← Category.assoc,
          eq_neg_of_add_eq_zero_left hx', Preadditive.neg_comp, Category.assoc, r₂.zero,
          comp_zero, neg_zero]
      obtain ⟨c, hc⟩ : ∃ c, c ≫ r₁.f = x ≫ biprod.fst :=
        ⟨h₁.exact.lift _ h0, ShortComplex.Exact.lift_f _ _ _⟩
      refine ⟨A, 𝟙 A, inferInstance, c, ?_⟩
      apply biprod.hom_ext
      · simp [ι, hc]
      · rw [Category.id_comp, Category.assoc]
        simp only [ι, biprod.lift_snd]
        rw [← cancel_mono r₂.f, eq_neg_of_add_eq_zero_right hx', ← hc]
        simp [φ.comm₁₂]
    · have : ι ≫ biprod.fst = r₁.f := biprod.lift_fst _ _
      have : Mono (ι ≫ biprod.fst) := this ▸ inferInstance
      exact mono_of_mono ι biprod.fst
    · rw [epi_iff_surjective_up_to_refinements]
      intro A x
      have := h₁.epi_g
      obtain ⟨A', p, hp, a, ha⟩ := surjective_up_to_refinements_of_epi r₁.g (x ≫ u)
      have hy : (p ≫ x ≫ kernel.ι g - a ≫ φ.τ₂) ≫ r₂.g = 0 := by
        rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc, ← hu,
          φ.comm₂₃, ← Category.assoc x, ← Category.assoc p, ha, Category.assoc, sub_self]
      refine ⟨A', p, hp, biprod.lift a (h₂.exact.lift _ hy), ?_⟩
      rw [← cancel_mono (kernel.ι g)]
      simp [hπ, biprod.lift_desc, ShortComplex.Exact.lift_f]
  have hPu := ShortComplex.ShortExact.extClass_naturality hP h₁
    { τ₁ := 𝟙 _
      τ₂ := biprod.fst
      τ₃ := u
      comm₁₂ := by simp [ι]
      comm₂₃ := by
        rw [← cancel_mono φ.τ₃]
        simp only [Category.assoc]
        rw [hu, ← Category.assoc π, hπ, ← φ.comm₂₃]
        apply biprod.hom_ext' <;> simp }
  have hPv := ShortComplex.ShortExact.extClass_naturality hP c₁
    { τ₁ := -𝟙 _
      τ₂ := biprod.snd
      τ₃ := v
      comm₁₂ := by simp [ι]
      comm₂₃ := by
        rw [← cancel_mono r₃.f]
        simp only [Category.assoc]
        rw [hv, ← Category.assoc π, hπ]
        apply biprod.hom_ext' <;> simp [ψ.comm₁₂, w₂] }
  dsimp at hPu hPv
  rw [Ext.comp_mk₀_id] at hPu
  rw [Ext.mk₀_neg, Ext.comp_neg, Ext.comp_mk₀_id] at hPv
  rw [← hQu, ← hQv, Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by omega),
    Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by omega), ← hPu, ← hPv, Ext.comp_neg,
    neg_neg]

end CategoryTheory.ShortComplex.ShortExact
