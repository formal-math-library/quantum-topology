/-
The tensor product of two seminorms: the cross property and the universal property.
-/
import Canon.Analysis.LocallyConvex.ProjectiveTensorProduct
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# The tensor product of two seminorms

The seminorm `p ⊗ q` of `CompletedProjectiveTensorProduct.tensorSeminorm` is the largest
seminorm on `E ⊗ F` with `(p ⊗ q) (x ⊗ y) ≤ p x * q y`, and over the real or the complex numbers
its value at a pure tensor `x ⊗ y` is `p x * q y`.
-/

namespace CompletedProjectiveTensorProduct

open scoped TensorProduct

variable {𝕜 E F G : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F]
  [Module 𝕜 F] [AddCommGroup G] [Module 𝕜 G]

/-- The value of `p ⊗ q` at a pure tensor `x ⊗ y` is at most `p x * q y`. -/
theorem tensorSeminorm_tmul_le (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) (y : F) :
    tensorSeminorm p q (x ⊗ₜ[𝕜] y) ≤ p x * q y := by
  have h := tensorSeminorm_le_crossSum p q [(x, y)]
  simpa [tensorSum, crossSum] using h

/-- A seminorm on `E ⊗ F` with `s (x ⊗ y) ≤ p x * q y` on the pure tensors is at most the sum
`∑ p xᵢ * q yᵢ` at `∑ xᵢ ⊗ yᵢ`. -/
theorem le_crossSum_of_forall_tmul_le {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    {s : Seminorm 𝕜 (E ⊗[𝕜] F)} (h : ∀ x y, s (x ⊗ₜ[𝕜] y) ≤ p x * q y) (l : List (E × F)) :
    s (tensorSum l) ≤ crossSum p q l := by
  induction l with
  | nil => simp [tensorSum, crossSum]
  | cons a l ih =>
    simp only [tensorSum, crossSum, List.map_cons, List.sum_cons] at ih ⊢
    exact (map_add_le_add s _ _).trans (add_le_add (h a.1 a.2) ih)

/-- The seminorm `p ⊗ q` is the largest seminorm `s` on `E ⊗ F` with `s (x ⊗ y) ≤ p x * q y`
for all `x` and `y`. -/
theorem le_tensorSeminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} {s : Seminorm 𝕜 (E ⊗[𝕜] F)}
    (h : ∀ x y, s (x ⊗ₜ[𝕜] y) ≤ p x * q y) : s ≤ tensorSeminorm p q := fun _ =>
  le_tensorSeminorm_apply p q fun l hl => hl ▸ le_crossSum_of_forall_tmul_le h l

/-- The seminorm `p ⊗ q` is monotone in `p` and in `q`. -/
theorem tensorSeminorm_mono {p p' : Seminorm 𝕜 E} {q q' : Seminorm 𝕜 F} (hp : p ≤ p')
    (hq : q ≤ q') : tensorSeminorm p q ≤ tensorSeminorm p' q' :=
  le_tensorSeminorm fun x y => (tensorSeminorm_tmul_le p q x y).trans
    (mul_le_mul (hp x) (hq y) (apply_nonneg q y) (apply_nonneg p' x))

/-- A bilinear map `B` with `r (B x y) ≤ p x * q y` induces a linear map on `E ⊗ F` that the
seminorm `p ⊗ q` bounds. -/
theorem comp_lift_le_tensorSeminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} {r : Seminorm 𝕜 G}
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (h : ∀ x y, r (B x y) ≤ p x * q y) :
    r.comp (TensorProduct.lift B) ≤ tensorSeminorm p q :=
  le_tensorSeminorm fun x y => by simpa using h x y

/-- The tensor product of the norm of `𝕜` with a seminorm `q` on `F` is the seminorm `q`, under
the identification of `𝕜 ⊗ F` with `F`. -/
theorem normSeminorm_tensorSeminorm (q : Seminorm 𝕜 F) (u : 𝕜 ⊗[𝕜] F) :
    tensorSeminorm (normSeminorm 𝕜 𝕜) q u = q (TensorProduct.lid 𝕜 F u) := by
  refine le_antisymm ?_ ?_
  · have hu : u = (1 : 𝕜) ⊗ₜ[𝕜] TensorProduct.lid 𝕜 F u := by
      rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]
    calc tensorSeminorm (normSeminorm 𝕜 𝕜) q u
        = tensorSeminorm (normSeminorm 𝕜 𝕜) q ((1 : 𝕜) ⊗ₜ[𝕜] TensorProduct.lid 𝕜 F u) := by
          rw [← hu]
      _ ≤ normSeminorm 𝕜 𝕜 1 * q (TensorProduct.lid 𝕜 F u) := tensorSeminorm_tmul_le _ _ _ _
      _ = q (TensorProduct.lid 𝕜 F u) := by simp
  · have h : q.comp (TensorProduct.lid 𝕜 F : 𝕜 ⊗[𝕜] F →ₗ[𝕜] F) ≤
        tensorSeminorm (normSeminorm 𝕜 𝕜) q :=
      le_tensorSeminorm fun c y => by simp [map_smul_eq_mul]
    exact h u

/-- The tensor product of a seminorm `p` on `E` with the norm of `𝕜` is the seminorm `p`, under
the identification of `E ⊗ 𝕜` with `E`. -/
theorem tensorSeminorm_normSeminorm (p : Seminorm 𝕜 E) (u : E ⊗[𝕜] 𝕜) :
    tensorSeminorm p (normSeminorm 𝕜 𝕜) u = p (TensorProduct.rid 𝕜 E u) := by
  refine le_antisymm ?_ ?_
  · have hu : u = TensorProduct.rid 𝕜 E u ⊗ₜ[𝕜] (1 : 𝕜) := by
      rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
    calc tensorSeminorm p (normSeminorm 𝕜 𝕜) u
        = tensorSeminorm p (normSeminorm 𝕜 𝕜) (TensorProduct.rid 𝕜 E u ⊗ₜ[𝕜] (1 : 𝕜)) := by
          rw [← hu]
      _ ≤ p (TensorProduct.rid 𝕜 E u) * normSeminorm 𝕜 𝕜 1 := tensorSeminorm_tmul_le _ _ _ _
      _ = p (TensorProduct.rid 𝕜 E u) := by simp
  · have h : p.comp (TensorProduct.rid 𝕜 E : E ⊗[𝕜] 𝕜 →ₗ[𝕜] E) ≤
        tensorSeminorm p (normSeminorm 𝕜 𝕜) :=
      le_tensorSeminorm fun x c => by simp [map_smul_eq_mul, mul_comm]
    exact h u

/-- The tensor product of seminorms is compatible with the exchange of the two factors. -/
theorem tensorSeminorm_comm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : E ⊗[𝕜] F) :
    tensorSeminorm q p (TensorProduct.comm 𝕜 E F u) = tensorSeminorm p q u := by
  refine le_antisymm ?_ ?_
  · have h : (tensorSeminorm q p).comp (TensorProduct.comm 𝕜 E F : E ⊗[𝕜] F →ₗ[𝕜] F ⊗[𝕜] E) ≤
        tensorSeminorm p q :=
      le_tensorSeminorm fun x y => by
        simpa [mul_comm] using tensorSeminorm_tmul_le q p y x
    exact h u
  · have h : (tensorSeminorm p q).comp
        ((TensorProduct.comm 𝕜 E F).symm : F ⊗[𝕜] E →ₗ[𝕜] E ⊗[𝕜] F) ≤ tensorSeminorm q p :=
      le_tensorSeminorm fun y x => by
        simpa [mul_comm] using tensorSeminorm_tmul_le p q x y
    simpa using h (TensorProduct.comm 𝕜 E F u)

section Map

variable {E' F' : Type*} [AddCommGroup E'] [Module 𝕜 E'] [AddCommGroup F'] [Module 𝕜 F']

/-- The sum of the image of an expression under two linear maps `f` and `g`, for the seminorms
`p` and `q`, is the sum of the expression for the seminorms `p ∘ f` and `q ∘ g`. -/
theorem crossSum_map (p : Seminorm 𝕜 E') (q : Seminorm 𝕜 F') (f : E →ₗ[𝕜] E')
    (g : F →ₗ[𝕜] F') (l : List (E × F)) :
    crossSum p q (l.map fun z => (f z.1, g z.2)) = crossSum (p.comp f) (q.comp g) l := by
  simp [crossSum, List.map_map, Function.comp_def]

/-- The tensor product `f ⊗ g` of two linear maps does not increase the tensor products of
seminorms: `(p ⊗ q) ((f ⊗ g) u) ≤ ((p ∘ f) ⊗ (q ∘ g)) u`. -/
theorem tensorSeminorm_map_le (p : Seminorm 𝕜 E') (q : Seminorm 𝕜 F') (f : E →ₗ[𝕜] E')
    (g : F →ₗ[𝕜] F') (u : E ⊗[𝕜] F) :
    tensorSeminorm p q (TensorProduct.map f g u) ≤
      tensorSeminorm (p.comp f) (q.comp g) u := by
  refine le_tensorSeminorm_apply _ _ fun l hl => ?_
  subst hl
  have h1 : TensorProduct.map f g (tensorSum l) = tensorSum (l.map fun z => (f z.1, g z.2)) := by
    simp [tensorSum, map_list_sum, List.map_map, Function.comp_def]
  rw [h1, ← crossSum_map]
  exact tensorSeminorm_le_crossSum p q _

end Map

end CompletedProjectiveTensorProduct

section RCLike

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

open scoped TensorProduct

/-- Hahn–Banach for one vector: a linear functional below a seminorm `p` whose value at `x` is
`p x`. -/
theorem Seminorm.exists_dual_apply_eq (p : Seminorm 𝕜 E) (x : E) :
    ∃ φ : Module.Dual 𝕜 E, φ x = (p x : 𝕜) ∧ ∀ z, ‖φ z‖ ≤ p z := by
  by_cases hx : p x = 0
  · exact ⟨0, by simp [hx], fun z => by simp⟩
  have hx0 : x ≠ 0 := fun h => hx (by simp [h])
  let f : Module.Dual 𝕜 (𝕜 ∙ x) :=
    (LinearMap.toSpanSingleton 𝕜 𝕜 (p x : 𝕜)) ∘ₗ
      (LinearEquiv.toSpanNonzeroSingleton 𝕜 E x hx0).symm.toLinearMap
  have hf : ∀ z : (𝕜 ∙ x), ‖f z‖ ≤ p z := by
    intro z
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.2
    have hz : z = LinearEquiv.toSpanNonzeroSingleton 𝕜 E x hx0 c := Subtype.ext hc.symm
    rw [hz]
    simp only [f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, LinearMap.toSpanSingleton_apply]
    rw [LinearEquiv.toSpanNonzeroSingleton_apply]
    simp [map_smul_eq_mul, abs_of_nonneg (apply_nonneg p x)]
  obtain ⟨g, hg, hle⟩ := Module.Dual.exists_extension_of_le_seminorm (𝕜 ∙ x) f (p := p) hf
  have hfx : f ⟨x, Submodule.mem_span_singleton_self x⟩ = (p x : 𝕜) := by
    have h1 : (LinearEquiv.toSpanNonzeroSingleton 𝕜 E x hx0).symm
        ⟨x, Submodule.mem_span_singleton_self x⟩ = 1 := LinearEquiv.coord_self 𝕜 E x hx0
    simp [f, h1]
  exact ⟨g, (hg ⟨x, Submodule.mem_span_singleton_self x⟩).trans hfx, hle⟩

/-- Over the real or the complex numbers the seminorm `p ⊗ q` is a cross seminorm: its value
at a pure tensor `x ⊗ y` is `p x * q y`. -/
theorem CompletedProjectiveTensorProduct.tensorSeminorm_tmul (p : Seminorm 𝕜 E)
    (q : Seminorm 𝕜 F) (x : E) (y : F) : tensorSeminorm p q (x ⊗ₜ[𝕜] y) = p x * q y := by
  refine le_antisymm (tensorSeminorm_tmul_le p q x y) ?_
  obtain ⟨φ, hφx, hφ⟩ := p.exists_dual_apply_eq x
  obtain ⟨ψ, hψy, hψ⟩ := q.exists_dual_apply_eq y
  have h : (normSeminorm 𝕜 𝕜).comp (TensorProduct.lift (φ.smulRight ψ : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜)) ≤
      tensorSeminorm p q :=
    comp_lift_le_tensorSeminorm _ fun x' y' => by
      simpa [mul_comm] using
        mul_le_mul (hφ x') (hψ y') (norm_nonneg _) (apply_nonneg p x')
  have h' := h (x ⊗ₜ[𝕜] y)
  simpa [hφx, hψy, abs_of_nonneg (apply_nonneg p x), abs_of_nonneg (apply_nonneg q y),
    mul_comm] using h'

end RCLike
