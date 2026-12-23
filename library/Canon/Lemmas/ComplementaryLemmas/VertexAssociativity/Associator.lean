/-
Products and iterates of intertwining operators determine the associator.
-/
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Grading
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Module
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Powers
import Canon.Lemmas.ComplementaryLemmas.VertexAssociativity.Span

/-!
# Products and iterates determine the associator

Let `P` be a fusion product of `M₁` and `M₂`, and `W` one of `P` and `M₃`. A linear map from `W` to
a module `W'` is determined by the sums `∑ w(f((x_(h) y)_(k) z)) (r - s)^(-h-1) s^(-k-1)`. So at
most one map from `(M₁ ⊗ M₂) ⊗ M₃` to `M₁ ⊗ (M₂ ⊗ M₃)` takes iterates of intertwining operators to
their products.

## Main results

* `ComplementaryLemmas.VertexAssociativity.map_mode_mode_eq`: the values on iterates are determined.
* `ComplementaryLemmas.VertexAssociativity.span_mode_mode_eq_top`: the iterates span.
-/

open Set VertexOperator VertexOperatorAlgebra

noncomputable section

namespace ComplementaryLemmas.VertexAssociativity

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : VertexOperatorAlgebra V}
  {M₁ M₂ M₃ P W W' : A.ModuleCat} {I : IntertwiningOperator M₁ M₂ P}
  {J : IntertwiningOperator P M₃ W}

/-- The values on the iterates of vectors with weights are determined. -/
theorem map_mode_mode_eq_zero {f : W.carrier →ₗ[ℂ] W'.carrier} {α β γ : ℂ} {x : M₁.carrier}
    {y : M₂.carrier} {z : M₃.carrier} {w : W'.carrier →ₗ[ℂ] ℂ}
    (hx : x ∈ ((M₁.Y A.conformalVector).stressCoeff 0).eigenspace α)
    (hy : y ∈ ((M₂.Y A.conformalVector).stressCoeff 0).eigenspace β)
    (hz : z ∈ ((M₃.Y A.conformalVector).stressCoeff 0).eigenspace γ)
    (h : ∀ r s : ℝ, s < r → r - s < s →
      HasSum (fun k : ℂ × ℂ => w (f (J.mode k.2 (I.mode k.1 x y) z)) *
        (((r - s : ℝ) : ℂ) ^ (-k.1 - 1) * (s : ℂ) ^ (-k.2 - 1))) 0) (p q : ℂ) :
    w (f (J.mode q (I.mode p x y) z)) = 0 := by
  classical
  obtain ⟨T, hT⟩ := exists_finset_weight W
  obtain ⟨T', hT'⟩ := exists_finset_weight P
  have hc := eq_zero_of_hasSum_cpow_mul_cpow
    (c := fun m p => w (f (J.mode (p - m - 1) (I.mode (-p - 1) x y) z)))
    (T := T.image fun a => a - α - β - γ) (T' := T'.image fun a => a - α - β)
    (fun m p hmp => ?_) (fun s t hs0 hs1 ht0 ht1 => ?_) (-p - q - 2) (-p - 1)
  · rwa [show -p - 1 - (-p - q - 2) - 1 = q by ring, show -(-p - 1) - 1 = p by ring] at hc
  · have h1 := mode_mem_eigenspace I (-p - 1) hx hy
    have h2 := mode_mem_eigenspace J (p - m - 1) h1 hz
    obtain ⟨a, ha, n, hn⟩ := hT _ ((Submodule.ne_bot_iff _).2 ⟨_, h2, fun h => hmp (by simp [h])⟩)
    obtain ⟨a', ha', n', hn'⟩ := hT' _ ((Submodule.ne_bot_iff _).2
      ⟨_, h1, fun h => hmp (by simp [h])⟩)
    exact ⟨⟨_, Finset.mem_image_of_mem _ ha, n, by linear_combination hn⟩,
      _, Finset.mem_image_of_mem _ ha', n', by linear_combination hn'⟩
  · have h1 := h (s + t * s) s (by simp [ht0, hs0]) (by simpa using mul_lt_of_lt_one_left hs0 ht1)
    let e : ℂ × ℂ ≃ ℂ × ℂ :=
      { toFun k := (-k.2 - 1, k.2 - k.1 - 1)
        invFun k := (-k.1 - k.2 - 2, -k.1 - 1)
        left_inv k := Prod.ext (by ring) (by ring)
        right_inv k := Prod.ext (by ring) (by ring) }
    refine (e.hasSum_iff.2 h1).congr_fun fun k => ?_
    have h2 : (s : ℂ) ^ k.1 = (s : ℂ) ^ k.2 * (s : ℂ) ^ (k.1 - k.2) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hs0.ne'), add_sub_cancel]
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [show -(-k.2 - 1) - 1 = k.2 by ring, show -(k.2 - k.1 - 1) - 1 = k.1 - k.2 by ring,
      add_sub_cancel_left, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ht0.le hs0.le, h2]
    ring

/-- The values on iterates are determined. -/
theorem map_mode_mode_eq {f g : W.carrier →ₗ[ℂ] W'.carrier}
    (h : ∀ (x : M₁.carrier) (y : M₂.carrier) (z : M₃.carrier) (w : W'.carrier →ₗ[ℂ] ℂ),
      SeesFinitelyMany w → ∀ r s : ℝ, s < r → r - s < s → ∃ c,
        HasSum (fun k : ℂ × ℂ => w (f (J.mode k.2 (I.mode k.1 x y) z)) *
          (((r - s : ℝ) : ℂ) ^ (-k.1 - 1) * (s : ℂ) ^ (-k.2 - 1))) c ∧
        HasSum (fun k : ℂ × ℂ => w (g (J.mode k.2 (I.mode k.1 x y) z)) *
          (((r - s : ℝ) : ℂ) ^ (-k.1 - 1) * (s : ℂ) ^ (-k.2 - 1))) c)
    (x : M₁.carrier) (y : M₂.carrier) (z : M₃.carrier) (p q : ℂ) :
    f (J.mode q (I.mode p x y) z) = g (J.mode q (I.mode p x y) z) := by
  have hx : x ∈ ⨆ h, ((M₁.Y A.conformalVector).stressCoeff 0).eigenspace h :=
    M₁.iSup_eigenspace ▸ Submodule.mem_top
  have hy : y ∈ ⨆ h, ((M₂.Y A.conformalVector).stressCoeff 0).eigenspace h :=
    M₂.iSup_eigenspace ▸ Submodule.mem_top
  have hz : z ∈ ⨆ h, ((M₃.Y A.conformalVector).stressCoeff 0).eigenspace h :=
    M₃.iSup_eigenspace ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x x' _ _ h h' => simp [h, h']
  | mem α x hx =>
  induction hy using Submodule.iSup_induction' with
  | zero => simp
  | add y y' _ _ h h' => simp [h, h']
  | mem β y hy =>
  induction hz using Submodule.iSup_induction' with
  | zero => simp
  | add z z' _ _ h h' => simp [h, h']
  | mem γ z hz =>
    refine sub_eq_zero.1 (eq_zero_of_forall_weight W' fun η w hw => ?_)
    refine map_mode_mode_eq_zero (f := f - g) hx hy hz (fun r s h1 h2 => ?_) p q
    obtain ⟨c, hf, hg⟩ := h x y z w ((finite_singleton η).subset fun μ ⟨v, hv, h0⟩ =>
      by_contra fun hμ => h0 (hw μ hμ v hv)) r s h1 h2
    refine (sub_self c ▸ hf.sub hg).congr_fun fun k => ?_
    rw [LinearMap.sub_apply, map_sub, sub_mul]

/-- The iterates span. -/
theorem span_mode_mode_eq_top (hI : IsFusionProduct I) (hJ : IsFusionProduct J) :
    Submodule.span ℂ {v | ∃ p q x y z, J.mode q (I.mode p x y) z = v} = ⊤ := by
  rw [eq_top_iff, ← span_mode_eq_top hJ, Submodule.span_le]
  rintro _ ⟨q, v, z, rfl⟩
  have hv : v ∈ Submodule.span ℂ {v | ∃ h x₁ x₂, I.mode h x₁ x₂ = v} :=
    span_mode_eq_top hI ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | zero => simp
  | add v v' _ _ h h' => simpa using Submodule.add_mem _ h h'
  | smul c v _ h => simpa using Submodule.smul_mem _ c h
  | mem v hv =>
    obtain ⟨p, x, y, rfl⟩ := hv
    exact Submodule.subset_span ⟨p, q, x, y, z, rfl⟩

end ComplementaryLemmas.VertexAssociativity
