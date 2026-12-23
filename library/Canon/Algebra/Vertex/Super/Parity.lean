import Canon.Algebra.Vertex.Super.Enveloping
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The parity of the enveloping algebra of a Lie superalgebra

`U(g)` is spanned in each parity by the products of homogeneous elements of `g` of that total
parity, and `decomposeAlgHom` sends an element to its even and odd parts.
-/

noncomputable section

open DirectSum

namespace LieSuperalgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛] (g : LieSuperalgebra 𝓛)

namespace UniversalEnvelopingAlgebra

/-- The part of parity `i` of `U(g)`: the span of the products of homogeneous elements of `g`
whose parities add up to `i`. -/
def grading (i : ZMod 2) : Submodule k g.UniversalEnvelopingAlgebra :=
  Submodule.span k {u | ∃ (n : ℕ) (p : Fin n → ZMod 2) (x : Fin n → L),
    (∀ t, x t ∈ 𝓛 (p t)) ∧ ∑ t, p t = i ∧ u = (List.ofFn fun t => ι g (x t)).prod}

/-- The parts of `U(g)` contain the unit and multiply by adding parities. -/
instance gradedMonoid : SetLike.GradedMonoid (grading g) where
  one_mem := Submodule.subset_span ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0,
    by simp only [Finset.univ_eq_empty, Finset.sum_empty],
    by simp only [List.ofFn_zero, List.prod_nil]⟩
  mul_mem := by
    intro i j u v hu hv
    induction hu using Submodule.span_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    | mem a ha =>
      obtain ⟨n, p, x, hx, rfl, rfl⟩ := ha
      induction hv using Submodule.span_induction with
      | zero => rw [mul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
      | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
      | mem b hb =>
        obtain ⟨m, q, y, hy, rfl, rfl⟩ := hb
        refine Submodule.subset_span ⟨n + m, Fin.append p q, Fin.append x y, fun t => ?_, ?_, ?_⟩
        · induction t using Fin.addCases with
          | left t => simpa only [Fin.append_left] using hx t
          | right t => simpa only [Fin.append_right] using hy t
        · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
        · have hw : (fun t => ι g (Fin.append x y t)) =
              Fin.append (fun t => ι g (x t)) (fun t => ι g (y t)) := by
            funext t
            induction t using Fin.addCases with
            | left t => simp only [Fin.append_left]
            | right t => simp only [Fin.append_right]
          rw [hw, List.ofFn_fin_append, List.prod_append]

/-- The `ℤ/2`-grading of `U(g)` that comes from the tensor algebra, as the algebra map sending an
element to its even and odd parts; on `x ∈ gᵢ` it is `ι x` in the summand `i`.

See more: cdm-vassiliev-book p.471 -/
def decomposeAlgHom : g.UniversalEnvelopingAlgebra →ₐ[k] ⨁ i, grading g i :=
  let f : L →ₗ[k] ⨁ i, grading g i :=
    DirectSum.toModule k (ZMod 2) _ (fun i => DirectSum.lof k (ZMod 2) (fun i => grading g i) i ∘ₗ
      LinearMap.codRestrict (grading g i) (ι g ∘ₗ (𝓛 i).subtype) fun x =>
        Submodule.subset_span ⟨1, fun _ => i, fun _ => x, fun _ => x.2,
          by simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const,
            Finset.card_singleton, one_smul],
          by simp only [LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply,
            List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]⟩) ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝓛).toLinearMap
  have hf : ∀ (i : ZMod 2) (x : L) (hx : x ∈ 𝓛 i), f x = DirectSum.of (fun i => grading g i) i
      ⟨ι g x, Submodule.subset_span ⟨1, fun _ => i, fun _ => x, fun _ => hx,
        by simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const,
          Finset.card_singleton, one_smul],
        by simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
          mul_one]⟩⟩ :=
    fun i x hx => by
      simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝓛 hx]
      rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
      rfl
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k f, by
    rintro _ _ ⟨i, j, x, y, hx, hy⟩
    have hxy := RingQuot.mkAlgHom_rel k (EnvelopingRel.lie_compat (g := g) i j x y hx hy)
    simp only [map_mul, map_add, map_smul] at hxy
    simp only [map_mul, map_add, map_smul, TensorAlgebra.lift_ι_apply, hf i x hx, hf j y hy,
      hf (i + j) _ (g.bracket_mem i j x y hx hy), DirectSum.of_mul_of]
    refine DFinsupp.ext fun l => Subtype.ext ?_
    rw [DirectSum.add_apply, DirectSum.smul_apply, Submodule.coe_add, Submodule.coe_smul,
      DirectSum.coe_of_apply, DirectSum.coe_of_apply, DirectSum.coe_of_apply]
    split_ifs with h1 h2 h2
    · exact hxy
    · exact absurd ((add_comm j i).trans h1) h2
    · exact absurd ((add_comm i j).trans h2) h1
    · simp only [ZeroMemClass.coe_zero, smul_zero, add_zero]⟩

end UniversalEnvelopingAlgebra

end LieSuperalgebra
