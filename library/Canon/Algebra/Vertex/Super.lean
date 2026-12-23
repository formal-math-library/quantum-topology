import Canon.Algebra.Vertex.Super.Parity
import Canon.CategoryTheory.Monoidal.Symmetric.LieObject
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic


noncomputable section

open DirectSum

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

class Superalgebra (𝒜 : ZMod 2 → Submodule R A) : Type _
    extends SetLike.GradedMul 𝒜, DirectSum.Decomposition 𝒜 where
  smul_mul : ∀ (r : R) (x y : A), (r • x) * y = r • (x * y)
  mul_smul : ∀ (r : R) (x y : A), x * (r • y) = r • (x * y)

instance GradedAlgebra.toSuperalgebra {B : Type*} [Ring B] [Algebra R B]
    (ℬ : ZMod 2 → Submodule R B) [GradedAlgebra ℬ] : Superalgebra ℬ :=
  { ‹GradedAlgebra ℬ› with smul_mul := smul_mul_assoc, mul_smul := mul_smul_comm }

namespace Superalgebra

variable (𝒜 : ZMod 2 → Submodule R A) [Superalgebra 𝒜]

def supercommutator : A →ₗ[R] A →ₗ[R] A :=
  let odd : A →ₗ[R] A := (𝒜 1).subtype ∘ₗ DirectSum.component R (ZMod 2) (fun i => 𝒜 i) 1 ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  LinearMap.mul R A - (LinearMap.mul R A).flip + 2 • (LinearMap.mul R A).flip.compl₁₂ odd odd

def superCenter : Submodule R A :=
  LinearMap.ker (supercommutator 𝒜)

end Superalgebra

namespace LieSuperalgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛] (g : LieSuperalgebra 𝓛)

namespace UniversalEnvelopingAlgebra

instance gradedAlgebra : GradedAlgebra (grading g) :=
  have hι : ∀ (i : ZMod 2) (x : L) (hx : x ∈ 𝓛 i), decomposeAlgHom g (ι g x) =
      DirectSum.of (fun i => grading g i) i
        ⟨ι g x, Submodule.subset_span ⟨1, fun _ => i, fun _ => x, fun _ => hx,
          by simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_const,
            Finset.card_singleton, one_smul],
          by simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
            mul_one]⟩⟩ :=
    fun i x hx => by
      change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k x)) = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply]
      change TensorAlgebra.lift k _ (TensorAlgebra.ι k x) = _
      rw [TensorAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝓛 hx,
        ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
      rfl
  GradedAlgebra.ofAlgHom (grading g) (decomposeAlgHom g)
    (by
      refine RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext fun x => ?_))
      induction x using DirectSum.Decomposition.inductionOn 𝓛 with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
      | homogeneous x =>
        rename_i i
        obtain ⟨x, hx⟩ := x
        simp only [AlgHom.comp_toLinearMap, LinearMap.coe_comp, Function.comp_apply,
          AlgHom.toLinearMap_apply]
        change DirectSum.coeAlgHom (grading g) (decomposeAlgHom g (ι g x)) = ι g x
        rw [hι i x hx, DirectSum.coeAlgHom_of])
    (by
      have hword : ∀ (n : ℕ) (p : Fin n → ZMod 2) (x : Fin n → L), (∀ t, x t ∈ 𝓛 (p t)) →
          ∀ (l : ZMod 2), ∑ t, p t = l → ∀ h : (List.ofFn fun t => ι g (x t)).prod ∈ grading g l,
          decomposeAlgHom g (List.ofFn fun t => ι g (x t)).prod =
            DirectSum.of (fun i => grading g i) l ⟨_, h⟩ := by
        intro n
        induction n with
        | zero =>
          intro p x _ l hl h
          rw [Fin.sum_univ_zero] at hl
          subst hl
          simp only [List.ofFn_zero, List.prod_nil, map_one]
          rw [DirectSum.one_def]
          rfl
        | succ n ih =>
          intro p x hx l hl h
          rw [Fin.sum_univ_succ] at hl
          subst hl
          simp only [List.ofFn_succ, List.prod_cons, map_mul]
          rw [hι _ _ (hx 0), ih (fun t => p t.succ) (fun t => x t.succ) (fun t => hx t.succ) _ rfl
            (Submodule.subset_span ⟨n, _, _, fun t => hx t.succ, rfl, rfl⟩), DirectSum.of_mul_of]
          rfl
      rintro i ⟨u, hu⟩
      induction hu using Submodule.span_induction with
      | zero => rw [map_zero]; exact (map_zero (DirectSum.of (fun i => grading g i) i)).symm
      | add a b ha hb iha ihb =>
        rw [map_add, iha, ihb, ← map_add]
        rfl
      | smul c a ha iha =>
        rw [map_smul, iha, ← DirectSum.of_smul]
        rfl
      | mem a ha =>
        obtain ⟨n, p, x, hx, hl, rfl⟩ := ha
        exact hword n p x hx i hl _)

instance superalgebra : Superalgebra (grading g) :=
  GradedAlgebra.toSuperalgebra (grading g)

end UniversalEnvelopingAlgebra

end LieSuperalgebra
