import Canon.Lemmas.Cuntz.NormalForm
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# The universal property of the Cuntz algebra

A Cuntz family `v` in a complex star-algebra `B` is the image of the generators of the Cuntz
algebra `Cuntz.Alg ι` under exactly one star-homomorphism `Cuntz.Alg.lift v hv`: the normal
form of the algebra gives a linear map with the values `v_μ v_ν⋆` at the elements `s_μ s_ν⋆`,
and the polycyclic rule, which holds on both sides, makes it multiplicative.

## Main results

* `Cuntz.Alg.exists_starAlgHom`, `Cuntz.Alg.lift`, `Cuntz.Alg.lift_s`: the star-homomorphism
  attached to a Cuntz family.
* `Cuntz.Alg.starAlgHom_ext`: star-homomorphisms out of the Cuntz algebra are determined by
  their values at the generators.
-/

namespace Cuntz

universe u

variable {ι : Type u}

variable [Fintype ι] [DecidableEq ι]

/-- Star-homomorphisms out of the Cuntz algebra that agree at the generators are equal. -/
theorem Alg.starAlgHom_ext {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {F G : Alg ι →⋆ₐ[ℂ] B} (h : ∀ i, F (Alg.s i) = G (Alg.s i)) : F = G := by
  have hw : ∀ μ : List ι, F (wordProd Alg.s μ) = G (wordProd Alg.s μ) := by
    intro μ
    induction μ with
    | nil => simp
    | cons i μ ih => rw [wordProd_cons, map_mul, map_mul, h, ih]
  have hlin : F.toAlgHom.toLinearMap = G.toAlgHom.toLinearMap := by
    refine LinearMap.ext_on_range Alg.span_nf fun p => ?_
    change F (Alg.nf p) = G (Alg.nf p)
    rw [Alg.nf, wordUnit, map_mul, map_mul, map_star, map_star, hw, hw]
  ext a
  exact congrArg (fun T : Alg ι →ₗ[ℂ] B => T a) hlin

/-- A Cuntz family in a complex star-algebra is the image of the generators of the Cuntz algebra
under a star-homomorphism. -/
theorem Alg.exists_starAlgHom [Nontrivial ι] {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] (v : ι → B) (hv : IsCuntzFamily v) :
    ∃ F : Alg ι →⋆ₐ[ℂ] B, ∀ i, F (Alg.s i) = v i := by
  obtain ⟨F, hF, -⟩ := Alg.existsUnique_linearMap (wordUnit v)
    (fun μ ν => hv.sum_wordProd_append_singleton μ ν)
  have hmem : ∀ a : Alg ι, a ∈ Submodule.span ℂ (Set.range (Alg.nf (ι := ι))) := fun a => by
    rw [Alg.span_nf]
    trivial
  have key : ∀ p q, F (Alg.nf p * Alg.nf q) = F (Alg.nf p) * F (Alg.nf q) := by
    intro p q
    rw [Alg.nf_mul_nf, hF, hF, hv.wordUnit_mul_wordUnit]
    split_ifs <;> simp [hF]
  have h1 : ∀ a q, F (a * Alg.nf q) = F a * F (Alg.nf q) := by
    intro a q
    induction hmem a using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact key p q
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
    | smul c x _ hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]
  have hmul : ∀ a b, F (a * b) = F a * F b := by
    intro a b
    induction hmem b using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact h1 a q
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
    | smul c x _ hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]
  have hone : F 1 = 1 := by
    have h : (1 : Alg ι) = Alg.nf ([], []) := by simp [Alg.nf, wordUnit]
    rw [h, hF]
    simp [wordUnit]
  have hstar : ∀ a, F (star a) = star (F a) := by
    intro a
    induction hmem a using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      rw [Alg.star_nf, hF, hF]
      simp [wordUnit]
    | zero => simp
    | add x y _ _ hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
    | smul c x _ hx => rw [star_smul, map_smul, hx, map_smul, star_smul]
  refine ⟨{ AlgHom.ofLinearMap F hone hmul with map_star' := hstar }, fun i => ?_⟩
  have h : Alg.s i = Alg.nf ([i], []) := by simp [Alg.nf, wordUnit]
  change F (Alg.s i) = v i
  rw [h, hF]
  simp [wordUnit]

/-- The star-homomorphism out of the Cuntz algebra that sends the generators to a given Cuntz
family. -/
noncomputable def Alg.lift [Nontrivial ι] {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] (v : ι → B) (hv : IsCuntzFamily v) : Alg ι →⋆ₐ[ℂ] B :=
  (Alg.exists_starAlgHom v hv).choose

/-- The homomorphism induced by a Cuntz family sends each generator to the corresponding member of
the family. -/
@[simp]
theorem Alg.lift_s [Nontrivial ι] {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] (v : ι → B) (hv : IsCuntzFamily v) (i : ι) : Alg.lift v hv (Alg.s i) = v i :=
  (Alg.exists_starAlgHom v hv).choose_spec i

end Cuntz
