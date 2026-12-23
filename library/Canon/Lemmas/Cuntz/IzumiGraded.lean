import Canon.Lemmas.Cuntz.Izumi
import Canon.Lemmas.Cuntz.Grading

/-!
# Izumi's endomorphism for `ℤ/3`: degrees and naturality of the substitutions

For a family `v` indexed by the letters (`v none = s` of weight `2`, `v (some g) = t g` of
weight `1`) in a complex star-algebra, the images `Haagerup.rhoFam v i` and
`Haagerup.alphaFam g v i` of the generators under Izumi's substitutions `ρ` and `α_g` are
homogeneous of the degree of the generator for the grading by the weights
(`Cuntz.graded v Haagerup.letterWeight`), and a star-homomorphism carries the substitutions of a
family to the substitutions of the image family. No Cuntz relation is used: every term of
`ρ(s)` and `ρ(t_g)` is a multiple of an element `v_μ (v_ν)⋆` of the right degree.

## Main statements

* `Haagerup.rhoFam_mem_graded`, `Haagerup.alphaFam_mem_graded`: the degrees.
* `Haagerup.map_rhoFam`, `Haagerup.map_alphaFam`: naturality.
-/

namespace Haagerup

open Cuntz

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]

/-- The image `ρ(v i)` of a generator under Izumi's substitution has the degree of `v i`:
`ρ(s)` has degree `2` and `ρ(t_g)` has degree `1`. -/
theorem rhoFam_mem_graded (v : Letter → B) (i : Letter) :
    rhoFam v i ∈ graded v letterWeight (letterWeight i) := by
  cases i with
  | none =>
    refine add_mem (Submodule.smul_mem _ _ (apply_mem_graded none))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_))
    have h : v (some g) * v (some g) = wordUnit v ([some g, some g], []) := by
      simp [wordUnit]
    rw [h]
    exact wordUnit_mem_graded (by simp [letterWeight])
  | some g =>
    refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) ?_)
      (Submodule.sum_mem _ fun h _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
    · have h : v none * star (v (some (-g))) = wordUnit v ([none], [some (-g)]) := by
        simp [wordUnit]
      rw [h]
      exact wordUnit_mem_graded (by simp [letterWeight])
    · have h : v (some (-g)) * v none * star (v none) =
          wordUnit v ([some (-g), none], [none]) := by
        simp [wordUnit]
      rw [h]
      exact wordUnit_mem_graded (by simp [letterWeight])
    · have h' : v (some (h - g)) * v (some (h + k - g)) * star (v (some (k - g))) =
          wordUnit v ([some (h - g), some (h + k - g)], [some (k - g)]) := by
        simp [wordUnit]
      rw [h']
      exact wordUnit_mem_graded (by simp [letterWeight])

/-- The image `α_g(v i)` of a generator under the substitution `α_g` has the degree of `v i`. -/
theorem alphaFam_mem_graded (g : ZMod 3) (v : Letter → B) (i : Letter) :
    alphaFam g v i ∈ graded v letterWeight (letterWeight i) := by
  cases i with
  | none => exact apply_mem_graded none
  | some h => exact apply_mem_graded (some (h - g))

variable {B' : Type*} [Ring B'] [StarRing B'] [Algebra ℂ B']

/-- Naturality of Izumi's substitution `ρ`: a star-homomorphism maps the images `ρ(v i)` for a
family `v` to the images for the family `σ ∘ v`. -/
theorem map_rhoFam (σ : B →⋆ₐ[ℂ] B') (v : Letter → B) (i : Letter) :
    σ (rhoFam v i) = rhoFam (σ ∘ v) i := by
  cases i <;> simp [rhoFam, map_add, map_smul, map_sum, map_mul, map_star]

/-- Naturality of the substitution `α_g`: a star-homomorphism maps the images `α_g(v i)` for a
family `v` to the images for the family `σ ∘ v`. -/
theorem map_alphaFam (σ : B →⋆ₐ[ℂ] B') (g : ZMod 3) (v : Letter → B) (i : Letter) :
    σ (alphaFam g v i) = alphaFam g (σ ∘ v) i := by
  cases i <;> rfl

end Haagerup
