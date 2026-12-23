/-
The spherical vector in the sum of two trivial characters.
-/
import Canon.Lemmas.ComplementaryLemmas.Automorphic.ArchimedeanHeight
import Canon.Lemmas.ComplementaryLemmas.Automorphic.FiniteHeight
import Canon.NumberTheory.Automorphic.Functoriality

/-!
# The spherical vector of `GL₂` over the adèles

Let `H` be the height of the bottom row of an invertible matrix over the adèles of a number field.
The function `g ↦ |det g|^{1/2} / H(g)` is smooth, positive, and is multiplied by `|a / d|^{1/2}`
when `g` is multiplied on the left by an upper triangular matrix with diagonal `(a, d)`. So the
isobaric sum of two trivial characters of `GL₁` is not zero.

## Main results

* `ComplementaryLemmas.SphericalVector.sphericalVector`: the function.
* `ComplementaryLemmas.SphericalVector.sphericalVector_mem_space`: it lies in the isobaric sum.
* `ComplementaryLemmas.SphericalVector.sphericalVector_ne_zero`: it has no zero.
-/

open NumberField IsDedekindDomain ComplementaryLemmas.Isobaric Matrix.GeneralLinearGroup
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.SphericalVector

variable {F : Type} [Field F] [NumberField F]

theorem normAtPlace_archimedeanPart (w : InfinitePlace F) (x : AdeleRing (𝓞 F) F) :
    mixedEmbedding.normAtPlace w (archimedeanPart F x) = ‖x.1 w‖ := by
  by_cases hw : w.IsReal
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _) _
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.1 hw)]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) _

/-- The content of an idèle. -/
def content (x : (AdeleRing (𝓞 F) F)ˣ) : ℝ := IdeleGroup.content F (adeleUnitsToIdele F x)

theorem content_pos (x : (AdeleRing (𝓞 F) F)ˣ) : 0 < content x := (IdeleGroup.content F _).2

theorem content_mul (x y : (AdeleRing (𝓞 F) F)ˣ) : content (x * y) = content x * content y := by
  rw [content, map_mul, map_mul]
  rfl

/-- The content of an idèle, through its archimedean and its finite part. -/
theorem content_eq (x : (AdeleRing (𝓞 F) F)ˣ) :
    content x = mixedEmbedding.norm (archimedeanPart F x) * ∏ᶠ v, ‖finitePart F x v‖ := by
  rw [mixedEmbedding.norm_apply]
  simp_rw [normAtPlace_archimedeanPart]
  rfl

theorem contentPow_half (x : (AdeleRing (𝓞 F) F)ˣ) :
    (contentPow (1 / 2) x : ℂ) = √(content x) := by
  rw [Real.sqrt_eq_rpow]
  rfl

theorem contentPow_neg_half (x : (AdeleRing (𝓞 F) F)ˣ) :
    (contentPow (-1 / 2) x : ℂ) = (√(content x))⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (content_pos x).le, ← neg_div]
  rfl

/-- The entry `x_{11}` of an upper triangular matrix, as the determinant of its first block. -/
def firstEntry (x : standardParabolic (Composition.ones 2) (AdeleRing (𝓞 F) F)) :
    (AdeleRing (𝓞 F) F)ˣ :=
  det (standardLeviProjection _ _ x ⟨0, by rw [Composition.ones_length]; exact two_pos⟩)

/-- The entry `x_{22}` of an upper triangular matrix, as the determinant of its second block. -/
def secondEntry (x : standardParabolic (Composition.ones 2) (AdeleRing (𝓞 F) F)) :
    (AdeleRing (𝓞 F) F)ˣ :=
  det (standardLeviProjection _ _ x ⟨1, by rw [Composition.ones_length]; exact one_lt_two⟩)

theorem val_firstEntry (x : standardParabolic (Composition.ones 2) (AdeleRing (𝓞 F) F)) :
    (firstEntry x : AdeleRing (𝓞 F) F) = x.1.1 0 0 :=
  Matrix.det_fin_one _

theorem val_secondEntry (x : standardParabolic (Composition.ones 2) (AdeleRing (𝓞 F) F)) :
    (secondEntry x : AdeleRing (𝓞 F) F) = x.1.1 1 1 :=
  Matrix.det_fin_one _

theorem index_zero_lt_index_one : (Composition.ones 2).index 0 < (Composition.ones 2).index 1 := by
  have h0 : (Composition.ones 2).index 0 = ⟨0, _⟩ :=
    (Composition.ones 2).index_embedding ⟨0, by rw [Composition.ones_length]; exact two_pos⟩
      ⟨0, Composition.one_le_blocksFun _ _⟩
  have h1 : (Composition.ones 2).index 1 = ⟨1, _⟩ :=
    (Composition.ones 2).index_embedding ⟨1, by rw [Composition.ones_length]; exact one_lt_two⟩
      ⟨0, Composition.one_le_blocksFun _ _⟩
  rw [h0, h1]
  exact Fin.mk_lt_mk.2 one_pos

/-- `δ_P^{1/2}(x) = |x_{11}|^{1/2} |x_{22}|^{-1/2}` for the Borel subgroup of `GL_2`. -/
theorem sqrtModulus_ones_two
    (x : standardParabolic (Composition.ones 2) (AdeleRing (𝓞 F) F)) :
    sqrtModulus (Composition.ones 2) x =
      contentPow (1 / 2) (firstEntry x) * contentPow (-1 / 2) (secondEntry x) := by
  rw [sqrtModulus, MonoidHom.finsetProd_apply]
  refine (Fin.prod_univ_two (M := ℂˣ) _).trans ?_
  have h0 : (Composition.ones 2).sizeUpTo 0 = 0 := by decide
  have h1 : (Composition.ones 2).sizeUpTo 1 = 1 := by decide
  have h2 : (Composition.ones 2).sizeUpTo 2 = 2 := by decide
  refine congrArg₂ (· * ·) ?_ ?_
  · change contentPow (((2 : ℕ) - ((Composition.ones 2).sizeUpTo 1 : ℝ) -
      (Composition.ones 2).sizeUpTo 0) / 2) _ = _
    rw [h0, h1]
    norm_num
    rfl
  · change contentPow (((2 : ℕ) - ((Composition.ones 2).sizeUpTo 2 : ℝ) -
      (Composition.ones 2).sizeUpTo 1) / 2) _ = _
    rw [h1, h2]
    norm_num
    rfl

/-- The value `|det g|^{1/2} / H(g)` of the spherical vector. -/
def sphericalValue (g : GL (Fin 2) (AdeleRing (𝓞 F) F)) : ℝ :=
  √(content (det g)) / (archimedeanHeight (map (archimedeanPart F) g).1 *
    finiteHeight (map (finitePart F) g).1)

theorem sphericalValue_pos (g : GL (Fin 2) (AdeleRing (𝓞 F) F)) : 0 < sphericalValue g :=
  div_pos (Real.sqrt_pos.2 (content_pos _))
    (mul_pos (archimedeanHeight_pos (Units.isUnit _)) (finiteHeight_pos _))

/-- The value at a product with an upper triangular matrix. -/
theorem sphericalValue_mul (x : standardParabolic (Composition.ones 2) (AdeleRing (𝓞 F) F))
    (g : GL (Fin 2) (AdeleRing (𝓞 F) F)) : sphericalValue (x.1 * g) =
      √(content (firstEntry x)) * (√(content (secondEntry x)))⁻¹ * sphericalValue g := by
  set a := firstEntry x
  set d := secondEntry x
  have hd : (d : AdeleRing (𝓞 F) F) = x.1.1 1 1 := val_secondEntry x
  have ha : (a : AdeleRing (𝓞 F) F) = x.1.1 0 0 := val_firstEntry x
  have h10 : x.1.1 1 0 = 0 := x.2 index_zero_lt_index_one
  have hdet : det (x.1 * g : GL (Fin 2) (AdeleRing (𝓞 F) F)) = a * d * det g := by
    rw [map_mul]
    congr 1
    ext
    rw [Units.val_mul, ha, hd]
    exact (Matrix.det_fin_two _).trans (by rw [h10, mul_zero, sub_zero])
  have hrow (j : Fin 2) : (x.1 * g : GL (Fin 2) (AdeleRing (𝓞 F) F)).1 1 j = d * g.1 1 j := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h10, zero_mul, zero_add, hd]
  have h1 : archimedeanHeight (map (archimedeanPart F) (x.1 * g)).1 =
      mixedEmbedding.norm (archimedeanPart F d) * archimedeanHeight (map (archimedeanPart F) g).1 :=
    archimedeanHeight_eq_mul fun j => (congrArg (archimedeanPart F) (hrow j)).trans (map_mul _ _ _)
  have h2 : finiteHeight (map (finitePart F) (x.1 * g)).1 =
      (∏ᶠ v, ‖finitePart F d v‖) * finiteHeight (map (finitePart F) g).1 :=
    finiteHeight_eq_mul _ (Units.map (finitePart F).toMonoidHom d) fun j =>
      (congrArg (finitePart F) (hrow j)).trans (map_mul _ _ _)
  rw [sphericalValue, sphericalValue, hdet, h1, h2, content_mul, content_mul, mul_mul_mul_comm,
    ← content_eq, Real.sqrt_mul (mul_pos (content_pos _) (content_pos _)).le,
    Real.sqrt_mul (content_pos _).le]
  have hd0 := content_pos d
  field_simp
  rw [Real.sq_sqrt hd0.le]
  ring

/-- The value depends smoothly on the archimedean part. -/
theorem sphericalValue_eq (g : GL (Fin 2) (AdeleRing (𝓞 F) F)) : sphericalValue g =
    √(mixedEmbedding.norm (map (archimedeanPart F) g).1.det) /
        archimedeanHeight (map (archimedeanPart F) g).1 *
      (√(∏ᶠ v, ‖((map (finitePart F) g).1.det : FiniteAdeleRing (𝓞 F) F) v‖) /
        finiteHeight (map (finitePart F) g).1) := by
  have h1 : archimedeanPart F (det g) = (map (archimedeanPart F) g).1.det := RingHom.map_det _ _
  have h2 : finitePart F (det g) = (map (finitePart F) g).1.det := RingHom.map_det _ _
  rw [sphericalValue, content_eq, h1, h2, Real.sqrt_mul (mixedEmbedding.norm_nonneg _),
    mul_div_mul_comm]

/-- The value is invariant under the integral matrices over the finite adèles. -/
theorem sphericalValue_mul_of_mem {g k : GL (Fin 2) (AdeleRing (𝓞 F) F)}
    (h1 : map (archimedeanPart F) k = 1) (h2 : map (finitePart F) k ∈ integralSubgroup F 2) :
    sphericalValue (g * k) = sphericalValue g := by
  have h3 : ∏ᶠ v, ‖((map (finitePart F) (g * k)).1.det : FiniteAdeleRing (𝓞 F) F) v‖ =
      ∏ᶠ v, ‖((map (finitePart F) g).1.det : FiniteAdeleRing (𝓞 F) F) v‖ :=
    finprod_congr fun v => by
      rw [map_mul, Units.val_mul, Matrix.det_mul]
      exact (norm_mul _ _).trans ((congrArg (_ * ·) (norm_det_eq_one h2)).trans (mul_one _))
  rw [sphericalValue_eq, sphericalValue_eq, h3, map_mul, h1, mul_one, map_mul, Units.val_mul,
    finiteHeight_mul _ h2]

/-- The spherical vector in the sum of two trivial characters. -/
def sphericalVector (g : GL (Fin 2) (AdeleRing (𝓞 F) F)) :
    ⨂[ℂ] _ : Fin (Composition.ones 2).length, ℂ :=
  (sphericalValue g : ℂ) • PiTensorProduct.tprod ℂ fun _ => 1

theorem sphericalVector_ne_zero (g : GL (Fin 2) (AdeleRing (𝓞 F) F)) : sphericalVector g ≠ 0 := by
  refine smul_ne_zero (Complex.ofReal_ne_zero.2 (sphericalValue_pos g).ne') fun h => ?_
  have := congrArg (PiTensorProduct.lift
    (MultilinearMap.mkPiAlgebra ℂ (Fin (Composition.ones 2).length) ℂ)) h
  simp at this

open scoped Classical in
theorem sphericalVector_mem_smoothFunctions :
    sphericalVector ∈ smoothFunctions F (Composition.ones 2) fun _ => ℂ := by
  refine ⟨⟨integralSubgroup F 2, isOpen_integralSubgroup 2, fun g k h1 h2 => ?_⟩, fun l b => ?_⟩
  · rw [sphericalVector, sphericalVector, sphericalValue_mul_of_mem h1 h2]
  · let Λ := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin (Composition.ones 2).length)
      ℂ).compLinearMap fun i => (l i).toLinearMap)
    let q (m : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace F) : ℝ :=
      √(mixedEmbedding.norm (Matrix.of m).det) / archimedeanHeight (Matrix.of m)
    let r : ℝ := √(∏ᶠ v, ‖(b.1.det : FiniteAdeleRing (𝓞 F) F) v‖) / finiteHeight b.1
    have hq : ContDiffOn ℝ (⊤ : ℕ∞) (fun m => (q m : ℂ)) {m | IsUnit (Matrix.of m)} :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn contDiffOn_archimedeanHeight
    refine ⟨fun m => q m * (r * Λ (PiTensorProduct.tprod ℂ fun _ => 1)), hq.mul contDiffOn_const,
      fun g hg => ?_⟩
    rw [sphericalVector, map_smul, sphericalValue_eq, hg, Complex.ofReal_mul, smul_eq_mul,
      mul_assoc]
    rfl

/-- **The spherical vector lies in the isobaric sum of two trivial characters of `GL₁`.** -/
theorem sphericalVector_mem_space : sphericalVector ∈ space (F := F) (Composition.ones 2)
    fun i => Representation.trivial ℂ (GL (Fin ((Composition.ones 2).blocksFun i)) _) ℂ := by
  refine ⟨fun x g => ?_, sphericalVector_mem_smoothFunctions⟩
  have h (z : ⨂[ℂ] _ : Fin (Composition.ones 2).length, ℂ) :
      PiTensorProduct.map (fun _ => (1 : Module.End ℂ ℂ)) z = z :=
    LinearMap.congr_fun PiTensorProduct.map_one z
  change sphericalVector (x.1 * g) = (sqrtModulus (Composition.ones 2) x : ℂ) •
    PiTensorProduct.map (fun _ => (1 : Module.End ℂ ℂ)) (sphericalVector g)
  rw [h, sphericalVector, sphericalVector, sphericalValue_mul, sqrtModulus_ones_two, Units.val_mul,
    contentPow_half, contentPow_neg_half, smul_smul]
  push_cast
  rfl

end ComplementaryLemmas.SphericalVector

end
