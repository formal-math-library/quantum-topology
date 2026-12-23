/-
Tests for the framed HOMFLYPT skein algebra of the torus.
-/
import Canon.Homfly.TorusSkein
import Canon.Homfly.FramedAnnulus.Sanity
import Canon.Homfly.FramedSkeinAlgebra.Sanity
import Canon.Homfly.FramedSkeinMap.Sanity
import Canon.Lemmas.FurtherTheory.Homfly.ExtendScalars
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegreeHom
import Canon.Lemmas.Homfly.FramedSkein.CoreBand
import Canon.Lemmas.Homfly.FramedSkein.ShearIsotopy
import Canon.Lemmas.Homfly.FramedSkein.SlopeBracket
import Canon.Lemmas.Homfly.FramedSkein.StackedSlopes
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Decoration
import Canon.Lemmas.Skein.UnknotComplement.ThickTorusEmbedding
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Spanning.TorusGeneration
import Canon.Lemmas.SkeinStructure.TorusCurves.Commutator
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for `Homfly.TorusAlgebra`

* At `v = s = i` a split trivial circle is worth `δ = -1`; in general the relations of `H` have
  `s - s⁻¹` at a switch, `v⁻¹` at a positive twist and `(v⁻¹ - v) / (s - s⁻¹)` at a small unknot.
* `H` comes by extension of scalars from the skein over the ring of the source, and is the direct
  sum of pieces for the homology classes, which add under the product.  Its unit is not zero where
  `s² ≠ 1`, and in characteristic zero the `P_x` generate it for `s` of infinite order.
* The matrices act by algebra automorphisms: the identity by the identity, a product by the
  composite, and stacks go to stacks; they permute the elements `P_x`.
* The curve of class `γ (1, 0)` is the image of the core, and every non-zero vector, and only a
  non-zero vector, has an element `P_x`, and only one: decoration depends on the first column
  of the matrix alone.
* At `(a, z, δ) = (1, 0, 0)` the degree around the second circle tells the core decorated along
  the first axis from its image under `(1 0; 1 1)`: matrices act on columns.
* For primitive `x` the element `P_x` is the embedded curve of class `x` framed by the torus.
* The commutator of `P_x` and `P_y` is `(s^D - s^(-D)) P_(x+y)` for the determinant `D` of `x` and
  `y`; at `v = -i`, `s = i` that of the curves along the axes is `2i P_(1,1)`, not zero, which shows
  the order of stacking.
* At `v = -i`, `s = i`, so `(a, z, δ) = (i, 2i, 1)`, curves on the torus do not vanish, so `H` is
  not zero, as `z δ = a - a⁻¹`, and `0` is not `P_(1,0)`; there is no `P_(2,0)` there, `s² - s⁻²`
  being zero.
* Decoration is multiplicative and preserves the unit; over `ℚ(X)` with `s = X` every non-zero
  vector has its element.
-/

noncomputable section

namespace Homfly.TorusAlgebra

open scoped Manifold ContDiff
open Matrix TorusPlacement Skein

variable {R : Type*} [CommRing R] (a z δ : R) {K : Type*} [Field K] (v s : Kˣ)

/-- At `v = s = i` a split trivial circle on the torus is worth `-1`. -/
theorem mk_circle_at_I : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → (Circle × Circle) × ℝ)
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Fin.append b (circleBand φ))),
    IsOrientedBall (thickenedOrientation Surface.torusOrientation) φ →
    Disjoint (φ '' standardBall) (bandSet b) →
    (FramedSkein.mk _ _ _ _ (Fin.append b (circleBand φ)) hb' :
        TorusAlgebra (Units.mk0 Complex.I Complex.I_ne_zero)
          (Units.mk0 Complex.I Complex.I_ne_zero)) =
      (-1 : ℂ) • FramedSkein.mk _ _ _ _ b hb := by
  intro n b φ hb hb' hφ hd
  rw [FramedSkein.mk_circle hb hb' hφ hd]
  congr 1
  simp [Units.val_inv_eq_inv_val]
  field_simp
  norm_num

/-- The relations of `H` at the source's parameters: a switch and smoothing with `s - s⁻¹`, a
positive twist with `v⁻¹`, and a small unknot with `(v⁻¹ - v) / (s - s⁻¹)` times the unit. -/
theorem torusAlgebra_relations :
    (∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ)
        (bz : Fin m → ℝ × ℝ → (Circle × Circle) × ℝ)
        (hp : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) bp)
        (hm : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) bm)
        (hz : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) bz),
        IsFramedSkeinTriple (thickenedOrientation Surface.torusOrientation) bp bm bz →
          (FramedSkein.mk _ _ _ _ bp hp : TorusAlgebra v s) - FramedSkein.mk _ _ _ _ bm hm =
            ((s : K) - ↑s⁻¹) • FramedSkein.mk _ _ _ _ bz hz) ∧
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ) (k : Fin n)
        (c : ℝ × ℝ → (Circle × Circle) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b)
        (hc : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Function.update b k c)),
        IsFramingTwistAt (thickenedOrientation Surface.torusOrientation) b k c →
          (FramedSkein.mk _ _ _ _ (Function.update b k c) hc : TorusAlgebra v s) =
            (↑v⁻¹ : K) • FramedSkein.mk _ _ _ _ b hb) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin 3) → (Circle × Circle) × ℝ)
        (hφ : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (circleBand φ)),
        IsOrientedBall (thickenedOrientation Surface.torusOrientation) φ →
          (FramedSkein.mk _ _ _ _ (circleBand φ) hφ : TorusAlgebra v s) =
            (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) • 1 :=
  ⟨fun _ _ _ _ _ hp hm hz h => FramedSkein.mk_triple hp hm hz h,
    fun _ _ _ _ hb hc h => FramedSkein.mk_twist hb hc h,
    fun _ hφ h => FramedSkeinAlgebra.mk_circleBand_eq_smul_one _ _ _ _ hφ h⟩

/-- **The ring of the source.**  Over a commutative ring `A` with units `v'`, `s'`, in which
`z = s' - s'⁻¹` is invertible and `z δ = v'⁻¹ - v'`, the algebra of the source is the skein at
`v'⁻¹`, `z`, `δ`.  Extension of scalars from `A` to a field gives `H`: every link goes to itself,
products go to products, and a semilinear map on the first is a linear map on the second in exactly
one way. -/
theorem exists_extendScalars {A : Type*} [CommRing A] (f : A →+* K) {v' s' : Aˣ} {z δ : A}
    (hu : IsUnit z) (hz : z = s' - ↑s'⁻¹) (hδ : z * δ = ↑v'⁻¹ - v')
    (hv : (v : K) = f v') (hs : (s : K) = f s') :
    ∃ F : FramedSkeinAlgebra Surface.torusOrientation (↑v'⁻¹ : A) z δ →ₛₗ[f] TorusAlgebra v s,
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b),
        F (FramedSkein.mk _ _ _ _ b hb) = FramedSkein.mk _ _ _ _ b hb) ∧
      (∀ x y, F (x * y) = F x * F y) ∧
      ∀ (P : Type) [AddCommGroup P] [Module K P]
        (g : FramedSkeinAlgebra Surface.torusOrientation (↑v'⁻¹ : A) z δ →ₛₗ[f] P),
        ∃! G : TorusAlgebra v s →ₗ[K] P, ∀ x, G (F x) = g x := by
  have hi : ∀ (r : Kˣ) (r' : Aˣ), (r : K) = f r' → (↑r⁻¹ : K) = f ↑r'⁻¹ := fun r r' h => by
    rw [Units.val_inv_eq_inv_val, h]
    exact (eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])).symm
  have hz' : (s : K) - ↑s⁻¹ = f z := by rw [hi _ _ hs, hs, hz, map_sub]
  refine FurtherTheory.FramedSkein.exists_extendScalars f _ (hi _ _ hv) hz' ?_
  rw [hz', hi _ _ hv, hv, ← map_sub, ← hδ, map_mul, mul_div_cancel_left₀ _ (hu.map f).ne_zero]

/-- **The grading by homology**: `H` is the direct sum of pieces `A h` for `h` in the first homology
of the torus, a link lies in the piece of the sum of the classes of its components, and the classes
add under the product. -/
theorem exists_grading [DecidableEq (FirstHomology.H1 ℤ (Circle × Circle))] :
    ∃ A : FirstHomology.H1 ℤ (Circle × Circle) → Submodule K (TorusAlgebra v s),
      DirectSum.IsInternal A ∧
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b),
        FramedSkein.mk _ _ _ _ b hb ∈
          A (∑ i, FirstHomology.clsMap ℤ (ContinuousMap.fst.comp (hb.coreLoop i)))) ∧
      ∀ h h' x y, x ∈ A h → y ∈ A h' → x * y ∈ A (h + h') :=
  FramedSkeinAlgebra.exists_grading_firstHomology _ _ _ _

/-- Where `s² ≠ 1` the unit of `H` is not zero. -/
theorem one_ne_zero_of_sq_ne_one (hs : (s : K) ^ 2 ≠ 1) : (1 : TorusAlgebra v s) ≠ 0 := by
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := by
    rw [Units.val_inv_eq_inv_val, sub_ne_zero]
    exact fun h => hs (by rw [sq]; nth_rw 1 [h]; exact inv_mul_cancel₀ s.ne_zero)
  intro h
  have e := congrArg (FramedSkein.map (o := thickenedOrientation Surface.torusOrientation)
    (o' := Manifold.Orientation.euclidean 3) _ _ _ TorusChart.contMDiff_thickTorusEmbedding
    TorusChart.injective_thickTorusEmbedding TorusChart.preserves_thickTorusEmbedding) h
  rw [show (1 : TorusAlgebra v s) = FramedSkein.mk _ _ _ _ Fin.elim0
    (IsBandFamily.of_fin_zero _) from rfl, map_zero] at e
  erw [FramedSkein.map_mk] at e
  have e' := congrArg (spaceValue v (Ne.isUnit hz) (mul_div_cancel₀ _ hz)) e
  rw [spaceValue_empty, map_zero] at e'
  exact one_ne_zero e'

/-- A matrix sends the class of a link to the class of its image by monomials. -/
theorem mappingClassMap_mk (γ : SpecialLinearGroup (Fin 2) ℤ) {n : ℕ}
    (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ)
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b) :
    mappingClassMap a z δ γ (FramedSkein.mk _ a z δ b hb) =
      FramedSkein.mk _ a z δ
        (fun i p => (((b i p).1.1 ^ γ 0 0 * (b i p).1.2 ^ γ 0 1,
          (b i p).1.1 ^ γ 1 0 * (b i p).1.2 ^ γ 1 1), (b i p).2))
        (hb.comp_of_preserves (contMDiff_thickMatrix γ) (injective_thickMatrix γ)
          (preserves_thickMatrix γ)) :=
  FramedSkein.map_mk a z δ (contMDiff_thickMatrix γ) (injective_thickMatrix γ)
    (preserves_thickMatrix γ) b hb

/-- The thickened monomial maps compose as matrices. -/
theorem thickMatrix_mul (γ γ' : SpecialLinearGroup (Fin 2) ℤ) (p : (Circle × Circle) × ℝ) :
    thickMatrix (γ * γ') p = thickMatrix γ (thickMatrix γ' p) := by
  simp only [thickMatrix_eq, map_mul]
  rfl

/-- The identity matrix acts by the identity. -/
theorem mappingClassMap_one (x : FramedSkeinAlgebra Surface.torusOrientation a z δ) :
    mappingClassMap a z δ 1 x = x := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext (g := LinearMap.id) fun n b hb => ?_) x
  rw [mappingClassMap_mk, LinearMap.id_apply]
  congr 1
  funext i p
  simp

/-- A product of matrices acts by the composite. -/
theorem mappingClassMap_mul (γ γ' : SpecialLinearGroup (Fin 2) ℤ)
    (x : FramedSkeinAlgebra Surface.torusOrientation a z δ) :
    mappingClassMap a z δ (γ * γ') x = mappingClassMap a z δ γ (mappingClassMap a z δ γ' x) := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext
    (g := (mappingClassMap a z δ γ).comp (mappingClassMap a z δ γ')) fun n b hb => ?_) x
  rw [LinearMap.comp_apply, mappingClassMap, mappingClassMap, mappingClassMap, FramedSkein.map_mk,
    FramedSkein.map_mk, FramedSkein.map_mk]
  congr 1
  funext i p
  exact thickMatrix_mul γ γ' _

/-- The product of `H` is stacking and its unit the empty link. -/
theorem torusAlgebra_mul (v s : Kˣ) (x y : TorusAlgebra v s) :
    x * y = FramedSkeinAlgebra.mul Surface.torusOrientation _ _ _ x y ∧
      (1 : TorusAlgebra v s) = FramedSkein.mk _ _ _ _ Fin.elim0 (IsBandFamily.of_fin_zero _) :=
  ⟨rfl, rfl⟩

/-- A matrix acts by an algebra homomorphism for the stacking product. -/
theorem mappingClassMap_stacking (γ : SpecialLinearGroup (Fin 2) ℤ)
    (x y : FramedSkeinAlgebra Surface.torusOrientation a z δ) :
    mappingClassMap a z δ γ (x * y) =
      mappingClassMap a z δ γ x * mappingClassMap a z δ γ y :=
  FramedSkein.map_stacking a z δ Surface.torusOrientation Surface.torusOrientation
    (Torus.slDiffeo Surface.torusOrientation γ).2.1.1.1
    (Homeomorph.injective _) (preserves_thickMatrix γ) x y

/-- A matrix fixes the empty link, the unit of the algebra. -/
theorem mappingClassMap_empty (γ : SpecialLinearGroup (Fin 2) ℤ) :
    mappingClassMap a z δ γ (1 : FramedSkeinAlgebra Surface.torusOrientation a z δ) = 1 :=
  (mappingClassMap_mk a z δ γ Fin.elim0 (IsBandFamily.of_fin_zero _)).trans
    (FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))

/-- The core goes to the curve of class `γ (1, 0)`. -/
theorem slopeEmbedding_core (γ : SpecialLinearGroup (Fin 2) ℤ) (θ h : ℝ) :
    slopeEmbedding γ ((Circle.exp θ, 0), h) =
      ((Circle.exp ((γ 0 0 : ℝ) * θ), Circle.exp ((γ 1 0 : ℝ) * θ)), h) := by
  simp [slopeEmbedding, thickMatrix, axisAnnulus, Circle.exp_intCast_mul]

/-- Decoration sends a link to its image along the slope. -/
theorem decorate_mk (γ : SpecialLinearGroup (Fin 2) ℤ) {n : ℕ}
    (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    decorate a z δ γ (FramedSkein.mk _ a z δ b hb) =
      FramedSkein.mk _ a z δ (fun i p => slopeEmbedding γ (b i p))
        (hb.comp_of_preserves (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ)
          (preserves_slopeEmbedding γ)) :=
  FramedSkein.map_mk a z δ (contMDiff_slopeEmbedding γ) (injective_slopeEmbedding γ)
    (preserves_slopeEmbedding γ) b hb

/-- Decoration is an algebra homomorphism: the empty link goes to the empty link and a stack to the
stack of the images in the same order. -/
theorem decorate_mul (γ : SpecialLinearGroup (Fin 2) ℤ)
    (x y : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    decorate a z δ γ 1 = 1 ∧
      decorate a z δ γ (x * y) = decorate a z δ γ x * decorate a z δ γ y :=
  ⟨map_one (decorateAlgHom (a := a) (z := z) (δ := δ) γ), decorate_stack γ x y⟩

/-- The decorated curve of `γ (1, 0)` is the image under `γ` of the decorated first axis. -/
theorem decorate_eq_mappingClassMap (γ : SpecialLinearGroup (Fin 2) ℤ)
    (x : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    decorate a z δ γ x = mappingClassMap a z δ γ (decorate a z δ 1 x) := by
  rw [mappingClassMap_decorate, mul_one]

/-- A multiple of a column of a matrix of `SL₂(ℤ)` has that multiplicity as greatest common
divisor. -/
theorem gcd_column (g : SpecialLinearGroup (Fin 2) ℤ) (l : ℕ) :
    Int.gcd ((l : ℤ) * g 0 0) ((l : ℤ) * g 1 0) = l := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1
    ⟨g 1 1, -g 0 1, by linear_combination hdet⟩]
  simp

/-- The matrices permute the elements `P_x`. -/
theorem IsSlopePowerSum.map {x : ℤ × ℤ} {P : TorusAlgebra v s} (h : IsSlopePowerSum v s x P)
    (γ : SpecialLinearGroup (Fin 2) ℤ) :
    IsSlopePowerSum v s (γ 0 0 * x.1 + γ 0 1 * x.2, γ 1 0 * x.1 + γ 1 1 * x.2)
      (mappingClassMap _ _ _ γ P) := by
  obtain ⟨hs, γ', k, hk, rfl, rfl⟩ := h
  have hx : (γ 0 0 * ((k : ℤ) * γ' 0 0) + γ 0 1 * ((k : ℤ) * γ' 1 0),
      γ 1 0 * ((k : ℤ) * γ' 0 0) + γ 1 1 * ((k : ℤ) * γ' 1 0)) =
      ((k : ℤ) * (γ * γ') 0 0, (k : ℤ) * (γ * γ') 1 0) := by
    show (_, _) = ((k : ℤ) * (γ.1 * γ'.1) 0 0, (k : ℤ) * (γ.1 * γ'.1) 1 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
    constructor <;> ring
  refine ⟨fun j hj hj' => hs j hj ?_, γ * γ', k, hk, hx, mappingClassMap_decorate γ γ' _⟩
  rw [hx, gcd_column] at hj'
  rwa [gcd_column]

/-- Every non-zero vector has an element `P_x` where the parameters allow it. -/
theorem exists_isSlopePowerSum {x : ℤ × ℤ} (hx : x ≠ 0)
    (hs : ∀ j : ℕ, 0 < j → j ≤ Int.gcd x.1 x.2 → (s : K) ^ (2 * j) ≠ 1) :
    ∃ P : TorusAlgebra v s, IsSlopePowerSum v s x P := by
  have hd : 0 < Int.gcd x.1 x.2 := Int.gcd_pos_iff.2 (by
    by_contra h
    push Not at h
    exact hx (Prod.ext h.1 h.2))
  obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one hd
  obtain ⟨u, w, huw⟩ := Int.isCoprime_iff_gcd_eq_one.2 hab
  refine ⟨_, hs, ⟨!![a, -w; b, u], ?_⟩, Int.gcd x.1 x.2, hd, ?_, rfl⟩
  · rw [Matrix.det_fin_two_of]; linear_combination huw
  · exact Prod.ext (ha.trans (mul_comm _ _)) (hb.trans (mul_comm _ _))

/-- The zero vector has none. -/
theorem not_isSlopePowerSum_zero (P : TorusAlgebra v s) : ¬ IsSlopePowerSum v s 0 P := by
  rintro ⟨-, γ, k, hk, hx, -⟩
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  have h0 : γ 0 0 = 0 := by simpa [hk.ne'] using (congrArg Prod.fst hx).symm
  have h1 : γ 1 0 = 0 := by simpa [hk.ne'] using (congrArg Prod.snd hx).symm
  rw [h0, h1] at hdet
  norm_num at hdet

/-- The multiplicity of `P_x` is the greatest common divisor. -/
theorem IsSlopePowerSum.eq_gcd {x : ℤ × ℤ} {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s x P) :
    ∃ γ : SpecialLinearGroup (Fin 2) ℤ,
      P = decorate _ _ _ γ (FramedAnnulus.powerSum v s (Int.gcd x.1 x.2)) := by
  obtain ⟨-, γ, k, hk, rfl, rfl⟩ := h
  refine ⟨γ, ?_⟩
  congr
  exact (gcd_column γ k).symm

/-- Decoration depends on the class `γ (1, 0)` of the curve alone. -/
theorem decorate_eq_of_firstColumn {γ γ' : SpecialLinearGroup (Fin 2) ℤ}
    (h₀ : γ' 0 0 = γ 0 0) (h₁ : γ' 1 0 = γ 1 0)
    (x : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    decorate a z δ γ x = decorate a z δ γ' x := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext fun n b hb => ?_) x
  rw [decorate_mk, decorate_mk]
  exact FramedSkein.mk_congr _ a z δ (mk_slopeEmbedding_eq h₀ h₁ hb)

/-- A vector has at most one element `P_x`. -/
theorem IsSlopePowerSum.unique {x : ℤ × ℤ} {P Q : TorusAlgebra v s}
    (hP : IsSlopePowerSum v s x P) (hQ : IsSlopePowerSum v s x Q) : P = Q := by
  obtain ⟨-, γ, k, hk, rfl, rfl⟩ := hP
  obtain ⟨-, γ', k', hk', hx, rfl⟩ := hQ
  obtain ⟨h₀, h₁⟩ := Prod.mk.injEq .. ▸ hx
  have hkk : k = k' := by rw [← gcd_column γ k, ← gcd_column γ' k', h₀, h₁]
  subst hkk
  have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  exact decorate_eq_of_firstColumn _ _ _ (mul_left_cancel₀ hk0 h₀).symm
    (mul_left_cancel₀ hk0 h₁).symm _

/-- A non-zero vector has exactly one element `P_x` where the parameters allow it, and none where
`s^(2 j) = 1` for some `j` up to its multiplicity. -/
theorem existsUnique_isSlopePowerSum_iff {x : ℤ × ℤ} (hx : x ≠ 0) :
    (∃! P : TorusAlgebra v s, IsSlopePowerSum v s x P) ↔
      ∀ j : ℕ, 0 < j → j ≤ Int.gcd x.1 x.2 → (s : K) ^ (2 * j) ≠ 1 :=
  ⟨fun h => h.exists.elim fun _ hP => hP.1,
    fun hs => (exists_isSlopePowerSum v s hx hs).elim fun P hP =>
      ⟨P, hP, fun _ hQ => hQ.unique v s hP⟩⟩

/-- Over `ℚ(X)`, with `s` the indeterminate, every non-zero vector has exactly one element. -/
theorem existsUnique_isSlopePowerSum_ratFunc (v : (RatFunc ℚ)ˣ) {x : ℤ × ℤ} (hx : x ≠ 0) :
    ∃! P : TorusAlgebra v (Units.mk0 RatFunc.X RatFunc.X_ne_zero),
      IsSlopePowerSum v (Units.mk0 RatFunc.X RatFunc.X_ne_zero) x P := by
  refine (existsUnique_isSlopePowerSum_iff v _ hx).2 fun j hj _ h => ?_
  rw [Units.val_mk0, ← RatFunc.algebraMap_X, ← map_pow,
    ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))] at h
  have h2 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h)
  simp at h2
  omega

/-- At `(a, z, δ) = (i, 2i, 1)` a decorated curve does not vanish. -/
theorem decorate_closure_ne_zero {n : ℕ} (γ : SpecialLinearGroup (Fin 2) ℤ)
    (w : List (Fin (n - 1) × Bool)) {a z δ : ℂ} (ha : a = Complex.I) (hz : z = 2 * Complex.I)
    (hδ : δ = 1) : decorate a z δ γ (FramedAnnulus.closure a z δ w) ≠ 0 := by
  subst ha hz hδ
  intro h
  have h1 := congrArg (FramedSkein.map (o' := Manifold.Orientation.euclidean 3) Complex.I
    (2 * Complex.I) 1 TorusChart.contMDiff_thickTorusEmbedding
    TorusChart.injective_thickTorusEmbedding TorusChart.preserves_thickTorusEmbedding) h
  rw [FramedAnnulus.closure, decorate_mk] at h1
  erw [FramedSkein.map_mk] at h1
  exact FramedSkein.mk_ne_zero _ (h1.trans (LinearMap.map_zero _))

/-- At `v = -i`, `s = i` the algebra is not zero, the three parameters satisfying `z δ = a - a⁻¹`,
without which it would be. -/
theorem nontrivial_at_I : Nontrivial (TorusAlgebra (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.mk0 Complex.I Complex.I_ne_zero)) :=
  let ⟨h₁, h₂, h₃⟩ := FramedAnnulus.parameters_at_I (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.mk0 Complex.I Complex.I_ne_zero) (by simp) (by simp)
  ⟨_, 0, decorate_closure_ne_zero 1 ([] : List (Fin (1 - 1) × Bool)) h₁ h₂ h₃⟩

/-- At `v = -i`, `s = i` the element of a primitive vector is not zero. -/
theorem IsSlopePowerSum.ne_zero_at_I {x : ℤ × ℤ} (hx : Int.gcd x.1 x.2 = 1)
    {P : TorusAlgebra (-Units.mk0 Complex.I Complex.I_ne_zero)
      (Units.mk0 Complex.I Complex.I_ne_zero)} (h : IsSlopePowerSum _ _ x P) : P ≠ 0 := by
  obtain ⟨γ, rfl⟩ := h.eq_gcd
  obtain ⟨h1, h2, h3⟩ := FramedAnnulus.parameters_at_I (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.mk0 Complex.I Complex.I_ne_zero) (by simp) (by simp)
  rw [hx, FramedAnnulus.powerSum_one]
  exact decorate_closure_ne_zero γ _ h1 h2 h3

/-- Zero is not the element `P_(1,0)`. -/
theorem not_isSlopePowerSum_one_zero :
    ¬ IsSlopePowerSum (-Units.mk0 Complex.I Complex.I_ne_zero)
      (Units.mk0 Complex.I Complex.I_ne_zero) (1, 0) 0 :=
  fun h => h.ne_zero_at_I rfl rfl

/-- At `s = i`, where `s² - s⁻²` is zero, there is no `P_(2,0)`. -/
theorem not_isSlopePowerSum_two :
    ∀ P : TorusAlgebra (-Units.mk0 Complex.I Complex.I_ne_zero)
        (Units.mk0 Complex.I Complex.I_ne_zero),
      ¬ IsSlopePowerSum (-Units.mk0 Complex.I Complex.I_ne_zero)
        (Units.mk0 Complex.I Complex.I_ne_zero) (2, 0) P := fun _ h =>
  h.1 2 two_pos le_rfl (by simp [show (Complex.I : ℂ) ^ (2 * 2) = 1 by simp [pow_succ]])

/-- The first axis has an element over the rationals. -/
theorem exists_isSlopePowerSum_one_zero_rat :
    ∃ P : TorusAlgebra (1 : ℚˣ) (Units.mk0 2 two_ne_zero),
      IsSlopePowerSum (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (1, 0) P :=
  exists_isSlopePowerSum 1 _ (by simp) fun j hj _ => by
    rw [Units.val_mk0]
    exact (one_lt_pow₀ one_lt_two (by omega)).ne' 

/-- At `s = i` the first axis still has its element: only `s² ≠ 1` is asked of a primitive
vector. -/
theorem exists_isSlopePowerSum_one_zero_I :
    ∃ P : TorusAlgebra (-Units.mk0 Complex.I Complex.I_ne_zero)
        (Units.mk0 Complex.I Complex.I_ne_zero),
      IsSlopePowerSum (-Units.mk0 Complex.I Complex.I_ne_zero)
        (Units.mk0 Complex.I Complex.I_ne_zero) (1, 0) P :=
  exists_isSlopePowerSum _ _ (by simp) fun j hj hj' h => by
    obtain rfl : j = 1 := le_antisymm (by simpa using hj') hj
    norm_num [Complex.I_sq] at h

/-- The zero vector has no element over the rationals either. -/
theorem not_isSlopePowerSum_zero_rat :
    ∀ P : TorusAlgebra (1 : ℚˣ) 1, ¬ IsSlopePowerSum (1 : ℚˣ) 1 0 P :=
  not_isSlopePowerSum_zero 1 1

open Braid Braid.ClosedBraid in
/-- The core decorated along `γ (1, 0)` has degree `γ₁₀` around the second circle: a functional
of the degrees around that circle takes the value `g γ₁₀` there. -/
theorem exists_degree_decorate_core (g : ℤ → ℚ) (hg : g 0 = 0) :
    ∃ Ψ : FramedSkeinAlgebra Surface.torusOrientation (1 : ℚ) 0 0 →ₗ[ℚ] ℚ,
      ∀ γ : SpecialLinearGroup (Fin 2) ℤ,
        Ψ (decorate (1 : ℚ) 0 0 γ
          (FramedAnnulus.closure 1 0 0 ([] : List (Fin (1 - 1) × Bool)))) = g (γ 1 0) := by
  have h0 := FramedSkein.exists_degree_functional
    (o := thickenedOrientation Surface.torusOrientation) (p := fun x => x.1.2)
    (continuous_snd.comp continuous_fst) g
  rw [hg] at h0
  obtain ⟨Ψ, hΨ⟩ := h0
  refine ⟨Ψ, fun γ => ?_⟩
  have hb := FramedAnnulus.isBandFamily_braidBands ([] : List (Fin (1 - 1) × Bool))
  rw [FramedAnnulus.closure, decorate_mk]
  refine (hΨ _ _ _ (fun _ => γ 1 0) fun i => ?_).trans ?_
  · set y : ℝ → ℝ := fun u =>
      (FramedAnnulus.braidBands ([] : List (Fin (1 - 1) × Bool)) i (u, 0)).1.2 with hy
    have hc : Continuous y := continuous_snd.comp (continuous_fst.comp
      ((hb.1 i).continuous.comp (Continuous.prodMk_left 0)))
    have hm : Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool)))
        (cycleMin (strandPerm ([] : List (Fin (1 - 1) × Bool))) i) = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
    refine ⟨fun u => (γ 1 0 : ℝ) * (2 * Real.pi * u) + (γ 1 1 : ℝ) * Real.arctan (y u),
      by fun_prop, fun u => ?_, fun u => ?_⟩
    · simp [slopeEmbedding, thickMatrix, axisAnnulus, hy, FramedAnnulus.braidBands,
        ClosedBraidBand.band, ClosedBraidBand.angle, hm, Circle.exp_add, Circle.exp_intCast_mul]
    · have hp : y (u + 1) = y u :=
        congrArg (fun q : (Circle × ℝ) × ℝ => q.1.2) (hb.2.1 i u 0)
      simp only [hp]
      ring
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool))) = 1 by decide, pow_one]

/-- Decoration reads the first column: `(1 0; 1 1)` does not decorate as the identity. -/
theorem decorate_shear_ne :
    decorate (1 : ℚ) 0 0 (⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ :
        SpecialLinearGroup (Fin 2) ℤ)
        (FramedAnnulus.closure 1 0 0 ([] : List (Fin (1 - 1) × Bool))) ≠
      decorate 1 0 0 1 (FramedAnnulus.closure 1 0 0 ([] : List (Fin (1 - 1) × Bool))) := by
  obtain ⟨Ψ, hΨ⟩ := exists_degree_decorate_core (fun k => if k = 1 then 1 else 0) (by simp)
  intro h
  have h' := (hΨ _).symm.trans ((congrArg Ψ h).trans (hΨ _))
  simp at h'

/-- The matrix `(1 0; 1 1)` moves the core decorated along the first axis. -/
theorem mappingClassMap_shear_ne :
    mappingClassMap (1 : ℚ) 0 0 (⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ :
        SpecialLinearGroup (Fin 2) ℤ)
        (decorate 1 0 0 1 (FramedAnnulus.closure 1 0 0 ([] : List (Fin (1 - 1) × Bool)))) ≠
      decorate 1 0 0 1 (FramedAnnulus.closure 1 0 0 ([] : List (Fin (1 - 1) × Bool))) := by
  intro h
  have e := mappingClassMap_decorate (a := (1 : ℚ)) (z := 0) (δ := 0) (⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩ :
    SpecialLinearGroup (Fin 2) ℤ) 1
    (FramedAnnulus.closure 1 0 0 ([] : List (Fin (1 - 1) × Bool)))
  exact decorate_shear_ne ((congrArg
    (fun g => decorate (1 : ℚ) 0 0 g
      (FramedAnnulus.closure 1 0 0 ([] : List (Fin (1 - 1) × Bool)))) (mul_one _)).symm.trans
    (e.symm.trans h))

/-- The core decorated along `γ (1, 0)` is the band over that curve which is vertical in the
thickened torus, the framing of the torus. -/
theorem decorate_core_eq_slopeBand (γ : SpecialLinearGroup (Fin 2) ℤ)
    (hγ : IsCoprime (γ 0 0) (γ 1 0)) :
    decorate a z δ γ (FramedAnnulus.closure a z δ ([] : List (Fin (1 - 1) × Bool))) =
      FramedSkein.mk _ a z δ (slopeBand (γ 0 0) (γ 1 0)) (isBandFamily_slopeBand hγ) := by
  obtain ⟨h, hcore⟩ := FramedAnnulus.closure_nil_eq_core a z δ
  rw [hcore, FramedSkein.mk_congr _ a z δ (hb' := isBandFamily_coreTurn 1 h) (mk_coreTurn_eq h),
    decorate_mk]
  refine FramedSkein.mk_congr _ a z δ
    (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_)
  funext p
  simp [coreTurn_one, slopeEmbedding, thickMatrix, axisAnnulus, FramedAnnulus.coreBand, slopeBand,
    Torus.slopeParam, ← Circle.exp_intCast_mul, mul_comm, mul_left_comm]
  constructor <;> congr 1 <;> ring

/-- For a primitive vector `x` the element `P_x` is the embedded curve of class `x`, framed by the
torus. -/
theorem IsSlopePowerSum.eq_slopeBand {p q : ℤ} (hpq : IsCoprime p q) {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s (p, q) P) :
    P = FramedSkein.mk _ _ _ _ (slopeBand p q) (isBandFamily_slopeBand hpq) := by
  obtain ⟨u, w, huw⟩ := hpq
  have hd : (!![p, -w; q, u] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two_of]; linear_combination huw
  have hex : IsSlopePowerSum v s (p, q)
      (decorate _ _ _ ⟨!![p, -w; q, u], hd⟩ (FramedAnnulus.powerSum v s 1)) :=
    ⟨h.1, ⟨!![p, -w; q, u], hd⟩, 1, one_pos, Prod.ext (one_mul p).symm (one_mul q).symm, rfl⟩
  rw [h.unique v s hex, FramedAnnulus.powerSum_one]
  exact decorate_core_eq_slopeBand _ _ _ _ ⟨u, w, huw⟩

/-- In the algebra `A` the elements `x` and `y` have the commutator `c w`. -/
def HasCommutator (A : AlgCat K) (c : K) (x y w : A) : Prop := x * y - y * x = c • w

/-- Where `s` has infinite order the commutator of `P_x` and `P_y` is `(s^D - s^(-D)) P_(x+y)`, for
the determinant `D` of `x` and `y`. -/
theorem IsSlopePowerSum.hasCommutator (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) {x y : ℤ × ℤ}
    {P Q S : TorusAlgebra v s} (hP : IsSlopePowerSum v s x P) (hQ : IsSlopePowerSum v s y Q)
    (hS : IsSlopePowerSum v s (x + y) S) :
    HasCommutator (TorusAlgebra v s) (((s ^ (x.1 * y.2 - x.2 * y.1) : Kˣ) : K) -
      ((s ^ (-(x.1 * y.2 - x.2 * y.1)) : Kˣ) : K)) P Q S :=
  (hP.commutator hs hQ).2 S hS

/-- There the elements of opposite vectors commute. -/
theorem IsSlopePowerSum.mul_comm_of_add_eq_zero (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    {x y : ℤ × ℤ} (hxy : x + y = 0) {P Q : TorusAlgebra v s} (hP : IsSlopePowerSum v s x P)
    (hQ : IsSlopePowerSum v s y Q) : P * Q = Q * P :=
  (hP.commutator hs hQ).1 hxy

/-- In characteristic zero and for `s` of infinite order the elements `P_x` generate `H`. -/
theorem adjoin_slopePowerSum_eq_top [CharZero K] (hs : ∀ n : ℤ, s ^ n = 1 → n = 0) :
    Algebra.adjoin K {P : TorusAlgebra v s | ∃ x, IsSlopePowerSum v s x P} = ⊤ := by
  obtain ⟨τ, hτ, htr, hblock⟩ := SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  exact SkeinStructure.Spanning.adjoin_isSlopePowerSum_eq_top v s τ hτ htr hblock hs

/-- For vectors of determinant `1` the commutator is `(s - s⁻¹) P_(x+y)` at all parameters.  With
the second link above the first its sign would change. -/
theorem IsSlopePowerSum.hasCommutator_of_det_eq_one {p q r w : ℤ} (h : p * w - q * r = 1)
    {P Q S : TorusAlgebra v s} (hP : IsSlopePowerSum v s (p, q) P)
    (hQ : IsSlopePowerSum v s (r, w) Q) (hS : IsSlopePowerSum v s (p + r, q + w) S) :
    HasCommutator (TorusAlgebra v s) ((s : K) - ↑s⁻¹) P Q S := by
  rw [hP.eq_slopeBand v s (SkeinStructure.isCoprime_of_det_eq_one h).1,
    hQ.eq_slopeBand v s (SkeinStructure.isCoprime_of_det_eq_one h).2,
    hS.eq_slopeBand v s (SkeinStructure.isCoprime_add_of_det_eq_one h)]
  exact SkeinStructure.slopeBand_commutator _ _ _ h

/-- At `v = -i`, `s = i` the curves along the axes have the commutator `2i P_(1,1)`. -/
theorem hasCommutator_at_I :
    ∀ P Q S : TorusAlgebra (-Units.mk0 Complex.I Complex.I_ne_zero)
        (Units.mk0 Complex.I Complex.I_ne_zero),
      IsSlopePowerSum _ _ (1, 0) P → IsSlopePowerSum _ _ (0, 1) Q → IsSlopePowerSum _ _ (1, 1) S →
      HasCommutator _ (2 * Complex.I) P Q S := fun P Q S hP hQ hS => by
  simpa [Units.val_inv_eq_inv_val, two_mul] using
    IsSlopePowerSum.hasCommutator_of_det_eq_one _ _ (by norm_num) hP hQ (by simpa using hS)

/-- There they do not commute. -/
theorem not_commute_at_I {P Q : TorusAlgebra (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.mk0 Complex.I Complex.I_ne_zero)} (hP : IsSlopePowerSum _ _ (1, 0) P)
    (hQ : IsSlopePowerSum _ _ (0, 1) Q) : P * Q ≠ Q * P := fun h => by
  obtain ⟨S, hS⟩ := exists_isSlopePowerSum (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.mk0 Complex.I Complex.I_ne_zero) (x := (1, 1)) (by simp) fun j hj hj' => by
      obtain rfl : j = 1 := le_antisymm (by simpa using hj') hj
      norm_num [Complex.I_sq]
  have h' := hasCommutator_at_I P Q S hP hQ hS
  rw [HasCommutator, h, sub_self, eq_comm, smul_eq_zero] at h'
  exact h'.elim (by norm_num) (hS.ne_zero_at_I rfl)

end Homfly.TorusAlgebra

end
