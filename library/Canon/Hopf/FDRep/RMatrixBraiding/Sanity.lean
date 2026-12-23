import Canon.Hopf.FDRep.RMatrixBraiding
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Hopf.RMatrixExamples
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the braiding determined by a universal R-matrix

The map `c_{X,Y}` is the action of `R` followed by the flip, so that it sends `x ⊗ y` to
`∑ bᵢ y ⊗ aᵢ x` for `R = ∑ aᵢ ⊗ bᵢ`, and the flip after it is the action of `R`.  The family
is natural and satisfies the two hexagon identities: it is the braiding of a braided monoidal
structure.  The double braiding `c_{Y,X} ∘ c_{X,Y}` is the action of `R₂₁ R`; it is the identity
for a triangular structure, which gives a symmetric monoidal category, and for a
finite-dimensional Hopf algebra only then.  For `R = 1 ⊗ 1` the braiding is the flip, and on
the regular representation it gives `R` back.

Sweedler's Hopf algebra with its triangular structures has a symmetric braiding, which is
never the flip.  The group algebra of `ℤ/3` with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, for a
root `ζ` of `X² + X + 1`, has a braiding that is not symmetric: it exchanges two eigenvectors
of `g` of eigenvalue `ζ` with the factor `ζ`; over the field with seven elements, with `ζ = 2`,
this is computed on an explicit eigenvector of the regular representation.
-/

namespace Hopf

namespace FDRep

namespace RMatrixBraidingSanity

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

section General

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- Link. The maps `c_{X,Y}` are the components of the braiding of the braided structure of
`R`. -/
theorem braidedCategory_braiding (hR : IsUniversalRMatrix k R) (X Y : FDRep k A) :
    (braidedCategory hR).braiding X Y = rMatrixBraiding hR X Y :=
  rfl

/-- Value. The linear map under `c_{X,Y}` is the action of `R` on `X ⊗ Y` followed by the
flip. -/
theorem rMatrixBraiding_hom_val (hR : IsUniversalRMatrix k R) (X Y : FDRep k A) :
    (rMatrixBraiding hR X Y).hom.1 =
      (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ tensorAction X Y R :=
  rfl

/-- Value. For `R = ∑ aᵢ ⊗ bᵢ` the map `c_{X,Y}` sends `x ⊗ y` to `∑ bᵢ y ⊗ aᵢ x`. -/
theorem rMatrixBraiding_hom_tmul {ι : Type*} (s : Finset ι) (a b : ι → A)
    (hR : IsUniversalRMatrix k (∑ i ∈ s, a i ⊗ₜ[k] b i)) (X Y : FDRep k A) (x : X.V) (y : Y.V) :
    (rMatrixBraiding hR X Y).hom.1 (x ⊗ₜ[k] y) = ∑ i ∈ s, Y.ρ (b i) y ⊗ₜ[k] X.ρ (a i) x := by
  rw [rMatrixBraiding_hom_val, LinearMap.comp_apply, map_sum, LinearMap.sum_apply, map_sum]
  rfl

/-- Value. The flip `σ_{Y,X}` after `c_{X,Y}` is the action of `R` on `X ⊗ Y`. -/
theorem comm_comp_rMatrixBraiding_hom (hR : IsUniversalRMatrix k R) (X Y : FDRep k A) :
    (TensorProduct.comm k Y.V X.V).toLinearMap ∘ₗ (rMatrixBraiding hR X Y).hom.1 =
      tensorAction X Y R := by
  have h : (TensorProduct.comm k Y.V X.V).toLinearMap ∘ₗ
      (TensorProduct.comm k X.V Y.V).toLinearMap = LinearMap.id := by
    ext x y
    rfl
  rw [rMatrixBraiding_hom_val, ← LinearMap.comp_assoc, h, LinearMap.id_comp]

/-- Value. For `R = ∑ aᵢ ⊗ bᵢ` the inverse of `c_{X,Y}` sends `y ⊗ x` to
`∑ S(aᵢ) x ⊗ bᵢ y`, where `S` is the antipode: the inverse of `R` is `(S ⊗ id)(R)`. -/
theorem rMatrixBraiding_inv_tmul {ι : Type*} (s : Finset ι) (a b : ι → A)
    (hR : IsUniversalRMatrix k (∑ i ∈ s, a i ⊗ₜ[k] b i)) (X Y : FDRep k A) (x : X.V) (y : Y.V) :
    (rMatrixBraiding hR X Y).inv.1 (y ⊗ₜ[k] x) =
      ∑ i ∈ s, X.ρ (antipode k (a i)) x ⊗ₜ[k] Y.ρ (b i) y := by
  have hinv : Ring.inverse (∑ i ∈ s, a i ⊗ₜ[k] b i) = ∑ i ∈ s, antipode k (a i) ⊗ₜ[k] b i := by
    rw [hR.inverse_eq_antipode_rTensor, map_sum]
    rfl
  change tensorAction X Y (Ring.inverse (∑ i ∈ s, a i ⊗ₜ[k] b i)) (x ⊗ₜ[k] y) = _
  rw [hinv, map_sum, LinearMap.sum_apply]
  rfl

/-- Property. The family `c` is natural in both representations. -/
theorem rMatrixBraiding_naturality (hR : IsUniversalRMatrix k R) {X X' Y Y' : FDRep k A}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (rMatrixBraiding hR X' Y').hom = (rMatrixBraiding hR X Y).hom ≫ (g ⊗ₘ f) :=
  @BraidedCategory.braiding_naturality _ _ _ (braidedCategory hR) _ _ _ _ f g

/-- Property. The first hexagon identity: `c_{X, Y ⊗ Z}` is `c_{X,Y}` followed by `c_{X,Z}`. -/
theorem rMatrixBraiding_hexagon_forward (hR : IsUniversalRMatrix k R) (X Y Z : FDRep k A) :
    (α_ X Y Z).hom ≫ (rMatrixBraiding hR X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (rMatrixBraiding hR X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (rMatrixBraiding hR X Z).hom :=
  (braidedCategory hR).hexagon_forward X Y Z

/-- Property. The second hexagon identity: `c_{X ⊗ Y, Z}` is `c_{Y,Z}` followed by
`c_{X,Z}`. -/
theorem rMatrixBraiding_hexagon_reverse (hR : IsUniversalRMatrix k R) (X Y Z : FDRep k A) :
    (α_ X Y Z).inv ≫ (rMatrixBraiding hR (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (rMatrixBraiding hR Y Z).hom ≫ (α_ X Z Y).inv ≫ (rMatrixBraiding hR X Z).hom ▷ Y :=
  (braidedCategory hR).hexagon_reverse X Y Z

/-- Property. With the family `c` the finite-dimensional representations form a braided
monoidal category. -/
theorem exists_braidedCategory (hR : IsUniversalRMatrix k R) :
    ∃ B : BraidedCategory (FDRep k A),
      ∀ X Y : FDRep k A, B.braiding X Y = rMatrixBraiding hR X Y :=
  ⟨braidedCategory hR, fun _ _ => rfl⟩

/-- Value. The double braiding `c_{Y,X} ∘ c_{X,Y}` is the action of `R₂₁ R` on `X ⊗ Y`. -/
theorem rMatrixBraiding_comp_val (hR : IsUniversalRMatrix k R) (X Y : FDRep k A) :
    ((rMatrixBraiding hR X Y).hom ≫ (rMatrixBraiding hR Y X).hom).1 =
      tensorAction X Y (TensorProduct.comm k A A R * R) :=
  braidMap_comp_braidMap R R X.ρ Y.ρ

/-- Property. For a triangular structure, `R₂₁ R = 1`, the braiding is symmetric:
`c_{Y,X} ∘ c_{X,Y}` is the identity of `X ⊗ Y`. -/
theorem rMatrixBraiding_comp_of_isTriangular (hR : IsTriangular k R) (X Y : FDRep k A) :
    (rMatrixBraiding hR.toIsUniversalRMatrix X Y).hom ≫
      (rMatrixBraiding hR.toIsUniversalRMatrix Y X).hom = 𝟙 (X ⊗ Y) := by
  apply hom_ext
  rw [rMatrixBraiding_comp_val, hR.flip_mul, map_one]
  rfl

/-- Property. For a triangular structure the family `c` is the braiding of a symmetric
monoidal category. -/
theorem exists_symmetricCategory_of_isTriangular (hR : IsTriangular k R) :
    ∃ S : SymmetricCategory (FDRep k A), ∀ X Y : FDRep k A,
      S.toBraidedCategory.braiding X Y = rMatrixBraiding hR.toIsUniversalRMatrix X Y :=
  ⟨{ braidedCategory hR.toIsUniversalRMatrix with
      symmetry := fun X Y => rMatrixBraiding_comp_of_isTriangular hR X Y }, fun _ _ => rfl⟩

/-- Property. Conversely, if the braiding of a finite-dimensional quasitriangular Hopf algebra
is symmetric then the structure is triangular: `R₂₁ R = 1`. -/
theorem isTriangular_of_rMatrixBraiding_comp [Module.Finite k A] (hR : IsUniversalRMatrix k R)
    (h : ∀ X Y : FDRep k A,
      (rMatrixBraiding hR X Y).hom ≫ (rMatrixBraiding hR Y X).hom = 𝟙 (X ⊗ Y)) :
    IsTriangular k R := by
  refine { hR with flip_mul := ?_ }
  have h1 := congrArg Subtype.val (h (regular k A) (regular k A))
  rw [rMatrixBraiding_comp_val] at h1
  exact extTensorRep_regular_injective (h1.trans (map_one _).symm)

/-- Value. For the trivial R-matrix `1 ⊗ 1` the braiding is the flip `x ⊗ y ↦ y ⊗ x`. -/
theorem rMatrixBraiding_one_tmul (h1 : IsUniversalRMatrix k (1 : A ⊗[k] A)) (X Y : FDRep k A)
    (x : X.V) (y : Y.V) :
    (rMatrixBraiding h1 X Y).hom.1 (x ⊗ₜ[k] y) = y ⊗ₜ[k] x := by
  rw [rMatrixBraiding_hom_val, map_one]
  rfl

/-- Value. On the regular representation the braiding gives the R-matrix back: it sends
`1 ⊗ 1` to the flip of `R`. -/
theorem rMatrixBraiding_regular [Module.Finite k A] (hR : IsUniversalRMatrix k R) :
    (rMatrixBraiding hR (regular k A) (regular k A)).hom.1
        (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1) =
      TensorProduct.comm k _ _
        (TensorProduct.map (regularEquiv k A).toLinearMap (regularEquiv k A).toLinearMap R) := by
  rw [rMatrixBraiding_hom_val, LinearMap.comp_apply]
  exact congrArg _ (extTensorRep_regular_apply R)

end General

section Sweedler

/-- Example. Sweedler's four-dimensional Hopf algebra over the rational numbers, which is
neither commutative nor cocommutative, with its triangular structure `R_α`: the braiding is
symmetric. -/
theorem rMatrixBraiding_comp_sweedler (a : ℚ) (X Y : FDRep ℚ (Sweedler ℚ)) :
    (rMatrixBraiding (Sweedler.isTriangular_rMatrix (show (2 : ℚ) * 2⁻¹ = 1 by norm_num)
        a).toIsUniversalRMatrix X Y).hom ≫
      (rMatrixBraiding (Sweedler.isTriangular_rMatrix (show (2 : ℚ) * 2⁻¹ = 1 by norm_num)
        a).toIsUniversalRMatrix Y X).hom = 𝟙 (X ⊗ Y) :=
  rMatrixBraiding_comp_of_isTriangular (Sweedler.isTriangular_rMatrix (by norm_num) a) X Y

/-- Counterexample. The flip alone is not the braiding of a Hopf algebra that is not
cocommutative: for no universal R-matrix of Sweedler's Hopf algebra is the braiding of the
regular representation with itself the flip. -/
theorem rMatrixBraiding_regular_sweedler_ne_flip {R : Sweedler ℚ ⊗[ℚ] Sweedler ℚ}
    (hR : IsUniversalRMatrix ℚ R) :
    (rMatrixBraiding hR (regular ℚ (Sweedler ℚ)) (regular ℚ (Sweedler ℚ))).hom.1 ≠
      (TensorProduct.comm ℚ _ _).toLinearMap := by
  intro h
  have h1 : (TensorProduct.comm ℚ _ _).toLinearMap ∘ₗ
        tensorRep (regular ℚ (Sweedler ℚ)).ρ (regular ℚ (Sweedler ℚ)).ρ Sweedler.x =
      tensorRep (regular ℚ (Sweedler ℚ)).ρ (regular ℚ (Sweedler ℚ)).ρ Sweedler.x ∘ₗ
        (TensorProduct.comm ℚ _ _).toLinearMap := by
    rw [← h]
    exact (rMatrixBraiding hR (regular ℚ (Sweedler ℚ)) (regular ℚ (Sweedler ℚ))).hom.2 Sweedler.x
  rw [tensorRep_eq_extTensorRep] at h1
  have h2 := (comm_comp_extTensorRep_flip (regular ℚ (Sweedler ℚ)).ρ (regular ℚ (Sweedler ℚ)).ρ
    (Coalgebra.comul (R := ℚ) (Sweedler.x : Sweedler ℚ))).trans h1.symm
  have h3 : extTensorRep (regular ℚ (Sweedler ℚ)).ρ (regular ℚ (Sweedler ℚ)).ρ
        (TensorProduct.comm ℚ _ _ (Coalgebra.comul (R := ℚ) (Sweedler.x : Sweedler ℚ))) =
      extTensorRep (regular ℚ (Sweedler ℚ)).ρ (regular ℚ (Sweedler ℚ)).ρ
        (Coalgebra.comul (R := ℚ) (Sweedler.x : Sweedler ℚ)) :=
    LinearMap.ext fun y => (TensorProduct.comm ℚ _ _).injective (LinearMap.congr_fun h2 y)
  exact Sweedler.comm_comul_x_ne one_ne_zero (extTensorRep_regular_injective h3)

end Sweedler

section CyclicThree

variable {k : Type u} {A : Type v} [Field k] [Invertible (3 : k)] [CommRing A] [HopfAlgebra k A]
  [Coalgebra.IsCocomm k A] {ζ : k} {g : A}

/-- Value. For the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a group-like element `g` of order
three, `ζ` a root of `X² + X + 1`, the braiding exchanges two eigenvectors of `g` of eigenvalue
`ζ` with the factor `ζ`. -/
theorem rMatrixBraiding_cyclicThree_eigen (hζ : ζ ^ 2 + ζ + 1 = 0) (hg : IsGroupLikeElem k g)
    (hg3 : g ^ 3 = 1) (X Y : FDRep k A) (x : X.V) (y : Y.V) (hx : X.ρ g x = ζ • x)
    (hy : Y.ρ g y = ζ • y) :
    (rMatrixBraiding (CyclicThree.isUniversalRMatrix_rMatrix hζ hg hg3) X Y).hom.1
      (x ⊗ₜ[k] y) = ζ • (y ⊗ₜ[k] x) := by
  have hP : tensorAction X Y (g ⊗ₜ[k] 1) (x ⊗ₜ[k] y) = ζ • (x ⊗ₜ[k] y) := by
    change X.ρ g x ⊗ₜ[k] Y.ρ 1 y = _
    rw [hx, map_one, TensorProduct.smul_tmul']
    rfl
  have hQ : tensorAction X Y (1 ⊗ₜ[k] g) (x ⊗ₜ[k] y) = ζ • (x ⊗ₜ[k] y) := by
    change X.ρ 1 x ⊗ₜ[k] Y.ρ g y = _
    rw [hy, map_one, TensorProduct.tmul_smul]
    rfl
  have h3 : (3 : k) * ζ = 1 + ζ + ζ ^ 2 + ζ + ζ ^ 2 * (ζ * ζ) + ζ * (ζ * ζ ^ 2) + ζ ^ 2 +
      ζ * (ζ ^ 2 * ζ) + ζ ^ 2 * (ζ ^ 2 * ζ ^ 2) := by
    linear_combination (-ζ ^ 4 + ζ ^ 3 - 3 * ζ ^ 2 + 2 * ζ - 1) * hζ
  have key : tensorAction X Y (CyclicThree.tensor k ζ g) (x ⊗ₜ[k] y) =
      ((3 : k) * ζ) • (x ⊗ₜ[k] y) := by
    rw [CyclicThree.tensor, CyclicThree.poly, h3]
    simp only [map_add, map_mul, map_smul, map_one, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, pow_two, hP, hQ,
      smul_smul, add_smul, one_smul]
    ring_nf
  rw [rMatrixBraiding_hom_val, LinearMap.comp_apply, CyclicThree.rMatrix, map_smul,
    LinearMap.smul_apply, key, smul_smul, ← mul_assoc, invOf_mul_self, one_mul, map_smul]
  rfl

end CyclicThree

section ZModSeven

/-- `2` is a root of `X² + X + 1` in the field with seven elements. -/
theorem two_sq_add_two_add_one : (2 : ZMod 7) ^ 2 + 2 + 1 = 0 := by decide

local instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance invertibleThree : Invertible (3 : ZMod 7) := ⟨5, by decide, by decide⟩

/-- Counterexample. The group algebra of `ℤ/3` over the field with seven elements, with the
R-matrix `⅓ ∑ 2^(-a b) g^a ⊗ g^b`: the braiding of the regular representation with itself is
not symmetric. -/
theorem rMatrixBraiding_comp_zmodSeven_ne :
    (rMatrixBraiding (CyclicThree.isUniversalRMatrix_rMatrix two_sq_add_two_add_one
        (CyclicThree.isGroupLikeElem_gen (ZMod 7)) (CyclicThree.gen_pow_three (ZMod 7)))
        (regular (ZMod 7) _) (regular (ZMod 7) _)).hom ≫
      (rMatrixBraiding (CyclicThree.isUniversalRMatrix_rMatrix two_sq_add_two_add_one
        (CyclicThree.isGroupLikeElem_gen (ZMod 7)) (CyclicThree.gen_pow_three (ZMod 7)))
        (regular (ZMod 7) _) (regular (ZMod 7) _)).hom ≠ 𝟙 _ := by
  intro h
  have h1 := congrArg Subtype.val h
  rw [rMatrixBraiding_comp_val] at h1
  have h2 : TensorProduct.comm (ZMod 7) _ _
        (CyclicThree.rMatrix (ZMod 7) 2 (CyclicThree.gen (ZMod 7))) *
      CyclicThree.rMatrix (ZMod 7) 2 (CyclicThree.gen (ZMod 7)) = 1 :=
    extTensorRep_regular_injective (h1.trans (map_one _).symm)
  exact CyclicThree.comm_rMatrix_mul_rMatrix_mul_self_ne_one (ZMod 7) two_sq_add_two_add_one
    (by rw [h2, one_mul])

/-- In the group algebra of `ℤ/3` over the field with seven elements, `1 + 4 g + 2 g²` is an
eigenvector of the multiplication by `g`, of eigenvalue `2`. -/
theorem gen_mul_eigenvector :
    CyclicThree.gen (ZMod 7) * (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) =
      (2 : ZMod 7) • (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) := by
  have h3 : CyclicThree.gen (ZMod 7) * CyclicThree.gen (ZMod 7) ^ 2 = 1 := by
    rw [← pow_succ']
    exact CyclicThree.gen_pow_three (ZMod 7)
  rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, ← pow_two, h3, smul_add,
    smul_add, smul_smul, smul_smul, show (2 : ZMod 7) * 4 = 1 from by decide,
    show (2 : ZMod 7) * 2 = 4 from by decide, one_smul]
  abel

/-- Value. In this example the braiding multiplies `x ⊗ x` by `2`, for the eigenvector
`x = 1 + 4 g + 2 g²` of `g` in the regular representation. -/
theorem rMatrixBraiding_zmodSeven_eigen :
    (rMatrixBraiding (CyclicThree.isUniversalRMatrix_rMatrix two_sq_add_two_add_one
        (CyclicThree.isGroupLikeElem_gen (ZMod 7)) (CyclicThree.gen_pow_three (ZMod 7)))
        (regular (ZMod 7) _) (regular (ZMod 7) _)).hom.1
      (regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
          (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) ⊗ₜ[ZMod 7]
        regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
          (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2)) =
      (2 : ZMod 7) •
        (regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
            (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) ⊗ₜ[ZMod 7]
          regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
            (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2)) := by
  have hm : (regular (ZMod 7) _).ρ (CyclicThree.gen (ZMod 7))
      (regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2)) =
      (2 : ZMod 7) • regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) := by
    rw [regular_ρ_apply, gen_mul_eigenvector, map_smul]
  exact rMatrixBraiding_cyclicThree_eigen two_sq_add_two_add_one
    (CyclicThree.isGroupLikeElem_gen _) (CyclicThree.gen_pow_three _) _ _ _ _ hm hm

end ZModSeven

end RMatrixBraidingSanity

end FDRep

end Hopf
