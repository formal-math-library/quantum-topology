import Canon.Hopf.FDRep.Braided
import Canon.Hopf.FDRep.Dual
import Canon.Lemmas.Checks.Hopf.Braidings
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.RMatrixExamples
import Mathlib.Algebra.Field.ZMod
import Canon.RingTheory.HopfAlgebra.Representation.Braided
import Canon.TensorCat.Ribbon

/-!
# Tests for the braiding and the twist of a ribbon Hopf algebra

The braiding of two representations is computed on pure tensors from a decomposition
`R = ∑ αᵢ ⊗ βᵢ`, and its inverse from `R⁻¹ = ∑ S(αᵢ) ⊗ βᵢ`.  On the regular representation it
gives `R` back, which is how the sources attach an R-matrix to a braiding.  The composite of two
braidings is the action of the monodromy `R₂₁ R`; the braiding is the flip for `R = 1 ⊗ 1` and
is symmetric for a triangular structure, and a symmetric braiding has a unitary R-matrix.  The
R-matrix `R₂₁⁻¹` gives the inverse braiding.  The triangular structure
`½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` of a group-like involution gives the sign rule of super
vector spaces, and the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a group-like element of order three
exchanges two eigenvectors of eigenvalue `ζ` with the factor `ζ`, which is also their twist;
over the field with seven elements, with `ζ = 2`, this is computed on an explicit eigenvector.
Sweedler's Hopf algebra with its triangular structures has a symmetric braiding, which is never
the flip.  The Drinfeld double of a finite-dimensional Hopf algebra gives its canonical R-matrix
back on the regular representation; for the double of a group algebra the twist of the Drinfeld
element is a ribbon structure, and the braiding is not symmetric when the group is not abelian.

Every braiding on the representations of a finite-dimensional Hopf algebra is that of exactly one
R-matrix, and the symmetric ones are those of the triangular structures.  The braided and balanced
categories `HopfAlgebra.BraidedFDRep` and `HopfAlgebra.BalancedFDRep` are the same ones.

The twist of a ribbon element `v` acts as `v⁻¹` and its inverse as `v`; it is natural, it
satisfies the balancing axiom for the braiding of `R` and it is compatible with duals, so it is a
ribbon structure.  With the reverse braiding, the inverse twist, the action of `v` itself, is a
ribbon structure too: the mirror one.  For `v = 1` the twist is the identity.
-/

namespace Hopf

namespace FDRep

namespace BraidedSanity

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

section Braiding

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- Value. The linear map under the braiding is the action of `R` followed by the flip. -/
theorem braiding_hom_val (hR : IsUniversalRMatrix k R) (M N : FDRep k A) :
    ((braidedCategory hR).braiding M N).hom.1 =
      (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ tensorAction M N R :=
  rfl

/-- Value. A pure tensor `a ⊗ b` acts on `m ⊗ n` as `a m ⊗ b n`. -/
theorem tensorAction_tmul_tmul (M N : FDRep k A) (a b : A) (m : M.V) (n : N.V) :
    tensorAction M N (a ⊗ₜ[k] b) (m ⊗ₜ[k] n) = M.ρ a m ⊗ₜ[k] N.ρ b n :=
  rfl

/-- Value. For `R = ∑ αᵢ ⊗ βᵢ` the braiding sends `m ⊗ n` to `∑ βᵢ n ⊗ αᵢ m`. -/
theorem braiding_hom_tmul {ι : Type*} (s : Finset ι) (α β : ι → A)
    (hR : IsUniversalRMatrix k (∑ i ∈ s, α i ⊗ₜ[k] β i)) (M N : FDRep k A) (m : M.V) (n : N.V) :
    ((braidedCategory hR).braiding M N).hom.1 (m ⊗ₜ[k] n) =
      ∑ i ∈ s, N.ρ (β i) n ⊗ₜ[k] M.ρ (α i) m := by
  rw [braiding_hom_val, LinearMap.comp_apply, map_sum, LinearMap.sum_apply, map_sum]
  rfl

/-- Value. For `R = ∑ αᵢ ⊗ βᵢ` the inverse of the braiding sends `n ⊗ m` to
`∑ S(αᵢ) m ⊗ βᵢ n`: the inverse of `R` is `(S ⊗ id)(R)`. -/
theorem braiding_inv_tmul {ι : Type*} (s : Finset ι) (α β : ι → A)
    (hR : IsUniversalRMatrix k (∑ i ∈ s, α i ⊗ₜ[k] β i)) (M N : FDRep k A) (m : M.V) (n : N.V) :
    ((braidedCategory hR).braiding M N).inv.1 (n ⊗ₜ[k] m) =
      ∑ i ∈ s, M.ρ (antipode k (α i)) m ⊗ₜ[k] N.ρ (β i) n := by
  have hinv : Ring.inverse (∑ i ∈ s, α i ⊗ₜ[k] β i) =
      ∑ i ∈ s, antipode k (α i) ⊗ₜ[k] β i := by
    rw [hR.inverse_eq_antipode_rTensor, map_sum]
    rfl
  change tensorAction M N (Ring.inverse (∑ i ∈ s, α i ⊗ₜ[k] β i)) (m ⊗ₜ[k] n) = _
  rw [hinv, map_sum, LinearMap.sum_apply]
  rfl

/-- Property. The braiding is a morphism of representations: it commutes with the action of
every element of `A` on the two tensor products. -/
theorem braiding_hom_comm (hR : IsUniversalRMatrix k R) (M N : FDRep k A) (a : A) :
    ((braidedCategory hR).braiding M N).hom.1 ∘ₗ (M ⊗ N).ρ a =
      (N ⊗ M).ρ a ∘ₗ ((braidedCategory hR).braiding M N).hom.1 :=
  ((braidedCategory hR).braiding M N).hom.2 a

/-- Value. The composite of the braidings `c_{M,N}` and `c_{N,M}` is the action of the
monodromy `R₂₁ R` on `M ⊗ N`. -/
theorem braiding_comp_braiding_val (hR : IsUniversalRMatrix k R) (M N : FDRep k A) :
    (((braidedCategory hR).braiding M N).hom ≫ ((braidedCategory hR).braiding N M).hom).1 =
      tensorAction M N (TensorProduct.comm k A A R * R) :=
  braidMap_comp_braidMap R R M.ρ N.ρ

/-- Property. For a triangular structure the braiding is symmetric. -/
theorem braiding_comp_braiding_of_isTriangular (hR : IsTriangular k R) (M N : FDRep k A) :
    ((braidedCategory hR.toIsUniversalRMatrix).braiding M N).hom ≫
      ((braidedCategory hR.toIsUniversalRMatrix).braiding N M).hom = 𝟙 (M ⊗ N) := by
  apply hom_ext
  rw [braiding_comp_braiding_val, hR.flip_mul, map_one]
  rfl

/-- Value. The braiding of the trivial R-matrix `1 ⊗ 1` is the flip `m ⊗ n ↦ n ⊗ m`. -/
theorem braiding_one_tmul (h1 : IsUniversalRMatrix k (1 : A ⊗[k] A)) (M N : FDRep k A)
    (m : M.V) (n : N.V) :
    ((braidedCategory h1).braiding M N).hom.1 (m ⊗ₜ[k] n) = n ⊗ₜ[k] m := by
  rw [braiding_hom_val, map_one]
  rfl

/-- Value. The orbit maps: a two-tensor `X` sends `m ⊗ n` to the image of `X` under
`a ⊗ b ↦ a m ⊗ b n`. -/
theorem tensorAction_apply_tmul (M N : FDRep k A) (X : A ⊗[k] A) (m : M.V) (n : N.V) :
    tensorAction M N X (m ⊗ₜ[k] n) =
      TensorProduct.map (M.ρ.toLinearMap.flip m) (N.ρ.toLinearMap.flip n) X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add]

/-- Value. On the regular representation the braiding gives the R-matrix back: it sends
`1 ⊗ 1` to the flip of `R`.  This is how a braiding on the category of modules determines its
R-matrix. -/
theorem braiding_regular [Module.Finite k A] (hR : IsUniversalRMatrix k R) :
    ((braidedCategory hR).braiding (regular k A) (regular k A)).hom.1
        (regularEquiv k A 1 ⊗ₜ[k] regularEquiv k A 1) =
      TensorProduct.comm k _ _
        (TensorProduct.map (regularEquiv k A).toLinearMap (regularEquiv k A).toLinearMap R) := by
  rw [braiding_hom_val, LinearMap.comp_apply, tensorAction_apply_tmul]
  have h : (regular k A).ρ.toLinearMap.flip (regularEquiv k A 1) =
      (regularEquiv k A).toLinearMap := by
    refine LinearMap.ext fun a => ?_
    change (regular k A).ρ a (regularEquiv k A 1) = regularEquiv k A a
    rw [regular_ρ_apply, mul_one]
  rw [h]
  rfl

/-- Property. The braiding of the universal R-matrix `R₂₁⁻¹` is the inverse braiding:
`c'_{M,N} = (c_{N,M})⁻¹`. -/
theorem braiding_comm_inverse (hR : IsUniversalRMatrix k R)
    (hR' : IsUniversalRMatrix k (TensorProduct.comm k A A (Ring.inverse R))) (M N : FDRep k A) :
    ((braidedCategory hR').braiding M N).hom = ((braidedCategory hR).braiding N M).inv :=
  hom_ext (comm_comp_extTensorRep_flip M.ρ N.ρ (Ring.inverse R))

/-- Property. If the braiding of a finite-dimensional quasitriangular Hopf algebra is symmetric
then the R-matrix is unitary: `R₂₁ R = 1`. -/
theorem comm_mul_eq_one_of_symmetric [Module.Finite k A] (hR : IsUniversalRMatrix k R)
    (h : ∀ M N : FDRep k A, ((braidedCategory hR).braiding M N).hom ≫
      ((braidedCategory hR).braiding N M).hom = 𝟙 (M ⊗ N)) :
    TensorProduct.comm k A A R * R = 1 := by
  have h1 := congrArg Subtype.val (h (regular k A) (regular k A))
  rw [braiding_comp_braiding_val] at h1
  exact extTensorRep_regular_injective (h1.trans (map_one _).symm)

/-- Property. Braidings and R-matrices: every braiding on the representations of a
finite-dimensional Hopf algebra is that of a universal R-matrix, and of exactly one. -/
theorem existsUnique_eq_braidedCategory [Module.Finite k A] (b : BraidedCategory (FDRep k A)) :
    ∃! R : A ⊗[k] A, ∃ hR : IsUniversalRMatrix k R, b = braidedCategory hR := by
  obtain ⟨R, ⟨hR, h⟩, hu⟩ := Checks.Braidings.existsUnique_braiding_val_eq b
  have hext (b' : BraidedCategory (FDRep k A)) (h : b.braiding = b'.braiding) : b = b' := by
    cases b
    cases b'
    cases h
    rfl
  refine ⟨R, ⟨hR, hext _ (funext fun M => funext fun N => Iso.ext (hom_ext (h M N)))⟩, ?_⟩
  rintro S ⟨hS, rfl⟩
  exact hu S ⟨hS, fun M N => rfl⟩

/-- Property. Symmetric braidings and triangular structures: the symmetric braidings among them are
those of the triangular structures. -/
theorem existsUnique_eq_braidedCategory_of_symmetric [Module.Finite k A]
    (b : SymmetricCategory (FDRep k A)) :
    ∃! R : A ⊗[k] A, ∃ hR : IsTriangular k R,
      b.toBraidedCategory = braidedCategory hR.toIsUniversalRMatrix := by
  obtain ⟨R, ⟨hR, hb⟩, hu⟩ := existsUnique_eq_braidedCategory b.toBraidedCategory
  refine ⟨R, ⟨{ hR with flip_mul := comm_mul_eq_one_of_symmetric hR fun M N => ?_ }, hb⟩,
    fun S ⟨hS, h⟩ => hu S ⟨hS.toIsUniversalRMatrix, h⟩⟩
  rw [← hb]
  exact b.symmetry M N

end Braiding

section Agreement

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The same space with the same action: a representation in the record `HopfAlgebra.FDRep` as an
object of `Hopf.FDRep`. -/
def ofRecord (X : HopfAlgebra.FDRep k A) : FDRep k A := ⟨X.carrier, X.ρ⟩

/-- Agreement with the braided category `HopfAlgebra.BraidedFDRep`, whose objects are the same
representations in another record: the tensor products and the braidings are the same. -/
theorem braiding_ofRecord (hR : IsUniversalRMatrix k R) (hR' : HopfAlgebra.IsQuasitriangular R)
    (X Y : HopfAlgebra.BraidedFDRep hR') :
    ofRecord (X ⊗ Y : HopfAlgebra.BraidedFDRep hR') = ofRecord X ⊗ ofRecord Y ∧
      HopfAlgebra.FDRep.Hom.toLinearMap (β_ X Y).hom =
        ((braidedCategory hR).braiding (ofRecord X) (ofRecord Y)).hom.1 :=
  ⟨rfl, rfl⟩

/-- Agreement with the balanced category `HopfAlgebra.BalancedFDRep`: the twists are the same. -/
theorem twist_ofRecord (hv : IsRibbonElement k R v) (hv' : HopfAlgebra.IsRibbon R v)
    (X : HopfAlgebra.BalancedFDRep hv') :
    HopfAlgebra.FDRep.Hom.toLinearMap (BalancedCategory.twist X).hom =
      ((twist hv).hom.app (ofRecord X)).1 := by
  change (ofRecord X).ρ ↑hv'.isUnit.unit⁻¹ = (ofRecord X).ρ (Ring.inverse v)
  rw [← Ring.inverse_unit, IsUnit.unit_spec]

end Agreement

section Super

variable {k : Type u} {A : Type v} [Field k] [Invertible (2 : k)] [CommRing A] [HopfAlgebra k A]
  [Coalgebra.IsCocomm k A] {g : A}

/-- Value. The triangular structure `½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` of a group-like
involution `g` sends `m ⊗ n` to `½ (m ⊗ n + m ⊗ g n + g m ⊗ n - g m ⊗ g n)`, flipped. -/
theorem braiding_bicharacter_tmul (hg : IsGroupLikeElem k g) (hg2 : g * g = 1) (M N : FDRep k A)
    (m : M.V) (n : N.V) :
    ((braidedCategory (Bicharacter.isTriangular_rMatrix_self hg hg2).toIsUniversalRMatrix).braiding
      M N).hom.1 (m ⊗ₜ[k] n) =
      (⅟2 : k) • (n ⊗ₜ[k] m + N.ρ g n ⊗ₜ[k] m + n ⊗ₜ[k] M.ρ g m - N.ρ g n ⊗ₜ[k] M.ρ g m) := by
  rw [braiding_hom_val, LinearMap.comp_apply, Bicharacter.rMatrix, Bicharacter.tensor]
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply]
  have h1 : M.ρ 1 m = m := by rw [map_one]; rfl
  have h2 : N.ρ 1 n = n := by rw [map_one]; rfl
  change (⅟2 : k) • (N.ρ 1 n ⊗ₜ[k] M.ρ 1 m + N.ρ g n ⊗ₜ[k] M.ρ 1 m + N.ρ 1 n ⊗ₜ[k] M.ρ g m -
    N.ρ g n ⊗ₜ[k] M.ρ g m) = _
  rw [h1, h2]

/-- Value. The sign rule of super vector spaces: with this triangular structure the braiding
exchanges two odd vectors, on which `g` acts as `-1`, with the sign `-1`. -/
theorem braiding_bicharacter_odd_odd (hg : IsGroupLikeElem k g) (hg2 : g * g = 1)
    (M N : FDRep k A) (m : M.V) (n : N.V) (hm : M.ρ g m = -m) (hn : N.ρ g n = -n) :
    ((braidedCategory (Bicharacter.isTriangular_rMatrix_self hg hg2).toIsUniversalRMatrix).braiding
      M N).hom.1 (m ⊗ₜ[k] n) = -(n ⊗ₜ[k] m) := by
  rw [braiding_bicharacter_tmul hg hg2, hm, hn]
  simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  rw [show n ⊗ₜ[k] m + -(n ⊗ₜ[k] m) + -(n ⊗ₜ[k] m) - n ⊗ₜ[k] m = (2 : k) • -(n ⊗ₜ[k] m) by
    rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]

/-- Value. An even vector, fixed by `g`, is exchanged with every vector without a sign. -/
theorem braiding_bicharacter_even (hg : IsGroupLikeElem k g) (hg2 : g * g = 1)
    (M N : FDRep k A) (m : M.V) (n : N.V) (hm : M.ρ g m = m) :
    ((braidedCategory (Bicharacter.isTriangular_rMatrix_self hg hg2).toIsUniversalRMatrix).braiding
      M N).hom.1 (m ⊗ₜ[k] n) = n ⊗ₜ[k] m := by
  rw [braiding_bicharacter_tmul hg hg2, hm]
  rw [show n ⊗ₜ[k] m + N.ρ g n ⊗ₜ[k] m + n ⊗ₜ[k] m - N.ρ g n ⊗ₜ[k] m = (2 : k) • (n ⊗ₜ[k] m) by
    rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]

end Super

section Sweedler

/-- Example. Sweedler's four-dimensional Hopf algebra over the rational numbers, which is
neither commutative nor cocommutative, with its triangular structure `R_α`: the braiding is
symmetric. -/
theorem braiding_comp_braiding_sweedler (a : ℚ) (M N : FDRep ℚ (Sweedler ℚ)) :
    ((braidedCategory (Sweedler.isTriangular_rMatrix (show (2 : ℚ) * 2⁻¹ = 1 by norm_num)
        a).toIsUniversalRMatrix).braiding M N).hom ≫
      ((braidedCategory (Sweedler.isTriangular_rMatrix (show (2 : ℚ) * 2⁻¹ = 1 by norm_num)
        a).toIsUniversalRMatrix).braiding N M).hom = 𝟙 (M ⊗ N) :=
  braiding_comp_braiding_of_isTriangular (Sweedler.isTriangular_rMatrix (by norm_num) a) M N

/-- Counterexample. The flip alone is not a braiding for a Hopf algebra that is not
cocommutative: for no universal R-matrix of Sweedler's Hopf algebra is the braiding of the
regular representation with itself the flip. -/
theorem braiding_regular_sweedler_ne_flip {R : Sweedler ℚ ⊗[ℚ] Sweedler ℚ}
    (hR : IsUniversalRMatrix ℚ R) :
    ((braidedCategory hR).braiding (regular ℚ (Sweedler ℚ)) (regular ℚ (Sweedler ℚ))).hom.1 ≠
      (TensorProduct.comm ℚ _ _).toLinearMap := by
  intro h
  have h1 : (TensorProduct.comm ℚ _ _).toLinearMap ∘ₗ
        tensorRep (regular ℚ (Sweedler ℚ)).ρ (regular ℚ (Sweedler ℚ)).ρ Sweedler.x =
      tensorRep (regular ℚ (Sweedler ℚ)).ρ (regular ℚ (Sweedler ℚ)).ρ Sweedler.x ∘ₗ
        (TensorProduct.comm ℚ _ _).toLinearMap := by
    rw [← h]
    exact braiding_hom_comm hR (regular ℚ (Sweedler ℚ)) (regular ℚ (Sweedler ℚ)) Sweedler.x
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

section Twist

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- Value. The twist of a representation is the action of the inverse of the ribbon
element. -/
theorem twist_hom_app_apply (hv : IsRibbonElement k R v) (M : FDRep k A) (m : M.V) :
    ((twist hv).hom.app M).1 m = M.ρ (Ring.inverse v) m :=
  rfl

/-- Value. The inverse of the twist of a representation is the action of the ribbon element
itself. -/
theorem twist_inv_app_apply (hv : IsRibbonElement k R v) (M : FDRep k A) (m : M.V) :
    ((twist hv).inv.app M).1 m = M.ρ v m :=
  rfl

/-- Property. The twist is natural: it commutes with every morphism of representations. -/
theorem twist_naturality (hv : IsRibbonElement k R v) {M N : FDRep k A} (f : M ⟶ N) :
    f ≫ (twist hv).hom.app N = (twist hv).hom.app M ≫ f :=
  (twist hv).hom.naturality f

/-- Value. On the regular representation the twist sends `1` to `v⁻¹`. -/
theorem twist_regular [Module.Finite k A] (hv : IsRibbonElement k R v) :
    ((twist hv).hom.app (regular k A)).1 (regularEquiv k A 1) =
      regularEquiv k A (Ring.inverse v) := by
  rw [twist_hom_app_apply, regular_ρ_apply, mul_one]

/-- Property. The balancing axiom: the twist of a tensor product is the double braiding
followed by the twists of the factors, `θ_{M ⊗ N} = (θ_M ⊗ θ_N) ∘ c_{N,M} ∘ c_{M,N}`, for the
braiding of the R-matrix. -/
theorem isTwist_twist (hv : IsRibbonElement k R v) :
    @TensorCat.IsTwist (FDRep k A) _ _ (braidedCategory hv.toIsUniversalRMatrix) (twist hv) :=
  fun M N => hom_ext (hv.tensorRep_inverse M.ρ N.ρ)

/-- Property. The twist of a ribbon element is a ribbon structure: it satisfies the balancing
axiom and the twist of a dual is the dual of the twist. -/
theorem isRibbon_twist (hv : IsRibbonElement k R v) :
    @TensorCat.IsRibbon (FDRep k A) _ _ (braidedCategory hv.toIsUniversalRMatrix) _ (twist hv) :=
  ⟨isTwist_twist hv, fun M => hom_ext ((rightAdjointMate_val _).trans
    (hv.dualRep_inverse M.ρ).symm)⟩

/-- Property. The mirror ribbon structure: for the reverse braiding `(c_{N,M})⁻¹` the inverse
twist, the action of the ribbon element `v` itself, satisfies the balancing axiom and is
compatible with duals. -/
theorem isRibbon_twist_symm_reverseBraiding (hv : IsRibbonElement k R v) :
    @TensorCat.IsRibbon (FDRep k A) _ _
      (@reverseBraiding (FDRep k A) _ _ (braidedCategory hv.toIsUniversalRMatrix)) _
      (twist hv).symm := by
  let _ := braidedCategory hv.toIsUniversalRMatrix
  refine ⟨fun M N => ?_, fun M => ?_⟩
  · change (twist hv).inv.app (M ⊗ N) =
      (β_ N M).inv ≫ (β_ M N).inv ≫ ((twist hv).inv.app M ⊗ₘ (twist hv).inv.app N)
    have h := isTwist_twist hv M N
    have key : ((β_ N M).inv ≫ (β_ M N).inv) ≫ (twist hv).hom.app (M ⊗ N) =
        ((twist hv).hom.app M ⊗ₘ (twist hv).hom.app N) := by
      rw [h, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    have hn : ((β_ N M).inv ≫ (β_ M N).inv) ≫ (twist hv).hom.app (M ⊗ N) =
        (twist hv).hom.app (M ⊗ N) ≫ (β_ N M).inv ≫ (β_ M N).inv :=
      (twist hv).hom.naturality ((β_ N M).inv ≫ (β_ M N).inv)
    rw [← cancel_epi ((twist hv).hom.app (M ⊗ N)), Iso.hom_inv_id_app, ← Category.assoc,
      ← Category.assoc, Category.assoc ((twist hv).hom.app (M ⊗ N)), ← hn, key,
      tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    exact (id_tensorHom_id M N).symm
  · change rightAdjointMate ((twist hv).inv.app M) = (twist hv).inv.app Mᘁ
    have h : rightAdjointMate ((twist hv).hom.app M) = (twist hv).hom.app Mᘁ :=
      (isRibbon_twist hv).2 M
    rw [← cancel_epi ((twist hv).hom.app Mᘁ), Iso.hom_inv_id_app, ← h, ← comp_rightAdjointMate,
      Iso.inv_hom_id_app]
    exact rightAdjointMate_id

/-- Value. For a triangular structure and the ribbon element `1` the twist is the identity. -/
theorem twist_one_app (h1 : IsRibbonElement k R (1 : A)) (M : FDRep k A) :
    (twist h1).hom.app M = 𝟙 M := by
  apply hom_ext
  refine LinearMap.ext fun m => ?_
  rw [twist_hom_app_apply, Ring.inverse_one, map_one]
  rfl

end Twist

section CyclicThreeValues

variable {k : Type u} {A : Type v} [Field k] [Invertible (3 : k)] [CommRing A] [HopfAlgebra k A]
  [Coalgebra.IsCocomm k A] {ζ : k} {g : A}

/-- Value. For the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of a group-like element `g` of order
three, `ζ` a root of `X² + X + 1`, the braiding exchanges two eigenvectors of `g` of eigenvalue
`ζ` with the factor `ζ`. -/
theorem braiding_cyclicThree_eigen (hζ : ζ ^ 2 + ζ + 1 = 0) (hg : IsGroupLikeElem k g)
    (hg3 : g ^ 3 = 1) (M N : FDRep k A) (m : M.V) (n : N.V) (hm : M.ρ g m = ζ • m)
    (hn : N.ρ g n = ζ • n) :
    ((braidedCategory (CyclicThree.isUniversalRMatrix_rMatrix hζ hg hg3)).braiding M N).hom.1
      (m ⊗ₜ[k] n) = ζ • (n ⊗ₜ[k] m) := by
  have hP : tensorAction M N (g ⊗ₜ[k] 1) (m ⊗ₜ[k] n) = ζ • (m ⊗ₜ[k] n) := by
    change M.ρ g m ⊗ₜ[k] N.ρ 1 n = _
    rw [hm, map_one, TensorProduct.smul_tmul']
    rfl
  have hQ : tensorAction M N (1 ⊗ₜ[k] g) (m ⊗ₜ[k] n) = ζ • (m ⊗ₜ[k] n) := by
    change M.ρ 1 m ⊗ₜ[k] N.ρ g n = _
    rw [hn, map_one, TensorProduct.tmul_smul]
    rfl
  have h3 : (3 : k) * ζ = 1 + ζ + ζ ^ 2 + ζ + ζ ^ 2 * (ζ * ζ) + ζ * (ζ * ζ ^ 2) + ζ ^ 2 +
      ζ * (ζ ^ 2 * ζ) + ζ ^ 2 * (ζ ^ 2 * ζ ^ 2) := by
    linear_combination (-ζ ^ 4 + ζ ^ 3 - 3 * ζ ^ 2 + 2 * ζ - 1) * hζ
  have key : tensorAction M N (CyclicThree.tensor k ζ g) (m ⊗ₜ[k] n) =
      ((3 : k) * ζ) • (m ⊗ₜ[k] n) := by
    rw [CyclicThree.tensor, CyclicThree.poly, h3]
    simp only [map_add, map_mul, map_smul, map_one, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, pow_two, hP, hQ,
      smul_smul, add_smul, one_smul]
    ring_nf
  rw [braiding_hom_val, LinearMap.comp_apply, CyclicThree.rMatrix, map_smul,
    LinearMap.smul_apply, key, smul_smul, ← mul_assoc, invOf_mul_self, one_mul, map_smul]
  rfl

/-- Value. In the same Hopf algebra, whose Drinfeld element is a ribbon element, the twist
multiplies an eigenvector of `g` of eigenvalue `ζ` by `ζ`, the factor of its braiding with
itself, while the ribbon element multiplies it by `ζ² = ζ⁻¹`. -/
theorem twist_cyclicThree_eigen (hζ : ζ ^ 2 + ζ + 1 = 0) (hg : IsGroupLikeElem k g)
    (hg3 : g ^ 3 = 1) (M : FDRep k A) (m : M.V) (hm : M.ρ g m = ζ • m) :
    ((twist ((CyclicThree.isUniversalRMatrix_rMatrix hζ hg hg3).isRibbonElement_drinfeldElement
        (fun _ => mul_comm _ _)
        (CyclicThree.antipode_drinfeldElement_rMatrix ζ hg hg3))).hom.app M).1 m = ζ • m ∧
      M.ρ (drinfeldElement k (CyclicThree.rMatrix k ζ g)) m = ζ ^ 2 • m := by
  have hv := (CyclicThree.isUniversalRMatrix_rMatrix hζ hg hg3).isRibbonElement_drinfeldElement
    (fun _ => mul_comm _ _) (CyclicThree.antipode_drinfeldElement_rMatrix ζ hg hg3)
  have h1 : M.ρ (drinfeldElement k (CyclicThree.rMatrix k ζ g)) m = ζ ^ 2 • m := by
    have h3 : (⅟3 : k) * (1 + 2 * ζ ^ 2 + (2 + ζ) * (ζ + ζ * ζ)) = ζ ^ 2 := by
      have h : (1 : k) + 2 * ζ ^ 2 + (2 + ζ) * (ζ + ζ * ζ) = 3 * ζ ^ 2 := by
        linear_combination (ζ + 1) * hζ
      rw [h, ← mul_assoc, invOf_mul_self, one_mul]
    have hg2m : M.ρ (g ^ 2) m = (ζ * ζ) • m := by
      rw [pow_two, map_mul, Module.End.mul_apply, hm, map_smul, hm, smul_smul]
    calc M.ρ (drinfeldElement k (CyclicThree.rMatrix k ζ g)) m
        = ((⅟3 : k) * (1 + 2 * ζ ^ 2 + (2 + ζ) * (ζ + ζ * ζ))) • m := by
          rw [CyclicThree.drinfeldElement_rMatrix ζ hg hg3, map_smul, map_add, map_smul,
            map_smul, map_add, map_one, LinearMap.smul_apply, LinearMap.add_apply,
            LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.add_apply, hm, hg2m,
            Module.End.one_apply]
          module
      _ = ζ ^ 2 • m := by rw [h3]
  refine ⟨?_, h1⟩
  have h2 : M.ρ (Ring.inverse (drinfeldElement k (CyclicThree.rMatrix k ζ g)))
      (M.ρ (drinfeldElement k (CyclicThree.rMatrix k ζ g)) m) = m := by
    rw [← Module.End.mul_apply, ← map_mul, Ring.inverse_mul_cancel _ hv.isUnit_ribbon, map_one]
    rfl
  rw [h1, map_smul] at h2
  have hζ3 : ζ * ζ ^ 2 = 1 := by linear_combination (ζ - 1) * hζ
  rw [twist_hom_app_apply]
  calc M.ρ (Ring.inverse (drinfeldElement k (CyclicThree.rMatrix k ζ g))) m
      = (ζ * ζ ^ 2) • M.ρ (Ring.inverse (drinfeldElement k (CyclicThree.rMatrix k ζ g))) m := by
        rw [hζ3, one_smul]
    _ = ζ • m := by rw [mul_smul, h2]

end CyclicThreeValues

section CyclicThree

variable {k : Type u} [Field k] [Invertible (3 : k)] {ζ : k}

/-- Counterexample. The braiding of the group algebra of `ℤ/3` with the R-matrix
`⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, for a root `ζ` of `X² + X + 1`, is not symmetric: on the tensor
square of the regular representation the double braiding is not the identity. -/
theorem braiding_comp_braiding_cyclicThree_ne (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ((braidedCategory (CyclicThree.isRibbonElement_drinfeldElement k
        hζ).toIsUniversalRMatrix).braiding (regular k _) (regular k _)).hom ≫
      ((braidedCategory (CyclicThree.isRibbonElement_drinfeldElement k
        hζ).toIsUniversalRMatrix).braiding (regular k _) (regular k _)).hom ≠ 𝟙 _ := by
  intro h
  have h1 := congrArg Subtype.val h
  rw [braiding_comp_braiding_val] at h1
  have h2 : TensorProduct.comm k _ _ (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) *
      CyclicThree.rMatrix k ζ (CyclicThree.gen k) = 1 :=
    extTensorRep_regular_injective (h1.trans (map_one _).symm)
  exact CyclicThree.comm_rMatrix_mul_rMatrix_mul_self_ne_one k hζ (by rw [h2, one_mul])

/-- Counterexample. For this ribbon Hopf algebra the action of the ribbon element itself, the
inverse of the twist, does not satisfy the balancing axiom: the sign of the exponent in the
twist cannot be changed. -/
theorem not_isTwist_twist_symm_cyclicThree (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ¬ @TensorCat.IsTwist (FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3)))) _ _
      (braidedCategory (CyclicThree.isRibbonElement_drinfeldElement k hζ).toIsUniversalRMatrix)
      (twist (CyclicThree.isRibbonElement_drinfeldElement k hζ)).symm := by
  intro h
  have hv := CyclicThree.isRibbonElement_drinfeldElement k hζ
  have h1 := congrArg Subtype.val (h (regular k _) (regular k _))
  have h2 : extTensorRep (regular k _).ρ (regular k _).ρ (Coalgebra.comul (R := k)
        (drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)))) =
      extTensorRep (regular k _).ρ (regular k _).ρ
        ((drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) ⊗ₜ[k]
          drinfeldElement k (CyclicThree.rMatrix k ζ (CyclicThree.gen k))) *
          (TensorProduct.comm k _ _ (CyclicThree.rMatrix k ζ (CyclicThree.gen k)) *
            CyclicThree.rMatrix k ζ (CyclicThree.gen k))) := by
    rw [map_mul, ← braidMap_comp_braidMap]
    exact h1
  exact CyclicThree.comm_rMatrix_mul_rMatrix_mul_self_ne_one k hζ
    (hv.monodromy_mul_self_of_comul_eq (extTensorRep_regular_injective h2))

end CyclicThree

section ZModSeven

/-- `2` is a root of `X² + X + 1` in the field with seven elements. -/
theorem two_sq_add_two_add_one : (2 : ZMod 7) ^ 2 + 2 + 1 = 0 := by decide

local instance factPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance invertibleThree : Invertible (3 : ZMod 7) := ⟨5, by decide, by decide⟩

/-- Example. The group algebra of `ℤ/3` over the field with seven elements, with the R-matrix
`⅓ ∑ 2^(-a b) g^a ⊗ g^b` and its Drinfeld element as ribbon element: the braiding of the regular
representation with itself is not symmetric. -/
theorem braiding_comp_braiding_zmodSeven_ne :
    ((braidedCategory (CyclicThree.isRibbonElement_drinfeldElement (ZMod 7)
        two_sq_add_two_add_one).toIsUniversalRMatrix).braiding (regular (ZMod 7) _)
        (regular (ZMod 7) _)).hom ≫
      ((braidedCategory (CyclicThree.isRibbonElement_drinfeldElement (ZMod 7)
        two_sq_add_two_add_one).toIsUniversalRMatrix).braiding (regular (ZMod 7) _)
        (regular (ZMod 7) _)).hom ≠ 𝟙 _ :=
  braiding_comp_braiding_cyclicThree_ne two_sq_add_two_add_one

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
theorem braiding_zmodSeven_eigen :
    ((braidedCategory (CyclicThree.isRibbonElement_drinfeldElement (ZMod 7)
        two_sq_add_two_add_one).toIsUniversalRMatrix).braiding (regular (ZMod 7) _)
        (regular (ZMod 7) _)).hom.1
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
  exact braiding_cyclicThree_eigen two_sq_add_two_add_one (CyclicThree.isGroupLikeElem_gen _)
    (CyclicThree.gen_pow_three _) _ _ _ _ hm hm

/-- Value. In this example the twist multiplies the eigenvector `x = 1 + 4 g + 2 g²` by `2`. -/
theorem twist_zmodSeven_eigen :
    ((twist (CyclicThree.isRibbonElement_drinfeldElement (ZMod 7)
        two_sq_add_two_add_one)).hom.app (regular (ZMod 7) _)).1
      (regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2)) =
      (2 : ZMod 7) • regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) := by
  have hm : (regular (ZMod 7) _).ρ (CyclicThree.gen (ZMod 7))
      (regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2)) =
      (2 : ZMod 7) • regularEquiv (ZMod 7) _ (1 + (4 : ZMod 7) • CyclicThree.gen (ZMod 7) +
        (2 : ZMod 7) • CyclicThree.gen (ZMod 7) ^ 2) := by
    rw [regular_ρ_apply, gen_mul_eigenvector, map_smul]
  exact (twist_cyclicThree_eigen two_sq_add_two_add_one (CyclicThree.isGroupLikeElem_gen _)
    (CyclicThree.gen_pow_three _) _ _ hm).1

end ZModSeven

section Double

/-- Example. The Drinfeld double of a finite-dimensional Hopf algebra `H` with its canonical
R-matrix: on the regular representation the braiding sends `1 ⊗ 1` to
`∑ (eⁱ ⊗ 1) ⊗ (1 ⊗ eᵢ)`, the flip of the R-matrix, for a basis `eᵢ` of `H` with coordinate
forms `eⁱ`. -/
theorem braiding_regular_double (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    ((braidedCategory (DrinfeldDouble.isUniversalRMatrix_rMatrix k H)).braiding
        (regular k (DrinfeldDouble k H)) (regular k (DrinfeldDouble k H))).hom.1
      (regularEquiv k _ 1 ⊗ₜ[k] regularEquiv k _ 1) =
      ∑ i, regularEquiv k _ (DrinfeldDouble.inl k H ((Dual.linearEquiv k H).symm (b.coord i)))
        ⊗ₜ[k] regularEquiv k _ (DrinfeldDouble.inr k H (b i)) := by
  rw [braiding_regular, DrinfeldDouble.rMatrix_eq_sum k H b, map_sum, map_sum]
  rfl

/-- Example. The double of the algebra of a finite group, with its Drinfeld element `u` as
ribbon element: the twist, the action of `u⁻¹`, is a ribbon structure. -/
theorem isRibbon_twist_groupDouble (k : Type u) (G : Type v) [Field k] [Group G] [Fintype G]
    [DecidableEq G] :
    @TensorCat.IsRibbon (FDRep k (DrinfeldDouble k (MonoidAlgebra k G))) _ _
      (braidedCategory
        (DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group k G).toIsUniversalRMatrix)
      _ (twist (DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group k G)) :=
  isRibbon_twist _

/-- Counterexample. The braiding of the double of the algebra of a finite group with two
elements that do not commute is not symmetric. -/
theorem braiding_groupDouble_not_symmetric (k : Type u) (G : Type v) [Field k] [Group G]
    [Fintype G] [DecidableEq G] {s t : G} (hst : s * t ≠ t * s) :
    ¬ ∀ M N : FDRep k (DrinfeldDouble k (MonoidAlgebra k G)),
      ((braidedCategory (DrinfeldDouble.isUniversalRMatrix_rMatrix k
          (MonoidAlgebra k G))).braiding M N).hom ≫
        ((braidedCategory (DrinfeldDouble.isUniversalRMatrix_rMatrix k
          (MonoidAlgebra k G))).braiding N M).hom = 𝟙 (M ⊗ N) := by
  intro h
  have hR := DrinfeldDouble.isUniversalRMatrix_rMatrix k (MonoidAlgebra k G)
  have h1 := comm_mul_eq_one_of_symmetric hR h
  have h2 : DrinfeldDouble.rMatrix k (MonoidAlgebra k G) *
      TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) = 1 := by
    have h3 : TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) =
        Ring.inverse (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) := by
      calc TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))
          = TensorProduct.comm k _ _ (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) *
              (DrinfeldDouble.rMatrix k (MonoidAlgebra k G) *
                Ring.inverse (DrinfeldDouble.rMatrix k (MonoidAlgebra k G))) := by
            rw [Ring.mul_inverse_cancel _ hR.isUnit, mul_one]
        _ = Ring.inverse (DrinfeldDouble.rMatrix k (MonoidAlgebra k G)) := by
            rw [← mul_assoc, h1, one_mul]
    rw [h3, Ring.mul_inverse_cancel _ hR.isUnit]
  exact DrinfeldDouble.comm_rMatrix_mul_rMatrix_ne_group k G hst (h1.trans h2.symm)

end Double

end BraidedSanity

end FDRep

end Hopf
