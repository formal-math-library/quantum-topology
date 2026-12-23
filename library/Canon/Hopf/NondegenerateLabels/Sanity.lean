import Canon.Hopf.NondegenerateLabels
import Canon.Hopf.FDRep.RibbonCategory
import Canon.Lemmas.Hopf.CharacterPairing
import Canon.Lemmas.Hopf.CyclicCharacterPairing
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Hopf.RepBraiding

/-!
# Tests for the nondegeneracy axiom of a modular Hopf algebra

The scalar of the Hopf link is the trace of the action of `(g ⊗ g) R₂₁ R` on the tensor product
of the two labels; it is symmetric in the labels, depends on them only up to isomorphism, and
with the trivial representation as one label it is the quantum dimension of the other.  Over a
field it is the scalar by which the trace of the double braiding of the two labels, taken in
the ribbon category of representations of `(A, R, v)`, acts on the trivial representation; for
a finite set of representations the axiom asks that the matrix of these scalars be invertible.

Examples.  The trivial representation alone is a nondegenerate family.  The group algebra of
`ℤ/3` with the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` and its Drinfeld element as ribbon element has
the scalars `S_{ab} = ζ^(2 a b)` on its three characters, and these form a nondegenerate family.

Non-examples.  For `R = 1 ⊗ 1` and `v = 1` the scalar is the product of the ranks, and no
family of two labels is nondegenerate.  For the triangular R-matrix of a group-like involution
`g` with `v = 1` the scalar is the product of the quantum dimensions `tr (ρ g)`; for the group
of order two the sign character has quantum dimension `-1`, and the trivial and the sign
character together are a degenerate family.  A family in which a label occurs twice, up to
isomorphism, is degenerate.
-/

namespace Hopf

namespace NondegenerateLabelsSanity

open TensorProduct HopfAlgebra

section General

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}
  {V W : Type*} [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Free k W] [Module.Finite k W]

/-- Value. The scalar of the Hopf link is the value on the monodromy `R₂₁ R` of the tensor
product of the quantum characters `Hopf.quantumCharacter` of the two labels at the balancing
element. -/
theorem hopfLinkScalar_eq_quantumCharacter (R : A ⊗[k] A) (v : A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    hopfLinkScalar k R v ρ σ =
      LinearMap.mul' k k (TensorProduct.map (quantumCharacter ρ (balancingElement k R v))
        (quantumCharacter σ (balancingElement k R v)) (TensorProduct.comm k A A R * R)) :=
  rfl

/-- Value. The scalar of the Hopf link is the trace of the action of `(g ⊗ g) R₂₁ R` on the
tensor product of the two labels, where `g = u v⁻¹` is the balancing element. -/
theorem hopfLinkScalar_eq_trace (R : A ⊗[k] A) (v : A) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) :
    hopfLinkScalar k R v ρ σ =
      LinearMap.trace k (V ⊗[k] W) (extTensorRep ρ σ
        (balancingElement k R v ⊗ₜ[k] balancingElement k R v *
          (TensorProduct.comm k A A R * R))) :=
  mul'_map_quantumCharacter_eq_trace ρ σ _ _

/-- Property. The Hopf link is symmetric: for a ribbon Hopf algebra the scalar does not change
when the two labels are exchanged. -/
theorem hopfLinkScalar_symm (hv : IsRibbonElement k R v) (ρ : A →ₐ[k] Module.End k V)
    (σ : A →ₐ[k] Module.End k W) : hopfLinkScalar k R v ρ σ = hopfLinkScalar k R v σ ρ :=
  hv.toIsUniversalRMatrix.mul'_map_quantumCharacter_monodromy_symm
    hv.isPivotalElem_balancingElement.isGroupLikeElem ρ σ

/-- Value. With the trivial representation on one component the Hopf link is an unknot: the
scalar is the quantum dimension of the other label at the balancing element. -/
theorem hopfLinkScalar_trivialRep (hv : IsRibbonElement k R v) (σ : A →ₐ[k] Module.End k W) :
    hopfLinkScalar k R v (trivialRep k A) σ = quantumDim σ (balancingElement k R v) :=
  hv.toIsUniversalRMatrix.mul'_map_quantumCharacter_trivialRep
    hv.isPivotalElem_balancingElement.isGroupLikeElem σ

/-- Value. With the trivial representation on both components the scalar is `1`. -/
theorem hopfLinkScalar_trivialRep_trivialRep (hv : IsRibbonElement k R v) :
    hopfLinkScalar k R v (trivialRep k A) (trivialRep k A) = 1 := by
  rw [hopfLinkScalar_trivialRep hv, quantumDim_trivialRep,
    hv.isPivotalElem_balancingElement.isGroupLikeElem.counit_eq_one]

/-- Property. The scalar depends on the two labels only up to isomorphism of
representations. -/
theorem hopfLinkScalar_eq_of_isRepHom {V' W' : Type*} [AddCommGroup V'] [Module k V']
    [Module.Free k V'] [Module.Finite k V'] [AddCommGroup W'] [Module k W'] [Module.Free k W']
    [Module.Finite k W'] (R : A ⊗[k] A) (v : A) {ρ : A →ₐ[k] Module.End k V}
    {ρ' : A →ₐ[k] Module.End k V'} (e : V ≃ₗ[k] V') (he : IsRepHom ρ ρ' e.toLinearMap)
    {σ : A →ₐ[k] Module.End k W} {σ' : A →ₐ[k] Module.End k W'} (f : W ≃ₗ[k] W')
    (hf : IsRepHom σ σ' f.toLinearMap) :
    hopfLinkScalar k R v ρ' σ' = hopfLinkScalar k R v ρ σ := by
  rw [hopfLinkScalar_eq_quantumCharacter, hopfLinkScalar_eq_quantumCharacter,
    quantumCharacter_eq_of_isRepHom e he, quantumCharacter_eq_of_isRepHom f hf]

/-- Value. When the monodromy `R₂₁ R` is `1`, as for a triangular structure, the two components
are unlinked: the scalar is the product of the quantum dimensions of the two labels at the
balancing element. -/
theorem hopfLinkScalar_of_comm_mul_eq_one {R : A ⊗[k] A} (hR : TensorProduct.comm k A A R * R = 1)
    (v : A) (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    hopfLinkScalar k R v ρ σ =
      quantumDim ρ (balancingElement k R v) * quantumDim σ (balancingElement k R v) := by
  rw [hopfLinkScalar_eq_quantumCharacter, hR, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, LinearMap.mul'_apply, quantumCharacter_one, quantumCharacter_one]

/-- Example. For a ribbon Hopf algebra the trivial representation alone is a nondegenerate
family: its matrix is `(1)`. -/
theorem isNondegenerateLabelFamily_trivialRep (hv : IsRibbonElement k R v) :
    IsNondegenerateLabelFamily k R v fun _ : Unit => trivialRep k A := by
  refine IsUnit.of_mul_eq_one 1 ?_
  ext a b
  rw [mul_one, Matrix.of_apply, hopfLinkScalar_trivialRep_trivialRep hv, Matrix.one_apply,
    if_pos (Subsingleton.elim a b)]

/-- Non-example. A family in which a label occurs twice, up to isomorphism, is degenerate:
two rows of its matrix are equal. -/
theorem not_isNondegenerateLabelFamily_of_isRepHom [Nontrivial k] (R : A ⊗[k] A) (v : A)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ a, AddCommGroup (U a)]
    [∀ a, Module k (U a)] [∀ a, Module.Free k (U a)] [∀ a, Module.Finite k (U a)]
    (ρ : ∀ a, A →ₐ[k] Module.End k (U a)) {a b : ι} (hab : a ≠ b) (e : U a ≃ₗ[k] U b)
    (he : IsRepHom (ρ a) (ρ b) e.toLinearMap) : ¬ IsNondegenerateLabelFamily k R v ρ := by
  intro h
  rw [IsNondegenerateLabelFamily, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_zero_of_row_eq hab (funext fun c => (hopfLinkScalar_eq_of_isRepHom R v e he
      (LinearEquiv.refl k (U c)) (IsRepHom.id (ρ c))).symm)] at h
  exact not_isUnit_zero h

/-- Property. The axiom depends on the labels only up to isomorphism of representations. -/
theorem isNondegenerateLabelFamily_congr (R : A ⊗[k] A) (v : A) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {U U' : ι → Type*} [∀ a, AddCommGroup (U a)] [∀ a, Module k (U a)]
    [∀ a, Module.Free k (U a)] [∀ a, Module.Finite k (U a)] [∀ a, AddCommGroup (U' a)]
    [∀ a, Module k (U' a)] [∀ a, Module.Free k (U' a)] [∀ a, Module.Finite k (U' a)]
    {ρ : ∀ a, A →ₐ[k] Module.End k (U a)} {ρ' : ∀ a, A →ₐ[k] Module.End k (U' a)}
    (e : ∀ a, U a ≃ₗ[k] U' a) (he : ∀ a, IsRepHom (ρ a) (ρ' a) (e a).toLinearMap) :
    IsNondegenerateLabelFamily k R v ρ' ↔ IsNondegenerateLabelFamily k R v ρ := by
  have h : (Matrix.of fun a b => hopfLinkScalar k R v (ρ' a) (ρ' b)) =
      Matrix.of fun a b => hopfLinkScalar k R v (ρ a) (ρ b) :=
    Matrix.ext fun a b => hopfLinkScalar_eq_of_isRepHom R v (e a) (he a) (e b) (he b)
  rw [IsNondegenerateLabelFamily, h]
  rfl

/-- Property. The axiom does not depend on the order in which the labels are listed. -/
theorem isNondegenerateLabelFamily_comp_equiv (R : A ⊗[k] A) (v : A) {ι ι' : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {U : ι → Type*} [∀ a, AddCommGroup (U a)]
    [∀ a, Module k (U a)] [∀ a, Module.Free k (U a)] [∀ a, Module.Finite k (U a)]
    (ρ : ∀ a, A →ₐ[k] Module.End k (U a)) (e : ι' ≃ ι) :
    IsNondegenerateLabelFamily k R v (fun a => ρ (e a)) ↔ IsNondegenerateLabelFamily k R v ρ :=
  Matrix.isUnit_submatrix_equiv (A := Matrix.of fun a b => hopfLinkScalar k R v (ρ a) (ρ b)) e e

/-- Value. The matrix of the axiom is the matrix of the traces of the action of
`(g ⊗ g) R₂₁ R` on the tensor products of two labels, `g = u v⁻¹` being the balancing element:
the entry `S_{ab}` is the trace, twisted by `g` on both components, of the double braiding of
the labels `a` and `b`. -/
theorem isNondegenerateLabelFamily_iff_isUnit_trace (R : A ⊗[k] A) (v : A) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ a, AddCommGroup (U a)] [∀ a, Module k (U a)]
    [∀ a, Module.Free k (U a)] [∀ a, Module.Finite k (U a)]
    (ρ : ∀ a, A →ₐ[k] Module.End k (U a)) :
    IsNondegenerateLabelFamily k R v ρ ↔
      IsUnit (Matrix.of fun a b => LinearMap.trace k (U a ⊗[k] U b) (extTensorRep (ρ a) (ρ b)
        (balancingElement k R v ⊗ₜ[k] balancingElement k R v *
          (TensorProduct.comm k A A R * R)))) := by
  simp only [IsNondegenerateLabelFamily, hopfLinkScalar_eq_trace]

/-- Edge case. The family without labels is nondegenerate, its matrix being the empty one; the
source's families contain the trivial representation. -/
theorem isNondegenerateLabelFamily_of_isEmpty (R : A ⊗[k] A) (v : A) {ι : Type*} [Fintype ι]
    [DecidableEq ι] [IsEmpty ι] {U : ι → Type*} [∀ a, AddCommGroup (U a)] [∀ a, Module k (U a)]
    [∀ a, Module.Free k (U a)] [∀ a, Module.Finite k (U a)]
    (ρ : ∀ a, A →ₐ[k] Module.End k (U a)) : IsNondegenerateLabelFamily k R v ρ :=
  haveI : Subsingleton (Matrix ι ι k) := Matrix.subsingleton_of_empty_left
  isUnit_of_subsingleton _

/-- Value. For `R = 1 ⊗ 1` and `v = 1` the two components are unlinked and unknotted: the
scalar is the product of the ranks of the two labels. -/
theorem hopfLinkScalar_one (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    hopfLinkScalar k (1 : A ⊗[k] A) (1 : A) ρ σ =
      (Module.finrank k V : k) * (Module.finrank k W : k) :=
  mul'_map_quantumCharacter_one_monodromy ρ σ

/-- Non-example. For `R = 1 ⊗ 1` and `v = 1` no family of two labels is nondegenerate: its
matrix `(d_a d_b)` of products of ranks has determinant zero. -/
theorem not_isNondegenerateLabelFamily_one [Nontrivial k] {U : Fin 2 → Type*}
    [∀ a, AddCommGroup (U a)] [∀ a, Module k (U a)] [∀ a, Module.Free k (U a)]
    [∀ a, Module.Finite k (U a)] (ρ : ∀ a, A →ₐ[k] Module.End k (U a)) :
    ¬ IsNondegenerateLabelFamily k (1 : A ⊗[k] A) (1 : A) ρ := by
  intro h
  rw [IsNondegenerateLabelFamily, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at h
  simp only [Matrix.of_apply, hopfLinkScalar_one] at h
  rw [show (Module.finrank k (U 0) : k) * (Module.finrank k (U 0) : k) *
      ((Module.finrank k (U 1) : k) * (Module.finrank k (U 1) : k)) -
      (Module.finrank k (U 0) : k) * (Module.finrank k (U 1) : k) *
      ((Module.finrank k (U 1) : k) * (Module.finrank k (U 0) : k)) = 0 from by ring] at h
  exact not_isUnit_zero h

end General

section Involution

variable {k : Type*} {A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]
  [Coalgebra.IsCocomm k A] [Invertible (2 : k)]
  {V W : Type*} [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Free k W] [Module.Finite k W]

/-- Value. For the triangular R-matrix `½ (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` of a group-like
involution `g`, with the ribbon element `v = 1`, the balancing element is `g` and the monodromy
is `1`: the scalar of the Hopf link is the product of the quantum dimensions `tr (ρ g)` and
`tr (σ g)`, which are not the ranks. -/
theorem hopfLinkScalar_bicharacter {g : A} (hg : IsGroupLikeElem k g) (hg2 : g * g = 1)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    hopfLinkScalar k (Bicharacter.rMatrix k g g) (1 : A) ρ σ = quantumDim ρ g * quantumDim σ g := by
  rw [hopfLinkScalar_of_comm_mul_eq_one (Bicharacter.isTriangular_rMatrix_self hg hg2).flip_mul,
    balancingElement_one, Bicharacter.drinfeldElement_rMatrix_self hg hg2]

end Involution

section RibbonCategory

universe u w

open CategoryTheory MonoidalCategory

variable {k : Type u} {A : Type w} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- Value. Over a field, the scalar of the Hopf link is the entry of the matrix `s` of the
ribbon category of representations of `(A, R, v)`: the trace of the double braiding
`c_{Y,X} ∘ c_{X,Y}` of the two labels, an endomorphism of the trivial representation, is the
scalar `S_{XY}` times the identity. -/
theorem sPairing_ribbonCategory (hv : IsRibbonElement k R v) (X Y : FDRep k A) :
    @TensorCat.sPairing (FDRep k A) _ _ (FDRep.ribbonCategory hv).1.1 _
        (FDRep.ribbonCategory hv).1.2 X Y =
      hopfLinkScalar k R v X.ρ Y.ρ • 𝟙 (𝟙_ (FDRep k A)) :=
  @FDRep.sPairing_eq_quantumCharacter_of_braiding k A _ _ _ (FDRep.ribbonCategory hv).1.1 R
    (fun _ _ => rfl) (FDRep.ribbonCategory hv).1.2 (Ring.inverse v) (fun _ => rfl)
    hv.isPivotalElem_balancingElement.isGroupLikeElem X Y

/-- Value. The scalar of the Hopf link is the scalar by which the trace of the double braiding
of the two labels, in the ribbon category of representations, acts on the trivial
representation `k`: its value at `1`. -/
theorem sPairing_ribbonCategory_apply_one (hv : IsRibbonElement k R v) (X Y : FDRep k A) :
    (@TensorCat.sPairing (FDRep k A) _ _ (FDRep.ribbonCategory hv).1.1 _
        (FDRep.ribbonCategory hv).1.2 X Y).1 (1 : k) = hopfLinkScalar k R v X.ρ Y.ρ := by
  rw [sPairing_ribbonCategory hv]
  exact mul_one _

open Classical in
/-- The source's notion. For a ribbon Hopf algebra `(A, R, v)` over a field and a finite set
`L` of finite-dimensional representations, the family of the members of `L` is nondegenerate
exactly when the matrix of the scalars by which the traces of the double braidings
`c_{b,a} ∘ c_{a,b}`, `a`, `b` in `L`, act on the trivial representation is invertible. -/
theorem isNondegenerateLabelFamily_finset_iff (hv : IsRibbonElement k R v)
    (L : Finset (FDRep k A)) :
    IsNondegenerateLabelFamily k R v (fun a : L => a.1.ρ) ↔
      IsUnit (Matrix.of fun a b : L =>
        (@TensorCat.sPairing (FDRep k A) _ _ (FDRep.ribbonCategory hv).1.1 _
          (FDRep.ribbonCategory hv).1.2 a.1 b.1).1 (1 : k)) := by
  simp only [IsNondegenerateLabelFamily, sPairing_ribbonCategory_apply_one]

end RibbonCategory

section CyclicTwo

variable (K : Type*) [Field K]

variable [Invertible (2 : K)]

/-- Value. The group algebra of `ℤ/2` with the triangular R-matrix of its generator `g` and the
ribbon element `1`: the scalar of the Hopf link labelled by the characters `χ` and `χ'` is
`χ(g) χ'(g)`, the product of the quantum dimensions. -/
theorem hopfLinkScalar_cyclicTwo (χ χ' : MonoidAlgebra K (Multiplicative (ZMod 2)) →ₐ[K] K) :
    hopfLinkScalar K (Bicharacter.rMatrix K (CyclicTwo.gen K) (CyclicTwo.gen K)) 1
        (scalarRep 1 χ) (scalarRep 1 χ') = χ (CyclicTwo.gen K) * χ' (CyclicTwo.gen K) := by
  rw [hopfLinkScalar_bicharacter (CyclicTwo.isGroupLikeElem_gen K) (CyclicTwo.gen_mul_gen K),
    quantumDim_eq_trace, quantumDim_eq_trace, trace_scalarRep, trace_scalarRep, Nat.cast_one,
    mul_one, mul_one]

/-- Value. For the group of order two the Hopf link labelled by the trivial and the sign
character has the scalar `-1`, the quantum dimension of the sign character; its rank is `1`. -/
theorem hopfLinkScalar_cyclicTwo_sign :
    hopfLinkScalar K (Bicharacter.rMatrix K (CyclicTwo.gen K) (CyclicTwo.gen K)) 1
        (scalarRep 1 (Bialgebra.counitAlgHom K _)) (scalarRep 1 (CyclicTwo.signCharacter K)) = -1 := by
  rw [hopfLinkScalar_cyclicTwo, CyclicTwo.signCharacter_gen, Bialgebra.counitAlgHom_apply,
    (CyclicTwo.isGroupLikeElem_gen K).counit_eq_one, one_mul]

/-- Non-example. The group algebra of `ℤ/2` with the triangular R-matrix of its generator and
the ribbon element `1` is a ribbon Hopf algebra, and its two characters are a degenerate family:
the matrix of the Hopf link is `!![1, -1; -1, 1]`, the products of the quantum dimensions `1`
and `-1` of the trivial and of the sign character. -/
theorem not_isNondegenerateLabelFamily_cyclicTwo :
    IsRibbonElement K (Bicharacter.rMatrix K (CyclicTwo.gen K) (CyclicTwo.gen K)) 1 ∧
      (¬ IsNondegenerateLabelFamily K
        (Bicharacter.rMatrix K (CyclicTwo.gen K) (CyclicTwo.gen K)) 1
        fun a : Fin 2 => scalarRep 1 (CyclicTwo.character K a)) ∧
      ∀ a b : Fin 2, hopfLinkScalar K (Bicharacter.rMatrix K (CyclicTwo.gen K) (CyclicTwo.gen K)) 1
        (scalarRep 1 (CyclicTwo.character K a)) (scalarRep 1 (CyclicTwo.character K b)) =
          (-1) ^ ((a : ℕ) + (b : ℕ)) := by
  have hS : ∀ a b : Fin 2,
      hopfLinkScalar K (Bicharacter.rMatrix K (CyclicTwo.gen K) (CyclicTwo.gen K)) 1
        (scalarRep 1 (CyclicTwo.character K a)) (scalarRep 1 (CyclicTwo.character K b)) =
          (-1) ^ ((a : ℕ) + (b : ℕ)) := by
    intro a b
    rw [hopfLinkScalar_cyclicTwo]
    fin_cases a <;> fin_cases b <;>
      simp [CyclicTwo.character, CyclicTwo.signCharacter_gen,
        (CyclicTwo.isGroupLikeElem_gen K).counit_eq_one]
  refine ⟨isRibbonElement_one_iff.2 (Bicharacter.isTriangular_rMatrix_self
    (CyclicTwo.isGroupLikeElem_gen K) (CyclicTwo.gen_mul_gen K)), fun h => ?_, hS⟩
  rw [IsNondegenerateLabelFamily, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at h
  simp only [Matrix.of_apply, hS] at h
  norm_num at h

end CyclicTwo

section CyclicThree

variable (K : Type*) [Field K] [Invertible (3 : K)] {ζ : K}

/-- Value. The group algebra of `ℤ/3` with the R-matrix `R = ⅓ ∑ ζ^(-i j) g^i ⊗ g^j`, for a
root `ζ` of `X² + X + 1`, and its Drinfeld element as ribbon element: the scalar of the Hopf
link labelled by the characters `g ↦ ζ^a` and `g ↦ ζ^b` is `ζ^(2 a b)`. -/
theorem hopfLinkScalar_cyclicThree (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1) {a b : ℕ}
    (ha : a < 3) (hb : b < 3) :
    hopfLinkScalar K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))
        (scalarRep 1 (CyclicThree.powerCharacter K hζ3 a))
        (scalarRep 1 (CyclicThree.powerCharacter K hζ3 b)) = ζ ^ (2 * (a * b)) := by
  rw [hopfLinkScalar_eq_quantumCharacter, (CyclicThree.isUniversalRMatrix_rMatrix hζ
    (CyclicThree.isGroupLikeElem_gen K)
    (CyclicThree.gen_pow_three K)).balancingElement_drinfeldElement,
    CyclicThree.mul'_map_quantumCharacter_monodromy K hζ hζ3 ha hb]

/-- Example. The group algebra of `ℤ/3` with the R-matrix `⅓ ∑ ζ^(-i j) g^i ⊗ g^j` and its
Drinfeld element is a ribbon Hopf algebra, and its three characters `g ↦ ζ^a`, among them the
trivial one, are a nondegenerate family: the matrix of the Hopf link is `(ζ^(2 a b))`, with
inverse `⅓ (ζ^(a b))`. -/
theorem isNondegenerateLabelFamily_cyclicThree (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1) :
    IsRibbonElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))) ∧
      IsNondegenerateLabelFamily K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))
        (fun a : Fin 3 => scalarRep 1 (CyclicThree.powerCharacter K hζ3 a)) ∧
      ∀ a b : Fin 3, hopfLinkScalar K (CyclicThree.rMatrix K ζ (CyclicThree.gen K))
        (drinfeldElement K (CyclicThree.rMatrix K ζ (CyclicThree.gen K)))
        (scalarRep 1 (CyclicThree.powerCharacter K hζ3 a))
        (scalarRep 1 (CyclicThree.powerCharacter K hζ3 b)) = ζ ^ (2 * ((a : ℕ) * (b : ℕ))) := by
  refine ⟨CyclicThree.isRibbonElement_drinfeldElement K hζ, ?_,
    fun a b => hopfLinkScalar_cyclicThree K hζ hζ3 a.is_lt b.is_lt⟩
  rw [IsNondegenerateLabelFamily]
  simp only [hopfLinkScalar_cyclicThree K hζ hζ3 (Fin.is_lt _) (Fin.is_lt _)]
  exact CyclicThree.isUnit_of_pow_two_mul hζ

end CyclicThree

end NondegenerateLabelsSanity

end Hopf
