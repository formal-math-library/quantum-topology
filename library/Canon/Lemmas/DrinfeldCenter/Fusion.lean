/-
The Drinfeld centre of a split semisimple category is a fusion category.
-/
import Canon.Lemmas.Center.Averaging
import Canon.Lemmas.Center.Biproduct
import Canon.Lemmas.Center.InductionDimension
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# The Drinfeld centre of a split semisimple category is a fusion category

Let `C` be a rigid monoidal linear category over a field `k` with finite direct sums, split
idempotents, finite-dimensional morphism spaces and a finite split semisimple family `X`
(`CenterInduction.IsSplitSemisimple`).

* `TensorCat.DrinfeldCenter.isFusion_of_regular`: if every morphism `φ` of the Drinfeld centre is
  von Neumann regular in the centre (`φ ≫ ψ ≫ φ = φ` for some morphism `ψ` of the centre) and
  the endomorphisms of the unit object of `C` are the scalars, the centre is a fusion category.
* `TensorCat.DrinfeldCenter.exists_isSplitSemisimple`: over an algebraically closed field the
  centre then has a finite split semisimple family of nonzero objects (Müger, *From subfactors
  to categories and topology II*, Theorem 3.16 with finiteness).
* `TensorCat.DrinfeldCenter.isFusion_of_dim_ne_zero`: the centre is a fusion category when the
  members of `X` are nonzero with two-sided duals, the unit object is a member, and the sum of
  the products of their left and right dimensions is not zero: the averaging operator of
  `Canon.Lemmas.Center.Averaging` then makes the centre von Neumann regular.

The proofs assemble: direct sums and split idempotents in the centre (`CenterBiproduct`,
`CenterRetract`), its duals (`TensorCat.DrinfeldCenter.instRigidCategory`), the induction to the
centre, which shows that finitely many objects generate
(`CenterInduction`), and the recognition theorems for fusion categories with regular morphisms
(`SemisimpleAbelian.isFusion_of_regular`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

namespace DrinfeldCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]
variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- The morphism spaces of the Drinfeld centre are finite dimensional when those of `C` are:
they are subspaces. -/
theorem finite_hom (hfin : ∀ A B : C, Module.Finite k (A ⟶ B)) (S T : DrinfeldCenter C) :
    Module.Finite k (S ⟶ T) := by
  have := hfin ((forget C).obj S) ((forget C).obj T)
  exact FiniteDimensional.of_injective ((forget C).mapLinearMap k) (forget C).map_injective

/-- The endomorphisms of the unit object of the Drinfeld centre are the scalars when those of
the unit object of `C` are. -/
theorem algebraMap_end_unit_bijective
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Function.Bijective (algebraMap k (End (𝟙_ (DrinfeldCenter C)))) := by
  constructor
  · intro c c' h
    apply hunit.1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h ⊢
    exact (forget_map_smul k c (1 : End (𝟙_ (DrinfeldCenter C)))).symm.trans
      ((congrArg (fun f : End (𝟙_ (DrinfeldCenter C)) => (forget C).map f) h).trans
        (forget_map_smul k c' (1 : End (𝟙_ (DrinfeldCenter C)))))
  · intro f
    obtain ⟨c, hc⟩ := hunit.2 ((forget C).map f)
    refine ⟨c, hom_ext ?_⟩
    rw [Algebra.algebraMap_eq_smul_one] at hc ⊢
    exact (forget_map_smul k c (1 : End (𝟙_ (DrinfeldCenter C)))).trans hc

variable [RigidCategory C] [HasFiniteBiproducts C] [IsIdempotentComplete C]
variable {ι : Type*} [Fintype ι] {X : ι → C}

/-- **The Drinfeld centre is a fusion category.** Let `C` be a rigid monoidal linear category
with finite direct sums, split idempotents, finite-dimensional morphism spaces, a finite split
semisimple family and scalar endomorphisms of the unit object. If every morphism of the Drinfeld
centre is von Neumann regular in the centre, then the Drinfeld centre is a fusion category. -/
theorem isFusion_of_regular (h : CenterInduction.IsSplitSemisimple k X)
    (hfin : ∀ A B : C, Module.Finite k (A ⟶ B))
    (hreg : ∀ {A B : DrinfeldCenter C} (φ : A ⟶ B), ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    IsFusion k (DrinfeldCenter C) := by
  have : IsIdempotentComplete (DrinfeldCenter C) := CenterRetract.isIdempotentComplete
  have : HasFiniteBiproducts (DrinfeldCenter C) := CenterBiproduct.hasFiniteBiproducts
  have hG : ∀ A : DrinfeldCenter C, 𝟙 A ≠ 0 → ∃ (i : ι)
      (f : (show DrinfeldCenter C from CenterInduction.induction (fun i => (X i)ᘁ) (X i) h) ⟶ A),
      f ≠ 0 :=
    fun A hA => CenterInduction.exists_induction_hom_ne_zero' (fun i => (X i)ᘁ) h A hA
  exact SemisimpleAbelian.isFusion_of_regular k hreg (finite_hom hfin) _ hG
    ⟨inferInstance⟩ inferInstance inferInstance (algebraMap_end_unit_bijective hunit)

/-- **Semisimplicity and finiteness of the Drinfeld centre.** Over an algebraically closed
field, if every morphism of the centre is von Neumann regular in the centre, then the centre has
a finite split semisimple family of nonzero objects: finitely many pairwise Hom-orthogonal
objects with scalar endomorphisms such that every object of the centre is a finite direct sum
of them. -/
theorem exists_isSplitSemisimple [IsAlgClosed k] (h : CenterInduction.IsSplitSemisimple k X)
    (hfin : ∀ A B : C, Module.Finite k (A ⟶ B))
    (hreg : ∀ {A B : DrinfeldCenter C} (φ : A ⟶ B), ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ) :
    ∃ (m : ℕ) (Y : Fin m → DrinfeldCenter C),
      CenterInduction.IsSplitSemisimple k Y ∧ ∀ a, 𝟙 (Y a) ≠ 0 := by
  have : IsIdempotentComplete (DrinfeldCenter C) := CenterRetract.isIdempotentComplete
  have hschur : ∀ S T : DrinfeldCenter C, (∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) →
      (∀ f : T ⟶ T, ∃ c : k, f = c • 𝟙 T) → ∀ t : S ⟶ T, t ≠ 0 → IsIso t :=
    fun S T hS hT t ht => SemisimpleAbelian.isIso_of_regular_of_scalar k hreg hS hT t ht
  have hdec : ∀ Z : DrinfeldCenter C, ∃ (n : ℕ) (S : Fin n → DrinfeldCenter C)
      (ι : ∀ s, S s ⟶ Z) (π : ∀ s, Z ⟶ S s),
      (∀ s, ∀ f : S s ⟶ S s, ∃ c : k, f = c • 𝟙 (S s)) ∧ (∀ s, 𝟙 (S s) ≠ 0) ∧
        (∀ s, ι s ≫ π s = 𝟙 _) ∧ (∀ s t, s ≠ t → ι s ≫ π t = 0) ∧ ∑ s, π s ≫ ι s = 𝟙 Z :=
    fun Z => SemisimpleAbelian.exists_split_decomposition_of_regular k hreg Z (finite_hom hfin Z Z)
  exact CenterInduction.exists_isSplitSemisimple_center (fun i => (X i)ᘁ) h hschur hdec

section Dimension

variable (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)]

omit [RigidCategory C] [HasFiniteBiproducts C] [IsIdempotentComplete C] in
include X' in
/-- **Regularity of the Drinfeld centre.** Let `X` be a finite split semisimple family of
nonzero objects with two-sided duals `X' i`, containing the unit object up to isomorphism, and
let `d i`, `d' i` be the left and right dimensions of `X i`. If `∑ i, d i * d' i ≠ 0`, every
morphism of the Drinfeld centre is von Neumann regular in the centre. -/
theorem exists_comp_comp_eq_of_dim_ne_zero (h : CenterInduction.IsSplitSemisimple k X)
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (hu : ∃ u, Nonempty (X u ≅ 𝟙_ C)) (d d' : ι → k)
    (hd : ∀ i, Pivotal.leftTrace (X i) (X' i) (𝟙 _) = d i • 𝟙 _)
    (hd' : ∀ i, Pivotal.rightTrace (X i) (X' i) (𝟙 _) = d' i • 𝟙 _)
    (hdim : ∑ i, d i * d' i ≠ 0) {A B : DrinfeldCenter C} (φ : A ⟶ B) :
    ∃ ψ : B ⟶ A, φ ≫ ψ ≫ φ = φ := by
  refine CenterAveraging.exists_comp_comp_eq X X' d hd h.orth h.scalar h0 hu h.decomp d' hd' hdim
    (fun {A B} f => ?_) φ
  obtain ⟨D⟩ := h.decomp A
  obtain ⟨E⟩ := h.decomp B
  exact SemisimpleAbelian.exists_regular_of_cover D.ι D.π D.total E.ι E.π E.total
    (fun a b t ht => (SemisimpleAbelian.eq_zero_or_isIso_of_split k X h.scalar
      (fun i j hij f => h.orth.eq_zero hij f) _ _ t).resolve_left ht) f

include X' in
/-- **The Drinfeld centre of a split semisimple category of nonzero dimension is a fusion
category.** Let `C` be a rigid monoidal linear category with finite direct sums, split
idempotents, finite-dimensional morphism spaces and scalar endomorphisms of the unit object,
and `X` a finite split semisimple family of nonzero objects with two-sided duals, containing
the unit object up to isomorphism. If the sum of the products of the left and right dimensions
of the `X i` is not zero, the Drinfeld centre of `C` is a fusion category. -/
theorem isFusion_of_dim_ne_zero (h : CenterInduction.IsSplitSemisimple k X)
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) (hu : ∃ u, Nonempty (X u ≅ 𝟙_ C)) (d d' : ι → k)
    (hd : ∀ i, Pivotal.leftTrace (X i) (X' i) (𝟙 _) = d i • 𝟙 _)
    (hd' : ∀ i, Pivotal.rightTrace (X i) (X' i) (𝟙 _) = d' i • 𝟙 _)
    (hdim : ∑ i, d i * d' i ≠ 0) (hfin : ∀ A B : C, Module.Finite k (A ⟶ B))
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    IsFusion k (DrinfeldCenter C) :=
  isFusion_of_regular h hfin
    (fun φ => exists_comp_comp_eq_of_dim_ne_zero X' h h0 hu d d' hd hd' hdim φ) hunit

end Dimension

end DrinfeldCenter

end TensorCat
