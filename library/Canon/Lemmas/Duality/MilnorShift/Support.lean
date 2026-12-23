/-
Singular cochains with support in a subset.
-/
import Canon.Lemmas.Duality.Support

/-!
# Singular cochains with support in a subset

A singular cochain of a space `X` is supported in a subset `S` when it vanishes on every
singular simplex whose image does not meet `S`; for closed `S` these are the cochains of the
pair `(X, X ∖ S)`.  This file has the elementary calculus of such cochains: sums, coboundaries,
pull-backs, and the splitting of a cochain supported in a union.

## Main definitions and statements

* `AlgebraicTopology.MilnorShift.simplexRange σ`: the image of a singular simplex.
* `AlgebraicTopology.MilnorShift.SupportedIn φ S`: the cochain `φ` is supported in `S`, that is
  (`supportedIn_iff_isVanishingOn_compl`) it vanishes on the complement of `S` in the sense of
  `AlgebraicTopology.IsVanishingOn`.
* `AlgebraicTopology.MilnorShift.SupportedIn.coboundary`,
  `AlgebraicTopology.MilnorShift.SupportedIn.map`: coboundaries and pull-backs.
* `AlgebraicTopology.MilnorShift.exists_add_of_supportedIn_union`: a cochain supported in
  `S ∪ T` is the sum of a cochain supported in `S` and a cochain supported in `T`.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology.MilnorShift

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- The image in `X` of a singular simplex. -/
def simplexRange {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : Set X :=
  Set.range (SingularSimplex.toMap σ)

/-- The image of a singular simplex is compact. -/
theorem isCompact_simplexRange {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    IsCompact (simplexRange σ) :=
  isCompact_range (SingularSimplex.toMap σ).continuous

/-- The image of a singular simplex is not empty. -/
theorem simplexRange_nonempty {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (simplexRange σ).Nonempty :=
  ⟨_, ⟨stdSimplex.vertex 0, rfl⟩⟩

/-- The image of a face of a singular simplex lies in the image of the simplex. -/
theorem simplexRange_δ_subset {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌)
    (i : Fin (n + 2)) :
    simplexRange ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) ⊆ simplexRange σ := by
  rintro _ ⟨z, rfl⟩
  refine ⟨stdSimplex.map i.succAbove z, ?_⟩
  conv_rhs => rw [← SingularSimplex.ofMap_toMap σ, SingularSimplex.δ_ofMap,
    SingularSimplex.toMap_ofMap]
  rfl

/-- The image of the simplex `f ∘ σ` is the image under `f` of the image of `σ`. -/
theorem simplexRange_map {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    simplexRange ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) σ) = f '' simplexRange σ := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨z, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, rfl⟩

/-- The image of a singular simplex of dimension zero is a point. -/
theorem simplexRange_zero_subsingleton (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    (simplexRange σ).Subsingleton := by
  have key : ∀ w : stdSimplex ℝ (Fin (0 + 1)), (w : Fin (0 + 1) → ℝ) = fun _ => 1 := by
    intro w
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have h1 : ∑ j : Fin 1, (w : Fin 1 → ℝ) j = 1 := w.2.2
    rw [Fin.sum_univ_one] at h1
    rw [hi]
    exact h1
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
  have h : z = z' := Subtype.ext ((key z).trans (key z').symm)
  rw [h]

/-- A singular cochain `φ` is **supported in** the subset `S`: it vanishes on every singular
simplex whose image does not meet `S`. -/
def SupportedIn {n : ℕ} (φ : singularCochain X A n) (S : Set X) : Prop :=
  ∀ σ, Disjoint (simplexRange σ) S → φ σ = 0

/-- A cochain is supported in `S` exactly when it vanishes on the simplices of the complement of
`S`. -/
theorem supportedIn_iff_isVanishingOn_compl {n : ℕ} {φ : singularCochain X A n} {S : Set X} :
    SupportedIn φ S ↔ IsVanishingOn φ Sᶜ := by
  constructor
  · intro h σ hσ
    refine h σ ?_
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ hS
    exact hσ t hS
  · intro h σ hσ
    exact h σ fun t hS => Set.disjoint_left.1 hσ ⟨t, rfl⟩ hS

namespace SupportedIn

variable {n : ℕ} {φ ψ : singularCochain X A n} {S T : Set X}

/-- A cochain supported in `S` is supported in every larger subset. -/
theorem mono (h : SupportedIn φ S) (hST : S ⊆ T) : SupportedIn φ T :=
  fun σ hσ => h σ (hσ.mono_right hST)

/-- The zero cochain is supported in every subset. -/
theorem zero (S : Set X) : SupportedIn (0 : singularCochain X A n) S :=
  fun _ _ => rfl

/-- The sum of two cochains supported in `S` is supported in `S`. -/
theorem add (h : SupportedIn φ S) (h' : SupportedIn ψ S) : SupportedIn (φ + ψ) S :=
  fun σ hσ => by rw [Pi.add_apply, h σ hσ, h' σ hσ, add_zero]

/-- A multiple of a cochain supported in `S` is supported in `S`. -/
theorem smul (r : R) (h : SupportedIn φ S) : SupportedIn (r • φ) S :=
  fun σ hσ => by rw [Pi.smul_apply, h σ hσ, smul_zero]

/-- A finite sum of cochains supported in `S` is supported in `S`. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → singularCochain X A n}
    (h : ∀ i ∈ s, SupportedIn (f i) S) : SupportedIn (∑ i ∈ s, f i) S := by
  intro σ hσ
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi σ hσ

variable (R) in
/-- The coboundary of a cochain supported in `S` is supported in `S`. -/
theorem coboundary (h : SupportedIn φ S) : SupportedIn (singularCoboundary R X A n φ) S := by
  intro σ hσ
  rw [singularCoboundary_apply_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h _ (hσ.mono_left (simplexRange_δ_subset σ i)), smul_zero]

variable (R) in
/-- The pull-back along a continuous map `f` of a cochain supported in `S` is supported in the
preimage of `S`. -/
theorem map {Y : Type u} [TopologicalSpace Y] {φ : singularCochain Y A n} {S : Set Y}
    (h : SupportedIn φ S) (f : C(X, Y)) :
    SupportedIn (singularCochainMap R A n f φ) (f ⁻¹' S) := by
  intro σ hσ
  rw [singularCochainMap_apply]
  refine h _ ?_
  rw [simplexRange_map, Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hS
  exact Set.disjoint_left.1 hσ hx hS

end SupportedIn

/-- A cochain of degree zero supported in `S` and in `T` is supported in `S ∩ T`: a singular
simplex of dimension zero is a point. -/
theorem SupportedIn.inter_of_zero {φ : singularCochain X A 0} {S T : Set X}
    (h : SupportedIn φ S) (h' : SupportedIn φ T) : SupportedIn φ (S ∩ T) := by
  intro σ hσ
  obtain ⟨x, hx⟩ := simplexRange_nonempty σ
  have hsub : simplexRange σ = {x} :=
    Set.Subsingleton.eq_singleton_of_mem (simplexRange_zero_subsingleton σ) hx
  by_cases hxS : x ∈ S
  · refine h' σ ?_
    rw [hsub, Set.disjoint_singleton_left]
    intro hxT
    exact Set.disjoint_left.1 hσ hx ⟨hxS, hxT⟩
  · refine h σ ?_
    rw [hsub, Set.disjoint_singleton_left]
    exact hxS

open Classical in
/-- The part of a cochain on the simplices that meet `S`. -/
noncomputable def cut {n : ℕ} (S : Set X) (φ : singularCochain X A n) : singularCochain X A n :=
  fun σ => if Disjoint (simplexRange σ) S then 0 else φ σ

/-- The part of a cochain on the simplices that meet `S` is supported in `S`. -/
theorem supportedIn_cut {n : ℕ} (S : Set X) (φ : singularCochain X A n) :
    SupportedIn (cut S φ) S := by
  intro σ hσ
  rw [cut, if_pos hσ]

/-- If `φ` is supported in `S ∪ T` then the part of `φ` on the simplices that do not meet `S` is
supported in `T`. -/
theorem supportedIn_sub_cut {n : ℕ} {φ : singularCochain X A n} {S T : Set X}
    (h : SupportedIn φ (S ∪ T)) : SupportedIn (φ - cut S φ) T := by
  intro σ hσ
  rw [Pi.sub_apply, cut]
  split_ifs with hS
  · rw [sub_zero]
    exact h σ (Set.disjoint_union_right.2 ⟨hS, hσ⟩)
  · rw [sub_self]

/-- A cochain supported in `S ∪ T` is the sum of a cochain supported in `S` and a cochain
supported in `T`. -/
theorem exists_add_of_supportedIn_union {n : ℕ} {φ : singularCochain X A n} {S T : Set X}
    (h : SupportedIn φ (S ∪ T)) :
    ∃ φ₁ φ₂ : singularCochain X A n, φ = φ₁ + φ₂ ∧ SupportedIn φ₁ S ∧ SupportedIn φ₂ T :=
  ⟨cut S φ, φ - cut S φ, (add_sub_cancel _ _).symm, supportedIn_cut S φ, supportedIn_sub_cut h⟩

end AlgebraicTopology.MilnorShift
