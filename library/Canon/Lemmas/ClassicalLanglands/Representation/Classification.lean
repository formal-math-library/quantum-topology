/-
The representations of a connected reductive group with a root decomposition.
-/
import Canon.ClassicalLanglands.Representation.Regular
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.DominantWeight
import Canon.Lemmas.ClassicalLanglands.Representation.RegularRepresentation
import Canon.Lemmas.ClassicalLanglands.Representation.StableLine

/-!
# Representations by highest weights

For a connected reductive group in characteristic zero with a Borel subgroup and a maximal torus
that has a root decomposition, irreducible representations correspond to dominant characters
through their highest weights, and the matrix coefficients of one representation for each
dominant character decompose the functions.

## Main results

* `HopfAlgebra.BorelTorus.nonempty_iso_iff`: the highest weight determines the representation.
* `HopfAlgebra.BorelTorus.exists_simple_isHighestWeight`: every dominant character occurs.
* `HopfAlgebra.BorelTorus.isIso_matrixCoefficientSum`: the decomposition of the functions.
-/

noncomputable section

open CategoryTheory RootPairing Set

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A bijective map of comodules is an isomorphism. -/
theorem Comod.isIso_of_bijective_toLinearMap {k : Type u} {A : Type v} [Field k] [AddCommMonoid A]
    [Module k A] [Coalgebra k A] {M N : Comod.{u, v, w} k A} (f : M ⟶ N)
    (h : Function.Bijective (Comod.Hom.toLinearMap f)) : IsIso f := by
  let e : M ≃ₗ[k] N := LinearEquiv.ofBijective (Comod.Hom.toLinearMap f) h
  have he : M.coact ∘ₗ e.symm.toLinearMap = e.symm.toLinearMap.rTensor A ∘ₗ N.coact := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    have hf : N.coact (e x) = e.toLinearMap.rTensor A (M.coact x) :=
      LinearMap.congr_fun f.2 x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hf, ← LinearMap.rTensor_comp_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_comp, LinearMap.rTensor_id,
      LinearMap.id_apply]
  exact ⟨Comod.ofHom e.symm.toLinearMap he, Subtype.ext (LinearMap.ext e.symm_apply_apply),
    Subtype.ext (LinearMap.ext e.apply_symm_apply)⟩

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type v}
  [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced]
  (F : RootDecomposition P.torus R)
include F

/-- A highest weight of a representation is dominant. -/
theorem isDominantWeight_of_isHighestWeight {V : FDComod k H} {μ : X}
    (h : P.IsHighestWeight V μ) : P.IsDominantWeight μ := by
  have := Fintype.ofFinite ι
  obtain ⟨b, T, hb, hpos, hT⟩ := F.exists_triangularFrame_borelLie
  obtain ⟨v, hv, hv0⟩ := (isHighestWeight_iff hT).1 h
  exact (isDominantWeight_iff hb hpos).2 fun _ hi => hv.coroot'_nonneg hv0 hi

/-- Irreducible representations are isomorphic exactly when their highest weights agree. -/
theorem nonempty_iso_iff {V W : FDComod k H} [Simple V] [Simple W] {μ ν : X}
    (hμ : P.IsHighestWeight V μ) (hν : P.IsHighestWeight W ν) :
    Nonempty (V ≅ W) ↔ μ = ν := by
  have := Fintype.ofFinite ι
  obtain ⟨b, T, hb, hpos, hT⟩ := F.exists_triangularFrame_borelLie
  obtain ⟨v, hv, hv0⟩ := (isHighestWeight_iff hT).1 hμ
  obtain ⟨x, hx, hx0⟩ := (isHighestWeight_iff hT).1 hν
  constructor
  · rintro ⟨e⟩
    let g := FDComod.Hom.toLinearMap e.hom
    have hg : g ∈ FDComod.homSubmodule V W := FDComod.Hom.comm e.hom
    obtain ⟨hwt, he, -⟩ := (TriangularFrame.mem_homSubmodule_iff (F := T)).1 hg
    have hinv : ∀ y, FDComod.Hom.toLinearMap e.inv (g y) = y := fun y =>
      LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap e.hom_inv_id) y
    have hgv : g v ≠ 0 := fun h => hv0 (by rw [← hinv v, h, map_zero])
    exact ((TriangularFrame.simple_iff_isSimple (F := T)).1 ‹Simple W›).exists_smul_eq
      (μ := ν) (v := x) hx hx0 (ν := μ) (x := g v)
      ⟨hwt μ v hv.mem, fun i => by rw [← he, hv.e_eq_zero, map_zero]⟩ hgv |>.1
  · rintro rfl
    exact TriangularFrame.nonempty_iso_of_isSingular hv hv0 hx hx0

/-- Every dominant character is the highest weight of an irreducible representation. -/
theorem exists_simple_isHighestWeight {μ : X} (hμ : P.IsDominantWeight μ) :
    ∃ V : FDComod k H, Simple V ∧ P.IsHighestWeight V μ := by
  have := Fintype.ofFinite ι
  obtain ⟨b, T, hb, hpos, hT⟩ := F.exists_triangularFrame_borelLie
  obtain ⟨V, hV, v, hv, hv0⟩ :=
    TriangularFrame.exists_simple_of_dominant (F := T) ((isDominantWeight_iff hb hpos).1 hμ)
  exact ⟨V, hV, (isHighestWeight_iff hT).2 ⟨v, hv, hv0⟩⟩

/-- The matrix coefficients of one irreducible representation for each dominant character
decompose the functions on the group. -/
theorem isIso_matrixCoefficientSum (hH : IsReductive k H)
    (V : {μ : X // P.IsDominantWeight μ} → FDComod k H)
    (hV : ∀ μ, Simple (V μ) ∧ P.IsHighestWeight (V μ) μ.1) :
    IsIso (FDComod.matrixCoefficientSum V) := by
  have := fun μ => (hV μ).1
  have hall : ∀ Z : FDComod k H, Simple Z → ∃ μ, Nonempty (Z ≅ V μ) := fun Z hZ => by
    obtain ⟨b, T, -, -, hT⟩ := F.exists_triangularFrame_borelLie
    obtain ⟨μ, hμ, -⟩ := existsUnique_isHighestWeight hT Z
    exact ⟨⟨μ, isDominantWeight_of_isHighestWeight F hμ⟩,
      (nonempty_iso_iff F hμ (hV _).2).2 rfl⟩
  let : DecidableEq {μ : X // P.IsDominantWeight μ} := Classical.decEq _
  exact Comod.isIso_of_bijective_toLinearMap _ (hH.bijective_coeffTensor_directSum V
    (fun μ ν h => Subtype.ext ((nonempty_iso_iff F (hV μ).2 (hV ν).2).1 h)) hall)

/-- The classification of the representations of a connected reductive group by highest
weights. -/
theorem representations_of_rootDecomposition (hH : IsReductive k H) :
    TensorCat.IsSemisimple (FDComod k H) ∧
    (∀ V : FDComod k H, Simple V →
      (∃! L : Submodule k V, FDComod.IsStableLine P.borel L) ∧
      (∃! μ : X, P.IsHighestWeight V μ) ∧
      ∀ μ : X, P.IsHighestWeight V μ → P.IsDominantWeight μ) ∧
    (∀ V W : FDComod k H, Simple V → Simple W → ∀ μ ν : X,
      P.IsHighestWeight V μ → P.IsHighestWeight W ν → (Nonempty (V ≅ W) ↔ μ = ν)) ∧
    (∀ μ : X, P.IsDominantWeight μ → ∃ V : FDComod k H, Simple V ∧ P.IsHighestWeight V μ) ∧
    (∀ V : {μ : X // P.IsDominantWeight μ} → FDComod k H,
      (∀ μ, Simple (V μ) ∧ P.IsHighestWeight (V μ) μ.1) →
        IsIso (FDComod.matrixCoefficientSum V)) := by
  obtain ⟨b, T, -, -, hT⟩ := F.exists_triangularFrame_borelLie
  exact ⟨hH.isSemisimple_comod,
    fun V _ => ⟨existsUnique_isStableLine hT V, existsUnique_isHighestWeight hT V,
      fun _ => isDominantWeight_of_isHighestWeight F⟩,
    fun _ _ _ _ _ _ hμ hν => nonempty_iso_iff F hμ hν,
    fun _ => exists_simple_isHighestWeight F, isIso_matrixCoefficientSum F hH⟩

end HopfAlgebra.BorelTorus
