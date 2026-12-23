/-
Every braiding on the category `Vec_G^ω` is the exchange of the factors scaled by an abelian
cocycle.
-/
import Canon.TensorCat.VecG.Braided

/-!
# The braidings of graded vector spaces

`TensorCat.VecG.braidedCategory` gives the category `VecG k ω` a braiding for every function `c`
that forms an abelian 3-cocycle with `ω`.  This file proves the converse for an arbitrary braided
structure on the monoidal category `VecG k ω`: its braiding is the exchange of the two factors
scaled by exactly one function `c` of the degrees, and `(ω, c)` is an abelian 3-cocycle.

## Main results

* `Checks.GradedBraidings.existsUnique_scalars`: the braidings of `VecG k ω` are the functions `c`
  for which `(ω, c)` is an abelian 3-cocycle.
-/

open CategoryTheory MonoidalCategory groupCohomology TensorCat TensorCat.VecG

namespace Checks.GradedBraidings

universe u v

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] {ω : mulCocycles₃ G kˣ}

/-- The line spanned by a basis vector of a graded vector space. -/
private def incl (X : VecG k ω) (i : X.ι) : single k ω (X.deg i) ⟶ X :=
  ofMat (fun _ j => if i = j then 1 else 0) fun _ j h =>
    if_neg fun hij : i = j => h (congrArg X.deg hij)

private theorem mat_incl (X : VecG k ω) (i j : X.ι) (u : PUnit) :
    mat (incl X i) u j = if i = j then 1 else 0 := rfl

private theorem mat_braiding (B : BraidedCategory (VecG k ω)) (X Y : VecG k ω) (i i' : X.ι)
    (j j' : Y.ι) :
    mat (B.braiding X Y).hom (i, j) (j', i') =
      if (j, i) = (j', i') then
        mat (B.braiding (single k ω (X.deg i)) (single k ω (Y.deg j))).hom
          (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) else 0 := by
  have h : ∑ q : X.ι × Y.ι, mat (incl X i) PUnit.unit q.1 * mat (incl Y j) PUnit.unit q.2 *
        mat (B.braiding X Y).hom q (j', i') =
      ∑ q : PUnit × PUnit, mat (B.braiding (single k ω (X.deg i)) (single k ω (Y.deg j))).hom
        (PUnit.unit, PUnit.unit) q * (mat (incl Y j) q.1 j' * mat (incl X i) q.2 i') := by
    have h := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (j', i'))
      (BraidedCategory.braiding_naturality (incl X i) (incl Y j))
    rwa [mat_comp_apply, mat_comp_apply] at h
  simp only [Fintype.sum_prod_type, mat_incl] at h
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.univ_unique, Finset.sum_singleton] at h
  simpa [ite_and, and_comm] using h

/-- The scalar of a braiding on two lines. -/
private def scalar (B : BraidedCategory (VecG k ω)) (g h : G) : kˣ where
  val := mat (B.braiding (single k ω g) (single k ω h)).hom
    (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)
  inv := mat (B.braiding (single k ω g) (single k ω h)).inv
    (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)
  val_inv := by
    have h := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit))
      (B.braiding (single k ω g) (single k ω h)).hom_inv_id
    rw [mat_comp_apply] at h
    exact (Fintype.sum_subsingleton (ι := PUnit × PUnit) _ (PUnit.unit, PUnit.unit)).symm.trans
      (h.trans (Matrix.one_apply_eq _))
  inv_val := by
    have h := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit))
      (B.braiding (single k ω g) (single k ω h)).inv_hom_id
    rw [mat_comp_apply] at h
    exact (Fintype.sum_subsingleton (ι := PUnit × PUnit) _ (PUnit.unit, PUnit.unit)).symm.trans
      (h.trans (Matrix.one_apply_eq _))

private theorem braiding_eq (B : BraidedCategory (VecG k ω)) (X Y : VecG k ω) :
    B.braiding X Y = braidingIso (scalar B) X Y := by
  refine Iso.ext (hom_ext ?_)
  rintro ⟨i, j⟩ ⟨j', i'⟩
  exact mat_braiding B X Y i i' j j'

/-- A braiding on the monoidal category `VecG k ω` is the exchange of the factors, scaled by
exactly one function `c` of the degrees, and `(ω, c)` is an abelian 3-cocycle. -/
theorem existsUnique_scalars (B : BraidedCategory (VecG k ω)) :
    ∃! c : G → G → kˣ, IsAbelianMulCocycle₃ ω.1 c ∧
      ∀ X Y : VecG k ω, B.braiding X Y = braidingIso c X Y := by
  refine ⟨scalar B, ⟨⟨ω.2, fun a b d => ?_, fun a b d => ?_⟩, braiding_eq B⟩, fun c hc => ?_⟩
  · have h := B.hexagon_forward (single k ω a) (single k ω b) (single k ω d)
    rw [braiding_eq, braiding_eq, braiding_eq, braidingIso_hom, braidingIso_hom, braidingIso_hom,
      associator_hom_eq, associator_hom_eq, associator_hom_eq, mono_whiskerRight, whiskerLeft_mono,
      mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono] at h
    have h₁ : (ω.1 a b d : k) * ((scalar B a (b * d) : k) * (ω.1 b d a : k)) =
        (scalar B a b : k) * ((ω.1 b a d : k) * (scalar B a d : k)) :=
      congrArg (fun f => mat f ((PUnit.unit, PUnit.unit), PUnit.unit)
        (PUnit.unit, PUnit.unit, PUnit.unit)) h
    refine Units.ext ?_
    push_cast
    linear_combination h₁
  · have h := B.hexagon_reverse (single k ω a) (single k ω b) (single k ω d)
    rw [braiding_eq, braiding_eq, braiding_eq, braidingIso_hom, braidingIso_hom, braidingIso_hom,
      associator_inv_eq, associator_inv_eq, associator_inv_eq, mono_whiskerRight, whiskerLeft_mono,
      mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono] at h
    have h₁ : (((ω.1 a b d)⁻¹ : kˣ) : k) * ((scalar B (a * b) d : k) *
          (((ω.1 d a b)⁻¹ : kˣ) : k)) =
        (scalar B b d : k) * ((((ω.1 a d b)⁻¹ : kˣ) : k) * (scalar B a d : k)) :=
      congrArg (fun f => mat f (PUnit.unit, PUnit.unit, PUnit.unit)
        ((PUnit.unit, PUnit.unit), PUnit.unit)) h
    refine Units.ext ?_
    simp only [Units.val_mul]
    linear_combination h₁
  · funext g h
    refine Units.ext ?_
    have h1 := congrArg (fun f => mat f.hom (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit))
      (hc.2 (single k ω g) (single k ω h))
    exact h1.symm

end Checks.GradedBraidings
