/-
Direct sums of finite-dimensional comodules and the zero comodule.
-/
import Canon.Lemmas.Comodule.Exact
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Direct sums of comodules

* `FDComod.prod M N`: the direct sum of two comodules, on the product of the vector spaces,
  with its inclusions `FDComod.prodInl`, `FDComod.prodInr` and projections `FDComod.prodFst`,
  `FDComod.prodSnd`; it is a biproduct (`FDComod.prodBicone`, `FDComod.prodBiconeIsBilimit`).
* `FDComod.zero k A`: the zero comodule, a zero object (`FDComod.isZero_zero`).
-/

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The coaction of the direct sum of two comodules. -/
def prodCoact (M N : FDComod k A) : M × N →ₗ[k] (M × N) ⊗[k] A :=
  (LinearMap.inl k M N).rTensor A ∘ₗ M.coact ∘ₗ LinearMap.fst k M N +
    (LinearMap.inr k M N).rTensor A ∘ₗ N.coact ∘ₗ LinearMap.snd k M N

/-- The inclusion of the first summand intertwines the coactions. -/
theorem prodCoact_comp_inl (M N : FDComod k A) :
    prodCoact M N ∘ₗ LinearMap.inl k M N = (LinearMap.inl k M N).rTensor A ∘ₗ M.coact := by
  ext m
  simp [prodCoact]

/-- The inclusion of the second summand intertwines the coactions. -/
theorem prodCoact_comp_inr (M N : FDComod k A) :
    prodCoact M N ∘ₗ LinearMap.inr k M N = (LinearMap.inr k M N).rTensor A ∘ₗ N.coact := by
  ext n
  simp [prodCoact]

/-- The direct sum of two finite-dimensional comodules: the product of the two vector spaces,
with the coaction `(m, n) ↦ (inl ⊗ id) (coact m) + (inr ⊗ id) (coact n)`. -/
def prod (M N : FDComod k A) : FDComod k A where
  carrier := M × N
  coact := prodCoact M N
  coassoc := LinearMap.prod_ext
    (coassoc_comp_of_comm _ M _ (prodCoact_comp_inl M N))
    (coassoc_comp_of_comm _ N _ (prodCoact_comp_inr M N))
  counit := LinearMap.prod_ext
    (counit_comp_of_comm _ M _ (prodCoact_comp_inl M N))
    (counit_comp_of_comm _ N _ (prodCoact_comp_inr M N))

/-- The projection onto the first summand intertwines the coactions. -/
theorem rTensor_fst_comp_prodCoact (M N : FDComod k A) :
    (LinearMap.fst k M N).rTensor A ∘ₗ prodCoact M N = M.coact ∘ₗ LinearMap.fst k M N := by
  unfold prodCoact
  rw [LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp,
    LinearMap.fst_comp_inl, LinearMap.rTensor_id, LinearMap.id_comp, ← LinearMap.comp_assoc,
    ← LinearMap.rTensor_comp, LinearMap.fst_comp_inr, LinearMap.rTensor_zero,
    LinearMap.zero_comp, add_zero]

/-- The projection onto the second summand intertwines the coactions. -/
theorem rTensor_snd_comp_prodCoact (M N : FDComod k A) :
    (LinearMap.snd k M N).rTensor A ∘ₗ prodCoact M N = N.coact ∘ₗ LinearMap.snd k M N := by
  unfold prodCoact
  rw [LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp,
    LinearMap.snd_comp_inl, LinearMap.rTensor_zero, LinearMap.zero_comp, ← LinearMap.comp_assoc,
    ← LinearMap.rTensor_comp, LinearMap.snd_comp_inr, LinearMap.rTensor_id, LinearMap.id_comp,
    zero_add]

/-- The two projections of a product followed by the inclusions add up to the identity. -/
theorem inl_comp_fst_add_inr_comp_snd (M N : FDComod k A) :
    LinearMap.inl k M N ∘ₗ LinearMap.fst k M N + LinearMap.inr k M N ∘ₗ LinearMap.snd k M N =
      LinearMap.id := by
  ext x <;> simp

/-- The inclusion of the first summand into the direct sum of two comodules. -/
def prodInl (M N : FDComod k A) : M ⟶ prod M N :=
  ofHom (N := prod M N) (LinearMap.inl k M N) (prodCoact_comp_inl M N)

/-- The inclusion of the second summand into the direct sum of two comodules. -/
def prodInr (M N : FDComod k A) : N ⟶ prod M N :=
  ofHom (N := prod M N) (LinearMap.inr k M N) (prodCoact_comp_inr M N)

/-- The projection of the direct sum of two comodules onto the first summand. -/
def prodFst (M N : FDComod k A) : prod M N ⟶ M :=
  ofHom (M := prod M N) (LinearMap.fst k M N) (rTensor_fst_comp_prodCoact M N).symm

/-- The projection of the direct sum of two comodules onto the second summand. -/
def prodSnd (M N : FDComod k A) : prod M N ⟶ N :=
  ofHom (M := prod M N) (LinearMap.snd k M N) (rTensor_snd_comp_prodCoact M N).symm

/-- The direct sum of two comodules with its inclusions and projections. -/
def prodBicone (M N : FDComod k A) : BinaryBicone M N where
  pt := prod M N
  fst := prodFst M N
  snd := prodSnd M N
  inl := prodInl M N
  inr := prodInr M N
  inl_fst := hom_ext (LinearMap.fst_comp_inl k M N)
  inl_snd := hom_ext (LinearMap.snd_comp_inl k M N)
  inr_fst := hom_ext (LinearMap.fst_comp_inr k M N)
  inr_snd := hom_ext (LinearMap.snd_comp_inr k M N)

/-- The direct sum of two comodules is their biproduct. -/
def prodBiconeIsBilimit (M N : FDComod k A) : (prodBicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (hom_ext (inl_comp_fst_add_inr_comp_snd M N))

/-- The zero comodule. -/
def zero (k : Type u) (A : Type v) [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A] :
    FDComod k A where
  carrier := PUnit
  coact := 0
  coassoc := LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  counit := LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- The zero comodule is a zero object of the category of comodules. -/
theorem isZero_zero : IsZero (zero k A) := by
  rw [IsZero.iff_id_eq_zero]
  exact hom_ext (LinearMap.ext fun x => Subsingleton.elim (α := PUnit) _ _)

end FDComod
