/-
Retracts of finite-dimensional comodules: the image of an idempotent comodule endomorphism.
-/
import Canon.Comodule.Basic

/-!
# Retracts of comodules

Let `M` be a finite-dimensional comodule and `Y` a finite-dimensional vector space with linear
maps `i : Y → M` and `r : M → Y` such that `r ∘ i = id` and `i ∘ r` is a comodule map. Then
`Y` is a comodule with coaction `(r ⊗ id) ∘ coact ∘ i`, and `i`, `r` are comodule maps. In
particular idempotent comodule endomorphisms split (`FDComod.image`).
-/

open scoped TensorProduct

open CategoryTheory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

section Retract

variable (M : FDComod k A) {Y : Type u} [AddCommGroup Y] [Module k Y] [Module.Finite k Y]
  (i : Y →ₗ[k] M) (r : M →ₗ[k] Y)

omit [Module.Finite k Y] in
theorem retract_aux (hri : r ∘ₗ i = LinearMap.id) (he : i ∘ₗ r ∈ homSubmodule M M) :
    i.rTensor A ∘ₗ (r.rTensor A ∘ₗ M.coact ∘ₗ i) = M.coact ∘ₗ i := by
  rw [mem_homSubmodule] at he
  rw [← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, ← LinearMap.comp_assoc, ← he,
    LinearMap.comp_assoc, LinearMap.comp_assoc, hri, LinearMap.comp_id]

/-- The comodule structure on a retract `Y` of the vector space of a comodule `M`, when the
idempotent `i ∘ r` of `M` is a comodule map: the coaction is `(r ⊗ id) ∘ coact ∘ i`. -/
def retract (hri : r ∘ₗ i = LinearMap.id) (he : i ∘ₗ r ∈ homSubmodule M M) : FDComod k A where
  carrier := Y
  coact := r.rTensor A ∘ₗ M.coact ∘ₗ i
  coassoc := by
    have h1 : (TensorProduct.assoc k Y A A).toLinearMap ∘ₗ (r.rTensor A).rTensor A =
        r.rTensor (A ⊗[k] A) ∘ₗ (TensorProduct.assoc k M A A).toLinearMap := by
      apply TensorProduct.ext_threefold
      intro m a b
      rfl
    calc (TensorProduct.assoc k Y A A).toLinearMap ∘ₗ
          (r.rTensor A ∘ₗ M.coact ∘ₗ i).rTensor A ∘ₗ (r.rTensor A ∘ₗ M.coact ∘ₗ i)
        = (TensorProduct.assoc k Y A A).toLinearMap ∘ₗ (r.rTensor A).rTensor A ∘ₗ
            M.coact.rTensor A ∘ₗ (i.rTensor A ∘ₗ (r.rTensor A ∘ₗ M.coact ∘ₗ i)) := by
          rw [LinearMap.rTensor_comp, LinearMap.rTensor_comp]
          rfl
      _ = r.rTensor (A ⊗[k] A) ∘ₗ ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ
            M.coact.rTensor A ∘ₗ M.coact) ∘ₗ i := by
          rw [retract_aux M i r hri he, ← LinearMap.comp_assoc, h1]
          rfl
      _ = (Coalgebra.comul (R := k) (A := A)).lTensor Y ∘ₗ (r.rTensor A ∘ₗ M.coact ∘ₗ i) := by
          rw [M.coassoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
            LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
          rfl
  counit := by
    calc (Coalgebra.counit (R := k) (A := A)).lTensor Y ∘ₗ (r.rTensor A ∘ₗ M.coact ∘ₗ i)
        = r.rTensor k ∘ₗ ((Coalgebra.counit (R := k) (A := A)).lTensor M ∘ₗ M.coact) ∘ₗ i := by
          rw [← LinearMap.comp_assoc, LinearMap.lTensor_comp_rTensor,
            ← LinearMap.rTensor_comp_lTensor]
          rfl
      _ = (TensorProduct.mk k Y k).flip 1 := by
          rw [M.counit]
          ext y
          simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
            LinearMap.rTensor_tmul]
          rw [← LinearMap.comp_apply r i, hri, LinearMap.id_apply]

/-- The inclusion of a retract is a comodule map. -/
def retractι (hri : r ∘ₗ i = LinearMap.id) (he : i ∘ₗ r ∈ homSubmodule M M) :
    retract M i r hri he ⟶ M :=
  ofHom i (retract_aux M i r hri he).symm

/-- The projection onto a retract is a comodule map. -/
def retractπ (hri : r ∘ₗ i = LinearMap.id) (he : i ∘ₗ r ∈ homSubmodule M M) :
    M ⟶ retract M i r hri he :=
  ofHom r (by
    rw [mem_homSubmodule] at he
    change (r.rTensor A ∘ₗ M.coact ∘ₗ i) ∘ₗ r = r.rTensor A ∘ₗ M.coact
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, he, ← LinearMap.comp_assoc,
      ← LinearMap.rTensor_comp, ← LinearMap.comp_assoc, hri, LinearMap.id_comp])

theorem retractι_π (hri : r ∘ₗ i = LinearMap.id) (he : i ∘ₗ r ∈ homSubmodule M M) :
    retractι M i r hri he ≫ retractπ M i r hri he = 𝟙 _ :=
  hom_ext hri

theorem retractπ_ι (hri : r ∘ₗ i = LinearMap.id) (he : i ∘ₗ r ∈ homSubmodule M M) :
    Hom.toLinearMap (retractπ M i r hri he ≫ retractι M i r hri he) = i ∘ₗ r :=
  rfl

end Retract

/-- The image of an idempotent endomorphism `e` of a comodule `M`, as a comodule: the range of
`e` with the coaction of `M` followed by `e` on the first factor. -/
def image {M : FDComod k A} (e : M ⟶ M) (he : e ≫ e = e) : FDComod k A :=
  retract M (LinearMap.range (Hom.toLinearMap e)).subtype (Hom.toLinearMap e).rangeRestrict
    (by
      ext ⟨y, m, rfl⟩
      exact LinearMap.congr_fun (congrArg Hom.toLinearMap he) m)
    (by
      have h : (LinearMap.range (Hom.toLinearMap e)).subtype ∘ₗ
          (Hom.toLinearMap e).rangeRestrict = Hom.toLinearMap e := by
        ext m
        rfl
      rw [h]
      exact e.2)

/-- The inclusion of the image of an idempotent. -/
def imageι {M : FDComod k A} (e : M ⟶ M) (he : e ≫ e = e) : image e he ⟶ M :=
  retractι M _ _ _ _

/-- The projection onto the image of an idempotent. -/
def imageπ {M : FDComod k A} (e : M ⟶ M) (he : e ≫ e = e) : M ⟶ image e he :=
  retractπ M _ _ _ _

theorem imageι_π {M : FDComod k A} (e : M ⟶ M) (he : e ≫ e = e) :
    imageι e he ≫ imageπ e he = 𝟙 _ :=
  retractι_π M _ _ _ _

theorem imageπ_ι {M : FDComod k A} (e : M ⟶ M) (he : e ≫ e = e) :
    imageπ e he ≫ imageι e he = e :=
  hom_ext (by
    ext m
    rfl)

theorem imageι_comp {M : FDComod k A} (e : M ⟶ M) (he : e ≫ e = e) :
    imageι e he ≫ e = imageι e he := by
  have h := imageπ_ι e he
  calc imageι e he ≫ e = (imageι e he ≫ imageπ e he) ≫ imageι e he := by
        rw [Category.assoc, h]
    _ = imageι e he := by rw [imageι_π, Category.id_comp]

theorem comp_imageπ {M : FDComod k A} (e : M ⟶ M) (he : e ≫ e = e) :
    e ≫ imageπ e he = imageπ e he := by
  have h := imageπ_ι e he
  calc e ≫ imageπ e he = imageπ e he ≫ imageι e he ≫ imageπ e he := by
        rw [← Category.assoc, h]
    _ = imageπ e he := by rw [imageι_π, Category.comp_id]

end FDComod
