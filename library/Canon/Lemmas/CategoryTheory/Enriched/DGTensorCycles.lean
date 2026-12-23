import Canon.CategoryTheory.Enriched.DGSymmetricMonoidal
import Canon.Lemmas.CategoryTheory.Enriched.DGHomotopy

/-!
# Cycles and boundaries under the tensor product of a dgsm category

In a differential graded symmetric monoidal category the tensor product of two closed morphisms
is closed, and the tensor product of a closed morphism with a boundary, on either side, is a
boundary. These are the facts that let the tensor product of morphisms pass to the homology of
the complexes of morphisms. The inverses of the associativity isomorphisms are closed as well.
-/

universe v u w

namespace CategoryTheory

namespace EnrichedDGCategory

open SymmetricMonoidal

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
  [SymmetricMonoidal k C]

/-- The Leibniz rule for the tensor product of morphisms, with the degrees `p'`, `q'`, `n'` of the
differentials named by `p' + 1 = p`, `q' + 1 = q` and `n' + 1 = n`. -/
theorem d_tensorHom_of_eq {X X' Y Y' : C} (p q n p' q' n' : ℤ) (h : p + q = n) (hp : p' + 1 = p)
    (hq : q' + 1 = q) (hn : n' + 1 = n) (f : (hom (k := k) X X').X p)
    (g : (hom (k := k) Y Y').X q) :
    ((hom (k := k) (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y')).d n n').hom
        (tensorHom p q n h f g) =
      tensorHom p' q n' (by omega) (((hom (k := k) X X').d p p').hom f) g +
        p.negOnePow • tensorHom p q' n' (by omega) f (((hom (k := k) Y Y').d q q').hom g) := by
  obtain rfl : p' = p - 1 := by omega
  obtain rfl : q' = q - 1 := by omega
  obtain rfl : n' = n - 1 := by omega
  exact d_tensorHom p q n h f g

/-- The tensor product of two closed morphisms is closed. -/
theorem d_tensorHom_eq_zero {X X' Y Y' : C} {p q n : ℤ} (h : p + q = n)
    {f : (hom (k := k) X X').X p} {g : (hom (k := k) Y Y').X q}
    (hf : ((hom (k := k) X X').d p (p - 1)).hom f = 0)
    (hg : ((hom (k := k) Y Y').d q (q - 1)).hom g = 0) :
    ((hom (k := k) (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y')).d n (n - 1)).hom
      (tensorHom p q n h f g) = 0 := by
  rw [d_tensorHom, hf, hg, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- The tensor product `(d z) ⊗ g` of a boundary with a closed morphism `g` is a boundary: it is
`d (z ⊗ g)`. Here `z` has any degree `m`, the differential from degree `m` to degree `p` being
zero unless `m = p + 1`. -/
theorem tensorHom_d_mem_range {X X' Y Y' : C} {m p q n m' : ℤ} (h : p + q = n) (hm : m + q = m')
    (z : (hom (k := k) X X').X m) {g : (hom (k := k) Y Y').X q}
    (hg : ((hom (k := k) Y Y').d q (q - 1)).hom g = 0) :
    tensorHom p q n h (((hom (k := k) X X').d m p).hom z) g ∈ LinearMap.range
      ((hom (k := k) (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y')).d m' n).hom := by
  by_cases hmp : p + 1 = m
  · refine ⟨tensorHom m q m' hm z g, ?_⟩
    rw [d_tensorHom_of_eq (k := k) m q m' p (q - 1) n hm hmp (by omega) (by omega), hg, map_zero,
      smul_zero, add_zero]
  · rw [(hom (k := k) X X').shape m p hmp]
    simp

/-- The tensor product `f ⊗ (d z)` of a closed morphism `f` with a boundary is a boundary: it is
`± d (f ⊗ z)`. Here `z` has any degree `m`, the differential from degree `m` to degree `q` being
zero unless `m = q + 1`. -/
theorem tensorHom_d_mem_range' {X X' Y Y' : C} {m p q n m' : ℤ} (h : p + q = n) (hm : p + m = m')
    {f : (hom (k := k) X X').X p} (hf : ((hom (k := k) X X').d p (p - 1)).hom f = 0)
    (z : (hom (k := k) Y Y').X m) :
    tensorHom p q n h f (((hom (k := k) Y Y').d m q).hom z) ∈ LinearMap.range
      ((hom (k := k) (tensorObj (k := k) X Y) (tensorObj (k := k) X' Y')).d m' n).hom := by
  by_cases hmq : q + 1 = m
  · refine ⟨p.negOnePow • tensorHom p m m' hm f z, ?_⟩
    rw [Units.smul_def, map_zsmul,
      d_tensorHom_of_eq (k := k) p m m' (p - 1) q n hm (by omega) hmq (by omega), hf, map_zero,
      LinearMap.zero_apply, zero_add, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]
  · rw [(hom (k := k) Y Y').shape m q hmq]
    simp

/-- The inverse of the associativity isomorphism is closed. -/
theorem d_associatorInv (X Y Z : C) :
    ((hom (k := k) (tensorObj (k := k) X (tensorObj (k := k) Y Z))
      (tensorObj (k := k) (tensorObj (k := k) X Y) Z)).d 0 (-1)).hom (associatorInv X Y Z) = 0 := by
  have h₁ := leibniz (k := k) 0 0 0 (-1) (-1) (-1) rfl (by norm_num) (by norm_num) (by norm_num)
    (associatorInv (k := k) X Y Z) (associator (k := k) X Y Z)
  rw [associatorInv_comp_associator, d_id, d_associator, map_zero, smul_zero, add_zero] at h₁
  have h₂ := assoc (k := k) (-1) 0 0 (-1) 0 (-1) (by norm_num) (by norm_num) rfl (by norm_num)
    (((hom (k := k) (tensorObj (k := k) X (tensorObj (k := k) Y Z))
      (tensorObj (k := k) (tensorObj (k := k) X Y) Z)).d 0 (-1)).hom (associatorInv X Y Z))
    (associator (k := k) X Y Z) (associatorInv (k := k) X Y Z)
  rw [← h₁, associator_comp_associatorInv, comp_id, map_zero, LinearMap.zero_apply] at h₂
  exact h₂.symm

end EnrichedDGCategory

end CategoryTheory
