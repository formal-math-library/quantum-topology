import Canon.CategoryTheory.Enriched.DifferentialGraded

/-!
# Cycles and boundaries under the composition of a differential graded category

In a differential graded category the composite of two closed morphisms is closed, and the
composite of a closed morphism with a boundary, on either side, is a boundary. These are the
facts that let composition pass to the homology of the complexes of morphisms.
-/

universe v u w

namespace CategoryTheory

namespace EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- The composite of two closed morphisms is closed. -/
theorem d_comp_eq_zero {X Y Z : C} {p q n : ℤ} (h : p + q = n) {g : (hom (k := k) Y Z).X p}
    {f : (hom (k := k) X Y).X q} (hg : ((hom (k := k) Y Z).d p (p - 1)).hom g = 0)
    (hf : ((hom (k := k) X Y).d q (q - 1)).hom f = 0) :
    ((hom (k := k) X Z).d n (n - 1)).hom (comp p q n h g f) = 0 := by
  rw [leibniz (k := k) p q n (p - 1) (q - 1) (n - 1) h (by omega) (by omega) (by omega), hg, hf,
    map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

/-- The composite `(d z) ∘ f` of a boundary with a closed morphism `f` is a boundary: it is
`d (z ∘ f)`. Here `z` has any degree `m`, the differential from degree `m` to degree `p` being
zero unless `m = p + 1`. -/
theorem comp_d_mem_range {X Y Z : C} {m p q n m' : ℤ} (h : p + q = n) (hm : m + q = m')
    (z : (hom (k := k) Y Z).X m) {f : (hom (k := k) X Y).X q}
    (hf : ((hom (k := k) X Y).d q (q - 1)).hom f = 0) :
    comp p q n h (((hom (k := k) Y Z).d m p).hom z) f ∈
      LinearMap.range ((hom (k := k) X Z).d m' n).hom := by
  by_cases hmp : p + 1 = m
  · refine ⟨comp m q m' hm z f, ?_⟩
    rw [leibniz (k := k) m q m' p (q - 1) n hm hmp (by omega) (by omega), hf, map_zero,
      smul_zero, add_zero]
  · rw [(hom (k := k) Y Z).shape m p hmp]
    simp

/-- The composite `g ∘ (d z)` of a closed morphism `g` with a boundary is a boundary: it is
`± d (g ∘ z)`. Here `z` has any degree `m`, the differential from degree `m` to degree `q` being
zero unless `m = q + 1`. -/
theorem comp_d_mem_range' {X Y Z : C} {m p q n m' : ℤ} (h : p + q = n) (hm : p + m = m')
    {g : (hom (k := k) Y Z).X p} (hg : ((hom (k := k) Y Z).d p (p - 1)).hom g = 0)
    (z : (hom (k := k) X Y).X m) :
    comp p q n h g (((hom (k := k) X Y).d m q).hom z) ∈
      LinearMap.range ((hom (k := k) X Z).d m' n).hom := by
  by_cases hmq : q + 1 = m
  · refine ⟨p.negOnePow • comp p m m' hm g z, ?_⟩
    rw [Units.smul_def, map_zsmul,
      leibniz (k := k) p m m' (p - 1) q n hm (by omega) hmq (by omega), hg, map_zero,
      LinearMap.zero_apply, zero_add, ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul]
  · rw [(hom (k := k) X Y).shape m q hmq]
    simp

end EnrichedDGCategory

end CategoryTheory
