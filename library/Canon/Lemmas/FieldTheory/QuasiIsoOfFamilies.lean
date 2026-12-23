/-
Cochain complexes of modules as complexes of elements.
-/
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.FieldTheory.WeissDescentReduction

/-!
# Quasi-isomorphisms of complexes of elements

The elements of a cochain complex of modules, as families with one entry, form a complex of
elements. A map of cochain complexes is a quasi-isomorphism if and only if it is one on these
complexes of elements.

## Main results

* `isQuasiIsoOn_families_iff`
-/

open CategoryTheory

universe u v

variable {R : Type u} [Ring R]

namespace CochainComplex

variable (K : CochainComplex (ModuleCat.{v} R) ℤ)

/-- The families of elements of `K` with no entry outside degree `m`. -/
def familiesOn (m : ℤ) : Set (∀ q, K.X q) :=
  {b | ∀ q, q ≠ m → b q = 0}

/-- The differential of `K` on families of elements. -/
def familiesD (_ : ℤ) (b : ∀ q, K.X q) : ∀ q, K.X q := fun q =>
  K.d (q - 1) q (b (q - 1))

variable {K} in
/-- The entry of the differential of a family. -/
theorem familiesD_apply (b : ∀ q, K.X q) {p q : ℤ} (h : p + 1 = q) (m : ℤ) :
    K.familiesD m b q = K.d p q (b p) := by
  obtain rfl : p = q - 1 := by omega
  rfl

/-- The elements of a cochain complex of modules, each a family with one entry, form a complex of
elements. -/
theorem isComplexOn_families : IsComplexOn K.familiesOn K.familiesD where
  zero_mem _ _ _ := rfl
  sub_mem m a ha b hb q hq := by
    rw [Pi.sub_apply, ha q hq, hb q hq, sub_zero]
  d_mem m a ha q hq := by
    rw [familiesD, ha (q - 1) (by omega), map_zero]
  d_sub m a _ b _ := funext fun q => map_sub _ _ _
  d_d m a _ := funext fun q => by
    rw [familiesD, familiesD, ← ConcreteCategory.comp_apply, K.d_comp_d]
    rfl

variable {K} in
/-- Two families with no entry outside degree `m` are equal when their entries there are. -/
theorem familiesOn_ext {m : ℤ} {a b : ∀ q, K.X q} (ha : a ∈ K.familiesOn m)
    (hb : b ∈ K.familiesOn m) (h : a m = b m) : a = b := funext fun q => by
  obtain rfl | hq := eq_or_ne q m
  exacts [h, (ha q hq).trans (hb q hq).symm]

variable {K} in
/-- Every element of degree `m` is the entry of a family. -/
theorem exists_mem_familiesOn {m : ℤ} (x : K.X m) : ∃ b ∈ K.familiesOn m, b m = x :=
  ⟨Pi.single (M := fun q => K.X q) m x,
    fun _ hq => Pi.single_eq_of_ne (M := fun q => K.X q) hq x,
    Pi.single_eq_same (M := fun q => K.X q) m x⟩

end CochainComplex

open CochainComplex

variable {K L : CochainComplex (ModuleCat.{v} R) ℤ}

/-- **Quasi-isomorphisms of complexes of elements.** A map of cochain complexes of modules is a
quasi-isomorphism if and only if the map of families with one entry is one in the sense of
`IsQuasiIsoOn`. -/
theorem isQuasiIsoOn_families_iff (φ : K ⟶ L) :
    IsQuasiIsoOn K.familiesOn K.familiesD L.familiesOn L.familiesD (fun b q => φ.f q (b q)) ↔
      QuasiIso φ := by
  have hiff (m : ℤ) := HomologicalComplex.moduleCat_quasiIsoAt_iff φ (m - 1) m (m + 1)
    ((ComplexShape.up ℤ).prev_eq' (sub_add_cancel m 1)) ((ComplexShape.up ℤ).next_eq' rfl)
  have hd {M : CochainComplex (ModuleCat.{v} R) ℤ} {m : ℤ} {b : ∀ q, M.X q}
      (hb : b ∈ M.familiesOn m) : M.familiesD m b = 0 ↔ M.d m (m + 1) (b m) = 0 := by
    rw [← familiesD_apply b rfl m]
    exact ⟨fun h => congrFun h _, familiesOn_ext (M.isComplexOn_families.d_mem m b hb)
      (M.isComplexOn_families.zero_mem _)⟩
  have hφ {m : ℤ} {b : ∀ q, K.X q} (hb : b ∈ K.familiesOn m) :
      (fun q => φ.f q (b q)) ∈ L.familiesOn m := fun q hq =>
    (congrArg (φ.f q) (hb q hq)).trans (map_zero _)
  rw [quasiIso_iff]
  refine ⟨fun h m => (hiff m).2 ⟨fun z h0 => ?_, fun x w hx hw => ?_⟩, fun h =>
    ⟨K.isComplexOn_families, L.isComplexOn_families, fun m c hc => hφ hc,
      fun m a _ b _ => funext fun q => map_sub _ _ _, fun m c _ => funext fun q => ?_,
      fun m x hx hdx => ?_, fun m c hc hdc y hy he => ?_⟩⟩
  · obtain ⟨z, hz, rfl⟩ := exists_mem_familiesOn z
    obtain ⟨c, hc, hdc, y, -, he⟩ := h.exists_cocycle m z hz ((hd hz).2 h0)
    refine ⟨c m, -y (m - 1), (hd hc).1 hdc, ?_⟩
    have he : φ.f m (c m) - z m = L.d (m - 1) m (y (m - 1)) := congrFun he m
    rw [map_neg, ← he]
    abel
  · obtain ⟨x, hx', rfl⟩ := exists_mem_familiesOn x
    obtain ⟨w, hw', rfl⟩ := exists_mem_familiesOn w
    obtain ⟨b, -, hb⟩ := h.exists_primitive m x hx' ((hd hx').2 hx) w hw'
      (familiesOn_ext (hφ hx') (L.isComplexOn_families.d_pred_mem hw') hw)
    exact ⟨b (m - 1), (congrFun hb m).symm⟩
  · rw [familiesD, familiesD, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      φ.comm]
  · obtain ⟨x', w, hx', he⟩ := ((hiff m).1 (h m)).1 (x m) ((hd hx).1 hdx)
    obtain ⟨c, hc, rfl⟩ := exists_mem_familiesOn x'
    obtain ⟨y, hy, rfl⟩ := exists_mem_familiesOn w
    have hy' := L.isComplexOn_families.neg_mem hy
    refine ⟨c, hc, (hd hc).2 hx', -y, hy', familiesOn_ext
      (L.isComplexOn_families.sub_mem m _ (hφ hc) x hx) (L.isComplexOn_families.d_pred_mem hy') ?_⟩
    change φ.f m (c m) - x m = L.d (m - 1) m (-y (m - 1))
    rw [he, map_neg]
    abel
  · obtain ⟨b, hb⟩ := ((hiff m).1 (h m)).2 (c m) (y (m - 1)) ((hd hc).1 hdc) (congrFun he m)
    obtain ⟨b, hb', rfl⟩ := exists_mem_familiesOn b
    exact ⟨b, hb', familiesOn_ext (K.isComplexOn_families.d_pred_mem hb') hc hb.symm⟩
