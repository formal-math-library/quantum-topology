import Canon.DerivedGeometry.DG.Quotient

/-!
# Two-sided ideals given degree by degree

A family of submodules, one in each degree of a dg algebra, that is stable under multiplication
by homogeneous elements generates a two-sided ideal whose members are the sums of members in the
single degrees. If the family is also stable under the differential the ideal is a dg ideal.

## Main definitions

* `DerivedGeometry.DGQuotient.homogeneousIdeal`: the ideal.

## Main results

* `DerivedGeometry.DGQuotient.isDGIdeal_homogeneousIdeal`: it is a dg ideal.
* `DerivedGeometry.DGQuotient.component_mem_of_mem_homogeneousIdeal`: its parts of one degree.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry.DGQuotient

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {F : ℤ → Submodule k A.carrier}

/-- The two-sided ideal of a family of submodules of the degrees stable under multiplication. -/
def homogeneousIdeal (F : ℤ → Submodule k A.carrier)
    (hl : ∀ ⦃i j a x⦄, a ∈ A.deg i → x ∈ F j → a * x ∈ F (i + j))
    (hr : ∀ ⦃i j a x⦄, a ∈ A.deg i → x ∈ F j → x * a ∈ F (j + i)) : TwoSidedIdeal A.carrier :=
  TwoSidedIdeal.mk' ((⨆ i, F i : Submodule k A.carrier) : Set A.carrier) (zero_mem (⨆ i, F i))
    (fun hx hy => add_mem hx hy) (fun hx => neg_mem hx)
    (fun {a x} hx => by
      induction hx using Submodule.iSup_induction' with
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | mem j x hx =>
        induction a using DirectSum.Decomposition.inductionOn A.deg with
        | zero => rw [zero_mul]; exact zero_mem _
        | add a b ha hb => rw [add_mul]; exact add_mem ha hb
        | @homogeneous i a => exact Submodule.mem_iSup_of_mem (i + j) (hl a.2 hx))
    (fun {x a} hx => by
      induction hx using Submodule.iSup_induction' with
      | zero => rw [zero_mul]; exact zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | mem j x hx =>
        induction a using DirectSum.Decomposition.inductionOn A.deg with
        | zero => rw [mul_zero]; exact zero_mem _
        | add a b ha hb => rw [mul_add]; exact add_mem ha hb
        | @homogeneous i a => exact Submodule.mem_iSup_of_mem (j + i) (hr a.2 hx))

variable {hl : ∀ ⦃i j a x⦄, a ∈ A.deg i → x ∈ F j → a * x ∈ F (i + j)}
  {hr : ∀ ⦃i j a x⦄, a ∈ A.deg i → x ∈ F j → x * a ∈ F (j + i)}

/-- Membership is membership in the sum of the submodules. -/
theorem mem_homogeneousIdeal {x : A.carrier} :
    x ∈ homogeneousIdeal F hl hr ↔ x ∈ ⨆ i, F i :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- A member of one of the submodules is a member of the ideal. -/
theorem mem_homogeneousIdeal_of_mem {i : ℤ} {x : A.carrier} (hx : x ∈ F i) :
    x ∈ homogeneousIdeal F hl hr :=
  mem_homogeneousIdeal.2 (Submodule.mem_iSup_of_mem i hx)

/-- The part in degree `n` of a member lies in the submodule of degree `n`. -/
theorem component_mem_of_mem_homogeneousIdeal (hF : ∀ i, F i ≤ A.deg i) {x : A.carrier}
    (hx : x ∈ homogeneousIdeal F hl hr) (n : ℤ) : (decompose A.deg x n : A.carrier) ∈ F n := by
  have hx' := mem_homogeneousIdeal.1 hx
  clear hx
  induction hx' using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem hx hy
  | mem j x hx =>
    by_cases h : j = n
    · subst h
      rwa [decompose_of_mem_same _ (hF j hx)]
    · rw [decompose_of_mem_ne _ (hF j hx) h]
      exact zero_mem _

/-- A homogeneous member lies in the submodule of its degree. -/
theorem mem_of_mem_homogeneousIdeal (hF : ∀ i, F i ≤ A.deg i) {n : ℤ} {x : A.carrier}
    (hn : x ∈ A.deg n) (hx : x ∈ homogeneousIdeal F hl hr) : x ∈ F n := by
  have h := component_mem_of_mem_homogeneousIdeal hF hx n
  rwa [decompose_of_mem_same _ hn] at h

/-- The ideal is a dg ideal when the family is stable under the differential. -/
theorem isDGIdeal_homogeneousIdeal (hF : ∀ i, F i ≤ A.deg i)
    (hd : ∀ ⦃i x⦄, x ∈ F i → A.d x ∈ F (i - 1)) :
    IsDGIdeal A (homogeneousIdeal F hl hr) where
  component_mem hx n :=
    mem_homogeneousIdeal_of_mem (component_mem_of_mem_homogeneousIdeal hF hx n)
  d_mem {x} hx := by
    have hx' := mem_homogeneousIdeal.1 hx
    clear hx
    induction hx' using Submodule.iSup_induction' with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mem j x hx => exact mem_homogeneousIdeal_of_mem (hd hx)

end DerivedGeometry.DGQuotient
