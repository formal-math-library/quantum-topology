import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates

/-!
# Coordinates at a point

Coordinates of an algebra remain coordinates when constants are subtracted from them, so that they
vanish at a given point. A derivation that vanishes on the coordinates is zero, so by Nakayama's
lemma they then generate the ideal of the point on a neighbourhood of it.

## Main definition and result

* `DerivedGeometry.CoordinateSystem.translate`: coordinates minus constants.
* `DerivedGeometry.CoordinateSystem.exists_mul_mem_span`: the ideal of the point.
-/

noncomputable section

namespace DerivedGeometry

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]

namespace CoordinateSystem

/-- Coordinates minus constants are coordinates. -/
def translate (c : CoordinateSystem k A ι) (a : ι → k) : CoordinateSystem k A ι where
  coord i := c.coord i - algebraMap k A (a i)
  basis := c.basis
  basis_apply i := by rw [c.basis_apply, map_sub, Derivation.map_algebraMap, sub_zero]

/-- Near a point at which the coordinates vanish they generate its ideal. -/
theorem exists_mul_mem_span [IsNoetherianRing A] (c : CoordinateSystem k A ι) (z : A →ₐ[k] k)
    (hz : ∀ i, z (c.coord i) = 0) :
    ∃ g, z g = 1 ∧ ∀ a, z a = 0 → g * a ∈ Ideal.span (Set.range c.coord) := by
  set I := RingHom.ker z with hI
  set N := Ideal.span (Set.range c.coord) with hN
  let J := N ⊔ I * I
  let l : A →ₗ[k] A := LinearMap.id - (Algebra.linearMap k A).comp z.toLinearMap
  have hl (a : A) : l a = a - algebraMap k A (z a) := rfl
  have hlI (a : A) : l a ∈ I := by
    rw [hI, RingHom.mem_ker, hl, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  let d : Derivation k A (A ⧸ J) := Derivation.mk' ((Ideal.Quotient.mkₐ k J).toLinearMap.comp l)
    fun a b ↦ by
      change Ideal.Quotient.mk J (l (a * b)) =
        Ideal.Quotient.mk J (a * l b) + Ideal.Quotient.mk J (b * l a)
      rw [← map_add, Ideal.Quotient.eq, ← neg_mem_iff]
      refine Set.mem_of_eq_of_mem ?_
        ((le_sup_right : I * I ≤ J) (Ideal.mul_mem_mul (hlI a) (hlI b)))
      simp only [hl, map_mul]
      ring
  have hd : d = 0 := c.derivation_ext fun i ↦ Ideal.Quotient.eq_zero_iff_mem.2 <| by
    rw [hl, hz, map_zero, sub_zero]
    exact (le_sup_left : N ≤ J) (Ideal.subset_span ⟨i, rfl⟩)
  have hIJ : I ≤ N ⊔ I • I := fun a ha ↦ by
    have h : l a ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 (Derivation.congr_fun hd a)
    rwa [hl, RingHom.mem_ker.1 ha, map_zero, sub_zero] at h
  obtain ⟨g, hg, hgI⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian I) le_rfl hIJ
  refine ⟨g, ?_, fun a ha ↦ hgI (Submodule.smul_mem_pointwise_smul a g I ha)⟩
  rwa [hI, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hg

/-- On a neighbourhood of a point at which the coordinates vanish they generate its ideal. -/
theorem ker_eq_span_localization (c : CoordinateSystem k A ι) {z : A →ₐ[k] k}
    (hz : ∀ i, z (c.coord i) = 0) {g : A}
    (hg : ∀ a, z a = 0 → g * a ∈ Ideal.span (Set.range c.coord)) {B : Type*} [CommRing B]
    [Algebra A B] [Algebra k B] [IsScalarTower k A B] [IsLocalization.Away g B] {z' : B →ₐ[k] k}
    (hz' : ∀ a, z' (algebraMap A B a) = z a) :
    RingHom.ker z' = Ideal.span (Set.range (c.localization (.powers g) B).coord) := by
  refine le_antisymm (fun b hb ↦ ?_) (Ideal.span_le.2 ?_)
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g b
    have hza : z a = 0 := by
      rw [← hz', ← ha, map_mul, RingHom.mem_ker.1 hb, zero_mul]
    have h := Ideal.mem_map_of_mem (algebraMap A B) (hg a hza)
    rw [Ideal.map_span, ← Set.range_comp, map_mul, ← ha, mul_left_comm] at h
    have hu : IsUnit (algebraMap A B g) := IsLocalization.Away.algebraMap_isUnit g
    exact (Ideal.mul_unit_mem_iff_mem _ (hu.mul (hu.pow n))).1 h
  · rintro _ ⟨i, rfl⟩
    exact (hz' _).trans (hz i)

end CoordinateSystem

end DerivedGeometry
