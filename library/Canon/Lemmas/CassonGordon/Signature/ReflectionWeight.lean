/-
The real signature weighted by the reflection in the invariant vectors.
-/
import Canon.Lemmas.CassonGordon.Signature.EigenSignature
import Canon.Lemmas.CassonGordon.Signature.FixedPart

/-!
# The reflection in the invariant vectors as a real weight

For a finite abelian group acting by isometries of a real symmetric form, the weight
`1 - 2 e`, `e` the average over the group, is `-1` on the invariant vectors and `1` on their
complement, so its signature is the signature minus twice that on the invariant vectors.

## Main results

* `LinearMap.BilinForm.signatureOn_compl₂_subgroupReflection`.
-/

open Finset Module MonoidAlgebra

noncomputable section

namespace LinearMap.BilinForm

variable {G : Type*} [CommGroup G] [Fintype G] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The real average over the whole group is the idempotent of the trivial character. -/
theorem mapRingHom_subgroupAverage_top (χ : G →* Circle) [Fintype (⊤ : Subgroup G)] :
    MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) (subgroupAverage (⊤ : Subgroup G)) =
      eigenIdempotent χ 0 := by
  classical
  ext g
  rw [coeff_eigenIdempotent, MonoidAlgebra.coeff_mapRingHom, eigenMultiplicity_zero]
  simp [subgroupAverage, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, Nat.card_eq_fintype_card]
  exact Finset.card_eq_one.2 ⟨⟨g, Subgroup.mem_top g⟩, by ext; simp [Subtype.ext_iff]⟩

/-- **The reflection in the invariant vectors** subtracts twice their signature. -/
theorem signatureOn_compl₂_subgroupReflection [FiniteDimensional ℝ V] (χ : G →* Circle)
    [Fintype (⊤ : Subgroup G)] {C : LinearMap.BilinForm ℝ V} {τ : Representation ℝ G V}
    (hC : C.IsSymm) (hτ : ∀ g x y, C (τ g x) (τ g y) = C x y) :
    LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
        (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) (subgroupReflection (⊤ : Subgroup G))))) ⊤ =
      C.signatureOn ⊤ - 2 * C.signatureOn (eigenPart χ τ 0) := by
  set e := τ.asAlgebraHom (eigenIdempotent χ 0)
  have hee : ∀ x, e (e x) = e x := fun x => by
    rw [← Module.End.mul_apply, ← map_mul, eigenIdempotent_mul_self]
  have hadj : ∀ x y, C x (e y) = C (e x) y :=
    apply_asAlgebraHom_real hτ (mapDomain_inv_eigenIdempotent χ 0)
  set B : LinearMap.BilinForm ℝ V := C.compl₂ (τ.asAlgebraHom
    (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) (subgroupReflection (⊤ : Subgroup G))))
  have hB : ∀ x y, B x y = C x y - 2 * C x (e y) := fun x y => by
    have h : MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) (subgroupReflection (⊤ : Subgroup G)) =
        1 - (2 : ℝ) • eigenIdempotent χ 0 := by
      ext g
      simp [subgroupReflection, ← mapRingHom_subgroupAverage_top χ, MonoidAlgebra.one_def,
        MonoidAlgebra.coeff_single]
    show C x (τ.asAlgebraHom _ y) = _
    rw [h]
    simp [e]
  have hBs : B.IsSymm := ⟨fun x y => by
    simp only [hB, hadj, hC.eq y x, hC.eq (e y) x]⟩
  have hdec : LinearMap.range e ⊔ LinearMap.ker e = ⊤ := eq_top_iff.2 fun x _ =>
    Submodule.mem_sup.2 ⟨e x, ⟨x, rfl⟩, x - e x, by simp [hee], add_sub_cancel _ _⟩
  have horth : ∀ x ∈ LinearMap.range e, ∀ y ∈ LinearMap.ker e, C x y = 0 := by
    rintro _ ⟨x, rfl⟩ y hy
    rw [← hadj, LinearMap.mem_ker.1 hy, map_zero]
  have hsame : ∀ (D D' : LinearMap.BilinForm ℝ V) (A : Submodule ℝ V),
      (∀ x ∈ A, D x x = D' x x) → D.signatureOn A = D'.signatureOn A := fun D D' A h =>
    signatureOn_eq_of_pullback D D' (p := A.subtype) (p' := A.subtype) A.range_subtype
      A.range_subtype fun x => h x x.2
  have h1 : B.signatureOn (LinearMap.range e) = (-C).signatureOn (LinearMap.range e) :=
    hsame _ _ _ fun _ ⟨x, hx⟩ => by
      subst hx
      rw [hB, hee]
      simp
      ring
  have h2 : B.signatureOn (LinearMap.ker e) = C.signatureOn (LinearMap.ker e) :=
    hsame _ _ _ fun x hx => by rw [hB, LinearMap.mem_ker.1 hx, map_zero]; ring
  rw [← hdec, signatureOn_sup hBs fun x hx y hy => by
      rw [hB, LinearMap.mem_ker.1 hy, map_zero, horth x hx y hy]; ring,
    h1, h2, signatureOn_sup hC horth, signatureOn_neg, eigenPart]
  ring

end LinearMap.BilinForm

end
