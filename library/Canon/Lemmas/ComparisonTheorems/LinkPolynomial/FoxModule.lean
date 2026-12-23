/-
The module presented by the Fox matrix of a presentation whose generators all go to `t`.
-/
import Canon.Lemmas.Alexander.FoxCrowell
import Mathlib.LinearAlgebra.Prod

/-!
# The module presented by a Fox matrix

Let `φ` be a homomorphism of a group `G` onto the integers, and take a finite presentation of `G`.
The Fox matrix of the relators, read along `φ`, presents the direct sum of the Alexander module of
`(G, φ)` and a free module of rank one.  When `φ` sends every generator to `1`, the matrix does not
depend on `φ`: every generator is replaced by `t`.  So the first elementary ideal of this matrix is
the same for all presentations whose generators go to `1`, and, where it is principal, its
generators are the orders of the Alexander module.  This applies to the presentations of the group
of a link by positive meridians.

* `ComparisonTheorems.LinkPolynomial.nonempty_quotient_linearEquiv_prod`: a quotient with a linear form
  that takes the value `1`.
* `ComparisonTheorems.LinkPolynomial.nonempty_quotient_laurentMatrix_linearEquiv`,
  `ComparisonTheorems.LinkPolynomial.nonempty_quotient_linearEquiv_of_presentedGroup`: the module
  presented by the Fox matrix.
* `ComparisonTheorems.LinkPolynomial.elementaryIdeal_one_eq_of_presentedGroup`: the first elementary ideal
  does not depend on the presentation.
* `ComparisonTheorems.LinkPolynomial.isOrder_iff_elementaryIdeal_one_eq_span`: its generators are the
  orders of the Alexander module.
-/

open LaurentPolynomial

namespace ComparisonTheorems.LinkPolynomial

/-- Let `N` be a submodule of `M` on which a linear form `s` vanishes, and `v` an element of `M`
with `s v = 1`.  Then the quotient by `N` is the direct sum of the quotient by `N` and `v` and a
free module of rank one. -/
theorem nonempty_quotient_linearEquiv_prod {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {N : Submodule R M} (s : M →ₗ[R] R) (hs : N ≤ LinearMap.ker s) {v : M} (hv : s v = 1) :
    Nonempty ((M ⧸ N) ≃ₗ[R] (M ⧸ (N ⊔ Submodule.span R {v})) × R) := by
  let f : M →ₗ[R] (M ⧸ (N ⊔ Submodule.span R {v})) × R := (Submodule.mkQ _).prod s
  have hf : Function.Surjective f := by
    rintro ⟨m, a⟩
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    refine ⟨m + (a - s m) • v, Prod.ext ?_ ?_⟩
    · change Submodule.mkQ _ (m + (a - s m) • v) = Submodule.mkQ _ m
      have h0 : Submodule.mkQ (N ⊔ Submodule.span R {v}) v = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      rw [map_add, map_smul, h0, smul_zero, add_zero]
    · change s (m + (a - s m) • v) = a
      rw [map_add, map_smul, hv, smul_eq_mul, mul_one, add_sub_cancel]
  have hker : LinearMap.ker f = N := by
    ext m
    rw [LinearMap.ker_prod, Submodule.ker_mkQ, Submodule.mem_inf, Submodule.mem_sup]
    constructor
    · rintro ⟨⟨n, hn, w, hw, rfl⟩, h⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [LinearMap.mem_ker, map_add, map_smul, hv, hs hn, zero_add, smul_eq_mul, mul_one] at h
      rwa [h, zero_smul, add_zero]
    · exact fun hm => ⟨⟨m, hm, 0, Submodule.zero_mem _, add_zero m⟩, hs hm⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)⟩

section Fox

variable {α ι : Type*} [DecidableEq α] [Fintype α] {G : Type*} [Group G]
  (r : ι → FreeGroup α) (π : FreeGroup α →* G) (hπ : Function.Surjective π)
  (hker : π.ker = Subgroup.normalClosure (Set.range r))
  (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)

include hπ hker in
/-- **The module presented by the Fox matrix.**  Let `φ` be a homomorphism of a group `G` onto the
integers, and take a finitely generated presentation of `G`.  The quotient of the free module on
the generators by the rows of the Fox matrix, read along `φ`, is the direct sum of the Alexander
module of `(G, φ)` and a free module of rank one. -/
theorem nonempty_quotient_laurentMatrix_linearEquiv :
    Nonempty (((α → ℤ[T;T⁻¹]) ⧸ Submodule.span ℤ[T;T⁻¹]
      (Set.range (Alexander.laurentMatrix r (φ.comp π)))) ≃ₗ[ℤ[T;T⁻¹]]
        Alexander.Module φ hφ × ℤ[T;T⁻¹]) := by
  obtain ⟨g₀, hg₀⟩ := hφ (Multiplicative.ofAdd 1)
  obtain ⟨w₀, rfl⟩ := hπ g₀
  have hr : ∀ i, (φ.comp π) (r i) = 1 := fun i => by
    rw [MonoidHom.comp_apply, Alexander.map_relator_eq_one r π hker, map_one]
  -- the linear form that vanishes on the rows and is `1` on the differential of `w₀`
  let s : (α → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] := dotProductBilin ℤ[T;T⁻¹] ℤ[T;T⁻¹]
    fun j => Alexander.geom (Multiplicative.toAdd ((φ.comp π) (FreeGroup.of j)))
  have hs : ∀ w, s (Alexander.laurentRow (φ.comp π) w) =
      Alexander.geom (Multiplicative.toAdd ((φ.comp π) w)) := fun w =>
    (dotProduct_comm _ _).trans (Alexander.laurentRow_dotProduct_geom (φ.comp π) w)
  obtain ⟨e⟩ := nonempty_quotient_linearEquiv_prod (N := Submodule.span ℤ[T;T⁻¹]
    (Set.range (Alexander.laurentMatrix r (φ.comp π)))) s (by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [Alexander.laurentMatrix_row, SetLike.mem_coe, LinearMap.mem_ker, hs, hr, toAdd_one,
        Alexander.geom_zero]) (v := Alexander.laurentRow (φ.comp π) w₀) (by
      rw [hs, MonoidHom.comp_apply, hg₀, toAdd_ofAdd, Alexander.geom_one])
  have hrel : Submodule.span ℤ[T;T⁻¹] (Set.range (Alexander.laurentMatrix r (φ.comp π))) ⊔
      Submodule.span ℤ[T;T⁻¹] {Alexander.laurentRow (φ.comp π) w₀} =
        Alexander.relSubmodule r π φ w₀ := by
    rw [← Submodule.span_union, Alexander.relSubmodule, Option.range_eq, Set.union_singleton]
    rfl
  exact ⟨e.trans (((Submodule.quotEquivOfEq _ _ hrel).trans
    (Alexander.Module.presentationEquiv r π φ w₀ hπ hker hφ hg₀).symm).prodCongr
      (LinearEquiv.refl _ _))⟩

end Fox

/-! ### Presentations on generators with the same value -/

section Presented

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
  {n k : ℕ} {r : Fin k → FreeGroup (Fin n)} (e : PresentedGroup (Set.range r) ≃* G)
  (he : ∀ j, φ (e (PresentedGroup.of j)) = Multiplicative.ofAdd 1)

include he in
/-- A homomorphism of a presented group that sends every generator to `1`, on the free group. -/
theorem comp_presentedGroup_mk_eq_lift :
    φ.comp (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r))) =
      FreeGroup.lift fun _ => Multiplicative.ofAdd 1 :=
  FreeGroup.ext_hom _ _ fun j => by
    rw [FreeGroup.lift_apply_of]
    exact he j

include hφ he in
/-- The first elementary ideal of the Fox matrix, with every generator replaced by `t`, is the same
for all finite presentations of a group whose generators are sent to `1` by a given homomorphism of
the group onto the integers. -/
theorem elementaryIdeal_one_eq_of_presentedGroup {n' k' : ℕ} {r' : Fin k' → FreeGroup (Fin n')}
    (e' : PresentedGroup (Set.range r') ≃* G)
    (he' : ∀ j, φ (e' (PresentedGroup.of j)) = Multiplicative.ofAdd 1) :
    (Alexander.laurentMatrix r (FreeGroup.lift fun _ => Multiplicative.ofAdd 1)).elementaryIdeal 1 =
      (Alexander.laurentMatrix r'
        (FreeGroup.lift fun _ => Multiplicative.ofAdd 1)).elementaryIdeal 1 := by
  rw [← comp_presentedGroup_mk_eq_lift φ e he, ← comp_presentedGroup_mk_eq_lift φ e' he']
  exact Alexander.elementaryIdeal_one_laurentMatrix_eq_of_presentations r _
    (Alexander.surjective_comp_presentedGroup_mk _ e) (Alexander.ker_comp_presentedGroup_mk _ e) φ
    r' _ (Alexander.surjective_comp_presentedGroup_mk _ e')
    (Alexander.ker_comp_presentedGroup_mk _ e') hφ

include he in
/-- If the first elementary ideal of the Fox matrix, with every generator replaced by `t`, is
principal, its generators are the orders of the Alexander module. -/
theorem isOrder_iff_elementaryIdeal_one_eq_span {Δ₀ : ℤ[T;T⁻¹]}
    (h : (Alexander.laurentMatrix r
      (FreeGroup.lift fun _ => Multiplicative.ofAdd 1)).elementaryIdeal 1 = Ideal.span {Δ₀})
    (Δ : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ ↔
      (Alexander.laurentMatrix r
        (FreeGroup.lift fun _ => Multiplicative.ofAdd 1)).elementaryIdeal 1 = Ideal.span {Δ} := by
  rw [h, Ideal.span_singleton_eq_span_singleton, Associated.comm]
  rw [← comp_presentedGroup_mk_eq_lift φ e he] at h
  exact Alexander.isOrder_module_iff_associated r _
    (Alexander.surjective_comp_presentedGroup_mk _ e) (Alexander.ker_comp_presentedGroup_mk _ e) φ
    hφ h Δ

include he in
/-- The Fox matrix of a presentation, with every generator replaced by `t`, presents the direct sum
of the Alexander module and a free module of rank one. -/
theorem nonempty_quotient_linearEquiv_of_presentedGroup :
    Nonempty (((Fin n → ℤ[T;T⁻¹]) ⧸ Submodule.span ℤ[T;T⁻¹] (Set.range
      (Alexander.laurentMatrix r (FreeGroup.lift fun _ => Multiplicative.ofAdd 1)))) ≃ₗ[ℤ[T;T⁻¹]]
        Alexander.Module φ hφ × ℤ[T;T⁻¹]) := by
  rw [← comp_presentedGroup_mk_eq_lift φ e he]
  exact nonempty_quotient_laurentMatrix_linearEquiv r _
    (Alexander.surjective_comp_presentedGroup_mk _ e) (Alexander.ker_comp_presentedGroup_mk _ e) φ
    hφ

end Presented

end ComparisonTheorems.LinkPolynomial
