import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# The number of geometric points of the fibres of an étale scheme

## Main results

* `EtaleDuality.exists_card_algHom_le`: an étale `A`-algebra has a bounded number of homomorphisms
  to fields over `A`.
* `EtaleDuality.exists_card_le`: the number of the geometric points of a quasi-compact étale scheme
  over the same geometric point of the base is bounded.
-/

universe u

open CategoryTheory AlgebraicGeometry Scheme

noncomputable section

namespace EtaleDuality

section Algebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem exists_card_algHom_le_of_isStandardEtale [Algebra.IsStandardEtale A B] :
    ∃ d : ℕ, ∀ (Ω : Type u) [Field Ω] [Algebra A Ω] (S : Finset (B →ₐ[A] Ω)), S.card ≤ d := by
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := A) (S := B)
  refine ⟨P.f.natDegree, fun Ω _ _ S ↦ ?_⟩
  classical
  have h : Set.MapsTo (fun φ : B →ₐ[A] Ω ↦ φ P.x) S
      ((P.f.map (algebraMap A Ω)).roots.toFinset : Set Ω) := by
    intro φ _
    simpa [(P.monic_f.map (algebraMap A Ω)).ne_zero] using (P.hasMap.map φ).1
  have := Finset.card_le_card_of_injOn _ h fun φ _ ψ _ e ↦ P.hom_ext e
  exact this.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    Polynomial.natDegree_map_le))

/-- An étale algebra has a bounded number of homomorphisms to fields over the base. -/
theorem exists_card_algHom_le [Algebra.Etale A B] :
    ∃ d : ℕ, ∀ (Ω : Type u) [Field Ω] [Algebra A Ω] (S : Finset (B →ₐ[A] Ω)), S.card ≤ d := by
  classical
  let T : Set B := {f | Algebra.IsStandardEtale A (Localization.Away f)}
  have hT : Ideal.span T = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hT⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) M
    exact hf (hT (Ideal.subset_span h))
  obtain ⟨t, ht, ht'⟩ := (Ideal.span_eq_top_iff_finite _).1 hT
  have (f : t) : ∃ d : ℕ, ∀ (Ω : Type u) [Field Ω] [Algebra A Ω]
      (S : Finset (Localization.Away f.1 →ₐ[A] Ω)), S.card ≤ d :=
    have : Algebra.IsStandardEtale A (Localization.Away f.1) := ht f.2
    exists_card_algHom_le_of_isStandardEtale
  choose d hd using this
  refine ⟨∑ f, d f, fun Ω _ _ S ↦ ?_⟩
  let T (f : t) : Finset (B →ₐ[A] Ω) := {φ ∈ S | φ f ≠ 0}
  have hS : S ⊆ Finset.univ.biUnion T := by
    intro φ hφ
    by_contra h
    have h' : ∀ f ∈ t, φ f = 0 := by simpa [T, hφ] using h
    have := (Ideal.span_le (I := RingHom.ker φ)).2 h'
    rw [ht'] at this
    exact one_ne_zero ((map_one φ).symm.trans (this (x := 1) trivial))
  refine (Finset.card_le_card hS).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun f _ ↦ ?_))
  have h (φ : T f) : ∃ ψ : Localization.Away f.1 →ₐ[A] Ω,
      ψ.comp (IsScalarTower.toAlgHom A B _) = φ :=
    have hφ : IsUnit (φ.1 f) := (Finset.mem_filter.1 φ.2).2.isUnit
    ⟨IsLocalization.Away.liftAlgHom f.1 hφ, AlgHom.ext (IsLocalization.Away.lift_eq f.1 hφ)⟩
  choose ψ hψ using h
  have hψ' : Function.Injective ψ := fun φ φ' e ↦ Subtype.ext (by rw [← hψ, e, hψ])
  have := hd f Ω (Finset.univ.image ψ)
  rwa [Finset.card_image_of_injective _ hψ', Finset.card_univ, Fintype.card_coe] at this

end Algebra

variable {U X : Scheme.{u}} (f : U ⟶ X) [Etale f]

/-- Near every point, an étale scheme has a bounded number of points over a geometric point. -/
theorem exists_nhds_card_le (u : U) : ∃ W ∈ nhds u, ∃ d : ℕ, ∀ (Ω : Type u) [Field Ω]
    (s : Spec (.of Ω) ⟶ X) (S : Finset (Spec (.of Ω) ⟶ U)),
      (∀ t ∈ S, t ≫ f = s ∧ t default ∈ W) → S.card ≤ d := by
  classical
  obtain ⟨A, hA, hfu, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := f u) (U := ⊤) trivial
  obtain ⟨B, hB, hu, e⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := u) (U := f ⁻¹ᵁ A) hfu
  let := (f.appLE A B e).hom.toAlgebra
  have : Algebra.Etale Γ(X, A) Γ(U, B) := f.etale_appLE hA hB e
  obtain ⟨d, hd⟩ := exists_card_algHom_le (A := Γ(X, A)) (B := Γ(U, B))
  refine ⟨B, B.isOpen.mem_nhds hu, d, fun Ω _ s S hS ↦ ?_⟩
  have h (t : S) : ∃ φ : Γ(U, B) ⟶ .of Ω, Spec.map φ ≫ hB.fromSpec = t.1 := by
    have ht : Set.range t.1 ⊆ Set.range hB.fromSpec := by
      rintro _ ⟨x, rfl⟩
      rw [hB.range_fromSpec, Subsingleton.elim x default]
      exact (hS t t.2).2
    exact ⟨Spec.preimage (IsOpenImmersion.lift hB.fromSpec t.1 ht), by
      rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
  choose φ hφ using h
  have hs (t : S) : Spec.map (f.appLE A B e ≫ φ t) ≫ hA.fromSpec = s := by
    rw [Spec.map_comp, Category.assoc, hA.SpecMap_appLE_fromSpec f hB e, ← Category.assoc, hφ]
    exact (hS t t.2).1
  obtain rfl | ⟨t₀, ht₀⟩ := S.eq_empty_or_nonempty
  · exact zero_le
  let := (f.appLE A B e ≫ φ ⟨t₀, ht₀⟩).hom.toAlgebra
  have hφ' (t : S) : f.appLE A B e ≫ φ t = f.appLE A B e ≫ φ ⟨t₀, ht₀⟩ :=
    Spec.map_injective ((cancel_mono hA.fromSpec).1 ((hs t).trans (hs _).symm))
  let ψ (t : S) : Γ(U, B) →ₐ[Γ(X, A)] Ω := ⟨(φ t).hom, fun a ↦ congr(($(hφ' t)).hom a)⟩
  have hψ : Function.Injective ψ := fun t t' h ↦ by
    have h' : φ t = φ t' := CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)
    exact Subtype.ext ((hφ t).symm.trans (h' ▸ hφ t'))
  have := hd Ω (Finset.univ.image ψ)
  rwa [Finset.card_image_of_injective _ hψ, Finset.card_univ, Fintype.card_coe] at this

/-- The number of the geometric points of a quasi-compact étale scheme over the same geometric point
of the base is bounded. -/
theorem exists_card_le [CompactSpace U] : ∃ d : ℕ, ∀ (Ω : Type u) [Field Ω]
    (s : Spec (.of Ω) ⟶ X) (S : Finset (Spec (.of Ω) ⟶ U)), (∀ t ∈ S, t ≫ f = s) → S.card ≤ d := by
  classical
  have := isCompact_univ.induction_on (X := U) (p := fun W ↦ ∃ d : ℕ, ∀ (Ω : Type u) [Field Ω]
    (s : Spec (.of Ω) ⟶ X) (S : Finset (Spec (.of Ω) ⟶ U)),
      (∀ t ∈ S, t ≫ f = s ∧ t default ∈ W) → S.card ≤ d) ?_ ?_ ?_ ?_
  · obtain ⟨d, hd⟩ := this
    exact ⟨d, fun Ω _ s S hS ↦ hd Ω s S fun t ht ↦ ⟨hS t ht, trivial⟩⟩
  · exact ⟨0, fun Ω _ s S hS ↦ (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem
      fun t ht ↦ (hS t ht).2)).le⟩
  · exact fun W W' h ⟨d, hd⟩ ↦ ⟨d, fun Ω _ s S hS ↦ hd Ω s S fun t ht ↦
      ⟨(hS t ht).1, h (hS t ht).2⟩⟩
  · rintro W W' ⟨d, hd⟩ ⟨d', hd'⟩
    refine ⟨d + d', fun Ω _ s S hS ↦ ?_⟩
    rw [← Finset.card_filter_add_card_filter_not (s := S) (fun t ↦ t default ∈ W)]
    refine add_le_add (hd Ω s _ fun t ht ↦ ?_) (hd' Ω s _ fun t ht ↦ ?_)
    · rw [Finset.mem_filter] at ht
      exact ⟨(hS t ht.1).1, ht.2⟩
    · rw [Finset.mem_filter] at ht
      exact ⟨(hS t ht.1).1, (hS t ht.1).2.resolve_left ht.2⟩
  · intro u _
    obtain ⟨W, hW, h⟩ := exists_nhds_card_le f u
    exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, h⟩

end EtaleDuality
