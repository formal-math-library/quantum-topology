/-
Extending classes with compact support from an open subspace.
-/
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.SingularCohomology.MayerVietoris

/-!
# Extension of compact supports

A cocycle with compact support of an open subspace `W` of `M` is the restriction of one of `M`
with compact support in `W`, whose class does not depend on the choice.  This gives a linear map
to `H^k(M; ℚ)`, natural in homeomorphisms, with range the classes supported in `W`.

## Main definitions

* `CassonGordon.classExtension`.

## Main results

* `CassonGordon.classExtension_eq`, `CassonGordon.range_classExtension`,
  `CassonGordon.map_classExtension`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Topology

noncomputable section

namespace CassonGordon

variable {M : Type} [TopologicalSpace M] [T2Space M] {W : Set M} {k : ℕ}

/-- A cocycle with compact support of an open subspace extends. -/
theorem exists_extendCocycle (hW : IsOpen W) {φ' : singularCochain W ℚ k}
    (hφ' : φ' ∈ compactSupportCocycles (univ : Set W) k) :
    ∃ φ ∈ compactSupportCocycles W k, singularCochainMap ℚ ℚ k (subsetInclusion W) φ = φ' := by
  obtain ⟨⟨K, hK, -, hφK⟩, hδ⟩ := hφ'
  have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  let 𝒰 : Set (Set M) := {W, (Subtype.val '' K)ᶜ}
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ Subtype.val '' K
    · exact mem_iUnion₂.2 ⟨W, Or.inl rfl, hW.interior_eq.symm ▸ (by
        obtain ⟨w, -, rfl⟩ := hy
        exact w.2)⟩
    · exact mem_iUnion₂.2 ⟨_, Or.inr rfl, hK'.isClosed.isOpen_compl.interior_eq.symm ▸ hy⟩
  have hv : IsVanishingOn (extendByZero W φ') (Subtype.val '' K)ᶜ := fun σ hσ => by
    by_cases h : ∀ t, SingularSimplex.toMap σ t ∈ W
    · rw [extendByZero_apply_of_mem φ' σ h]
      exact hφK _ fun t ht => hσ t ⟨_, ht, toMap_restrictSimplex σ h t⟩
    · rw [extendByZero, dif_neg h]
  have hres : singularCochainMap ℚ ℚ k (subsetInclusion W) (extendByZero W φ') = φ' :=
    singularCochainMap_subsetInclusion_extendByZero φ'
  obtain ⟨φ, hφ, hφ₀⟩ := (exists_small_cochain_operators (R := ℚ) (A := ℚ) h𝒰).1 k
    (extendByZero W φ') fun σ hσ => by
      obtain ⟨V, hV | hV, hσV⟩ := hσ
      · have hσW : ∀ t, SingularSimplex.toMap σ t ∈ W := fun t => hV ▸ hσV (mem_range_self t)
        rw [← singularSimplexMap_restrictSimplex σ hσW]
        have h := congrFun (singularCochainMap_singularCoboundary ℚ ℚ k (subsetInclusion W)
          (extendByZero W φ')) (restrictSimplex σ hσW)
        rw [hres, show singularCoboundary ℚ W ℚ k φ' = 0 from hδ] at h
        exact h
      · exact hv.singularCoboundary ℚ σ fun t =>
          (mem_singleton_iff.1 hV) ▸ hσV (mem_range_self t)
  refine ⟨φ, mem_compactSupportCocycles.2 ⟨⟨_, hK', image_subset_iff.2 fun w _ => w.2,
    fun σ hσ => (sub_eq_zero.1 (hφ₀ σ ⟨_, Or.inr rfl, range_subset_iff.2 hσ⟩)).trans (hv σ hσ)⟩,
    hφ⟩, funext fun τ => ?_⟩
  conv_rhs => rw [← hres]
  exact sub_eq_zero.1 (hφ₀ _ ⟨W, Or.inl rfl, range_subset_iff.2 fun t =>
    (SingularSimplex.toMap τ t).2⟩)

/-- A cocycle with compact support in `W` which vanishes on `W` has class zero. -/
theorem cocycleClass_eq_zero_of_restrict (hW : IsOpen W) {φ : singularCochain M ℚ k}
    (hφ : φ ∈ compactSupportCocycles W k)
    (h : singularCochainMap ℚ ℚ k (subsetInclusion W) φ = 0) :
    cocycleClass (show φ ∈ singularCocyclesB ℚ M ℚ k from hφ.2) = 0 := by
  obtain ⟨⟨K, hK, hKW, hφK⟩, hδ⟩ := hφ
  have hδ' : singularCoboundary ℚ M ℚ k φ = 0 := hδ
  let 𝒰 : Set (Set M) := {W, Kᶜ}
  have h𝒰 : ⋃ V ∈ 𝒰, interior V = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ K
    · exact mem_iUnion₂.2 ⟨W, Or.inl rfl, hW.interior_eq.symm ▸ hKW hy⟩
    · exact mem_iUnion₂.2 ⟨_, Or.inr rfl, hK.isClosed.isOpen_compl.interior_eq.symm ▸ hy⟩
  have hsmall : IsVanishingOnSmall 𝒰 φ := fun σ hσ => by
    obtain ⟨V, hV | hV, hσV⟩ := hσ
    · have hσW : ∀ t, SingularSimplex.toMap σ t ∈ W := fun t => hV ▸ hσV (mem_range_self t)
      rw [← singularSimplexMap_restrictSimplex σ hσW]
      exact congrFun h (restrictSimplex σ hσW)
    · exact hφK σ fun t => (mem_singleton_iff.1 hV) ▸ hσV (mem_range_self t)
  refine (cocycleClass_eq_zero_iff _).2 ?_
  cases k with
  | zero =>
    exact mem_singularCoboundaries_zero_iff.2
      ((exists_small_cochain_operators (R := ℚ) (A := ℚ) h𝒰).2.1 φ hsmall hδ')
  | succ m =>
    obtain ⟨ζ, -, hζ⟩ :=
      (exists_small_cochain_operators (R := ℚ) (A := ℚ) h𝒰).2.2 m φ hsmall hδ'
    exact mem_singularCoboundaries_succ_iff.2 ⟨ζ, hζ⟩

/-- The chosen extension. -/
def extendCocycle (hW : IsOpen W) (φ' : compactSupportCocycles (univ : Set W) k) :
    singularCochain M ℚ k :=
  (exists_extendCocycle hW φ'.2).choose

/-- The chosen extension is one. -/
theorem extendCocycle_spec (hW : IsOpen W) (φ' : compactSupportCocycles (univ : Set W) k) :
    extendCocycle hW φ' ∈ compactSupportCocycles W k ∧
      singularCochainMap ℚ ℚ k (subsetInclusion W) (extendCocycle hW φ') = φ' :=
  (exists_extendCocycle hW φ'.2).choose_spec

/-- All extensions have one class. -/
theorem cocycleClass_extendCocycle (hW : IsOpen W) (φ' : compactSupportCocycles (univ : Set W) k)
    {φ : singularCochain M ℚ k} (hφ : φ ∈ compactSupportCocycles W k)
    (h : singularCochainMap ℚ ℚ k (subsetInclusion W) φ = φ') :
    cocycleClass (show extendCocycle hW φ' ∈ singularCocyclesB ℚ M ℚ k from
      (extendCocycle_spec hW φ').1.2) =
      cocycleClass (show φ ∈ singularCocyclesB ℚ M ℚ k from hφ.2) := by
  obtain ⟨hmem, hres⟩ := extendCocycle_spec hW φ'
  refine sub_eq_zero.1 ?_
  exact cocycleClass_eq_zero_of_restrict hW (Submodule.sub_mem _ hmem hφ)
    (by rw [map_sub, hres, h, sub_self])

/-- **The extension of classes** from an open subspace. -/
def classExtension (hW : IsOpen W) (k : ℕ) :
    compactSupportCocycles (univ : Set W) k →ₗ[ℚ] singularCohomologyB ℚ M ℚ k where
  toFun φ' := cocycleClass (show extendCocycle hW φ' ∈ singularCocyclesB ℚ M ℚ k from
    (extendCocycle_spec hW φ').1.2)
  map_add' a b := cocycleClass_extendCocycle hW (a + b)
    (Submodule.add_mem _ (extendCocycle_spec hW a).1 (extendCocycle_spec hW b).1)
    (by rw [map_add, (extendCocycle_spec hW a).2, (extendCocycle_spec hW b).2, Submodule.coe_add])
  map_smul' c a := cocycleClass_extendCocycle hW (c • a)
    (Submodule.smul_mem _ c (extendCocycle_spec hW a).1)
    (by rw [map_smul, (extendCocycle_spec hW a).2, Submodule.coe_smul])

/-- The value on the restriction of a cocycle with compact support in `W`. -/
theorem classExtension_eq (hW : IsOpen W) (φ' : compactSupportCocycles (univ : Set W) k)
    {φ : singularCochain M ℚ k} (hφ : φ ∈ compactSupportCocycles W k)
    (h : singularCochainMap ℚ ℚ k (subsetInclusion W) φ = φ') :
    classExtension hW k φ' = cocycleClass (show φ ∈ singularCocyclesB ℚ M ℚ k from hφ.2) :=
  cocycleClass_extendCocycle hW φ' hφ h

omit [T2Space M] in
/-- The restriction of a cocycle with compact support in `W` has compact support. -/
theorem restrict_mem_compactSupportCocycles (hW : IsOpen W) {φ : singularCochain M ℚ k}
    (hφ : φ ∈ compactSupportCocycles W k) :
    singularCochainMap ℚ ℚ k (subsetInclusion W) φ ∈ compactSupportCocycles (univ : Set W) k := by
  refine singularCochainMap_mem_compactSupportCocycles_of_subset hW.isOpenEmbedding_subtypeVal ?_
  rwa [show range (subsetInclusion W) = W from Subtype.range_val]

/-- The extensions are the classes supported in `W`. -/
theorem range_classExtension (hW : IsOpen W) :
    LinearMap.range (classExtension hW k) = classesIn W k := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨φ', rfl⟩
    exact mk_mem_classesIn (extendCocycle_spec hW φ').1
  · obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
    exact ⟨⟨_, restrict_mem_compactSupportCocycles hW hφ⟩, classExtension_eq hW _ hφ rfl⟩

/-- **Naturality.**  The extension commutes with a homeomorphism that keeps `W`. -/
theorem map_classExtension (hW : IsOpen W) (f : M ≃ₜ M) (hf : f ⁻¹' W = W) (fW : C(W, W))
    (hfW : ∀ y, (fW y : M) = f y) (φ' : compactSupportCocycles (univ : Set W) k)
    (hmem : singularCochainMap ℚ ℚ k fW φ'.1 ∈ compactSupportCocycles (univ : Set W) k) :
    singularCohomologyB.map ℚ ℚ k (f : C(M, M)) (classExtension hW k φ') =
      classExtension hW k ⟨_, hmem⟩ := by
  obtain ⟨hφ, hres⟩ := extendCocycle_spec hW φ'
  have h := singularCochainMap_mem_compactSupportCocycles f hφ
  rw [hf] at h
  refine (classExtension_eq hW ⟨_, hmem⟩ h ?_).symm
  change _ = singularCochainMap ℚ ℚ k fW φ'.1
  rw [← hres, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
    ← singularCochainMap_comp,
    show (f : C(M, M)).comp (subsetInclusion W) = (subsetInclusion W).comp fW from
      ContinuousMap.ext fun y => (hfW y).symm]

end CassonGordon
