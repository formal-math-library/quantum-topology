/-
Restriction of Satake transforms along a map of dual tori.
-/
import Canon.Lemmas.ComplementaryLemmas.Satake.Coefficients

/-!
# Restriction of Satake transforms

A homomorphism `φ` from the cocharacters of one group to those of another and a character `χ` give
the map `t ↦ (t ∘ φ) χ` of dual tori. If Satake's theorem holds for the second group, then every
Satake transform of the first restricts along this map to one of the second, and this defines a
linear map of spherical functions.

## Main results

* `ComplementaryLemmas.SatakeDatum.satakeMap`: the Satake transform as a linear map.
* `ComplementaryLemmas.SatakeDatum.exists_linearMap_satake_eq`: the linear map of spherical functions.
-/

noncomputable section

namespace ComplementaryLemmas.SatakeDatum

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {KG : Subgroup G}
  {Ghat : Type*} [Group Ghat] {θG : MulAut Ghat} (DG : SatakeDatum KG θG)

/-- The Satake transform as a linear map. -/
def satakeMap : KG.sphericalHeckeAlgebra ℂ →ₗ[ℂ] (Multiplicative DG.X →* ℂˣ) → ℂ where
  toFun f := DG.satake f
  map_add' f g := funext fun t ↦ (finsum_congr fun _ ↦ add_mul _ _ _).trans
    (finsum_add_distrib (DG.finite_support_satake t f.2) (DG.finite_support_satake t g.2))
  map_smul' _ _ := funext fun _ ↦ (finsum_congr fun _ ↦ mul_assoc _ _ _).trans (mul_finsum _ _).symm

variable {DG} {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {KH : Subgroup H}
  {Hhat : Type*} [Group Hhat] {θH : MulAut Hhat} {DH : SatakeDatum KH θH}

/-- If the restrictions of Satake transforms of `G` to the dual torus of `H` are invariant under
`Ĥ`, then they are the Satake transforms of spherical functions on `H`. -/
theorem exists_linearMap_satake_eq (hH : DH.IsDual) (φ : DG.X →+ DH.X)
    (hφ : ∀ μ ∈ DG.A, φ μ ∈ DH.A) (χ : Multiplicative DG.X →* ℂˣ)
    (h : ∀ f ∈ KG.sphericalHeckeAlgebra ℂ, ∀ t t', DH.IsConjugate t t' →
      DG.satake f (t.comp (AddMonoidHom.toMultiplicative φ) * χ) =
        DG.satake f (t'.comp (AddMonoidHom.toMultiplicative φ) * χ)) :
    ∃ T : KG.sphericalHeckeAlgebra ℂ →ₗ[ℂ] KH.sphericalHeckeAlgebra ℂ, ∀ f t,
      DH.satake (T f : H → ℂ) t =
        DG.satake (f : G → ℂ) (t.comp (AddMonoidHom.toMultiplicative φ) * χ) := by
  have hinj : Function.Injective DH.satakeMap := (injective_iff_map_eq_zero _).2 fun f hf ↦
    Subtype.ext (hH.satake_injective f f.2 (congrFun hf))
  let S := (LinearMap.funLeft ℂ ℂ fun t : Multiplicative DH.X →* ℂˣ ↦
    t.comp (AddMonoidHom.toMultiplicative φ) * χ).comp DG.satakeMap
  have hS (f) : S f ∈ LinearMap.range DH.satakeMap := by
    have hfin : (Function.support fun μ : Multiplicative DG.A ↦
        DG.coefficient f μ * χ (.ofAdd μ.toAdd.1)).Finite :=
      (finite_support_coefficient f.2).subset fun μ hμ ↦ left_ne_zero_of_mul hμ
    let c : DH.A →₀ ℂ := (Finsupp.ofSupportFinite _ hfin).mapDomain fun μ ↦
      ⟨φ μ.toAdd.1, hφ _ μ.toAdd.2⟩
    have hc (t : Multiplicative DH.X →* ℂˣ) :
        (c.sum fun μ a ↦ a * t (.ofAdd μ.1)) = S f t := by
      refine (Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _).trans ?_
      refine Eq.trans ?_ (satake_eq_finsum_coefficient f.2 _).symm
      rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset)]
      · refine Finset.sum_congr rfl fun μ _ ↦ ?_
        show DG.coefficient f μ * χ (.ofAdd μ.toAdd.1) * t (.ofAdd (φ μ.toAdd.1)) =
          DG.coefficient f μ * (t (.ofAdd (φ μ.toAdd.1)) * χ (.ofAdd μ.toAdd.1) : ℂˣ)
        rw [Units.val_mul]
        ring
      · rw [Set.Finite.coe_toFinset]
        exact fun μ hμ ↦ mul_ne_zero (left_ne_zero_of_mul hμ) (Units.ne_zero _)
    obtain ⟨g, hg, e⟩ := hH.satake_surjective c fun t t' ht ↦ by
      rw [hc, hc]
      exact h f f.2 t t' ht
    exact ⟨⟨g, hg⟩, funext fun t ↦ (e t).trans (hc t)⟩
  exact ⟨(LinearEquiv.ofInjective _ hinj).symm.toLinearMap.comp (S.codRestrict _ hS), fun f t ↦
    congrFun (LinearEquiv.ofInjective_symm_apply (h := hinj) DH.satakeMap ⟨S f, hS f⟩) t⟩

end ComplementaryLemmas.SatakeDatum

end
