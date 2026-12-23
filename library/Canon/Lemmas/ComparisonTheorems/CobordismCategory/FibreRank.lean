import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.CobordismProgram.StructuredFamily

/-!
# The rank of the bundle of a structured family

A structure on a family of `d`-manifolds is an isomorphism of each vertical tangent space with a
fibre of a bundle. So the bundle has rank `d` where the family meets it.

## Main results

* `ComparisonTheorems.CobordismCategory.finrank_verticalSpace`
* `ComparisonTheorems.CobordismCategory.finrank_fibre`
-/

open Bundle CategoryTheory CobordismProgram HigherBord

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {k l : ℕ} {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] {r d : ℕ}
  {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}

/-- The vertical tangent spaces of a family of `d`-manifolds have dimension `d`. -/
theorem finrank_verticalSpace {M : Set (Total r k l)} (h : IsFamily d Ω M) {x : Total r k l}
    (hx : x ∈ M) : Module.finrank ℝ (verticalSpace M x) = d := by
  have hx' : x.toAmbient ∈ Total.toAmbient '' M := ⟨x, hx, rfl⟩
  obtain ⟨⟨c, f, hc, hF⟩, hrange⟩ :=
    (isSubmersiveOnAt_iff_map_tangentSpace hx').1 (h.submersion x hx)
  have hfin : Module.finrank ℝ (tangentSpace (Total.toAmbient '' M) x.toAmbient) = d + l := by
    rw [tangentSpace_eq_ker hF hx']
    have h1 := hF.finrank_ker_add
    rw [finrank_ambient] at h1 hc
    omega
  let j : (Fin r → ℝ) × (Fin k → ℝ) →ₗ[ℝ] Ambient r k l :=
    LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin k → ℝ) (Fin (l + 1) → ℝ))
  have hj : Function.Injective j := fun a b hab =>
    Prod.ext (Prod.ext_iff.1 hab).1 (Prod.ext_iff.1 (Prod.ext_iff.1 hab).2).1
  have hrg : LinearMap.range j = LinearMap.ker (simplexProj r k l) := by
    ext e
    constructor
    · rintro ⟨a, rfl⟩; rfl
    · intro (he : e.2.2 = 0)
      exact ⟨(e.1, e.2.1), Prod.ext rfl (Prod.ext rfl he.symm)⟩
  have hker : Module.finrank ℝ (verticalSpace M x) =
      Module.finrank ℝ ((LinearMap.ker (simplexProj r k l) ⊓
        tangentSpace (Total.toAmbient '' M) x.toAmbient : Submodule ℝ (Ambient r k l))) := by
    rw [← hrg, ← Submodule.map_comap_eq]
    exact (Submodule.equivMapOfInjective _ hj _).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((simplexProj r k l).domRestrict (tangentSpace (Total.toAmbient '' M) x.toAmbient))
  have hr' : Module.finrank ℝ (LinearMap.range ((simplexProj r k l).domRestrict
      (tangentSpace (Total.toAmbient '' M) x.toAmbient))) = l := by
    rw [LinearMap.range_domRestrict, hrange]
    exact finrank_simplexDirection_eq l
  have hk' : Module.finrank ℝ (LinearMap.ker ((simplexProj r k l).domRestrict
      (tangentSpace (Total.toAmbient '' M) x.toAmbient))) =
      Module.finrank ℝ ((LinearMap.ker (simplexProj r k l) ⊓
        tangentSpace (Total.toAmbient '' M) x.toAmbient : Submodule ℝ (Ambient r k l))) := by
    rw [LinearMap.ker_domRestrict, inf_comm, ← Submodule.map_comap_subtype]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  rw [hker, ← hk']
  omega

/-- The bundle has rank `d` wherever a family of `d`-manifolds with a structure meets it. -/
theorem finrank_fibre {G : Set (GraphInf F E k l)} (h : IsStructuredFamily F E d Ω G)
    {z : GraphInf F E k l} (hz : z ∈ G) : Module.finrank ℝ (E z.2.proj) = d := by
  obtain ⟨U, -, hs, r, M, f, hM, ⟨-, hL⟩, hG⟩ := h z.1.1.2.2
  obtain ⟨q, rfl⟩ := (Set.ext_iff.1 hG z).2 ⟨hz, hs⟩
  obtain ⟨b, L, hLb⟩ := hL ⟨q.1.1, q.2.1⟩
  have : f q = TotalSpace.mk' F b (L ⟨q.1.2, q.2.2⟩) := hLb ⟨q.1.2, q.2.2⟩
  change Module.finrank ℝ (E (f q).proj) = d
  rw [this, ← L.finrank_eq]
  exact finrank_verticalSpace hM q.2.1

end ComparisonTheorems.CobordismCategory
