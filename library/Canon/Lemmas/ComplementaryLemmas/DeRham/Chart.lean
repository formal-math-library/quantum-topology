import Canon.Lemmas.ComplementaryLemmas.DeRham.Cech

/-!
# The functions on an affine chart

## Main definitions

* `ComplementaryLemmas.DeRham.chartEquiv`: the functions on the range of an affine chart of a scheme over
  an affine base are the ring of the chart.

## Main results

* `ComplementaryLemmas.DeRham.chartEquiv_restrictSections`: restriction to a smaller chart.
-/

universe u

open CategoryTheory AlgebraicGeometry AbelianScheme

noncomputable section

namespace ComplementaryLemmas.DeRham

attribute [local instance] sectionsAlgebra

variable {R : Type u} [CommRing R] {X : Over (Spec (.of R))} {B B' : Type u} [CommRing B]
  [CommRing B'] [Algebra R B] [Algebra R B']

omit [Algebra R B] in
private theorem top_le_preimage {c : Spec (.of B) ⟶ X.left} [IsOpenImmersion c] {U : X.left.Opens}
    (hU : c ''ᵁ ⊤ = U) : ⊤ ≤ c ⁻¹ᵁ U := by
  rw [← hU, Scheme.Hom.preimage_image_eq]

/-- The functions on the range of an affine chart. -/
def chartEquiv (c : Spec (.of B) ⟶ X.left) [IsOpenImmersion c]
    (hc : c ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R B))) {U : X.left.Opens}
    (hU : c ''ᵁ ⊤ = U) : Γ(X.left, U) ≃ₐ[R] B :=
  have : IsIso (c.appLE U ⊤ (top_le_preimage hU)) := by
    subst hU
    rw [← Scheme.Hom.appIso_hom']
    infer_instance
  AlgEquiv.ofRingEquiv
    (f := (asIso (c.appLE U ⊤ (top_le_preimage hU)) ≪≫
      Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv) fun r => by
      have e := Scheme.Hom.appLE_comp_appLE c X.hom ⊤ ⊤ ⊤ le_rfl le_rfl
      have e' := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R B))
      have key : ((Scheme.ΓSpecIso (.of R)).inv ≫ (X.hom : X.left ⟶ Spec (.of R)).appTop ≫
          X.left.presheaf.map (homOfLE le_top).op) ≫ c.appLE U ⊤ (top_le_preimage hU) ≫
            (Scheme.ΓSpecIso (.of B)).hom = CommRingCat.ofHom (algebraMap R B) := by
        have e'' : (X.hom : X.left ⟶ Spec (.of R)).appTop = X.hom.appLE ⊤ ⊤ le_rfl :=
          Scheme.Hom.app_eq_appLE _
        rw [Category.assoc, Category.assoc, Scheme.Hom.map_appLE_assoc, e'', reassoc_of% e,
          Iso.inv_comp_eq, ← e']
        simp only [hc]
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        rfl
      exact ConcreteCategory.congr_hom key r

/-- Restriction of functions to a smaller chart. -/
theorem chartEquiv_restrictSections {c : Spec (.of B) ⟶ X.left} [IsOpenImmersion c]
    (hc : c ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    {c' : Spec (.of B') ⟶ X.left} [IsOpenImmersion c']
    (hc' : c' ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap R B'))) {f : B →ₐ[R] B'}
    (h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ c = c') {U V : X.left.Opens}
    (hU : c ''ᵁ ⊤ = U) (hV : c' ''ᵁ ⊤ = V) (hVU : V ≤ U) (a : Γ(X.left, U)) :
    chartEquiv c' hc' hV (restrictSections X hVU a) = f (chartEquiv c hc hU a) := by
  subst h
  have e := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom f.toRingHom)) c U ⊤ ⊤
    (top_le_preimage hU) le_rfl
  have e' := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f.toRingHom)
  have key : X.left.presheaf.map (homOfLE hVU).op ≫
      (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ c).appLE V ⊤ (top_le_preimage hV) ≫
        (Scheme.ΓSpecIso (.of B')).hom =
      (c.appLE U ⊤ (top_le_preimage hU) ≫ (Scheme.ΓSpecIso (.of B)).hom) ≫
        CommRingCat.ofHom f.toRingHom := by
    rw [Scheme.Hom.map_appLE_assoc, Category.assoc, ← e', ← e, Category.assoc,
      Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  exact ConcreteCategory.congr_hom key a

end ComplementaryLemmas.DeRham
