import Canon.Lemmas.EtaleDuality.Detection
import Canon.Lemmas.EtaleDuality.EtaleBaseChange
import Canon.Lemmas.EtaleDuality.Recollement
import Canon.Lemmas.GeometricCanonicalBasis.Duality.SectionComplement
import Canon.Lemmas.GeometricCanonicalBasis.Duality.SectionUnit

/-!
# The unit of a morphism with a section

Let `i` be a section of `f : P ⟶ S`, a closed immersion, and `v : U ⟶ P` the open complement. There
is a morphism `i^! K ⟶ f_* K` for complexes `K` on `P`. If a complex `N` on `S` is the direct image
of its inverse image on `U`, then `f_* f^* N` is the direct sum of `N` and `i^! f^* N`. If `f` is a
projective line, then `U` is an affine line near every point of `S`, so that this condition can be
checked on affine lines.

## Main results

* `EtaleComplex.isDirectSum_rightAdjointToSection`: the complement of the unit.
* `EtaleComplex.isIso_unit_of_section`: the complement of a section of a projective line.
-/

universe u

open CategoryTheory Category Limits AlgebraicGeometry Pretriangulated
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {S P U : Scheme.{u}} {f : P ⟶ S}

/-- If a complex is the direct image of its inverse image along `v ≫ f`, then the units of `f` and
`v` compose to an isomorphism. -/
theorem isIso_unit_comp_map_unit (v : U ⟶ P) (N : EtaleComplex κ S)
    [IsIso ((pullPushAdj κ (v ≫ f)).unit.app N)] :
    IsIso ((pullPushAdj κ f).unit.app N ≫
      (push κ f).map ((pullPushAdj κ v).unit.app ((pull κ f).obj N))) := by
  have h := unit_conjugateEquiv_symm ((pullPushAdj κ f).comp (pullPushAdj κ v))
    (pullPushAdj κ (v ≫ f)) (pushComp rfl).hom N
  rw [← pullComp_hom, Adjunction.comp_unit_app] at h
  exact (isIso_comp_right_iff _ ((pushComp (κ := κ) (rfl : v ≫ f = v ≫ f)).hom.app _)).1
    (h ▸ inferInstance)

/-- **The complement of the unit.** If a complex `N` is the direct image of its inverse image on the
complement of a section `i` of `f`, then `f_* f^* N` is the direct sum of `N` and `i^! f^* N`. -/
theorem isDirectSum_rightAdjointToSection {i : S ⟶ P} (hi : i ≫ f = 𝟙 S) [IsClosedImmersion i]
    {v : U ⟶ P} [IsOpenImmersion v] (h : IsCompl (Set.range i) (Set.range v))
    (N : EtaleComplex κ S) [IsIso ((pullPushAdj κ (v ≫ f)).unit.app N)] :
    IsDirectSum ((pullPushAdj κ f).unit.app N)
      ((rightAdjointToSection (upperShriekAdj κ i)
        ((pushId κ).inv ≫ (pushComp hi).inv)).app ((pull κ f).obj N)) := by
  obtain ⟨δ, hδ⟩ := exists_triangle_upperShriek κ h ((pull κ f).obj N)
  have := isIso_unit_comp_map_unit (f := f) v N
  exact ComparisonTheorems.GeometricCanonicalBasis.isDirectSum_rightAdjointToSection
    (upperShriekAdj κ i) _ (pullPushAdj κ f) hδ

/-- If a direct image commutes with a base change, then so does the unit of the adjunction. -/
theorem isIso_map_unit_iff {P' S' : Scheme.{u}} {g' : P' ⟶ P} {f' : P' ⟶ S'} {g : S' ⟶ S}
    (w : g' ≫ f = f' ≫ g) (K : EtaleComplex κ S)
    [IsIso ((baseChange w).app ((pull κ f).obj K))] :
    IsIso ((pull κ g).map ((pullPushAdj κ f).unit.app K)) ↔
      IsIso ((pullPushAdj κ f').unit.app ((pull κ g).obj K)) := by
  have := map_unit_app_comp_mate_app (pullPushAdj κ g') (pullPushAdj κ g) (pullPushAdj κ f)
    (pullPushAdj κ f') (pushSquareIso w).hom K
  rw [← baseChange_eq] at this
  rw [← isIso_comp_right_iff _ ((baseChange w).app ((pull κ f).obj K)), this, isIso_comp_right_iff]

/-- The complement of a section of a projective line does not change complexes that affine lines do
not change. -/
theorem isIso_unit_of_section (L : ProjectiveLine f) {s : S ⟶ P} (hs : s ≫ f = 𝟙 S) {v : U ⟶ P}
    [IsOpenImmersion v] (h : IsCompl (Set.range s) (Set.range v)) {K : EtaleComplex κ S}
    (hK : ∀ {T : Scheme.{u}} (g : T ⟶ S) [IsOpenImmersion g],
      IsIso ((pullPushAdj κ (𝔸(PUnit.{u + 1}; T) ↘ T)).unit.app ((pull κ g).obj K))) :
    IsIso ((pullPushAdj κ (v ≫ f)).unit.app K) := by
  choose T g g' _ _ hx sq using L.exists_isPullback_of_isCompl hs h
  rw [(jointlyReflectIsomorphisms_pull κ g fun x ↦ ⟨x, hx x⟩).isIso_iff]
  intro x
  have := isIso_baseChange_of_etale (sq x) ((pull κ (v ≫ f)).obj K)
  exact (isIso_map_unit_iff (sq x).w K).2 (hK (g x))

end EtaleDuality.EtaleComplex
