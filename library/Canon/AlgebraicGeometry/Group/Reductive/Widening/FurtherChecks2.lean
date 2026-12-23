import Canon.AlgebraicGeometry.Group.Reductive

universe u

open CategoryTheory

namespace AlgebraicGroup

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}

/-- For `IsQuotientByDerivedGroup` of the module `Canon.AlgebraicGeometry.Group.Reductive`: two
maps `π : G → D` and `π' : G → D'` that both exhibit `G/G^der` have equal kernels
`ker π_R = ker π'_R` at every `R`. By the universal property each of `π`, `π'` factors through
the other, so each kernel lies in the other.
Catalogue: nt-def-the-center-z-of-g-and-the-center-z0-of-its-derived-group. -/
theorem ker_eq_ker_of_isQuotientByDerivedGroup {D D' : CommAlgCat.{u} F ⥤ CommGrpCat.{u}}
    {π : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat} {π' : G ⟶ D' ⋙ forget₂ CommGrpCat GrpCat}
    (hπ : IsQuotientByDerivedGroup π) (hπ' : IsQuotientByDerivedGroup π') :
    ∀ R, (π.app R).hom.ker = (π'.app R).hom.ker := by
  have key : ∀ {E E' : CommAlgCat.{u} F ⥤ CommGrpCat.{u}}
      {ρ : G ⟶ E ⋙ forget₂ CommGrpCat GrpCat} {ρ' : G ⟶ E' ⋙ forget₂ CommGrpCat GrpCat},
      IsQuotientByDerivedGroup ρ → IsQuotientByDerivedGroup ρ' →
        ∀ R, (ρ.app R).hom.ker ≤ (ρ'.app R).hom.ker := by
    intro E E' ρ ρ' hρ hρ' R g hg
    obtain ⟨ψ, hψ, -⟩ := hρ.2 E' hρ'.1 ρ'
    rw [MonoidHom.mem_ker] at hg ⊢
    rw [← hψ, NatTrans.comp_app, Functor.whiskerRight_app, GrpCat.hom_comp,
      MonoidHom.comp_apply, hg, map_one]
  intro R
  exact le_antisymm (key hπ hπ' R) (key hπ' hπ R)

end AlgebraicGroup
